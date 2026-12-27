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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 57349) (lf 57349)) (lf 56628540203047) (lf 140200551768223) (lf 57731273498697)) (node (node (lf 110512261111943) (lf 109961632350236) (lf 110512261111943) (lf 110512261111943)) (lf 3288703013) (lf 127007486189767) (lf 69826572574767)) (node (node (lf 99516071190675) (lf 139649252048936) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607919) (lf 7449731143) (lf 2089087)) (node (node (lf 999903581619609754) (lf 16643981419) (lf 999903581619609754) (lf 999903581619609754)) (lf 4228341811) (lf 778331) (lf 3277079))) (node (node (node (lf 873787397950718084) (lf 3277179) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 106115691421873) (lf 66527500509225)) (node (node (lf 95118293049477) (lf 109961766567966) (lf 95118293049477) (lf 95118293049477)) (lf 15906349229) (lf 119310502125705) (lf 9372026984762365821102)) (node (node (lf 450591) (lf 125356540198966) (lf 450591) (lf 450591)) (lf 3959857203) (lf 7583965263) (lf 8658083961)) (node (lf 4362346521) (lf 106115557187765) (lf 122610177917086) (lf 3162407))) (node (node (node (lf 13221666949) (lf 9664552976) (lf 13221666949) (lf 13221666949)) (lf 128104447402121) (lf 9445602264933595545776) (lf 128108474212521)) (node (node (lf 44533509398543) (lf 12886237248) (lf 44533509398543) (lf 44533509398543)) (lf 11879702671) (lf 1679555) (lf 141303419363505)) (node (node (lf 972878685320454280) (lf 16913006656) (lf 972878685320454280) (lf 972878685320454280)) (lf 3691405351) (lf 941365585509941392) (lf 141304224751809)) (node (lf 417827) (lf 35738356244535) (lf 1876069) (lf 3309875))) (node (node (node (lf 891803995215036551) (lf 125354526933016) (lf 891803995215036551) (lf 891803995215036551)) (lf 368675) (lf 11953940561512800755716) (lf 62129722662957)) (node (node (lf 10403094675) (lf 2064419) (lf 10403094675) (lf 10403094675)) (lf 35737416605737) (lf 6241755149) (lf 2072805)) (node (node (lf 103914386186381) (lf 139651399532616) (lf 103914386186381) (lf 103914386186381)) (lf 136901614297257) (lf 14967087323) (lf 3326211)) (node (lf 95119098552453) (lf 96114251522628260181950494) (lf 61029808136231) (lf 3342661)))) (node (node (node (node (lf 286727) (lf 3342697) (lf 286727) (lf 286727)) (lf 100617059377319) (lf 1581121) (lf 66527500755017)) (node (node (lf 110511187370117) (lf 15771861020) (lf 110511187370117) (lf 110511187370117)) (lf 3020201997) (lf 1646665) (lf 110620845065368920025317422)) (node (node (lf 99516071190661) (lf 109963242962996) (lf 99516071190661) (lf 99516071190661)) (lf 106114751766673) (lf 14027448519) (lf 576530579479838782)) (node (node (lf 18144022470673) (lf 17046683755) (lf 18144022470673) (lf 18144022470673)) (lf 4501284810151336230938) (lf 1040479) (lf 3195163))) (node (node (node (lf 4630585349) (lf 85771570872336) (lf 4630585349) (lf 4630585349)) (lf 216195324652584968) (lf 141300197744817) (lf 136904835916005)) (node (node (lf 9961593105863934074886) (lf 15771877406) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288719399) (lf 8560262142083443769540) (lf 62129722499121)) (node (node (lf 2214797333) (lf 131953610063926) (lf 2214797333) (lf 2214797333)) (lf 1482805) (lf 7583965257) (lf 8658083905)) (node (lf 88521357631633) (lf 139100906021021) (lf 8657821789) (lf 3309863))) (node (node (node (lf 2617319431) (lf 16912613392) (lf 2617319431) (lf 2617319431)) (lf 128105521160357) (lf 9445602263833815416992) (lf 136904835670185)) (node (node (lf 2951695242168969052168) (lf 15301640227) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 16040452263) (lf 1925327) (lf 9445818464107210014896)) (node (node (lf 10404368998033204142098) (lf 1925315) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954168998) (lf 753684) (lf 1157564759124410560)) (node (lf 1351717) (lf 35738356211743) (lf 57731139018789) (lf 3277117))) (node (node (node (lf 40133852209159) (lf 131951596797976) (lf 40133852209159) (lf 40133852209159)) (lf 483363) (lf 125907840311429) (lf 132507057823949)) (node (node (lf 1946329107) (lf 98967321215016) (lf 1946329107) (lf 1946329107)) (lf 62126769446957) (lf 15906513101) (lf 17249018041)) (node (node (lf 8117414157133615939732) (lf 131956697071716) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101716973658265) (lf 761947) (lf 3293449)) (node (lf 99517413499013) (lf 106115691372719) (lf 495453140528185382) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (lf 127005875314855) (lf 35738356162593) (lf 62129454227529)) (node (node (lf 110512261243017) (lf 139648446742556) (lf 110512261243017) (lf 110512261243017)) (lf 3984766962290204639244) (lf 44535120453641) (lf 132507192058063)) (node (node (lf 2080579591) (lf 15772057652) (lf 2080579591) (lf 2080579591)) (lf 132504104607913) (lf 13893165199) (lf 141304358756543)) (node (node (lf 2214846481) (lf 139654083887216) (lf 2214846481) (lf 2214846481)) (lf 1548349) (lf 8523604059) (lf 3178785))) (node (node (node (lf 4630814725) (lf 92368640737296) (lf 4630814725) (lf 4630814725)) (lf 468400752277356552) (lf 141300197728441) (lf 132506789404873)) (node (node (lf 113810124972175) (lf 139648580960286) (lf 113810124972175) (lf 113810124972175)) (lf 4228243495) (lf 8560262142083443769480) (lf 4722875450107657584688)) (node (node (lf 17593863929864) (lf 13087801408) (lf 17593863929864) (lf 17593863929864)) (lf 33538661720085) (lf 101553901283135817486237712) (lf 8657969217)) (node (lf 106113677910161) (lf 106115557073053) (lf 8657805345) (lf 3244331))) (node (node (node (lf 581639) (lf 10200834072) (lf 581639) (lf 581639)) (lf 128105521160329) (lf 5167980613) (lf 893035)) (node (node (lf 6493974569610265067656) (lf 876579) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8781505959783715618958) (lf 1679437) (lf 9445818463007429755056)) (node (node (lf 120407194837147) (lf 17047249022) (lf 120407194837147) (lf 120407194837147)) (lf 12752183462) (lf 136903761928345) (lf 3162371)) (node (lf 55528894308389) (lf 69823350956063) (lf 468429893160960036) (lf 3211583))) (node (node (node (lf 40134925950981) (lf 86871887822876) (lf 40134925950981) (lf 40134925950981)) (lf 1417379) (lf 1630279) (lf 132507057627309)) (node (node (lf 29138736029701) (lf 109962437656616) (lf 29138736029701) (lf 29138736029701)) (lf 62125695639569) (lf 15906611405) (lf 8255135803)) (node (node (lf 1302559) (lf 15435915366) (lf 1302559) (lf 1302559)) (lf 136901614182553) (lf 761885) (lf 3211535)) (node (lf 8412526037914533249156) (lf 140200686117039) (lf 130857454854310) (lf 3260747)))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (lf 127005875298439) (lf 576496490592567328) (lf 57731139051561)) (node (node (lf 9887797112474236461060) (lf 98966650126366) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12684992677) (lf 468418346611163144) (lf 140203773452495)) (node (node (lf 450585) (lf 139650057355316) (lf 450585) (lf 450585)) (lf 8855301943827497320616) (lf 8781650092566125265038) (lf 1153061708313116862)) (node (lf 2214830097) (lf 35738221977629) (lf 8523603999) (lf 3178789))) (node (node (node (lf 13221568645) (lf 13087408144) (lf 13221568645) (lf 13221568645)) (lf 97318121824393) (lf 141300197695665) (lf 128108608430249)) (node (node (lf 927837190414786694) (lf 12080930868) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449468943) (lf 876623) (lf 132507192107185)) (node (node (lf 828750302635262088) (lf 12885778496) (lf 828750302635262088) (lf 828750302635262088)) (lf 32988905898004) (lf 114912724066449) (lf 141304358969585)) (node (lf 106113677861009) (lf 139100905971869) (lf 70375053066272) (lf 3211569))) (node (node (node (lf 13355786375) (lf 100065759117336) (lf 13355786375) (lf 13355786375)) (lf 8560118005452542083208) (lf 55530236715013) (lf 1941739)) (node (node (lf 1204243) (lf 16107044899) (lf 1204243) (lf 1204243)) (lf 62125695688745) (lf 6241755205) (lf 8188084274)) (node (node (lf 1286173) (lf 15772221512) (lf 1286173) (lf 1286173)) (lf 106115288719529) (lf 6376104027) (lf 3252619)) (node (lf 55528894275589) (lf 69823216607263) (lf 61029942616135) (lf 3178821))) (node (node (node (lf 79791760533807327459983364) (lf 98966515908636) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1925295) (lf 56629748359175) (lf 69826572574823)) (node (node (lf 3557007381) (lf 15771959336) (lf 3557007381) (lf 3557007381)) (lf 106114751783081) (lf 5436465223) (lf 17249050813)) (node (node (lf 105014032031887) (lf 16913317990) (lf 105014032031887) (lf 105014032031887)) (lf 1531963) (lf 139103053652125) (lf 3227925)) (node (lf 56628003282983) (lf 140200551866527) (lf 130857387475110) (lf 3211601))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 155653) (lf 155653)) (lf 88858040197222780681601030) (lf 7084410014100092207262) (lf 57731273498665)) (node (node (lf 84122371432581) (lf 125354795368476) (lf 84122371432581) (lf 84122371432581)) (lf 4094042157) (lf 127007083520135) (lf 69826438291535)) (node (node (lf 99516339626131) (lf 100067638165556) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766697) (lf 5302181903) (lf 69827243663423)) (node (node (lf 999903581619609742) (lf 16644923512) (lf 999903581619609742) (lf 999903581619609742)) (lf 8254906427) (lf 8523604059) (lf 3293463))) (node (node (node (lf 1089541) (lf 3309947) (lf 1089541) (lf 1089541)) (lf 26940786663461) (lf 106115691389105) (lf 108807751488355205487591464)) (node (node (lf 112710479093893) (lf 125354929586206) (lf 112710479093893) (lf 112710479093893)) (lf 15906218125) (lf 119311039013061) (lf 1974385)) (node (node (lf 450567) (lf 126456051843126) (lf 450567) (lf 450567)) (lf 3557187603) (lf 5436448841) (lf 70927023808577)) (node (lf 4362346513) (lf 106115557187741) (lf 139652943790238) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 15771762704) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716705222821) (lf 9445602264933595545760) (lf 136905372803273)) (node (node (lf 26940249612297) (lf 1597603) (lf 26940249612297) (lf 26940249612297)) (lf 16040468655) (lf 1925325) (lf 141303419314353)) (node (node (lf 7969822190145161560200) (lf 139650862661696) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228309031) (lf 6241689621) (lf 141304224686273)) (node (lf 811043) (lf 35738356244511) (lf 59930162520133) (lf 3178813))) (node (node (node (lf 1122313) (lf 126454038577176) (lf 1122313) (lf 1122313)) (lf 483373) (lf 125907840344261) (lf 13429734148749316948012)) (node (node (lf 10335977619) (lf 2064547) (lf 10335977619) (lf 10335977619)) (lf 26941055115281) (lf 3984911095072614285324) (lf 2072757)) (node (node (lf 121506840682637) (lf 126459138850916) (lf 121506840682637) (lf 121506840682637)) (lf 136901614297241) (lf 14967070875) (lf 3350935)) (node (lf 125905692598437) (lf 106115691405495) (lf 495453140528414790) (lf 3211591)))) (node (node (node (node (lf 286739) (lf 3178861) (lf 286739) (lf 286739)) (lf 96218610196615) (lf 35738356260913) (lf 66527500754985)) (node (node (lf 92919001391241) (lf 131951865233436) (lf 92919001391241) (lf 92919001391241)) (lf 7315234853) (lf 44535120453701) (lf 110621361578709332567638062)) (node (node (lf 2080579603) (lf 125356405981236) (lf 2080579603) (lf 2080579603)) (lf 132504104607917) (lf 16040730831) (lf 576530578674532414)) (node (node (lf 2214846493) (lf 17047576702) (lf 2214846493) (lf 2214846493)) (lf 12819341499) (lf 778271) (lf 3244315))) (node (node (node (lf 1409392645) (lf 86871082516496) (lf 1409392645) (lf 1409392645)) (lf 468400752277372964) (lf 141300197744801) (lf 128108608659657)) (node (node (lf 9961593105864873598982) (lf 131951999451166) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4228259887) (lf 7969930299079227113608) (lf 4722875450107926216784)) (node (node (lf 1677893641) (lf 136351656640566) (lf 1677893641) (lf 1677893641)) (lf 33538661834789) (lf 5436416017) (lf 8658034801)) (node (lf 106113677910173) (lf 106115557138605) (lf 6376103969) (lf 3326247))) (node (node (node (lf 4764803079) (lf 139647641436176) (lf 4764803079) (lf 4764803079)) (lf 101716705222793) (lf 1614019) (lf 9150666052579048063176)) (node (node (lf 2951695242168969035784) (lf 15302156388) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12819226767) (lf 1794243) (lf 8892402629997261095088)) (node (node (lf 10404369013426366930962) (lf 16107724912) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 104465954168998) (lf 557076) (lf 1157564759124345024)) (node (lf 29140078370853) (lf 69823350956087) (lf 59930162274341) (lf 3309885))) (node (node (node (lf 40134925950983) (lf 136349643374616) (lf 40134925950983) (lf 40134925950983)) (lf 876603) (lf 1026932878649893058) (lf 132507057823917)) (node (node (lf 3556941843) (lf 100066832859176) (lf 3556941843) (lf 3556941843)) (lf 62125695672337) (lf 14832738501) (lf 1153058409375531192)) (node (node (lf 8117414157133615939724) (lf 136354743648356) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115288604825) (lf 6241869853) (lf 3326217)) (node (lf 6641602578041397330052) (lf 106115691372703) (lf 128108608413863) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 1335429) (lf 1335429)) (lf 127004935774343) (lf 35738221944865) (lf 62129454227497)) (node (node (lf 7379454313395251101828) (lf 10603487262) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686309) (lf 57729259970569) (lf 132507192058031)) (node (node (lf 253977) (lf 131953475846196) (lf 253977) (lf 253977)) (lf 132503030800529) (lf 16040845519) (lf 140754603065566)) (node (node (lf 4362346527) (lf 16913465464) (lf 4362346527) (lf 4362346527)) (lf 35738222026805) (lf 6376087583) (lf 3211553))) (node (node (node (lf 9463472261) (lf 98965710602256) (lf 9463472261) (lf 9463472261)) (lf 97318121824421) (lf 106115557105825) (lf 132506789404841)) (node (node (lf 96217938911367) (lf 11274616867) (lf 96217938911367) (lf 96217938911367)) (lf 3154436111) (lf 8560262142083443753096) (lf 4722875449008145956912)) (node (node (lf 101715094446217) (lf 109964048269376) (lf 101715094446217) (lf 101715094446217)) (lf 32988906012708) (lf 132505178595529) (lf 141304359002361)) (node (lf 88521223381137) (lf 139101174472877) (lf 70375053164624) (lf 3260715))) (node (node (node (lf 4765048839) (lf 10939990040) (lf 4765048839) (lf 4765048839)) (lf 6789194545579406164104) (lf 55530505183301) (lf 909419)) (node (node (lf 7674566190327676371080) (lf 1925155) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450033) (lf 5436448837) (lf 1007715)) (node (node (lf 120407060603027) (lf 125357748158536) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719541) (lf 16644776136) (lf 3187075)) (node (lf 55528088969221) (lf 69823216705591) (lf 486445941139210276) (lf 3244351))) (node (node (node (lf 22541666230281) (lf 10469269532) (lf 22541666230281) (lf 22541666230281)) (lf 1532077) (lf 5302198343) (lf 8855504637150434525356)) (node (node (lf 1677893637) (lf 125355600674856) (lf 1677893637) (lf 1677893637)) (lf 62126769446929) (lf 15906480269) (lf 13946306040904549089338)) (node (node (lf 4228128799) (lf 15772467302) (lf 4228128799) (lf 4228128799)) (lf 9150449853405433594024) (lf 6241755165) (lf 3244303)) (node (lf 8412526040113556504708) (lf 140200686117023) (lf 1071984270166769830) (lf 3293515)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (lf 6715398561535624495238) (lf 4722659250934311682080) (lf 66528037642313)) (node (node (lf 86321394720901) (lf 100066161770526) (lf 86321394720901) (lf 86321394720901)) (lf 11611185293) (lf 468418346611146760) (lf 140203773452463)) (node (node (lf 253971) (lf 105565330604086) (lf 253971) (lf 253971)) (lf 8855234388183685070992) (lf 1712209) (lf 140203706269886)) (node (lf 4362346525) (lf 11658630518499585654812) (lf 140202699612319) (lf 3227941))) (node (node (node (lf 11074117765) (lf 109960827043856) (lf 11074117765) (lf 11074117765)) (lf 128104984289447) (lf 141300197695649) (lf 132506789388489)) (node (node (lf 927837191354310790) (lf 12214255651) (lf 927837191354310790) (lf 927837191354310790)) (lf 4058562945784431820814) (lf 876635) (lf 141303419363561)) (node (node (lf 972865490711117960) (lf 15772155968) (lf 972865490711117960) (lf 972865490711117960)) (lf 846777897163456660) (lf 132505178579089) (lf 141304358969537)) (node (lf 1335331) (lf 139100905906333) (lf 70374918848544) (lf 3244337))) (node (node (node (lf 11208351879) (lf 105563317338136) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034123400) (lf 6778626117) (lf 1958123)) (node (node (lf 172051) (lf 16107462768) (lf 172051) (lf 172051)) (lf 35737416622097) (lf 7315497029) (lf 2072825)) (node (node (lf 33537319477269) (lf 131954818023496) (lf 33537319477269) (lf 33537319477269)) (lf 106115288719513) (lf 8255152219) (lf 3260675)) (node (lf 88255274378863047984037892) (lf 96111964126363120197550110) (lf 57731273252903) (lf 3227973))) (node (node (node (lf 79791760605869319544422404) (lf 100066027552796) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1925307) (lf 6912860231) (lf 62129856897103)) (node (node (lf 3556941829) (lf 131952670539816) (lf 3556941829) (lf 3556941829)) (lf 97318524493969) (lf 6376005711) (lf 16980484317)) (node (node (lf 122606218076303) (lf 139653412798566) (lf 122606218076303) (lf 122606218076303)) (lf 4228358203) (lf 138553297944780) (lf 3326229)) (node (lf 30239321546759) (lf 105015642808479) (lf 1908841) (lf 3293521))))) (node (node (node (node (node (lf 286725) (lf 3342691) (lf 286725) (lf 286725)) (lf 88859811084653856798556166) (lf 9371810785588751483038) (lf 66528037642343)) (node (node (lf 110510650499205) (lf 126454307012636) (lf 110510650499205) (lf 110510650499205)) (lf 7315267629) (lf 927851487757353094) (lf 69826438291503)) (node (node (lf 86321931657349) (lf 105565196386356) (lf 86321931657349) (lf 86321931657349)) (lf 97318390276241) (lf 7449862223) (lf 576530579479969886)) (node (node (lf 999903581552459918) (lf 2064491) (lf 999903581552459918) (lf 999903581552459918)) (lf 3959840795) (lf 6376087583) (lf 3326231))) (node (node (node (lf 1409359877) (lf 3342715) (lf 1409359877) (lf 1409359877)) (lf 22542605918217) (lf 141300197744825) (lf 108807751488355205353373736)) (node (node (lf 112711552966797) (lf 126454441230366) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488437388) (lf 128107668971721) (lf 62129856946257)) (node (node (lf 10256632915856673882118) (lf 12214689846) (lf 10256632915856673882118) (lf 10256632915856673882118)) (lf 3959873587) (lf 62127843418185) (lf 8658083953)) (node (lf 87045020344130017658339344) (lf 139101174472891) (lf 139652943691934) (lf 3227943))) (node (node (node (lf 1105927) (lf 131951059927056) (lf 1105927) (lf 1105927)) (lf 128104984289445) (lf 9445602264933595480224) (lf 136905372803241)) (node (node (lf 44533509398537) (lf 13422362659) (lf 44533509398537) (lf 44533509398537)) (lf 12819226791) (lf 1695939) (lf 141303419117745)) (node (node (lf 1269787) (lf 15302418532) (lf 1269787) (lf 1269787)) (lf 34088551858214) (lf 753732) (lf 141303956250817)) (node (lf 1351843) (lf 69823350956091) (lf 59930162520101) (lf 3195197))) (node (node (node (lf 40133315338247) (lf 10201423896) (lf 40133315338247) (lf 40133315338247)) (lf 385059) (lf 112713432342661) (lf 13429720636300764741676)) (node (node (lf 1220629) (lf 17046683683) (lf 1220629) (lf 1220629)) (lf 62125695672361) (lf 14027432133) (lf 1876149)) (node (node (lf 6936696433977169445004) (lf 15301697636) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288703145) (lf 122060556427418) (lf 3178761)) (node (lf 125906229469349) (lf 106115691405471) (lf 495453140528414758) (lf 3227975)))) (node (node (node (node (lf 1161947396767268868) (lf 3195245) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 127005338443943) (lf 35738356260897) (lf 57731273269289)) (node (node (lf 110511187435657) (lf 136349911810076) (lf 110511187435657) (lf 110511187435657)) (lf 4094009357) (lf 57729259987013) (lf 110621361574202983892762670)) (node (node (lf 3691192339) (lf 126455917625396) (lf 3691192339) (lf 3691192339)) (lf 132503030833297) (lf 14027448463) (lf 572024230268092478)) (node (node (lf 2214846489) (lf 136355548954736) (lf 2214846489) (lf 2214846489)) (lf 12685107355) (lf 8523604047) (lf 3277083))) (node (node (node (lf 2483200005) (lf 9663963152) (lf 2483200005) (lf 2483200005)) (lf 468396903785332744) (lf 106115557171377) (lf 128108608659625)) (node (node (lf 87420906365063) (lf 136350046027806) (lf 87420906365063) (lf 87420906365063)) (lf 3288719375) (lf 8560226109437932765320) (lf 4722875450107926216752)) (node (node (lf 2214797321) (lf 16912924726) (lf 2214797321) (lf 2214797321)) (lf 33538661834773) (lf 62127843385361) (lf 70926621089857)) (node (lf 88521357598865) (lf 106115557138589) (lf 6376005665) (lf 3162411))) (node (node (node (lf 2617368583) (lf 85772107743256) (lf 2617368583) (lf 2617368583)) (lf 128105521225897) (lf 1630403) (lf 9150666052578913616040)) (node (node (lf 114910844559501) (lf 15435874339) (lf 114910844559501) (lf 114910844559501)) (lf 16040583343) (lf 1925339) (lf 9445818464107209818288)) (node (node (lf 87421711769747) (lf 16644595832) (lf 87421711769747) (lf 87421711769747)) (lf 12752191671) (lf 778311) (lf 1157564758855909568)) (node (lf 55528357437477) (lf 35738356146207) (lf 486445941139456068) (lf 3326269))) (node (node (node (lf 22541666164741) (lf 16912678936) (lf 22541666164741) (lf 22541666164741)) (lf 10994736881380318609442) (lf 1026930679425286276) (lf 139104396091597)) (node (node (lf 29139004497941) (lf 105564391079976) (lf 29139004497941) (lf 29139004497941)) (lf 35737416572945) (lf 15906480325) (lf 8523833435)) (node (node (lf 8117414155484147122316) (lf 16913301604) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136902151184553) (lf 6241869853) (lf 3178765)) (node (lf 8412526040113757855906) (lf 140200686117047) (lf 131407143297191) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (lf 100617059360903) (lf 70922862567473) (lf 66527500738633)) (node (node (lf 24740957921293) (lf 10940039198) (lf 24740957921293) (lf 24740957921293)) (lf 12685025453) (lf 468418346611163204) (lf 140203907735759)) (node (node (lf 3691192327) (lf 136351522422836) (lf 3691192327) (lf 3691192327)) (lf 132504104607889) (lf 14966972559) (lf 140754603065534)) (node (node (lf 18143888220177) (lf 139654620758136) (lf 18143888220177) (lf 18143888220177)) (lf 35738222026781) (lf 8523604047) (lf 3244321))) (node (node (node (lf 10000343173) (lf 100065222246416) (lf 10000343173) (lf 10000343173)) (lf 128104447402149) (lf 141300197728433) (lf 136904835915977)) (node (node (lf 113810124955783) (lf 11275624488) (lf 113810124955783) (lf 113810124955783)) (lf 7449468967) (lf 647245) (lf 132507192107241)) (node (node (lf 119309428007061) (lf 125357211287616) (lf 119309428007061) (lf 119309428007061)) (lf 32988906012692) (lf 114912858284177) (lf 141304359002353)) (node (lf 106113677893785) (lf 139101174472861) (lf 51683221176352) (lf 3309867))) (node (node (node (lf 9597689991) (lf 92369177608216) (lf 9597689991) (lf 9597689991)) (lf 8560118009301034123428) (lf 6778593349) (lf 876643)) (node (node (lf 7674638256168252850312) (lf 1335403) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622121) (lf 6241787981) (lf 1007667)) (node (node (lf 120409073885339) (lf 126457259802696) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974313) (lf 16644776088) (lf 3195139)) (node (lf 29140078338053) (lf 69823216705567) (lf 1062977070777794724) (lf 3326271))) (node (node (node (lf 40134926016521) (lf 10940022812) (lf 40134926016521) (lf 40134926016521)) (lf 1925293) (lf 6912811079) (lf 9298226494919463764140)) (node (node (lf 3556974613) (lf 126455112319016) (lf 3556974613) (lf 3556974613)) (lf 91882494582086001678942224) (lf 8707854109071898083468) (lf 17249050861)) (node (node (lf 4228112411) (lf 131956831289446) (lf 4228112411) (lf 4228112411)) (lf 9150418326558640242840) (lf 6241755165) (lf 3293455)) (node (lf 1368103) (lf 105015911309471) (lf 127558852591782) (lf 3342667)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 576496490592469024) (lf 66528037642281)) (node (node (lf 95118293082253) (lf 105563719991326) (lf 95118293082253) (lf 95118293082253)) (lf 15906218149) (lf 119310502125765) (lf 140203773255855)) (node (node (lf 450579) (lf 13087719478) (lf 450579) (lf 450579)) (lf 8855301943827497320592) (lf 5436465225) (lf 2105473)) (node (lf 35736342700049) (lf 11658617006051033448476) (lf 140202699514015) (lf 3309861))) (node (node (node (lf 13221601413) (lf 125353990062096) (lf 13221601413) (lf 13221601413)) (lf 101716168335497) (lf 141300197630113) (lf 132506789388457)) (node (node (lf 1187857) (lf 12215148598) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 1486246157188972620) (lf 132507192074417)) (node (node (lf 972878685320454292) (lf 131954281152576) (lf 972878685320454292) (lf 972878685320454292)) (lf 1499191) (lf 132505178546321) (lf 141304358904001)) (node (lf 303139) (lf 9298023808194401697964) (lf 6913040483) (lf 3227955))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034107016) (lf 5167947781) (lf 1941613)) (node (node (lf 221203) (lf 16643981347) (lf 221203) (lf 221203)) (lf 62126769446959) (lf 5167947789) (lf 2040037)) (node (node (lf 3394471143134332141580) (lf 136352864600136) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 136902151184567) (lf 6241869851) (lf 3293443)) (node (lf 88255274414894044026257412) (lf 96114251527134608856891438) (lf 61029808365639) (lf 3260741))) (node (node (node (lf 92919001325703) (lf 105563585773596) (lf 92919001325703) (lf 92919001325703)) (lf 1053944579064430754) (lf 6912794631) (lf 62129856897071)) (node (node (lf 83417800140907063963435012) (lf 136350717116456) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030849705) (lf 7449747535) (lf 16980484285)) (node (node (lf 855771900802187406) (lf 16107044971) (lf 855771900802187406) (lf 855771900802187406)) (lf 4094124083) (lf 121510666272924) (lf 3211543)) (node (lf 56628540153895) (lf 140200551833775) (lf 62129454243941) (lf 3342673))))) (node (node (node (node (node (lf 155655) (lf 3211625) (lf 155655) (lf 155655)) (lf 88859811120685952352403462) (lf 9371806279240076607646) (lf 62129454243881)) (node (node (lf 92919001325701) (lf 10469859356) (lf 92919001325701) (lf 92919001325701)) (lf 4094009381) (lf 1035941177349128326) (lf 110621361578709332567834702)) (node (node (lf 99516339658901) (lf 13087703092) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833321) (lf 4058707078566841466894) (lf 576530579479969854)) (node (node (lf 1318945) (lf 2064619) (lf 1318945) (lf 1318945)) (lf 8254873627) (lf 778319) (lf 3162395))) (node (node (node (lf 2483101701) (lf 83572547584016) (lf 2483101701) (lf 2483101701)) (lf 26940786647049) (lf 106115691323553) (lf 132506789404901)) (node (node (lf 918828891648401540) (lf 10604077086) (lf 918828891648401540) (lf 918828891648401540)) (lf 1433647) (lf 128107668906121) (lf 62129856946225)) (node (node (lf 1253401) (lf 15772074038) (lf 1253401) (lf 1253401)) (lf 92484965266054652776169490) (lf 7583965261) (lf 70927023743041)) (node (lf 88521357631641) (lf 103916399665309) (lf 6376104017) (lf 3260711))) (node (node (node (lf 73735) (lf 136349106503696) (lf 73735) (lf 73735)) (lf 101716168319113) (lf 9445602264933327044768) (lf 132506789159081)) (node (node (lf 2951695233922430500872) (lf 13423108168) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11745419407) (lf 1794255) (lf 9445818464107210014928)) (node (node (lf 50029859676187) (lf 15436636262) (lf 50029859676187) (lf 50029859676187)) (lf 105015777091751) (lf 6174572564) (lf 1157564759124410608)) (node (lf 1368227) (lf 35738356211759) (lf 55531981545509) (lf 3244349))) (node (node (node (lf 22541666164743) (lf 15771828248) (lf 22541666164743) (lf 22541666164743)) (lf 483375) (lf 125907571875973) (lf 139104396091621)) (node (node (lf 1677893651) (lf 17046986878) (lf 1677893651) (lf 1677893651)) (lf 35737416605713) (lf 14832771277) (lf 2039929)) (node (node (lf 8117288054694580748428) (lf 15772450916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115288703129) (lf 1810525) (lf 3211529)) (node (lf 125905424130181) (lf 140200686117051) (lf 468430992672604198) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1106053) (lf 1106053)) (lf 100616656707719) (lf 70922862583869) (lf 66528037642341)) (node (node (lf 110512261177481) (lf 16912711708) (lf 110512261177481) (lf 110512261177481)) (lf 7315365933) (lf 40136939708425) (lf 140203907735783)) (node (node (lf 204819) (lf 12080472116) (lf 204819) (lf 204819)) (lf 106114751733905) (lf 16040714439) (lf 141304358887615)) (node (node (lf 35736342749201) (lf 16913399920) (lf 35736342749201) (lf 35736342749201)) (lf 104466222637210) (lf 8523603999) (lf 3326235))) (node (node (node (lf 4630683653) (lf 10939924496) (lf 4630683653) (lf 4630683653)) (lf 468400752277372936) (lf 106115557171361) (lf 136905372803303)) (node (node (lf 96217938927759) (lf 16912728094) (lf 96217938927759) (lf 96217938927759)) (lf 7449485359) (lf 8560262138234951729288) (lf 4169459615997977296944)) (node (node (lf 18143619751945) (lf 139650191573046) (lf 18143619751945) (lf 18143619751945)) (lf 29140480991253) (lf 7583965201) (lf 8658034753)) (node (lf 106113677910169) (lf 139101174472885) (lf 6241787937) (lf 3195179))) (node (node (node (lf 319495) (lf 86871619387416) (lf 319495) (lf 319495)) (lf 128104984289417) (lf 1613893) (lf 1925227)) (node (node (lf 114910844690577) (lf 15436374118) (lf 114910844690577) (lf 114910844690577)) (lf 16040452239) (lf 1053962173398220994) (lf 9445818464106941382832)) (node (node (lf 102815008792731) (lf 2064579) (lf 102815008792731) (lf 102815008792731)) (lf 12349530278) (lf 770118) (lf 1157563659344281792)) (node (lf 29139809902597) (lf 69823350956079) (lf 486445941139456036) (lf 3162431))) (node (node (node (lf 40133852209157) (lf 139648178307096) (lf 40133852209157) (lf 40133852209157)) (lf 1433773) (lf 1026932878448541828) (lf 139104396091565)) (node (node (lf 1946361877) (lf 13087604776) (lf 1946361877) (lf 1946361877)) (lf 62126769446953) (lf 13758931085) (lf 8523833403)) (node (node (lf 8117414157133615890572) (lf 139653278580836) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 136902151184537) (lf 761933) (lf 3244301)) (node (lf 8412490009117514285188) (lf 106115691307167) (lf 130857454854342) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 576496490592567344) (lf 66527500738601)) (node (node (lf 9887652997286160605188) (lf 92369580261406) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 15906250925) (lf 468414498119122952) (lf 140203907735727)) (node (node (lf 204807) (lf 16912908340) (lf 204807) (lf 204807)) (lf 7084346957107568115856) (lf 16040714383) (lf 140754602934462)) (node (node (lf 2214830105) (lf 17047715966) (lf 2214830105) (lf 2214830105)) (lf 35738221977645) (lf 6375989279) (lf 3293473))) (node (node (node (lf 11074084997) (lf 105562780467216) (lf 11074084997) (lf 11074084997)) (lf 101716705222823) (lf 106115288670369) (lf 136904835915945)) (node (node (lf 113811198828687) (lf 12080021539) (lf 113811198828687) (lf 113811198828687)) (lf 7449600047) (lf 745551) (lf 132507192107217)) (node (node (lf 119309428007049) (lf 126456722931776) (lf 119309428007049) (lf 119309428007049)) (lf 29140413874196) (lf 132505178579145) (lf 141304359002305)) (node (lf 106113677893777) (lf 103915996946589) (lf 70375053164576) (lf 3326251))) (node (node (node (lf 11208302727) (lf 98966247473176) (lf 11208302727) (lf 11208302727)) (lf 8560081976655523119240) (lf 4899512325) (lf 1007723)) (node (node (lf 7674638256168252833928) (lf 1925283) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941189333009) (lf 7315529805) (lf 811059)) (node (node (lf 981886983818403986) (lf 13422649416) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107974297) (lf 1794139) (lf 3227907)) (node (lf 55528894341157) (lf 69823216672815) (lf 1892455) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 92369446043676) (lf 40134926082057) (lf 40134926082057)) (lf 1433763) (lf 4899528711) (lf 1957999)) (node (node (lf 1946329093) (lf 11275165736) (lf 1946329093) (lf 1946329093)) (lf 91882494649641645491191824) (lf 1695823) (lf 17249050845)) (node (node (lf 3468267126628559306766) (lf 136354877866086) (lf 3468267126628559306766) (lf 3468267126628559306766)) (lf 9150449853405299277976) (lf 139103053766813) (lf 3178773)) (node (lf 30239724216359) (lf 140200551866551) (lf 1071984270166769830) (lf 3178833)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 8486322024707295297670) (lf 576496490458251296) (lf 62129453998121)) (node (node (lf 112710479126669) (lf 13087522846) (lf 112710479126669) (lf 112710479126669)) (lf 12684992653) (lf 119311039013063) (lf 8855513644349823500462)) (node (node (lf 253959) (lf 109963377180726) (lf 253959) (lf 253959)) (lf 3691421747) (lf 62127843434569) (lf 70927023808625)) (node (lf 2214797329) (lf 11658630518499183001628) (lf 139652943790286) (lf 3326245))) (node (node (node (lf 11074183301) (lf 126453501706256) (lf 11074183301) (lf 11074183301)) (lf 128105521160359) (lf 7121298999747529801888) (lf 136904835899593)) (node (node (lf 44531361898505) (lf 12885426211) (lf 44531361898505) (lf 44531361898505)) (lf 12819243183) (lf 1695949) (lf 141303419363537)) (node (node (lf 972878684850651272) (lf 136352327729216) (lf 972878684850651272) (lf 972878684850651272)) (lf 4228309043) (lf 1080978823360118984) (lf 141304224751857)) (node (lf 319523) (lf 1564735) (lf 13060772241828668530722) (lf 3277107))) (node (node (node (lf 13356032135) (lf 109961363914776) (lf 13356032135) (lf 13356032135)) (lf 385069) (lf 6778560517) (lf 62129722662989)) (node (node (lf 417811) (lf 16644333688) (lf 417811) (lf 417811)) (lf 62125695688721) (lf 7315628109) (lf 2039989)) (node (node (lf 86322065875085) (lf 16913072200) (lf 86322065875085) (lf 86322065875085)) (lf 101717107875993) (lf 549490837760466970) (lf 3318163)) (node (lf 99517413531813) (lf 96114251527134608856825886) (lf 56631493189671) (lf 3293509))) (node (node (node (lf 110511187370119) (lf 13087506460) (lf 110511187370119) (lf 110511187370119)) (lf 1417261) (lf 12027736546106405347334) (lf 69826572574799)) (node (node (lf 86321931657363) (lf 16912810024) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783057) (lf 6375989319) (lf 1153060608667254972)) (node (node (lf 999887088878043278) (lf 16108052592) (lf 999887088878043278) (lf 999887088878043278)) (lf 8254890043) (lf 1826911) (lf 3227927)) (node (lf 56627600613383) (lf 140200551833759) (lf 66527500755045) (lf 3318163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bca4ccc4a50a7d 0x11d42a746f38cae 0x11ec2c3854e9337 0x248c3028928933b) (w 0xf9c1f8827c933f 0x268631c84ac87cf 0x5b24d1c0f50669 0xd420b6c4ef09d6)) (q (w 0x9f41fe87150592 0x269637f83a90776 0x9b41eb81f70689 0x1d643cc87b103b6) (w 0x343a887570ea6 0x8f411c843e934f 0x26a616780b8847b 0x1c1e39386790e0d))) (q (q (w 0x40e0a6810302c9 0x87e1628347043d 0x23b21a3c8150f4d 0x242a3d3c93f06e2) (w 0x26ae48989170cce 0x26b636f86e31325 0x26be1b4836711d9 0xf961f283ef04f9)) (q (w 0x24541f7c6db122d 0x26ce1b787a69363 0x1cee39d87331281 0x1cec4cb87411285) (w 0x26cc1b588fc8e77 0xfcc0be47418f4e 0x26ce39785b88f4f 0x1ac24dac7230e11)))) (q (q (q (w 0x1cdc49f49b78c0a 0x26e639d8993132a 0xfb44ddc68f0e29 0x226c45288b11156) (w 0x26fe1ff8348937b 0xd324e0c6490dd5 0x190449a49c387fe 0x21824e2c8ed1266)) (q (w 0xd7c48d49c78c82 0xdac47549c991da 0x216a4e4c9c906b6 0x272442c885506b2) (w 0x27364e1886e9397 0x21624e7c2110be9 0x270c48d49cd939a 0xdb443549d19286))) (q (q (w 0x1d063a0885510b6 0x1c223d3c1af0f4d 0x207c3c449d38796 0x27560da88708f13) (w 0x5f24ebc77d0249 0xc0c13e49d9834e 0x21f41b5887693b7 0x277e0d3817e93bb)) (q (w 0xfba4f0c31f066d 0x1b4c2e843ef8dbe 0x279633386fe93c7 0x23a23afc75f0f05) (w 0x1e0e4d7890506d6 0x12f43da87ff0fe5 0x1b6c48a49af84da 0x140c2a749e78dc6))))) (q (q (q (q (w 0x27ae188844093d3 0x111a4f6c1df0675 0x1eda4f7c1af07e6 0x223a3dbc26d0ec6) (w 0x83c1a449f18dc6 0x17424fac3eb13e7 0x206c3bf49f78dae 0x27e60d388968eff)) (q (w 0x27ee474835f1205 0x27ec1b4835711d5 0x21dc1af887a93f7 0x12bc27284b093fb) (w 0x1e163b1878493ff 0xa4c13e4a01824a 0x237c4a680209407 0x23dc1af8924929b))) (q (q (w 0xd7c1b8892a940b 0x15e433686fe940f 0x21a430788609413 0x28362c489b29417) (w 0x9f2507c2090691 0x71c12c4a1187ee 0x197437f4a13838a 0x285e3768708942b)) (q (w 0x2866509864711b5 0x9b250dc6670d91 0x84c12d47b58f6a 0xa4c18e4a1d8c72) (w 0x2886108834e943f 0x96c12c83fd143d 0x159250fc2110692 0xc1c12e4a2382a6)))) (q (q (q (w 0xc0c0ef825c944b 0x19bc18386d0944f 0x225444f80209453 0x97414e86c8913f) (w 0xc4412d429d8c8e 0xed42244a2b8c8e 0x74419c4a2d836a 0x28c6046813a945f)) (q (w 0x50a519c3cb0689 0x64c4274a35820a 0x28e61e8841c946f 0x206c3ab4a3b8326) (w 0x28fe00687b1147b 0x12f40068a3d0fdd 0x290618f8332947b 0x153a521c81b0fdd))) (q (q (w 0x1b6c4364a458b12 0x29260d185ba948f 0x34a525c31f0689 0xeec13e4a4d813e) (w 0x7442e84a4f8752 0x1d863b1876094a3 0x184c3b1c1d10455 0x29561e58a4a94a7)) (q (w 0x15c452bc0f90a91 0x74430c85d094b3 0x29761f1844294b7 0x297e49a84551265) (w 0x1b242848671099d 0xf92530c44d0d9e 0x6ac22484470762 0x299629785b894c7)))))) (q (q (q (q (q (w 0x21e2533c4550a89 0x1d5c0064a6981de 0x13a433a47578eb2 0x60233ac6c90d9e) (w 0x11544854759829e 0x1edc40c4a6b9212 0x248422a891e94db 0x29c6106827c94df)) (q (w 0x29ce294861f0931 0x9b251fca3f04d9 0x1b5c1a247b18f62 0x1fbe3f784bc94eb) (w 0x9f253bc3a104f9 0x12521d3c3b7074e 0x263a53cc4550c22 0x264253dc7330e72))) (q (q (w 0x1cfe53d89970e7e 0x29e253ec1510ac9 0xbbc5294a7f8a52 0x2a0e07a83369503) (w 0x29ca534c0f514d1 0x1b543844a7380ee 0x2a1e2b78544950b 0x1d463a987510019)) (q (w 0x1b741f781d112d9 0x2a261f5843e8ea7 0x265a545c5710a91 0x153c522857f0e36) (w 0x265c1ff85ed08e2 0x24b408988af148a 0x16da546c4710232 0xfb438a4a8f8ae2)))) (q (q (q (w 0x291e5468a469523 0x2a360de81c11505 0x291a549c4711489 0xf145364a478db6) (w 0x1c1438482b70d12 0x2a561ff871a94db 0x4c254bc6e90699 0x186411640f181e2)) (q (w 0xc1406b4a9983a2 0x20743c34a9b813a 0x2a761fc871a8f0f 0x2a7e48d821111d9) (w 0x265a550c6d50669 0x115424a4aa3948a 0x202c33185290c32 0xccc3f5828f103a))) (q (q (w 0x15a42b786d7097a 0x18642a28a5b0ba6 0x23fc4b6875308aa 0x1b6c36e898512be) (w 0x17c226848509ee 0x296e23883ef0422 0x7d45408a450e75 0x1cec522873e8e77)) (q (w 0x1b6c36e88ff12da 0xfbc23885510dd6 0x17ac52383630422 0x5440b445eb94b6) (w 0x291e238854e8e77 0xc7c0fa83bf0689 0x291a552c92d14b7 0x2a9438d8aa78afe))))) (q (q (q (q (w 0xfbc2f586db1546 0xef22f5c5ed08e2 0xb1c05c438d871a 0x29de1d58a76877b) (w 0x21b4551c1191259 0x16641e88708954b 0x2aae1b1834c9553 0x2ab619b86d70b9d)) (q (w 0x13a636784e90d91 0x29da05dc2c70175 0xb1e223844305fe 0x1c12557c0af01a9) (w 0x9cc2024ab18cf2 0x2740b7427384de 0x2ace34d827c880b 0x29da55ac4550a95))) (q (q (w 0x9f255bc3af130e 0x152a55cc3a30762 0x274444e4abb94be 0x17c1a749d18226) (w 0x2afe28786a0957b 0x2b063418685135d 0x111c22483e91571 0x9f455c8a5c9587)) (q (w 0x2b16561830b0602 0x2b1e4ac864312fd 0x110c224830b07c9 0x2b2e23885f89593) (w 0xd60a080350279 0xf94566c2bd088d 0xf92567c3ab14ee 0x2b4622184490612)))) (q (q (q (w 0xf9417f80af05a1 0x2b441d58a77159e 0xfa4185827c85a3 0x2b3e221844907c6) (w 0x9f2569c4710be9 0x53c1c74ad587c6 0x2b661f6834a95af 0x5a256dc6770bdd)) (q (w 0xafc5014add829e 0x280e02c85f4857f 0x3256fc2c30e29 0x185c4b447618ec2) (w 0x8641a74ae18c3a 0x24a409088aa95c7 0x28461fe8a1095cb 0x1c54573c2c90695))) (q (q (w 0x16f42f24ae987fa 0x2bb61df834895d7 0x2bc63858aef83ea 0x179a579ca110699) (w 0xfb41a64af58b7a 0x1466058851895ef 0x2be642482f1131d 0x2bee02b805b01a1)) (q (w 0x2bf61d983a504f9 0x2bf256dc47115b5 0x1c8c51c4adf95be 0x12f452187da9473) (w 0x4844964a4388c2 0xfe438b4aff915e 0x11544b64b0184fa 0xa6c0f74b0392be))))))) (q (q (q (q (q (q (w 0x145c4d441ef8076 0x2ee02d80ba9353 0x7ba1dec05b0779 0x113424341ef838a) (w 0x1a7e32d869e890f 0x11aa242c44d0909 0x112c237446b8896 0x112e225846c88df)) (q (w 0x87210dc1c70435 0x196c350421d838e 0x19ce32c867288db 0x7c20f5c1c503d5) (w 0x7140f941f1838a 0x7b60e281ec83e7 0x1d4a10fc1c7043d 0xd4c57b46a18db6))) (q (q (w 0x2c161ab89c28ea7 0x2afa15fc1c5057d 0x19443324abf8cb6 0x198e32886628ccb) (w 0x81a101c1bf0405 0x6fc1024207837e 0xc9e0e08326840b 0x1a32345c6530d15)) (q (w 0x194c343468d8ca6 0x1a2632986888d0f 0x76a2dfc6550b7d 0x6f40ee41db837a) (w 0x28760408a1c83bb 0xa72513c365144d 0x9d4530429d860e 0x274608c89d094c3)))) (q (q (q (w 0x27a2568c1b115a1 0x10d456f49e98b2a 0x2b063298ac0886b 0x269a168c1b105a1) (w 0x1d7400649a7837a 0x1d563aa800c8ebb 0x9b2006c75b0019 0x1ebc136475b8f5a)) (q (w 0x9b63d9826c8f5b 0xc9a3d7c7bd064d 0x1f0419347b38f7e 0x1ef63f584bc864f) (w 0x12f23dfc7ed0979 0x1fcc25e47c18fe2 0x12f63fa84bc8fd7 0x16fa3f6c8050b7d))) (q (q (w 0x20042df47f19006 0x1fce41086f28b7f 0x1bca3fac8250de5 0x20743e746f39046) (w 0x1e8640e87a08f9f 0x1ef23adc81d0eb5 0x20742df47bd903a 0x1f1640f87c48b7f)) (q (w 0x1d52400c81f1019 0x207c3d64755903e 0x1efe40f87be8f5b 0x1e6a3bcc81b0ef1) (w 0x206c3d2479b9036 0x1f6e40d87da8f4b 0x1eba3f2c81b0fc9 0x20543ee47af9036))))) (q (q (q (q (w 0x3640a800c8fbb 0x1f02136c81504d9 0x1ffc3b447c1902a 0x1dd63ff87748ed3) (w 0x1f7a3cbc7ff0f2d 0x1ffc3f347df8ffe 0x1fee3ff87fa8fcf 0x1faa3aec7ff0eb9)) (q (w 0x1f5c3ea47eb8ffe 0x1e7e3eb879e8fab 0x1eaa3c7c7d70f1d 0x1f5c3b547ab8fae) (w 0x1dee3eb877a8ed7 0x823e6c7d70f99 0x131401047d79292 0x11362268020898b))) (q (q (w 0x82260c4c10041 0x23bc01044cb8996 0x200e4a280208fff 0x82402c9310041) (w 0x2544010480d929e 0x206e4a58020902b 0x8240ec91d0041 0x2174010481f928e)) (q (w 0x208e48380209043 0x82412c8390041 0x7c267402190fe 0x20e646184ce803f) (w 0x133a00ac015099d 0x235c41c401b8036 0x1f5e46b87d6899f 0x1fb241cc35913e9)))) (q (q (q (w 0x70c3f847ed8386 0x16fe0e185be8fe3 0x200a3ffc8b50ffd 0x230440248039196) (w 0x2036471880c900b 0x206a40ac8e71029 0x22f440e481b91b6 0x207e467881e903b)) (q (w 0x208a410c8531041 0x20bc41248239172 0x8643a8020904b 0x2ab221ac4210869) (w 0x7442e9482f83a2 0x7444fb833290bb 0xc8c1908a3e90ff 0x230e19c8335039e))) (q (q (w 0x5400d801f1299 0x2bc457548ef9306 0xa4c0f949078cf2 0x84c31c8a1d04b2) (w 0x24c618f8334923b 0x26ba4a2c399083d 0x1744328828509b6 0x11d448649478b9e)) (q (w 0x1a3c36449499212 0x11544b0494b8c66 0x484494494f92de 0x27d6179841c92a3) (w 0x183c48549f78e5a 0x183c4c84aad9226 0x183c4944adf92de 0x18544b74af19242)))))) (q (q (q (q (q (w 0x18544504b0792c2 0x186c4a94b099146 0x183c4c74b0b8c1e 0x183c4ba4b0d92da) (w 0x18544af4b0f8bfe 0xfdc15f4b1192da 0x18cc12d82590696 0x8442f843f78422)) (q (w 0x111a58ac68f1627 0x10d657e843507e2 0x110c17f830915a9 0xfa42234ad58892) (w 0x10d621a8442962f 0x7be19d81ef02dd 0x16ea58cc5290935 0x7fc51f4b1b8a4e))) (q (q (w 0xbfc13e4b1d83f2 0x4343ab42ff8612 0x2c7e1df843e821b 0x16f433c81fd0bc9) (w 0x285e2c18a169643 0x2c8e29085270979 0x2baa06ec0dd0291 0x16142db414983fa)) (q (w 0x2c962bf87128b0b 0x2c9e32886530d59 0x2ca60df81bd0455 0x211a595c5690979) (w 0x2cb646f898305fe 0x2cbe45181b11079 0x2cc63f588110cc9 0x25aa599c3eb0699)))) (q (q (q (w 0x151259ac61d0c26 0x160c2db4b378ad2 0x8aa59dc5691673 0x285259ec5c7040e) (w 0xfcc44d4a158ace 0xfb44584b3f925e 0x161259fcb3f07d6 0x15ac59c45858ad2)) (q (w 0x7c4024b399646 0x1aca5a0c0150036 0x26c06b4b438b96 0x1bbc2b789ae968b) (w 0x1c2c38485b30cfe 0x115424d4b47942e 0x20525a5c0771693 0x2d364c580150036))) (q (q (w 0x2d3e04d808501ad 0x11125a8c7370e2d 0x1bbc1ed4b5387e6 0x14d406b4b558faa) (w 0x21604d8085002a 0x1c225abc3530699 0x173c46443d587aa 0x4325acc1bd0386)) (q (w 0xc9436c410d822a 0x2d6e29e8b4e822b 0x2d7615582af0e15 0x19443de880b0cc5) (w 0x2d4a5b0c28516bf 0xbc2e94b538e7a 0x14c43de87f696c7 0x2d9e142866296cb))))) (q (q (q (q (w 0x1c5a5b4c7350e25 0x1a3c3894b6b87fe 0x2dbe32a85ce96db 0x8b25b8c6d70bcd) (w 0x2d4a5b9c1bf037a 0x6ac5a94b758362 0x2de602885e696ef 0x2dee15782a915d5)) (q (w 0x2df603680f30261 0x178a5bfc5bd0b9d 0x223a27fc4ff0a0a 0x2de25c0c3af075a) (w 0xbc2e84b79809e 0x135c5b34b8383a6 0x2d8e0e98b6289af 0x24b448d87431251))) (q (q (w 0x136426f85d2970b 0x1fbc0738756970f 0x2e2e26f8b609713 0x19445b387b71025) (w 0x195c3298704971b 0xf1437789b4971f 0x2e4e37189849723 0x2e5639a87371279)) (q (w 0x2e544a187431321 0x250439e8996972f 0x17325cbcb97131e 0x1b8c4704b9989be) (w 0x18c429e86ca9737 0x2e7e2de8b78973b 0x12625d0c53d0959 0x13f43824ba380ee)))) (q (q (q (w 0x2dba5d2c58d0b72 0xb41164b6f8ca2 0x7c00d8802974f 0x134c2a24ba9802a) (w 0x1c6c347874e9757 0x18c42564bad8e2e 0x2ada5d8c53d175f 0x107a5d9c3af11c6)) (q (w 0x24ec5a04bb58e5e 0x2ede39789409683 0x17325dcc3cd0839 0x10a5ddc6510caa) (w 0x7d41a84bbd89d6 0x2f061f98716977f 0xb843da4bc38e7a 0xf3c20e4bc585aa))) (q (q (w 0x1a4c10b85f0978f 0x2f2e50887169793 0xf145e6c6ef0e11 0x15dc4774bcf935e) (w 0xf9c38a4bd18af2 0x11125e9c73d0616 0x179a5eac3150362 0x16f430181490a02)) (q (w 0x14dc4774bd783fa 0x15cc5b24bd98a66 0x1a4c2fb456b8ad6 0x42c5be87568ae7) (w 0x1ce45b6410b8222 0x16342c187ee8223 0x262c00f8b4c8b07 0x2f6e10e834e969b)))))))) (q (q (q (q (q (q (q (w 0xb4416382cd14ed 0x9f20d8c1b115a2 0x16e2163c30b0602 0x1c4c4c542d18a56) (w 0x6c40d4a778cb6 0x12ba5eec97f003e 0x86a5efc9ff08de 0x2f862fa85ef0592)) (q (w 0x2f8e25880390951 0x5ba5f2c46f0951 0x1cc44c74be78af2 0x1c525f5c94117d3) (w 0x2fbe34b8bed8802 0x95a5dcc2db1771 0x13fc2dc4bf18392 0xf1c100834489ff))) (q (q (w 0x13f427c85e28403 0x1a3c36544ff89fe 0x18cc58a4bf38c66 0x117c0798546962b) (w 0x17bc2f585f08a8f 0x343c081248bd7 0x2fde0cd8a8e97eb 0x6040bf82cb0171)) (q (w 0x2fee37188fe97f3 0x10d25fec2970635 0x2ff437f443587da 0x2bf41638b1697fb) (w 0x2f4a567cacf074a 0x115424b4bd38d1e 0x280e02b8a0297ff 0x30061a78057027d)))) (q (q (q (w 0x300e479860f11f5 0x87221ac7370869 0x17b602f82c90bda 0x2b3a602c7370e29) (w 0x14a42dc4acf8e86 0x302629785ba980f 0x163c605c6790e15 0x146c2564c0d87a2)) (q (w 0x1d443ec8460981f 0x1a0437789ae9823 0x153c38587090a02 0x30561d8843e9827) (w 0x16e260bc3f30885 0x4e260cc1930b16 0x2b9a60dc1050106 0x6842db4ae7859a))) (q (q (w 0x307e289869e983b 0x298a610c21715b1 0x1d8217fc3a305fe 0xe8e25e810f022e) (w 0x19fc23989e90a0d 0xbfe17f8ad08a0f 0x110c38c82c31571 0x2b4653181ab07e6)) (q (w 0x1ac2611c4550ba1 0x15642a44c2585e6 0x6fc0e08344984f 0x28d60438a349853) (w 0x30ae2c4872917ed 0x60a616c6970e31 0x17ba617c719059e 0x30ce34c8c318902))))) (q (q (q (q (w 0x30d61b481e50675 0xcd261bc2330be1 0xed437f4c3981f2 0x2f0639b8bc09877) (w 0x27ba61ec3111459 0xd9419d4c3f8622 0x167438c41e583ca 0x2f8c5f24c418d2a)) (q (w 0x28c60d68a3097cb 0x310e0d6808b0271 0xdbc622c1b50279 0x3126176841c988f) (w 0x96a625c31304ad 0x10fa626c07d06d6 0xc7c36c4c4f87ca 0x314e1e5841698a3))) (q (q (w 0x266a62ac2ef0d61 0x27c06b4c578b12 0x316e29986ce98b3 0xd3a62ec73517dd) (w 0x96262fc21106be 0x1fc0a04c618422 0x31961ad8ace98c7 0x319e01c8041027d)) (q (w 0x17d42f8850f0909 0x31ae048814098d3 0x81a636c383082d 0xa6c0f54c6f8f4a) (w 0x31c61c1841883d7 0x11ba639c3ff06a1 0x13b62548be309da 0x28fa5f1ca110e29)))) (q (q (q (w 0xd1410083c101b6 0x31de161846c98eb 0x276a63cc47b1489 0xbf436449db85f2) (w 0x31ee37f8a4f0d26 0x31f610682fd04b5 0x12cc2878059090d 0x12142f9450f8952)) (q (w 0x137c2ac84bc98ff 0x17de34785f69903 0x80a641c72514c9 0x32162f185e7056a) (w 0x1462643c3611381 0x1f241cd45198a6a 0x322615b837b04da 0x322e24c812d0b71))) (q (q (w 0x32360d181931055 0x1bfa51bc1a1146d 0x1d82647c3b50e86 0x2082648c0eb01f6) (w 0x219c00a801b003e 0x182430d89749043 0xe2e1c5827c9927 0x2f764bf801517b9)) (q (w 0x16e264ac72f0b6d 0x32662958c978322 0x4e409e808d0aa5 0xc8c0188bf49937) (w 0x150c19a8339063e 0x327631689ce97eb 0x327e3da81230eb9 0x328616785170d3d)))))) (q (q (q (q (q (w 0x1bca651c4f908fd 0x3040bb4ca58fd6 0x20b451c83d10296 0x1f040d986f30f1a) (w 0x13e426a88730fd6 0x306464a8a8f0b0a 0x2c0e086d90a9e 0x162c46882690386)) (q (w 0x28e623a85e68f1b 0x308a653c1c3037e 0x1072611c1c3037a 0x83c1a74ca9877e) (w 0x198c40087669957 0x174461184db00f2 0x2ca2400c8c916b2 0x144004c2385e2))) (q (q (w 0x9840e181bd0012 0x20062c485b8800b 0x32b62c4819f0b71 0x205a657c3bf0699) (w 0x2e9434485310ff6 0x26cc2db84d50e0a 0x2ca23fdc5890342 0x110a5d2c61d05de)) (q (w 0x1dac03c4cb1835e 0x26cc0d1882c9967 0x2d6265ac51b0a7a 0x32d4363865d0cce) (w 0x19dc2a688c50c8e 0x6fc2f285e7194e 0x16243854b598386 0x32de3e5839c994f)))) (q (q (q (w 0x30a265cc1df04a9 0xda46214cbb877e 0x15ce1068572997b 0x4c2627c1af189d) (w 0x122c2d94195832a 0x33061698b28997f 0x17aa62dc69518b5 0x1b844644cc38d1e)) (q (w 0x2e6c54688b6998b 0x331630b8cc4951b 0xd6c2228cbb1175 0x22fc4398a2d036a) (w 0xb4c1c8841501f2 0x33145948333066e 0x22dc0e088e1037a 0x1c7454688511736))) (q (q (w 0x22ec2078a4a882b 0x6fc1b5835f117e 0x110a65dcb9b116e 0xefc20788bf036a) (w 0x276a207c3910e3a 0x6ec51681b514ba 0x1cbc45f41bb91a6 0x103c61488bb0376)) (q (w 0xe4407c88731976 0x6f40e08333066e 0x1c745cd88b711c2 0x2a3442884151166) (w 0x13cc15186728377 0x10560488138881f 0x4f409c80910aa5 0x18c662822c89e7))))) (q (q (q (q (w 0x22cc09c81bd037e 0x19ce46e88e109e6 0x162c2c08a010fe9 0x9a400580090b12) (w 0x13bc370846e8013 0x15142b3816f007a 0xbb4002400b889e 0x17ec31d8b731652)) (q (w 0x153c65a8471095a 0x214409d85530012 0x1646e8ba511b2 0xbb4462808d1059) (w 0x18c11682290c42 0xd6c45f800b000a 0x1b6447081bf067a 0x6f419983910386))) (q (q (w 0x22dc52c88730ce6 0x237454688511736 0x330422240058382 0x6942dc4009998a) (w 0x236430e8b231846 0x162437680090e86 0x1f343e7879707be 0x4841cd87c30f96)) (q (w 0xdcc6148409077e 0x98445980051176 0x2384468826904ca 0xccc1c881c30db2) (w 0x22dc52c8673037a 0x2a3442881bb1736 0x3292002c1c111ba 0x16e42ad856f0a42)))) (q (q (q (w 0x264688269192a 0x1f0401ec56f1635 0x242c385810fe6 0x2d62004c8d104d2) (w 0x1b8446688c90bfe 0x2446c87351376 0x29541df840d11ca 0xdac45d88bf1852)) (q (w 0x19cc199800506be 0x1b6447081bd037e 0x2a3442881c30382 0x2e6c45b88dd0376) (w 0x22fc3c68892800b 0x260c381b5034e 0x22dc0de81c1066d 0x2400280e51736))) (q (q (w 0x21440dd8a5910e6 0x23745cd88b7151a 0x11843ee87c8800b 0x1b6c00240098736) (w 0xdac658400591c2 0x6f634b8afc8377 0x1b620dfc2fb155d 0x68464a41c18dda)) (q (w 0x13e452241c38b12 0x98628d89b28453 0x2852132c62f1985 0xed450442698722) (w 0x1e361ad8ac48ce7 0x26ea26bc6a909ad 0x1d0c33947978e6a 0x1f062ff8af48ce7))))))) (q (q (q (q (q (q (w 0x2dd23e7c5ff173d 0x18cc63e482d862a 0x21ce3288c8090a3 0x2c822b9c6330ae5) (w 0x17fc5bf48938c0e 0x22de3938c0c9167 0x247245dc18f1771 0x18645a548bf801e)) (q (w 0x23263288b30918b 0x141a0cec19d1891 0x18cc63d45078b2a 0x168c26385a4919b) (w 0x5263018148898f 0x2eaa040c081117d 0x1ca451d45a389aa 0x22fe3958c068b4b))) (q (q (w 0x2f7a283c51f0a0d 0x258a020c4af0082 0x211a28fc60b0c2e 0x20fa468c8fd011e) (w 0x2782469c83d0bfe 0x13bc0b548d983a2 0x2cac2a248dd89d6 0x148c28e806b1922)) (q (w 0x23860028495092e 0x23962b4856f0979 0x17fc48ec5bd14a1 0x1bfc207816e9403) (w 0x36c5bc8a3e881f 0xcdc19982ab06f6 0x7f418f8a4b0456 0xa0c1994a3f800a)))) (q (q (q (w 0x7f418f8a3f0456 0x28fc0128336947f 0x8b40a48653063e 0x28fe2de81fd0c06) (w 0x3042528c1d9066d 0x32444724a5d800a 0x2a360028a670a96 0x1c143ae86810f69)) (q (w 0xcdc36a83230642 0x2abe00286610b96 0x2bd61bd837d0689 0xabc1558a750bc9) (w 0x2c6e4b38ba894eb 0x30ea590c04f0bd1 0x2c144574b298e6e 0x245c436892d132e))) (q (q (w 0x2cc636b83369657 0x2d2e03e820f04b1 0x28f25acc6171201 0x142a7810f08f6) (w 0x6140d38156947b 0xad434641858306 0x1d443bb80fc96e7 0xda42794777800a)) (q (w 0x2e6e14081dc96eb 0x2e7e2c585891161 0x2c2c4b4861512b5 0x2e9634d85f29617) (w 0x263a5d4c69b0e35 0x6644384bab8e56 0x6444144bb99056 0x2aca5dccbb90316))))) (q (q (q (q (w 0x2092559c5f90cb6 0x210c00d8015003e 0x4740918776904b 0xd641a44c078232) (w 0xad43584c0d87d6 0x84456c4c118552 0x3d44174c2386b2 0x1ac414288c89853)) (q (w 0xa7c1c54c3b8d56 0x277c0b381690596 0x19844d7429f8302 0x142e885cf09b6) (w 0x1bb42c887048597 0x31ee3f4847e8717 0x125263ec5670a91 0xc844d14c818c2a))) (q (q (w 0x16e426a85b69347 0x29b60028a6c9963 0x2d1a560c0051581 0x144614b47800a) (w 0x2c760028b1c9187 0x1d424a3c005128d 0x140064751800a 0x1d560028754801b)) (q (w 0x1d5a3b0c0050ec1 0x143ae4757800a 0x1ed600287b48ebb 0x1ec23dbc0050f6d) (w 0x143ad47b1800a 0x1eb600287ac8eb7 0x2f3a136c00504d9 0x144d74bcf800a)))) (q (q (q (w 0x2f160028bc4935f 0x2e22085c0050215 0x145c64b89800a 0x436002810c971b) (w 0xe8a609c0051825 0x1463a43a3800a 0x32260028c8898eb 0x32425fac00517e9)) (q (w 0x1464f4c91800a 0x327e28e89ae800b 0x96a65ac0ff1299 0x7ca65dc07d041e) (w 0x23942db4cc184e6 0x3fc082894c998b 0x1d743d48204998f 0x21b41af892c9993))) (q (q (w 0x1ca40c984189997 0x1d743da4ccd87a2 0x2d9417389ae999f 0x5da668c5b91962) (w 0x18b42f840a98152 0x14ac4244cd38422 0x324425e4cd592be 0x173c26d866299af)) (q (w 0x33660e885bd123a 0x1e7266dc7510ec9 0x50266ec1db0eba 0x25b266fc1b30116) (w 0x16543854ce18dba 0x339629486b099c7 0x1b642a4855b1949 0x16042b485b6994b)))))) (q (q (q (q (q (w 0x1b6465387f299cf 0x19b429b86c68fe7 0x33ae3b084bc99d3 0x33b62bc85771041) (w 0x106420f83c11789 0x1474239849499df 0x33ce2948a4299e3 0x213a67ac0e50a91)) (q (w 0xfb41f988590242 0x33e60e8833699ef 0x9520dec1bd1809 0x5ba01bc25b006e) (w 0x29c2150c2a30542 0x29c62f982a3838e 0xccc19a802d19b9 0x1654239854e99bb))) (q (q (w 0x11dc64887ec99f7 0x1d544eb4cfd88ea 0x33fe06d877693af 0x34062c385810fdd) (w 0xd32681c2af0d11 0xe6461c4d0586c2 0x34262288cea9a0f 0x17e2685c6db130d)) (q (w 0xc4447c4d0d8422 0x183c30b8d0f92fe 0x3d409e88669a23 0x1bfc4c34d1381ca) (w 0x19642a48d158ace 0x109c2108d130852 0x344c2a44d178846 0x346637089869a27)))) (q (q (q (w 0x7d42f84d1b92ce 0x1b8458d864d14a6 0x196c169897f130e 0x23e426684c90986) (w 0x2d2458d4d1d9a16 0x14ac03a86c70c4e 0x347418a88250a82 0x10a432c865b11f2)) (q (w 0x256426684c30992 0x1942808a8c9693 0x193c24d8a7919ca 0x1cac68d84550a56) (w 0xc3c188882512fe 0x130c26482d31692 0x25646858983099a 0x188430d8d0e80cb))) (q (q (w 0x260c4ac80651693 0x196468a40659a16 0x8cc24e85d49a1f 0x196432d85f10bde) (w 0x1b1c24f85ee8467 0x8cc47c861d12fe 0x34444b38b4912b2 0x127e32c865b0bf6)) (q (w 0x7240e885d512cd 0x17bc0fa849d0456 0x127632c865b0be2 0x39468ac13910cd) (w 0x1bfc2b3854901ea 0x23e424e84a7130e 0x8e468a449d8cb2 0x15242f880f501ca))))) (q (q (q (q (w 0x18e432c86ff0ace 0xb4c24e89870cb6 0x127c21084270846 0x10a468589831a2e) (w 0x3944f0406580ca 0x17c2213c2250272 0x744118449d8c4e 0x196c1228c36893f)) (q (w 0x17c402f85ee848b 0x1b8c4c344a78cb6 0x219a68ac911186f 0x19468a4d1d820e) (w 0x1fbc3f2847e80cb 0x29dc1f985a08fcb 0x347e26684c91316 0x2442690c1d11a35))) (q (q (w 0x50268bcc371a2e 0x7f45254d2380c6 0x349e68589829a4b 0x34862fd8d210455) (w 0x15444ac8c571a3d 0x285c23e8cd69a53 0x2c6c22d8d1f148a 0x261c3708545133a)) (q (w 0x343c1df864f0a92 0x34ae26684c30992 0x347e69587211a3d 0x347a695c12319d5) (w 0x1944b984210852 0x34a268fcc371222 0x345c03289730852 0x19468f898280cb)))) (q (q (q (w 0x345e07a854880cb 0x1bfc37185671222 0x208421084290cb2 0x130c26484cd00ca) (w 0x1d0c4c34065930e 0x347e39b89868843 0x347c32d80650e29 0x34b60fe822e9a53)) (q (w 0x1d5c3d886ef0229 0x2bac2f3868508fa 0x8ac0e981cd023a 0x180c2de864f03fa) (w 0x179e1a68926822b 0x346c03282d3022a 0x456694898b11f2 0x1522697c119124d))) (q (q (w 0x261c37f85670256 0x7f4493835b1042 0xb4c0e8822b0462 0x196426684c90986) (w 0x10b421c88f90c06 0x45668a8d1b022a 0x3b619a80ed1111 0x26da216cc05130d)) (q (w 0xc3c41282d30a5e 0x19e426184cd0992 0x454188897f0e3e 0x260a08acd291316) (w 0x4564c381150db6 0x34a62f784a70909 0x13242668d2f1041 0x2a4c2f74d318986))))))))) (q (q (q (q (q (q (q (q (w 0x196c03287151316 0x17ba699c11512e6 0x17bc4b94d3588e2 0x34e61e980049a6f) (w 0x208263dc76118f5 0x130c26484cd0232 0x2c6c5298d149a77 0x2564318862b12fe)) (q (w 0x8ec47c822f00ee 0x132426182d303ea 0x17ec08a8973099a 0x1334410806506a2) (w 0x34cc69ec4c30992 0x74468a4d339a62 0x208469e8d2e9a7f 0x34f626184c9099a))) (q (q (w 0x4544b9865b0be2 0x34fe69f822a9a83 0x3504253834d0435 0x194699843904f2) (w 0x34ce08a89731a7a 0x196c2f882111a5d 0x25cc69e8d331a83 0x13242668821022a)) (q (w 0x9142ea4d338986 0x10cc6874d3d8cb2 0x15140728143087a 0x8cc69e844f0a96) (w 0x25cc699836b0122 0x1d424f4233822a 0x18c431389591636 0x133426484c30bf6)))) (q (q (q (w 0x342c3908982893f 0x196c38e87151316 0x196c2f84d4380ca 0x86c1ad834c9a8b) (w 0xc442f88d47894e 0x25cc699806504f2 0x23e26a4c65b022a 0x18744ac89670466)) (q (w 0x17ac4c18b491a22 0x2d2632d811512e6 0x25642968d350929 0x196c69e844f0466) (w 0xc3c412811512e6 0x8ce26184cd0992 0x25cc10984850bdd 0x3446264865b022a))) (q (q (w 0x16400781f304b1 0x9d468885f318fe 0x4544b984c90cb6 0x2d241198d3306d6) (w 0x1666a4897f0652 0x3840ab81050fad 0x22a40d7817d0272 0x351410889270242)) (q (w 0x16404880810172 0x9e4187836b0466 0x25cc699806504f6 0x2d2426484cd022a) (w 0x1661948d4912fe 0x1642f882791a8d 0x4544b980650cb6 0x3ac3aa40599a66))))) (q (q (q (q (w 0x9424480790ece 0x74446c864d0462 0x1a8c47c85fb0b82 0x55e47c81fb1a36) (w 0x72c0e783d71a71 0x8ce1158345023a 0x23e42fd864f02ae 0x1a8c18d80bd063e)) (q (w 0x49c13c827505a6 0xc5424f882482af 0x262c0ab897f093f 0xd6c1b78715124e) (w 0x130c32d82d30872 0x25cc03284cd0992 0x23e402c8d33022a 0x130c169849e82af))) (q (q (w 0x4544b984cd0992 0xed407c8888893f 0x17ec32782329693 0x39409c4233863e) (w 0xb4c213823298ff 0x127c18d81b900c6 0x9e413a805911f2 0x1b6218dc1571a66)) (q (w 0x1d744d387f10dde 0x7440e581cf023a 0x8cc0fd831b0462 0x17ec08a864f05a6) (w 0x8ce02c88f9063e 0x196c119842d1315 0x1c6c4c5423380ca 0x109e1a489268637)))) (q (q (q (w 0x55e03281570466 0x4e2119c65b0859 0x348447c442d820a 0x1640ab82d303ea) (w 0x3942e5833682af 0x17e42388139092a 0x14b44b9831f0cb6 0x1bfc2b385ba893f)) (q (w 0x127c0c3843d0866 0x8ec1268d330cb2 0x14b43598987049e 0xc3c412863912b2) (w 0x25fc6a182d30bf6 0x55c3168b1b0622 0x132426184cd00b2 0x8ec213811512e6))) (q (q (w 0x19402c8157049a 0x2a9c2f740599a2a 0x5c02e818480cb 0x18c431c8318802f) (w 0x17602c827904ea 0x22a208aca931315 0x12120abc41d0326 0xffc45444338992)) (q (w 0x196c2bf858b0e36 0x127e39a8986887b 0x10cc296c53d0d8e 0x196432d84a7022a) (w 0x9e413a83170632 0x196c2f7411580b2 0x2ffc4b34115822a 0x156427d8cea8867)))))) (q (q (q (q (q (w 0x153c24a80db09aa 0x193c22a854b0a8a 0x1214022843300e2 0x256447c84c908e2) (w 0x7d469f407192ce 0xb4c32d80710bf2 0x259c02e85fb11f2 0x9d418c81150c4e)) (q (w 0x314a038c27900b2 0x16244c541158e46 0x262c654871a8867 0x260c39782d30b12) (w 0x16449d865b0bd6 0x24440838cbc89ab 0xffc0fa89271496 0x196c38d85f1077e))) (q (q (w 0x219c4548433104b 0x6840c988431112 0x24ec26a81a30336 0x1252219c07100b2) (w 0x16244c58ab308e2 0x259c4bf84550a52 0x18b4319823b12b2 0x9d421985fb00ba)) (q (w 0x10ce038827b11ae 0x2acc23884551901 0x8ec13d88d704ea 0x18dc4c1862d12ce) (w 0x1c4319897f0a52 0x239226ac05d12b2 0x19fc34086610f6e 0x2e442d98ce50d66)))) (q (q (q (w 0x1cbc29484d51316 0x25644c1896712fe 0x17431b862d0c66 0x24ec169864f0bf6) (w 0x176219807100b2 0x17ca26ac65b1625 0x196c02e8433148e 0x2ffe54283449627)) (q (w 0x262c1e58b1303ea 0x1354493872f0866 0x1742f5898300e2 0x10ce02c893b0cb6) (w 0x244419d8d1d1111 0x292c1c8819b0342 0x7d411b8417083a 0x1c6c12285f1077e))) (q (q (w 0x1cbc26a89270866 0x196c02e85eb1306 0x1c402c893b05a6 0xefc1e5831a80bb) (w 0x2a9c02e42458cb6 0x1e8c14387ac8637 0x1b4c37682050596 0x274c027867f0d02)) (q (w 0x2ffc08a8b910e16 0x175c169864f0796 0x17ec02e857f0442 0x25fc396862d12ce) (w 0x260c02c893b0c66 0x343202ec0710c6e 0x1744c541158cb6 0x196c13a85f31566))))) (q (q (q (q (w 0x454493827b11ae 0x8ec2f7405d80e2 0xc6c038865b00ba 0x1b4c2a685e280bb) (w 0x181433c87070e16 0x24ec421831312fe 0x1c602e897300b2 0x31d218dc35f0691)) (q (w 0x75c0ec81230686 0x193c20b8333066a 0x1744b9831f05a6 0x25fa0ecc0591276) (w 0xb4c28d86c50d66 0x1c1e2b485488867 0x19ec33e80e50596 0x3344db85cb02de))) (q (q (w 0x12cc28d8433019e 0x9d44bf831d011e 0x164169864f04f2 0x1744b985bd0bfe) (w 0x33622a8959089e 0x2cec2388ac10bc5 0x210c4c584a90346 0x33418987350d8a)) (q (w 0x16449d86590dfe 0x1744b985bd0bfe 0x11544ac845b089e 0x210c28d8a48819b) (w 0x196432d83130d8e 0xd42067c0591276 0x24ec1e58927077e 0x3ec52849b780b2)))) (q (q (q (w 0x1ec4589c757154f 0x1f3c08e831f0402 0x24ec327831b124e 0x314e02e897300b2) (w 0x48c3d8811d1625 0xffc493831f0402 0x22a4038898b18a6 0x68c1cb839310ce)) (q (w 0x107420b81a10326 0x1744b982d30c9e 0x152a589c0591276 0x155408b8c91019a) (w 0x314c2b388e510ce 0x22244c384ff192a 0xe641cb8393081a 0x24ec373864f0722))) (q (q (w 0x25cc2de85ff00b2 0x262c38d857f00ba 0x196c58983bf136e 0x219a066cd1912ce) (w 0x7640d089270636 0x2c4c1df80cd083e 0x24ec1698d1912ce 0xd541a540cd80b2)) (q (w 0x314e3728966936f 0x173a066c0cd1a29 0x332640c287051e 0x349c02c893b0e5e) (w 0x180c0fe8762819b 0xc841918b1c9953 0x160e3ab8582997b 0x28ce0fe8b711465))))))) (q (q (q (q (q (q (w 0x24425b8c7610fd1 0x6a4648800b0772 0x11f444480e511ca 0x31e4615854b0a8a) (w 0x1d24327844f148a 0xc6418b853d0d8e 0x196c32c827904ea 0x25cc51d88a90e02)) (q (w 0x260c39180cd00ba 0xb4c02c893b1a16 0x12a404685548773 0xc6418b853d095a) (w 0x342c066827904ea 0xee654983b900b2 0x8c2672c4551239 0x315c4ac4d0d839e))) (q (q (w 0xee602e89730772 0xb4c1df83ff02ad 0x1c520abc0591276 0x196c3978157093e) (w 0x24ec13c82750632 0xee44c580cd00b2 0xd1436b8a389a23 0x249c02e8973077e)) (q (w 0x34762bf899a9473 0x249c0fe8a390e36 0x23e4305865b1a22 0xee44c5805d12e6) (w 0x336c03c4d11819a 0x10740d0812319b7 0x6841438bb49a43 0x48c3ab8cdb0f62)))) (q (q (q (w 0x47469083c1078e 0x1cbc05e82d30c9e 0x9e01380591276 0x196c688852d12b1) (w 0xc641dc898b0cb2 0x9d402c80cd062e 0x1682066cd2704f2 0x7f451c43b987fe)) (q (w 0x1744b98157124e 0x14b602c893b0e5e 0x28e632d8d1d0e31 0x28e2688c1a10839) (w 0x25cc68589830a5a 0x14b606685fb00ba 0x7f469680270455 0x1cbc38a8157124e))) (q (q (w 0x1a8c2968ac71306 0x9d411083170632 0x24ec16982790cb6 0x17ec02e897300b2) (w 0x41c4884027819a 0xc741268c431626 0x55c20182750c8e 0x684433827904f6)) (q (w 0x259c20e819b1112 0x9c47c80cd0c82 0x24ec39782d3077e 0x55e32d871500b2) (w 0x100e02e8a3912e5 0x210c1898d190c95 0x100c1df841d0346 0x1b9c397815712b2))))) (q (q (q (q (w 0x17402c893b05a6 0x9e066802711f2 0x349a0abc0ff0fad 0x1ccc4c34027804e) (w 0x24ec169841c8807 0x14b602c80270e3a 0x277a399c0ff1885 0x4e40af817d0e22)) (q (w 0x310a0bec0ad01a6 0x1ccc0be87d7020a 0x22244ccc1411332 0x64c0cd88671152) (w 0x132426181870342 0x130c4cc49df9276 0xc64127824d0992 0x9c361831d0366))) (q (q (w 0x9d413c8059019a 0x22a41e484269333 0x14b41df893b1332 0xc64127824d13be) (w 0x1b0c13a8279063a 0x109e02c80cd004e 0x9344ef8aed0a59 0x9e418e8319049e)) (q (w 0x33401386c304ea 0x109c4338d2f00b2 0x25143728910884f 0x17449d82d30c96) (w 0x93c12689df0e3a 0x9d413c831d0632 0x16406680270d86 0x9c20184271112)))) (q (q (q (w 0x251437189108807 0x222420186490e9e 0x93c12689df084e 0x1c74361831d0632) (w 0xb4c13c8275004e 0x9e06680591276 0x8aa127c79b0f61 0x31e43de4403963a)) (q (w 0x2474405845b142e 0x1b8447c896719b2 0xe5c1a78987049a 0xb4c32783bf082e) (w 0x25cc2fd8c371222 0x342c4c1872300ba 0x9c4c580591276 0x109e1a880cd0d46))) (q (q (w 0x2f41268aed00e1 0x9d4213831d0632 0x260c39180cd04f2 0x262c02c893b1a16) (w 0x1c418c4427804e 0x9d413c831d017a 0x260c02c893b0e46 0xf2c013898b1a16)) (q (w 0x9c4c58427124e 0x3452038c0591276 0x33431e89671626 0xf2c68589830e46) (w 0x9c4c58427124e 0x1c603880591276 0xf2c519854d17fd 0x249c03888f903fa)))))) (q (q (q (q (q (w 0x25cc06685fb084e 0x342c4c1872300ba 0x9c4c580591276 0x15c11c821c804f) (w 0x3362ff8d1a80e3 0x16f42e883310a95 0x25cc68c89670bfe 0x343c067423980ba)) (q (w 0xb4c359843312fe 0x25cc68c89670bfe 0x16449d872f00ba 0x19f44d740cf8a36) (w 0xc763278b5f0633 0xc742b485810b65 0x116c256851b019e 0x32041c98239089e))) (q (q (w 0x16f413c80710722 0x1f042388aeb0a02 0x16449d872f0bfe 0x7d402e897312ce) (w 0x179a038cd19004e 0x1c420b83bf03b2 0x16449d872f05a6 0x9c11b8d1912ce)) (q (w 0x115423c8a8c80b3 0x1404327805912b2 0x259c2ff87c115d6 0x7d402e89731a32) (w 0x1d8c47c823b004e 0x17fc01381f505a6 0x1744b98d1912ce 0x26ba013cd271a2a)))) (q (q (q (w 0x117c51e40598562 0x1c62c485b280bb 0xed407640cf8a52 0x6dc2be40ed8722) (w 0x133426184490dfe 0x2ad20ecc0270cb2 0x196c548423781ea 0x1cf4213cd2f0473)) (q (w 0x256446288f88867 0x189c318863312ce 0x1b3428d86c910ce 0x9c32c897f0cb6) (w 0x14f4656884288f3 0x196432d86cd0a36 0x342c4c18721004e 0x22240cb88008a5b))) (q (q (w 0x260c39081d9076a 0x146c1ac89871a16 0x262c2968541124e 0x196c36684c90866) (w 0x76626180270cb2 0x76447c84751745 0x262c08c852d12b2 0x1b242fd893b0866)) (q (w 0x25fc32d86cd0a36 0x11e44b980270cb2 0x2b43eb41d990ce 0x10840ec443381b2) (w 0x8c20ecc97f1276 0x1d8223cc1cd05c2 0x1b403380d50866 0x8ba219c02700c6))))) (q (q (q (q (w 0x193c3ae8b1d178a 0x11e43e780db1706 0x16f468589830262 0x74c22f85d08afb) (w 0x7fc23e87c08bcf 0x6a45a7843283ff 0x15ac29888890ffa 0x22a42be80731086)) (q (w 0x44c5c885b91962 0x13fc32785890386 0x25cc31d89670b7a 0x196c01386cb0c62) (w 0x260c4bf89590cb2 0x262c47c81a11a16 0x261c38e81d90e6a 0x2e220e1c86712fe))) (q (q (w 0x4c4026802b09c2 0x1cc06480cb045e 0x210c2ac858d05da 0x146c29e85bb0b72) (w 0x1c7447c864f0386 0x7640d087351316 0x2564433897f130e 0x1b2c28d8a0c8057)) (q (w 0x196432d802b0bf6 0x68439a898b004e 0x260c4bf898703b2 0x16ea015c8671a16) (w 0x136291849b09b2 0xac39a8c571315 0x2f1a064c97f130e 0x1bb43f58bcf178a)))) (q (q (q (w 0x2e442dc851d14da 0x189c4b384790b12 0x262c32780c912e6 0x1dc310804d0e6a) (w 0x342c4c1802b11f2 0x261c43381d90342 0x160a064c71d12fe 0x126c2dc8051005e)) (q (w 0x324365851b1746 0x188409880db009a 0x262c0d0802b00ee 0x193c32d871d0e6a) (w 0x7644bf80270cb2 0x261c685898310ce 0x14b44ac402b91f2 0x1b844b388c514ee))) (q (q (w 0x68439785b90afe 0x23e401586cd0a36 0x25fc01386590cb6 0x342c4c1886703b2) (w 0x146c400402b930e 0x2564323804d8d96 0x32601386590cb6 0x1d5c22c802d0ba1)) (q (w 0x260c09887cf01b6 0x16ea065c5bd1a16 0x70e29184531732 0x1a4248810d1909) (w 0x1fbc3d480cb00de 0x16242dc8b3b0fd6 0x193c2de84ff0386 0x1b844b340698342)))))))) (q (q (q (q (q (q (q (w 0x32e3aa87b880df 0x1a44b986331a81 0x1c7411080c900de 0x261c0d087351316) (w 0x17ec02640c992fe 0x1cd44c581a10192 0x9c32c865b0e3a 0x262a026c98712fe)) (q (w 0x1cbc03485b9164a 0x6844ac897312ce 0x191c319863d0a36 0x13436486cd0bf6) (w 0x25fc0ec802b0442 0x260c01386590cb6 0x153a015c8671a16 0x4bc118404d89f2))) (q (q (w 0x16ec3db8b2280d3 0xa3c68783c5079e 0x1d3420e8b3b0722 0x193c20481a1176a) (w 0x1c7c43387010d46 0x32668589830056 0x26bc37189a31221 0x1a0435285b30ad2)) (q (w 0x260c433871f0c9e 0xac32f86611a16 0x15242e58068825f 0x1a635885af0a8a) (w 0x1874034867f025d 0x342c4c1802b0e3e 0x4be037858910ce 0x10cc0e1c2b1045d)))) (q (q (q (w 0x1bbc5a788a9135e 0x1c1438581b70216 0x2c8c42188890fde 0x256428d85210d4a) (w 0x22fc2dc8c83151e 0x32449d80270c9e 0x1c7c30e88671676 0x197c3308d0b1306)) (q (w 0x1bc085c5890056 0x2d1a097c987025e 0x1a434086a51912 0xac38f861d0c9e) (w 0xa3c0648d0b1306 0x16244338197025e 0x1a64c3806f0216 0x1b8c1ed833d06e9))) (q (q (w 0x1bbc21f87ad0fa2 0x193c5a38705077e 0x260c015871f004e 0xed40c681871a16) (w 0x24ec43381971112 0x260c015871f0b72 0x1a9c35485891a16 0x1a417782d905ca)) (q (w 0x1a64c3802b11f2 0x261c0378c291a29 0x342c4c1861d10ce 0x1a647c80690056) (w 0xe5c529856900b1 0x1b8437189671222 0x107c658852106f6 0x193c0d085b70b72))))) (q (q (q (q (w 0x260c39588f910ce 0x109a02cc02b1a16 0x262c02c893b0e6e 0x152202cc86700d2) (w 0x1644c3406f8252 0x22a41f9844080b3 0xdd418f812101da 0x1cdc4888239124e)) (q (w 0x262c0138987186e 0x326685886700d2 0x3b608781170ec1 0x3444064c0c91275) (w 0x1cac43380590217 0x1660158d0b1306 0x262c32d83bf0e35 0x42c02c857f00d2))) (q (q (w 0x342c4c1872b10ce 0xbbc06440598056 0x16601588f900b2 0x1a64b984710229) (w 0xac3768ab10a9e 0x13544b940c980b2 0x342c4c185fb0c0a 0x1bfa085c0590056)) (q (w 0x6de2b3812f8722 0x35020ecc2110691 0x14a464542d98c72 0x45416c847112b2) (w 0x1cac433810b00b2 0xb660158d0b1306 0x1eac0d08b231365 0xac460682031276)))) (q (q (q (w 0x1794454811703ea 0x2ac433c86d30226 0x193c06482d912e6 0x42c19e80590442) (w 0x260c015872b10ce 0x113c2a540c99a16 0x1d5c23880f30956 0x1fbc2a7810f022e)) (q (w 0x342c32785690aaa 0x146c2db8cb110ce 0x14bc421808f0a42 0x16e4294895900b2) (w 0xac39588670342 0x24ec02ccd0b1306 0x196c064898b180a 0x3266988987077e))) (q (q (w 0x262c085c7370471 0x25cc02c893b1816 0x261c69d892705b2 0x342c4c1872b0192) (w 0x29fc4ac402b8056 0xee453b405992ce 0x1334264865b0e2a 0xd6422340c99316)) (q (w 0x162421e898a8473 0xe4c16e89ae85b3 0x34c416c802a8773 0x109e1df84188057) (w 0xf161e783c50f69 0x60a11cc3eb0471 0x28bc4b343bd877a 0x41444486e10732)))))) (q (q (q (q (q (w 0x12f2219c02b01ca 0x1eac101443d8a02 0xfcc09088a888a7 0x26cc0d1884288b3) (w 0x342c4c1851b0a7a 0xb546588c9e8923 0x64c60c8a1705c2 0x1c8432783d11476)) (q (w 0x162468589831722 0x148e24886ca89c3 0x7b2296c10716e9 0x28c425180430dc2) (w 0x1f5c219809b169e 0x210c0a6808d015a 0x9d40cd81a31112 0x23e4488802b004e))) (q (q (w 0x16dc0db8bb48ad7 0x6de68589830cb2 0x15ae0c1856b0301 0xe5c6098527168d) (w 0x1c2c50b84170d02 0x342c4c187210c9e 0x20c5a2457d8b12 0x2b40a6853f0fae)) (q (w 0x68c44488430ad6 0x132426181b70336 0x6040c1802b004e 0x1d342be83bf130e) (w 0x13242cf86a305de 0x102461b8911099a 0x162468589830e42 0x336a0dbc8f91316)))) (q (q (q (w 0xce41188323005e 0x68c20684110666 0x2d7a261c02b024e 0x260c39083971676) (w 0xb845c6453f9a16 0x130c27f853f176a 0x16f42448b91079e 0x74445984db03fe)) (q (w 0x25cc31d89671402 0x1c8424886cb0c62 0x196432d80270b12 0x130e685898312fe) (w 0x267419983970639 0x130c542870b142e 0x74450088b309b6 0x18c431d897312ce))) (q (q (w 0x196432d84910d96 0x260c3908b91004e 0xc764bf85891a16 0x20c261c5530275) (w 0x53405687d70866 0x66c0d188891086 0x23e4488802b1a16 0xe5c59d89ae8867)) (q (w 0x342c4c187210c9e 0x1bb44cd8a6c89ff 0x13fc5da82e1135e 0x10cc2dc8cb10a3a) (w 0xefc1e781830302 0x1334264859f0c9e 0x342c4c187211722 0x6dc18e89590b12))))) (q (q (q (q (w 0x262c61b891111f2 0x74424785d08867 0x189c0fa89671532 0x11c44b985ef0bf2) (w 0x26d4522899b0da6 0x342c4c185890cb6 0x147622a887e89ff 0xc744ac843309fd)) (q (w 0x23e461b89111316 0x6de4c381b712fe 0xbbc16a84fd19a1 0x3064270870b142e) (w 0x193c1e88a3b0326 0x342c4c18b910e42 0xbb44a2431d8b12 0x69c0d688891086))) (q (q (w 0x6dc219c02b030e 0x1c8447c831d1152 0x244468589831316 0x1b4c2f241b7986e) (w 0x25cc18ec6791562 0x1c8418d81d903ea 0xd7c2c48d0b1306 0x1a452244e18056)) (q (w 0x1c8427083bf1816 0x13862c48d0b1306 0x196432d86470a45 0x266c03444fd804e) (w 0x25fc27e8959148a 0xcca034c58909c2 0x1eb43aa839703aa 0xad42f082050f46)))) (q (q (q (w 0x474091870b148a 0x193c18f8a550796 0x342c4c18b910e42 0x1a449341d58b12) (w 0x262c0db822103aa 0x2cca034cc371222 0x120dbc02b06b6 0xccc01681cb01d6)) (q (w 0x1227fc64f1262 0x56c4f0811d039e 0x193c3ad87c30736 0x8aa0adc3d707a6) (w 0x148e0e582e50686 0x1f0c2dc8b390735 0x148c3db875b02b6 0x260c39085890c9e))) (q (q (w 0x1a461b89111a16 0x56e4c583d707a6 0x13fa291c11d0009 0x13fe1eb83d3063e) (w 0x25fa03ac0750931 0xe440ad84450842 0x262c01383bf09fe 0xac0d78c371222)) (q (w 0xb2a0adc0691276 0x18ac4bf896703a2 0x25ca27fc64f0c62 0x14fe0fa8a451596) (w 0x249c0ad8a4b1a4a 0x24444c5865b036e 0x23e4034893b186e 0x22240c58a8e82b7))))))) (q (q (q (q (q (q (w 0x10fc2238747076a 0x260c4c58721004e 0x320c42141b79a16 0x6dc01581870372) (w 0xd6c454898b0d46 0x108422341b78056 0x15ae015835b004e 0x16e428d84210d99)) (q (w 0x6dc4bf856b030e 0x1c8401386590cb6 0x162468589831316 0x262c4548121124e) (w 0x17ba0dbc0691276 0x302c340897309fe 0x260c390870b0cb6 0x2ee42dc44ff9a16))) (q (q (w 0x1b34516851b0a7a 0x196c27f897f0e86 0x260c39080270cb2 0x13fe015835b1a16) (w 0x342c35186e10c99 0x22240c585b88afb 0x1d0c3668a2d0a36 0x25cc2f7857d12fe)) (q (w 0x140427f89591336 0x291436986ef08e2 0x1c2c50b8709130e 0x249c1ad81b7077e) (w 0x23e40ad88a90242 0xac01386590cb6 0x260c4c587210b12 0x24ec61b89111a16)))) (q (q (q (w 0x15ac4bf415b80d2 0xac0d783eb09c2 0x1d1c5a4893089c3 0x9c21f84470722) (w 0x13fe015836b1a16 0x7d44b9863904b5 0x13fc1df8a4b1816 0x262c39080270d46)) (q (w 0x2441b58d0b1306 0xefc1de44ff8056 0x7d43658a4b0a7a 0x13fc4bf8a2b0c8e) (w 0x1964264865b0122 0xac0d7836b004e 0x111c37c8746877b 0x6bc1b58027087e))) (q (q (w 0x1a449d815b0056 0x14fa27fc6a31a16 0x13fc1df8a4b1816 0x56c27089270cb6) (w 0x30dc48880691276 0x260c4c585890e42 0x18cc36444ff9a16 0x261c4cd874312e6)) (q (w 0xef44ac84ff12fe 0x196432d84e1124e 0x1334264859f004e 0x30dc488898b0b12) (w 0xef6034893b02b6 0x256432387430d91 0x25cc605899b12fe 0x261c5228471022a))))) (q (q (q (q (w 0xef40db83bf080e 0x196c034893b02b6 0x9c32c827b04f2 0x162468589830e42) (w 0x191c36440699316 0x2a040fa8c72822b 0x23e40adc6e112ce 0x16840158b051222)) (q (w 0x1324266865b0e36 0x130a0dbc069077e 0x6dc3a743bd80c6 0x1c04064893b0d46) (w 0x25fa0dbcd0b00d2 0x3240db8407893e 0x270a0dbc0690e02 0x16840db84c386be))) (q (q (w 0x132432d83bf0e36 0x6de034802b099a 0x64c20e82ef080d 0xac58284079152) (w 0x138638080c90e3a 0x23e439a815b12fd 0x1a438080c91222 0x23e449d81b709c2)) (q (w 0x23e4203898700d2 0x1a438080c90e3a 0xac26181b71276 0x16144d7415b80d2) (w 0x148414182dd0726 0x306420e84191962 0x25fc0ad88a90326 0x1c7416c864f0e6a)))) (q (q (q (w 0x6dc03487010192 0x261c49d8c371222 0x56e043842c8193 0x1a4064810b130d) (w 0x42e2b381688193 0x9c32c865b1739 0x1b8446c8966836f 0x148a203c8f901ca)) (q (w 0x73c0e583c1078e 0xc7c3278333082e 0x10b668a80c9124e 0x210c6858c9b0055) (w 0xca41b984070346 0x249c09088a90866 0x24ec68a88f90192 0x342c4c1897f0e56))) (q (q (w 0x16e429088e4880f 0x1cac32784e18b6e 0x12f227fcd0b1306 0xf427f85870b02) (w 0xe5c1c983c70f6e 0x261c2038bb5083a 0x249c327893b05de 0x1cac47c8d150192)) (q (w 0x101e685898312fe 0x13fe08e81230ead 0x249c20384590465 0x1ec2119c0690192) (w 0x88c27f8a4b0782 0x10b40e781cb05aa 0x249c18f864f0666 0x260c3978d150192)))))) (q (w 0x12942a944079a16 0x343c68986c90d9a 0x101c1c889870e6a 0x24ec1b9872f0866) (w 0xca401386590cb6 0x345447c81211152 0x3244938d0b1306 0x203c23300d2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32038674289823494663454724),(4,16616891588725547927190913084222046212),(5,9334939813788456820884),(6,220453289377796),(10,1053962173398220933),(11,549711271242537766876087525511),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(19,1925297),(21,1925272),(26,972878685320454277),(27,8560118009301034123397),(30,70376328110112),(32,70126110225834137407889544),(38,6308896847),(44,1058471270180331590),(46,2150190464164015191796034448859142),(50,130857454854367),(52,17047576680),(55,6174285849),(56,70377267757136),(58,3837283095438648746001),(64,69823878703367138647023751),(66,4746623650774252489188737853563013),(84,44863351597381040143491275976083636230),(93,113260906135695),(100,15772082280),(101,167676731244548),(102,129200737296487),(103,576530578875842633),(110,1270064574955225115),(118,27447730180),(120,238708374114467845),(129,56826191963905616159858828),(133,6936696433977169444957),(134,218256749305860),(136,1148554810352263390),(138,77380144857966262361653417),(151,1153060608667254845),(164,495452590638030889),(171,8670676863907626270852),(173,6789163015433608175749),(182,7564052382712138514580),(190,349852646556287192490701929761965796819079),(194,549711270910478344306996428942),(202,130618134431408136),(206,4722659250933036425233),(216,633896029395834130855070261393),(219,1085496718316347537),(221,77378373754336013704224921),(222,631425893486019157450286407842),(223,62870599741582824055120008),(224,69825565777970),(225,3837206520499544596488),(234,8670541707533984636968),(236,1040435979876753577),(237,10773348923201055662084),(238,10773348927599370608644),(242,8449478083853298245780),(245,810740302977540228),(246,1026919682631073957),(247,4624934140076169162931527503552660),(248,1026919682362613892),(249,1026919682631049348),(255,544992186538991623),(256,463906499438460975),(257,10846928735012546469894),(258,10847144907794660253702),(259,10847144912193109417990),(269,819750800968704134),(270,1035923583082487942),(271,1035932930072174726),(276,8523489359),(281,131957167292520),(283,55530236583961),(284,77378373722804219242872991),(286,58337681405923517195878537),(290,1058467962585342007),(295,1319612968828518444),(304,941318848882679840),(306,140204444623079),(308,1153060600143388733),(310,1806001728584532012),(313,1144019871287582878),(334,633898146676301985933656662152),(335,38884422116383384638206448489983058068),(336,8744747577974843482260),(337,8634116660276118233255),(351,1053947328648847525),(355,8892384591956164354210),(357,18777495633401980946102784999156989988),(360,576512434249138193),(364,15772082271),(383,633896029395834120409508454545),(396,2292187139941694766760776815820844),(397,855784545857093785),(398,38690312209626795227201574),(403,14905230450026009223186),(419,3285287),(453,70377267904603),(454,9298023808193998979227),(465,3911115110478942248964),(467,8633927506343123763357),(476,18777495598732707710880014604138061868),(478,9150485868456610791433),(482,14905541226988472623148),(490,4722938507098839277599),(498,8633945526239057166495),(499,9408893426020367302818),(503,2039860),(507,631422266450292380783674204296),(513,17614380569782094377957894817226833924),(514,66497856833787026402869393),(515,129205502541928),(519,5192923328738667914020240177209492),(522,7416419872882147139732),(528,141303419330753),(531,860257901934510112),(538,631425893227580087885358186656),(542,15053043121985788936263),(549,125357748953220),(550,896305396087570564),(553,15089679871965743341574),(556,1148547110549315639),(565,125358017413317),(566,1144046262788145326),(567,125358017388676),(572,3837377666631099293704),(578,113263121064070),(579,126457663250566),(584,8892389104352890699841),(590,1085498367584018598),(591,141304358904043),(595,129208187412615),(606,1837526928123871308),(608,923326993851793540),(609,1148518521636118681),(610,932334193106534532),(611,17047478430),(613,986377388634980484),(615,119860593524899),(618,1058473471284535465),(619,200118431785009),(624,15053119687028818821152),(628,9445818464106941358256),(630,71637415128356456089854150),(633,9150413815810844991636),(638,8892389099952696705089),(639,26642669572),(643,69826572312649),(647,72241878047170969931948228),(652,71939277553794800009076881),(654,3837377671030152536105),(655,1035953266741813289),(662,9150400305011962912921),(675,55531511422981),(697,1085494517078286505),(706,70374851346463),(721,663629),(722,69823350833183),(735,213861857525859),(755,468429893160738821),(757,136905171468519),(758,131404995559591),(763,9408924972660920205478),(817,1639371844329504812),(818,1639370194458083372),(825,1139543210634780829),(826,5192920853161189796119410466226348),(835,13503584177088541540430),(836,13503521126143398363182),(837,13503584177088541343790),(838,13503584176538181550126),(847,1080995317645164718),(848,16710443045),(889,1819523526945357882),(899,745492),(921,55616823417928518548480145),(925,66499000599473590939918484),(927,141303955308656),(928,833231906056503320),(936,213856219611140),(937,140200686051509),(938,216055242866692),(939,218254266122244),(940,8191210155471317229725),(941,1751958533056086060),(942,222652312633348),(943,3318039),(944,224851335888900),(945,3837377660034230853670),(948,3318025),(949,3350793),(954,3318031),(955,15717068780756244143063044),(956,3252501),(957,3350805),(959,3252503),(961,833250047998459944),(962,3350807),(963,3186971),(964,3219739),(966,5192893616363044896739059303686297),(967,3350811),(971,1148557009375518910),(975,3350821),(976,3186983),(978,3252519),(979,9408708759741464256654),(981,3350823),(982,1769972931565568044),(983,14646976032994075500562),(984,1783483730447679532),(985,14757656497436332810258),(986,1819512527466643500),(987,1842030525603495980),(990,1751958535203831884),(991,1769972933713313868),(992,544992186539229222),(994,3219773),(998,3350845),(999,66527366520839),(1002,3350847),(1003,129202415255684),(1005,3252549),(1006,3285317),(1007,3318085),(1010,262474119257666047147497807878),(1011,3318087),(1013,1824016129241759820),(1014,224307217989731),(1015,1783483732595425356),(1016,222108194734179),(1017,990390721113256986514658115634),(1018,1837537925454839866),(1021,174245675832707165821427409985801545785360),(1023,756685010740740136),(1024,70377267658784),(1025,1026900988382969956),(1026,864771401797632064),(1030,138548264091780),(1034,1143994578694602878),(1037,1080944183911415920),(1038,819735405523927094),(1039,1035908187637710950),(1040,981897982155882520),(1041,810728206269186100),(1042,42373909306375053476973234524299403409),(1046,9408924951217557463185),(1047,3984965149811403989012),(1052,869295344739147911),(1064,8892371076208741654664),(1070,3984965149812410720297),(1081,1837528577726980174),(1087,3837377668281373466665),(1097,4685981958111746252841),(1103,711649014467035166),(1113,544994935452770340),(1115,572019281995767839),(1117,576496489585696785),(1121,262461424171356899304313880582),(1124,4021840617514677665836),(1126,42540427911505465998566319173846450333),(1128,9150490359409638965264),(1129,8486529173794392449040),(1132,454893802491289620),(1134,7564052382712339865754),(1136,262474723093350522759619616789),(1138,224307486367822),(1143,1117012568181407864),(1155,3732416491816598016813702543351902),(1166,3837386693623106936873),(1176,32989040254996),(1187,2109620692289712716710386317246500),(1188,1035937877538168884),(1189,77380661380311127124476073),(1190,1116972980930379896),(1191,1144039663100477509),(1192,131953610063903),(1229,6912983113),(1230,843855),(1231,8855473083358559150134),(1232,69823140833611887920095368),(1234,5192928284428129180262052457103517),(1235,172881056695165467609009314812748277792772),(1236,131401304367238),(1237,1067452075250319412),(1238,1482872),(1239,32039854985043497118449708),(1240,12080578612),(1241,544987237327577120),(1242,4686022500403527557182),(1243,855784546662424742),(1244,141295700869184),(1245,1153061708514517182),(1246,633883636614649749030794870814),(1247,1148519072331514015),(1248,9445854480807251869865),(1249,140200082071711),(1250,8597047484457519939624),(1251,8597088054792686436376),(1252,833250047998476328),(1253,833201119059836952),(1254,6789117975037206773784),(1255,1044962120432017577),(1256,864792291981131801),(1257,4722938507098839326775),(1258,7121168378863580069916),(1259,1992383481144800231428),(1260,7010478906672380321934),(1261,8633945523490613698722),(1262,6825997952931338715164),(1264,30240126828564),(1265,553999935549767716),(1266,9445872508951536042172),(1267,16979525684),(1268,8523472911),(1269,77380144655278989490192553),(1270,6936804533563641110676),(1271,77380661164109754017243289),(1272,12147982364),(1273,855785096552456327),(1274,4722875425365826994193),(1275,4464621008333893271569),(1276,6198831174628346757150),(1277,833250047327371304),(1278,6825997952930667626524),(1279,8560262140434176327816),(1281,127558852092039),(1282,833250050884157480),(1283,833258850064728118),(1284,9445872508949925167261),(1285,8855464059666629992472),(1287,855785096552505513),(1288,9408893424920318804130),(1289,1044936279962443912),(1290,1153060605445120093),(1291,70377267748926),(1292,7416419872882348327024),(1293,77380587593335931865440432),(1294,8523301086745796616327),(1295,42374010718423070628588277027338059912),(1296,127005942538409),(1297,999920078253432979),(1298,72846340749789059542712456),(1299,8560158544446727987336),(1300,77380587593332631719485609),(1301,72845197092194933510815880),(1302,77380587377133459179020441),(1303,454896551270359060),(1304,7969898750789071044753),(1306,65288783422205409042309253),(1307,86871619674145),(1309,576530575654256671),(1310,262474421636748946586841694212),(1311,3800484172986658922532),(1312,32989040255012),(1313,262473514794756239832910438404),(1314,1040454),(1315,1630302),(1316,576511335207542801),(1317,34088551882790),(1318,62871706505693199774892168),(1319,9335106447525364908189),(1320,454892702778163205),(1322,571992890495377446),(1323,6174449693),(1324,434205),(1325,105014568083509),(1326,30225949719762040749342724),(1327,1026930679088717888),(1328,633898146676441616215547707565),(1329,633896029395834128106291191965),(1330,576522881018888209),(1331,6778749001),(1332,98966515687445),(1333,1026930678283411508),(1335,1026930678417629238),(1336,589330189420618157237992784041),(1337,508946894765236249),(1338,3837386668333064380454),(1340,508962288599375942),(1341,141304358969456),(1342,999920078253449373),(1344,4169419059958408093734),(1345,29140413874201),(1346,576530577600528435),(1347,630852),(1348,58337607600940521033564319),(1349,237588),(1350,32040260813411470132289542),(1351,70375052673053),(1352,1153061708312879287),(1353,1630335),(1354,1148548761762848927),(1355,141303955833015),(1356,3726571094801937383432),(1357,62870525954606529082695816),(1358,1148548761762881695),(1359,8523260544995784310824),(1360,67623992074260),(1361,16912924697),(1362,16912924824),(1363,55528894382085),(1364,576530579479601183),(1365,136901949841561),(1366,8855464075059792781364),(1367,1427420574925912203380277274337106486844506116),(1368,4722938507100114706526),(1369,77077544288009656045191330),(1370,6778593300),(1371,869298644079460514),(1372,8633945525139679756445),(1373,1026930679088676884),(1374,109413756493959),(1375,1144046262788087982),(1376,38387490413869084560539692),(1377,5192876272810673208979631618916509),(1378,5192893616363044901254203937390749),(1380,5192893616363044919269152202686623),(1382,77378373754333815083688096),(1383,626470506292979722898237571232),(1384,5192928278685214843591122669002909),(1385,127558852329543),(1386,5192876272810820787439669213397137),(1387,855787295844065437),(1388,1148524020201087142),(1389,127558851878983),(1390,66497856896837421320347796),(1391,9372026978707803414633),(1392,1080989263015518249),(1393,127005942538375),(1394,131953610440816),(1395,131403989049519),(1396,1153061704688918703),(1397,495453140528439334),(1399,101167351193639),(1400,8855464076159304409142),(1401,9408893421072028106914),(1402,33539064520742),(1403,140200686059703),(1404,1135039057156775977),(1405,6494006103054195196039),(1406,9335106449725394895010),(1407,16912924830),(1408,633902377769191254640641196191),(1409,138553767559237),(1410,1148518522441425049),(1411,9371972920119112179817),(1412,8412616104406569263134),(1413,1080989268317249641),(1414,1135039062794510441),(1415,1080990362527146085),(1416,1135032463845695593),(1418,1148550411634270377),(1419,77378373727311667630825632),(1420,508963937397014536),(1421,1026940575633997924),(1422,262474420308376188456381071364),(1423,7121289990348714803263),(1424,495453140528185351),(1425,1837530777488408657),(1427,576522881891893296),(1428,9408979018054733668509),(1429,9297726496392966553624),(1430,9150454357554480742416),(1431,8412584580857035210768),(1432,54429382639636),(1433,106115221610655),(1434,1117018059497611305),(1435,745540),(1437,70377267748896),(1438,400189345532024710323142247254707551936518),(1439,869299739899117598),(1440,981897982156210240),(1441,316946806048839138527408422949),(1445,70124486763719268796407943),(1446,1144034165945630846),(1447,62871559003799854209179781),(1448,1148557008100139198),(1449,77077913200374231879385247),(1450,1012673340068401136490722476062),(1451,106115624263861),(1452,9371702663459204046949),(1453,72845197015620544900505733),(1454,576530577600421935),(1455,4132561614353581309996),(1456,4132561614353581310001),(1457,3984965149810598518789),(1458,277330608654923736974124187664),(1459,1639371844329504817),(1460,1148557009375576286),(1461,1153061707239055519),(1462,1153061708514517214),(1463,58830852235300),(1464,179771359150084),(1465,13503584176538181550119),(1466,9150400305011962880148),(1467,77077913200374231879377053),(1468,57181517660167),(1469,468430992873758767),(1470,22542136057861),(1471,486445941273698340),(1472,106115557138460),(1474,1157525167309062198),(1475,468429892825489444),(1476,262470492037476310250720116740),(1477,4132561616003654074417),(1478,33853944681723146380099628),(1479,70377267880030),(1480,572023679438299195),(1481,1482859),(1482,1157565308946219072),(1483,141295700803648),(1484,3837377684776262672452),(1485,10773348927599706152964),(1487,17046945887),(1488,72846340826363998915141768),(1490,9408884439712303276198),(1491,3837107435808439205893),(1492,1148544913472209071),(1493,138554572284025),(1494,77078319276465475582165182),(1495,72846303964402698289709192),(1496,72846303932875851496038536),(1497,106115557138606),(1498,544971293066657824),(1499,138551351058553),(1501,58830852235332),(1502,66800715437450194964250757),(1503,12752183335),(1504,1148557008100139167),(1505,1148550411030372511),(1506,14905446628855839596585),(1508,1085495069048758447),(1509,77380661348778229930229922),(1510,576530577600528443),(1512,9335169515514481582200),(1513,77077913385045457242562722),(1514,77380144655278989489987729),(1515,463926292258414633),(1516,9150670547930928717944),(1517,8486331036854822174854),(1518,1080983771162443888),(1519,70126110225834137407783044),(1520,8560329690579020873862),(1521,77380661366799225509478562),(1522,70126110225837986101665990),(1523,76472122102460217629507724),(1524,138554572283969),(1525,138554572800129),(1526,1153061708312731807),(1527,1153061708514058399),(1528,8560081976655522889765),(1529,77077913394052657503928489),(1530,28110071226967416943869958),(1531,70375052943389),(1532,67102983767833649421090950),(1533,12148080680),(1534,5192923328738372621993826374189200),(1535,4722938491703528972326),(1536,7969822202789545279623),(1537,8855464068462723014696),(1538,1148557009173881022),(1539,247726568686919684),(1540,576522880884670481),(1541,4722938502151641219134),(1542,869295344739205279),(1543,8560194582591139020881),(1544,4722875446807511818279),(1545,2596462900193457838099821249413164),(1546,58337681387912967379746973),(1547,77380661164111953577377951),(1548,70374113419295),(1549,6789122481387425898629),(1550,576512435524476953),(1551,1080995317645303982),(1552,9408879915221015519407),(1553,1148544911525994665),(1554,38689795687281930933903377),(1555,6376087572),(1556,3984965149811403989017),(1557,8523358237),(1558,9445881516150320775343),(1559,77380661294717441678770335),(1560,1071984270166843593),(1561,1148545463832142025),(1562,8449455562006065258644),(1563,1925301),(1564,32988906012701),(1565,2596428236965589722786455387488332),(1566,633901773564405265466150592665),(1567,633902378027315072780737962137),(1568,9445881516149314142367),(1569,6789163014883583885457),(1570,7969862735736215904404),(1571,9187451432340278157460),(1572,4722659250933036482577),(1573,72846340682231216505757832),(1574,70124818773587398310961287),(1575,4746561748935957752424567479197849),(1576,67076786413621),(1577,15772065892),(1578,38689795687281930933903401),(1579,8523669577),(1580,62871706577752443885592712),(1581,77380661380308926490812592),(1582,1148557009375060127),(1583,127005875314841),(1584,70126220762173494038659208),(1585,7969898764533436194951),(1586,626470506292979722347072454809),(1587,972885833756647557),(1588,1044962120566096006),(1589,7969898764534040232089),(1590,4722920461361966702640),(1591,14647174191377277050886),(1592,4722920461361966702624),(1593,140200014823583),(1594,17614360193288141120020833650325110788),(1595,1144046262788145329),(1596,8523669583),(1597,30830486416546749686530052),(1598,1810452),(1599,828750302635163669),(1600,468429893160902701),(1601,572019281391517713),(1603,9445854480807251861673),(1606,86871082803233),(1607,9335137998564367016093),(1608,224853684822022),(1609,1080990362527146057),(1610,544987238132883488),(1611,576512434718892049),(1612,576512434249130001),(1613,9150413810862572863633),(1614,1040457421293019305),(1616,131957436235919),(1617,12027736547755672788998),(1618,311992930050048777951050612756),(1619,70377267904574),(1620,3800484172986658979881),(1621,101167352062087),(1623,12349530175),(1624,70375053041696),(1625,123615321494837635043082244),(1626,74959193782878819228614776),(1627,14905243963023914532892),(1628,70124486754715918436475046),(1629,70124486763723117422649479),(1630,262474420123940274566078980100),(1631,4722789871817052446789),(1632,628942455813101224312129699972),(1633,1148554810352271591),(1634,15053119683179722686496),(1635,9150292209824074612856),(1636,30829305680793252013326340),(1637,1135008822264774680),(1638,69823350931487),(1639,32038674249289996760563716),(1640,1427400156820518174995579915743766388706492448),(1641,1071983720276615337),(1642,138551888052305),(1643,32039854985043496782700550),(1644,901254202360092743365554438185),(1645,21761550277852453192908804),(1646,247606143699950350403966746630),(1647,7969822195093232361617),(1648,16913473636),(1649,576530578674409534),(1650,3837386693623442481193),(1651,8590680096),(1652,77380587593335931865243849),(1653,32039854985043494433767428),(1654,9335047910074916995096),(1655,1000294241279817440843327152160),(1656,57179906842692),(1657,2292174758727433527657770967932932),(1658,1220700),(1659,1148524020670595096),(1660,454892702778335252),(1661,8523472969),(1662,3689794711241959579669),(1663,1918587497650908610564),(1664,217710416617548),(1665,13503521126143398363185),(1666,136901949841577),(1667,35737685082141),(1668,262470492037462823640892489732),(1669,2040043),(1670,3837161484502867968005),(1672,576496490592469017),(1674,1925172),(1675,6174449689),(1676,1925349),(1677,1925220),(1679,141304358854849),(1681,972878685320454153),(1682,463904850171043881),(1684,8781708652557031293128),(1685,32039854985043496916893700),(1686,3837386668332997222408),(1691,1071985919501320294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196c22c873d0e29 0x8cc03480c9124e 0x10b61118a4a8467 0x8cc2034433882e) (w 0x2c8c52e8b368467 0x75c35985270a52 0x1ec43b082e90516 0xf1c08e84ff0246)) (q (w 0xb4397864f0782 0x249c18f83350666 0x342c4c18d150192 0x197c22d84e2880f) (w 0x1bc43f788e51646 0x25c2de86d9133a 0x1e8c3b687b5040a 0x1d443b0875d0eae))) (q (q (w 0x48c08e8cdd0eaa 0xba417982dd0336 0x101c20b84191496 0x1cbc11982210c9e) (w 0xc7c19a8333005a 0x260c68a80c9124e 0x18cc69440979a16 0x25ca203c4c90cb6)) (q (w 0x13f44ac84071336 0x25e119809712fe 0x23943ae80fb0a91 0x8044ce87b70f6a) (w 0x502203c31f0c9e 0x8fc12086390aa6 0x101c4b98ab30bde 0x69c0918471023a)))) (q (q (q (w 0xe641c988890a9e 0x4844548097072e 0x9ec46b865b04ea 0x32449380690056) (w 0x25e1198d0b1a2a 0x196c4f785a10e31 0xac01384cd0992 0x24ec22c836b1a3e)) (q (w 0x249c034802b012e 0x1aca04bc2330192 0xba4145841f0b5a 0x24ec2bf82448483) (w 0xa2e0648927012e 0x34041ccc45b0a89 0x48c08e875719ba 0x90414584190b56))) (q (q (w 0x8cc110864f12fe 0xb449d872f012e 0x249c18f83350666 0x342c4c18d150192) (w 0xefc24f87188483 0xbd2145c57f0cb6 0x68c091811d0196 0x106452582a90502)) (q (w 0x904351828b082e 0x1a419a8333005a 0x34540648927063e 0x1cbc04b82330442) (w 0x32e68589831276 0xf1c206803d135d 0x342c4c1872f0c9e 0x18b431c80588483))))) (q (q (q (q (w 0x153420389730be2 0x90452581f5023a 0xe5c2c085870cb6 0x2da44bf40598726) (w 0x32c4c3812300b2 0x249c034865b1276 0x15fc1198d150192 0xadc2f24059812e)) (q (w 0x347c38c40cb8562 0x25c2bf805908b2 0x196c03480c9124e 0x1a65df822a80b3) (w 0x25e52582230665 0x12aa064c1fb0eb9 0x4140ab41fb8a36 0x68c62441578056))) (q (q (w 0x9060fa8a4a8467 0x15fc16c8245124d 0x68c176841d0922 0x256436581b71086) (w 0x182c310897f12e6 0x196432d88f90c3a 0x1cbc02c85fb004e 0x16e20dbcd0b1306)) (q (w 0x14f442181a305b2 0x25fc4ac86cb0a36 0x13544b986050c12 0x17ec01386590cb6) (w 0x342c4c1872f00b2 0x172468d4245836e 0x41c2a5891113c2 0xa2e02c802b01ca)))) (q (q (q (w 0x25fc2f7860512e5 0x196c2a784fd08e2 0x1642fd8d0b1306 0x95c68c81f285b3) (w 0x2fe40c08825043e 0x132413a87d7029a 0x262c02c85fb004e 0x6dc110891103aa)) (q (w 0x48445481a70272 0xac12289270516 0x25cc302897e843f 0x9c5a788250a7a) (w 0x342c4c180590bf6 0x9d601581a7036e 0xb9c1548393199d 0xd1420e8419023a))) (q (q (w 0x2e40d18185077e 0x4401182751086 0x132413d8279043e 0x484454864f099a) (w 0x7544c5831f0246 0x914493872f1222 0x2441108d0b1306 0xb642bf81b70056)) (q (w 0x182469b41d5836e 0x196c0ea8959090a 0x2dd402c85fb0992 0x48445481a70516) (w 0x260c12289270056 0x129a0dbc1b71a16 0x25ca0eac0590bf6 0x1640db81d5019a)))))) (q (q (q (q (q (w 0x25fa066cd0b1306 0x146c62986cb0c1e 0x15c452c85bb1222 0x9c32c865b0336) (w 0x260c39780590bf6 0x33444441b79a16 0x108436440cd836e 0x196432d861d12fe)) (q (w 0x260c02c85fb004e 0x342c29641b79a16 0x7244f041d58056 0x32ec12e8927043f) (w 0x9c072815700fa 0xac1b580590bf6 0x6d40ea891109e6 0x6dc47c836b1a16))) (q (q (w 0x9e066893b0056 0x30dc4448a591221 0x14043584027804e 0x1f8c651847f0057) (w 0x153c08781170eaa 0x12c029822e80b3 0x13ec358405388fe 0x309c1d180cd8a0a)) (q (w 0x6de0288cfe82af 0x74c11841d58a9e 0x55c02c41d3804a 0x2c9c2a4854b09b2) (w 0x1b643408b3c80b3 0x1eac06f86ed0716 0x1f8c3f487550f7e 0xaa0abc05100a6)))) (q (q (q (w 0x153c5938157009a 0x55e0188230809b 0x1fa40298ca30055 0xae2a780510ec2) (w 0x21b2029cb711945 0x1b8c49642458dc6 0xae08e802a84eb 0x290c3ef83c519c5)) (q (w 0xdf420b427988c2 0x32da13dc3270702 0x107c3ae837b1902 0x16f409487cf083a) (w 0xb6637189788517 0x1512173c3850abd 0x1b6217ac45b1732 0x9ae32b826b0f66))) (q (q (w 0x1a2a1bec6e312d9 0x88c57587c10a02 0x204c40c8b671166 0x16445c8438596f6) (w 0x194c34187b5097a 0x2d9c459822315d6 0x3b43ae8813070a 0x101e0ff82d505c2)) (q (w 0x2b02210c55b0db1 0x1166575822b039a 0x152426c810f080d 0x121a203c54b08be) (w 0x12b406a8511015a 0x127e2aa84ae8923 0xf8436985bd0ff5 0xdec1ce825f1902))))) (q (q (q (q (w 0x6843978d11176a 0x129e651854e894b 0x89c5b78d011366 0x136408984a5080e) (w 0x1cc2a4857108aa 0x3b43f487570262 0x1d743e587550fa2 0x117c0d08117021e)) (q (w 0x267447242278a96 0xbbc5938059080f 0x152439780ed044e 0x1662a5845f08aa) (w 0x1e5a113cbfb0652 0x195413544a587fe 0x13e42b487ee84d7 0x26cc2a78cb1192a))) (q (q (w 0x168c2dd44c98e5e 0x161c68088e5099b 0x1d5c006826b0992 0x684397811701da) (w 0x89c07380f30652 0x13561cc84bc844f 0x13ee3b084e391ca 0x52408e865319d5)) (q (w 0x89e08c822689fb 0xb9e36a82e7064d 0x224443d875310f9 0x4b45ae81c28a0b) (w 0x70e2dc86ef07b6 0x2d5a1c0c381064d 0x1c84382451187d6 0x250428888ae8a47)))) (q (q (q (w 0x89c288c6e3125a 0xaa410342278226 0x2392293c22d0462 0x15242c3853f81da) (w 0x15f637189408ad7 0xc9a113c119044d 0x149c36c81dd04c6 0xe8c3d1879d0ab6)) (q (w 0x1d743f6807708e6 0x4640768a5d0eaa 0x13642a78117021e 0x16360fa85f48b07) (w 0x160a2d1c6e11241 0x43c08c800d04d6 0x1b9449a4583822e 0x8bc12f82068bf3))) (q (q (w 0x7762938b9b03ba 0x43c2c1847514b9 0x160e26c854f022e 0x772316c6f30db1) (w 0x1d543ae87a30f3a 0x1b8c3728b028c97 0x2e6c116464f8912 0x31ec3ce81fd1a5a)) (q (w 0x2e6c11746598eba 0x1b941be465b845a 0x1a0e416897c8cbf 0x2972113c2270cbd) (w 0x4c232fc029091e 0x15ac2d586a58052 0x2a022b5c54b0a92 0xad411746c3963a))))))) (q (q (q (q (q (q (w 0x24d437089408d9b 0x2484370892c8edb 0xe6c13687c88f37 0x242c370891684db) (w 0xc9e3ae83268f67 0x1c8429181c319c5 0x1aba0e1c1130232 0x111432e891305a6)) (q (w 0x246439b8b290f2e 0x6ac1f583b50386 0x24346518501120a 0x23943e8805908aa) (w 0x1d542c18a3d0fd2 0x153c08b810f01da 0x226408c8903121e 0x15a42b3854b0226))) (q (q (w 0x15c443c89170ade 0x1b8448540598a92 0x1643dcc45f0b07 0x2d4a02cc54b122e) (w 0x244c1da8c050d7a 0x1cac25489171232 0x113c535851b0e42 0x15a459b85b50b6e)) (q (w 0x244a35ec3eb0356 0x1cac48b89190f2e 0x13e428085b90386 0x3b451e84bd121a) (w 0x24141f587550fa2 0x1d5c48781290992 0x43c08b805901e6 0x226408c89030a9e)))) (q (q (q (w 0x116c54341c38226 0x15542e086bd0386 0x240c23881270dce 0x29a408988990232) (w 0x243c09484c9120a 0x45c02c80f30eae 0x29720e1c54f021e 0x15142da86bd89a6)) (q (w 0x77423a847b11ca 0x1d743d1879d0386 0x4a409580ed0eaa 0x464487805901e6) (w 0x1662a78117021e 0x149c1cd812d1365 0x28f41908c8109f2 0xce447287a30f96))) (q (q (w 0x1d7432885c31506 0x30a40e880ed0eaa 0x45c087811908be 0x15a42a58a590a9e) (w 0x4ae07a85490ade 0x1aac1da86831311 0x221c4538b8f1082 0x19443298939130a)) (q (w 0x297423984bc825b 0x70e08b810f01da 0xc8414182a904d9 0x2a0c19c822d0462) (w 0x16c409681c30062 0x4c40d085af033e 0x15a42b7812b0cbe 0x296407a85490a96))))) (q (q (q (q (w 0x43c08b811300b2 0x1cbc2dd40598a9e 0x2dac1ba412b8342 0x6ac1da87370886) (w 0x241448b812d87e6 0x23942a284d30256 0x29a407980ed097a 0x243c44c89190ad6)) (q (w 0x16242c3858b0afe 0x1b9c09380590b02 0xddc4e141c3844e 0x262408c812d124a) (w 0x15ac4c28887114e 0x16240e18a5901ea 0x89c02c857f0b16 0xce202cc6e7024e))) (q (q (w 0x10f2096c39703ae 0xf144da870b0ab6 0x9b63ae81c38e46 0x132221ecad7058d) (w 0x97c1cd46518342 0x1b5437783db066a 0x148e390852319c6 0x197447d872b0d55)) (q (w 0x148c4808b290f2e 0x140432888ed07d6 0x1f443e588f51946 0x1d5c51e87e911ca) (w 0x115407687550eba 0x152c26c856708be 0x153c52c88770ad2 0x45c087854911fe)))) (q (q (q (w 0x44c44b811911d6 0x23dc47480f50ad6 0x23ca113c059044e 0x23fc11385238dc2) (w 0x91442b422780b2 0x1a0e2be89048ca3 0x81c3e0c1cd0455 0x2e443d481c3178a)) (q (w 0x136177804c8387 0x1d8413d82ef0709 0x16f436c80df0eba 0xac41ce841684f7) (w 0x8ac103826704be 0x171c293807905da 0x1b643e287ab0ed6 0x11fc06f87e30fd2))) (q (q (w 0x9ee028827b18f6 0x2baa3e4c2270ca1 0x2d8434588b30446 0x1cb462a47cb85de) (w 0x7ba3ebc9130fa3 0x7be1b38107075a 0xe2c23f85dd0db1 0x7722eec4b70ab6)) (q (w 0x1ef43f787990f4a 0x1b641a0865a8fc7 0x1e643d581dc8ff7 0xd3a412c5bf0fda) (w 0x156c3f1484186ae 0x192c06f88250db2 0x1e742ad87fa8fc7 0x18ac2fb47fb8fda)))))) (q (q (q (q (q (w 0x17e62fc8904904b 0x7f452e80310459 0x33aa421c65f08ea 0x772433c45708e6) (w 0x1f643f087a10f3e 0x1d743fd41dd88c2 0x197c22b88670ec2 0x1364028811d1086)) (q (w 0x221e1ad8ad88ff7 0x17d2444c35b15ed 0xbbc59348a98c56 0x1b844c248bf8e5a) (w 0x9b63b0826c918b 0x14044d9841119c5 0x1c8416a89af09f2 0x7e44d748d79722))) (q (q (w 0x31bc3d848f988f6 0x1f942808ce3079e 0x11e446b822f11f2 0x2446390857d1722) (w 0xd0c3da81cd0459 0x140467183d707a6 0x4743b0875d11ca 0x15a42a780511222)) (q (w 0xb8446b49118e42 0x1e40d1841e85c3 0x239447c876b1902 0x15a42de847b08b2) (w 0x1da40e148d78e42 0x68c1e780790ed6 0x13e428085b919c6 0x2e4417088d70fca)))) (q (q (q (w 0x15a42a780510afa 0x1ec20e1c9110e42 0xf5c1e983430f82 0x14042dc8ce30186) (w 0x1d843ab88e509f2 0x24440e1811d19b6 0x30e390854f00a2 0x243448986310be9)) (q (w 0x7d447c811d009a 0x136423c822f04da 0x2e442a7805108e2 0x244c5d88832809b) (w 0x14042dc8c550346 0x235c3f2890d09f2 0x2e44170804d00c6 0x1c84061890514d6))) (q (q (w 0x14423884d9089e 0x117c2e085690a9e 0x205c3e5404d88aa 0x30e16a87eb0fca) (w 0x13e460c86e31655 0xb5639780c30387 0x9ec379837f18d9 0xb540e1827b8fd6)) (q (w 0xb56028857d0e5e 0xd1436982230b9d 0x104420983250712 0xdfc36c45cf978a) (w 0x171c3da84170ed3 0x8c40fb83430682 0x11e433185cf045e 0x31540d18cdb08f3))))) (q (q (q (q (w 0x3742be872f0992 0x23943c584f90a02 0x1d843ab875d1026 0x136416a8121023a) (w 0x15c42b4854f00a2 0xb56026845508be 0x23429e8baf1219 0x30c4198913133a)) (q (w 0x30e23882ed05de 0x315444c84a51225 0x13e4280890d1832 0x245c481827b133a) (w 0x11e213dc72f1232 0x3740d180790056 0x1e2c2648767133a 0x1d543ae881311ca))) (q (q (w 0x48408e87610eae 0x29ac39780c304f6 0x1f2402682d5120a 0x89c2e0845f08aa) (w 0x153c02884d9089e 0x492015c5710ad2 0x239452187850006 0x123c3fd87e2809b)) (q (w 0x13644cd845708e6 0x1b94430407980a2 0xd0c67140c390ae 0x1f940188501045a) (w 0x474421865f14ba 0x1364026427b80a2 0x32cc3f0404d8ad2 0x55a0eec46103ba)))) (q (q (q (w 0x26cc0d181dd0052 0x28ec026899d09f2 0x1c8413d805105c2 0x153c26c856900f2) (w 0xbbc29841578d06 0xc460c823105da 0x290c02687f70052 0x7762b484d90f7a)) (q (w 0x12b20e1c0510386 0x2644046853d0c56 0x25bc4b0884b12f6 0x256c454897484f7) (w 0x20944bc42d592d2 0x25b423cc95f05c3 0x7d413d82d50dc6 0x8c41168c5505da))) (q (q (w 0x1f9401884f90a02 0x474421865f14ba 0x11c426c844f0386 0x1cbc3d9856900a2) (w 0x1e406181570bf2 0xae2a782270056 0x251a03cc5010fc9 0x1a145608459039a)) (q (w 0xf6a061c5bd0bc2 0x30c575870b03f2 0x37c08d86d90dde 0x1f943ea87610b7a) (w 0x30e2b4805111ca 0xefc0f7834d10f5 0x14042dc8ce3030e 0x159c2a780c309f2)))))))) (q (q (q (q (q (q (q (w 0xd9c2e084090ae2 0x1ec416987c082af 0xf4c1eb8343087e 0x16e46718187077e) (w 0x1d5c47284f90a02 0xd9c0ab811d0ec2 0x15c42a780511702 0x14046578ce282af)) (q (w 0x153c48180c306b6 0xb8c11540c38812 0xf5c1a187b1039a 0x16e467181a507a6) (w 0x23943ca84f90a02 0x48408e87610eae 0x1c8432881570186 0x15c42a78051044e))) (q (q (w 0x6d40f740c38812 0x70e371888f02af 0xfcc5bb86b91809 0x222448181211132) (w 0x21e44898b29076a 0x1cac0e189171232 0x1ae4355891283df 0x301422284f90a02)) (q (w 0x22643b083f311ca 0x22244818121023a 0x2ca40da83b50cba 0x245c48c88790e6e) (w 0x30c32881ef0386 0x89c2e0845f08aa 0x153c02884d90ace 0x70a061c02b0ae2)))) (q (q (q (w 0x1ecc2b885670dca 0x89c01580c30ca2 0xac5c9890e8057 0x302a015c5490a96) (w 0x1942061c31d15de 0x24b20e1c57d0386 0x9f20f7c9970ea6 0xd3c1f183e9038e)) (q (w 0x33aa0fcc027069a 0x9ee07b856d0aea 0x8c222cc025174d 0x24b2252c025005a) (w 0x195436c45759082 0x18c42fb45cf8cae 0x1b8c2ba886c8bf3 0x223c37281568aeb))) (q (q (w 0x13e428086aa82af 0x1c3438f86888c57 0x1dae25b86ed0e12 0x1daa16bc2d70f61) (w 0x196c43381f70686 0x206422a845108ea 0x1443ae879d0ec2 0xe5c19c465b8a9e)) (q (w 0x1b84430479d8396 0x8c42058a848f7b 0xa401883370672 0x152c3ce84d904da) (w 0xa0c19c426d8e46 0x1bbc1ea47c18396 0x1f045ae87b087ab 0x140437684bc8f93))))) (q (q (q (q (w 0x197a3e5c70b0e12 0xce411886d71902 0xf643d881cb066e 0x1f261ea87c90f96) (w 0x1daa3f1c6e11269 0x269c433826707a6 0x72c40c8a5d1086 0x4744f0876103a2)) (q (w 0x13642a78051063e 0x7023b5c5490a96 0x1154228886719fa 0x135c11847f781d6) (w 0xbc22a864a89af 0x7f428086888c97 0xc9437783450e1a 0x196a3fdc26707a6))) (q (q (w 0x198a32dc54f091e 0x7444178339051e 0x27840e7876a904b 0x1c3415786cc8ed7) (w 0x1b6419087b107b2 0x149c3f6855b0396 0x297432f847510ce 0x13643e4871f104a)) (q (w 0x204c3ab85490a96 0x1443aa87a30ec2 0x153c02889d70a9e 0xf661f58442855f) (w 0x151442e826910fd 0x232c632896884d3 0x1c2a366c0271242 0x11d429346818d02)))) (q (q (q (w 0x1c7c384470d891e 0x1f261e986ef0ff6 0x1fee18f81cb134d 0x117c19b8323055d) (w 0x1fea421c54b03a2 0x15b41cd47fb83a2 0x1e943e1852711f2 0xaa43e087b10eb6)) (q (w 0xce411682310642 0x1440e78029066e 0x15242a584d90a9e 0x3dc0c589d68eb7) (w 0x149a454c0db151e 0x1e043df8347133a 0x1e9429343478efa 0x1df611687b111f2))) (q (q (w 0x1c2c46bc1730b71 0x26744cd85e116ca 0x1f2c27c88d69223 0x1e8c3d587bf11af) (w 0xb9417189110a4e 0xd1c09283d50efa 0x151459b8b5d0ade 0xbc01684a5045a)) (q (w 0x2e3c45481d5004a 0x1c8406d854f00a2 0x328c4498530868f 0x196c27c84d314ba) (w 0x1ff42a285b30332 0x1d842b88a8f0fd2 0x153c0288b8f19fe 0x196e1a3872101b6)))))) (q (q (q (q (q (w 0x1fac17288171a05 0x1f2c28086ef0f6e 0x7f42b7870b0e12 0x151459b8b5d0686) (w 0xbc01684a5045a 0xac1a3865b004a 0x1c845c7854f044e 0x26744cd8a42868f)) (q (w 0x1bbc1bd87088cb7 0xf1415a870a9223 0x123c5ae839b045e 0x1f943f589af0f9a) (w 0x15bc2b48b8f11ca 0x9e400449279222 0x2444493850108e6 0xabc19183350cb6))) (q (q (w 0x153c02881cf0396 0x15bc2b4854b14b2 0x1c845c785491086 0x9b43ad82ae8013) (w 0x152400483370646 0x1c842a78051171e 0x15bc46b88e48013 0x134c3e5426d971e)) (q (w 0x16dc2d9827982e6 0x32444eb826d0a8a 0x2e3c00480fb01d6 0x26390854f00a2) (w 0xd0c1cd82830455 0x33c63d42af8796 0x7dc28086890ade 0x3494525870b0f96)))) (q (q (q (w 0x1f243fd8333055e 0x32443ab88190f8e 0xc7c08e876b01f6 0x89c1a38a590012) (w 0x1c842a78051171e 0x245c0ab886c8013 0xd1e3708a6e82af 0x189c3adc68f0bdd)) (q (w 0x1dae46289648c4f 0x1ec45e283cd082d 0x156c36c83210656 0x297423a88670fe2) (w 0x7444eb87570eba 0x1f2602884d9039e 0x22ec3868cdb0461 0x1d743d887a3178a))) (q (q (w 0x1444eb87570eaa 0x157405481248e1b 0x1df43ba875f096e 0x2f14176840b0826) (w 0xa411682310552 0xcdc19c83210e1a 0x14426c879d0f92 0x11d43f587f08153)) (q (w 0x1fac316440b88e6 0x246a2aec4730816 0x4f2316c87b076a 0xfb4460470d86b6) (w 0x1d7e013871517c6 0x9c1f688c11421 0x137e26f86648eeb 0xb5a332c77506a1))))) (q (q (q (q (w 0x18ec2ea42d785c6 0xe4c20142e38cce 0x5d42af4403872e 0xaa466d822c82eb) (w 0x157e3ab87b105ae 0x1ec23e4ccdb0a4d 0x192a1e1c3c3079a 0x107a325c475091e)) (q (w 0x177c0c786d9065a 0x63e118822b19b6 0xace15882b302ed 0x8ac15682ab02ed) (w 0x157c11542ab8566 0xe5420c42ad963a 0x177e35582f6865b 0xadc15c818902ed))) (q (q (w 0x2c741178aeb19b6 0x1ec425b814718f6 0xbc466d41898eae 0x12f43d582068573) (w 0x1082421c47308ea 0x74426c88670fe2 0x173c4f085490a96 0x1ec2210c475063e)) (q (w 0x2972462c22b03ee 0x235e2a4854b09b2 0x1fd2493c1fd18e9 0x110a2adc55b06fe) (w 0x73c4f0493b876a 0x108446b494581f6 0x10864a2875d11b2 0xe5c1c98bc51189)))) (q (q (q (w 0x265a462c31f0666 0xaec3d849478dc2 0xaee192833f0682 0x206463d868b0291) (w 0xe0c36c433f8ec2 0x88c2e38959868a 0x2dec19f4967864a 0x259c459497398f6)) (q (w 0xb9432986a70f62 0x31ec4b9814916f6 0x173c2ae42e58eae 0x15a45fa832b0726) (w 0x11441188c190b66 0x153c028848f0916 0x32443b588e48657 0x25ce2a286a78a96))) (q (q (w 0x11cc028872f0656 0x99c2ae432b8a9e 0x114443388430646 0x25fe44489249087) (w 0x210c43289891272 0x4742e788669087 0x11440288843063e 0x1c343de886c9087)) (q (w 0x7dc386c76d0f36 0x1d5c36c86f10f62 0x36c67e832f030e 0x15a42a485b501ca) (w 0x8c40e588430976 0x115c247848b045e 0x12242a9854f00a2 0x1444b9832b0dce))))))) (q (q (q (q (q (q (w 0x2fd2195c54f08e6 0x122c60c89b30826 0x144353872f00a2 0x32fc2a244bb88e6) (w 0xcd225dc72f0976 0x219c191855d0ed2 0xc7c4bf46a78816 0x21944c485cf1272)) (q (w 0x3244353854a8ed3 0x11cc2b4856f11ca 0x61c072870c8d4f 0x69437882d68e1b) (w 0x1c3418f81210db2 0x1d543ab85b50f26 0x33f4245845110ce 0x15242a280db01f6))) (q (q (w 0xcac25d87690d4e 0x154c2a7805114b2 0x1fca195c6e70912 0x1f741c9840d0b7e) (w 0x118419a89b30fb2 0xc8c4ce84f90a02 0x14405481dd0006 0x150c2b785690a9e)) (q (w 0x47421040a98e5e 0x1dac05441dd80a2 0x150c195854f03ba 0x297432f8d0c8153) (w 0x1b6432d87f083bb 0x1f341cd837f0b9e 0xcdc3f087df0396 0xc1918461066a)))) (q (q (q (w 0x24941f683508843 0xaa43be89891272 0xcdc116832103ea 0x7740e789450f82) (w 0x2a42108a5d0cbe 0x153c0288a590a86 0x2a62b785690656 0x8bc1988343082d)) (q (w 0x68c4eb8cdb118a 0x1d743ab84c90326 0x153c02880db01f6 0x63c4eb41dd8e5e) (w 0x173c63d831f065e 0x1440ee86570972 0x1cbc07d80db0a9e 0xccc21689d6831f))) (q (q (w 0xc841c981930822 0x1d743ab8bc50992 0x153c02880db01f6 0x152c195818f0ed6) (w 0xaac103418f8152 0xc84197814b0456 0xe1c1c1817683bb 0x7760ee86d90fea)) (q (w 0x81c19782670fe5 0x64466d822f0462 0x275c0ee85b102e6 0x1e8c3ab878b001a) (w 0x258a0b9c0db0eaa 0x11e20eec9530bf2 0x77616a81dd0dc2 0x265c155c6e112dd))))) (q (q (q (q (w 0x7d435781dd05ab 0xe0c1318a4b09be 0x5cc18f86d90fea 0x13e428085030fe2) (w 0x204c3ae8471133a 0x5ce2a7805101b6 0xc8419782d70f91 0x7763aa87a30eae)) (q (w 0x137c2d881910bbd 0xe0c131826702ee 0x77436c87f5070e 0x1d5c3dd881313ae) (w 0x77606d875d0fe2 0x1fd42ad8383012d 0x1fc40ee831f0db2 0x13e4280850302e6))) (q (q (w 0x63c3b588e5133a 0x36c07d8c910eba 0x29642b480a90a96 0x25e195854f00a2) (w 0x2a649a86cd10c1 0x5ce49982e31279 0x326a054c6e10151 0x2bfc436884906b6)) (q (w 0x2a40c7c6e7176e 0x2a64eb81710322 0x3ec06d80e500a2 0x7760c3872b0e5e) (w 0x24d41da843d0889 0x232c4b488831146 0xcbe37082e3804e 0x5400f801b1019)))) (q (q (q (w 0x1adc29987190b36 0x25b431d85d5095a 0x265c57f895f131e 0x8ac1df81c9065e) (w 0x34b40fe8d2500c6 0x29640ee833d0242 0x31ec268844f08e2 0x1cac397871d096a)) (q (w 0x134c2da81870b66 0x153c02880fb14ba 0x15142a480db0656 0x9c1138009012e) (w 0x1cac39780a883bb 0x166c26740a9830e 0x316c5f7871704fa 0x25b4222863b0762))) (q (q (w 0x2bfc4af898f111e 0xde41978bb7132e 0x349453a83bf07be 0x2a419e812103fa) (w 0x1cac0c381dd05a6 0x16cc2da871d0e5e 0x12d426884d318f6 0x3ec3ab8a5d0fa6)) (q (w 0x15242a280e501b6 0x153c0288a59012e 0x9c11380090656 0x1b641bf8cee812f) (w 0x157420587eb0b5e 0x2a62e784730936 0x257c4c782e112d9 0x7f405486e3132e)))))) (q (q (q (q (q (w 0x11c43d985750682 0x8b42a782ef03ea 0x754012802d0462 0x15a400482270e5e) (w 0xac2a185710ade 0x1b8c2c140a9812e 0x89c341815703bb 0x15c42b380a9012e)) (q (w 0xbc0cd81d48153 0x89c170c545192a 0x62c26985b48657 0x36c32589d714ba) (w 0x2462197c051005e 0xd9c09e43418dc6 0x7745db891710da 0x154c2d985b5030e))) (q (q (w 0x39437384890916 0xac05485450a9e 0x336a1c3c227012e 0x134c32c85b50332) (w 0xcbc1c38a5d096a 0x153c017805103aa 0xac11380db0a8a 0x21e204bc0a9012e)) (q (w 0xbc0db40a98a0a 0x22a20dbc5450a9e 0x3042197c54f00a2 0x328c412839b0e5a) (w 0x1fa440987c70ec6 0x1d7415687b50abe 0xc8c19087610eae 0x15bc22f8455051e)))) (q (q (q (w 0x152c41783370672 0x7445b78a590a92 0xe6e0c989d6870f 0x1d743ab88c50992) (w 0x149a1efc54f00a2 0xbc466d81a50242 0x198c39585b90d62 0x13e42808473051e)) (q (w 0x239442e891d10fe 0x204c52c856f0a86 0x1e8c3ab87951922 0x3ec07583df0eaa) (w 0x2dbc2a78051070e 0xe14293440b83a2 0x1dd403444218462 0x1c52034c9431236))) (q (q (w 0x4c00a83e70d2a 0x6d40b28673014e 0x216443d89290c5a 0x1e32216c0270cca) (w 0x22444978991036a 0x10f6013886f11ce 0x10f4332842d1259 0xf740348177028a)) (q (w 0x9fc131825f03ea 0x12f466c87630aae 0x13e465180c5017e 0x336c05e81910b6a) (w 0x7445b789d70842 0x1d5c3e988130fd2 0x2e5c02887550f46 0x1fc5f7821a80d3))))) (q (q (q (q (w 0x24dc09c86310bee 0x24f452f8373113a 0x2fe5cb894310b6 0x59405c800f014d) (w 0x233c13e814f13b2 0x2ddc339830b0602 0x17e4452888507e6 0x15e45ee40a7804e)) (q (w 0x316445840f0aee 0x22840a2c3f30f2d 0x2bd416b425f92aa 0x17e443142d78456) (w 0x1cea053c25f014e 0x22c43398b4d0aee 0x29e06280a71122 0x263c58185f912f1))) (q (q (w 0xb5c0fa80a7132e 0x61c0d280bd017e 0x328c1c884f70b6a 0x48451f833318f6) (w 0x2e5c034833d063e 0xca42e080090dce 0x1fa4072847114b2 0xf7c3ab87951922)) (q (w 0x1441c380fb01d6 0x299c0e88b6f0a9e 0x89c205854508b6 0x135c4594069812e) (w 0x16cc2978ca319b6 0x102c53380690e56 0x1fa407580fb03a2 0x25c1c38c911026)))) (q (q (q (w 0x1a62a78051044e 0xe241cf84131365 0x81c090834301ba 0x204c3c387a10f9a) (w 0x2d9c5c684f91016 0xa14154805116c2 0x55c5948918814f 0x2fe05486830386)) (q (w 0x1eb406e839f0711 0x6943c987890f8a 0x16e405f81210686 0xbbc39582f10d52) (w 0x1b4c2de865d014e 0x8b415482850dae 0xb40e985e716c6 0x150c0ea8bbb004a))) (q (q (w 0x159c2b4856f0ae2 0x25c2e08009044e 0x29e2a780690056 0x62404a8c8102b9) (w 0xb9c0a386d90de2 0x12f429885bd070a 0x62c2da84f91946 0x343ae89d704d6)) (q (w 0x1443b087fd0fd2 0x244c0a28898812b 0x31637180bf921a 0x245c0c78bb316a5) (w 0x6c2062c0c5131e 0x239c42588b106ce 0x194406280dd9232 0x1ec416982a70d06))))))))) (q (q (q (q (q (q (q (q (w 0x4845cb83250576 0x17e449b40c5804e 0x5164a1893d14be 0x2fc1d783670675) (w 0x25e42fc895e817f 0x37405fc0bf131e 0x8bc0fa81450ca2 0x31436c87f512ce)) (q (w 0x17040e481cd0b8e 0x3160138121172e 0x7b41f38367088d 0x2fe01380bf038a) (w 0x246406ec6e3132d 0x9fc32880bf028f 0xaa40fa82f7028a 0x314118822d05a6))) (q (q (w 0x16d40c3819919b6 0x12e428085030b66 0x170423f8ca3096e 0x1d843f4847101ca) (w 0x2e5c02887570f76 0x75404a81210656 0x299c2a2845f08b6 0xac06d854f014e)) (q (w 0x89c004809700d2 0x22641f98714817f 0xd9c5d9833a818b 0x55c062891882af) (w 0xa9c0e486830ca2 0x7f419f86770456 0x2fc4ce83850292 0x245cb80950242)))) (q (q (q (w 0x116c1958a6701ca 0x151422f876103aa 0x153c0288097014e 0x1a401580db044e) (w 0x336c1728d2c812b 0x16cc0cc84f91946 0x254395832f0b6e 0x117c0ea87610fd2)) (q (w 0x89c0538a670a8a 0xac06d80970012 0x262a7805100d2 0x2daa015c32f036d) (w 0x24844b488a30e6a 0x1d442440698dc2 0x261402280ad009a 0xef424c4075915e))) (q (q (w 0x8c08284610912 0x60c0a68075101a 0xffc0d387db0302 0x24b4457888f0fde) (w 0x1534034898510da 0x161c2c584d90afe 0x309c3738a590b4e 0x1d616a854b0a92)) (q (w 0x256228847710cd 0x25e2bf858b00d1 0x29e25e811f1921 0x1264406808319a9) (w 0x154c09d806300aa 0x1564c28489012a 0x2c405680151019 0x134c2dd81a31092))))) (q (q (q (q (w 0x150c02a8a4309a2 0x156013898501ca 0x212205fc47711c1 0x8bc16982ed16b6) (w 0x2fc4af804f008e 0x23946488045101a 0x5440a680550a8a 0xffc0d381810306)) (q (w 0x161c2c0872f115e 0x24b44c7888f0b16 0x1b9c04b898510da 0x3ac07d80f90afe) (w 0xb54113800900ea 0x2e1c2c38b5e80ab 0x15244178c270f3a 0x164c053407583a2))) (q (q (w 0x2db445240978b2e 0x2db449140a78e6a 0x1d5c0ff80a716d6 0x1cd4134845b1a02) (w 0x162c0e88b6f0afe 0x15e4052816e817f 0x145c527827d17ba 0x5440a78ca10d36)) (q (w 0x69c0c081830e36 0x24a444588ab07fe 0x162c05f886911b6 0x3ec07c80e50afe) (w 0x8b205fc02701d6 0x2eb44bc4047808e 0x11e0278046818b 0x3ac2c3858109f6)))) (q (q (q (w 0x7445b7807501f6 0x259202ac00900aa 0x162400440758dc2 0xe6202ac0550293) (w 0x25a20abc4bd170e 0x1a44b7415d8dc2 0x2dac45741898dc2 0x162c0c48997125a)) (q (w 0x250a0c4cb970afe 0x71c1a4418f887a 0x6262c481888363 0xc8c4128757101d) (w 0x152c19b8b8708be 0x22ba0dbc1d10a92 0x24b45b581cd8b16 0x15fc5cb818f017e))) (q (q (w 0x74402381b701f2 0x89c00480550312 0x16442ca8156817f 0x11c0db8c91017e) (w 0x1540c481d116de 0x169c35940558012 0x309c3ce84d91192 0xbbc06685490a96)) (q (w 0x136c35940bf8e5a 0xee01d81ea82af 0x55e59181570979 0x16b435984db1191) (w 0x11c0e58331083e 0x33445f81571922 0x160405f872d05de 0x2ed419880468313)))))) (q (q (q (q (q (w 0x151447285ab1922 0xbbc06688bf0312 0x2405fc0bf0e5a 0xfb45a840cd80aa) (w 0x1b8449089350313 0x2cfc0d7893a831f 0x24bc5cf889106b6 0x15fc0c7886f1286)) (q (w 0x246c54a889c836f 0x72c46441d58e6e 0x7d4169822b0d66 0x6bc1da8349087e) (w 0x2e7c448835b167e 0x7544378943125e 0x30ec33b857f036e 0x24b41f6871a836f))) (q (q (w 0x19dc0db89971282 0x15fc2b785a71876 0x246c5b5889c836f 0x7ae031822e83ab) (w 0xd2409c82d303ea 0xd6c0d783b5087e 0x24bc5cf8891167e 0x15fc0c7886f1286)) (q (w 0x7d457c81ea831f 0x6d44df8c9b0272 0x24b444788af06b6 0x63c4cb894110da) (w 0x1cac0db854901ca 0x162c2c3858114b2 0x1a8c00482270dce 0x1560a480cd00aa)))) (q (q (q (w 0x117c43983230ec1 0x15242a5882f066e 0x165c4eb40cd83a2 0xcdc066845f0646) (w 0x275a066c1d10a96 0x3ec5b7845b012e 0x74402380cd01d6 0x15145c38d00812f)) (q (w 0x3ec0758757012e 0x7445b78047019a 0x156004822700aa 0x1d5a04bc11d0ea1) (w 0x136468080cd823a 0x173c4a285490a96 0x1fd20a4c31f0246 0x17a43f686d90706))) (q (q (w 0x105a0c7c31f1496 0x1a1c0c783430446 0x72c198892708fe 0x1d7405f88c50e5e) (w 0x16042c488190fd2 0x161c472854508a2 0x1d5c2e78d011922 0x48c4a2814901d6)) (q (w 0x5cc49a40bf863e 0x2cbc1f982e282e7 0x5cc37088a312de 0x25e41f989ba82e7) (w 0x265c4a0898f15fe 0x31c3578b9702e6 0x292c0e482250446 0xe0c34680ab0666))))) (q (q (q (q (w 0x1b643fa826706fe 0x206418f833d0fda 0x1acc17881a482e7 0xadc345872b007a) (w 0x5cc0fe8d250bd2 0x136c26e80bf0a9a 0x1514227845109a6 0x16242c08d0111ca)) (q (w 0x1e443b8858b0b0e 0x1d443aa87571032 0x52407c80eb1922 0x173c4a28009044e) (w 0x2fe02a831f0246 0x161c68088e50731 0x27840758c910eae 0x173c09180bf03a2))) (q (q (w 0x2402a831f128a 0x2fe347849c80ab 0x4920a4c3ed0e2d 0x3425e87810b2e) (w 0x3607580fb1922 0x1ae23b806b092d 0x25b20b9c05503b9 0x5cc48b818f8dca)) (q (w 0x524482417380aa 0x9ea0dbc9191206 0x2c1444e41eb81d2 0x6da0f6c85b1286) (w 0x6de48c89050e6e 0xf9a103c0250935 0x9c13e4223804e 0x8be01389a4844b)))) (q (q (q (w 0x298a12fc02707c9 0x9c33a4267804e 0x9ae0138a4e84d3 0x2ae213dc027074d) (w 0x9c561427d804e 0xaee0138ac8850b 0x284215fc027057d 0x9c57e42d5804e)) (q (w 0xb960138b0085af 0xfda173c02715e5 0x9c00a42f1804e 0xbde0138ad4802b) (w 0x7a00dc0270035 0x9c042401f804e 0xb1e01382c6810b 0x2b3a185c02717a5))) (q (q (w 0x9c21a432b804e 0xcfe0138ac4865f 0xbfa1bfc0271795 0x9c56842ff804e) (w 0xe160138be28707 0x23321c3c02713b5 0x9c14f4389804e 0xe660138c4e853f)) (q (w 0xa8a1cfc02714e1 0x9c0de42a3804e 0x5ce1108172804f 0x25620dec6e3121d) (w 0x2f0448c4325864a 0x3f21d3c899120a 0x16ea1dec11d08b2 0x1d840cd84bd09a6))))))) (q (q (q (q (q (q (w 0x21ba1eec02f0eee 0x36c4eb43df8272 0xd4c1b3885887cb 0x7b60f6891a86a7) (w 0x1ed21f3c2d3087d 0x221c40e43f7878e 0x108606d85488817 0xd4c0e483af0675)) (q (w 0x1d5c0db804703da 0x162c2c48d011656 0x117c22d84210afe 0x88402c80550012) (w 0x15142a480e502e6 0xd4e27f8d0083db 0xd4a210c3a7122d 0x151422d842d88be))) (q (q (w 0x240f68173086b 0x6dc48b41ed8442 0x15c40e18420836f 0x16402a858b0b12) (w 0x7b42b385c10afe 0x70e0b982210012 0x13f20f5c1eb0a95 0x2f5c0ff82f50bce)) (q (w 0x31c20f6c1730b7a 0xcb20ffc6f3072a 0x7fc36c87af0702 0x11c07e85c70336) (w 0x1fac3bc83e5000e 0x151422f845b1a02 0x5cc02c80550a92 0x16042c485870b16)))) (q (q (q (w 0x70c39782210012 0x1cd433b87d6800f 0x22641ff8b6b0e36 0x169c37189031232) (w 0x15402c8b2b000e 0x16242c581c30afe 0x22003c2210012 0x1c1108173086a)) (q (w 0x8842168008808f 0x11c2b7800702e6 0x74c5b38b6281fb 0x7fe147839c83a7) (w 0x2dcc3e881d306a5 0x205c07e854b077a 0x23943f5877b1022 0x11c2b885a70ade))) (q (q (w 0x16242c0800703da 0x16402a80090b0e 0x1e11081c302e6 0x2600a801f1039) (w 0x207a023c01f1019 0x7e00a801f0036 0x261411080550379 0x89c42a4007800e)) (q (w 0x116c1d14055800e 0x222a02cc5470a8a 0x12aa07ec93d0356 0x2a7c0a24173811e) (w 0x16042c38058828b 0x1a5c55b41bd90da 0x74e08c886c8387 0x216a0f6c0f5122d))))) (q (q (q (q (w 0x21ba147c9051a2e 0x23fa17ac9191a2e 0x6bc20a432d800e 0xcb453388af12be) (w 0x23fa1c0c0e5037a 0x6f4003838106d6 0x30fc48941bd8a92 0x6f44a043819132)) (q (w 0xe560918c90837b 0x88c13481c30881 0xc440488647144e 0x4c00c880c8387) (w 0x11241d5822284d3 0x88c221439d888e 0xe7417c8303156e 0x6f62c581bc873b))) (q (q (w 0xeae2dd803d19e5 0x21b40f280ef1701 0x22421dec0e512da 0x25bc07781e5075a) (w 0xef21d6c0e510de 0xef62a48055037a 0x88a0f6c1ed10d9 0x108622184490606)) (q (w 0xef62a483bd03d9 0x15fc5e1858b112d 0x10d637288ca885b 0xe1a21ec9ef0399) (w 0xdac21f845995ae 0x10f223cc3f3036a 0x263c39e831106d6 0x223a21ec3bd065a)))) (q (q (q (w 0x11e645780f908f2 0x55a24cc2df0349 0xccc6488cdd0502 0x1cac003831f0246) (w 0xb9c496449b81d6 0x223c1d8849b093b 0x15141b584790722 0x74134447981f2)) (q (w 0x161c2c0891708f2 0xef4196818f0b16 0x17520c7c43d037a 0x6f631e81e30cd6) (w 0x102a0c7c18f132d 0x740098019038e 0x63e0c7854884d3 0xcb63ca84990f61))) (q (q (w 0xe9a0c7c18f1281 0x324426a43a78dc6 0xe9c07a88590246 0x16042a487370292) (w 0x15fc0c7858b0b0e 0xef61c3843e874f 0x63c1d386e305e9 0x15fc5e0884e874f)) (q (w 0xe0c441440b8b16 0xebc21a81e51146 0x3d42c1873706ca 0x15fc072840b01de) (w 0xe9c2a4858b00aa 0x3d42c141e5831e 0xbd41d685488707 0x79602a83a703ca)))))) (q (q (q (q (q (w 0x27bc21083a5070d 0x1cdc45c8899035e 0xe1c22343a786d6 0xecc1d28223075b) (w 0x1aaa205c7370842 0x3404591872b09b6 0x10b43ab876111f6 0x1b8c47480eb0246)) (q (w 0x19dc2a48545005e 0x23ac44b83f30e32 0x15fc39b8149000e 0x2752216c5810b16) (w 0xfcc0dd4435835e 0x64010889f076a 0x10d4205801d0026 0x2964010c36b0e6e))) (q (q (w 0x162c21686e3074e 0x232a216c18f03ca 0x8f418d443d8dc2 0x49c4978b3f07be) (w 0xf7e5cf81af06d6 0xdac1cc81e304b9 0x114420a89608733 0xf7c0918c91097a)) (q (w 0x3e444883b50a8a 0x1c480836b01ca 0x6bc2c085870b16 0x15245cf86e31232) (w 0x110c1f1838687bf 0xe1c58b44798892 0x126623c83a505ae 0x63c0f2842d07bd)))) (q (q (q (w 0xf7e22d8d0083cb 0x63c0f286e3051d 0x12de5f782e4885b 0x24ca25cc4011859) (w 0x151425e8451082a 0x270c48d81231922 0x241407c887d034e 0x1c47680e50dc6)) (q (w 0x12ee44e85491286 0x324425e845b0fc5 0x272c09185490a8a 0x161c2c084bb0f06) (w 0x7940c780070b16 0x21620c7c42d024e 0x218a0f2c90301ea 0x3244430842d8f9e))) (q (q (w 0x1aec2878a6b01ea 0x1d3c2278bad0e36 0x12ee37385550812 0x135642780f51131) (w 0x215a26bc0ed10ad 0x136e0f28395021a 0xd4e2a284d306a5 0x23c29e86470965)) (q (w 0x68c533882710be 0x113c09585bb10c2 0x127226ec72f0a8a 0x7140ef84dd06a6) (w 0xbc072833b0dca 0x10243a785490a8a 0xd4e373855500aa 0x134c68084db0979))))) (q (q (q (q (w 0x127601785810b0e 0x127426dc12b10d9 0xb9a24ec5450a92 0x6f425d41b18362) (w 0x146c26984bd0362 0x1024373874f089e 0x135424e83ff09b6 0x16042c3858b0afe)) (q (w 0x6c602a85490a8a 0x13fa25dc0ed10b1 0x13ee2a28549005e 0x13ec25d84270699) (w 0x134c2d68d01097a 0x1b941a984dd0722 0xbc2c085870362 0x1d3c39785490a8a))) (q (q (w 0x1b9c2aa80550812 0x12f401784ba8363 0xd4e2c3858109a6 0x34041a9810d10d9) (w 0x136c2a2802f09a6 0x43602a854906aa 0x12f426b80f510d9 0xbc2c0858709a6)) (q (w 0x6c408685490a8a 0x48c1ee410d89b6 0x1cbc49680db0363 0x7321a9c329024e) (w 0x16042c38353160a 0x73608685450a92 0x29bc04586471741 0x63a1eec44f106a)))) (q (q (q (w 0xe5448b41cd839a 0x22ba213c549125a 0x12f421384bb9386 0x16042c3858b09a6) (w 0x2d6c2a944d78a8a 0xc4c0228143103a 0x21ec648808b0e66 0x394481889b106a)) (q (w 0x13ee1ca8c0689bb 0x162c37384bd09ba 0x151401785810b0e 0x13760d1819b030e) (w 0xc4c0be8b4f0899 0x14f450c84ad0e66 0x257c424863d0122 0x1144457896d111e))) (q (q (w 0x113c2c584dd08b6 0x1024373874f0d46 0x66c0c3854511fe 0x135c2dd84bb0346) (w 0x15242c58007039a 0x5f60c7810d0e5e 0x12f20e6c36911fd 0xd7c2c08587084e)) (q (w 0x109e00381cd11fe 0x1a3c05f8a9d0545 0x24429e83130922 0x257c424863d037a) (w 0x61c0d188af12da 0x116c26984510b76 0x4340be88ff084e 0x15fc00386e70e9e)))))))) (q (q (q (q (q (w 0x1514227858b0812 0x21b205fc18f0e5e 0x16042c384bd01da 0x136a086c545005e) (w 0x1514086c10d09a6 0x15120bec18f0a92 0x16042c3854906a6 0x2caa0dec17d031e)) (q (w 0x5f409381bd067a 0x21220dec58b0652 0x16ec0d188af1886 0x3942c5849d09ae) (w 0x1cbc2a481bd11fe 0x162c25d8007031e 0x1c0e6810c837b 0x4360c785490a8a))) (q (q (w 0x63c08684270939 0x55c209849a839b 0x12420abc72f072a 0x14f41a9c6cf0d1e) (w 0x19040ab898f0626 0x21244b6895f0116 0x61c0d18917115e 0x134c22885bb125a)) (q (w 0x23fc24e81cd08b6 0x161c2c58007021a 0x15242a2844f0b02 0x6f405f818f0e5e) (w 0xd5c1aa8054817f 0x3b426984bc821b 0x15242a2802f0256 0x2fe05f89968257)))) (q (q (q (w 0x5f41af81bd132d 0x2fe00380bf11fe 0x11e00a801b008d 0xccc66e8281082d) (w 0xe4c1cb87b482fb 0x736108869e837b 0x4ae2c385810255 0xd5631e86670ba9)) (q (w 0x17421abc2a31749 0x32840c144278b7a 0x12762008c2e8937 0x1ef226bc6e3017d) (w 0x215c1ca84bd08b6 0x15142c385810256 0x244a26dc54903ca 0x215a26ec86901ea))) (q (q (w 0x13f6534884d01f2 0x13fe48580f510c1 0x2fc0c784d709b5 0x14d424089a089b7) (w 0x14162008ba88a07 0x143e00e80131039 0x53411280a11039 0x143c0b78169029e)) (q (w 0x1a6437b87128a4f 0x149c2bc85770012 0x248c282850f04d6 0x116c00680450f9e) (w 0x160409380e50afe 0x226c52c887b034e 0x152448185a30b16 0x13ec25e40098a8a))))) (q (q (q (q (w 0xd4a27dc5810b0e 0x14f418987350c8e 0x55c048883d12d2 0x16ec4a981a70346) (w 0x1144479890b1146 0x56427d845b09a6 0x1514017844f000e 0x16042c3858b0a92)) (q (w 0x135c26d80090e5e 0x6c20abc18f017e 0x12f427d839501d2 0x15242a2802f08b6) (w 0x16042c384db024e 0x220a074c18f0e5e 0x3a4485815994b2 0x135c26d800902ae))) (q (q (w 0x1b8405f4009817e 0x127417240098012 0x13ec22d82aa81d3 0x24bc2a2802f017e) (w 0x135c2a4891901f2 0x14bc41340098012 0x55e0c381a90b76 0x54411280a51041)) (q (w 0x33b40b78169029e 0x214c282869904d6 0x13740ab849b0363 0x2dac1ff87350e36) (w 0x162c2bf84fd09aa 0x22620abc54901ca 0xb9619e89fb1386 0x1a2053c0a71155)))) (q (w 0x23ea1a9c33d08b6 0x12765b587350986 0x11f438986771641 0x127445580a70e6a) (w 0x1c1728353001a 0x16042c5833d0afe 0x4ac0ab85450a92 0x3538e5e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,32038674289823494663454724),(3,8121024553),(4,55010773916966038264340572),(5,9334939813788456820884),(6,2150170653798176376842518299582470),(10,119860593524869),(11,549711271242537766876087525511),(13,119860593524871),(15,1035947774888738918),(16,77078355922221554003591196),(19,77078356138407532741238946),(21,38689094629914847008194581),(26,972878685320454277),(27,8560118009301034123397),(29,98967322140813),(30,70376328110112),(32,70126110225834137407889544),(35,138553096519884),(38,17614299415390924500222979351278452742),(41,30830597097011191943839748),(42,92369178271848),(44,3911164657772364677145),(46,2150190464164015191796034448859142),(50,130857454854367),(52,77078356052794603559370782),(53,468414497984684039),(55,6174285849),(56,70377267757136),(58,16979419236),(60,274854729019115365490221441030),(64,69823878703367138647023751),(66,539803519761609985081052635269),(74,3911115107729827995666),(75,213858702639108),(83,77078356052819893132509214),(84,5755951639738425180188),(93,113260906135695),(95,76166975760222048821698652),(97,455617247536205812599328923742),(98,77078319276460525766557798),(100,14942110420226847948804),(101,468430992672546863),(102,218256749150212),(103,576530578875842633),(110,17047134334),(116,77380661294707545201705119),(118,27447730180),(120,238708374114467845),(126,8855162322339282550812),(129,56826191963905616159858828),(133,6936696433977169444957),(134,833266548525178984),(136,1148554810352263390),(138,77380144857966262361653417),(149,4464589499631189631001),(150,454899300049461268),(151,1153060608667254845),(162,314458794049219518925948073673718216704040),(163,17046683700),(164,1153061707239137463),(171,5172640901906052120378986696769560),(172,125354795368501),(173,6789163015433608175749),(174,139104327958628),(182,7564052382712138514580),(185,65289669010057028514947217),(186,4501428942933745721375),(190,21269676334469964804654777294580236294),(194,549711270910478344306996428942),(196,1148557008100139191),(199,38085627907365398196748352),(202,130618134431408136),(206,4722659250933036425233),(216,347130055942791821369308422363250263490584),(219,8191165085933495566388),(221,77378373754336013704224921),(222,14905446628856040955950),(223,62870599741582824055120008),(224,69825565777970),(225,2854842515301749611850048187881679133229727897),(230,72544367648387123878633639),(233,16912678967),(234,77380661294718533740445726),(236,1040435979876753577),(237,10773348923201055662084),(238,16979361844),(242,819754098428919829),(245,3911128621277287522310),(246,138550545940501),(247,1135013221117182006),(248,1026919682362613892),(249,1026919682631049348),(252,106115221610668),(253,7969898772232433369169),(255,11658833180482817392668),(256,463906499438460975),(257,10846928735012546469894),(258,10847144907794660253702),(259,3837283095438514364421),(269,819750800968704134),(270,1035923583082487942),(271,90713400713236),(273,1148524020670759074),(274,102266259734690),(275,92367097757721),(276,8523489359),(279,633902378470230605125892980893),(281,576496490592411665),(283,55530236583961),(284,77378373722804219242872991),(286,58337681405923517195878537),(288,91813382119477),(290,12147949592),(295,1319612968828518444),(303,869299742987010207),(304,941318848882679840),(306,140204444623079),(307,77378373727307818400473245),(308,1148524018791555126),(309,1139514621251829917),(310,123315156539183881429508127),(313,1144019871287582878),(314,12215296054),(316,67793224247928786912967519284475731999),(317,851279847053607069),(318,869298643609600157),(322,633883637574137181230851162269),(325,11693362435306314946569991057045713380834782887940),(327,864790094702936128),(334,633898146676301985933656662152),(335,4503239674595355770091976782979220),(336,8744747577974843482260),(337,1040433780048076967),(341,139654956302436),(342,1182081070102033059738792870109124513931247620),(343,52507081957034411745626263780780703772),(345,3468199576482506596378),(348,2292090563389149884055163708162052),(349,633898145016036472503902929055),(351,105015844151461),(355,1085473625552068770),(357,18777495633401980946102784999156989988),(360,576512434249138193),(362,1148522920622260386),(363,1139516821281816738),(364,15436521574),(368,36573474445595293266411541),(369,42540427879305119599566746548544192540),(370,77075773319495636639612958),(371,1148519072331563170),(376,77077913371508819166044296),(378,1144013271600185436),(379,633883637721715641268445642897),(383,77378373727300121617735825),(389,9408924972108614082722),(396,2292187139941694766760776815820844),(397,855784545857093785),(398,38690312209626795227201574),(402,53880029634598),(403,17531416866987303042596868),(405,76473450290564718738555040),(406,539026046698300879906028101568117159985176),(407,77078355922229802355146912),(415,633898145016018457555637633181),(416,139654956302388),(419,1139520669101891638),(425,347130054806850583153659698413780568080449),(426,9335137994714465509540),(427,631419546256369165737045360809),(446,15302303844),(447,9445881505702342918306),(448,42540468357466711502328050523767734302),(449,1139509668482326549),(450,9445881514498435940514),(451,869296994543542434),(452,5192923329041194566386265514852509),(453,70377267904603),(454,9298023808193998979227),(458,224853819301909),(460,38552257027463477718431273704848826504),(461,19647036965729667771318276),(462,633902376256387107658707255456),(463,71939646596761015184359593),(465,3911115110478942248964),(467,631425891714888518797667762206),(469,21269940107317381473816079426467921924),(470,633883637795511625312764182688),(476,18777495598732707710880014604138061868),(478,477902286077402023408755294368),(481,14610298723676822274079),(482,14905541226988472623148),(490,576530577600503839),(492,77378373745326616365760671),(494,4888625274986510152536070281412624),(495,1783483733333762117),(498,1992383481145001558020),(499,7121298999747529670705),(503,2039860),(507,122105418783589787358388268),(513,144297005627672252234122056335389779705860),(514,66497856833787026402869393),(515,224307486449757),(517,77078355922229801415622816),(519,5192923328738667914020240177209492),(522,7416419872882147139732),(528,633902376256405123706484179104),(531,468430992873914404),(534,8486186887576985731079),(537,316932297389292599456018276389),(538,869283249036443676),(542,16979877988),(549,125357748953220),(550,896305396087570564),(553,15089679871965743341574),(556,477902286077361482765301964957),(565,125358017413317),(566,1144046262788145326),(567,125358017388676),(572,633883637721715641268915421344),(578,113263121064070),(579,126457663250566),(584,38552277347015212295478140490153599112),(588,633901771793477301443631530144),(589,72544367756494956485935263),(590,631425892784813180374146220072),(591,74961961010689599970934920),(594,468400752277233669),(595,12027736554903102357510),(603,77380661380303426583543967),(604,9445881516150320652447),(605,1148556455794106398),(606,1837526928123871308),(608,923326993851793540),(609,1148518521636118681),(610,932334193106534532),(611,17047478430),(612,14610366300213301747744),(613,986377388634980484),(614,70374918823968),(615,119860593524899),(618,810734804546076693),(619,54708542462062380970664028),(622,1080962876816883733),(623,1639370194458222636),(624,15053119687028818821152),(625,1837526928862167118),(628,9445818464106941358256),(630,71637415128356456089854150),(633,9150413815810844991636),(637,32040039443465488073662468),(638,98966516727829),(639,1026919681288339477),(641,69823103940122639177228424),(642,1148544913472086175),(643,69826572312649),(648,99510097723422),(652,71939277553794800009076881),(654,3837377671030152536105),(655,1035953266741813289),(657,139099496022056),(659,36557583427753441495600314922736599094),(662,9150400305011962912921),(671,477432693026660356),(685,1837537925454864445),(693,58280491819028),(697,1085494517078286505),(702,12886384704),(705,139100301328436),(706,70374851346463),(710,127558852591655),(721,139100435546166),(722,69823350833183),(743,876594),(750,6612382481827327892586517643018246),(757,136905171468519),(758,131404995559591),(763,9408924972660920205478),(764,9408924972109151125670),(787,1148550411634647238),(789,4722875449008145948743),(807,12147302469),(808,10200973336),(815,30225949715258441121996806),(825,1139543210634780829),(832,4722938502151036977199),(833,12885426228),(836,13503521126143398363182),(847,1080995317645164718),(848,16710443045),(850,310765968152494085),(851,311992930123903306591904374790),(862,30226134187202777844858884),(865,153825244208546608332003628250051106717700),(899,745492),(921,55616823417928518548480145),(925,66499000599473590939918484),(927,141303955308656),(928,833231906056503320),(936,213856219611140),(937,140200686051509),(938,216055242866692),(939,218254266122244),(940,8191210155471317229725),(941,1148550411701772486),(942,222652312633348),(943,9445881514498435940416),(944,224851335888900),(945,3837377660034230853670),(950,12885721152),(955,15717068780756244143063044),(959,3252503),(961,833250047998459944),(962,3350807),(967,3350811),(971,1148557009375518910),(974,292763115857453076),(975,3350821),(978,3252519),(979,9408708759741464256654),(981,3350823),(984,1783483730447679532),(985,12080414772),(986,1819512527466643500),(987,1842030525603495980),(988,1139509666402172933),(990,139098422280216),(991,1769972933713313868),(997,1010197762369048400416150708286),(998,3350845),(999,66527366520839),(1002,3350847),(1005,3252549),(1009,139101106634816),(1010,262474119257666047147497807878),(1011,3318087),(1013,1824016129241759820),(1014,224307217989731),(1015,1783483732595425356),(1016,222108194734179),(1018,1837537925454839866),(1019,2576128485017606600862543424692230),(1021,21103644512121195802076228270145191940),(1023,756685010740740136),(1024,70377267658784),(1025,1026900988382969956),(1026,864771401797632064),(1030,138548264091780),(1034,1143994578694602878),(1037,1080944183911415920),(1038,819735405523927094),(1039,1035908187637710950),(1040,981897982155882520),(1041,810728206269186100),(1046,9408924951217557463185),(1047,3984965149811403989012),(1052,869295344739147911),(1056,100617462005913),(1064,8892371076208741654664),(1075,262470491963675848448988561414),(1092,140200686051481),(1097,4685981958111746252841),(1103,711649014467035166),(1113,544994935452770340),(1115,572019281995767839),(1117,576496489585696785),(1121,262461424171356899304313880582),(1128,9150490359409638965264),(1129,8486529173794392449040),(1131,3689673084911405285380),(1132,454893802491289620),(1134,7564052382712339865754),(1138,224307486367822),(1143,1117012568181407864),(1148,2150190460838805019490860472279079),(1155,3732416491816598016813702543351902),(1160,576530577600520251),(1166,3837386693623106936873),(1176,32989040254996),(1187,17047527550),(1188,1035937877538168884),(1189,77380661380311127124476073),(1190,1116972980930379896),(1191,1144039663100477509),(1192,131953610063903),(1229,6912983113),(1230,843855),(1231,8855473083358559150134),(1232,69823140833611887920095368),(1236,131401304367238),(1237,1067452075250319412),(1238,1482872),(1239,32039854985043497118449708),(1240,12080578612),(1241,544987237327577120),(1242,4686022500403527557182),(1243,855784546662424742),(1244,141295700869184),(1245,1153061708514517182),(1246,633883636614649749030794870814),(1247,1148519072331514015),(1248,9445854480807251869865),(1249,140200082071711),(1250,8597047484457519939624),(1251,8597088054792686436376),(1252,833250047998476328),(1253,833201119059836952),(1254,6789117975037206773784),(1255,1044962120432017577),(1256,864792291981131801),(1257,4722938507098839326775),(1259,1992383481144800231428),(1260,7010478906672380321934),(1262,6825997952931338715164),(1264,30240126828564),(1265,553999935549767716),(1266,9445872508951536042172),(1267,16979525684),(1268,8523472911),(1269,77380144655278989490192553),(1270,6936804533563641110676),(1271,77380661164109754017243289),(1272,12147982364),(1273,855785096552456327),(1274,4722875425365826994193),(1275,4464621008333893271569),(1276,6198831174628346757150),(1277,833250047327371304),(1278,6825997952930667626524),(1279,8560262140434176327816),(1281,127558852092039),(1282,833250050884157480),(1283,833258850064728118),(1284,9445872508949925167261),(1285,8855464059666629992472),(1287,855785096552505513),(1289,1044936279962443912),(1290,1153060605445120093),(1291,70377267748926),(1292,7416419872882348327024),(1293,77380587593335931865440432),(1294,8523301086745796616327),(1295,42374010718423070628588277027338059912),(1296,127005942538409),(1297,999920078253432979),(1298,72846340749789059542712456),(1300,77380587593332631719485609),(1301,72845197092194933510815880),(1302,77380587377133459179020441),(1303,454896551270359060),(1304,7969898750789071044753),(1306,65288783422205409042309253),(1307,86871619674145),(1310,262474421636748946586841694212),(1311,3800484172986658922532),(1312,32989040255012),(1313,262473514794756239832910438404),(1314,1040454),(1315,1630302),(1316,576511335207542801),(1317,34088551882790),(1318,62871706505693199774892168),(1320,454892702778163205),(1322,571992890495377446),(1323,6174449693),(1324,434205),(1325,105014568083509),(1326,30225949719762040749342724),(1327,1026930679088717888),(1328,633898146676441616215547707565),(1330,576522881018888209),(1331,6778749001),(1332,98966515687445),(1333,1026930678283411508),(1337,508946894765236249),(1340,508962288599375942),(1341,141304358969456),(1342,999920078253449373),(1344,4169419059958408093734),(1345,29140413874201),(1346,576530577600528435),(1348,58337607600940521033564319),(1349,237588),(1350,32040260813411470132289542),(1352,1153061708312879287),(1353,1630335),(1354,1148548761762848927),(1355,141303955833015),(1356,3726571094801937383432),(1357,62870525954606529082695816),(1358,1148548761762881695),(1359,8523260544995784310824),(1360,67623992074260),(1361,16912924697),(1362,16912924824),(1363,55528894382085),(1364,576530579479601183),(1365,136901949841561),(1366,8855464075059792781364),(1367,1427420574925912203380277274337106486844506116),(1368,4722938507100114706526),(1370,6778593300),(1373,1026930679088676884),(1374,109413756493959),(1375,1144046262788087982),(1376,38387490413869084560539692),(1382,77378373754333815083688096),(1385,127558852329543),(1387,855787295844065437),(1388,1148524020201087142),(1389,127558851878983),(1390,66497856896837421320347796),(1391,9372026978707803414633),(1392,1080989263015518249),(1393,127005942538375),(1394,131953610440816),(1395,131403989049519),(1396,1153061704688918703),(1397,495453140528439334),(1400,8855464076159304409142),(1402,33539064520742),(1403,140200686059703),(1405,6494006103054195196039),(1407,16912924830),(1409,138553767559237),(1411,9371972920119112179817),(1412,8412616104406569263134),(1413,1080989268317249641),(1414,1135039062794510441),(1415,1080990362527146085),(1416,1135032463845695593),(1418,1148550411634270377),(1420,508963937397014536),(1421,1026940575633997924),(1422,262474420308376188456381071364),(1423,7121289990348714803263),(1425,1837530777488408657),(1428,9408979018054733668509),(1429,9297726496392966553624),(1430,9150454357554480742416),(1432,54429382639636),(1433,106115221610655),(1434,1117018059497611305),(1437,70377267748896),(1439,869299739899117598),(1440,981897982156210240),(1441,316946806048839138527408422949),(1445,70124486763719268796407943),(1446,1144034165945630846),(1447,62871559003799854209179781),(1448,1148557008100139198),(1449,77077913200374231879385247),(1450,1012673340068401136490722476062),(1452,9371702663459204046949),(1455,4132561614353581309996),(1461,1153061707239055519),(1462,1153061708514517214),(1466,9150400305011962880148),(1467,77077913200374231879377053),(1468,57181517660167),(1470,22542136057861),(1471,486445941273698340),(1472,106115557138460),(1474,1157525167309062198),(1476,262470492037476310250720116740),(1477,4132561616003654074417),(1479,70377267880030),(1480,572023679438299195),(1481,1482859),(1482,1157565308946219072),(1483,141295700803648),(1487,17046945887),(1493,138554572284025),(1498,544971293066657824),(1499,138551351058553),(1502,66800715437450194964250757),(1503,12752183335),(1506,14905446628855839596585),(1508,1085495069048758447),(1510,576530577600528443),(1512,9335169515514481582200),(1514,77380144655278989489987729),(1516,9150670547930928717944),(1517,8486331036854822174854),(1518,1080983771162443888),(1519,70126110225834137407783044),(1520,8560329690579020873862),(1522,70126110225837986101665990),(1523,76472122102460217629507724),(1524,138554572283969),(1525,138554572800129),(1526,1153061708312731807),(1528,8560081976655522889765),(1529,77077913394052657503928489),(1530,28110071226967416943869958),(1531,70375052943389),(1533,12148080680),(1534,5192923328738372621993826374189200),(1535,4722938491703528972326),(1536,7969822202789545279623),(1537,8855464068462723014696),(1538,1148557009173881022),(1540,576522880884670481),(1541,4722938502151641219134),(1542,869295344739205279),(1543,8560194582591139020881),(1545,2596462900193457838099821249413164),(1546,58337681387912967379746973),(1547,77380661164111953577377951),(1548,70374113419295),(1549,6789122481387425898629),(1550,576512435524476953),(1551,1080995317645303982),(1552,9408879915221015519407),(1553,1148544911525994665),(1554,38689795687281930933903377),(1557,8523358237),(1560,1071984270166843593),(1561,1148545463832142025),(1562,8449455562006065258644),(1564,32988906012701),(1565,2596428236965589722786455387488332),(1566,633901773564405265466150592665),(1567,633902378027315072780737962137),(1568,9445881516149314142367),(1569,6789163014883583885457),(1570,7969862735736215904404),(1571,9187451432340278157460),(1573,72846340682231216505757832),(1574,70124818773587398310961287),(1576,67076786413621),(1578,38689795687281930933903401),(1579,8523669577),(1580,62871706577752443885592712),(1581,77380661380308926490812592),(1582,1148557009375060127),(1583,127005875314841),(1584,70126220762173494038659208),(1585,7969898764533436194951),(1587,972885833756647557),(1588,1044962120566096006),(1589,7969898764534040232089),(1591,14647174191377277050886),(1593,140200014823583),(1594,17614360193288141120020833650325110788),(1595,1144046262788145329),(1596,8523669583),(1597,30830486416546749686530052),(1598,1810452),(1599,828750302635163669),(1600,468429893160902701),(1601,572019281391517713),(1603,9445854480807251861673),(1606,86871082803233),(1607,9335137998564367016093),(1608,224853684822022),(1609,1080990362527146057),(1610,544987238132883488),(1611,576512434718892049),(1612,576512434249130001),(1613,9150413810862572863633),(1614,1040457421293019305),(1616,131957436235919),(1617,12027736547755672788998),(1618,311992930050048777951050612756),(1619,70377267904574),(1620,3800484172986658979881),(1621,101167352062087),(1624,70375053041696),(1626,74959193782878819228614776),(1628,70124486754715918436475046),(1629,70124486763723117422649479),(1630,262474420123940274566078980100),(1632,628942455813101224312129699972),(1633,1148554810352271591),(1634,15053119683179722686496),(1635,9150292209824074612856),(1636,30829305680793252013326340),(1637,1135008822264774680),(1638,69823350931487),(1640,1427400156820518174995579915743766388706492448),(1641,1071983720276615337),(1642,138551888052305),(1643,32039854985043496782700550),(1644,901254202360092743365554438185),(1646,247606143699950350403966746630),(1647,7969822195093232361617),(1648,16913473636),(1649,576530578674409534),(1650,3837386693623442481193),(1651,8590680096),(1652,77380587593335931865243849),(1653,32039854985043494433767428),(1656,57179906842692),(1658,1220700),(1659,1148524020670595096),(1660,454892702778335252),(1661,8523472969),(1663,1918587497650908610564),(1664,217710416617548),(1666,136901949841577),(1667,35737685082141),(1668,262470492037462823640892489732),(1675,6174449689),(1681,972878685320454153),(1682,463904850171043881),(1685,32039854985043496916893700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136e0d381ad1051 0x136c43881b31055 0x136e0c385bb0a5e 0x9ac00a809b17cd) (w 0x326c1af88b50ffe 0x5628b82cf1352 0x11400d84d10019 0xcf40a68151002a)) (q (w 0x270a268c51701ca 0x60c38d84d113fa 0xcf42bf83ff0302 0xd2a268c0f90b02) (w 0x284c149850f85aa 0x84431c8c6104b6 0x1f3c45088a50122 0x50a2a3c35f14ce))) (q (q (w 0x122464685530116 0x1f6c2a384610756 0xcf43738d01001a 0x39409585810b0e) (w 0x3e426d8545005e 0x225c1af872f0a92 0x3232006c0070b16 0xd7c006803d1936)) (q (w 0x3e426d84d1112e 0x3940ab835305ca 0x162c397812b0a92 0x227a006c0070dce) (w 0x63a009c01d0026 0x2426b80bf001a 0x760d384f2801b 0x224405fc35f173e)))) (q (q (q (w 0x24642a480e501f2 0x24006890105ea 0x2600386e709ae 0x2a92006c0f301d9) (w 0x69c5ba412b8dc6 0x22bc47f888f0287 0x21da0abc0e50dce 0x1b8c0ab418f93f2)) (q (w 0x15c42c580070256 0x15ac436412b8012 0x41c0a141578dc6 0x22bc47f888f0287) (w 0x1b9c09581570dc6 0x242b8858b000e 0x162c37184ba8257 0x2fea095c12b021a))) (q (q (w 0x77c1734157800e 0xb5450742e58676 0xb9617283b704f6 0xff416a827b13d9) (w 0xd4e10788408677 0x20321d5c1130975 0x406080810906a6 0x426095811910ad)) (q (w 0x2ed435983c103fd 0x13ca0ffc2f313ee 0x1c47483538dce 0x4242c58899034e) (w 0x4ac004857110f2 0x1ecc22f80cc876f 0x208c02283fd8a96 0x1fbc07280ff020a))))) (q (q (q (q (w 0x21e42c385590ade 0x2409581090ae2 0x2db43e7890c89af 0x245c48983fd0e6a) (w 0x90c05780d089b7 0x26c0b7804304d6 0x290c26d81ff1066 0x152c2a9844f0912)) (q (w 0x8c04384fb0276 0x22e42b3857f0dce 0x15bc3f785ab0b4e 0x161c47287cd0ab2) (w 0x15c443c8899034e 0x23a42c583a7120a 0x16a40848917000e 0x4ac26b83b70012))) (q (q (w 0xb4213890c8487 0x1cd45b6854309f6 0x1fbc48987b307fa 0x245c2ac856f0b0e) (w 0x5341218823008a 0x69c2b3857f053e 0x21e445c84d70212 0x162c44c80090ae2)) (q (w 0x101411243b78256 0x2b40c1840104d6 0x208c1db81ff1066 0xa7c0a7814d0486) (w 0x1f340d3890509ae 0x239444c83a710f2 0x16a42b885a70b56 0x159c2bf858b0b0e)))) (q (q (q (w 0x22e400388e90012 0x42609589170212 0x32820ffc00d0ad5 0xc6c0c182438422) (w 0x20cc0d481ff10ae 0x244c33b86b105e6 0x2dac1ff87350e36 0x226448b81b710f2)) (q (w 0x16a42b885a711ca 0x242bf858b0b0e 0x424481800711d2 0x32744a441098256) (w 0x32ac411412b88e2 0x8920ffc0ff020a 0x95c1dbc2fd060e 0x15ac42c43fd8c8e))) (q (q (w 0x332213c32903ca 0xe5419b854b0062 0x3092066c123063e 0x1c6c26bc8690cee) (w 0x6ac39a882710b6 0x21b45b583ff0352 0x136e19480f509aa 0x6ac59f8b51115d)) (q (w 0x1cd426b882689f7 0x2dac1ff81a90e36 0x15ac436884f10b6 0x169c2bf84db09f6) (w 0x161c47280cd084e 0x16a42c5856f1a02 0x30ea26bc1090012 0x21a433b81b1085a)))))) (q (q (q (q (q (w 0x2dac1ff87350e36 0x3d464884d510da 0x169c194857f01ca 0x161c47280cd084e) (w 0x15642c5856f1a02 0x135c08480090b52 0xcdc19082ca8363 0x1ac42e585c305ba)) (q (w 0x216c4348c3b0d56 0x1c6c39b87350cee 0x21b44278b6b07fe 0x162c2bf854b0ad6) (w 0x6c427e42cb8b0e 0x239406684270596 0x16a42d3856f1a02 0xca400485590b0e))) (q (q (w 0x9ac29341b18212 0x1f3c2d142cb917a 0x69c16585051246 0x11444d892d10f6) (w 0x10d40d3889c8597 0x10b6134832e884f 0x12ec21689c31139 0x29a26ac9c9084e)) (q (w 0xf8226bc0690f9e 0x2ed4358837b056e 0x135c15bc2f313ee 0x69c0d988af1056) (w 0x23fc66584ba85e7 0x9fc1dc437b824e 0xefc16a841d0832 0xf86108834b0773)))) (q (q (q (w 0x11f424a84151141 0xd7c00983e1114a 0xdec268889709ae 0x1c37384d505e6) (w 0x150c3ea85ab0b4e 0x39464882cb008a 0x23942b787ef019a 0x15c42ac81270b0e)) (q (w 0x4240d8858b0b52 0xf862bf80090ace 0xf844fe89c310e1 0x1c0728c910596) (w 0x1fbc06685670afe 0x6c42c388e50ade 0x1564084858b0ae2 0xe4c65243e18012))) (q (q (w 0x248c19a85bd082b 0x1cd43ab8b6d0646 0x152c034892908be 0x105419a4495925a) (w 0x117c2de87570646 0x1fbc2d184158a96 0x134649680090ab2 0x5a404e814f0449)) (q (w 0x248c282826b02de 0x226c0d388bd09a2 0x125415b883510f6 0x246c2bf856707c2) (w 0x24b400388eb0042 0x3342d385ab0faa 0x161c472856f0fde 0x162c2b885a90362))))) (q (q (q (q (w 0x134600485590212 0x1004112830501a1 0x5fc0c1814f02be 0x3fc082881d015a) (w 0xadc41a808b09a2 0x16ac2d3857f092a 0x69c45e83e10faa 0x8448d887b1136)) (q (w 0x334496800711d6 0x161c472856f0fde 0x162c2b885a90362 0x34608480090ab2) (w 0xb2c07f81051039 0x15fc43d80d1008a 0x15bc3f780cd0ace 0x15c40d8858711ca))) (q (q (w 0x242ac81090b16 0x223c010887c81a3 0x20c20bfc4d510ee 0x5340a88015015a) (w 0xa7c0c1871b056e 0x225c0c783ff093a 0x29a00ac6e7116a 0xadc034c069082a)) (q (w 0x169c0d982f31056 0x5fc1f087d50b56 0x1fbc06680d106f6 0x16a42c388e50ade) (w 0x242ac81090ae2 0x1c2bf81b10b16 0xadc64d882a814f 0xf8437380690597)))) (q (q (q (w 0x5426180a706be 0x1fbc066817f06f6 0x1f542ac81090ade 0x169c2d5858711ca) (w 0x242b385a90ae2 0x15fc0d880d1000e 0xb2c26b42f38b16 0xd7c26180a705e6)) (q (w 0x169c2b386e7002a 0xdec0bf87d50b56 0x15bc3f780cd01a2 0x15c42d4858711ca) (w 0x162c00485590212 0x56003857f0362 0x23ec05682b71061 0x2dac1ff87350306))) (q (q (w 0x29e44b818f0ffe 0x26fc0c182430e35 0x2dac0d383ff0e6a 0xee4034424386be) (w 0x227c00c804513e6 0x414053835f0486 0x169c1bd801501fe 0x5fc1f087d50b56)) (q (w 0x1fbc066800701a2 0x16a42c388e50ade 0x162c00485710ab2 0x56084857f0362) (w 0x19dc4428aeb1875 0x1c6c44581f50422 0x2dac1ff8735137e 0x21dc44789fd10e2))))))) (q (q (q (q (q (q (w 0x1fbc06680d1002a 0x15c42d3856f11ca 0x1c2c585870b52 0x42400485590afe) (w 0x32442a540158362 0x29e64e893680d3 0x22f448d840b1259 0x23ac0c488ec81a3)) (q (w 0xa04063410991fe 0xfd4112417f8512 0x3d42b541b187f6 0x90e00a886f028e) (w 0xed415bc14f0779 0x2cfc0d788910302 0x15fc2c58b9f0ae2 0x250c497835f11ce))) (q (q (w 0xb7432389908597 0xe5c16989af1976 0x154c20c841d0726 0x1f44f98141077e) (w 0x69c08280ff102a 0x1b8c4488919017e 0x2e7c2b885ab0ade 0x156437385870b52)) (q (w 0x90c165892f06be 0x540038901132e 0x28844bd40bf8012 0x340406683408487) (w 0x242c3856f11ca 0x2605f8015132e 0x1b8c00ac4bb1259 0x240c57b828e817f)))) (q (q (q (w 0xd9448d40bf817e 0xd6414742cb821a 0xbce02a82cb1206 0x2eac19d8b8113d5) (w 0x24b4471888f1282 0x2fa19dc6e30e3a 0x325432882f30226 0x44c00a40bf830e)) (q (w 0x102c48b40158dc6 0x5445c828f0683 0x2fc02a82f30ca2 0x144037839a802b) (w 0x15142a78c95005e 0x5600a854901b6 0x1b8c49687531281 0xc44611869e80df))) (q (q (w 0x3014220851305f2 0x21e41f68737076a 0x6dc4818905122e 0x542b8805500de) (w 0x240c1ac890480df 0x15403780bf8596 0x3b4352854a80df 0x13e4472400d801a)) (q (w 0x68400685b9036f 0x1bc397854f0ca2 0x305200ac009002a 0xc0c173406f8606) (w 0xb9a165c3ed0882 0x21b439b82cb0766 0x345c4e5885910a6 0xca402a8007051e))))) (q (q (q (q (w 0x1cdc1da82ca851f 0x214c42d886d109a 0xbc444242f390b2 0x26f407e81ab10f6) (w 0x24dc178893c81fb 0x1c7439580fd1236 0x28f43f48ca30b72 0x4c4031802901da)) (q (w 0x45c4338113030e 0xd3207ec10f0a9e 0x3f406889d1167e 0xbcc07a81130a96) (w 0x15bc2b8856900aa 0x3f60048015051e 0x26f443d8b771251 0xbce1ac842f086e))) (q (q (w 0x1cac1798145126d 0x1fa465185b90e3a 0xa42e080ed147a 0x44c0c381310cbe) (w 0x272c0878095022e 0x103a0a2c54f08e2 0xc44126824b0082 0xed439b84450dc2)) (q (w 0xd6443d892d123e 0x18c0fd42f3967e 0x24da0fdc1310b72 0x271431c845f147a) (w 0x67c41b43659266 0x12bc031808f0262 0x514179893306ca 0x153c227809508e2)))) (q (q (q (w 0x44c08b810f0a96 0x15bc07e89cb01ea 0xa3c2b385690ae2 0x155402a8009000e) (w 0xf9207ec0150dce 0x64c1f2414581f6 0x1442a485b701f6 0x271a147c72f0a9e)) (q (w 0x217c3f284a9082a 0x32442a5844f0916 0x132428d84f911ca 0x11c437385551366) (w 0xbce2b785690a9e 0x191c4308b4310d1 0x113c04784af0c82 0xe6e22a86a686f7))) (q (q (w 0x23c257823f18e5 0x152c227839b10be 0x28dc41389cd028a 0xa3c17981930346) (w 0x1b9c2aa805510b2 0x3f42a7805108e2 0x6da1dcc009002a 0x68468b89b3001a)) (q (w 0x5407e854f0772 0x116422240158012 0x6ac4368737076a 0x33dc52c884f109a) (w 0x15442d86510242 0x152207ec11910a6 0x1a7428c41b785c2 0x46432842e18b3a)))))) (q (q (q (q (q (w 0x217a1dec0150773 0x146c245882702e6 0x32542d9844f0346 0x1cbc37385550a8a) (w 0x9ac0b4417388e2 0x20842cd81510a0a 0x217c31c808f13fe 0x13dc4ce847310c6)) (q (w 0x1554072839511ca 0x159c23888530dce 0xdec42f43e190da 0x24c42a584130736) (w 0x68c41383e113c2 0x5cc17981870b5e 0x11c41de8a59109a 0x484091884f0a9e))) (q (q (w 0x5408c80fd0e5e 0x2437380550aaa 0x23ac3a988ec802b 0x21e207ec00711d2) (w 0xcec48b8913187a 0x5ce395871d0d06 0x2cac37183a71209 0x1b940e142f3824e)) (q (w 0x1c7448b8bab19aa 0x9c22041c384d2 0x244c013c3ed0622 0x6e40e186e31206) (w 0x70e395871d04d2 0x16d40e1839d0681 0xae01585488387 0x1a0c0c582690385)))) (q (q (q (w 0x1c4e580e502e6 0x49c015871d01fa 0x1a0c0da80a88057 0x5ce0f789168153) (w 0x3f4179802b0a91 0x2a420581728057 0xac2b8868304d2 0x49c00389cb01fa)) (q (w 0x223c013888a8057 0xcfc5d5402790f6 0x9c0da840b01a2 0x2a6395871d04d2) (w 0x24cc04886470959 0x146c22784710916 0x23ac44488ec81a3 0x61c27940fd800e))) (q (q (w 0x152407285b702e7 0x296405441c38dce 0x1c5428985a083df 0x266c49942f38e2e) (w 0x15dc5a0433b8c8e 0x23041dd822f1412 0x14ec5a043418cde 0x22740ea88370b36)) (q (w 0xd0443e818b0332 0x1b2428d850b0b6a 0x252c49b833b1452 0x24f417383070cde) (w 0x7bc4a0891b1182 0x3f40e1871d0e56 0x3f609380071396 0x23fc43b81b5065d))))) (q (q (q (q (w 0x272c45a88eb11da 0x6d4037418b824e 0x24b444783ed05ce 0x14bc41441d584d2) (w 0x6d40dc85b9004e 0x75439b840b030e 0x49c4e582690152 0x8ba013c0070316)) (q (w 0x2e5449e80a98cde 0x14bc41b41d59182 0x7be0c381b30b72 0x41407f8cab1009) (w 0x3fc09e42698272 0x1f404888050aa6 0x7540f78269010e 0x7be46086e705ce))) (q (q (w 0x1cac46081d505cd 0x250448d887d03de 0x159c2b8818b004e 0x1c4e5802b01fa) (w 0xb0405c4027824e 0x1e9c0c089ef0a2a 0x21dc47d814d0e7a 0x20c43ff81990a5e)) (q (w 0x4e464d807f0112 0x2e2015c1af07e6 0x60407ec5150036 0xc04163814f0f4e) (w 0x23ec1da8673088a 0x2f429788ff172e 0x1e0c52c89dd034a 0x1fbc47885570056)))) (q (q (q (w 0x16cc27c84d30916 0xfcc2a788b50b6e 0x3944768897035e 0x151401787570f2a) (w 0x3f2015c1270a92 0x1fbc3d381810aae 0xc04163845b029e 0x20b422286e105c6)) (q (w 0x267443b83b50ce6 0x1e5c47488f514b2 0x1cac47f88fb0dc6 0xbc3ab802b0e3a) (w 0x22d437385490a8a 0x23b444b81af07e6 0x23ec39586ac8057 0xb4c60286770d72))) (q (q (w 0xed459484450cba 0x15c447f88770e6e 0xfcc0d7802b0ace 0x48408e8123112e) (w 0x54013800711da 0x30fc57f402b8012 0x2f638e836b1756 0x1b8c0108a590701)) (q (w 0x1c743958121017a 0x2f61b5833d0386 0x1d842e3855b0db1 0x152c01888d701fb) (w 0x3940c5c9e11262 0xc7c24480910272 0x11cc1cd8a8c8333 0x6644af81d58d4e)))))))) (q (q (q (q (q (q (q (w 0x153c447852d122e 0x4740918021086a 0x15c41b586e70242 0x54013802b017a) (w 0x14bc0d240218012 0x1d5c0688795127a 0x15142a785b70b66 0x48c3c180f901f6)) (q (w 0x15240e18121023a 0x2d0205ec127000e 0x2eda0ccc59b0b3a 0x2401380bd0dc6) (w 0x7be00a802b0042 0x39443e842709e5 0x7bc482854914b2 0xac01081210dce))) (q (q (w 0x7be0048015004e 0x15dc134c151053d 0x14cc29b8b410332 0x23040488647095a) (w 0x4ec123835485c7 0x109c171855314be 0x394227887d08e2 0x15242a28a590a9e)) (q (w 0x48444e81ef0f06 0x2f43958bb7127a 0x5401380070dce 0x2f6010802b0012) (w 0x2bd419285c50665 0xb7c19684df040a 0x1ac435581a505d6 0x14042dc87950f46)))) (q (q (q (w 0x2c8c3ab8755133a 0xe5407d881311ca 0x48c2b88569000e 0x153c08e8121063e) (w 0x62e18f818a83df 0x24dc005857304d5 0x239449e899d05c6 0x62c072839503de)) (q (w 0x227408e88c10056 0x24cc2388121084e 0x2414091854f03aa 0x15c44a0887d0dc6) (w 0x49c05e8009004e 0x3f20f7c021002a 0x152c19b833514a2 0x24dc34b839e81fb))) (q (q (w 0x267451483a904d6 0xb8c47284a30016 0x3f407283950276 0x1cac3b6893d0c8e) (w 0x24cc04881ef0e3a 0x2274213847103aa 0xc7c090811d0a9e 0x21f437189050246)) (q (w 0x230405e85711282 0x24013802b0042 0xba4148400b802a 0x1ec41cb866103ae) (w 0x16f404c86d90de2 0xc7c3b785310402 0x29743fe8c7b097a 0x13e4245828f0eae))))) (q (q (q (q (w 0x36c0178c9109a6 0x15140db819b0346 0x14464a85490b66 0xb92010c72f0a9e) (w 0x24b44478917020e 0x9e4fd88ff11c6 0x28a2015c6e311d1 0x244c48487350c8e)) (q (w 0x20cc28d852f1932 0x69c0d989b31132 0x2a204cc72f030e 0x7fc27940a98e6a) (w 0x240c45c82e70132 0x21e204cc6e70dc6 0xac04c80bd8dc6 0x245a013c9fb004e))) (q (q (w 0x23fc57f888f0286 0x24344ce87ee8133 0x1b8422f80810eae 0x25448481438f66) (w 0x41407f854b1046 0x153c02884f301ca 0x69c08e856f0ad2 0x26401586e31132)) (q (w 0x9c09086e7067a 0x1c09380210ae2 0x66e00a80090016 0x16f432e83891219) (w 0x1ddc01685d10ba6 0x6de45c85670a86 0x12b40d1853d1065 0x24432384c903df)))) (q (q (q (w 0x113c22f8a6b0eae 0x1cd437081b70a96 0x14423889130f66 0xac371811d0a9e) (w 0x9c373833d0132 0x49c01080070ae2 0x6de00a800b0012 0x1ac40fa84110689)) (q (w 0x13e428085f51366 0x16f448687e50c72 0x11c439785d10dae 0x2bc4ec41ff9212) (w 0x5a414f826b0e22 0x7fc2c14247834e 0x1ddc012802d1632 0x15a42a780510a86))) (q (q (w 0xac371811d0ade 0x9c373833d0132 0x1c09380210ae2 0x21400d8822804b) (w 0xb4c0a681510a72 0x243435882471342 0x13dc4ce85011066 0x13243f78b230346)) (q (w 0x14423887570ec2 0x22640d388b90ade 0x2544848091089e 0x15a408e80250a96) (w 0x26401586e30a9e 0x9c09086e7067a 0x49c01085670ae2 0x152c3dc80070e5e)))))) (q (q (q (q (q (w 0xcf404c86e3004a 0x842b880270dce 0x20ca042c007024e 0x26cc03081a3015a) (w 0x12bc411851b047e 0x4d408280ff0956 0x18e41ab40618122 0x9ac3f7899d121a)) (q (w 0x103c3ab83a90776 0x160c45c85c108be 0x2544848061010a 0x1a8c012854b089e) (w 0x22640d3819b036e 0x153c02884710dc6 0xac08e856f0ad2 0x484373833d0132))) (q (q (w 0x842b38571004e 0x540058009024e 0xcf404c80bd000e 0x15c400386e7004e) (w 0x54093800b0042 0x22cc4b640258012 0x26740e481e316be 0x191c183897904ba)) (q (w 0x9e13f898f05e2 0x14bc42481b31535 0x270c4578c190a36 0x24b466582e7004e) (w 0x244471872f024e 0xae31c875a804f 0xb7420882051495 0xac4c780618d62)))) (q (q (q (w 0x267427c850112f2 0x1d5447284c90f46 0x62c07d8c910eae 0x223c4af8027023a) (w 0x15a4238800711fe 0x1440ea856f0ae2 0x84012872f0a9e 0x5409380090016)) (q (w 0x23d45df8aea804f 0xb541c287970cee 0x1cd437080a911e6 0x14bc4d9402b916a) (w 0xb8400d40858346 0x27c04d87ff044a 0x53c0a68151013a 0x26645a816902de))) (q (q (w 0x167406985390035 0x27640c1859b02be 0x41407f87ff015a 0x152c5fa83910132) (w 0x5c41ff81a7028a 0x2344758567024e 0xacc33e85e48133 0xc841cb89af0296)) (q (w 0xc419b8b310672 0x1f943c78c910a96 0x132427c8b230eae 0x225c0c98c190236) (w 0x23ec04288310132 0x14423888eb0056 0x15a42b3872f0a9e 0x842b888770ade))))) (q (q (q (q (w 0xae00388f1024e 0x1d5c41881a30991 0x63c07280fb1936 0x48408e818b06e6) (w 0x1c373802b067a 0x75419485710812 0x84012854f00a2 0x5409380090016)) (q (w 0x68c130402b804e 0x24422783dd095a 0x64c26440998c8e 0x36c07d81450eae) (w 0x26204dc54f00a2 0x26648f89290dc2 0x1f94320841512d1 0x132428d84f9095a))) (q (q (w 0x113c2a784711366 0x27cc40d40bd8a96 0x22ac08280ff07fe 0x2f40c3819309e6) (w 0x24450c82e70152 0x1f9205ec35f0dce 0x26cc26484f9082a 0x1b8441d89530346)) (q (w 0xd7c05e855319be 0x1b9c04d854b0132 0x153c0288471024e 0x5bc17d826a8133) (w 0x2f629c809f01ae 0x2f45ee859b04d1 0x24457288db108a 0x17e452d879682bf)))) (q (q (q (w 0x11bc24888a4831f 0xc4c29e80bd169e 0x191c0c788cf107e 0xcf4048815f0dc2) (w 0x22c09d415f8242 0x68c0af85531076 0x132427b899d030e 0x3ec648875711ca)) (q (w 0x26408e818b01ca 0x15a42b384710dce 0x153c02881d50ade 0x240058021004a) (w 0xac0138015024e 0x190420a89208133 0x146c27c84ad0fca 0x153c23889b30992))) (q (q (w 0x1320afc54b089e 0x14043f287ef082a 0x16bc5fa84130d62 0x15bc2b480510326) (w 0x2a6c173419b8a96 0x190441e88cb0366 0x2440af835f095a 0x146c2a5844f08e2)) (q (w 0x13e426487e5082a 0x337a0afc54f1366 0x247c2a9883b06be 0x1b9c04d819b02be) (w 0x1440ea856f0ad2 0x49c01080250a9e 0x264042802b002a 0x216004800b0e5e))))))) (q (q (q (q (q (q (w 0x1e8c4ce850100c1 0x1d544728b230992 0x62c07d8c910eae 0x1c04c8085023a) (w 0x153c02881d50ad2 0x2c01080250e5e 0x21600a81270012 0x19bc12e82990dfd)) (q (w 0x26639a8647060e 0x1f9432084151105 0x132428d84f9095a 0x264445819b1366) (w 0x27f42a582e7089e 0x11c4003809b10f6 0x9c2b785690ace 0x214440809110ea))) (q (q (w 0x153c02881d50ae2 0x2c01080250e5e 0xac00a81270012 0x63c030888a8057) (w 0x267427c8501110a 0x1d5447284c90f46 0x62c07d8c910eae 0x214440802b023a)) (q (w 0x15c401281d5004e 0x153c23880510042 0x54093800b0e5e 0x9d2005c009000e) (w 0x1b9441e4015821a 0x2540f540258116 0x270a013c56d08e6 0xc446b402b86b2)))) (q (q (q (w 0x152419b80fd00c3 0x75c19940858a96 0xe4c3da415f872e 0x288449b418b99ba) (w 0x1a3c18386c8831f 0x1b844b1419b8c66 0xf8c11241b79442 0x8f411d84ae83af)) (q (w 0x6ac4b081eb887e 0x2542278471181a 0x152c2a788b1167e 0x22441da8113021e) (w 0x15a42b880f5132e 0x155406e82f51232 0x46449783590dce 0x2c480800910de))) (q (q (w 0x7fe0058943000e 0x22420a3c00b028d 0x8ee4a181b514b2 0x25bc4ce845f19d5) (w 0x32ec50e864112f6 0x504214811b0aa6 0x20e403e89f31162 0x153c23c881500a2)) (q (w 0xed408280ff0a96 0x15a42b8856f1122 0x3944cb88e70a92 0x240a3823b09e6) (w 0x250c003890106d6 0x8f637381ff0016 0x2142a780fd0d4d 0xc7c091811d0a92))))) (q (q (q (q (w 0x13cc072823d125e 0xdac00486e70476 0x250c003890103fe 0x239207ec1470016) (w 0x360d08c95001a 0x25820ffc0af01a5 0x684397839b03f6 0x153c23886e70aaa)) (q (w 0x21bc07a854b089e 0x21bc08b81471a2e 0x51e07e800b0012 0x2fc206ec00b01b9) (w 0x9ac199820d05f6 0x2d340a881690722 0x25ec4258639017a 0x265c27b899d0346))) (q (q (w 0x8447284c90ace 0x239c00389010122 0x1d5c64880e5024e 0x3ac2a7805101f6) (w 0x48445881a7063e 0x22440a3800901fa 0x2c06e891901f2 0x49c0ea8020841b)) (q (w 0x24642a78051028e 0x2407e800b01ba 0x9ac56e822483ab 0x8340ea89608477) (w 0x51c093809b0016 0x3f400580dd1232 0x303c60c409b8012 0x25bc0eac04d0c82)))) (q (q (q (w 0x11c423d87ef082a 0x152c26c844f00a2 0x15242b4872f12c2 0x25ec048809b024e) (w 0x24bc0a3835f1442 0x37448c854f12c2 0x1c480800901fa 0x47404240fd8016)) (q (w 0x153c02880fd063e 0x2400580dd1232 0x251c4a740098136 0x26c2a580090912) (w 0x2fec47440098016 0x13e425e400b800e 0x16e459d8cb101da 0x2162c4812901e6))) (q (q (w 0x243908a450ca2 0x194408985108137 0x248c02e892081bb 0x17625786390c82) (w 0x6ac60681eb1211 0xed444c809507d6 0x21e44818113021e 0x3744828857122e)) (q (w 0x1b9c2aa800b017e 0x152c2278a4508e2 0x26c2a485710ad2 0x2204dc3b90012) (w 0x4743b040bf8b12 0x3f6181825e81bb 0x27c2094c1bb0892 0x6d439081c30ae2)))))) (q (q (q (q (q (w 0x6ee1f481d6828f 0x1e0c00581470011 0x51e05f809b000e 0x70c2b8852d13e1) (w 0x51c00486e70e42 0x1c04d87830016 0x15c40e14147817e 0x51c2be41d78e42)) (q (w 0x6d40eb8878828f 0x7ae48280070f06 0xd4a106c1211205 0x2fc0f580070f06) (w 0x51c004800b0136 0x96c31e81f2847b 0x302c486423f84a6 0x27cc5108913077e))) (q (q (w 0x50a129c8b90656 0x154c1298903023a 0x152c022807d0282 0x21e408280ff1046) (w 0x70c0eb856f0ad2 0x1c3c186e70e42 0x2c04d81eb120a 0x8f407289170012)) (q (w 0x812005c147017e 0x115c684409b856a 0x152c29282068287 0x206422e847f0d12) (w 0x1eac3df87550fce 0xad410287a30f52 0x2ffc37685010bc2 0xf2c4e9811d0e16)))) (q (q (q (w 0x1c8c2a78051000e 0x3cc3b041478012 0x288416c40e781ce 0x218c64e886083af) (w 0x8160d8831a83d7 0x81e072864f0a95 0x14ac55489e30049 0x61c01685b9024a)) (q (w 0x33fc2a18785027e 0x84472855309e6 0x14437380db1856 0xda409380bf0a9e) (w 0x1c8c67d848902ae 0x26ca012c0090016 0x942a5848b02e6 0x2c05f854f0dce))) (q (q (w 0x96103815706d2 0x106c1c88c3506f9 0x5dc2e880c102e7 0xf440a585310da6) (w 0x1e3c3fc88b71552 0x23943df87e5024a 0x26cc26484f90efe 0x33fc2a18187005a)) (q (w 0x842b7856909e6 0x2e4437380db1856 0x1c8c05f854f00a2 0xda409380090016) (w 0x106a010c02502ae 0x1a145608cd11902 0x2baa060c5bd0e16 0x52e1e787030406))))) (q (q (q (q (w 0x1b640a58c0b0181 0x49402680df0b7a 0x5ca026c56909b2 0x1c2c060868519a2) (w 0x1f9402688b707a2 0x132427c877f0f4a 0x15a427981871366 0x842a4854b09b2)) (q (w 0x1445c880070dce 0x2c39180bf0a9e 0x55c1b481270012 0x30ac4f84021804a) (w 0x240058021020e 0x218c0868a208043 0x153c23a800d10b2 0x2fc0ab800919f6))) (q (q (w 0x1732012c0210016 0x241c2de85dd1716 0xdf43f4847b0516 0x3bc07382d9064e) (w 0x1b941228a2101e6 0x15142a780511722 0x434391854b01b6 0x94010815704ea)) (q (w 0x37e00580bf0012 0x11ec2de81c100b1 0x9d437281d706fa 0x91202cc05107ca) (w 0x5402c40e78226 0x153c073802f0a86 0x36c01783270012 0x153c0288b9102ae)))) (q (q (q (w 0x37c01080090016 0x117c1be402f817e 0x28f43f485dc80b3 0x75c02c80ed064e) (w 0x2e440ab86e5048a 0x94010854f00a2 0xbc2a484d9017e 0x37c004800b0e46)) (q (w 0x91200ac01504ea 0x51c0108015021e 0x7ca00ac00b017e 0x95c5a780d70536) (w 0x327455f8cd28043 0xefc36989b4804b 0x242c01683490ba2 0x25240958cff0422))) (q (q (w 0x240c4748489004e 0x15142a78051002a 0x2c05f854b01b6 0x1c4fd81270012) (w 0x22dc0608582804f 0x23943c2812507a2 0x61c63c856f0ad2 0x2445108139121a)) (q (w 0x49c4fd80271212 0x2e44481800711d2 0x36c072854f00a2 0x2439185450a96) (w 0x5400580bf122e 0x9c0428856804f 0x2fc2a780150a96 0x9e004800b0e46))))))))) (q (q (q (q (q (q (q (q (w 0x70a017c12b14d5 0x16600388e90a86 0x46c32381ef0099 0x117c48387611226) (w 0x24409380511722 0x122447287850f56 0x2884486847b089e 0x27ec02c854908e2)) (q (w 0x23a4481854f005e 0x5405f8027000e 0x136004800b0e46 0x152402681d51215) (w 0x2884486847b00b2 0x11c409389fb0122 0xbc244844f00a2 0x2400587230a9e))) (q (q (w 0x5400388e91206 0x26ca013c0bf004e 0x153c00681a109f2 0x2fc0138857001b) (w 0x51a00ac0150016 0x2400580150b12 0x560e38c0c8017 0x27ca013c27d056d)) (q (w 0x2884467402f877e 0x275c3b0826c809b 0x3d407580fb00a2 0x24390854b0a9e) (w 0x2aea02cc0bf0016 0x18ac63d40a7814e 0x327449a845f155e 0x2442d810f126e)))) (q (q (q (w 0x153c02884710016 0x71c60680128183 0xac45aa40138032 0x11ec18e8ab1097a) (w 0x216c06081131816 0x16426c85430012 0x95200cc0bf0a9e 0xcda060c03703e6)) (q (w 0x1e7c1cb832303b6 0x30644728bf513ae 0x1442a1800b000e 0x2467d845508ae) (w 0x37e05f854f0916 0x13419581870b71 0x200c64e881e81cf 0x36401a814100fa))) (q (q (w 0xd7c09389d7086a 0x15a42b880950236 0x11d42a980df014e 0x1b9c244845708aa) (w 0x11c409380590a86 0xd605f854f00a2 0xf14053cac10e15 0xe5c6668bf481bf)) (q (w 0x11ec26c87eb01be 0x10344d940df80a2 0x1c1438586d5066a 0x37c3f284f90a02) (w 0x13642a18b910ad2 0xcaa077c051024e 0x25e44ba8885036a 0xd7c0268a21126e))))) (q (q (q (q (w 0x22043a18c3c821b 0x496499895f12b6 0x2d2c65d83f5057d 0x132c44e812b93e6) (w 0x2d0408280ff0322 0x14cc29b84f3106e 0x16e425681870a7a 0x24f443e80d10c8e)) (q (w 0x24450c8471089e 0x3fc40640d186be 0xcac01f888f0297 0x146c2dc818709e6) (w 0x191c12e8cbb095a 0x55e048835f0622 0x1c2c112827f1581 0xefc1f183e907aa))) (q (q (w 0x206c41c89f31156 0x6d4279810501fe 0x24450c81571116 0x494068856906be) (w 0x136422786e7021a 0x34652c847106be 0x3fc385802f103d 0x1f942798501020a)) (q (w 0x24dc4428569036a 0x30c52c835f1442 0x14401a80ef01a2 0x2c00486e70a9e) (w 0xd7c02c84d9017e 0x7aa017c0090e42 0x11c423a85690746 0x115c22a854f19f6)))) (q (q (q (w 0x10345fa403589b2 0x30644d980d18e16 0x37c3f284f90a02 0x13645c88569001a) (w 0x2282006c54f00a2 0x1d0c1ac801304ce 0x256c49981130622 0x4e42f895f1102)) (q (w 0x25e44ba84f901cd 0x20da073c7e5126e 0x7ec24f819f011e 0x113c373885b06ca) (w 0x3be2a7805108e2 0x13b40c3851b0b71 0x323c323832b0cce 0x21b4429884d10d2))) (q (q (w 0x2a1406583da821b 0xc454186d70642 0x1f540868113147a 0x2884073847b11ca) (w 0x4c07780510ace 0x153c23885690ae2 0x15540048035001a 0x150c26c802f0dce)) (q (w 0x1c00580bf00b2 0x1c00980ef06b2 0x1b9c2aa84d90a86 0xd400685710ad2) (w 0x2fc017800b00b2 0xb5c3a340138012 0xb4c5078447087e 0x1c2c3588187077e)))))) (q (q (q (q (q (w 0x13427c85010b72 0x641ac80c30fca 0x342b480130d46 0x14426c87010dce) (w 0xbc00580350a9e 0x1c8400480bf00b2 0x12241a3400d8012 0x4e006892d00b2)) (q (w 0x14042dc8c1901a1 0x2e4406f87e509f2 0x1442b4872109b2 0x2e1461e89288033) (w 0x17ca017c91b125a 0x287410984f718ee 0x247c49187e50c72 0xac4229403588e2))) (q (q (w 0x11ec605831d11ca 0x207401786a3006a 0x6d4279810501fe 0x14400c89c91236) (w 0x15a42b8887b0a9e 0x1b9c09380130e42 0x2c0048701000e 0x3402c84d9017e)) (q (w 0x20d4047805c8027 0x25448f81fb033e 0x11c42aa87210ad2 0x216408781170a9e) (w 0x150c26c800d0026 0x243738059089e 0x1b540ba400d817e 0x33ec3fb81430f96)))) (q (q (q (w 0x3244075854508a2 0x4e2a4854f00a2 0x134c65180c30a61 0x16cc4e5819109f2) (w 0x1ff4009828f0b6e 0x14464881450fd2 0x1c2a485450a9e 0x3468b80bf0012)) (q (w 0x4e00487210016 0x1c0e1828f1391 0x345c0098859017e 0x21ea01ac00b001a) (w 0x1c7c4e4802f14ae 0x4c42c80350e46 0x24003800d1a2e 0xa1c0ed400d8016))) (q (q (w 0xc8c3cf8337066a 0x115c22a809511ca 0x4e2a1856919f6 0x1c2c35883bf07cd) (w 0x30c3f284f90a02 0x6d41da832b11f6 0x4c00c88ed1392 0x15bc2b4805911fe)) (q (w 0x15445a82270012 0x2fc2a7805111d6 0x340058a5910ee 0x9e40a24013800e) (w 0x15242db85b31922 0x2c00480130a8a 0x342a78051044e 0x360048721017e))))) (q (q (q (q (w 0x4e525809b0e15 0x1d5c3d883d70f95 0x244401882870ec2 0x15a406687ee8033) (w 0x2467d88e50ade 0x62017c00d0016 0x152c19b833509b2 0xa0c0634019863e)) (q (w 0x5fc1994035851a 0x16e43d881a5006a 0x13e44f483d707a6 0xc7c2b788e50f96) (w 0xd603d87950a9e 0xe543ab87510eca 0xbc00c80f901f6 0x4642a78147023a))) (q (q (w 0x4840918007017e 0xbe006800b0012 0x118425e85bd0381 0x16cc27c84d31946) (w 0x1fa405f854f0fee 0x152407d83950fc2 0x48c18f802f0a8a 0x1c84006800b0012)) (q (w 0x243c5c980098012 0x17944b8400b8012 0x195432981f50422 0xc7c492834f001b) (w 0x2c32a86570db2 0xbe004800711ee 0x1624026cc731311 0x249408988a7001a)))) (q (q (q (w 0xbc502886511ee 0x195c36c831f000e 0x156004800b0caa 0x229c02a87050099) (w 0xbc50288650226 0x1b6418f8925001a 0x23dc32a86530cae 0x3600580070012)) (q (w 0xa14026c2f904f9 0x1660da805588f2 0x3202ec31f0b9d 0xbc1ac89390e5e) (w 0x23dc005805d124a 0x31a2003c0070012 0x26b44d840098c6e 0x2142a7400b800e))) (q (q (w 0xbe655894c801b 0x11ba02ec55118d5 0x1a4c2f8408591ba 0x191c17e825c812b) (w 0x2fe18280d48137 0x166c47740cb844a 0x18e42418040819b 0x3564ce8d2a81a3)) (q (w 0x21e043807d1019 0x12ca06fc7571a01 0x2f7c25f850908de 0x3be03e800881cf) (w 0x1742086cc770bdd 0xba43da414788b6 0x5ce22f854a82af 0x16242b78175947a))))))) (q (q (q (q (q (q (w 0x7ca0bbc1a119ce 0x96c1498009001e 0x544477417f84b2 0x211c4688c4a834b) (w 0x270c45641c18442 0x118c2ea41c38226 0x167406641d58cd2 0x75e1fc83b6819b)) (q (w 0x264a0f5c5511381 0x3bc0bf41ef800e 0x7ee52384ae81df 0x17ca101c113115d) (w 0xdc443642078cee 0x261088008844f 0x302211ec1b11a09 0x2af422642458346))) (q (q (w 0x4fc020810501fe 0x266c4af85510122 0xdc44718571111e 0x33d409f42538b12) (w 0x266c4af85510122 0x1624510897904a6 0x10243a589970c8a 0x29e2129c1ef06e2)) (q (w 0x12ca130c52908ea 0x121c073850918ce 0x24409f8041157a 0x9844af86490aa2) (w 0x94c53d8a2112f2 0x39e0f7837112da 0x335442481a30b71 0x37c24480e51886)))) (q (q (q (w 0x152c2b7800b01f6 0x24b457f811d0246 0x2bfa06fca6708aa 0x244129c141034e) (w 0x223c06f895f0aa2 0x1c7400580e714b2 0x39e0f7837112da 0x2c07a811702ed)) (q (w 0x25e4134c5b702ef 0x1c744cb8a210b12 0x39c43681a112da 0xd841d581ef06c2) (w 0x2a8c073886d03de 0x56a073c0e710da 0x1b74073426d834e 0x23942a240e783de))) (q (q (w 0xfac037823c84eb 0x394279406f86da 0x9e60738940847b 0x257c02e842b152d) (w 0xdb4510897918ae 0x239443380688507 0x16cc239856f0ad2 0x14a42a78123023a)) (q (w 0x296444740698b12 0x174143c1b5050b 0xa0c496806912be 0x1c4dc898f10da) (w 0xdb4073871d0016 0x39e0f782790e8a 0x238c10181ab00dd 0x9e40738a59111e))))) (q (q (q (q (w 0x39c551800b03de 0x39e214834a80df 0x16ca13cc3f90eb1 0x29644464283894e) (w 0x2882146c1b50517 0x280c0bf428f86c2 0x18dc1b082110012 0xdc40f540098dba)) (q (w 0x25e462b895e82ff 0x7bc0bf800903d7 0xa46005832900de 0x270c457858b1335) (w 0x244bc895f06e2 0x7bc005832902fe 0x21b4148899700de 0xdc406f89408523))) (q (q (w 0x7bc436817f12be 0x266a06fc29100de 0x257c06f8a670b52 0x1bc0f7886d02fe) (w 0x2fa413289968523 0xa444bc80df0e52 0x7bc67081ef1282 0xa46005823701bf)) (q (w 0x9a60d0858904d1 0x22bc4e189970e52 0xd844a080df0226 0xfd4101429b83de) (w 0x1284630825b057e 0x25e410889cf0696 0x1bc1b08c870536 0xa444af864901be)))) (q (q (q (w 0x338406f8aa303de 0x13413340df83de 0xa4613e8420809b 0xa6e0da827d0891) (w 0x111a148c1b50521 0xa4614883f105f2 0x5245488209183d 0x71c12a414995b2)) (q (w 0x308c0a441c5838a 0x164447414986da 0xa7e471836d14b2 0xa12158c99b12bd) (w 0x25e42f586930536 0xdb432283110562 0xac60bf858911c6 0x263a034c72500d1))) (q (q (w 0xa7c49680690562 0x2c436817f12be 0x1a60f780df00de 0x223c02a81ab0405) (w 0x24b41b688e314b2 0x1bc00580690232 0xa42034c1ef01be 0x238c1428203836a)) (q (w 0x9f4447429186da 0x345c57384410ae2 0xfb40a48a910622 0x265c148886d11c6) (w 0xa444368aa306da 0x2c06f8069132e 0x33aa034c1ef00de 0x25da037c47d08f6)))))) (q (q (q (q (q (w 0x11c410340df9442 0x257462b80de8293 0x9844bb4207800e 0x1cd44c68a21000e) (w 0x25740348207132a 0x68c1684207800e 0xa4609088ac84c3 0x504279807d1969)) (q (w 0x223445681a7146a 0x24ac2a98a590242 0x1c435800b040e 0xa7e370896a840f) (w 0xace00382b180d2 0x81e00382070561 0x56c07f812b1299 0x2d2a095c1a709e6))) (q (q (w 0x3fc4a689f31982 0xad609584f302b6 0x7d42f281471581 0x7240f982730692) (w 0x51e2de85c10e02 0x17942db856f1581 0x2440a3825903ea 0x1c7450b86470b12)) (q (w 0x1d8466241478b7a 0x25dc63c81470046 0xf440c985891442 0xe5c08d811f0726) (w 0x1c7409588ad199a 0x30ac446874d0c8e 0x2c19487010812 0x53c0424023800e)))) (q (q (q (w 0x1b141db805f095a 0x26c12e825904d6 0x72419b40858c8e 0x39407f894d010a) (w 0x22b40d384f302b6 0x8c495831f0242 0x1024615874d111a 0x24446f80690016)) (q (w 0x8e00385c10e02 0x2164f983bf1815 0x13cc4bb80ff129a 0x22340da8a2102b6) (w 0x162438e800b14b2 0x8c49f8743131a 0x302a04dc00700d2 0xd0c575411b8b12))) (q (q (w 0x2044bb86790236 0xca40ad80ff129a 0x13cc2e080070016 0x24ac52c888d036a) (w 0x24fc3a1898d0136 0x1a400580070046 0xc42a540238e3a 0x51e19b88d70137)) (q (w 0xade4f984291975 0x6d4279815b1969 0x1a4011829e857f 0x270c4ca4023800e) (w 0x13cc07f802e85b3 0x1c0058a59111a 0x211c2978c18805f 0x223401782dd8366))))) (q (q (q (q (w 0x2c16c88ad14b2 0xb740ad402f800e 0x22b452c888d005e 0x1cd44c6800b05b2) (w 0x1a400389b9132a 0x27d216ec71d0046 0x3742ad42df8346 0x1b6419a8a510a92)) (q (w 0x3762de800b063e 0x11404082e192ee 0x56c07280ff129a 0x22342e0832909e6) (w 0x8c16e892b14b2 0xa42011c0070016 0x29644468023034e 0x1c00582dd1256))) (q (q (w 0x1162b78a428047 0x51c2a585490006 0xb7608e81468007 0x8c15842e3863e) (w 0x1c4358207000e 0x22c13088468047 0x11540918a8c840f 0x4ea172c00b0b0e)) (q (w 0x3941728207840e 0x223409088ad034e 0x152c003800b14b2 0xe5c0ed42e588aa) (w 0xa7a174c335066e 0x1a44ae855305ca 0x281c11087410e3a 0xbae003886b0046)))) (q (q (q (w 0x1d8216ec12305b9 0x4742718c9102e6 0x281c00582f58246 0x16042c3886b0046) (w 0x402242fd800e 0x1c17e82b08003 0xc1417d8224808b 0x4e63c80128563)) (q (w 0xf2c110854511ca 0x48c3aa87a31922 0xbee00580eb01f6 0x2c11080130979) (w 0xbec22d8a170027 0x32443aa87a305f7 0x1cd44ca83cb0246 0x281c38e8069131a))) (q (q (w 0x884011874110d6 0x3ec0758045000e 0x2f40d242fd8016 0x69c04888df048e) (w 0x6fc06541a597a2 0x167429a80b104f2 0x237c16f8847034a 0x22b40d380910e3a)) (q (w 0x57c3d840cb8242 0xf041e381230eae 0xbf4351874d0196 0xbac18f836b00d2) (w 0x21ac5038a59111a 0x1c11080230e82 0x2c07d80eb01ca 0x6960038069053e)))))))) (q (w 0x1d8422d83cb0025 0x152c22f87550f46 0x4e383811d0246 0x1cd44ca812305c6) (w 0xbac244871d00d2 0x1d044358a070016 0x11400382210046 0x45834a))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,262473514905490748570207821831),(1,2150183033198643098686357166522374),(2,32038674289823494663454724),(3,991336),(4,9187518990184724463785),(5,852020),(6,4722938498302745976853),(9,28082537873854425578991249469454344212),(10,869295344739180703),(11,549711271242537766876087525511),(12,174245675508121757657337854797949920493574),(13,119860593524871),(14,74960189979121892684144788),(15,1035947774888738918),(16,2587196815112189280746581713070509742911266952),(17,77682634324055731695583256),(18,76775645023141753464930473),(19,32071479511750318217087240864049373339),(21,1148524020133863583),(23,337590683941573436268561661475017777283137),(26,1375120198233881026822150182117310998441531288958548445401063746486276),(27,8560118009301034123397),(29,98967322140813),(30,70376328110112),(32,70126110225834137407889544),(34,77682634580760910455701528),(35,138553096519884),(38,633883637758609121719283343517),(41,30830597097011191943839748),(42,633883637574137177382560465053),(44,633883637574137177382560440473),(46,9187383873398870638745),(48,30225802132281060139089926),(50,130857454854367),(52,138549807366248),(53,468414497984684039),(55,32040334654432609967423492),(56,70377267757136),(58,16979419236),(60,274854729019115365490221441030),(64,69823878703367138647023751),(66,3732416504208382883335470402297950),(67,1135000025098764425),(74,1085495069048692902),(75,213858702639108),(76,5172640919436952465024179795992712),(77,2483191813),(83,2596462897170700549183383252975660),(84,631425893485956101556804010141),(93,113260906135695),(94,344402313252265481938918461655029602459784),(95,62870525954606528277364872),(96,574473093789347045242760929446),(97,455617247536205812599328923742),(98,77078319276460525766557798),(100,14942110420226847948804),(101,192333526950276351976563444693632477715827298081947703),(102,9408956492908697215096),(103,576530578875842633),(104,571997214891462477152714293383),(106,32040334654432608893681668),(110,38085000704554441237495814),(111,9150413823508030095462),(115,9482495749782144164006),(116,77380661294707545201705119),(118,27447730180),(119,41376927459830768032759462162523799705),(120,238708374114467845),(126,7121303497298836471967),(128,9297983271398567780501),(129,56826191963905616159858828),(132,9408839369072419717160),(133,6936696433977169444957),(134,76775645027646454147629233),(136,1148554810352263390),(138,77380144857966262361653417),(141,576530578875932734),(146,495231632537542992135985823772),(148,5192774760216294470220711923540121),(149,5030612041501182653386149982314616),(150,454899300049461268),(151,1153060608667254845),(161,32039854985041848588976134),(162,1992487067235167412230),(163,30225802060230612926742534),(164,1044962118283944007),(165,9297866162413751025796),(171,122105677222655503525879854),(172,125354795368501),(173,6789163015433608175749),(174,139104327958628),(175,454899300049502253),(182,7564052382712138514580),(185,6778159109),(186,2150190464164015191796031496028166),(187,2596462898077763907336370456633369),(190,21269676334469964804654777294580236294),(191,1153058407294771353),(194,549711270910478344306996428942),(196,1148557008100139191),(197,549913919243582615682515474374730478403590),(199,7084378487252560166976),(202,130618134431408136),(204,9408843892471847182400),(205,77380661380311127124451497),(206,4722659250933036425233),(210,77682634256467102533877781),(216,860288145685758111),(219,9334881264245125464164),(221,869299743725289634),(222,14905446628856040955950),(224,5030634338929663708397150567071760),(225,9408956471466810867737),(226,1044936280432255139),(230,72544367648387123878633639),(233,16912678967),(234,8892375604549394178212),(235,77077913191360984840945823),(236,1040435979876753577),(237,10773348923201055662084),(238,16979361844),(242,819754098428919829),(245,138553901777023),(246,138550545940501),(247,16913465448),(248,1026919682362613892),(249,1026919682631049348),(252,106115221610668),(253,8560262138234817019998),(255,62870599701049876713406600),(256,463906499438460975),(257,633902376256387101061167685785),(258,55314702688530248192221337),(259,337596000569580558560813049730108091867201),(262,100067638149151),(269,819750800968704134),(270,1035923583082487942),(271,90713400713236),(273,1148524020670759074),(274,102266259734690),(275,1135044007711547416),(276,8523489359),(279,633902378470230605125892980893),(281,576496490592411665),(283,55530236583961),(284,77378373722804219242872991),(285,5131994375935777747448446611333268),(286,9150413815810844991509),(287,4888516330822665503396764843049092),(288,91813382119477),(289,9371774752392544764006),(290,576522880884940817),(291,349852647469084756942318556027249721770129),(295,1319612968828518444),(297,76170296457923878064431240),(303,869299742987010207),(304,576512434249408529),(306,140204444623079),(307,77378373727307818400473245),(308,316951037363008289469771554841),(309,1139514621251829917),(310,6789163014883852361861),(313,1144019871287582878),(314,224307486244932),(316,9408839379524223492253),(317,851279847053607069),(318,869298643609600157),(321,98532177124493992596668422),(322,16912711733),(323,1135013219775225909),(325,136349911810101),(326,9150454343808974782517),(327,136904701305001),(328,136350046027831),(333,633883637574105654933947916441),(334,633898146676301985933656662152),(335,139104864895076),(336,8744747577974843482260),(337,1040433780048076967),(341,139654956302436),(342,1182081070102033059738792870109124513931247620),(343,52507081957034411745626263780780703772),(344,837766848812695697),(345,1116985623434821732),(346,23204104100852625018942072495401773302927359942776),(347,636371305011495085190262497415),(348,2292090563389149884055163708162052),(349,633898145016036472503902929055),(351,614076596945508035991717331064),(355,1085473625552068770),(357,633902376256405123707423760546),(360,576512434249138193),(362,1148522920622260386),(363,1139516821281816738),(364,9150413823507359055992),(366,3689673104155207942164),(367,576522879072976913),(368,5030607072209276544933771486593030),(369,3689673104155207696390),(370,337596000569563219842927047215797733171255),(371,1148519072331563170),(372,722987208486467894123423760388),(373,77682634396113325733511192),(376,77077913371508819166044296),(377,1153061706970677406),(378,3911164656672047554613),(379,633883637721715641268445642897),(381,305328703009049466293544741502546837210219452829966342),(383,77378373727300121617735825),(389,9408924972108614082722),(396,2292187139941694766760776815820844),(405,76473450290564718738555040),(415,633898145016018457555637633181),(446,15302303844),(447,9445881505702342918306),(449,1139509668482326549),(450,9445881514498435940514),(451,869296994543542434),(452,5192923329041194566386265514852509),(453,70377267904603),(454,9298023808193998979227),(458,224853819301909),(460,38552257027463477718431273704848826504),(463,71939646596761015184359593),(469,1148556455794106393),(470,633883637795511625312764182688),(475,1085469776657326242),(481,14610298723676822274079),(482,14905541226988472623148),(492,77378373745326616365760671),(495,1783483733333762117),(498,1992383481145001558020),(503,2039860),(507,122105418783589787358388268),(510,596747854320938922644857962632),(513,144297005627672252234122056335389779705860),(514,66497856833787026402869393),(515,224307486449757),(519,5192923328738667914020240177209492),(534,631425891714906540893229228086),(537,316932297389292599456018276389),(542,16979877988),(549,125357748953220),(565,125358017413317),(566,1144046262788145326),(567,125358017388676),(578,113263121064070),(584,38552277347015212295478140490153599112),(588,633901771793477301443631530144),(589,72544367756494956485935263),(594,468400752277233669),(603,77380661380303426583543967),(604,9445881516150320652447),(606,1837526928123871308),(608,923326993851793540),(610,932334193106534532),(611,17047478430),(613,986377388634980484),(614,70374918823968),(615,119860593524899),(622,1080962876816883733),(624,15053119687028818821152),(628,9445818464106941358256),(633,9150413815810844991636),(639,1026919681288339477),(641,69823103940122639177228424),(642,1148544913472086175),(643,69826572312649),(647,9408668240540165521570),(654,3837377671030152536105),(655,1035953266741813289),(657,139099496022056),(671,477432693026660356),(685,1837537925454864445),(706,70374851346463),(710,127558852591655),(721,139100435546166),(722,69823350833183),(743,876594),(757,136905171468519),(758,131404995559591),(763,9408924972660920205478),(787,1148550411634647238),(815,30225949715258441121996806),(825,1139543210634780829),(832,4722938502151036977199),(847,1080995317645164718),(848,16710443045),(850,310765968152494085),(862,30226134187202777844858884),(865,153825244208546608332003628250051106717700),(921,55616823417928518548480145),(925,66499000599473590939918484),(927,141303955308656),(928,833231906056503320),(936,213856219611140),(938,216055242866692),(939,218254266122244),(942,222652312633348),(943,9445881514498435940416),(944,224851335888900),(945,3837377660034230853670),(950,12885721152),(961,833250047998459944),(971,1148557009375518910),(974,292763115857453076),(984,1783483730447679532),(986,1819512527466643500),(987,1842030525603495980),(990,139098422280216),(997,1010197762369048400416150708286),(1009,139101106634816),(1010,262474119257666047147497807878),(1014,224307217989731),(1016,222108194734179),(1018,1837537925454839866),(1021,21103644512121195802076228270145191940),(1024,70377267658784),(1030,138548264091780),(1037,1080944183911415920),(1039,1035908187637710950),(1047,3984965149811403989012),(1064,8892371076208741654664),(1092,140200686051481),(1097,4685981958111746252841),(1117,576496489585696785),(1121,262461424171356899304313880582),(1129,8486529173794392449040),(1131,3689673084911405285380),(1132,454893802491289620),(1138,224307486367822),(1143,1117012568181407864),(1148,2150190460838805019490860472279079),(1166,3837386693623106936873),(1176,32989040254996),(1189,77380661380311127124476073),(1190,1116972980930379896),(1192,131953610063903),(1229,6912983113),(1230,843855),(1231,8855473083358559150134),(1237,1067452075250319412),(1238,1482872),(1241,544987237327577120),(1243,855784546662424742),(1244,141295700869184),(1245,1153061708514517182),(1249,140200082071711),(1253,833201119059836952),(1255,1044962120432017577),(1262,6825997952931338715164),(1264,30240126828564),(1266,9445872508951536042172),(1267,16979525684),(1271,77380661164109754017243289),(1273,855785096552456327),(1281,127558852092039),(1283,833258850064728118),(1284,9445872508949925167261),(1285,8855464059666629992472),(1287,855785096552505513),(1289,1044936279962443912),(1290,1153060605445120093),(1293,77380587593335931865440432),(1295,42374010718423070628588277027338059912),(1296,127005942538409),(1297,999920078253432979),(1298,72846340749789059542712456),(1300,77380587593332631719485609),(1301,72845197092194933510815880),(1302,77380587377133459179020441),(1303,454896551270359060),(1304,7969898750789071044753),(1311,3800484172986658922532),(1312,32989040255012),(1313,262473514794756239832910438404),(1314,1040454),(1315,1630302),(1316,576511335207542801),(1317,34088551882790),(1318,62871706505693199774892168),(1322,571992890495377446),(1324,434205),(1326,30225949719762040749342724),(1328,633898146676441616215547707565),(1330,576522881018888209),(1331,6778749001),(1332,98966515687445),(1337,508946894765236249),(1342,999920078253449373),(1344,4169419059958408093734),(1345,29140413874201),(1346,576530577600528435),(1348,58337607600940521033564319),(1349,237588),(1350,32040260813411470132289542),(1353,1630335),(1354,1148548761762848927),(1355,141303955833015),(1356,3726571094801937383432),(1358,1148548761762881695),(1359,8523260544995784310824),(1360,67623992074260),(1361,16912924697),(1362,16912924824),(1363,55528894382085),(1365,136901949841561),(1366,8855464075059792781364),(1370,6778593300),(1374,109413756493959),(1376,38387490413869084560539692),(1382,77378373754333815083688096),(1385,127558852329543),(1387,855787295844065437),(1388,1148524020201087142),(1389,127558851878983),(1391,9372026978707803414633),(1392,1080989263015518249),(1393,127005942538375),(1394,131953610440816),(1396,1153061704688918703),(1400,8855464076159304409142),(1403,140200686059703),(1405,6494006103054195196039),(1407,16912924830),(1409,138553767559237),(1411,9371972920119112179817),(1412,8412616104406569263134),(1413,1080989268317249641),(1414,1135039062794510441),(1415,1080990362527146085),(1416,1135032463845695593),(1418,1148550411634270377),(1420,508963937397014536),(1421,1026940575633997924),(1422,262474420308376188456381071364),(1423,7121289990348714803263),(1425,1837530777488408657),(1430,9150454357554480742416),(1433,106115221610655),(1434,1117018059497611305),(1439,869299739899117598),(1445,70124486763719268796407943),(1446,1144034165945630846),(1447,62871559003799854209179781),(1449,77077913200374231879385247),(1452,9371702663459204046949),(1461,1153061707239055519),(1462,1153061708514517214),(1468,57181517660167),(1470,22542136057861),(1471,486445941273698340),(1474,1157525167309062198),(1476,262470492037476310250720116740),(1479,70377267880030),(1483,141295700803648),(1487,17046945887),(1493,138554572284025),(1499,138551351058553),(1502,66800715437450194964250757),(1506,14905446628855839596585),(1508,1085495069048758447),(1510,576530577600528443),(1512,9335169515514481582200),(1514,77380144655278989489987729),(1516,9150670547930928717944),(1517,8486331036854822174854),(1520,8560329690579020873862),(1522,70126110225837986101665990),(1525,138554572800129),(1526,1153061708312731807),(1529,77077913394052657503928489),(1531,70375052943389),(1534,5192923328738372621993826374189200),(1535,4722938491703528972326),(1536,7969822202789545279623),(1537,8855464068462723014696),(1538,1148557009173881022),(1545,2596462900193457838099821249413164),(1547,77380661164111953577377951),(1548,70374113419295),(1549,6789122481387425898629),(1550,576512435524476953),(1552,9408879915221015519407),(1557,8523358237),(1560,1071984270166843593),(1561,1148545463832142025),(1564,32988906012701),(1568,9445881516149314142367),(1569,6789163014883583885457),(1570,7969862735736215904404),(1571,9187451432340278157460),(1574,70124818773587398310961287),(1576,67076786413621),(1578,38689795687281930933903401),(1579,8523669577),(1580,62871706577752443885592712),(1581,77380661380308926490812592),(1582,1148557009375060127),(1583,127005875314841),(1584,70126220762173494038659208),(1585,7969898764533436194951),(1591,14647174191377277050886),(1593,140200014823583),(1594,17614360193288141120020833650325110788),(1597,30830486416546749686530052),(1598,1810452),(1599,828750302635163669),(1601,572019281391517713),(1607,9335137998564367016093),(1608,224853684822022),(1609,1080990362527146057),(1611,576512434718892049),(1619,70377267904574),(1620,3800484172986658979881),(1621,101167352062087),(1624,70375053041696),(1626,74959193782878819228614776),(1628,70124486754715918436475046),(1629,70124486763723117422649479),(1630,262474420123940274566078980100),(1633,1148554810352271591),(1635,9150292209824074612856),(1636,30829305680793252013326340),(1637,1135008822264774680),(1638,69823350931487),(1641,1071983720276615337),(1642,138551888052305),(1643,32039854985043496782700550),(1644,901254202360092743365554438185),(1646,247606143699950350403966746630),(1648,16913473636),(1649,576530578674409534),(1650,3837386693623442481193),(1651,8590680096),(1652,77380587593335931865243849),(1656,57179906842692),(1660,454892702778335252),(1664,217710416617548),(1667,35737685082141),(1681,972878685320454153),(1682,463904850171043881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4144a680d105c1 0x32c091813501fe 0x2234175809100d2 0x1d04503800b14b2) (w 0x1c044c681a50442 0x8c1b580450e9a 0x1162e0800710d6 0x117c3ab812d0f61)) (q (w 0x48c005811d0a96 0x1d0402283c1078e 0x8c0d28a070442 0xb8a022c00710d6) (w 0x16e2065c4890246 0x1edc27041bf9646 0x32a17ec397081a 0x281c17581a5008a))) (q (q (w 0x1c005886b0046 0x1162c489b88047 0x152c2a4845f0a7d 0x31cc10889768197) (w 0xbae07a80ca834b 0xacc01185870016 0x70416d841c8567 0xf141c981c90f6a)) (q (w 0x3d409683351506 0x5dc4bb82110c8e 0x115422f895d0eba 0x464495854b0a92) (w 0x1cd408b810f132a 0x8c07a81a100d2 0x4b600580070e3a 0x5de1a883bf1509)))) (q (q (q (w 0x4b413489770422 0x1a44c68735132a 0xacc08c892b0e3a 0x16e2096c0070046) (w 0x7060d082eb0a42 0xacc005871d025a 0x39c12d412d8046 0xe1c013838e81cf)) (q (w 0xfac0d5843f141e 0x44c49588ad06b2 0x4b449f83b50232 0x296444688df00d2) (w 0x8e003800b0046 0x211c456830f1511 0xd640c3819f031a 0x43c32f854e804f))) (q (q (w 0x4b626c8131022e 0x1c0348023053d 0x2dac17a892a8047 0x161c2c088ad132a) (w 0x2c2bf858b0b12 0x24aa159c0070046 0x126445682db8242 0x1d7445d87b485d7)) (q (w 0x333408f83970726 0x6cc0d38847115a 0x2654615888d0e52 0xbea17ac0fb01d6) (w 0x1ea464883cb0e52 0x2c07580fb0eba 0x2f62bc80bc85f7 0x13cc503812305f5))))) (q (q (q (q (w 0x2c4ca80e505ea 0x4c49542fb800e 0x17041948647056a 0x5042a987290812) (w 0x13cc07f894d00fa 0x2654615888d02b6 0x21215ac0070016 0x154c04089770e52)) (q (w 0x3fc4a6807d0282 0x30ac446815b09e6 0x17040058329132a 0x21600382b5131a) (w 0x21449583cb0235 0x2044bb82b5131a 0x253403e81410aa6 0xca4279815b01fe))) (q (q (w 0x30ac44687290b82 0x216003800b132a 0x26543948013140d 0x1792009c2fb000e) (w 0x25dc0fa85bd1582 0x24ac2b78c5f069e 0x4841cb83930b6e 0x69c67388ad199a)) (q (w 0xbec0098085030e 0x26546158729111a 0x81a009c0070016 0x332042c95d0aa6) (w 0x2db4347811b99d2 0x15bc2b480d4856b 0xbee00580fb01d6 0x155c5ec8a470959)))) (q (q (q (w 0x1514227845b01aa 0x191c15a897705f6 0x1c034898d05f7 0x2c07d80eb0046) (w 0x324420385448603 0x14d405f43038246 0x33447780e90162 0xfda05fc8df017a)) (q (w 0x91442340e98782 0x116c06a8557017e 0x8c03484070606 0x3ac07c888d01ca) (w 0x48c648830101f6 0x1c09088ad0016 0x35634d8bec817f 0x33447786990e25))) (q (q (w 0x91620785790aee 0x25dc181c0d504d6 0x24418086a3017e 0x8c46f8069010a) (w 0x3e444680130b82 0x13cc5038121115a 0x216005800701ca 0x2db434784e90199)) (q (w 0x944125899b12ee 0x1c4ae85530276 0x24417d40bf89e6 0x214398898d017e) (w 0x13cc5038121115a 0x1a40098023000e 0x2c07d80eb01ca 0x1a5408a895c810b)))))) (q (q (q (q (q (w 0x159c2bb88ef14ce 0x2a433783071412 0x263205fc3bb11be 0x3e444680bf05be) (w 0xd3c11a86c8817f 0x15dc47782a50d2a 0x19bc1838a0902c6 0x2fc398898d0152)) (q (w 0xb9c13f83bb0786 0x47c4958a070eae 0x69c42388ad0242 0x3ec44680850366) (w 0x1a400580eb01f2 0x4c011800711be 0x29642bb888c810b 0x191c04c8a2917b2))) (q (q (w 0x25dc4cd895d0122 0x2fe33783071296 0x2964446815b005d 0x281c17380bf131a) (w 0x237c034800b1256 0xbe3808023000e 0x257432382b505c1 0x1a44c680bf956a)) (q (w 0x45600387010046 0x1c4ae855305c9 0x9b40408cb482c7 0x3444a6423589e6) (w 0x24409a80ff020a 0x3541358235048a 0x1a8c0b180dd12ee 0x48c456888d022a)))) (q (q (q (w 0xca4017812114b2 0x1c46f80690016 0x4c38085c10046 0x31f404c402f810a) (w 0x25dc4cd895d0122 0x281c173866f0336 0x34600388df1256 0x48409180bf1159)) (q (w 0x8c003806901a2 0x4e04280130e02 0x22340d98a65108d 0x61c4c6873114b2) (w 0x4c4c68731005e 0xa2a009c00b000e 0x1c46f892b00b2 0xe9412f83ac805f))) (q (q (w 0x2160d781290766 0x1d040178121115a 0x8841598013127e 0x8c46f80690016) (w 0x1a414f800710d6 0xbd42794013800e 0x44c456402f81ca 0x162439481c0817f)) (q (w 0x3760d8835081a3 0x3742b3866f0711 0x9a42a489770422 0x1a439480d1131a) (w 0x2c07a802311be 0x34600980071256 0x19b463982090399 0x16740668579045e))))) (q (q (q (q (w 0x26545b583ff0e2a 0x8c46f806901a2 0x2c14580071256 0x1c00980bf000e) (w 0x152c030833881a3 0x1c068829e80c3 0x2dac4ca40d180d2 0x152a08ac57f0b12)) (q (w 0x464068412d825a 0x46449540d18026 0x162c08a88ac82c7 0x12640d5828a822b) (w 0x11020e0c8df06b2 0xd64188866f0376 0x8be1ac82ca839b 0x7060b181c1017d))) (q (q (w 0x8c00980d1127e 0x2e034800b000e 0x2242009c0690db6 0x3f4221402381f2) (w 0x1fea034c1ab04ce 0x74451f40fd839e 0x3f41578332839f 0x91618f8d2507a6)) (q (w 0x94646c831f028d 0x2a32134c5670b65 0x11542838a4508ee 0x1c542898716855f) (w 0xb2e371890c8567 0x12b216fc19f1905 0x19bc11142e188de 0xbd656b822485cb)))) (q (q (q (w 0x23bc5ec86910d8d 0xb1a17dc5770df6 0x19bc12f844515ae 0x48445682fb191e) (w 0x22341da81b50ce6 0xd9c48a88df14b2 0x125a180c35b1256 0x18c5018be108e2)) (q (w 0x11541ad85530276 0x3e444681b501ca 0x2454005895d156a 0x21ac180800706ce) (w 0x11cc5464305800e 0x11542c481230a9e 0xa42187c00712ba 0x26543cb831b87e6))) (q (q (w 0x24541828631061e 0x21ac1ad892b06ce 0xb82182c6db000e 0x2f84285800f00fe) (w 0x15e447784810bde 0x120c4a642e18aee 0x41409a80ff0082 0xb8420741338266)) (q (w 0x2c2e0835b0266 0x4d60da83b5000e 0x394207856714cd 0x6d409a895d156a) (w 0x170452c888d076a 0x21ac0038367122a 0x31ec2a74135800e 0xfcc15942e18b12))))))) (q (q (q (q (q (q (w 0x47445682e1132a 0x23bc27b81210246 0x22342bb8579154e 0xd6c495831f14b2) (w 0x1c4358367122a 0x39419b430f8db6 0x6d4187840f063b 0xc7c52c888d076a)) (q (w 0x7442e0835b1256 0x1c4358367122a 0x4d432684890db6 0x23f42e08977060a) (w 0x4d636d80070016 0xb86091811d05c1 0x15e455388ef09ee 0xc7c52c888d0aee))) (q (q (w 0x3ec17043058db6 0xb860e8831f066e 0x13040c280b30449 0x23bc2cf80a50146) (w 0x5bc0a7814d02a2 0x13dc18e88df02d2 0x22b4435830505c2 0xc7c52c888d0242)) (q (w 0x1c00588fd03a2 0x263415781858db6 0x1cdc212843b0862 0x245409a87431372) (w 0x21ac1ad892b06ce 0x1c14f86db000e 0xc1437f41358db6 0x484456825f052e)))) (q (q (q (w 0x6d42218a2d11be 0x296444683b510d6 0xc6c4ca42978db6 0xed40da8443052e) (w 0x1c4358a59111a 0x6bc1ec42af8db6 0x1c940c88a64860b 0xcac17b898d108e)) (q (w 0x22b408a88df036a 0xc1614582f7860a 0xecc187c1bb0699 0x2ff2182c8df060a) (w 0xb5c17984410ac2 0x30840d781b90f2e 0x2654216818907da 0x21ac157892b060a))) (q (q (w 0x1c005897711be 0x2532157c1350db6 0xabc4f3431b8432 0x311444642af800e) (w 0x1c55a8a5901ca 0x245218ec4890aa6 0xabc18e83218dc6 0x4d436d800710d6)) (q (w 0xc760d788ac855f 0x1b6c00382af053d 0x6141df8ce2855f 0xb84446867f076a) (w 0x263439b871d14b2 0x48445681af0e86 0xabc4dc800b11fa 0xa7c36d800710d6))))) (q (q (q (q (w 0x1f2a0c2c0070db6 0x3ec6488c7b096a 0x47c52280eb05c3 0x15a460943258a92) (w 0x6ec13f83250ade 0x2ccc456834d077e 0x24ac003871d11be 0x26340228135030a)) (q (w 0x1b6c15789b90e86 0x61600389e7000e 0xa7c22a8d231631 0x263409a886b051a) (w 0x12242a980070e86 0x279c36d82af030a 0xc044bb4135800e 0x61636d886b12ba))) (q (q (w 0x2634157c6e11669 0x4d42fd8185064b 0xc920c2c6db0e82 0x4d43a081850e86) (w 0xc1449541858db6 0x61436d886b052e 0xa4214bc6db053e 0x1704495828d046a)) (q (w 0x223430988fd0652 0x8d64ae897714b2 0x8d4073c21101cd 0x17ec30988fd0122) (w 0x1d0c4c6895d12ee 0x21ac0c28297053e 0x23f20c2c6db026a 0xc044c64235855e)))) (q (q (q (w 0x21ac2fd8741166a 0x1b22148c6db0dc2 0xc2c347879705ca 0xa44101828a852f) (w 0x263459a88fd10d6 0x1b842fd88df052e 0x6144dc89950db6 0x1b6c4bb813512ba)) (q (w 0xa4630c829e830b 0xa4447e42af8e82 0xa4404282ea8523 0xa7a148c8df051a) (w 0xa42172c98d0c22 0xa4636d886b055e 0x22340a0807d057d 0x187c52c88fd0e82))) (q (q (w 0x1d0c4c68553051a 0x122436d886b0522 0x25320a0c135030a 0x5044f3418580fe) (w 0x215430b87bc8283 0x19bc33b86c8851b 0x11141df825f0e16 0x296442683b50356)) (q (w 0x213c42985890e42 0x8844e582918242 0x288442c42af8622 0xa4615783110522) (w 0xabe434860f0f79 0x17ec431828d0522 0x1102146c1350282 0x6ec1a5429185f2)))))) (q (q (q (q (q (w 0x21bc14b82ae857f 0x17ec4298863051a 0x1fa2146c141026a 0xbae2a482831922) (w 0x61c22286b90bdd 0x13e467185b9077e 0x15a437f87e50a02 0x14417585670ade)) (q (w 0x16243908a4508e2 0x4d40a085fb05f3 0x220c3498a1a8603 0x21dc43a861705ae) (w 0x10f2182c3b50bf6 0xc12185c8b50c2e 0xc041d282c714b2 0xc060a081350616))) (q (q (w 0xefc0c3810d0889 0x140427c8ce30b72 0x15bc2b487e509ee 0x2914238805105d6) (w 0x43638085890e42 0x1b84182cae11805 0x50409a8301064f 0xcae52c887a8603)) (q (w 0xdc364866703e5 0xb5c151869304aa 0x71417c83b3074a 0xde1b583290622) (w 0x4320f9c6e115e1 0xa3418080370bf6 0x95609a85fb0282 0xcb6509838704b5)))) (q (q (q (w 0x244197c6e11615 0xecc1d282a3065a 0xc041b5803704aa 0xa340a081350bf6) (w 0x956370851e806f 0x2964442430191ea 0x48449180590677 0xc041b58085114a)) (q (w 0x50409a8037119e 0x2d644b74037851a 0xd0e37082970683 0xc2e19385fb0616) (w 0x24ba1a3c69b1809 0x21451088b10242 0xdac18881c5052e 0xd565108ae486a7))) (q (q (w 0x80c1aa860f02b1 0x1b841b5808515be 0x284a1a9c5fb06a6 0x17c21aac8c70122) (w 0xd541a943578d36 0xd4e2fd830b06d6 0x23d41b582030675 0xd4c4bd88cf04aa)) (q (w 0x50409a828d006e 0x242c30b88e8806f 0x1b84146c6e30407 0xcee01b8141026a) (w 0xd4e489861d11d1 0x21444c8a210419 0xdc371885706d6 0xdac0e2420d8676))))) (q (q (q (q (w 0xc44106836590a6 0x83619d81350bf6 0x1b8c19dc6e11559 0x4d401b8141041a) (w 0xd0a01bc0370596 0xc2c180420d8bf6 0x2884090832a8597 0xdac0428a2d1612)) (q (w 0xc441b286e110c2 0x7760ee832f0bf6 0x6e4273850b0a81 0x279422486d10d92) (w 0x258c188836b0cce 0x17ec0ee8c9310c6 0x122431086150a46 0x218462684848373))) (q (q (w 0x1b241cf86670a12 0xd9416b86930d9e 0xe941d982a30622 0x22ac187895083bb) (w 0x21a446d836b010a 0x248a0eec3b303ba 0xb2416681210692 0xb5c33388a50d92)) (q (w 0x258c188836b010a 0x7746498863119e 0x186c30a85230372 0x17ec01b84890c42) (w 0x14a01bc141026a 0x16cc06d80f700a2 0x15c42c48549148a 0x504193813480a7)))) (q (q (q (w 0xaba06dc0370e86 0x4d40a080370e86 0x77607f84f28373 0x6d40ee815b1035) (w 0x296444542af86d6 0x62157c2af0657 0x2914175811d047a 0x2bc200cc5890246)) (q (w 0x220c0da801901ce 0x244157860f14b2 0x1c742fd8b0b0102 0x1d0c36d86e106d6) (w 0x2b7a040c7430676 0x1d0c04080e78dc2 0x5040dc86e30e6e 0x20609a80db006e))) (q (q (w 0xadc0ee815b103d 0x22140da80191246 0x258c372890d14b2 0x218c587897b06d6) (w 0x36c04085fb0e3a 0x1d0c0a081350db6 0xcba00cc0370e6e 0xdc3a180190912)) (q (w 0x1d200cc1350282 0x48449240378c2e 0x229c0488a2b0422 0x20646a836b010a) (w 0x2164be860f00e9 0x219401b88f70102 0x1b6c4c0800712e2 0x212040c01912ae)))))))) (q (q (q (q (q (q (q (w 0x260400380810e86 0x1d2040c0190db6 0x260400380810c2a 0x24aa00cc6db0032) (w 0xd9c1ad8915039e 0x260400588fd10d6 0xb4c654892a80eb 0x21ac1458a2d05ee)) (q (w 0x1d44c0800b11fa 0x1b844b589e700eb 0x33413c82c68103 0x237c09088ad16a6) (w 0x6bc52c888d0ce6 0x24544958121115a 0x2654435836706b6 0xc7422140858102))) (q (q (w 0x36e69283bf0242 0x21457b892b0642 0x23f44358081132a 0x912040c9810016) (w 0x3e407d87510f86 0x1d8a042c11d04a2 0x22b40d7844505a6 0x245469283bf0242)) (q (w 0xd6c49581fd06ce 0x2c47e886b053e 0x36c43541359302 0x4d44c0800b11fa) (w 0x1d603a829e81b7 0xacc60282c30d3d 0x1d44ca83ed0882 0x2042eb80db1256)))) (q (q (q (w 0xa7a03ac9e7026a 0x28b414540818c06 0x36e43589e70622 0x263409ac5fd053d) (w 0x20447e874101b6 0x1d636d801900ea 0x245449581230109 0x23f4435836706b6)) (q (w 0xa7a042c9810016 0x260400588fd1126 0x24ac061898c81b7 0x1d0c4c6808501b6) (w 0x1144c681350e3a 0x1b6c03a87431372 0xdf448540858032 0x28b4370888314b2))) (q (q (w 0x148c0ae836b0622 0x1d0c0ae40c38f7a 0x182c30285ff0186 0x21600c8085000e) (w 0xebc48a83b50515 0x36e36d80850187 0xc7c61c89dd1099 0x21320a0c3911396)) (q (w 0xb24364415d94b2 0xb5c33381b9865a 0x49444183870122 0xe9443b888b10ea) (w 0x5040ae8a59076a 0x182c2fd8085076a 0x36c00385ff0c0a 0xe1c0dc41258032))))) (q (q (q (q (w 0x244c4d5809105ae 0x215c45c88e90f06 0xebc1d281251212 0x181430585fb010a) (w 0x6406d80070bfe 0x222c52c8912824b 0x1c30281250e86 0x2141da83af01b6)) (q (w 0x183467240858032 0x49655a829e81b7 0xebc446891501f2 0x1b6c0428075076a) (w 0x1d462b89b880eb 0x1a03ac0850032 0x6404280750c12 0x1d61f580be8033))) (q (q (w 0x2cb2042c1ab017d 0x44c16f88ad15ae 0x285441741418b12 0x6407a815d8a92) (w 0x216042828a8373 0x6e636d81b9053d 0x22b40a781951119 0x211c1c780730226)) (q (w 0x3d421182c7062a 0x1d422241cf91be 0x8841948375039e 0x6e40428325024e) (w 0x24aa0dcc6db0032 0x214221811900ea 0x73e318829680eb 0x1b6c00c81b900e9)))) (q (q (q (w 0x6e61ac816280eb 0x70600c86db0381 0x279c36d807511fa 0xdd410b835080eb) (w 0x97c11082d712ee 0x49c1d78113115a 0x6520eec8df0766 0x7742238b2d00e6)) (q (w 0x21408988ad04be 0x29a446f83a50766 0xebc48a83b5111a 0x1ce00c86db00ea) (w 0xb5c1d98223068d 0x46415f892a832b 0x1cc47e82a30372 0x6403a83b3074a))) (q (q (w 0x1ce36d897711be 0x1d61a8821705e9 0xa940b7803f03e1 0x1b8437a8075013a) (w 0x223445688470dee 0xdd452c811305be 0x25dc46f8127122a 0x8844dc86db008a)) (q (w 0x10e4212843b0dc6 0x1b6c3a1898d0032 0x50421f41dd80e6 0x2234456816307d6) (w 0x245452c80850226 0x1b6c3a1898d0032 0x1cc0ee86e31372 0x464510892a80e7)))))) (q (q (q (q (q (w 0x1b6c00c88fd0372 0x2140618072810b 0xa7a039c6db12ee 0x245407a808102ba) (w 0x20637180190db6 0x20447e81c113cd 0x1d8420340818db6 0x16f40e885d108be)) (q (w 0x45c087829f0c0e 0x1d0c4c689810a92 0x20400c891501ea 0x16da042c6db00e6) (w 0x4644958027025a 0x21447e800b0bfa 0x260400c891501ea 0x1d0c4c680450e3a))) (q (q (w 0x1b8c36d80730102 0x1161ac8a0e804f 0x9e36d80c3004d 0x11742b480790e09) (w 0x235c2a486d5148a 0x1ce390854b028e 0x43c12a80370616 0x185c11080f5022e)) (q (w 0x80a01bc0070c16 0xdc37182210dc2 0x4642d14037800e 0x9542c4830a80f3) (w 0xde01b80070442 0x32029c72100a5 0x20639080f5121e 0xbe418081cd1245)))) (q (q (q (w 0x168a042c0070bf6 0x2142ff8523039a 0xd640344085800e 0x23ec44588ab1252) (w 0x159c08c86ff010a 0x29640898549171e 0x46448140698e42 0x226443c81ab0472)) (q (w 0x216474811300a6 0xc44370890b0bfe 0x20403488e91226 0x158c1c74069800e) (w 0x30e08c89288103 0x1a6371803700d1 0xd64096c1191179 0x236c1888141838a))) (q (q (w 0x1c2fd8069116a 0xfa41484069806e 0x7944868359004a 0x58e09380f509fe) (w 0x240c4cf89250219 0x2972086c0070bf6 0x45c087854b0d4a 0x12640c385b70ade)) (q (w 0x4640b1810d06b2 0x1c302860f0e3e 0x183c29187010d46 0x22f2086c6e3000e) (w 0x22d446788cb004a 0x183c08c810d04ee 0x1c0403486a30c0a 0xc02034c037000e))))) (q (q (q (q (w 0x22d4291820d0bfe 0x247c0e78922821b 0x44c59f4163925e 0x4640b183590882) (w 0x6ae18880070bfe 0x6ac155822f00f1 0x17ec08683110282 0x8bc0614079800e)) (q (w 0x1e447d88db1322 0x8bc1ac824280f3 0x1a8c165811903e6 0x10f400380790c0a) (w 0x1c03480790c1e 0x17242a54069806e 0x1624034407993c2 0x46400a88bc8187))) (q (q (w 0x4640844015912a 0x1a42bf80371202 0x42600c80270186 0x1102086c1190031) (w 0x506188816306b2 0x6ae4c8822f15e1 0x50411783eb173d 0x183c08681ab02c6)) (q (w 0x1a400385c10bfe 0x42400c80270186 0x39e07380068283 0x4342d1822f0555) (w 0x6401380c30282 0x62409641098212 0x1a42bf810911ce 0x1a600c80270186)))) (q (q (q (w 0x30e4748a5910ed 0x2142a585c90671 0x302042c0070bfe 0x212060c3590412) (w 0x21653480c3070e 0x1b84061c0c11241 0x6ec50741098232 0xe1c084410d86b2)) (q (w 0x17ec16b80850a46 0xe941d98391000e 0x52042c3af076a 0xdc04288b50226) (w 0x4640b18af0802b 0x17fc16583870182 0x21600385fb0b82 0x18143af869711f5))) (q (q (w 0x30648082cb11d6 0x1a5c1668045125d 0x267a022c6670d92 0x114086892f032a) (w 0x46406083870186 0x1c2fd82d7010a 0xebc1d283b3006e 0x640138069002a)) (q (w 0x22f41ac8ad8808b 0x71c47388b50232 0xdc0348015008a 0x1ca00ac0270032) (w 0x13742c48117021e 0x1874305835312fa 0x1c09382210c2e 0xc142e08522806f))))))) (q (q (q (q (q (q (w 0x76201bc037000e 0x2e141f5804586b2 0x2c3c08981191156 0x1ca034c0070c1e) (w 0x51c36a87050bb2 0x153c5c78117021e 0xe0c19d8589000e 0x6401b8069000e)) (q (w 0x543a1871d004e 0x25a43028962806f 0xde371803680d3 0x1cdc3a180e7004d) (w 0x49200ac037002a 0x6400a891501ea 0xd640db40278db6 0x188429186090b46))) (q (q (w 0x9c08c80070c2a 0x5637180150032 0xd200cc6170fc5 0x1d543ab82eb0ece) (w 0x16243908123072a 0x24e407c80fb01d6 0x241409080070032 0x9e36d8015127e)) (q (w 0x9c01bc079000d 0x1c37089350bfe 0x5436d893f120a 0x1d9c01a8282804f) (w 0x1d543ab87e90b12 0x48407d80eb072a 0x183c3f140358246 0x17fc0c74073927a)))) (q (q (q (w 0x23b43f18085800e 0x6401389cb1236 0x5436d893f000e 0x17240bb8a82804f) (w 0x1c2c487210a96 0x291c2fa40c181ea 0x246c54f80c08187 0x17fc49b80c18232)) (q (w 0x24fc0038019120a 0x1f8c01380150db6 0x18543f14027802a 0x24fc003802701cf) (w 0xbc2013c0150db6 0x2274090891b1396 0x2db43478ce90332 0x24401389430bf6))) (q (q (w 0x24cc00c88ed10b6 0x1b6c49f800701ce 0x17fc3b640e7802a 0x24fc00380e7126e) (w 0x66a073c0150db6 0x46448d875f0cde 0x23b42ff89370d1e 0x1c01389430032)) (q (w 0x39c00a86db127e 0xd5a00cc0150eda 0x1ca013c2250546 0x5449f80070032) (w 0xd200cc6e30db6 0x185430b803700a6 0x21201ac0070bfe 0x24e401a891b1396))))) (q (q (q (q (w 0x1c30b88ed120a 0x185c0604035927e 0xd400385ff126e 0x24fc003860f172e) (w 0x241400c871d0db6 0x1b8c00a87e3002a 0x663378384802b 0xd634786911699)) (q (w 0x2912029c1b100e9 0xf2c394854905c2 0x1ce08e85890246 0x216317863112b9) (w 0x3060e880f50671 0x39e33782950d91 0x22b4073838505b5 0x39e46f868f056a))) (q (q (w 0x1d745e283c50839 0x45c087854b08be 0x3040d083970726 0x1692084c98101ea) (w 0xe4c08f875d178a 0x43607580fb199a 0x5bc0a880a511dd 0x5065e8812d82d2)) (q (w 0x4e40a680890309 0x69c4f080e502d2 0x86c00c86fe82c7 0x120c47782c50ac2) (w 0x30cc2f78ce90be2 0x2db4347879701ce 0x159200cc8df0e6a 0x1a4461840e782aa)))) (q (q (q (w 0xe3c1fa84c682ef 0x19bc112815501ce 0x282417d88ef0dfe 0x237c00a8c2b111a) (w 0x2f240bb86db132a 0x55604286db12ba 0x278447780e50e75 0x22342b38a09034e)) (q (w 0x22b44358c2b00e6 0x55449581210232 0x74400a89810bae 0x25740bb899513ce) (w 0x1b22039c0850db6 0x9ac3498095057a 0x1cc37e8c2b111a 0x265446f8085002a))) (q (q (w 0x2b8c66340738db6 0x69c029812d0266 0x6cc62c405391be 0x16941768847011a) (w 0x6cc52640958d82 0x1b2c05d8317011a 0x2f6447780950be2 0x237c204822501ce)) (q (w 0x2d3a05dc8ad02ee 0x288c42384cb0366 0x2542d288ef05da 0x25646f86bf0d82) (w 0x254073ca470bdd 0x2ec13983510432 0x2f2402988ad098e 0x22342c481770812)))))) (q (q (q (q (q (w 0x2654084886b1856 0x22b2029c71d12d6 0x24ac1b9812102c6 0x424446886b00a6) (w 0x1bdc37c86f51856 0x644ca80730e3a 0x279c4ae896b03a2 0x5420480850db6)) (q (w 0x167426782f48033 0x28245b583ff18ba 0xeec34b838480a7 0x180c5bf407384d6) (w 0x21ac1bb81c2810b 0x2daa04ac0150812 0x180c0ae40bb819a 0x155c5ec41098e6a))) (q (q (w 0x113c22d84ad097a 0x26742a784710ba2 0x2f6a099c5bd1302 0x54c5ec415595d2) (w 0x253409b80e30952 0x22403f815508de 0x32442a7813308e2 0x180c0e8895d023e)) (q (w 0x282405d88ad01ca 0x45408480f9111a 0x1fe39a896b12ee 0xbcc16a827f19b1) (w 0x2ec30188df0d46 0x1ad41c240898e6a 0x4ce39a86ff0152 0x204c09985770111)))) (q (q (q (w 0x22b446f811f1922 0x3e44468a090176 0x254084807f0e6a 0x25ac00c8977122a) (w 0x3e419c407f8db6 0x1fc1c88073111a 0x24544b581d111be 0x1b6c4ca87350db6)) (q (w 0xab4191833680ff 0x174422f83970726 0x22630185bd03a2 0x3ec0868b7907c9) (w 0x1d745e28762812b 0xe4c08b810f163a 0x174422f80c1072e 0x30630185bd03a2))) (q (q (w 0x5452280510111 0x5406081d10672 0x22407a80948113 0x16f43018981002a) (w 0x2561c88a2e8113 0x245419e808900fd 0x6436d897712d6 0x3ec0af8c7480ff)) (q (w 0xc7c0fe812313c2 0x25dc0e8807f1256 0x1b6c4c0891512d6 0x6637080150032) (w 0x23f203fc1f50291 0x2a6200cc0190db6 0x1ac546408983ea 0x115430c80c199e2))))) (q (q (q (q (w 0x245447e829f1302 0x31ea00cc0190db6 0x1ac2084ca4500a2 0xbbc08485210cfe) (w 0x572084c7270c26 0x7dc540410d8c26 0x1d740de83328267 0x4cc18f81d10246)) (q (w 0x5407580fb026f 0x54e07a81448293 0x291423e85a50289 0x16245c781370212) (w 0xbbc07a80eb01f6 0x339c07681be8213 0x152a0a2c1730342 0x600185490002))) (q (q (w 0xbf2001c0fd0665 0x541c98589079e 0x2a141cb833482ab 0x554030415d9826) (w 0x15bc08b810f02ba 0x540d08c1d19ce 0x1dc09840618b12 0x35413541558342)) (q (w 0x33c466b415d881e 0x150c2b7856900d6 0x16245c7861f019e 0x6411a898c80d7) (w 0x70c49540cf8db6 0x102409383770232 0x33434c8a9482c7 0x5de2bb857911de)))) (q (q (q (w 0x4b40a680a10989 0x864663816902de 0x69c46f835100ea 0x14e404f81fe830b) (w 0x6120c4c847011a 0x4da0c2c3ff02ee 0x6144958173023a 0x25ac0b1886b012a)) (q (w 0x263452c888d1302 0x5448a88fd0032 0xf0a04ac6e10db6 0x10720b1c3cd18de) (w 0xf240b141738e62 0x2a04118804902e6 0xbbc0e88a2f072e 0x254456829f0326))) (q (q (w 0x644c689810bae 0x1b6c00a891511fa 0x19ec18c4095819e 0x1d8c47c85e282e7) (w 0x28bc1cb839302e6 0x116c39882ef19ce 0x6160e885bd0ba2 0xe5c1c9817318a9)) (q (w 0x15242b485af0672 0x16f42e8845b0e62 0x126c54a417383a2 0x26340b98184831f) (w 0x245447e89771302 0x6161ff818e82e7 0x33c04a8173053d 0x265436d80150032))))))))) (q (q (q (q (q (q (q (q (w 0x28418d40958db6 0x5bc0a6807518e6 0xffc0bb88df02d2 0x9ac10b8c7280eb) (w 0x33e46f81a700ea 0x8c41cb804902c5 0xbbc20f841d1502 0x33c456861303a2)) (q (w 0x3d443580e51302 0x5439880f9111a 0x126495898d0bae 0x584066853901a5) (w 0x9ac1238505015e 0x2340bb807502ba 0x68c0c98847115a 0x5244958049030e))) (q (q (w 0x265446f89810b82 0x223407a886b01ca 0xa7c4c6801501f2 0x1b6c48a88fd0032) (w 0x130410a8c72811b 0x53c0a680a3044a 0x237c0b4816f0282 0x68c0c440cf97a2)) (q (w 0x33c1c8826b083e 0x69c0c2859d019a 0x21ac07282ef11be 0x1cc407c888d01ea) (w 0xe4c36140cf931a 0x22b40c9841f072e 0x26040a4892b019e 0x3ac07d899505de)))) (q (q (q (w 0x26344bb80150e62 0x5261988402819f 0x6404680cf053d 0x245404a895d11fa) (w 0xe44086408d8db6 0x1d344c6829f145e 0x23400a84090e02 0x1b6c00c891511fa)) (q (w 0x254084829e812b 0x2634046872711fa 0x1b6c00a89150032 0x25636d8125011b) (w 0x12203ac1a700e9 0x1d445680150326 0x223407a886b01ca 0xe4414f833d01f2))) (q (q (w 0x260409b80148093 0x23f414f80eb01f6 0x245404a8019131a 0x23f402486db1256) (w 0x1b6c04a8915132a 0x5244bb40498032 0x187c17789810092 0x644c688fd011a)) (q (w 0x5404a80eb01f6 0x1aa024c6db122a 0x5447e898d0e4e 0x25400c808d0092) (w 0x4f200cc6db122a 0x154c09088ad034e 0xd7c4f940498912 0x1d631d81d480d7))))) (q (q (q (q (w 0x32ea067c35f1695 0x23c281410986be 0x1761b8805c821b 0x15209bc35f05cd) (w 0xd6c02c405586b2 0x1ce39a807280b3 0x2a2094c1af0251 0x1c9438540a984e2)) (q (w 0x5763018762827b 0x52205ec08f0179 0x12c32f4149894a 0x4a61b581288097) (w 0x1820b0c5510dd5 0x162400a8729028a 0x15bc673817480c3 0x68408b8729183a))) (q (q (w 0x2a4c4ca41458b12 0x12c20b1cb15139e 0x70c23886d10496 0x2ec2a785370cda) (w 0x5144ca8735022a 0x3442fd816312ee 0x544c081191256 0x2ee36d86e112d6)) (q (w 0x1842fe81a51329 0x122406880bb131a 0x544c081191256 0x2fc36d86e112d6) (w 0x245436d886b0aaa 0x2572030c6db012a 0x18636d8061024a 0x4ac4468c2b05b1)))) (q (q (q (w 0x260400a80d10bf6 0x18404a835f0db6 0x2fe30080de8177 0x260404a807901a1) (w 0x245400a80bb1256 0x75c38c40798db6 0xa7a05dc69518b6 0x25da03cc6db00f2)) (q (w 0x339c1e88a21014e 0x15bc6668393072e 0x1ca42cc81930b6e 0x22b400a8915132a) (w 0x281c36d892b00f2 0x37a08ac09500c2 0x45206fc98d0bfa 0x1b6c03c88ad0242))) (q (q (w 0x26434a8bd0822b 0xbca04cc735053a 0xb541bf82250102 0x237c0398ae90132) (w 0x2454048828b0e6a 0x281c36d892b00f2 0x20608a809500c2 0x34404080bf12b9)) (q (w 0x1b6c4958981002a 0x37c04a8061140e 0x344030892b140e 0x1b6c4c08015012a) (w 0x1e44568121053e 0x602030c6e30db6 0x2b6c385407982a2 0x25602b84ac8103)))))) (q (q (q (q (q (w 0x4cc54080c90379 0x8e01189188193 0x34648680f91109 0x23400c86190a39) (w 0x25ac36d891511fa 0x6637086e30db6 0x2361e58729082d 0x37e39481a30831)) (q (w 0x2f45a7846f0921 0x23e29e81a9011e 0x1d5205ec5890d01 0x88431188070246) (w 0x3ec07589810016 0x3d44358019140e 0x45635186db00c2 0x1a5c200811b0e31))) (q (q (w 0x50425b411b8e6a 0x9ac50480cd0176 0x2ee46f87350236 0xb4c06f808f108d) (w 0x26541e588df011a 0x48445681a70176 0x2c2fd80f9111a 0x281c00a80e51302)) (q (w 0x18407a886b0032 0x170431240df8db6 0x202410081bd01be 0x175c0918c910eba) (w 0x2c11086a3022a 0x3ec075895d1302 0x645038015063e 0x1b6c03080f510d6)))) (q (q (q (w 0x45646f830281bf 0x5a4096814f004d 0x45437b86f91866 0x17ec46f80e50dc2) (w 0x69c4c080190016 0x3e44468121115a 0x18448a80f510d6 0x4d44bb41158db6)) (q (w 0x26040058115822a 0x3d44358019140e 0x1b6c4c68061122a 0x23437781568237) (w 0x1cc405e81bd0e12 0x48c3ae83cb0b12 0x37c4c6811b132a 0x260400c8015140e))) (q (q (w 0x21ac07d80eb12ba 0x1b6c030891501ea 0x26446f8136811b 0x69c05d40998122) (w 0x2644958121115a 0x6400585fb01ca 0x21ac07c888d1302 0x26636d806101ea)) (q (w 0x3d44358981005d 0x6400a8099005f 0x1b6c030891512ba 0x287c4bb4099811a) (w 0x25ac27985fd0366 0x5420480e50dc2 0x22344c0800b0bf6 0x3d4435809101f2))))) (q (q (q (q (w 0x1b6c4c6801900c2 0x2ec08a892a8177 0x24544c080190016 0x26401786db131a) (w 0x540308915011a 0x1b8c36d895d0032 0x1ca42c48206805f 0x3341358a08811b)) (q (w 0x18044bb8b6d01aa 0x265439a86e112d6 0x48445681a7011a 0x5446f80e5140e) (w 0x154c4c080190016 0x3e4446802f0912 0x1b6c03080f510d6 0x1b8405f896a811b))) (q (q (w 0x260400c800b011a 0x24aa04cc6db005e 0x21ac04680990092 0x39407c80f5111a) (w 0xc8401786db00c2 0x2c01782e50db6 0x2e36d89810032 0x147c47985ff11e9)) (q (w 0x54c2068aa08033 0x30644d987050e16 0x291402884f90a02 0x1f92017c7230b12) (w 0x144175856f0ad2 0x185431088f28093 0x2914017804880c3 0x1c2a046c7230b12)))) (q (q (q (w 0x16245228bff00fe 0x1b540a9800080ff 0xe2c385870507a2 0x291401780510bb2) (w 0x639180070b12 0xbe2c48b8f0119 0x15fc34785fb01cd 0x1c00c873516da)) (q (w 0xf2c03f40998016 0x2ec046828c8177 0x1842fd8589171e 0x1c8c00380190bae) (w 0x2641a0800b002a 0x66370800b000e 0x1c2fd80bb005d 0x1664040854e80c3))) (q (q (w 0x64193408187a2 0x5b200cc00b000e 0x113c0a6854b01ca 0x29427a84650982) (w 0x26633785370af2 0x26401a857714f9 0x15fc5cf826b01ba 0x120c52c854f1122)) (q (w 0x239c583891908e2 0x2c544e78bc90be2 0x84400580070bf6 0x13e402440358032) (w 0x2e7c30a8c190a9e 0x25bc4c489191162 0x14f40104049800e 0x10740d1884b0626))))))) (q (q (q (q (q (q (w 0x292c0fa8cc90552 0x1d740d3809101d2 0x3ac07d815f10de 0x48c18f81190046) (w 0x2c1c48c892f006e 0x1c2fd896f1312 0x298401340218442 0xfe42f7859b076e)) (q (w 0x1cd43cb868f16da 0x8c0e385f08047 0x17ec00a80210d1e 0x175c00c800b000e) (w 0x1945b64021806a 0x8402487350d1e 0x175c00385fb002a 0x2c00a872f0016))) (q (q (w 0x25bc2ff897a8043 0xce4336812e8047 0x7e2ff85c9003e 0x2a402988cb00e5) (w 0x15242b3801f02b2 0x5c400381530a96 0x166c1ff82b3067a 0x2dac2bf854f00a2)) (q (w 0x243200fc00b0e6a 0x23a013c90b0bfe 0x68c01ac8d30626 0x292c66482a9083a) (w 0x3ec0af875d01d2 0xc7c07280d101d6 0x248c4aa80370246 0x18542ff88cf12e2)))) (q (q (q (w 0x9c00c82210bf6 0x14e0058015000e 0xa2426980c70069 0xccc03d8a5d0502) (w 0x6f43b285450156 0x1d4447287730316 0x3ec64887570eba 0xb8c10080e501d6)) (q (w 0x464091831f12a6 0x24840ac8609133a 0x14c4b189651196 0x8842fd8171003e) (w 0x8401380230032 0x7e0058015000e 0x47c65884f90fc9 0x64c60c85850a9e))) (q (q (w 0x17fc4b888a50b16 0x248201ac0070c2a 0x28a443081370242 0x228c60c851b0226) (w 0x17ec00f80351196 0x8401187350032 0x1cbc0058015000e 0x18200fc00b002a)) (q (w 0x1c30a85d70e46 0x17ec5698a448043 0x240a011c211000e 0x2ec49040618176) (w 0x1c2fd80610042 0x7c01180218e46 0x18600580150032 0x14c4b8833d0119))))) (q (q (q (q (w 0x18401386150bfe 0x5400f8723000e 0x176c52a40538016 0x25943048001148a) (w 0xd2000c00712c6 0x184013800100a6 0x5400f8723000e 0x2892000c6e10016)) (q (w 0x1b8c000401f8122 0x12c27c80ca8003 0x4c45228b8f1366 0x152c2db810f0ade) (w 0x9e2c487230342 0x17ec465861506a9 0x183c63988aa806b 0x45c087802914ba))) (q (q (w 0x152426c80070262 0x46457882110a96 0x1224013811315be 0x9e0d080071616) (w 0x9c07a86e31559 0x1c5058019002a 0x1a2013c00b0002 0x1c013804b961e)) (q (w 0x122013c00b0002 0x175c397802f0a1e 0x122400a8aad067a 0x318412d8293040a) (w 0x84458580910bf6 0xd7c01a80010096 0x640058007004e 0xdc16e402f8dc6)))) (q (q (q (w 0x2c2c556831f0912 0x1c000802f15e2 0x12a017c6e30016 0x232a01ac00718be) (w 0xbaa01bc8db0c1e 0x8ea024c54507be 0x21140248567080a 0xaa4135841d0346)) (q (w 0x69c5258cc9054e 0x57c1958ae501d2 0xdc07282210c1e 0x1d743ab85cf0e5e) (w 0x122402585d70246 0xbc07d80eb1616 0x9c01a8af1063e 0x1c55680150032))) (q (q (w 0x20f2024c00b0002 0x2974086803d0346 0x15e42a28b1b089e 0x14e24485670aee) (w 0x9ac11d84051079 0x15fc01e85050346 0x12242a282eb14ba 0x69c01b80e50bae)) (q (w 0x3e44418053004e 0x3ac07d872f12d2 0x1c585804b005e 0x2c00a80190002) (w 0x1fd41318cdc806f 0x314401b85690ab6 0xe5402488a30fda 0x840908adf0246)))))) (q (q (q (q (q (w 0x3ac02585d70442 0xd4578831f005e 0x2ab400a8019004e 0x1b8c0058001000e) (w 0x2e16680248003 0x334a000c6e10001 0x72c002400b8016 0x278408e80fc800b)) (q (w 0x82c11f40158246 0x861f98c408033 0xa012c31304b5 0xc7c091811d07a6) (w 0x48c5e680fc8007 0xc7c08e80030666 0x2e3c4c44003971e 0x153c02887e4804f))) (q (q (w 0xd60378c7a805f 0x26ea01bc211136d 0x2cca024c3ed0e7a 0x18d42f7404b86ba) (w 0x8ac65e833280a7 0x17bc02f821a80c3 0xb14566405f8be2 0x2fcc3a486d080cb)) (q (w 0x1d1419f40698c66 0x22037c363036a 0x4444cb40098dbe 0x1ee321816080e7) (w 0x1ea046c00111c5 0x1d1403d408f8e72 0x684098409986de 0x17bc164846c814b)))) (q (q (q (w 0x1dc54c40a98bea 0x2ae1af8caa80ef 0x2f631a848117c9 0x5ba05fc001132d) (w 0x38a063c167071a 0x142c05e40cb81fe 0x14e02980a9097e 0x35a054c1a10b71)) (q (w 0x11ac22584ef0072 0x163c1e8870a8073 0x3360d1841c817b 0xc4413e83b10031) (w 0x6603e836b001e 0x13ca03ec3cb0465 0x23fa068c36b035e 0x8a42dc40d5844e))) (q (q (w 0xdc401240dd8b12 0x1b7c07740258116 0x8206fc6370aa2 0x1ca405f40218e7a) (w 0x2f639480bc817f 0x2a2012c6450049 0x18244bc40a98e62 0x17fc4b640e392be)) (q (w 0xe1c65c40e792f2 0x84401b83e30376 0x18744c74037811a 0x18144bc408d91fe) (w 0x455240ef931e 0x844005834a81fb 0x9e013802e821b 0x4464b6861711fd))))) (q (q (q (q (w 0x4564af861b131d 0x46e4af862111fd 0x31c0b782990085 0x265a08fc4e709ca) (w 0x312092c3631386 0x4944c980070c16 0x31647f899707fe 0x166c03cc1a700f1)) (q (w 0x4ae4c28012824b 0x11a405c82b10071 0x10c00784bf023e 0x3e11280a103c2) (w 0x21c09c837103dd 0x1b2a01cc181029a 0x45458883b70cd6 0x145c28680390bf6))) (q (q (w 0x1e40c1800f008e 0xdc44c9836906d6 0x8940a680870272 0x3e0c0814f11c6) (w 0x2c3415083b700d1 0x128c095857b01ce 0x10c007846708ca 0x238c11280a103c2)) (q (w 0xdac09d814f00f2 0x21c09c83711326 0x4aa007c181029a 0x79c36580a1961a) (w 0x13ac27880430492 0x11c051811f018e 0x9bc16782c1016e 0xdac03c8183001e)))) (q (q (q (w 0x4e41b8899306d2 0x3e0c0814d010e 0x14dc0f1806901cd 0x238c1db83fd0ce2) (w 0x17d407740439326 0x17ec2a9804300d3 0x16c00d82250072 0x203400b80b50166)) (q (w 0xdc41b58993001e 0x60c47181390276 0x534043814f00f2 0x17ec034400f8302) (w 0xedc10f82568037 0x1c47185fb0036 0x16c00b80e5010e 0x24b40a7818300f2))) (q (q (w 0x534082880d00d6 0x3c08389170302 0x964149825a802f 0x264c06a80130bf6) (w 0x8840938985002e 0x2cc112805b010e 0x5340078105101a 0x6040a788e30306)) (q (w 0x5e02588ae801f 0x263a00dc6e71359 0x32f40ae403984ca 0x5e08980168087) (w 0xdc073404b9282 0x2ef201bc3590bf6 0x544112804703d2 0x5940b7880d029e)))))))) (q (q (q (q (q (w 0x16e471827b0206 0x1a60bc817b001d 0x93418985d50141 0x139c27884eb01ae) (w 0xcf4373840906e6 0x22bc0d681670272 0x33742ff800680f3 0xaa4140804f1992)) (q (w 0x3ac1df84171496 0x1e40238561001e 0x24c4520802d0392 0x1a40b281670722) (w 0x245c1b9831f0442 0x2bc0d6813900b6 0x1b9c45780ad0162 0x12027c33d0812))) (q (q (w 0xb421983c70782 0x9ec48b89311482 0x3640a681650722 0x20c045880d11fe) (w 0x6b44718985009e 0x1cbc45780ad015e 0xb61df8aaa800b 0x21b2027c01710d9)) (q (w 0x18044af808f0756 0x16e1b086dd12da 0x106413f8393014d 0xd3445783bf0362) (w 0x339c2db81130ade 0x5fc43685890342 0x25b41f7860112be 0x1ca41b088e30dba)))) (q (q (q (w 0x1a64bc805b132e 0x1c7414780a712f1 0x203203cc9970b12 0x5bc57d816b01c2) (w 0x6a404e830d169e 0x1dc424895f0a7a 0xe4c03c88ff033a 0x15bc20c827f0722)) (q (w 0x6c40fa888f0ace 0x339c2db896d077e 0x2a5c374834f1856 0x1c7447186dd07de) (w 0x25040d089970b12 0x1de08988af0e8a 0xd203cc06d01e1 0x291406e848f0052))) (q (q (w 0x152c08781170262 0x1c842db856f19ce 0x261400640358b12 0x364c987210b12) (w 0xd64c98985006a 0x1d5c4af8d0103f5 0x18c24980290ade 0x4c42a4810f022e)) (q (w 0x17ec4c2854b089e 0x264c00381270aaa 0x13e42b48b888053 0x32c42dc85b700a2) (w 0x20e07989850a9e 0x3b447284cd0979 0x3cc04185870b02 0x23fa014c9850052))))) (q (q (q (w 0x1244bc860b0056 0x464089892d115e 0x265c0148bb71756 0xa64c98007006a) (w 0x12e4274859b008d 0xc54010827d0d2e 0x861f988e317aa 0x84046835901f9)) (q (w 0x49c2fd88e305fe 0x6844a0819f1092 0x6344578197111e 0x864c980070052) (w 0x3bc046804501f9 0x1c1f980210e7a 0x6844a081271326 0x86014818d115e))) (q (w 0x12344af853d0951 0x152c2278a4508e2 0x49c2aa80070bf6 0x264c014819f1092) (w 0x360108997001a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,253),(1,38690312124034209829789737),(2,343030715059298393584258749335941109178398),(3,991336),(4,1121523314231533737),(5,76775645023141754001875113),(6,138555110072345),(7,623988882193344214786611847321),(9,11342266472),(10,38387305743747121236221972),(11,1135044008248533017),(12,4888538616463603294812570570137735),(13,2039989),(14,74960189979121892684144788),(15,596757224049510816075285299353),(16,140204646006809),(17,1040432130578964601),(18,9187564009137426866321),(19,628912229346760026667325423688),(20,138555108360217),(22,136901479833663),(23,32040297778966558109433928),(27,623990695692817163112957288553),(28,1148556460156575856),(29,98967322140813),(30,70376328110112),(32,70126110225834137407889544),(33,2150190464162502383126209957797892),(34,1040437629546848425),(35,138553096519884),(37,1135044007576469529),(38,633883637758609121719283343517),(39,1135044008248533144),(41,5152348606011197913644326050144454),(42,77378373722800370482413725),(44,77378373722800370482389145),(45,631425591549743678670769037415),(46,1121506819476553881),(47,8781695141205104771240),(48,17614380569782699025353158917022318596),(50,9445602261634188107936),(52,5192920855579152097771770568581185),(53,855784545856987271),(55,75264524470949538398707865),(56,70377267757136),(57,9298280541963484381310),(58,1085493418036633764),(59,77682855991273380396851225),(60,238713322386694149),(61,9445854494551147217049),(62,4722938475760140492817),(63,8560329652092422045751),(64,8560329652092422070303),(66,486445391383175204),(67,1135000025098764425),(68,6161667424317086179336),(70,1135039058767978601),(71,9408961006403728113817),(74,70125372288515545213755527),(75,213858702639108),(76,1121528811856863385),(77,2483191813),(82,35735805788168),(84,508958440308613145),(85,100616656593031),(93,8560329652092422070327),(94,69826370871327),(95,17046708289),(96,32040371597458703819120681),(97,127558852329566),(98,623988882267194245874279719038),(99,5111711971772587458231506138464396),(100,18777495625963459012797270500688674820),(101,86321998798995),(102,576496490592469009),(103,8560113501852780404871),(104,9150454348207424217236),(106,1135044007710490648),(109,463926291855745065),(110,70377267650592),(111,616563963442894801631710593177),(113,1135033563357323369),(115,1135033565236371561),(116,14905446628856175190060),(119,1135039062928728169),(128,9297983271398567780501),(132,8560113505701406646407),(133,6936696433977169444957),(134,76775645023141753532113065),(136,1135032461698211945),(138,1135039060915462249),(141,1135017068535423081),(146,9408825870374541697177),(148,77378373745318368619258009),(149,16912818280),(155,9408663730893022838937),(158,572019282465767486),(161,32039854985041848588976134),(163,30225802060230612926742534),(164,17614380569784210477798102580003512338),(165,9297866162413751025796),(169,243223518949580806),(170,328798509677617172),(173,6789163015433608175749),(175,454899300049502253),(176,9445854489603344892057),(190,21269676334469964804654777294580236294),(191,1153058407294771353),(222,14905446628856040955950),(233,16912678967),(236,1040435979876753577),(237,10773348923201055662084),(245,138553901777023),(246,138550545940501),(252,106115221610668),(256,463906499438460975),(270,1035923583082487942),(271,90713400713236),(274,102266259734690),(283,55530236583961),(288,91813382119477),(295,1319612968828518444),(297,76170296457923878064431240),(304,576512434249408529),(306,140204444623079),(307,77378373727307818400473245),(308,121504625573968),(310,6789163014883852361861),(314,224307486244932),(318,869298643609600157),(321,98532177124493992596668422),(322,16912711733),(323,1135013219775225909),(327,136904701305001),(333,633883637574105654933947916441),(348,2292090563389149884055163708162052),(349,633898145016036472503902929055),(355,1085473625552068770),(360,576512434249138193),(366,3689673104155207942164),(371,1148519072331563170),(372,722987208486467894123423760388),(391,869295895434592418),(415,633898145016018457555637633181),(458,224853819301909),(460,38552257027463477718431273704848826504),(475,1085469776657326242),(503,2039860),(606,1837526928123871308),(633,9150413815810844991636),(642,1148544913472086175),(643,69826572312649),(671,477432693026660356),(710,127558852591655),(757,136905171468519),(758,131404995559591),(763,9408924972660920205478),(787,1148550411634647238),(848,16710443045),(862,30226134187202777844858884),(921,55616823417928518548480145),(927,141303955308656),(936,213856219611140),(939,218254266122244),(942,222652312633348),(944,224851335888900),(974,292763115857453076),(984,1783483730447679532),(1016,222108194734179),(1018,1837537925454839866),(1024,70377267658784),(1030,138548264091780),(1064,8892371076208741654664),(1092,140200686051481),(1121,262461424171356899304313880582),(1131,3689673084911405285380),(1138,224307486367822),(1166,3837386693623106936873),(1176,32989040254996),(1229,6912983113),(1238,1482872),(1244,141295700869184),(1264,30240126828564),(1271,77380661164109754017243289),(1304,7969898750789071044753),(1312,32989040255012),(1313,262473514794756239832910438404),(1314,1040454),(1316,576511335207542801),(1317,34088551882790),(1322,571992890495377446),(1324,434205),(1331,6778749001),(1337,508946894765236249),(1349,237588),(1354,1148548761762848927),(1355,141303955833015),(1358,1148548761762881695),(1361,16912924697),(1374,109413756493959),(1405,6494006103054195196039),(1407,16912924830),(1409,138553767559237),(1414,1135039062794510441),(1416,1135032463845695593),(1423,7121289990348714803263),(1470,22542136057861),(1499,138551351058553),(1508,1085495069048758447),(1525,138554572800129),(1531,70375052943389),(1535,4722938491703528972326),(1536,7969822202789545279623),(1547,77380661164111953577377951),(1549,6789122481387425898629),(1557,8523358237),(1568,9445881516149314142367),(1569,6789163014883583885457),(1571,9187451432340278157460),(1576,67076786413621),(1579,8523669577),(1583,127005875314841),(1585,7969898764533436194951),(1597,30830486416546749686530052),(1599,828750302635163669),(1608,224853684822022),(1611,576512434718892049),(1619,70377267904574),(1633,1148554810352271591),(1637,1135008822264774680),(1642,138551888052305),(1648,16913473636),(1651,8590680096),(1660,454892702778335252),(1667,35737685082141),(1682,463904850171043881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x343a380550119 0x223c0108119125a 0x61c0d081971282 0x264c00388e30052) (w 0x2e0058044801b 0x4a41c88c7f1261 0x24b409088af035e 0xdac37289170016)) (q (w 0x2440778b0d11c6 0x264c003808d022a 0x2ea005c00d10da 0x332c08640218e42) (w 0x2c4a08021125a 0x17ec58680ef011a 0x265c0068993000e 0x8e01189928017))) (q (q (w 0xf3c06e840d1185 0x15a42b78ca7004e 0x17bc2a4879d0cee 0x204238805102a6) (w 0x18843728917148a 0x175c01188ff0222 0x162400385fb130a 0xcf44c989970e42)) (q (w 0x1ac0a584f28047 0x22bc1df81a704da 0x176444780bd194e 0xd7c3908a451856) (w 0x264c003860b11fe 0x8c4bc800d10da 0x176c2a74023932e 0xf2c0108bff12f2)))) (q (q (q (w 0x1c2fd8023125a 0x264c4cb87210b12 0x223c13388ae8043 0x245c4f080f90242) (w 0xdac12e86e50392 0x182c47f83110122 0x238c4bc80e301ce 0x3443680070bf6)) (q (w 0xdac22340239326 0xe8448b40278622 0x111c1c882c70006 0x42a014c8e30886) (w 0x1fa41638283029e 0xe440728395088a 0x29640018015111e 0x18840148367122e))) (q (q (w 0x2914028802711fe 0x22bc1df83d3035e 0x238c4c2812100fe 0x3443680070bf6) (w 0x175c4c987210b12 0xda011c92d0046 0x9e52c89170dca 0xa64718059111e)) (q (w 0x296444781b5067d 0xa408886e5122e 0x844a0802306b6 0x21b400388e30016) (w 0x2e4c98997001a 0x19dc3608b1f194d 0x11c40da827d0bde 0x245c52c8a45111e))))) (q (q (q (q (w 0x238c1ad86e51792 0x1c84006886d0bf6 0x2c3a38749132e 0x44447f860b12f2) (w 0x11a010c993000e 0x5a401d815100ea 0x13dc141856702de 0x32441c88c7b0fd2)) (q (w 0x5400180e501f6 0x4443a38985122e 0x1fc1e986210236 0x1c2fd860b12f2) (w 0x1d2409088af035e 0x474006886d0016 0x844968a4500a2 0x265c2c4872111fe))) (q (q (w 0x1c08886e51326 0x3dc35e40039326 0x15c4545854500e2 0x4740288003111e) (w 0x185c010892d148a 0x1c8400388ff0c42 0x2bfa001c993132e 0x1d244c98007004e)) (q (w 0x2a2a00ac0030016 0xc00a80d101ca 0x34436800b0e92 0xe640734015911e) (w 0x83c109801915fe 0x41c043880d04b6 0x6d40ad84f301fe 0xc188836b002a)))) (q (q (q (w 0x238c00587490e8e 0x21b44c980070bf6 0x87c12e4003801a 0x3fc0838087122e) (w 0x2a2c447400b81ca 0x1c2fd800b002b 0x394006886d1326 0x186c16e400b925a)) (q (w 0x264c003898f0c1e 0xe5c1274019863e 0xc420f83c705d2 0x152c0d180cd0b92) (w 0x2edc424837913c2 0xc4418983b71282 0x238c4c2831f0032 0xb4c1108993000e))) (q (q (w 0x245c08380148033 0x21b4496800b0032 0xb9a005c0e5001a 0x203406781090526) (w 0xc1c09b401591c6 0xfc62f825d01de 0x17ec4718087002a 0x5407f8284802b)) (q (w 0x1c0058101122e 0xc006886d1326 0xba404b87988017 0xc7c09185c90062) (w 0x250448b89e10a96 0x2c1b58ccb06d2 0x21b44c9800701ca 0x51a005c221001a)))))) (q (q (q (q (q (w 0x27842a585c9091a 0x34a00ac31f000e 0x22c00280c709ce 0x68c0238849013e) (w 0x494007841f0b3a 0x76c1df827f0502 0x2edc4a0822102fa 0x22bc0d38917063e)) (q (w 0x17da002c7510f32 0x2c3407380e90482 0x17ec4c285c102be 0xcc4002400f863e) (w 0x16344bc4005922e 0x6f407482011496 0x3c0028a41072e 0x11c400a80fb0eba))) (q (q (w 0x17ec4c2854f023a 0x48c0058003000e 0x264c683888f0242 0x245c18f836b1282) (w 0x34665886d06d2 0x314410087f0801f 0x1fd43d8854508b6 0x1d5c3ae88e5097a)) (q (w 0x3ec6488393072e 0x26144f08a4101d6 0x142a44015863e 0x2c4c2876111ca) (w 0xc7c683888f0242 0x3c2c38581002a 0x25041b489170246 0x34665886d06d6)))) (q (q (q (w 0x164c980030e02 0x9d200cc0fb0135 0x47400287610b92 0x161c2c080150032) (w 0x250448b8123001e 0x26141b58ccb06d2 0x344368993000e 0x52002c0030e02)) (q (w 0x7240ef89170246 0x2a7411283b704ba 0x17ec471857f0b02 0x1a3c09088af0e02) (w 0x1407388510006 0x344368b110122 0x3e4c98007161a 0x21b45fb801d111d))) (q (q (w 0x2edc002800b001a 0x25044c98121115e 0x50c2698a42802b 0x2a2c2a28a4901ee) (w 0x69c424888f0ae2 0x21b409184f31886 0x22bc002800b001a 0x2edc08e85810242)) (q (w 0x3c2e089851326 0x3e4a080150b0e 0x317c071801f01dd 0x317c07340158bf6) (w 0x5609b801503c6 0x1c471800f125a 0xc006886d1326 0x238c00a400f800a))))) (q (q (q (q (w 0x540688afe802b 0x1c0058005001e 0xc006886d1326 0x141454a805e800b) (w 0x153c2bf858b115e 0x25e4347862708e2 0x23fc04681110c16 0x1c2fd8003000a)) (q (w 0x1636e80039326 0x144b686130071 0x3382003c8ff0006 0x1c4bc800b8c06) (w 0x235a003c8ff0006 0x684087811716fa 0xc00588fe801b 0x3e002896c8017))) (q (q (w 0x339c2b780dd005d 0x16244c281a10b6e 0xb438540158e52 0x21b400cc5eb0cee) (w 0x25e42c48003002a 0x64001401d8e52 0x7200cc7290b12 0x2c00389970bf6)) (q (w 0x24b447f800f0c32 0x25b4309898e8017 0x338200ec6dd0132 0x184c670401f8c32) (w 0x257c00e804e8043 0x24b40058941003e 0x74a005c8ff0006 0x18644af800b0132)))) (q (q (q (w 0x212200ec00311fe 0x33e40728a3100fa 0x154436f8917063e 0x464090886d115e) (w 0x257c00e89410e52 0x265c47f80030c32 0xc670800b000e 0x23fc0018021131e)) (q (w 0x16cc28388e4800f 0x2c0c294854b1922 0x1c942c4898512be 0x291423880528017) (w 0x154431a87010d46 0x25e400180050016 0x2e48b81d30246 0x7647f86a10005))) (q (q (w 0x25044dc836f182d 0x1b9c4c283910192 0x223c0d38a41132e 0xc7c19b80f901f6) (w 0x7408e8aff001e 0xcf447f811910da 0x2e48b800b0006 0x3ac11682b90455)) (q (w 0x1c4f080f501f6 0x2c09188ff03fa 0xdbc4f7401f922e 0xb4c17789411372) (w 0x21b44cb8aff0456 0x1b9c00f811918ae 0x7f419e80070006 0x2e00e800b11fe))))))) (q (q (q (q (q (q (w 0x7e3a2836f0575 0x7c4a0839701d1 0x290447189850722 0x3ec447875d034e) (w 0x21b419b801f81f2 0xc692811915fe 0x23fc005898f067a 0x7448b831f0246)) (q (w 0x1624039401d823a 0x30a010c0030afe 0x7d401080030c5e 0x7c1a2402192f2) (w 0x8457f8337063e 0x48c001833d023a 0x7408c886d063e 0x1a8448b800b131e))) (q (q (w 0x1b9c4d688ff0006 0x14a42d9400b8006 0x6e00d8002803b 0x24b200fcc2b111d) (w 0xa010c00b1112 0x21b4005892d002e 0xfbc00140178042 0x5e00b89408043)) (q (w 0x2c496804b0005 0x159c00e895e8047 0x3fc623816f0aa2 0x2741d88afb101a) (w 0xc2452c888f1836 0xc1ae81f9069e 0x1c942c4800b125a 0x24a00ec98f132e)))) (q (q (q (w 0x3fc62381390aa2 0x9a40b740118022 0x4e4019830f0762 0xc1ae88e3020a) (w 0x2032013c7250b12 0x325c45740118022 0x25e410c834907d6 0xc1ae895f18ae)) (q (w 0x1c942c4800b125a 0x154463140298a5e 0x24b4001835d0052 0x9c00840298016) (w 0x2c496800306ba 0xa414288490a5e 0x263c4cb801d1092 0x8c4368021050e))) (q (q (w 0x299a008c941002e 0x1bc4af888f0ae2 0x1b744b688e30132 0xc005892d0022) (w 0x24b44a0804f1282 0x1c52008c0030016 0x166c38b401787fe 0x17b404a821c803b)) (q (w 0x14dc2a5844f06a2 0x5c34b801d008e 0x1ce41ff8c411986 0x37429f40178c86) (w 0x265c05f85b700f2 0x68408988af002e 0x24b44c2886d03da 0x4401083290016))))) (q (q (q (q (w 0x300200ec00311fe 0x87455e80570082 0xd8c54b834f058a 0x64011c5510dba) (w 0x741b1807b0e7e 0x44351800b125a 0x5a00cc0030c86 0x22bc4cb80c503da)) (q (w 0x642bf858b0b12 0x1024001800b125a 0x5e00880210652 0x4e40318089069d) (w 0x39407c888f0366 0x2c0c130854b1092 0x1ca41b1895f12da 0x24b40108017000a))) (q (q (w 0x4400188ff0016 0x36c4b640198b12 0x265c13286dd12f2 0x8400188ff0032) (w 0x338200cc01712be 0xc00c886d046e 0x5e00b895f0042 0x261400cc4550181)) (q (w 0x7647f896d000e 0x214330804319f1 0x524030402783a2 0x214330802701d6) (w 0xbbc48e845f03a2 0x257c31a8979004f 0xc4c2896d003a 0x4400b898f000e)))) (q (q (q (w 0x314457401d91fe 0x2c496857f0b16 0x21b44cd80110812 0x25e44af847514e6) (w 0xc00e86290c7e 0xfbc00b898f11fe 0x18fc0f540298006 0xa4010801d0c52)) (q (w 0x9c4b6401d8006 0x263c0038985000a 0x4436f891711fe 0x21b2002c003002e) (w 0x560028011002a 0x257c00a836302c1 0x74005892d0006 0x4420487010e96))) (q (q (w 0x19dc09e4015802e 0x552014c5eb005a 0x54014886d03da 0x162436f800512f2) (w 0x263c005892d0006 0x7400888ff002e 0x261400c8ce0800b 0x245c00188ff000e)) (q (w 0x266c4bc40158036 0x154401186ea8033 0x2c496800306c6 0x6e00a895f003a) (w 0x21b40f680270019 0x1c4c289790036 0xca400a8017131e 0x1e47f80110042)))))) (q (q (q (q (q (w 0x263c2c385210151 0x1d82006c011002e 0x339c01e84bd021e 0x2614033806d001a) (w 0x5c5f588ff131e 0x29400881a10812 0x36008802101ea 0x1bac2f5870f0699)) (q (w 0x3443683630aa2 0x265c00a895f000e 0x2c496801d000a 0x1e09580058006) (w 0x2e4af861119c1 0x26e2006c86d02fe 0xc37384091002 0x2c00140118e3a))) (q (q (w 0x764129400b800e 0x17f44bc85eb0e1e 0x2442a886dd12da 0x223c008874b0016) (w 0x88406a886d14b2 0x1c00685fb0d46 0xa12006c003000a 0x21244af805d0366)) (q (w 0x21b4006852f0a52 0x7a006c003000a 0x21b409c801181fe 0xc002822101aa) (w 0x97401f8138802b 0x22c11080d50626 0x144c7864510da 0x295449640178006)))) (q (q (q (w 0x5400b880d041e 0x14045802503ea 0x263c3a2894110da 0x56001800d0e7e) (w 0x16e200bc58905a1 0x14001805d19aa 0x1c7439f8589002a 0x56006800310da)) (q (w 0xc00280090031 0x1234522400992be 0x534065401b8a8a 0x1b7406f8213101a) (w 0x266c57f897902b6 0x1c00d8571111e 0x191437585890012 0x35400a807b12be))) (q (q (w 0x263c00180050442 0x4a004c86d001a 0x764b689790c02 0x244cb86dd04ca) (w 0x261400a807b12be 0x1411080d510da 0x26006898f0006 0x1b74132801d12bd)) (q (w 0x3544368985011e 0x263c00180050442 0x1ca400b4015801a 0x6d40d989411092) (w 0x257c00d8571111e 0x2bfc055880c802f 0x30ac44781a7020a 0x354436813f0022))))) (q (q (q (q (w 0x250400180050442 0x5c04880990aa2 0x2400a8997000e 0x14001800d131e) (w 0x61c02e400790da 0x3602681288013 0x21b4004800b131d 0x2032005c003000a)) (q (w 0x22bc399821304da 0xc11080d50326 0x68c424886d000a 0x6452c888f000e) (w 0x21b4004895f0b12 0x4600380050006 0x9944b6860112f1 0x9400889970dba))) (q (q (w 0x261400981a31092 0x14436800912be 0x26003800b0006 0x1940c880251091) (w 0xc44006829b115e 0x2c00489410e8a 0x88406a886d11c6 0x1c0c38003000a)) (q (w 0x25e2003ca59111e 0x4642fe892d051e 0x26144c7800f0026 0x2600380050006) (w 0x2e02d826512f1 0x2c147807700d1 0x26140098119125a 0x2400380050006)))) (q (w 0x2a8c00380030096 0x400183ef000e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  intro h11 h28 h33 h42 h43 h44 h48 h58 h59 h62 h112 h122 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u105 := (R u122 (R u121 Z2933 121) 122)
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
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R u1 Z3 1),(R u1 Z3 1)⟩,Z954,Z1599,Z2650⟩,⟨⟨Z177,Z3949,Z177,Z177⟩,(R u21 Z1077 21),Z1797,Z2815⟩,⟨⟨Z488,Z4033,Z488,Z488⟩,Z1217,(R u37 Z1970 37),Z3211⟩,⟨⟨(R Z773 u75 75),Z4156,(R Z773 u75 75),(R Z773 u75 75)⟩,(R u21 Z1458 21),(R u48 (R u43 Z2383 43) 48),Z3427⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3870,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z989,Z1634,Z2667⟩,⟨⟨Z290,Z3969,Z290,Z290⟩,(R u85 Z1111 85),Z1853,Z2856⟩,⟨⟨(R u43 (R u11 Z531 11) 43),Z4057,(R u43 (R u11 Z531 11) 43),(R u43 (R u11 Z531 11) 43)⟩,(R u57 Z1242 57),(R u48 Z2019 48),(R u48 Z3270 48)⟩,⟨(R u48 Z796 48),Z1527,(R (R Z2430 u107 107) u112 112),Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3912,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1025,Z1654,Z2689⟩,⟨⟨Z363,Z3988,Z363,Z363⟩,(R u85 Z1158 85),(R u101 Z1890 101),Z2894⟩,⟨⟨(R Z616 u75 75),(R Z4077 u62 62),(R Z616 u75 75),(R Z616 u75 75)⟩,(R u11 Z1355 11),(R Z2059 u112 112),Z3303⟩,⟨(R u21 (R u1 Z847 1) 21),Z1554,Z2541,Z3560⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3932,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u21 Z1045 21),(R Z1735 u33 33),Z2766⟩,⟨⟨(R u65 Z437 65),(R Z4013 u62 62),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1193,(R u37 Z1914 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z705,Z4113,Z705,Z705⟩,Z1429,(R u101 Z2304 101),Z3327⟩,⟨Z921,Z1579,Z2613,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3800,(R u1 Z10 1),(R u1 Z10 1)⟩,Z967,Z1606,Z2655⟩,⟨⟨Z182,Z3956,Z182,Z182⟩,(R u21 Z1082 21),Z1818,Z2829⟩,⟨⟨Z499,Z4038,Z499,Z499⟩,Z1222,(R u101 Z1985 101),(R (R Z3234 u59 59) u191 191)⟩,⟨⟨Z779,Z4160,Z779,Z779⟩,(R Z1470 u157 157),(R u48 (R u43 Z2388 43) 48),Z3443⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3896,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1010 u28 28) u148 148),Z1641,Z2675⟩,⟨⟨(R Z323 u5 5),Z3976,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1130 21),Z1865,Z2875⟩,⟨⟨(R u11 Z566 11),Z4061,(R u11 Z566 11),(R u11 Z566 11)⟩,Z1288,(R u48 Z2028 48),(R u48 Z3274 48)⟩,⟨Z805,Z1536,(R u48 Z2438 48),Z3505⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3916 u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1030,Z1658,Z2693⟩,⟨⟨(R Z378 u136 136),Z4001,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u85 Z1168 85),(R u101 Z1896 101),Z2907⟩,⟨⟨(R Z640 u5 5),Z4094,(R Z640 u5 5),(R Z640 u5 5)⟩,(R (R Z1388 u75 75) u89 89),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),(R Z3313 u112 112)⟩,⟨Z883,Z1559,Z2557,Z3602⟩⟩,⟨⟨⟨Z150,Z3936,Z150,Z150⟩,(R u21 Z1053 21),Z1757,Z2791⟩,⟨⟨(R u42 Z466 42),Z4017,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1197,(R u101 Z1934 101),(R u122 Z3091 122)⟩,⟨⟨Z720,Z4144,Z720,Z720⟩,Z1434,(R u48 (R u42 Z2330 42) 48),Z3357⟩,⟨Z926,Z1584,(R (R Z2619 u59 59) u179 179),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,Z971,Z1614,Z2659⟩,⟨⟨Z187,Z3960,Z187,Z187⟩,(R Z1102 u150 150),Z1825,Z2838⟩,⟨⟨(R u11 Z517 11),Z4045,(R u11 Z517 11),(R u11 Z517 11)⟩,Z1226,(R u101 Z1997 101),Z3247⟩,⟨⟨(R u48 Z786 48),Z4164,(R u48 Z786 48),(R u48 Z786 48)⟩,Z1500,(R u43 Z2394 43),Z3469⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3900,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1015 u28 28) u148 148),Z1645,Z2679⟩,⟨⟨Z335,Z3980,Z335,Z335⟩,(R u21 Z1140 21),Z1869,(R Z2884 u184 184)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4066,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1305,Z2034,(R u48 Z3284 48)⟩,⟨Z811,Z1540,(R u48 Z2451 48),Z3521⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3920,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,Z1035,(R u42 Z1723 42),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z400,Z4005,Z400,Z400⟩,Z1180,Z1905,Z2911⟩,⟨⟨Z648,Z4102,Z648,Z648⟩,(R (R (R Z1393 u75 75) u89 89) u123 123),Z2269,Z3317⟩,⟨Z898,Z1563,(R (R Z2565 u58 58) u178 178),Z3608⟩⟩,⟨⟨⟨Z157,Z3940,Z157,Z157⟩,(R u85 Z1061 85),Z1765,Z2795⟩,⟨⟨Z473,Z4022,Z473,Z473⟩,Z1201,(R u101 Z1939 101),(R u57 Z3124 57)⟩,⟨⟨Z724,Z4148,Z724,Z724⟩,Z1440,(R u48 (R u42 Z2342 42) 48),Z3384⟩,⟨Z933,Z1588,(R (R Z2642 u113 113) u123 123),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,Z982,(R (R Z1629 u28 28) u160 160),Z2663⟩,⟨⟨(R Z269 u5 5),Z3964,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u85 Z1107 85),(R (R Z1843 u44 44) u164 164),Z2849⟩,⟨⟨(R u43 (R u11 Z522 11) 43),Z4049,(R u43 (R u11 Z522 11) 43),(R u43 (R u11 Z522 11) 43)⟩,Z1230,Z2009,(R Z3261 u125 125)⟩,⟨(R u48 Z792 48),Z1512,(R u43 Z2401 43),Z3488⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3905,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1021,Z1650,Z2683⟩,⟨⟨(R Z349 u69 69),Z3984,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1145 21),(R u37 Z1880 37),Z2889⟩,⟨⟨(R Z612 u75 75),Z4073,(R Z612 u75 75),(R Z612 u75 75)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2050,Z3295⟩,⟨Z820,Z1545,(R (R u48 (R Z2460 u44 44) 48) u176 176),Z3546⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3924,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,Z1728,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z406,Z4009,Z406,Z406⟩,Z1189,(R u37 Z1910 37),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z671,Z4109,Z671,Z671⟩,Z1425,(R u37 Z2278 37),Z3322⟩,⟨Z903,Z1573,Z2600,Z3632⟩⟩,⟨⟨⟨Z163,Z3944,Z163,Z163⟩,(R u85 Z1068 85),Z1775,Z2811⟩,⟨⟨(R u42 Z478 42),Z4029,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1213,(R u37 Z1959 37),(R u122 Z3197 122)⟩,⟨⟨Z764,(R Z4152 u62 62),Z764,Z764⟩,Z1447,Z2375,Z3415⟩,⟨Z943,Z1595,(R (R Z2646 u113 113) u123 123),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R u1 Z5 1),(R u1 Z5 1)⟩,Z957,Z1600,Z2651⟩,⟨⟨Z178,Z3953,Z178,Z178⟩,(R u21 Z1078 21),Z1801,Z2823⟩,⟨⟨Z491,Z4034,Z491,Z491⟩,Z1219,(R u37 Z1971 37),Z3226⟩,⟨⟨(R Z775 u75 75),Z4157,(R Z775 u75 75),(R Z775 u75 75)⟩,(R u21 Z1462 21),(R u48 Z2385 48),Z3428⟩⟩,⟨⟨⟨Z35,Z3871,Z35,Z35⟩,Z990,Z1637,Z2672⟩,⟨⟨Z291,Z3973,Z291,Z291⟩,(R u85 Z1112 85),Z1855,Z2859⟩,⟨⟨(R u43 (R u11 Z532 11) 43),Z4058,(R u43 (R u11 Z532 11) 43),(R u43 (R u11 Z532 11) 43)⟩,(R u57 Z1245 57),(R u48 Z2022 48),Z3271⟩,⟨(R u48 Z797 48),Z1529,(R (R Z2431 u107 107) u112 112),Z3500⟩⟩,⟨⟨⟨Z87,Z3913,Z87,Z87⟩,Z1026,Z1655,Z2690⟩,⟨⟨Z370,Z3992,Z370,Z370⟩,(R u85 Z1159 85),(R u101 Z1892 101),Z2903⟩,⟨⟨Z617,Z4078,Z617,Z617⟩,(R u11 Z1358 11),(R u42 Z2135 42),Z3305⟩,⟨(R u21 (R u1 Z849 1) 21),Z1556,Z2547,Z3598⟩⟩,⟨⟨⟨Z141,Z3933,Z141,Z141⟩,(R u21 Z1046 21),Z1750,(R Z2777 u62 62)⟩,⟨⟨(R (R (R Z455 u75 75) u89 89) u105 105),(R Z4014 u62 62),(R (R (R Z455 u75 75) u89 89) u105 105),(R (R (R Z455 u75 75) u89 89) u105 105)⟩,Z1194,(R Z1931 u166 166),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z712,Z4141,Z712,Z712⟩,Z1430,(R u101 Z2317 101),Z3328⟩,⟨Z922,Z1580,(R (R Z2615 u59 59) u179 179),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3810,(R u1 Z15 1),(R u1 Z15 1)⟩,Z968,Z1608,Z2656⟩,⟨⟨Z184,Z3957,Z184,Z184⟩,(R u21 Z1083 21),Z1819,Z2830⟩,⟨⟨(R u11 Z513 11),Z4042,(R u11 Z513 11),(R u11 Z513 11)⟩,Z1223,(R u101 Z1987 101),(R (R Z3236 u59 59) u191 191)⟩,⟨⟨(R u48 Z781 48),Z4161,(R u48 Z781 48),(R u48 Z781 48)⟩,(R u85 Z1475 85),(R u48 (R u43 Z2389 43) 48),Z3445⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3897,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1011 u28 28) u148 148),Z1642,Z2676⟩,⟨⟨(R Z326 u5 5),Z3977,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1131 21),Z1866,(R Z2880 u184 184)⟩,⟨⟨(R u11 Z567 11),Z4062,(R u11 Z567 11),(R u11 Z567 11)⟩,Z1293,(R u48 Z2029 48),(R u48 Z3281 48)⟩,⟨Z806,Z1537,(R u48 Z2439 48),Z3506⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3917,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1032,(R u101 (R u65 Z1692 65) 101),Z2694⟩,⟨⟨(R Z379 u136 136),Z4002,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u85 Z1169 85),(R u101 Z1898 101),Z2908⟩,⟨⟨(R Z643 u5 5),Z4096,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1389 u89 89) u123 123),(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),(R Z3314 u112 112)⟩,⟨Z894,Z1560,Z2560,Z3603⟩⟩,⟨⟨⟨Z151,Z3937,Z151,Z151⟩,(R u21 Z1057 21),(R Z1759 u106 106),Z2792⟩,⟨⟨(R u42 Z469 42),Z4018,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1198,(R u101 Z1936 101),(R Z3103 u123 123)⟩,⟨⟨Z721,Z4145,Z721,Z721⟩,Z1437,(R u48 Z2333 48),Z3359⟩,⟨Z930,Z1585,Z2630,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R u65 Z22 65),(R u65 Z22 65)⟩,Z972,Z1620,Z2660⟩,⟨⟨Z190,Z3961,Z190,Z190⟩,(R u85 Z1103 85),Z1834,Z2839⟩,⟨⟨(R u43 (R u11 Z519 11) 43),Z4046,(R u43 (R u11 Z519 11) 43),(R u43 (R u11 Z519 11) 43)⟩,Z1227,(R u101 Z1998 101),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u48 Z787 48),(R Z4165 u62 62),(R u48 Z787 48),(R u48 Z787 48)⟩,Z1501,(R u43 Z2395 43),Z3470⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3901,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1016,Z1646,Z2680⟩,⟨⟨Z343,Z3981,Z343,Z343⟩,(R u21 Z1141 21),Z1870,(R Z2885 u184 184)⟩,⟨⟨Z605,Z4067,Z605,Z605⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2043,Z3291⟩,⟨Z814,Z1541,(R (R u48 (R Z2456 u44 44) 48) u176 176),Z3522⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3921,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1036,Z1724,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z401,Z4006,Z401,Z401⟩,Z1182,(R u37 Z1906 37),(R u57 Z2923 57)⟩,⟨⟨Z651,Z4106,Z651,Z651⟩,Z1421,(R (R (R Z2270 u106 106) u107 107) u112 112),Z3318⟩,⟨Z899,Z1566,(R (R Z2567 u58 58) u178 178),Z3609⟩⟩,⟨⟨⟨Z158,Z3941,Z158,Z158⟩,(R u85 Z1062 85),(R u43 Z1770 43),Z2802⟩,⟨⟨(R u42 Z474 42),Z4026,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1202,(R u101 Z1941 101),(R Z3129 u62 62)⟩,⟨⟨(R u11 Z730 11),Z4149,(R u11 Z730 11),(R u11 Z730 11)⟩,Z1442,(R u48 Z2344 48),Z3385⟩,⟨Z934,Z1589,(R Z2643 u113 113),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,Z983,(R Z1630 u160 160),Z2664⟩,⟨⟨Z284,Z3965,Z284,Z284⟩,(R u85 Z1108 85),(R (R Z1844 u44 44) u164 164),Z2850⟩,⟨⟨(R u43 (R u11 Z525 11) 43),Z4050,(R u43 (R u11 Z525 11) 43),(R u43 (R u11 Z525 11) 43)⟩,Z1231,Z2011,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u48 Z793 48),(R Z1524 u62 62),Z2424,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3906,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1022,Z1651,Z2685⟩,⟨⟨(R Z352 u69 69),Z3985,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1154 u151 151),(R u37 Z1885 37),Z2890⟩,⟨⟨(R Z613 u75 75),Z4074,(R Z613 u75 75),(R Z613 u75 75)⟩,(R Z1335 u89 89),Z2053,Z3297⟩,⟨Z830,Z1546,(R (R u48 (R Z2461 u44 44) 48) u176 176),Z3547⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3925,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1040,(R u42 Z1729 42),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4010,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,Z1190,(R u37 Z1911 37),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z683,Z4110,Z683,Z683⟩,Z1426,(R u37 Z2284 37),Z3323⟩,⟨Z906,Z1574,Z2604,Z3635⟩⟩,⟨⟨⟨Z165,Z3945,Z165,Z165⟩,(R u85 Z1073 85),(R u43 Z1782 43),Z2812⟩,⟨⟨(R u42 Z479 42),Z4030,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1214,(R u37 Z1960 37),(R u122 Z3201 122)⟩,⟨⟨Z765,Z4153,Z765,Z765⟩,(R u21 Z1449 21),(R (R Z2376 u106 106) u112 112),Z3420⟩,⟨Z944,Z1596,Z2647,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3774,(R u1 Z6 1),(R u1 Z6 1)⟩,Z959,Z1603,Z2652⟩,⟨⟨Z180,Z3954,Z180,Z180⟩,(R u21 Z1080 21),(R Z1813 u107 107),Z2824⟩,⟨⟨Z496,Z4035,Z496,Z496⟩,Z1220,(R u37 Z1972 37),(R (R Z3232 u59 59) u191 191)⟩,⟨⟨(R Z776 u75 75),(R Z4158 u62 62),(R Z776 u75 75),(R Z776 u75 75)⟩,(R u21 Z1464 21),(R u48 Z2386 48),Z3430⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3872,(R u1 Z37 1),(R u1 Z37 1)⟩,Z992,Z1639,Z2673⟩,⟨⟨Z293,Z3974,Z293,Z293⟩,Z1128,Z1861,Z2862⟩,⟨⟨(R u11 Z533 11),Z4059,(R u11 Z533 11),(R u11 Z533 11)⟩,(R u57 Z1248 57),Z2023,(R u48 Z3272 48)⟩,⟨Z798,Z1530,(R (R Z2433 u107 107) u112 112),Z3501⟩⟩,⟨⟨⟨Z88,Z3914,Z88,Z88⟩,Z1028,Z1656,Z2691⟩,⟨⟨Z372,Z3993,Z372,Z372⟩,(R u85 Z1166 85),(R u101 Z1894 101),Z2905⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z3308⟩,⟨(R u85 (R u65 Z862 65) 85),Z1557,Z2548,Z3599⟩⟩,⟨⟨⟨Z148,Z3934,Z148,Z148⟩,(R u21 Z1049 21),Z1751,(R Z2778 u62 62)⟩,⟨⟨Z459,Z4015,Z459,Z459⟩,Z1195,(R u101 Z1932 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z718,Z4142,Z718,Z718⟩,Z1431,(R (R Z2325 u105 105) u125 125),Z3351⟩,⟨Z924,Z1582,(R (R Z2616 u59 59) u179 179),Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3811,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z969,Z1609,Z2657⟩,⟨⟨Z185,Z3958,Z185,Z185⟩,(R u21 Z1084 21),Z1821,Z2832⟩,⟨⟨(R u11 Z515 11),Z4043,(R u11 Z515 11),(R u11 Z515 11)⟩,Z1224,(R u101 Z1988 101),(R (R Z3237 u59 59) u191 191)⟩,⟨⟨(R u48 Z784 48),Z4162,(R u48 Z784 48),(R u48 Z784 48)⟩,(R u85 Z1481 85),(R u48 Z2390 48),Z3446⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3898,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1013 u28 28) u148 148),Z1643,Z2677⟩,⟨⟨Z331,Z3978,Z331,Z331⟩,(R u21 Z1132 21),Z1867,(R Z2881 u184 184)⟩,⟨⟨(R u11 Z570 11),(R Z4063 u62 62),(R u11 Z570 11),(R u11 Z570 11)⟩,Z1294,Z2030,Z3282⟩,⟨Z808,Z1538,(R u48 Z2444 48),Z3517⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3918,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1033,(R u101 (R u65 Z1698 65) 101),Z2699⟩,⟨⟨Z395,Z4003,Z395,Z395⟩,(R u85 Z1170 85),(R u101 Z1901 101),Z2909⟩,⟨⟨Z645,Z4098,Z645,Z645⟩,(R (R (R Z1390 u75 75) u89 89) u123 123),(R u43 (R u11 Z2188 11) 43),(R Z3315 u112 112)⟩,⟨Z896,Z1561,(R (R Z2562 u58 58) u178 178),Z3604⟩⟩,⟨⟨⟨Z155,(R Z3938 u62 62),Z155,Z155⟩,(R u21 (R Z1059 u5 5) 21),(R Z1762 u106 106),Z2793⟩,⟨⟨Z471,Z4019,Z471,Z471⟩,Z1199,(R u101 Z1937 101),(R u57 Z3117 57)⟩,⟨⟨Z722,(R Z4146 u62 62),Z722,Z722⟩,Z1438,(R u42 Z2336 42),Z3372⟩,⟨Z931,Z1586,Z2639,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,Z979,Z1621,Z2661⟩,⟨⟨Z261,Z3962,Z261,Z261⟩,(R u85 Z1104 85),(R (R Z1839 u44 44) u164 164),Z2840⟩,⟨⟨(R u11 Z520 11),Z4047,(R u11 Z520 11),(R u11 Z520 11)⟩,Z1228,(R u101 Z1999 101),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z788,Z4166,Z788,Z788⟩,Z1503,(R u43 Z2399 43),Z3471⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3902,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1019,Z1647,Z2681⟩,⟨⟨Z344,Z3982,Z344,Z344⟩,(R u21 Z1142 21),(R u37 Z1873 37),Z2886⟩,⟨⟨Z607,Z4071,Z607,Z607⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2044,Z3292⟩,⟨Z815,Z1542,(R (R u48 (R Z2457 u44 44) 48) u176 176),Z3524⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3922,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1037,(R u42 Z1726 42),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z404,Z4007,Z404,Z404⟩,Z1187,(R u37 Z1907 37),(R u57 Z2925 57)⟩,⟨⟨Z654,Z4107,Z654,Z654⟩,Z1422,(R (R (R Z2272 u106 106) u107 107) u112 112),Z3319⟩,⟨Z900,Z1569,(R Z2590 u113 113),Z3612⟩⟩,⟨⟨⟨Z160,Z3942,Z160,Z160⟩,(R u85 Z1064 85),(R u43 Z1773 43),Z2804⟩,⟨⟨(R u42 Z475 42),Z4027,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1205,Z1957,(R u122 Z3195 122)⟩,⟨⟨(R u11 Z736 11),Z4150,(R u11 Z736 11),(R u11 Z736 11)⟩,Z1444,(R u42 Z2347 42),Z3388⟩,⟨Z936,Z1591,(R (R Z2644 u113 113) u123 123),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,Z985,(R (R Z1631 u28 28) u160 160),Z2665⟩,⟨⟨Z287,Z3966,Z287,Z287⟩,(R u85 Z1109 85),Z1846,Z2852⟩,⟨⟨(R u43 (R u11 Z528 11) 43),Z4052,(R u43 (R u11 Z528 11) 43),(R u43 (R u11 Z528 11) 43)⟩,Z1232,(R u48 Z2016 48),Z3264⟩,⟨Z794,(R Z1525 u62 62),Z2428,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3910,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1023,Z1652,Z2686⟩,⟨⟨Z353,Z3986,Z353,Z353⟩,(R u85 Z1156 85),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2892⟩,⟨⟨(R Z614 u75 75),Z4075,(R Z614 u75 75),(R Z614 u75 75)⟩,Z1341,Z2056,Z3299⟩,⟨(R u21 (R u1 Z836 1) 21),Z1548,(R u57 Z2490 57),Z3557⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3927,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1041,(R u42 Z1730 42),Z2753⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z4011,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,Z1191,(R u37 Z1912 37),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R Z695 u142 142),Z4111,(R Z695 u142 142),(R Z695 u142 142)⟩,Z1427,(R u37 Z2285 37),Z3325⟩,⟨Z908,Z1575,Z2606,Z3637⟩⟩,⟨⟨⟨Z175,Z3946,Z175,Z175⟩,(R u85 (R Z1075 u69 69) 85),(R u43 Z1785 43),Z2813⟩,⟨⟨Z480,Z4031,Z480,Z480⟩,Z1215,(R u37 Z1961 37),(R u122 Z3202 122)⟩,⟨⟨(R Z771 u75 75),Z4154,(R Z771 u75 75),(R Z771 u75 75)⟩,(R u21 Z1452 21),(R (R Z2377 u106 106) u112 112),Z3424⟩,⟨Z945,Z1597,Z2648,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R u1 Z9 1),(R u1 Z9 1)⟩,Z962,Z1605,Z2654⟩,⟨⟨Z181,Z3955,Z181,Z181⟩,(R u21 Z1081 21),(R Z1817 u107 107),Z2827⟩,⟨⟨Z497,Z4037,Z497,Z497⟩,Z1221,(R Z1983 u167 167),(R (R Z3233 u59 59) u191 191)⟩,⟨⟨Z777,(R Z4159 u62 62),Z777,Z777⟩,(R u21 Z1467 21),(R u48 (R u43 Z2387 43) 48),Z3441⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3895,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1001,Z1640,Z2674⟩,⟨⟨(R Z296 u69 69),Z3975,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1129,Z1864,Z2863⟩,⟨⟨Z565,Z4060,Z565,Z565⟩,Z1256,(R u48 Z2025 48),Z3273⟩,⟨Z804,Z1532,(R u48 Z2437 48),Z3503⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3915,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,Z1029,Z1657,Z2692⟩,⟨⟨(R Z376 u136 136),Z3994,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1167 85),(R u101 Z1895 101),Z2906⟩,⟨⟨Z622,Z4090,Z622,Z622⟩,Z1372,(R (R (R u42 (R Z2139 u41 41) 42) u44 44) u170 170),(R Z3311 u112 112)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1558,Z2551,Z3601⟩⟩,⟨⟨⟨Z149,Z3935,Z149,Z149⟩,(R u21 Z1050 21),Z1754,Z2790⟩,⟨⟨(R u42 Z463 42),Z4016,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1196,(R u101 Z1933 101),Z3052⟩,⟨⟨Z719,Z4143,Z719,Z719⟩,Z1432,Z2329,Z3352⟩,⟨Z925,Z1583,(R (R Z2618 u59 59) u179 179),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R u65 Z19 65),(R u65 Z19 65)⟩,Z970,Z1610,Z2658⟩,⟨⟨Z186,(R Z3959 u62 62),Z186,Z186⟩,(R u21 Z1085 21),Z1822,Z2837⟩,⟨⟨(R u43 (R u11 Z516 11) 43),Z4044,(R u43 (R u11 Z516 11) 43),(R u43 (R u11 Z516 11) 43)⟩,Z1225,(R u101 Z1996 101),Z3246⟩,⟨⟨Z785,(R Z4163 u62 62),Z785,Z785⟩,(R (R Z1496 u89 89) u125 125),(R u48 Z2392 48),Z3449⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3899,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1014 u28 28) u148 148),Z1644,Z2678⟩,⟨⟨Z334,(R Z3979 u62 62),Z334,Z334⟩,(R u21 Z1133 21),Z1868,(R Z2882 u184 184)⟩,⟨⟨Z576,Z4064,Z576,Z576⟩,Z1296,(R u48 Z2031 48),(R u48 Z3283 48)⟩,⟨Z809,Z1539,(R u48 Z2450 48),Z3519⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3919,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z1034,Z1712,Z2700⟩,⟨⟨Z399,Z4004,Z399,Z399⟩,(R u85 Z1171 85),(R u101 (R Z1904 u69 69) 101),Z2910⟩,⟨⟨Z647,(R Z4100 u62 62),Z647,Z647⟩,(R (R (R Z1391 u75 75) u89 89) u123 123),(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),(R Z3316 u112 112)⟩,⟨Z897,Z1562,(R (R Z2563 u58 58) u178 178),Z3606⟩⟩,⟨⟨⟨Z156,Z3939,Z156,Z156⟩,(R u85 Z1060 85),(R Z1763 u106 106),Z2794⟩,⟨⟨(R u42 Z472 42),Z4021,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1200,(R u101 Z1938 101),(R u57 Z3118 57)⟩,⟨⟨Z723,Z4147,Z723,Z723⟩,Z1439,(R u48 (R u42 Z2340 42) 48),Z3375⟩,⟨Z932,Z1587,(R (R Z2641 u113 113) u123 123),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,Z980,(R (R Z1628 u28 28) u160 160),Z2662⟩,⟨⟨(R Z268 u5 5),Z3963,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u85 Z1106 85),(R (R Z1842 u44 44) u164 164),Z2841⟩,⟨⟨(R u43 (R u11 Z521 11) 43),(R Z4048 u62 62),(R u43 (R u11 Z521 11) 43),(R u43 (R u11 Z521 11) 43)⟩,Z1229,(R u101 Z2000 101),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u48 Z790 48),(R Z4167 u62 62),(R u48 Z790 48),(R u48 Z790 48)⟩,Z1511,(R u43 Z2400 43),Z3473⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3903,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1020,Z1649,Z2682⟩,⟨⟨Z346,Z3983,Z346,Z346⟩,(R u21 Z1144 21),(R u37 Z1879 37),Z2888⟩,⟨⟨Z611,Z4072,Z611,Z611⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2049,Z3294⟩,⟨Z817,Z1543,(R (R u48 (R Z2458 u44 44) 48) u176 176),Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3923,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R u42 Z1727 42),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z405,Z4008,Z405,Z405⟩,Z1188,(R u37 Z1908 37),(R u57 Z2927 57)⟩,⟨⟨(R Z669 u69 69),Z4108,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1423,Z2276,Z3321⟩,⟨Z901,Z1571,Z2594,Z3613⟩⟩,⟨⟨⟨Z161,Z3943,Z161,Z161⟩,(R u85 Z1065 85),(R u43 Z1774 43),Z2806⟩,⟨⟨(R u42 Z477 42),Z4028,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1206,Z1958,(R u122 Z3196 122)⟩,⟨⟨(R Z748 u143 143),Z4151,(R Z748 u143 143),(R Z748 u143 143)⟩,Z1446,Z2365,Z3412⟩,⟨Z941,Z1592,(R Z2645 u123 123),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,Z988,(R (R Z1632 u28 28) u160 160),Z2666⟩,⟨⟨Z288,Z3968,Z288,Z288⟩,(R u85 Z1110 85),Z1849,Z2855⟩,⟨⟨(R u43 (R u11 Z530 11) 43),Z4053,(R u43 (R u11 Z530 11) 43),(R u43 (R u11 Z530 11) 43)⟩,(R u57 Z1239 57),Z2017,Z3269⟩,⟨(R u48 Z795 48),(R Z1526 u62 62),(R (R Z2429 u107 107) u112 112),Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3911,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1024,Z1653,Z2687⟩,⟨⟨Z360,Z3987,Z360,Z360⟩,(R u85 Z1157 85),(R u101 Z1889 101),Z2893⟩,⟨⟨(R Z615 u75 75),Z4076,(R Z615 u75 75),(R Z615 u75 75)⟩,(R u11 Z1353 11),(R Z2058 u112 112),Z3301⟩,⟨(R u21 (R u1 Z842 1) 21),Z1553,(R Z2511 u33 33),Z3559⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3928,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1044 21),(R u42 Z1732 42),Z2765⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z4012,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,Z1192,(R u37 Z1913 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z702,(R Z4112 u62 62),Z702,Z702⟩,Z1428,(R (R Z2299 u41 41) u173 173),Z3326⟩,⟨Z920,Z1577,Z2610,Z3639⟩⟩,⟨⟨⟨Z176,Z3948,Z176,Z176⟩,Z1076,(R Z1788 u33 33),Z2814⟩,⟨⟨Z486,(R Z4032 u62 62),Z486,Z486⟩,Z1216,(R u37 Z1969 37),(R Z3208 u125 125)⟩,⟨⟨(R Z772 u75 75),Z4155,(R Z772 u75 75),(R Z772 u75 75)⟩,(R u21 Z1456 21),Z2382,Z3425⟩,⟨Z946,Z1598,Z2649,Z3756⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
