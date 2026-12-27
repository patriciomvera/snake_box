import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 57349) (lf 57349)) (lf 3557072901) (lf 110514274869385) (lf 9003056068993060733092)) (node (node (lf 110510650499205) (lf 13087506460) (lf 110510650499205) (lf 110510650499205)) (lf 11879686309) (lf 13893165199) (lf 110016382146554406048989228)) (node (node (lf 10182836931262867980292) (lf 15033172020) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4161060886) (lf 1098999269653364932) (lf 2023651)) (node (node (lf 3394471143134332141588) (lf 15033262176) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 1613893) (lf 123709890928797) (lf 3318163))) (node (node (node (lf 1089541) (lf 3211615) (lf 1089541) (lf 1089541)) (lf 6912532487) (lf 745551) (lf 9076870068535266164902)) (node (node (lf 87420906365063) (lf 13087522846) (lf 87420906365063) (lf 87420906365063)) (lf 7449468967) (lf 101553901350691461298487368) (lf 62129856897103)) (node (node (lf 47830836371463) (lf 15033983072) (lf 47830836371463) (lf 47830836371463)) (lf 33539064504349) (lf 135254360342726) (lf 8255135803)) (node (node (lf 52229017165847) (lf 15436021862) (lf 52229017165847) (lf 52229017165847)) (lf 117111478853765) (lf 53332690001999) (lf 3277079))) (node (node (node (lf 11074183301) (lf 3260783) (lf 11074183301) (lf 11074183301)) (lf 57177826181156) (lf 6241755205) (lf 66527500738633)) (node (node (lf 114910844559501) (lf 1597475) (lf 114910844559501) (lf 114910844559501)) (lf 3288719377) (lf 132506252353737) (lf 9372022478413690945710)) (node (node (lf 1237129) (lf 116561655005256) (lf 1237129) (lf 1237129)) (lf 1135011022429847708) (lf 14832853147) (lf 68726725247036)) (node (node (lf 1297089471455674396) (lf 17047715964) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 56629748359175) (lf 53332488618016) (lf 3309861))) (node (node (node (lf 11208417415) (lf 109960827043856) (lf 11208417415) (lf 11208417415)) (lf 1433763) (lf 15906480269) (lf 893035)) (node (node (lf 3025491222364862709779) (lf 1925155) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 483379) (lf 14430150867) (lf 9445818464107209818288)) (node (node (lf 981886983952629915) (lf 15772319828) (lf 981886983952629915) (lf 981886983952629915)) (lf 17248542881) (lf 68725987057693) (lf 141304359002337)) (node (lf 1319057) (lf 7896134315035445444742) (lf 59930162520101) (lf 3326269)))) (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (lf 55528894275589) (lf 114912455598217) (lf 61029808365639)) (node (node (lf 9887797121270329483268) (lf 123155772080156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11611185293) (lf 53331750412361) (lf 132507057823949)) (node (node (lf 14295408787) (lf 1925172) (lf 14295408787) (lf 14295408787)) (lf 8254890043) (lf 9003002017000365523092) (lf 2056403)) (node (node (lf 121506572230805) (lf 138553498501216) (lf 121506572230805) (lf 121506572230805)) (lf 55531042054213) (lf 139103053717709) (lf 3211529))) (node (node (node (lf 1409392645) (lf 3342687) (lf 1409392645) (lf 1409392645)) (lf 95668720124038) (lf 1679555) (lf 66527500755045)) (node (node (lf 96217938911367) (lf 123155906297886) (lf 96217938911367) (lf 96217938911367)) (lf 11879702695) (lf 123709085573321) (lf 140203907735783)) (node (node (lf 10671546515) (lf 15436636262) (lf 10671546515) (lf 10671546515)) (lf 68723570810925) (lf 135254360244374) (lf 16980598971)) (node (node (lf 88521357582479) (lf 16108052592) (lf 88521357582479) (lf 88521357582479)) (lf 125907840311429) (lf 52232641437727) (lf 3244315))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (lf 385069) (lf 6241755149) (lf 8121098345)) (node (node (lf 7674638247921714299016) (lf 13423108168) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7583703085) (lf 8855446076609906966728) (lf 508967238281003088)) (node (node (lf 32437539397651) (lf 126457259802696) (lf 32437539397651) (lf 32437539397651)) (lf 1432179320012783646) (lf 1810525) (lf 9445872513900345131196)) (node (lf 10805829789) (lf 98530627489893313900199942) (lf 123709823778976) (lf 3244331))) (node (node (node (lf 1122313) (lf 125353990062096) (lf 1122313) (lf 1122313)) (lf 1053944579064430754) (lf 6376005711) (lf 1941739)) (node (node (lf 12013723795) (lf 16107462768) (lf 12013723795) (lf 12013723795)) (lf 32988906012708) (lf 14430134419) (lf 1007699)) (node (node (lf 18143888236565) (lf 17047388244) (lf 18143888236565) (lf 18143888236565)) (lf 2105521) (lf 68725718491165) (lf 17249067233)) (node (lf 1335331) (lf 44535120453701) (lf 486445941139456036) (lf 3277119)))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1335429) (lf 1335429)) (lf 125355869642914) (lf 1044945627757707400) (lf 495453140528414758)) (node (node (lf 95118293082253) (lf 131951865233436) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 53331750395977) (lf 132507057627309)) (node (node (lf 14295408773) (lf 2080820) (lf 14295408773) (lf 14295408773)) (lf 4501284810151336230938) (lf 47834326425623) (lf 16980549845)) (node (node (lf 8117288054694580748428) (lf 15772450916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 55531042021381) (lf 9298167940976811344076) (lf 3326221))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (lf 2617548809) (lf 1794255) (lf 62129454243913)) (node (node (lf 927837191354310790) (lf 15771877406) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819226791) (lf 123709085573265) (lf 140203907735727)) (node (node (lf 14429642887) (lf 16107044931) (lf 14429642887) (lf 14429642887)) (lf 11658900734477227884572) (lf 8255152219) (lf 68727732019293)) (node (node (lf 855771900802187406) (lf 16913358972) (lf 855771900802187406) (lf 855771900802187406)) (lf 8412670170696942895236) (lf 53332690051153) (lf 3211553))) (node (node (node (lf 2617434119) (lf 3309947) (lf 2617434119) (lf 2617434119)) (lf 483375) (lf 14832771277) (lf 128108608659657)) (node (node (lf 1204243) (lf 14362632278) (lf 1204243) (lf 1204243)) (lf 16174686383) (lf 8855446076609906933904) (lf 508966138500743216)) (node (node (lf 102815008792731) (lf 13422755912) (lf 102815008792731) (lf 102815008792731)) (lf 17114325167) (lf 68725718605909) (lf 9445872510601273245884)) (node (lf 10805829777) (lf 127007486189767) (lf 1153045214430625952) (lf 3178801))) (node (node (node (lf 40133315338245) (lf 9664659472) (lf 40133315338245) (lf 40133315338245)) (lf 3288702989) (lf 5302181903) (lf 1941613)) (node (node (lf 1220629) (lf 16912769148) (lf 1220629) (lf 1220629)) (lf 32988905898004) (lf 51132995624981) (lf 679987)) (node (node (lf 51131384569883) (lf 14362173526) (lf 51131384569883) (lf 51131384569883)) (lf 565315) (lf 123709890978005) (lf 17248952545)) (node (lf 811043) (lf 468418346611163204) (lf 125909316706469) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (lf 385063) (lf 630851) (lf 9076870068535266394310)) (node (node (lf 112711552966797) (lf 10603487262) (lf 112711552966797) (lf 112711552966797)) (lf 4228259887) (lf 62128917192777) (lf 8855504637150434525356)) (node (node (lf 2080563219) (lf 14228676692) (lf 2080563219) (lf 2080563219)) (lf 12550824091) (lf 47834259308566) (lf 16577781975)) (node (node (lf 1302559) (lf 17047519332) (lf 1302559) (lf 1302559)) (lf 117111747322053) (lf 9298154428528259072156) (lf 3227925))) (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (lf 3288637449) (lf 1679437) (lf 7047274569)) (node (node (lf 2951623176328392572936) (lf 17046945822) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 16040583343) (lf 114912724066449) (lf 140203773255855)) (node (node (lf 10805764245) (lf 16912449603) (lf 10805764245) (lf 10805764245)) (lf 12684992669) (lf 8255135771) (lf 68727664902236)) (node (node (lf 53328528793629) (lf 138554572243056) (lf 53328528793629) (lf 53328528793629)) (lf 56630151028807) (lf 436900847076114464) (lf 3178789))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 15906480325) (lf 128108541542600)) (node (node (lf 5570207763) (lf 15302156388) (lf 5570207763) (lf 5570207763)) (lf 1080961229026328720) (lf 6107603027) (lf 132507191877809)) (node (node (lf 120407194820755) (lf 123159530176596) (lf 120407194820755) (lf 120407194820755)) (lf 1564861) (lf 68725987057749) (lf 1153061709118554302)) (node (lf 15100813469) (lf 127007083520135) (lf 15504023779) (lf 3178813))) (node (node (node (lf 9731907719) (lf 10469269532) (lf 9731907719) (lf 9731907719)) (lf 7315234853) (lf 14027448519) (lf 68727060930637)) (node (node (lf 29139004465157) (lf 1597492) (lf 29139004465157) (lf 29139004465157)) (lf 4228177943) (lf 46734747664404) (lf 2007267)) (node (node (lf 51131384602653) (lf 138552827412566) (lf 51131384602653) (lf 51131384602653)) (lf 1614019) (lf 121510733455517) (lf 3227907)) (node (lf 1859747) (lf 468418346611163144) (lf 130307497435301) (lf 3293509))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 155653) (lf 155653)) (lf 6778429477) (lf 128107132035271) (lf 9003074083391570215076)) (node (node (lf 13490004101) (lf 109961632350236) (lf 13490004101) (lf 13490004101)) (lf 11879686285) (lf 16040714383) (lf 110016824881924623630434348)) (node (node (lf 10182981046450943836164) (lf 15301640244) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1531963) (lf 990909030104334484) (lf 2023635)) (node (node (lf 3394471143134332141580) (lf 15772418144) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 46734412161093) (lf 139103322218701) (lf 3326211))) (node (node (node (lf 1409359877) (lf 3277151) (lf 1409359877) (lf 1409359877)) (lf 3154436103) (lf 876635) (lf 9076870067985174806694)) (node (node (lf 96217938927759) (lf 109961766567966) (lf 96217938927759) (lf 96217938927759)) (lf 4228243471) (lf 101553310987325458780586000) (lf 62129856897071)) (node (node (lf 5838725143) (lf 15301640259) (lf 5838725143) (lf 5838725143)) (lf 68723570860085) (lf 118211594469526) (lf 13946297033705294348346)) (node (node (lf 52231030448159) (lf 138553901154406) (lf 52231030448159) (lf 52231030448159)) (lf 125907571875973) (lf 53332690001951) (lf 3293463))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (lf 57177155076104) (lf 7315497029) (lf 8121032805)) (node (node (lf 114909770817673) (lf 1335363) (lf 114909770817673) (lf 114909770817673)) (lf 7583703087) (lf 123709085524113) (lf 1974385)) (node (node (lf 1220745) (lf 117661166649416) (lf 1220745) (lf 1220745)) (lf 1564735) (lf 14698569883) (lf 141304224653533)) (node (lf 1297089471455674384) (lf 56630687948871) (lf 141302345474257) (lf 3326245))) (node (node (node (lf 13355901063) (lf 116557896908816) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 8707854109071898083468) (lf 909419)) (node (node (lf 10134659219) (lf 1335403) (lf 10134659219) (lf 10134659219)) (lf 417811) (lf 14698586323) (lf 9445818464106941382832)) (node (node (lf 981886983818403986) (lf 131955623329876) (lf 981886983818403986) (lf 981886983818403986)) (lf 1548465) (lf 68725718556749) (lf 17249067261)) (node (lf 15100813457) (lf 8486430125394151096454) (lf 55531981545509) (lf 3162431)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274414894044026257412) (lf 1044949476249747652) (lf 61029808365607)) (node (node (lf 9887797121271134789636) (lf 125354795368476) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906218149) (lf 62127843434569) (lf 132507057823917)) (node (node (lf 117108525670547) (lf 16107044916) (lf 117108525670547) (lf 117108525670547)) (lf 4228341787) (lf 1098999269653250196) (lf 1859795)) (node (node (lf 121506572230797) (lf 17047486560) (lf 121506572230797) (lf 121506572230797)) (lf 46734143692805) (lf 121510330736797) (lf 3326217))) (node (node (node (lf 2483134469) (lf 3162467) (lf 2483134469) (lf 2483134469)) (lf 126455515504802) (lf 1794253) (lf 57731273498697)) (node (node (lf 113810124955783) (lf 125354929586206) (lf 113810124955783) (lf 113810124955783)) (lf 12819243183) (lf 132505178595529) (lf 132507192058063)) (node (node (lf 14429642899) (lf 876611) (lf 14429642899) (lf 14429642899)) (lf 68723570810909) (lf 1108003719927611542) (lf 17114816731)) (node (node (lf 7010483411371519295630) (lf 983147) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 125908377182341) (lf 12913153249393756454942) (lf 3277083))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1543577607) (lf 1543577607)) (lf 483373) (lf 7315496973) (lf 7584161865)) (node (node (lf 7674638256168252850316) (lf 14227767331) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7583703057) (lf 8265082710607389065360) (lf 508967238281003056)) (node (node (lf 10404368998033204142098) (lf 13422649416) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819325087) (lf 53332555817045) (lf 9445872513900345000124)) (node (lf 10805829777) (lf 98531217785703672605851654) (lf 140752589652128) (lf 3260715))) (node (node (node (lf 1140924423) (lf 126453501706256) (lf 1140924423) (lf 1140924423)) (lf 1417261) (lf 7449747535) (lf 1958123)) (node (node (lf 12013756563) (lf 983075) (lf 12013756563) (lf 12013756563)) (lf 32988906012692) (lf 14698569875) (lf 1007667)) (node (node (lf 33537319477275) (lf 123159664394326) (lf 33537319477275) (lf 33537319477275)) (lf 2105505) (lf 105180088500219139439820828) (lf 141304224686305)) (node (lf 303139) (lf 40136939708425) (lf 468429893160960036) (lf 3309887)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (lf 1026915284114751620) (lf 1044949476249747592) (lf 468430992672604198)) (node (node (lf 112710479126669) (lf 10469965852) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488437388) (lf 62127843418185) (lf 139104127590605)) (node (node (lf 117108525670533) (lf 13422362691) (lf 117108525670533) (lf 117108525670533)) (lf 12819341499) (lf 52232641372183) (lf 16443547861)) (node (node (lf 8117414157133615939732) (lf 131956697071716) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 97926090784102505085681668) (lf 8265136760400524181660) (lf 3211535))) (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (lf 7046750245) (lf 1794243) (lf 7584161895)) (node (node (lf 1187857) (lf 131951999451166) (lf 1187857) (lf 1187857)) (lf 11745419407) (lf 132505178595473) (lf 132507191861423)) (node (node (lf 118208171532435) (lf 16107724912) (lf 118208171532435) (lf 118208171532435)) (lf 12685107357) (lf 6376087635) (lf 68727732019261)) (node (node (lf 855771900802154638) (lf 2080875) (lf 855771900802154638) (lf 855771900802154638)) (lf 8412670172895966150788) (lf 53332690051105) (lf 3244321))) (node (node (node (lf 4764917767) (lf 3342715) (lf 4764917767) (lf 4764917767)) (lf 483363) (lf 15906513101) (lf 132506789404873)) (node (node (lf 1543675923) (lf 15033172003) (lf 1543675923) (lf 1543675923)) (lf 11879686289) (lf 8855446076609772716176) (lf 132507192107217)) (node (node (lf 120407194837147) (lf 138551887888456) (lf 120407194837147) (lf 120407194837147)) (lf 17114325151) (lf 51133398294557) (lf 1153061709118619886)) (node (lf 15100813471) (lf 113812943986823) (lf 1859683) (lf 3244337))) (node (node (node (lf 4899020805) (lf 138548129792016) (lf 4899020805) (lf 4899020805)) (lf 7315267629) (lf 7449862223) (lf 68727060930661)) (node (node (lf 29139004465171) (lf 2080803) (lf 29139004465171) (lf 29139004465171)) (lf 4228276263) (lf 51132995510293) (lf 67076786634802)) (node (node (lf 33537319477269) (lf 15772336214) (lf 33537319477269) (lf 33537319477269)) (lf 581699) (lf 139103322218715) (lf 3162371)) (node (lf 1351843) (lf 360328107062231048) (lf 130307766132933) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 3178845) (lf 1335443) (lf 1335443)) (lf 6912598055) (lf 745549) (lf 9076870068535266394278)) (node (node (lf 918828891648401540) (lf 10940039198) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 53331750363153) (lf 9298240007368015970476)) (node (node (lf 47830836371475) (lf 14362001475) (lf 47830836371475) (lf 47830836371475)) (lf 16845856923) (lf 51682885550102) (lf 2056315)) (node (node (lf 34636831121435) (lf 15435915366) (lf 34636831121435) (lf 34636831121435)) (lf 125907840344261) (lf 9298167940976408625308) (lf 3277077))) (node (node (node (lf 10000375941) (lf 3342701) (lf 10000375941) (lf 10000375941)) (lf 7046832165) (lf 5436448837) (lf 66528037642341)) (node (node (lf 2951695233922430500872) (lf 426019) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 16040452239) (lf 132506252353741) (lf 9372026984762366017742)) (node (node (lf 10134659209) (lf 16913031292) (lf 10134659209) (lf 10134659209)) (lf 16980091053) (lf 4501428942933745877018) (lf 68727664902204)) (node (node (lf 53328528793617) (lf 17047617648) (lf 53328528793617) (lf 53328528793617)) (lf 43435608825863) (lf 53332622934048) (lf 3195173))) (node (node (node (lf 13355786375) (lf 9664102416) (lf 13355786375) (lf 13355786375)) (lf 1417379) (lf 13758931085) (lf 131957033582792)) (node (node (lf 1812127763) (lf 15435874339) (lf 1812127763) (lf 1812127763)) (lf 434227) (lf 5704933395) (lf 9445818464107210014928)) (node (node (lf 120409073901723) (lf 125358553464916) (lf 120409073901723) (lf 120409073901723)) (lf 1564849) (lf 53332555767837) (lf 1153061708850118846)) (node (lf 10805813393) (lf 127008023109831) (lf 8634112179769926238370) (lf 3244349))) (node (node (node (lf 110510650499207) (lf 10940022812) (lf 110510650499207) (lf 110510650499207)) (lf 4094009357) (lf 16040730831) (lf 68727060930605)) (node (node (lf 46731190509573) (lf 13422362676) (lf 46731190509573) (lf 46731190509573)) (lf 4161159206) (lf 50583239688212) (lf 2007251)) (node (node (lf 33537050976269) (lf 17047404630) (lf 33537050976269) (lf 33537050976269)) (lf 1630403) (lf 139103053766813) (lf 3252619)) (node (lf 1351717) (lf 468418346611146760) (lf 9003074085041039229124) (lf 3342661))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 286725) (lf 286725)) (lf 6778298373) (lf 114912455614601) (lf 9003074085041038983332)) (node (node (lf 13490069641) (lf 116558702215196) (lf 13490069641) (lf 13490069641)) (lf 15906250925) (lf 1071971074416623758) (lf 110016824868412175078228012)) (node (node (lf 10182981059645083369476) (lf 15435874356) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 4228358203) (lf 1098999269653364884) (lf 2023603)) (node (node (lf 3394471141484863324172) (lf 131956428636256) (lf 3394471141484863324172) (lf 3394471141484863324172)) (lf 55530505183301) (lf 123709890863261) (lf 3350935))) (node (node (node (lf 2483101701) (lf 3293535) (lf 2483101701) (lf 2483101701)) (lf 6912598055) (lf 12175328519692063703106) (lf 1908841)) (node (node (lf 113810124972175) (lf 116558836432926) (lf 113810124972175) (lf 113810124972175)) (lf 7449600047) (lf 101553901283135817486237712) (lf 13503521126143666798638)) (node (node (lf 5838659591) (lf 15302418532) (lf 5838659591) (lf 5838659591)) (lf 68723570860061) (lf 135254360342678) (lf 17114833147)) (node (node (lf 52231030431767) (lf 17047535718) (lf 52231030431767) (lf 52231030431767)) (lf 125908377247941) (lf 53332689936415) (lf 3326231))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (lf 57177826181128) (lf 5167947789) (lf 7047258185)) (node (node (lf 6493974569610265067656) (lf 1597603) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695688721) (lf 132505178546321) (lf 62129856946225)) (node (node (lf 87970997764232) (lf 123158724870216) (lf 87970997764232) (lf 87970997764232)) (lf 4228341791) (lf 16846119067) (lf 139104127525053)) (node (lf 10805829789) (lf 56630151012359) (lf 123709890896033) (lf 3162411))) (node (node (node (lf 13356032135) (lf 117657408552976) (lf 13356032135) (lf 13356032135)) (lf 1532067) (lf 1695823) (lf 876643)) (node (node (lf 10403094675) (lf 1925283) (lf 10403094675) (lf 10403094675)) (lf 102266595197074) (lf 14295916691) (lf 9445818463007429755056)) (node (node (lf 981886983952621714) (lf 14228062292) (lf 981886983952621714) (lf 981886983952621714)) (lf 1548449) (lf 51132995575837) (lf 141304358904033)) (node (lf 1843361) (lf 8486466157489704943750) (lf 59930162274341) (lf 3211583)))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (lf 125905692565637) (lf 936859236700815496) (lf 61029808136231)) (node (node (lf 86321394720901) (lf 126454307012636) (lf 86321394720901) (lf 86321394720901)) (lf 12684992653) (lf 62128917192783) (lf 139104396091597)) (node (node (lf 10537312389) (lf 983092) (lf 10537312389) (lf 10537312389)) (lf 8254906427) (lf 1761367) (lf 9224480056518695862450)) (node (node (lf 121506572181645) (lf 126459138850916) (lf 121506572181645) (lf 121506572181645)) (lf 55530236715013) (lf 139103053717661) (lf 3178765))) (node (node (node (lf 2483200005) (lf 3195235) (lf 2483200005) (lf 2483200005)) (lf 126455045701766) (lf 1925325) (lf 7047274597)) (node (node (lf 113811198828687) (lf 126454441230366) (lf 113811198828687) (lf 113811198828687)) (lf 11879702671) (lf 114912858284177) (lf 132507192058031)) (node (node (lf 10671546503) (lf 1925187) (lf 10671546503) (lf 10671546503)) (lf 68723570745373) (lf 1794139) (lf 17114816699)) (node (node (lf 720663361889681550) (lf 1925240) (lf 720663361889681550) (lf 720663361889681550)) (lf 7822338331541218279556) (lf 12913148743045081579550) (lf 3326235))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (lf 876589) (lf 3984911095072614285324) (lf 8121032777)) (node (node (lf 7674638256168252850312) (lf 14228414548) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11216124826914795126800) (lf 8855378520966094717072) (lf 4169459615997977296944)) (node (node (lf 10404369013426501148690) (lf 15772221512) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 17114325179) (lf 68725987057755) (lf 9445872513899808129212)) (node (lf 1319071) (lf 98531217821735768159698950) (lf 1153045214430625952) (lf 3309867))) (node (node (node (lf 4899020807) (lf 15771762704) (lf 4899020807) (lf 4899020807)) (lf 3288703013) (lf 6375989319) (lf 1925347)) (node (node (lf 14161240211) (lf 1335416) (lf 14161240211) (lf 14161240211)) (lf 29140413874196) (lf 1744981) (lf 811091)) (node (node (lf 33537051025429) (lf 125358687682646) (lf 33537051025429) (lf 33537051025429)) (lf 1153025970829394080) (lf 105181121531399715726917660) (lf 17249050865)) (node (lf 319523) (lf 44535120453641) (lf 486444291670442020) (lf 3326271)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (lf 125355399856260) (lf 1044949476249731208) (lf 495453140528185382)) (node (node (lf 112711552868493) (lf 138548935098396) (lf 112711552868493) (lf 112711552868493)) (lf 1433647) (lf 62128917192781) (lf 139104127590573)) (node (node (lf 954848892909928580) (lf 13423370312) (lf 954848892909928580) (lf 954848892909928580)) (lf 12685107355) (lf 51682885648454) (lf 17114783975)) (node (node (lf 8117414157133615939724) (lf 15301804132) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 97926681079912863791333380) (lf 9298167940976811344028) (lf 3244303))) (node (node (node (lf 10000343173) (lf 3178861) (lf 10000343173) (lf 10000343173)) (lf 3288653833) (lf 1925339) (lf 66527500755017)) (node (node (lf 26940249612297) (lf 10604183582) (lf 26940249612297) (lf 26940249612297)) (lf 16040452263) (lf 123709085556937) (lf 140203773452495)) (node (node (lf 118208171532423) (lf 983107) (lf 118208171532423) (lf 118208171532423)) (lf 16980091067) (lf 8255168603) (lf 68727731888189)) (node (node (lf 855771350710796430) (lf 2081003) (lf 855771350710796430) (lf 855771350710796430)) (lf 1630279) (lf 53332689952801) (lf 3277089))) (node (node (node (lf 4765048839) (lf 85771570872336) (lf 4765048839) (lf 4765048839)) (lf 876603) (lf 14027432077) (lf 132506789388489)) (node (node (lf 1812111379) (lf 15033720928) (lf 1812111379) (lf 1812111379)) (lf 16174686381) (lf 1728595) (lf 132507192107185)) (node (node (lf 120407060603027) (lf 17047289928) (lf 120407060603027) (lf 120407060603027)) (lf 140200551866527) (lf 68725718605853) (lf 9445881521099734106302)) (node (lf 10805813393) (lf 127008023060679) (lf 6913040483) (lf 3260721))) (node (node (node (lf 4899086345) (lf 17046831120) (lf 4899086345) (lf 4899086345)) (lf 4094009381) (lf 6375989263) (lf 62129722662989)) (node (node (lf 46731190509587) (lf 2080931) (lf 46731190509587) (lf 46731190509587)) (lf 4228276247) (lf 50583239802948) (lf 2023669)) (node (node (lf 51129505521685) (lf 131955757547606) (lf 51129505521685) (lf 51129505521685)) (lf 680003) (lf 123709890977949) (lf 3187075)) (node (lf 1368227) (lf 3837283095438648967176) (lf 130307766132901) (lf 3227973)))) (node (node (node (node (lf 1597587) (lf 3277149) (lf 1597587) (lf 1597587)) (lf 319495) (lf 876621) (lf 8781695141208057757862)) (node (node (lf 918828892453707908) (lf 10603626526) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243495) (lf 62127843385361) (lf 9298226494919463764140)) (node (node (lf 5838659603) (lf 14362894422) (lf 5838659603) (lf 5838659603)) (lf 9224227824150620029082) (lf 118211661586583) (lf 8389615707)) (node (node (lf 18144022421519) (lf 15772467302) (lf 18144022421519) (lf 18144022421519)) (lf 112713432342661) (lf 53332690034775) (lf 3211543))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (lf 7046733833) (lf 6241787981) (lf 62129454227529)) (node (node (lf 2951695242168969052172) (lf 1335348) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 8781505959783715618958) (lf 123709085556881) (lf 8855513644349823500462)) (node (node (lf 1237141) (lf 2080835) (lf 1237141) (lf 1237141)) (lf 16980091037) (lf 14832853203) (lf 68727664771132)) (node (node (lf 53328528777233) (lf 16912449656) (lf 53328528777233) (lf 53328528777233)) (lf 56630687899719) (lf 436900847076114464) (lf 3227941))) (node (node (node (lf 11208351879) (lf 9664225296) (lf 11208351879) (lf 11208351879)) (lf 1532077) (lf 15906611405) (lf 131957033566408)) (node (node (lf 3422740499) (lf 15436374118) (lf 3422740499) (lf 3422740499)) (lf 3959857203) (lf 6107619411) (lf 9445818464107210014896)) (node (node (lf 837756402579759250) (lf 126458065109076) (lf 837756402579759250) (lf 837756402579759250)) (lf 1564833) (lf 68725987057741) (lf 1148555360443678910)) (node (lf 123705863938193) (lf 118211393151111) (lf 1876069) (lf 3277117))) (node (node (node (lf 13490004103) (lf 10469408796) (lf 13490004103) (lf 13490004103)) (lf 7315365933) (lf 14027448463) (lf 68726792429645)) (node (node (lf 46732801187861) (lf 14227767348) (lf 46732801187861) (lf 46732801187861)) (lf 4161159190) (lf 121510330785941) (lf 2007219)) (node (node (lf 51129237020685) (lf 125359358771296) (lf 51129237020685) (lf 51129237020685)) (lf 1728707) (lf 123709890928845) (lf 3260675)) (node (lf 3557138469) (lf 114912455614661) (lf 9003074085041039229092) (lf 3162439))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (lf 55528894341157) (lf 128106595147913) (lf 1892455)) (node (node (lf 900799099506311300) (lf 117658213859356) (lf 900799099506311300) (lf 900799099506311300)) (lf 12684992677) (lf 1712209) (lf 139104396091621)) (node (node (lf 10537312403) (lf 876596) (lf 10537312403) (lf 10537312403)) (lf 4094124083) (lf 1098995421161226388) (lf 2056419)) (node (node (lf 3394471143134332092428) (lf 15033368672) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 42336097181701) (lf 139103322218653) (lf 3178761))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (lf 6912532487) (lf 1695949) (lf 62129454243941)) (node (node (lf 113811198713999) (lf 117658348077086) (lf 113811198713999) (lf 113811198713999)) (lf 4058562945784431820814) (lf 101553901350691461298487312) (lf 13503516619794991923246)) (node (node (lf 10256777031044682629126) (lf 15435874371) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 33538661785629) (lf 1108003719927611542) (lf 16980599003)) (node (node (lf 52231030431759) (lf 16107044971) (lf 52231030431759) (lf 52231030431759)) (lf 117111747289221) (lf 52232909938719) (lf 3162395))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 57177826164744) (lf 7315628109) (lf 66528037642313)) (node (node (lf 7674566190327676371080) (lf 13422362659) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288702993) (lf 132506252353681) (lf 62129722499121)) (node (node (lf 1269787) (lf 125357748158536) (lf 1269787) (lf 1269787)) (lf 4228243487) (lf 1126020867820241050) (lf 9445872513900345131228)) (node (lf 88521357631633) (lf 56630687883271) (lf 140752589652176) (lf 3195179))) (node (node (node (lf 7305658333200028598407) (lf 123154966773776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925307) (lf 5436465223) (lf 1007723)) (node (node (lf 10403111059) (lf 16107044899) (lf 10403111059) (lf 10403111059)) (lf 33538661720085) (lf 14698602707) (lf 1007715)) (node (node (lf 1286173) (lf 138552693194836) (lf 1286173) (lf 1286173)) (lf 2105533) (lf 68725718556701) (lf 17249067249)) (node (lf 15100813457) (lf 1646665) (lf 486445941139456068) (lf 3244351)))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 1204357) (lf 1204357)) (lf 94569074278532) (lf 8560226109437932765320) (lf 495453140528414790)) (node (node (lf 95117487743109) (lf 10469859356) (lf 95117487743109) (lf 95117487743109)) (lf 15906349229) (lf 53331750412305) (lf 139104396091565)) (node (node (lf 14295474325) (lf 16912449588) (lf 14295474325) (lf 14295474325)) (lf 8254873627) (lf 52232641470535) (lf 16980549861)) (node (node (lf 6936696433977169445004) (lf 15301697636) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 55531042086981) (lf 139103053652125) (lf 3244301))) (node (node (node (lf 4630683653) (lf 3228003) (lf 4630683653) (lf 4630683653)) (lf 3288653861) (lf 1695939) (lf 66528037642343)) (node (node (lf 927837190414786694) (lf 10604077086) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040468655) (lf 132506252353743) (lf 140203907735759)) (node (node (lf 14429708439) (lf 1597547) (lf 14429708439) (lf 14429708439)) (lf 11658617006051033448476) (lf 6376104027) (lf 2072701)) (node (node (lf 855771900802187414) (lf 16912449643) (lf 855771900802187414) (lf 855771900802187414)) (lf 8412634141899923931268) (lf 1843297) (lf 3178785))) (node (node (node (lf 4764803079) (lf 3277179) (lf 4764803079) (lf 4764803079)) (lf 385059) (lf 14027432133) (lf 132506789404901)) (node (node (lf 7674638256168252833928) (lf 14362001443) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702673) (lf 8855446076609906966672) (lf 508967238012370992)) (node (node (lf 87421711769747) (lf 131954818023496) (lf 87421711769747) (lf 87421711769747)) (lf 12819226783) (lf 53332555816989) (lf 9335178535360133824700)) (node (lf 15100813471) (lf 118211393167559) (lf 140752589553824) (lf 3326251))) (node (node (node (lf 1140924421) (lf 131951059927056) (lf 1140924421) (lf 1140924421)) (lf 4094042157) (lf 7449731143) (lf 2056427)) (node (node (lf 7748434236364146507923) (lf 16912449571) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 270245118056103956) (lf 51132995625029) (lf 811059)) (node (node (lf 51129237069845) (lf 126458199326806) (lf 51129237069845) (lf 51129237069845)) (lf 1597507) (lf 105181121517887267174711324) (lf 17249050849)) (node (lf 417827) (lf 44535120437257) (lf 486445941139210276) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3293521) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 647245) (lf 131407277777095)) (node (node (lf 112710479093893) (lf 17046929436) (lf 112710479093893) (lf 112710479093893)) (lf 3288719399) (lf 53331750395921) (lf 139104127393965)) (node (node (lf 1237015) (lf 14227767363) (lf 1237015) (lf 1237015)) (lf 12819325083) (lf 51682885648406) (lf 17114783959)) (node (node (lf 8117414157133615890572) (lf 138553766936676) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 97926681115943859833552900) (lf 9298167940976811278492) (lf 3178773))) (node (node (node (lf 11074084997) (lf 3260781) (lf 11074084997) (lf 11074084997)) (lf 7046832167) (lf 1053962173398220994) (lf 8121032807)) (node (node (lf 1771031555610981269512) (lf 138549069316126) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 12819226767) (lf 132505178579145) (lf 140203773452463)) (node (node (lf 963857191810515078) (lf 1597560) (lf 963857191810515078) (lf 963857191810515078)) (lf 139100906021021) (lf 6376087579) (lf 68726792364093)) (node (node (lf 1318945) (lf 16107110512) (lf 1318945) (lf 1318945)) (lf 47834058006599) (lf 53332622934096) (lf 3293473))) (node (node (node (lf 10134560903) (lf 86871082516496) (lf 10134560903) (lf 10134560903)) (lf 10994736881380318609442) (lf 14832738501) (lf 131957033582820)) (node (node (lf 3422724115) (lf 15301640227) (lf 3422724115) (lf 3422724115)) (lf 16174686353) (lf 5839167571) (lf 132507192074417)) (node (node (lf 120409073885339) (lf 117661971955796) (lf 120409073885339) (lf 120409073885339)) (lf 140200551768223) (lf 53332555767885) (lf 1153061709118619838)) (node (lf 1319069) (lf 118210990497927) (lf 106993846205060452603936802) (lf 3326257))) (node (node (node (lf 9740205138888510980100) (lf 86871887822876) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3020201997) (lf 4058707078566841466894) (lf 62129722662957)) (node (node (lf 46732801122323) (lf 548916) (lf 46732801122323) (lf 46732801122323)) (lf 3422871575) (lf 50583239802900) (lf 2056437)) (node (node (lf 33537319477261) (lf 14362280022) (lf 33537319477261) (lf 33537319477261)) (lf 811075) (lf 139103053766869) (lf 3195139)) (node (lf 1466531) (lf 468414498119122952) (lf 128108474179749) (lf 3260741)))) (node (node (node (node (lf 873787397950718084) (lf 3342685) (lf 873787397950718084) (lf 873787397950718084)) (lf 843815) (lf 647235) (lf 9076843046387410583718)) (node (node (lf 9961593105864873598982) (lf 10603749406) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3154436111) (lf 62128917192721) (lf 1957999)) (node (node (lf 2080563207) (lf 15033172035) (lf 2080563207) (lf 2080563207)) (lf 1548349) (lf 135804116066455) (lf 8389615675)) (node (node (lf 34636831121431) (lf 131956831289446) (lf 34636831121431) (lf 34636831121431)) (lf 125908377215173) (lf 53332690034719) (lf 3227927))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (lf 26390829498376) (lf 7315529805) (lf 7584161893)) (node (node (lf 114908697059465) (lf 548899) (lf 114908697059465) (lf 114908697059465)) (lf 1450033) (lf 132505178579089) (lf 9372026984762365821102)) (node (node (lf 10805764233) (lf 2080963) (lf 10805764233) (lf 10805764233)) (lf 139100905906333) (lf 16846135515) (lf 563017030879117372)) (node (node (lf 1297054836638056464) (lf 2080888) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 47833655336967) (lf 53332622835744) (lf 3260709))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 13355835527) (lf 13355835527)) (lf 1925293) (lf 14832738445) (lf 1925227)) (node (node (lf 5570224147) (lf 876579) (lf 5570224147) (lf 5570224147)) (lf 3557187603) (lf 5839151123) (lf 8892402629997261095088)) (node (node (lf 981871590655615122) (lf 14227955796) (lf 981871590655615122) (lf 981871590655615122)) (lf 2105535) (lf 53332555702301) (lf 141304359002353)) (node (lf 15100813469) (lf 127008023044231) (lf 59930162520133) (lf 3309885))) (node (node (node (lf 9731907717) (lf 10469531676) (lf 9731907717) (lf 9731907717)) (lf 7315234829) (lf 16040714439) (lf 68726792429613)) (node (node (lf 46732801122309) (lf 14362001460) (lf 46732801122309) (lf 46732801122309)) (lf 3355754518) (lf 121510330671253) (lf 2056439)) (node (node (lf 51131384569877) (lf 126458870415456) (lf 51131384569877) (lf 51131384569877)) (lf 1859779) (lf 139103322218709) (lf 3293443)) (node (lf 6778363941) (lf 128106595147973) (lf 8707908163813707907236) (lf 3211591))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1452391c6670e45 0x168428a49c3877a 0x135c28b49c58786 0xa1c144818e938f) (w 0x1ce437484f49393 0xe2431e85ee9397 0xd4413449cd8ce6 0x1da42e849cf869a)) (q (w 0x1d4437b874c93a3 0x1d4638b85208e9b 0x274e30986ef05fd 0x18124eac3bd0a35) (w 0xbea2ffc5ff0df2 0xaec05746058432 0x1c0c384875293af 0x1a1c02183ae93b3))) (q (q (w 0x1c9c3a385010a0a 0x5924edc4e30e22 0x27760c88197062a 0x145a4efc6eb05f9) (w 0x1bec28149e18de2 0x1c2428245038a16 0x278e16d82fc8a17 0x1c943a349e58246)) (q (w 0x135c27b49e78e22 0x27ae38b852493d3 0x4b400f49ed825e 0x48c28c49ef8252) (w 0x148c381852893e3 0x141a294c3cf0a47 0x1a1c4ad49f38742 0x9a24fac96312ce)))) (q (q (q (w 0x183a1a5c34b069e 0x1d8c3a549f78baa 0x213440549f98e4a 0x20de421883693f7) (w 0x27f60f281cd1151 0x74c4ffc7690b95 0x280e1ab82689403 0x2444502c4e113d5)) (q (w 0x26fa503c8ff11fa 0x282e4de8a098ec6 0x187a506c6ed0bd5 0xc3c0a64a0f87aa) (w 0xf54293430f8a72 0x28461cc85008a73 0x148a509c7250e91 0x75c43b4a1587ae))) (q (q (w 0x6ae0e281aa942f 0x23344b089cf12d1 0xa8c14f82fa9433 0x286e1cc8502853f) (w 0x174250ec1c50359 0xb6c1764a1f8982 0x288e343874c9443 0x25923c0c7810f45)) (q (w 0x209c40847a38e22 0x289612b84250f9a 0x1f3a513c6b10db9 0x6ca3e7c2570f0a) (w 0x1bbc2f54a2986a6 0x28b639482689457 0x1e7a517c1c50289 0x43c47e479f9092))))) (q (q (q (q (w 0x113c2094a3190fa 0x1e143d24a338822 0x23b449b801e8f4b 0x28d637d874a926f) (w 0x1a343a64a378a4e 0xf5c2934a398b1e 0x28f60f289009477 0x25aa51fc1e512b1)) (q (w 0x19c43a64a4183ca 0x291626b84f89487 0x95a523c6f109f1 0x15242e847cd8f9a) (w 0x292e0e785ce9493 0x151a526c5410b95 0x28a2275c4eb02aa 0x228400f4a2983a6))) (q (q (w 0x4c409588a19136 0x27bc4534a4f825e 0x293e52788d1123a 0x246446689ef1149) (w 0x29462b0873c93df 0x512529c58b1435 0xeac2834a55810a 0x29661cf860094af)) (q (w 0xbaa52dc32b05d1 0xe041f84a5d8de2 0x2986392875294bf 0x1f24531c8490ef1) (w 0xa2c34d4a658016 0x2032533c5fb0c02 0x298e212800b14c6 0x2032534c2db05d1)))) (q (q (q (w 0x1b9c2f44a6b9092 0x54c2bd854694db 0x29c634985fa94df 0x6ca539c2db05f5) (w 0xcfc1344a75836e 0x1e143c14337866e 0x13d437685e6867f 0x1e1610182408f07)) (q (w 0x13da53bc7270e19 0x145253cc55b01fa 0xa1436d4a7b89ae 0x1b6c34e8a7d8dc6) (w 0x2a06396826894ff 0x13d2541c49f0b7d 0x1de40054a858712 0x1bc427b47798ef6))) (q (q (w 0x114c34e477b85da 0x6ba34ec6dd0dc6 0xe244814a8782a2 0x1f3c4234a8991f6) (w 0x2a3622187389517 0x2a3e24c864b07f1 0xfc2532ca6504ad 0x1f2412b4a918932)) (q (w 0x2a4e37782fa8f93 0x2a5627b86e90e71 0x109254bc6e70bcd 0x1ba439e480d901a) (w 0xfc254dc4f51533 0x151a54ec3890c7a 0x2a863958a9f82a6 0xb92551ca4705d9)))))) (q (q (q (q (q (w 0x2340cb40eb81d6 0x1dd43b9800a954b 0x1dd60a781ae8ee7 0x16ea553c55b09ed) (w 0x45c28d4aa98ab6 0x2a063378a809557 0x13d2556c72b0eb9 0x1c943aa4aaf8702)) (q (w 0x2ace16d82fe9563 0x2ad628c86f105fd 0x64a55bc3ab0c01 0x1bac39e4ab9829e) (w 0x1e9a55ec2eb1577 0xeac28147a79096 0x2b0608b81b2957f 0xbaa561c3550eb9))) (q (q (w 0x1fc0634ac58dd6 0x1322564c03f158f 0x2b2e06680c508aa 0x64a566c58d0a09) (w 0x3f41754acf82a6 0x19cc39c4ad18656 0x2b56270852495a7 0x2b5e18d83190e19)) (q (w 0x2b6633d83290e75 0x16b421289fb1041 0x2b1e0468ac693f7 0x2ba561c72d1585) (w 0x4a40b14adb8566 0x17f256ec1b30362 0x140a56fc60108b2 0x13842834ae18702)))) (q (q (q (w 0x2b9637785e895c7 0x159c4f44ae785da 0x1b72575c0fd15d3 0x2c2576c6e308a6) (w 0x159c27b4aef8566 0x1044260865695e3 0x176430f4af3881a 0x2bde048819695eb)) (q (w 0x148257cc6b704d1 0xce41344afb89ce 0xe0430143338666 0x1fce42687f295fb) (w 0x184a57fc289032d 0x87c30a4b018dda 0x2c1625a85d09607 0xfb43674b078b06))) (q (q (w 0x2c2e25785ce9613 0x2922586c5750b95 0x19cc39d4a49890e 0x2c461da8622961f) (w 0x15242814b138d3e 0x2c5e24e83fa962b 0x146215ec0a30579 0x54418e4b199602)) (q (w 0x2c6e1c0840c863b 0x64a58ec3810bd5 0x18dc4a44b1f82a2 0x1841144b218c9a) (w 0x1a1c3a44b238562 0x2c9e02d861e964b 0x1d52594c6230cb5 0x2cae38a86230e0e))))) (q (q (q (q (w 0x188a596c38107f5 0xcfc0054b2f8e32 0x2cc638a861a867f 0x176432787190c3d) (w 0x2cd603a83fa9667 0x2cde32486431325 0x2ce64dd82cb10e9 0x185259dc1231165)) (q (w 0x19c43704b3d877a 0x2d062ea8610967f 0x4da5a1c3d90825 0x184a09bc00f001a) (w 0x2d1e1de8b458baa 0x1d525a4c0a50909 0xb2c4dc4b4b9502 0xb2c4b14b4d90e6))) (q (q (w 0x194c2094b4f90c6 0xb2c4304b518982 0xb2c4344861929e 0x15fc2824b539326) (w 0xcec19a826896ab 0x2d6607e8af096af 0x2d425adc5d90c31 0x1ac45404b5187b2)) (q (w 0x1d5a5aec75b0eae 0x29ac3fa4b5f8686 0x19e4535c395084a 0x19244a74b618ce6) (w 0x280c5ae4b638c9a 0x2d9638a86a91586 0x180a5b3c123116d 0xd543ab4b698e0e)))) (q (q (q (w 0x1d6a5b5ca8104d2 0x22b23acc7590dfe 0xe244cb475b8246 0xa241094b6d92a6) (w 0x120c4eb4213807a 0x2bbe02e8aee93af 0x2c8a56dc05d15b5 0x7cc1094b2383ea)) (q (w 0x8b60fa822c8427 0xb92115c1f50455 0x19ac36042e583ee 0x1aee33586ba8d83) (w 0x1af21f2c37b07c9 0xdec1f146bd8cd6 0x176e1bf85da87c7 0xeca1f0c37b07c1))) (q (q (w 0xde41d643b386f2 0xebe1bc83ae875b 0x8a21d8c3790761 0x19ac35f422983ea) (w 0x1a6633486988d7f 0x83a34dc6690d35 0x7cc10a420f83e6 0x8460f98210842b)) (q (w 0x1a12075c31901d5 0x198434143198cc2 0x1a0633086808d07 0xe521cbc371072d) (w 0xdcc1e4439586e2 0xf361b983cc8793 0x1a921e5c3730795 0xdc41c946858cc6))))))) (q (q (q (q (q (q (w 0x1a9633186a68727 0x82a2ebc6650bad 0x1c4c52c420b83d6 0x29660ea8ac68d4f) (w 0x2d1a55bc713156d 0x10cc4ed4ac78c56 0x2d1e3308b6093b7 0x2a3bfc77f0015)) (q (w 0x1df400547778eee 0x1df63e282568017 0x95a3e2c7c704ad 0x202421242578f96) (w 0x1f2e40584248f8f 0x1092404c80f0849 0x204c212480b9022 0x203e41785d6884b))) (q (q (w 0x175a408c8330bad 0x20c42eb4813905a 0x175e41585d6905b 0x1c8a415c84f0e45) (w 0x2144391482f90a6 0x1f8e42587e28e47 0x1df23fec84b0ff9 0x212c3e3477d9096)) (q (w 0x175e42585d68f8f 0x1dda3ddc84d0f75 0x21343e24777909a 0x1f2e42687ca8f8b) (w 0x1e62409c84d1025 0x21243de47999092 0x1fd642487f48f7b 0x203a400c8491001)))) (q (q (q (w 0x210c3df480f9092 0x20c642188408f7f 0x1f523fbc8430fed 0x210c40147d59086) (w 0x2e421800a9007 0x202212bc84304ad 0x209c3db48099086 0x1fe641387f88f6f)) (q (w 0x205a402c8271009 0x209c4124817904e 0x1dfe413877e904b 0x1fb2405c8271015) (w 0x1fbc3e147ed8fde 0x1eb63f787ac8f87 0x1f823c5c7ef0f15 0x1fbc3c847e18fde))) (q (q (w 0x1f5e3f787d68f23 0x7a217c42f003d 0xde400f437d86fa 0x1fbe460801e86f3) (w 0x7a413c92f003d 0xdec00f436f86de 0xdfe1bf801e86f7 0x7a214c429003d)) (q (w 0x249400f44338866 0x210648a801e9067 0x7a421c919003d 0x24fc00f48499276) (w 0x2136499801e9097 0x7a427c91d003d 0x248400f48519252 0x230647c801e90a7))))) (q (q (q (q (w 0x7a42fc85f003d 0x7421b401f9102 0x22064628436803b 0x10da009c013086d) (w 0x239444040198032 0x176e0fc85da886f 0x1fba075c1f701d5 0x238c41347ef83d2)) (q (w 0xdbe461836e904f 0x20421bfc1f906fd 0x7c4416481183e2 0x175e0f885d6905b) (w 0x203a409c1f11025 0x2364419480f83e2 0x210646488409067 0x2122421c8cd1085))) (q (q (w 0x23d4425484991e2 0x2136474884c9097 0x2142427c8d1109d 0x2354429485191ba) (w 0x220645e88c090a7 0x7a42cc85910bd 0x10ac4ed401f90f6 0x23061b88b4690bf)) (q (w 0x180a462c20315cd 0x152438587410ce2 0x23e638985030a0e 0xba248ac2030bdd) (w 0x2d4248cc2031456 0x190c4a3491d80fa 0xb7453249218c9a 0xbac100892585be)))) (q (q (q (w 0xe7c20a492985e2 0x24da497c4c10caa 0x26b40098019003a 0x24ee09182fc9267) (w 0x1a6449fc28f0e95 0x28ae16d82ea93b7 0x2b9e47d83bd1209 0x146c26f83bf0ef1)) (q (w 0x169c4054b478a2e 0x18ec4814b518b52 0x191c4a34b619216 0x276c3a34b6f8c76) (w 0x2dc6280845913b7 0x2dce47d86411205 0x2dd64cb864112a5 0x2dde323849d0da1))) (q (q (w 0x33a5bcc20305d1 0xe042844b7b8972 0x2c3c3758b7896fb 0xe4a5c0c31f16ff) (w 0x1b9c39c4b838fe2 0x13645314b858bd2 0x12641fd4a6389b6 0x291e52382ea970f)) (q (w 0x1d343a582851459 0x86c1108a64945b 0x2e2639287568437 0x9a25c5c2170481) (w 0x10925c6c2d3059e 0x52a5c7c48d092a 0x1c2429340db81b6 0x2e4610f8b408297)))))) (q (q (q (q (q (w 0x153c5c9c59f0b75 0x7b40f58240972b 0x1c9c2738a6e972f 0x22ac0e8886894df) (w 0x202c41c83189733 0x2e7622184fa9737 0x26525cfc2e305f9 0x13d25d0c6490c7e)) (q (w 0x1c5c5c44ba38a96 0x2e9e2a48a42974b 0x24f42f386711425 0x2ea61b883771246) (w 0x1a625d5c54b1725 0x1bca5d6c74908ba 0x2840d94baf8bbe 0x1d8c1a98ba49763))) (q (q (w 0x2ed610f86129767 0xf4c2064bb78baa 0x2eee22e874a9773 0x24ca5dec3cf0ea1) (w 0x284c3a5845d0aee 0x16245084bbf8e4a 0x2f0e10e82fe9783 0x26d400980191095)) (q (w 0x2f1e3b18b88978b 0xdb25e4c6710d91 0x12b40674bcb86a6 0x2f3604680810026) (w 0x1b225e7c4950b81 0x235a5e8c6610cc6 0x2f4e0f581f10bd2 0x2f560ed81c910ad)))) (q (q (q (w 0x28520cac1650329 0x19cc2f34bd7826a 0xddc491893917b3 0x1f641974bdb86e2) (w 0x2f7e184877d17bb 0x2f8633985591709 0x2f725f1c71d171d 0x95c3f44be58f8e)) (q (w 0x2f7a5f3c3050692 0x2f7e3a087390cce 0x2fa622d803f075d 0xc025f5c6670e71) (w 0x1c7c39e4bed868e 0x1d725f8c32517df 0xdc427a4bf38e2e 0x1d8c5094bf586ea))) (q (q (w 0x2f2a5fcc68f17ef 0xd2c1b64bfb8392 0x2f2e3b38bca97fb 0x2ffe166877d0fa1) (w 0x1482600c02f0bdd 0x1a0a601c71907aa 0xcfc3fd4c0584e6 0x301e1b8802f0726)) (q (w 0x17a2604c75f14c1 0x1d7c5d24c0b8cca 0xa6414b8300981b 0x304614c82fa981f) (w 0x90a5f5c66117d5 0x1d02609c1ed03d6 0xe3c3c14c1584de 0x7445e54c178cfa))))) (q (q (q (q (w 0x10ec54b87389833 0x7245e54c1b8cfa 0x307e0298612983b 0x308614d82971681) (w 0x183a611c5d50bd1 0x14460f4c2588e6 0x309e21d8392983f 0x2ff2602c43f1809)) (q (w 0x26d443a88b903a2 0xd0c17d4bfd91ea 0x30ae18683489853 0x179a616c6a90dc5) (w 0x8146004c2f8baa 0x110422385ee9803 0x24e43b689309863 0x1d8c3b689ba9867))) (q (q (w 0x30de2798c06986b 0x30d44dc87671381 0x30ee35487589873 0x194c61ec3d50c31) (w 0x19fc2f74c3f8d52 0x302e3308c0a9883 0x310e33f826f0e75 0xfe254bca970e75)) (q (w 0x1141bc4c458912 0x312639b85ee988f 0x310e33f8a6d1885 0x20ca625c02d0485) (w 0x3136009801d0032 0x14e260ac2731829 0x1aa43104c4f89c2 0x7cc6234c518e2e)))) (q (q (q (w 0x21d416b89ba988f 0x198433285e698a7 0x315e0a6818298ab 0x316628384570b2d) (w 0xdea62dc68f1425 0x10fc4e54c5d803a 0xb541b64c5f8876 0x1d9c1a981c916ba)) (q (w 0x202c41c868098c3 0xf34400880c98c7 0x319e38e873c98cb 0x31a632986a90c35) (w 0x740098019109d 0x1c2c30c4c6b92e6 0x194c1ea86a90a56 0x31be383875c98db))) (q (q (w 0x314463686191646 0x31461ea87190d52 0x13d20b6c16d0a75 0x273c5ae4c6d89b2) (w 0x273c5a54c718ece 0x2d2e3b382d505a2 0xfda639c3530eb1 0x17542f54c75871a)) (q (w 0x31463298c5098ef 0x184a63cc9d90a41 0x17543168b9108de 0x1aa45764c7b843e) (w 0x1aa45a58c7d8ca6 0x13846014c7f8ece 0x33c0d480c89807 0x194c1ea84128353)))))))) (q (q (q (q (q (q (q (w 0x12ac25b89329903 0x321639487489907 0xeba643c019188d 0x141428384570026) (w 0x322e1ab8b5c9913 0x2f125d1c4d91745 0x2eda5e2c9b5003a 0x1a943654c8d8c5a)) (q (w 0x324633986d0991f 0x1702649c4790991 0xb441344497892e 0x1d4c4da4c9585aa) (w 0xf3264bc66b0cde 0x19cc3c14c998ffe 0xf5c62e4c9b8ab2 0x644264c5d879e))) (q (q (w 0x170264ec9a9003a 0x1c7439c4c9f971e 0x328e1ea85229943 0xdec0fb8a77086d) (w 0xad41144a7786fe 0x176a652c61f0c32 0xe420545db8cda 0xecc2054ca78826)) (q (w 0x32ae15c86bc9953 0x1032656cba514c2 0x12e42064caf80ae 0x32ce040839d1963) (w 0x65a65ac4e906f9 0x16244f34cb78126 0x87c3524cb98d1a 0x32f623d86be9977)))) (q (q (q (w 0x2a2e1128a8b0d09 0x179a612c3b91849 0x245a65fc3850cfa 0x1fe441c4cc197ea) (w 0xdf2661c681072a 0xe3c4e54cc587ae 0x89c17f4cc78cfa 0x332e41e86849993)) (q (w 0xdcc1b883f11225 0x33401980ca999b 0x33462d285be999f 0x334e35486530c31) (w 0xf8a61fc717187d 0x185e30b8cd588fe 0x16da66bc0e702c9 0x10ac2ca4cd98932))) (q (q (w 0xcc04e45958b36 0x173a2cdc0cb019a 0x63404e4cdb8952 0x334141803b08be) (w 0x1a1c3a3403b818e 0x1c543548b4a813b 0x33761c483f6831b 0x17fa66fc12f0a49)) (q (w 0x1645934ce18ce2 0x2c9e34486e480b3 0x16fa671c7631561 0x127c3684ce58932) (w 0x33a603e837c99cf 0xe52675c123138d 0x6ca676c7730fe2 0x168c2db4cef815e))))) (q (q (q (q (w 0x2c0658089c299e3 0x149a679c5d90bf9 0x16344fc4cf589c2 0xafc3654cf7867a) (w 0x13842804cf98d3e 0x6cc0e4816299f7 0xe7c2804cfd836a 0x34062bf874c99ff)) (q (w 0x17a2681c38909f5 0x173a313c5d50c4e 0x14cc27b4d058982 0x7bc17d45338a5e) (w 0x18ec5ed4d0783da 0x1da449e4bdb9246 0x1412685c5cb1a13 0x2fd2686c5010086))) (q (q (w 0x3941b74d0f8ab2 0x344e35887589a23 0x34563ac82bb0365 0x344268bc351039a) (w 0x245c2828d118222 0xcf443f8a791a33 0x6ec5414d1b86ea 0x346c4fc893c9507)) (q (w 0x23dc49c85410a86 0xdc41ba84f89a37 0x19c410185ec9a3b 0x248c1bb83710e9a) (w 0x17b43b1893c8bdb 0x347407e887f067a 0x1c44387891711ee 0x17b62a089391a36)))) (q (q (q (w 0x2f6c49887671279 0x343c48b87130e5e 0x249c314860e9a37 0x24f43a9869f0d52) (w 0xddc1b98bdb1262 0x1c4c5edc9230e5e 0x1bd468d8d0f122e 0x346c6878d189a37)) (q (w 0x15142a185410bda 0x346616d86f28bdb 0x247c68dc1e51a15 0x17b62a089350bda) (w 0x347e08983a10a05 0xdc41b986471521 0x348e1cf89129a43 0xddc1b8863b0bcd))) (q (q (w 0x244c3238ccc9a4b 0x34963398d249a4f 0x27c61ba837313e1 0x1c5435a83d10c31) (w 0x34ae32185ea9a53 0x34b638a86a90ea5 0x57a697c4e113d9 0x17220e7c1d9039e)) (q (w 0x1a41f94d318952 0xdcc52280f1028a 0x19341fb43f386e2 0xdc41b98069148b) (w 0x34d635787589a67 0x73c07680e70a49 0x27c448d87170b9e 0xdba0e7ca4b113e)))))) (q (q (q (q (q (w 0x12bc69bc01d0026 0x173c23e81b29a73 0x34f62a48bf49a77 0x245a69fc9f1113d) (w 0x80c63b4d3d9a7a 0x17fc31b89231a83 0x1004203845d124e 0x2ef4293801d07aa)) (q (w 0x101e1b8892d0e2e 0x350e0eb81cd02bd 0x5140418d331225 0x29126a1c36f1a86) (w 0x24f2522c37106e6 0x162c00e8d45977a 0x149a6a3c4e1125a 0x101c49e4d498e32))) (q (q (w 0x13840b0825d041e 0x58647b8d47001e 0x244c0b08d2f1279 0x34aa0b0c069148a) (w 0x101e1bb83710406 0xe7c48980751489 0x101c49187130a0e 0x5840a281e110ba)) (q (w 0xdbc07384e111ee 0x344438985070756 0x248a0b0cd3d09c2 0x23dc0b08d2b880e) (w 0xa2c10741618bda 0x23e61cf88f89a8f 0x1a42838a451a45 0x7346a1814501da)))) (q (q (q (w 0x248c44f81170e26 0xdcc20389f10a32 0x291647b8d1106ea 0x17b469e81611236) (w 0x348e19e874c82c3 0x138428287131a55 0x23dc6888a451236 0x21fc2ad8cc0948b)) (q (w 0x245c0f281d7123e 0x14e638c85389a23 0x34ae1bb83731769 0x1d8c387833d0e95) (w 0x29e449c887f1a7b 0xdd4685891f1a1e 0x1bcc491893d0e36 0xdd447b82db080e))) (q (q (w 0x2914688891706ee 0x13e20b0c5ed02c2 0x12ec69c45ed81e2 0x34e61cf8506948b) (w 0x350e388858d0e9d 0x1d22654cca71951 0x352e38787250676 0x352a6a6c34305f9)) (q (w 0x1c6c3794d4b8d2a 0x5126a7c37706ea 0xce08681970066 0x35461ba83730a31) (w 0x24d26a9c1cb14a9 0x115c283416182c2 0x31642824d558a0a 0x355e1ed875098b3))))) (q (q (q (q (w 0x1d5a522c92d1489 0x173218dc31b062e 0x15f42814d5983be 0x148403185249ab7) (w 0x357e1ee85229abb 0x17f26b0c7330bcd 0x1842934d638d0e 0x359e09681b29acb)) (q (w 0x32ae3a98cab0ead 0xbaa6b4c1cd113d 0xc5c5014d6b81e2 0x31c0d980cd0506) (w 0x1a442e81cb0142 0x33341fb84870936 0xdc449688c306e6 0x1d9c49842839226))) (q (q (w 0x280e49e89131a42 0x158419581bd0301 0x43c47b885d10fe 0x6cc0a280a101e2) (w 0x227c08b8353039a 0x343c48b89f11aa2 0x24f43b1893900fa 0x24d40b08a03028e)) (q (w 0x280e3898d388303 0x13845e0c7111781 0x1ca42a28162999b 0x1c440878acc8a8b) (w 0x51269cc4e1159b 0x17b61b883750bda 0x4c46908a151225 0xdae1b581449adb)))) (q (q (q (w 0x35be1bb83751a31 0x24c26b8c32b05d5 0x246c49e87671ada 0x60649a81610302) (w 0x51419e805b146d 0x15242ad80f110fe 0x1c945fa84f91a22 0xdc41ba8d0f1272)) (q (w 0x28de27687170262 0x4c451b8a05122d 0x1c2451a4a37927a 0x60451b8160946b) (w 0xfcc03e8912946f 0x16c443f81c50bda 0x14542ad889f022e 0xdcc5fa89f11aa2))) (q (q (w 0xa0a1f9c91b06ea 0x4b403e89130c9a 0x162405580188507 0xd4c3a581b30a82) (w 0xc7c19589390e22 0xb6c6b782eb0e36 0x3c408788f710fe 0x734096892d028a)) (q (w 0xa0e49e8283122e 0x17b62a185410a09 0x34fa5fac1e10199 0x28dc48d83f30506) (w 0x6060c0893502c2 0x359a141c3d90821 0x5741a780a903a6 0x1dbc3a5831516ae))))))) (q (q (q (q (q (q (w 0x24b4461857f0e22 0x542a28181123e 0x1c3c04e415d82c2 0x347407e88f6813b) (w 0x5760ae891710fe 0x161c18ac76f0b95 0x60448f815d03b2 0xfce384874a82bb)) (q (w 0x1dbc51bc1e50b95 0x34fe0788a029a3b 0xbac087832b10fd 0x23dc48b8d6785b6) (w 0xdd40a280f109f2 0x354448d4d6d86e2 0x35b46b9c1170262 0x35c2699cd3303ca))) (q (q (w 0x23dc43f8d6d85b6 0x172a6bac0f1021e 0x29340af8d778b02 0x514096893d0ed2) (w 0x1f40f280151aea 0x620afcd331226 0x27fc2c281cf0952 0x7944968769149a)) (q (w 0x73e6998913127a 0x35cc6bac1150289 0x244c03e815f039e 0x3400a81e51a66) (w 0x73e25a85c882bf 0x33062a485811981 0x247c0ae815f1271 0x5760b089350302)))) (q (q (q (w 0x17420afc0191489 0x1394282416183ca 0x29163948c948303 0x249a699c0191a6d) (w 0x1a1c6424d2b9a56 0x12bc496815e990b 0x24b4699415f88a2 0xaae15586e09a67)) (q (w 0x51269bc1311abd 0x13945014d5f81e2 0x35e603481449ae7 0x35ee1b8837307ed) (w 0x342a592c70f1649 0x3f427c4cc19982 0x3302685c37106ea 0x245c685887f03be))) (q (q (w 0x1c4467b4cc191ee 0x35f60f285ce99ef 0x24c26bfc47b0eb1 0x121c0af84a91a4e) (w 0x57c68485ce82bf 0x15c42be8d3303ca 0x1d1a0afccc11a36 0x113c22985010e12)) (q (w 0x3c46b34cc18e22 0x346e041840c9a13 0x349e38c83d50c41 0x24d26b3c4e71ab9) (w 0x13a429c415f82be 0x12fc04980ce9b03 0x361625586e29b07 0x244a6c3c7990fb5))))) (q (q (q (q (w 0x57c48f8d211a8a 0x1b726a2c4e1126a 0x2c945ab82d10d66 0x230c16d8d4f1866) (w 0x24c4343872f125a 0x193c6954d8991ee 0x35144988d890c4a 0x34ae2c485771a66)) (q (w 0x248c49a840711ed 0x1d62695cd2b1a8b 0x5741a981b50906 0x227c49e81170ec6) (w 0x34ac48d89f11aa2 0x6d62c485771a66 0xdba695c1310a45 0xdba699c1310256))) (q (q (w 0x34cc29380ef07ae 0x81c54540ef82ba 0x17ac38f8b450c1e 0x107c1b986290de6) (w 0xdc449588bf06ea 0xb6c49a8d2506ee 0x1c6c3b38bda883f 0x107c49387150bba)) (q (w 0x35bc49e8d251262 0x101c49a492b926a 0x295e0888a569517 0x138438b85251a66) (w 0x1d9c3ab4bdb8e26 0x1c0c69f82ea9a4b 0x126c692832b1226 0x72c2e0887f10ba)))) (q (q (q (w 0xd4c0d781b7038a 0x27c46a8889f022e 0x247c0ae8bdb1236 0x1c6c16d854902be) (w 0x6d449c8d6f127a 0x21720daca8b1246 0x6dc0e585c1093e 0x227c08b8353035e)) (q (w 0x2f6c48d89f11aa2 0x24f40af891f02ba 0x2a2c49181b51262 0x27c46b441b58a92) (w 0x2a2c1a981ae9517 0x6d60da88f69517 0x2f6e0dc85a30b75 0x2ef2692c3e30a41))) (q (q (w 0x13d448b4d3f89c2 0xdc41ba8549036a 0x35a62ac84f4836b 0x14141d086fd01dd) (w 0x3be27081b50a06 0x23dc6878d09122d 0x34260af891f1272 0x140c1cf892b1245)) (q (w 0x343c48b8d09036a 0x57c48f893911ee 0xfc16b80ce9257 0x45c6a8891b1a66) (w 0x126c42e81e1028a 0xfc44988069090e 0x24ac4898d211af6 0x6d41b883730a06)))))) (q (q (q (q (q (w 0x57c48f8d0f122e 0x217668489351272 0x29cc1a187670ea9 0x1c54354861b042e) (w 0x248c38d85d9127a 0x19046b78931124e 0x247c47b8d210c6a 0x2174312893502be)) (q (w 0x34cc51d836e90bb 0x244c07781110212 0x343c48b84e110ba 0x3be0af891f1272) (w 0x249c1cf841f1245 0x3bc37a87190a02 0x343c48b81b509c2 0x57c48f893911ee))) (q (q (w 0x2a2a077c85d1226 0x27c46a8889f022e 0x3bc48d841f927a 0x57420f40ef82ba) (w 0x217608b82fe883f 0xb6c6a78c330e8d 0x1c3c39781b511ee 0x3bc6a289310d0e)) (q (w 0x248e1cf8cfa913f 0x3c4688833d0325 0xdd4685887f09f2 0x248c48b815d06e2) (w 0x247c44f8d211226 0x3bc387893502be 0x6d420f891b1a8a 0x139c29240ef91ee)))) (q (q (q (w 0x18046a385fa82bb 0x6d637d870b02bf 0x1d1a20fc1091ae5 0x1c3c39286870ebe) (w 0x15fc388850090ff 0x15fc3b089e6913f 0x249e144820e9227 0x102c65384590765)) (q (w 0x27c64f082fe9257 0x64009801d1085 0xf7c65a496192c2 0x28ee38c85230a4a) (w 0x2a2e083810d1085 0x1862619c4d70a31 0x1c641f04cb58e2a 0x109267dc61b0c3a))) (q (q (w 0x313a684c4470a5e 0x1c543104c4f8e32 0x1141074d0b8d52 0x2d262568b489a1f) (w 0x344607b80ff067d 0x58a54dc5591535 0x12d400c4317862e 0x278417e4d218952)) (q (w 0xc4e18982689a67 0x35163a58747051e 0x32764d480131939 0x1cec016833f1a11) (w 0x3426174873d05d6 0x351e2c585791939 0x248a492c92505d5 0x1c5c57d49238e26))))) (q (q (q (q (w 0x35460968a2e9a9f 0x294218bc3170359 0xca439e4a518656 0x267c1ea8af49adf) (w 0x18945b18b370c6e 0x28462be8a1095eb 0x1dfc5e1c1251785 0x14d44174d7b8f9a)) (q (w 0x362e13c87409b13 0x363615d84830d79 0x362e1948d8b05d1 0x49417f80550a31) (w 0x364623383ca9b1f 0x184a6c9c3b50a35 0x36560f881ed077a 0x234a6cbc3890bd5))) (q (q (w 0x176461f4d998ed2 0x367638c8ca49b37 0x367e0f781ed05fd 0x280a6d0c6990e91) (w 0x1c545584da389c2 0x1e2c03b4da58d52 0x30f62ec8c3c8f17 0x1d626d3c63711b5)) (q (w 0x52c3ae4da98d3e 0x7bc26b86f29b57 0x15644f44dad83e2 0x36be38a875693d3) (w 0x14aa6d8c5b711a5 0x19cc5e94db3822e 0x11e467d4bd391ae 0x1aa434e4db58c3a)))) (q (q (q (w 0xfa42db469d8ece 0xbbc19588789b6f 0x7ac0f780f1021e 0x19f41c942ef9176) (w 0x7ac00285eb0bd2 0x190c475439383e2 0x40c3cd87f70726 0x140f7832b05da)) (q (w 0xba445d81eb0012 0x7bc4638a0311ae 0xe4e17788bb03d6 0x36e6389839f0a11) (w 0x2f4e46b863b17a5 0xd226c2c6af1b09 0x1f8c68382ff0246 0x7bc0f681030f2e))) (q (q (w 0x94c1278009000a 0x7bc17682e90656 0x369a004c8bb03d6 0x114c2fd47e3831a) (w 0x1da42898db09b77 0xafc352836d0c26 0x7c40f686d10d92 0x236a6d8c8f3049e)) (q (w 0x1a1460e8611031a 0x105c62f8db111ce 0x1fa43f98831072a 0x73427a85e90fca) (w 0x1ccc43c88f30692 0xba45ac831f0e6a 0x7a40f781ed1b5a 0x7c40f5800511c2))))))))) (q (q (q (q (q (q (q (q (w 0x135c45d8253049e 0x1644c83430012 0xc7c47987e31839 0x7bc568887905d2) (w 0x22ec0f588e103d2 0x192447341f18012 0x341c1f3800503e2 0x23ac17f81231132)) (q (w 0x239a002c1ef03da 0x7c6463864703e2 0x14542d08d990ead 0x1fa41c18809076e) (w 0xd2446d84f50e2a 0x1c746ca873511e6 0x7c46d682e90e36 0x48c44c8005118e))) (q (q (w 0x23ac68382ff0686 0x93c0f581ef03da 0x22ec46f88bf04a6 0x2aba002c00909ae) (w 0xc7c52140098a92 0x22ec0f58a2083e3 0x11841488698849f 0x1d340cb870f04a7)) (q (w 0x20c63ff83ca8fc7 0x2f3a45fc1bf0b7d 0x2c9446b48df8aae 0x2abe324864311ce) (w 0x2b825e7c7090a11 0xc7c1744ae181e2 0x7bc0e6836d1b2b 0xafc1a188bb03d6)))) (q (q (q (w 0x48c44c8d07172e 0x36660f781ed05fe 0x239a6d6c6b116ad 0xdb43248aaf148a) (w 0x7a46cc82e9063e 0xd0c45d81eb11c2 0x48c44c81cd1a0e 0x23bc0f781ed05fe)) (q (w 0xdaa44cc8eb000a 0x3c43248c1300d2 0x23bc3b688e7049e 0x45c44c88eb000a) (w 0x160f781ed05fe 0x1c442bf83f316a9 0xfce2bf8d1c849f 0x367a44cc3b50821))) (q (q (w 0xc7c5d34a45822e 0xe8c0418410955f 0x2e9e0958d8096ab 0x2d545d38d2b0fdd) (w 0x1fbe00288cf07aa 0x304a5aac1311429 0x11ec3604d2b80d2 0x231a6c0c6dd0dca)) (q (w 0x190c32688d70fde 0x3c417647ef91d6 0x145d288ce918f 0x7b4539834311e6) (w 0x13844f948d79176 0x367e02283ac9b33 0xafc6d8c1d706d9 0x28e26dec343063e))))) (q (q (q (q (w 0x12ec0b04a39867a 0x235e46b88ee9b7f 0x2fa2477cdbd1a0d 0x14140cb85030e26) (w 0x6346d38b9697d3 0xd0c18f836d057e 0x7a40f78d0705d2 0x22ec47581eb11c2)) (q (w 0x44462c41e991e6 0x75c52d887891c3 0x22ec0f581ef03d2 0x13841c941e991ae) (w 0xe4e00288cf1196 0xba432488ef0481 0x2b4443c81eb03da 0x7bc45d81e911ce))) (q (q (w 0xfea0f6c8eb11ae 0x75c1c0814500d2 0xcac38988790a0e 0xbbc5e984990c8e) (w 0x7bc522839305d2 0x7a447388bb03d6 0x233c27088eb11ae 0x160f688cb000a)) (q (w 0x3c40a286491a55 0x22ec0f58a451442 0x79447581e911ce 0x236a002c00511a6) (w 0x23ac31286370fde 0x1a4522836a83d3 0x1417680f11826 0x7a40f588bb03de)))) (q (q (q (w 0x7a61bb882c800b 0x20420f5c377101d 0xddc2eb41ed86ee 0xbbe1bb881283df) (w 0x352a1c9c6c71809 0x1d7c6d245d78ec6 0x203e3b68a388fdf 0x2d02408c6291689)) (q (w 0xb5c60c48138c52 0x21e63898cfe905b 0x321245dc4511981 0x15dc42f48cb8e1e) (w 0x233e3148c2290bf 0x2bd2469c563198d 0x1c445df48d78c92 0x239e3308b9a91b7))) (q (q (w 0x32b2475c71518fd 0x18ec5ec48ef8e2e 0x28e63168b9091e7 0x310a522c62d18ed) (w 0x109c2684a5b84da 0x1c0431044d189a6 0x10b447544d38c3a 0x18862b18c168c3b)) (q (w 0x317a475c43d1835 0x190c4c64af58ac6 0x80c5104b418c6e 0x152c2ab8424968b) (w 0x2e5e00e8c869723 0x24525cdc6291a81 0x190448c8a85155e 0x94e1298196955f)))))) (q (q (q (q (q (w 0x307c5324bbf8e9a 0xba414c830501a6 0x29cc17f824105da 0x2996002821f05b6) (w 0x2994120826f05d1 0xbb2532c21f05b6 0x3bc16d8a650046 0x18b45e9c24314cb)) (q (w 0x2f6610185d5043e 0x2992602ca390cc6 0x18b41218a390cc6 0x1a12532c5d5043e) (w 0x20fc33187c90cee 0x8241764c13800a 0x305e0028cec8413 0xbfa60cc76114c1))) (q (q (w 0x11643a64c1b843e 0x317e22b8d9e9887 0x31de182830705f5 0xa6c14c8a930c21) (w 0x1142fb83ae9527 0xef430745f79aaa 0x2df2642c5d518ff 0x321e28a83f109aa)) (q (w 0x32b639287631b5d 0x171a626c9911899 0x161c5df4cc18982 0x1d8c6914cc7867a) (w 0x13042c08d5899db 0x4ac4254d078ee2 0x3408a4d238262 0x20842d54d2b802a)))) (q (q (q (w 0xef428c4d4b8f96 0xe1433a85e69b3f 0x139c2954da58dda 0x154427a4da78e2e) (w 0xcfc60b8daf884a 0xb8c17f4dbd800a 0x2a3427a4dc1823a 0xa843524dc38ac6)) (q (w 0x1dcc3cb81009b8b 0x11a41fc4dc7800a 0x82a53dc3b714f6 0xb1c2534dc984da) (w 0x126c2e044a78592 0x22e42d1897a9b97 0x264c320894e9b9b 0x1adc3ae4b6f96de))) (q (q (w 0x29b65368b0e9b9f 0x374642b81bd10ed 0x37440dc81bb10a9 0x188c3358af89ba3) (w 0x7442c4af98e2a 0x21b643680190026 0x374e08e81251b8d 0x375625d85850b99)) (q (w 0x375e14b82a10d9d 0x24526ecc3530ead 0x19cc5c288c509e6 0x239a6edc2030c86) (w 0x377636486cf04e6 0x64c15b828d0625 0xade0d78a1d0322 0xbf417d8051024d))))) (q (q (q (q (w 0x15c02d85228627 0x1c641ea8afa80b7 0x377e40383ca943b 0x14226f0c64107e1) (w 0x16ea6f1c6f90e16 0x24a26f2c5bf087a 0x1410d4929800a 0x1dce00287728437)) (q (w 0x1dda005c0050015 0x145314777800a 0xcfe002833e94c7 0x1dfa3bcc0050ef1) (w 0x143e6477f800a 0x1f3e00287ce8f9b 0x1df23e4c0050f91 0x143e2477d800a))) (q (q (w 0x95e00282568f8b 0x2f7a5a3c005168d 0x145124bdf800a 0x2ffe0028bfe944b) (w 0x301a61bc005186d 0x145f34c07800a 0x2496002892497cf 0x3442684c0051a11)) (q (w 0x146bd4d11800a 0x35ee2448a24800b 0x379e083810d126d 0x30f26f4c8091039) (w 0x1dfc3e64c3d8ca2 0x37b63bc883e9bd7 0x1b7a6f7c20312d9 0x1e1a140c28b0502)))) (q (q (q (w 0x126436746df8ee6 0x4c00c88529be3 0x10926f9c983003a 0x37de2338df5867e) (w 0x37e624483b707e1 0x18426fdc1db06d9 0x310a6fec2ff0dde 0x1c9c2c94c4388ae)) (q (w 0xbb26ffc7490e9a 0x36b46714e018406 0x2ac437a87469b5b 0xa3c0cb4e038e4a) (w 0x150c0b14e058522 0x16c0a240ed81da 0x206c2b545438262 0xf8c291456b8f8e))) (q (q (w 0x2e3404780c49c0f 0xa141b64e0980fe 0xbac4884e0b851e 0x383e39e86eb1c1b) (w 0xef41df8d1103d9 0x384e0698dc69c23 0x38562d0859d1019 0x385e2b380fd1579)) (q (w 0x3d470cc3831be9 0x135c57484f501f6 0x140a574c3bf076e 0x103270dc3a10222) (w 0x38761d08503006a 0x2c424e6c2031399 0x85c3114b11842e 0x17f468785fa9c3f))))))) (q (q (q (q (q (q (w 0x388e0788a209c43 0x1862712c64f0c35 0xf2a713c61b00ca 0x29ca714c80d1002) (w 0x7ec57e4e2b843e 0x38be0de85c09c5b 0x91a718c21f0489 0x19ac3ac4e3380ea)) (q (w 0xda41ad89b51c6b 0x180c1cf865a9c6f 0x1c4c33686690bfa 0x38ee33d8a249c73) (w 0xfc271ec3b51021 0x77c2cc4e3f877a 0x1d522ccc5c70b9e 0xcfc6ef45c78e2a))) (q (q (w 0x264437a85fc9c83 0x85c0fd82030c36 0x19a43358245048e 0x3c45154e438cda) (w 0x391e08e85169c8b 0x33f2724c71519c5 0x392e00a806300be 0x54030805d19f9)) (q (w 0x3936030822880bb 0x10e02180e506f5 0x514086810706f5 0x138468640e583aa) (w 0x1422727c57f0e22 0xb9c27d4b1d963a 0x204428983009ca3 0x9d413e85e89ca7)))) (q (q (q (w 0x19bc38b87529cab 0xb7c10d4e578cd6 0x1c4c2fe4e5985ba 0xf2419f88069cb7) (w 0x397e1c48d409cbb 0x1da580c3bd1601 0x49458c46df8dbe 0x87c5804b19878e)) (q (w 0x1c742a887389603 0x357e08b8d5e9cc3 0x398e26b89c709ee 0x3592732c12f0a45) (w 0x1f3c4234d6580ca 0x39a63518a249ccf 0x39ae33982030c4d 0xf8a736c3811629))) (q (q (w 0x7ec3014e6f80be 0x39ce020820e9ce3 0x31b273ac2dd05d1 0x184a73bc3890aa2) (w 0xe442f54e798436 0xf1c4084e7b840a 0x11042e04e7d8442 0x172273fc49107f6)) (q (w 0x8743bc4e818986 0x87c4f84e838f92 0x1c7429787389d0b 0x1c7c191873a9d0f) (w 0x1b3c13986c89d13 0x3a362ab85c09d17 0x370a747c7690eb1 0xc7c7224dc389ae))))) (q (q (q (q (w 0xe601c85029d23 0x3542749c113157d 0x1bec2924e9580f2 0x3a6638c8ad49d2f) (w 0xd0c1a989e51161 0x87c09182fe9d37 0x19ac74d87589d3b 0x26d44c189090ed2)) (q (w 0x25cc3b48e569d3f 0x260e4c189b51d3e 0x246272bc26d05d1 0x87c6e04e9f8712) (w 0x3a8e03a83f89d43 0x2be2752c6f50c45 0x97c10b82f91b26 0x97e336826711ca))) (q (q (w 0x2672133c55d092d 0xbf412fc21f04be 0x168c09189f113c2 0x38e44c844979306) (w 0xba42c981fb0406 0xdb4701831f067a 0x10b433587631c92 0x16bc71b8669086a)) (q (w 0x4943bc442d9306 0x1b3c24f86de886b 0x23964c1892d1be2 0x260c2b085590205) (w 0x16dc5f1873c95f3 0x1dcc19f879715f2 0x197c6e089f1024a 0x253257cc983125a)))) (q (q (q (w 0x188c32883b5151e 0x8bc4ce8e430e2a 0x2be410b821f0462 0xba45bf82011322) (w 0x26d4336866b1456 0x19b64c1890905b6 0x914120820111c9 0x27c416182a5024a)) (q (w 0x197c12f8be71b82 0x97e4da8909092e 0x804165806f048d 0x1f343d8877f037e) (w 0x49408e82190f8a 0xcac12f82fd05f6 0x197c33683230652 0x242424b82db125a))) (q (q (w 0x2f9c68448e5936a 0x185437382a5129b 0x370417f85130c26 0x2674715821f1632) (w 0x16cc3ae8d8b0e2a 0x19ac33788e50b42 0x125c16d892d0cbe 0x23964c189b51212)) (q (w 0xca412f86050f9d 0x153424684250646 0x16ec2df8de50cda 0x242416d892d0cbe) (w 0x2b644a6425f9306 0x184c30a86e7054a 0x2c646e082ff0a26 0x1c544ce8e2b043e)))))) (q (q (q (q (q (w 0x239412f85a10eba 0x3a6c0e6842d1362 0x197c335866f1352 0x125c45882db125a) (w 0x97e4da89831212 0x242474d87671c69 0x1d2212fc25f136a 0x89c58c442d8dea)) (q (w 0xa741528610892f 0x29cc11782e88c0b 0xc4c00587a08cbf 0x22c63b389b48cdb) (w 0x2396164827d0da1 0x24b610185d517a5 0x28324c1c54919b1 0x19bc5f949918712))) (q (q (w 0x26d412f89730cd6 0x1c641af8c968cdf 0x25cc1a18e2b133a 0x97e484866f04be) (w 0x17f2337c05f0359 0x3fc3bc49098e1e 0x26a445886dc92e7 0x38dc334866b0c92)) (q (w 0x97e4d6825f0c4a 0xf2c02780550489 0x11cc23486ce8cd3 0x22c60298e128cd7) (w 0x3bc26b89c70a2a 0x8c1028246933b 0x26b6092833e9353 0x31b24d8cc1709e9)))) (q (q (q (w 0x1fec21283950a5e 0x9140258c32936b 0x36ba506c221078e 0x1bca57cc7fb072a) (w 0x20742b64bd38a62 0x10842b648099012 0x325e6c8851497c7 0x16aa684c55118cd)) (q (w 0x39dc1e54d939046 0x13d26d7c807084a 0x198c6fa4e03871e 0x38d610f8a391b82) (w 0x54c2618d2113ad 0x28a40d785cd0eb2 0x130e12f81d30ed2 0x90a2e6c46d0f8d))) (q (q (w 0x1f941a44e3780aa 0x32b61a98cac9c73 0x269a721c71f0e75 0xafc1b64e778d92) (w 0x1c8e39186f29d37 0x87c7188dc90485 0x3a9e3bf8e410f82 0x912754c26f0da1)) (q (w 0x2f7a755c2431b92 0x2f7e36882c3182a 0x305a756c2a50691 0xd22757c02707d6) (w 0x1f943ef832f0492 0x1f72758c7770efe 0x9bc12bc33104ae 0x3ace00e88808fbb))))) (q (q (q (q (w 0x318475ac33916b9 0x4c00c8eb298c3 0x34840098eb29d6f 0x194c260840a9d67) (w 0x240468e890e9d73 0x130e1a984c29d77 0x28f475ec9ff1221 0x13dc2a48ebf9202)) (q (w 0x902761c4d71d83 0xc41214ec58416 0x3abc1de821f182e 0xe2c1db8df49d8f) (w 0x3b2e16584a29d93 0x21f444e84c311f5 0x1bca261c9011222 0x1b244854ecd8612))) (q (q (w 0xdb4233846f0daa 0xcfc1a98b9119c6 0x1bd4675811d113a 0x75c19e874b0ce2) (w 0x21f4392876319da 0x3bc1c8890f1222 0x135c28a80530a92 0x1b562ad8559138e)) (q (w 0x6fc18c88370f69 0x1c9469e47b58d92 0x2444481887d106f 0x15642a486d5121e) (w 0x13e476189070ab6 0x37d236ac4d709ee 0x34f607d85530aca 0x91a625c0231895)))) (q (q (q (w 0x1bca761c023005a 0x342a767c6670cca 0x11bc3644ed18ca6 0x3b563388ed388ce) (w 0x1f2276bc3830849 0x9cc1234ed98582 0x246413e83309db7 0xe4c1234edd8bde)) (q (w 0x336c2b98eb69dbf 0x17745448ebb160e 0x240451e876f0e5e 0x2f436f4eb784be) (w 0x9ec771c2471dc3 0x2aba13dc0ef04de 0x270c5354aaf8712 0x1f841984ee5938a))) (q (q (w 0x9bc1204ee79722 0x91415086cc9dd3 0x176465a4eeb8586 0xe52776c64f0d52) (w 0x20743e387f7076e 0x1fde220856d1036 0xef440ec80b03d1 0xf0c0f74eef876e)) (q (w 0x3bbc1ca8a6b0fe2 0x11043fb87350de6 0x1dc25080bc83df 0x1c8a05ec2450d96) (w 0x1c8e1db8eef1016 0x3bc616482c30f91 0x2032779c4470631 0x3b6277ac5630aa2)))))))) (q (q (q (q (q (q (q (w 0x19542ff4ed9858e 0x1b7c1214ef78d0e 0x1de43e48ed9052e 0xc8c73a4ef981de) (w 0x1c7c192873e9ceb 0x2a2475c8904864b 0x3bee1c089011216 0xb325f1c41717c5)) (q (w 0x3bfe2508efd8172 0x3b2e77f8ecb0d91 0x902770cee10489 0x3bfe077821b1df2) (w 0x2464720873717c5 0x3f427989151a82 0x3c06688881f01fe 0xb32770c0ef1dc1))) (q (q (w 0x2f4a781c0b90d92 0x80c2208ec903d2 0x3b3c51084f709f2 0x2f4e1de84d705b6) (w 0x29cc782c23107f5 0x3c2610c87c89e0f 0x13dc27c8441182d 0x105c5f189b09e17)) (q (w 0x3c36184882e9363 0xcf444b4f0f8a62 0x1c3c3a286029e23 0x31dc77882408e8b) (w 0x3c5610c82409e27 0x3c5e07f82011441 0x135c5a28bd31e15 0x3c1a78ccf170efe)))) (q (q (q (w 0x15b4417843d061a 0x3f440f84f30a62 0x29cc14c82449e0f 0x109439080050432) (w 0x3c1c27a83eb0706 0xedc16d84d703fa 0x9bc1f582469e0f 0xc24787833109ea)) (q (w 0xb6c26b8f0705d2 0x3b5c27a4f0781fa 0x1bcc7838ef50e3a 0x135c16d8ecf1c22) (w 0x91a76bc3b70fb6 0xe4c1fd4b099612 0x31dc3528b09046a 0x9f476e868304a2))) (q (q (w 0x3a7c48a8ef51862 0x3b5c1018389150a 0xb6c76783b7077a 0xcfc423883b09ae) (w 0x3f478b87790fb6 0xe4e08e81251e32 0x26c619f881f1361 0x3b8205ec08b0179)) (q (w 0x2f4584c449087a 0xcfc40c829f054a 0x1ddc3c487790f1e 0x182405e4e9f81de) (w 0x27c1868b090de6 0x20647678e9f000a 0x1de43ca878f067e 0x390410f87770f12))))) (q (q (q (q (w 0x22c76540bd81de 0x112421e8f028f13 0xc3437986090f12 0x2a4c11c8005013e) (w 0x20647678ef3017a 0x1e543c7833f1076 0x704720821f0fa6 0x2f607787790f66)) (q (w 0x1b22224c2a3013d 0xc3416686f30c12 0x2a4c11c80050172 0x10ec22184451dc2) (w 0x70405e84f5182e 0x1ecc16d8ecf03fa 0x38ac224821f0fa6 0x135c07e89b11c82))) (q (q (w 0x2f607787790f2a 0x11261378c771df1 0x87c05e824105d2 0x3b3c07789b11c82) (w 0x2f607e84d705b6 0x3bf2304c0ef1dc5 0x1b24584c609046a 0x3a7e18486f30bbe)) (q (w 0x22c198825118ee 0xe3c237847104f6 0x13d47208d910382 0x80c7808a6505d2) (w 0x201c26b82db017a 0x1f4c3d9878f067e 0x3f407787790fb6 0x1c7c7848ee0817b)))) (q (q (q (w 0x105c23886f30116 0x3b3c7208d9103d2 0x1e3c19f88070efe 0x1d02765c0ef0ef2) (w 0x36f427a8edd8886 0x1f22771c7791dea 0x1c7c5398ef38532 0x7a476586f3045e)) (q (w 0x7f41738ee30786 0x1de426b82db1d9e 0x3bf607e80ef0efe 0xca477c8eff1d95) (w 0x70477e82e90646 0x1ecc26b82db1d9e 0x3b2e07e80ef0ef2 0x7042388ef90c11))) (q (q (w 0x39046c8808b0646 0x299446982e91b16 0x2f476582031e02 0x1ecc78c80fd0726) (w 0xcfc3bc88070f1e 0x135c16d8ecf1e2e 0x494091811d01de 0x13d47678d3c817b)) (q (w 0x91c12083eb05ee 0x2a1462a8d3c8727 0x6dc7314c558712 0x13d460b843b1dc2) (w 0x27c69e821f00d2 0x14540918e411d4e 0x1de43ca899d09ae 0x3bc4e38125023a)))))) (q (q (q (q (q (w 0x3b2e38a8dd89cc7 0x1f2277ec89d120a 0xb8417a82f7054e 0x2f475b890e9e03) (w 0x1a1451c4eb78a2a 0x3c0e19f88471c82 0x3c1e17d830d0de5 0x3c26170822f0bc6)) (q (w 0x1c742f2816d0e7d 0x390410f8e350482 0xf0c77d4f198a2a 0x47428a83b51e32) (w 0x177407789c7024a 0x26742b384f50c42 0x30847814efb89ae 0xc3c0c14f039c82))) (q (q (w 0x2ec17b86f30386 0x13d41f583e91d56 0x924126809f1a7a 0xe4c105827504ee) (w 0x1de43d987a90f2a 0x936077877f0f82 0x9bc13881c30305 0xc3c39087c91db2)) (q (w 0x3aac10c82f70de6 0x13d41f583831d92 0x7a412689071a7a 0x267409183b7077a) (w 0x135c28a80bd0daa 0x1f043bc87b30f52 0x494077811d0efe 0x924762424d938e)))) (q (q (q (w 0x11147208e63043e 0x145460b8417083a 0x4743bf87c109ae 0x9c64e3812501de) (w 0x82c379824b105d 0x3b8430481e905ee 0x34f423384710786 0x5f42a98175120e)) (q (w 0x135c28a827109ea 0x1dfc3e0833f133a 0x271c09280ef023a 0xbec185818282fb) (w 0x2d476c82e118ee 0x3904753821f0dbe 0x13cc60b8417088a 0x3b2a05ac0ef0ef2))) (q (q (w 0x241448787250ed2 0x34f41e18911113a 0x241c48080b509ea 0x474077824d02fa) (w 0x1b544ce81250246 0x271c26b8515017a 0x342438e816c82fb 0x3b120b6c56709ae)) (q (w 0x19a4771821f065a 0x2ba460b80b5082e 0x159c27a8beb02da 0x2f436a899d02fa) (w 0xcfc40384d70a2a 0x3bc08e877f0f82 0x31520bec9c7024a 0x3ada126c4d7076e))))) (q (q (q (q (w 0x9c60be89c709ae 0x1b143e48f09119d 0x28e461082c90cc6 0xc3e3bc8e411e06) (w 0x152448089fd1d79 0x2f4091827109ea 0x9c64e384d70a2a 0x119c12686cf1df5)) (q (w 0x159c5f5842508de 0x4740778125067e 0x234c4ce816d138e 0x1ce21c9c4d70a2a) (w 0x1e5617d85538dd6 0x3be410c82990bca 0x30547788ed917fe 0x13d45f58bf10726))) (q (q (w 0x5f412682710ace 0x474077899d0ef2 0x145405e86d5024a 0x24420bec9c709ae) (w 0x24044fe824d93a2 0xbc27a85490246 0x145405e86d502fa 0xfec24384d7138e)) (q (w 0x1b540be8023005e 0x135c4e38515017a 0x3ec09181170986 0x5f401784f50a92) (w 0x271c28a80bd0daa 0x20dc4d740bd89ae 0x5f64d9888f131e 0xbaa138cdb709e9)))) (q (q (q (w 0x3b2416f87231d9a 0x3b3a1c9c4d71dde 0xe4c27c44c385b6 0x152c2ab8b911a22) (w 0x130c13883b709ae 0x271c28a805301de 0x1564138472389ae 0x9c626b85150e46)) (q (w 0x3b3c3798ee503d1 0x7f43f083310612 0xbac17687fb0ff2 0x1c8e00182df072a) (w 0x13cc3918f17182d 0x14540298a7901de 0x152c13889c709ae 0x2ec45f47238aae))) (q (q (w 0xba4539808b0462 0x20bc787830d0496 0x7a416d81230de6 0x1dfc4e2846708e2) (w 0x34c3bc87b30f1e 0x11c6077851500a6 0x20bc787830d0cbd 0x11c40f482db0de6)) (q (w 0x1dfc0be8b91138a 0x13e406980ff1a22 0x15242a585570e46 0x14540298a7901de) (w 0x220a238c9c709ae 0x197e77b8b25067a 0xcf41b68a871929 0x23644c9888b1156))))))) (q (q (q (q (q (q (w 0x10ec2db472384be 0x13d406980ff182e 0x14c077847109ee 0x9c44e384d70a2a) (w 0x10ec57c4471817a 0x16dc07f8d1108ce 0x156427b84f517d6 0x1454029827108e2)) (q (w 0x2f407784d7138e 0x243c43f890a84e3 0x16fa238c9111206 0x38a4233846f0f6a) (w 0x11c416482cb170e 0x90c28a8123043e 0x4011802d048e 0x3bc26b89c7133a))) (q (q (w 0x1b5427985570a96 0x15642a4817d04e2 0x1b7a0bec0bd0ab6 0x10ec75385b9037a) (w 0x36dc0778c17082e 0x14540178053133a 0x135c4e380d309ea 0x5f413886d5017a)) (q (w 0x145401788b082fb 0x3bc26b89c709ea 0x1de43ed833084e3 0xe4413e82df05ba) (w 0x231417682f10ab2 0x29e407784f709f2 0x48c0df47a98406 0x1a0c2df86cf0596)))) (q (q (q (w 0x2464233846f04fa 0x155c2798b91122a 0x1ecc688883b14f2 0x3fc07b80ef0ef2) (w 0x14544e380530f52 0x1ed61018c0b09ae 0x63c057800d0135 0x237413481510356)) (q (w 0x307440782d505a2 0x3b44456888d06a6 0x163c64e41ab84be 0x1f864488bbf0af6) (w 0x228c41bc3530fdd 0x31dc76c488f9292 0x6ac44748b18482 0x2f142bd8ace8357))) (q (q (w 0x6ac44b88b9101e 0x3b444d141ab8fc2 0x6ac4e089b916da 0x6fc05988b1042e) (w 0xc7c23285b9036e 0x29941748e411b22 0x177461c82db0246 0x3c41da8a79022e)) (q (w 0x1de43d98d11100e 0x1ea407f80f701de 0x302c28a89c700a6 0x1ed427a8a850406) (w 0x6ae0be84d7017a 0x364436f8edf119d 0x2a140d585b7093e 0x3dc07f82030f6a))))) (q (q (q (q (w 0x1ea4688883b100e 0x14c07780bd02fa 0x6ae4e384d70a2a 0x3bfc21283231a11) (w 0x16dc33f84671b22 0x15644698b85150a 0x344407b88070356 0x145402987a901fe)) (q (w 0x135c10189c71816 0x6ae0be80bd01de 0x243c3d4cced1221 0x2674600867110fa) (w 0x5f405e85490ab6 0x22723dac1ab0daa 0x1f86482890b106e 0x364436f830f1c61))) (q (q (w 0x16ec2db81bd08ce 0xe444ce833f100e 0x3bc3da8a8509ea 0x1b54069817d017a) (w 0x135c28a80530356 0x5b46fb430f938e 0x13d413885b70722 0xc3c2ac88d317d6)) (q (w 0x271c069851500a6 0x5f405e80ef09ae 0xe4a05ec1ab0daa 0xefc764416d877e) (w 0x484688417d8706 0xe0c0be84250a32 0x16a42d380f709ae 0x9c60278e368357)))) (q (q (q (w 0x144187c04b0485 0x249a138c2710a32 0x119e3018393807a 0x1b563b1876f1315) (w 0x1ed60fe832705e1 0x206c28c811d0ee5 0x1fde220856d0fee 0x7a2070c11d01c1)) (q (w 0x86437984730c2a 0x144158bd3084a 0x2c3bf8f0b067e 0x3c5c190817101c2) (w 0xbac2998d8f1d9e 0x13dc27c844105b6 0x5c651081fd09ae 0x1de40b6811d0a31))) (q (q (w 0x1fdc2d08e1514d6 0x13e4299844102e2 0x363c7678f1709ee 0x39020b6c4d705b6) (w 0x1fde17f8171843e 0x48c2d481ab0a32 0x6ae07b82db09ae 0x38ac30a82a50d09)) (q (w 0x1bcc70881e9043e 0x108420d8535136a 0x211c26b82db1d9e 0x1bcc186882e900f) (w 0xb6c539861503da 0xba478686f2901f 0x203c10f823103da 0x11a423989b107f2)))))) (q (q (q (q (q (w 0x20a416d85ab08da 0x26643878600901f 0x262240dc6d50eb2 0x7ec40d89c11d1e) (w 0x1a8c1a48c7705d2 0x196c30a83430d3e 0x7a4303821f1c56 0x1b0c1f38e110ba6)) (q (w 0x14d440389b50de6 0x3f440784210836 0x2c3f4877f1a22 0x3b3c0d5838101ee) (w 0x108607784d705b6 0x146417f8ed702e1 0xb6c26b880f0246 0x3dc3bc8d1101fa))) (q (q (w 0x108427a852f17c6 0x5b4688881f01fa 0xb6c6c78f17017a 0x1fda0b8c0ef09ae) (w 0xd4c39144218a26 0x1c8e45589991732 0x2cec4dd8cad133d 0x197e08b87230cbe)) (q (w 0x268c1a986a90b8d 0x197c4e089b916ce 0x8bc05d86cd1872 0xba453981fb0462) (w 0xc2418686a5013e 0x1bcc38d882f04a2 0x2ee42382db03da 0x237c36882cb037d)))) (q (q (q (w 0x38ac30a82a50d0a 0x108428c80bb043e 0xe0c21d8443088a 0x38545c884f50702) (w 0x5c42d185a10b3a 0x1de442387af0f26 0x3dc68887730eee 0x2f4077816d01fa)) (q (w 0xb6c6c78ecf1e2e 0x8d43c440bb89ae 0x128413d808b0c12 0x3bc3b987d10f1a) (w 0x128c16586ca82db 0x371404f816d0d92 0x1e4c1018a650432 0x7041c4838f0eee))) (q (q (w 0x27e07787730f5e 0x5b610184490f09 0x14d437985df013d 0x211c40c80ef084a) (w 0x3b3c1c4816d071e 0xcc204fc4d705b6 0x11cc13d808b1d3e 0x86404f846908ea)) (q (w 0xe3c0d581c102da 0x135c16d8ecf0712 0x1e3468880fd0406 0x1dcc3ec87d10f5e) (w 0x15b204fc0ef01ee 0x13d20b6cc310a5e 0x80c26b816d013e 0x3bc688881f01fa))))) (q (q (q (q (w 0x38545c88e02813f 0x34443bc809f0b42 0x80c51082e901ee 0x3c5c7678d8f0176) (w 0x2f407784d705b6 0x2ee3358680813f 0xcfc410811b0b55 0xfe208dc4250f96)) (q (w 0x7b41ca86150462 0x1aa4712416d8ff6 0xfda0b8c7150bb2 0x5b2184c3bf00da) (w 0x4742348473067e 0x7bc37985190236 0xbac2ac85630e6a 0x13dc27c8a210a66))) (q (q (w 0x363c7678f1716b2 0x3b8208dc4d705b6 0x1410c8a730532 0x1e3416d81fd0116) (w 0xba20b6c0ef0ee6 0x1bcc38f816d0e6a 0xfc40e08b0303da 0x11a423a84730b52)) (q (w 0x13cc2b18ef508da 0x34447678b590ab2 0x3dc3b987af0ef2 0x135c16d8d8f0236) (w 0x3c4a0b6cf1701de 0x7b4684821f05ce 0x1dfc29a88070de6 0x344478b80f70ef2)))) (q (q (q (w 0xb6c7678d8f0236 0x3c543e641ef89ae 0x6fc17383231db2 0x110c2e08d8b0e82) (w 0x3bc21285ab0876 0x1d02198c82905b6 0xba40fe82390176 0x90205dc41705b6)) (q (w 0x1f3410c8a730532 0x1c7c05d82e70652 0xfe458181ed0de6 0x11b42348473072a) (w 0x6ac0f78331082e 0x20ec3d7816d09ea 0x1dcc3bf87790ff6 0x3bc08d80f71a22))) (q (q (w 0x3c5c04f8b59017a 0x135c16d8d8f1d9e 0x1e1414c8a728177 0xca43bf87cd0432) (w 0x288417480f70646 0x3b3c6c780bb0406 0x135c04f82db1e2e 0x9e4123409f81de)) (q (w 0x46e3fc87c08177 0x1441fc8eab072a 0x11b423485190096 0x14428c416d8002) (w 0x1f041df806d1d56 0x40b6880b14d6 0x14641e386688003 0x9c418481211b92)))))))))) (q (w 0x1ffc07a80fb1a7a 0x202c3e588090f82 0x37d2090c4f309ae 0x6ae2d385a90002) (w 0x2b9c0f7c69f1605 0xd4c38a8759120a 0xcc63b787251bb2 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1182081069604039135981493385828325281789018119),(2,2150150839503328792265445863473156),(4,121509256011858),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(25,8117414157133615906949),(28,990909025943101573),(29,66800826099900788803485832),(33,7342691439533838475398),(44,9076843046387410083975),(45,14429528199),(46,8043636202332354764935),(78,9445872513900143747292),(79,544992735355641909),(90,79328117737018381941495167344499618564706482549473284),(93,490949537209622536),(94,544992735825420373),(109,10404368998033204142103),(112,3210102791484442050579),(114,60150036978055297937506438),(117,1466523),(118,116010960257179),(119,67),(141,2662693),(144,760197116387217907103595374054483936752460947400421531669),(155,117658348609669),(165,1130538760830238870),(174,135254628819094),(175,9003056068993060733060),(176,140752589652176),(182,17281992421399176141212611169158070279),(184,1148550411634647206),(190,2150158273491421285300415744196626),(192,1098999269652856979),(198,9408924973760431661218),(202,4462669911486872350414054800638092),(212,62870636590030026458628232),(213,9683608122196288541100783791710778276352322846724),(218,1044961021792911492),(231,1013430876196380832),(244,222108194734179),(245,218259904036963),(246,224307217989731),(247,131398619684934),(248,1153060607592603709),(260,454892702778163205),(261,10773348927599370608644),(263,11544076420),(264,15302230181),(265,15302172813),(266,15302172804),(269,262474420603587145679784525828),(276,11678310534),(277,15436464295),(278,15436406918),(294,1013430876397371444),(295,9445872500154369015956),(297,594282856124500891624589729940),(299,37480611392548597035008028),(303,235),(307,563003284902903825),(312,468422195505561607),(317,141570758379552783708949742042928088399876),(320,8892402627796626940069),(321,8560329692229227577479),(335,3355828239),(341,77380144857966262831538351),(347,4746628589839175815179343798386836),(350,71938096822548198350643345),(370,12483715218),(375,216060880781411),(388,468422194901843975),(391,468395254383566855),(393,10256777048638680711186),(394,139103322210464),(395,539799589239986660098893299854),(396,13429788191944442740780),(397,1153061708849701019),(398,75564874335441879278280861),(402,563009333223710749),(408,631425892895570206006780289076),(409,1053946228331790493),(411,9335106447525364908189),(415,1842008532686258180),(421,1053947327709200543),(437,141297311711368),(439,80273342496835),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(457,1351821),(458,11953940561512800755716),(459,11953940565911115702276),(470,954875284611965060),(471,1026932878649892996),(472,1026937276696404100),(473,1026937276964839556),(484,12027664488512367419398),(485,12027736546106405347334),(486,12027736550504854511622),(496,963883583378350214),(497,1035941177416278150),(498,1035945575865442438),(505,16980386005),(515,66527232024629),(527,125908377215123),(530,15053020595190753755202),(532,923326993851793540),(534,9445872513900546457788),(535,932334193106534532),(537,986377388634980484),(538,14647106643978392584196),(539,119860593524899),(563,9003074083391570215053),(568,990860095259443252),(587,57181517570055),(595,101553310987325458780397613),(609,7181320245),(616,1080987069898621072),(617,1071984270166769830),(629,1126020867819806867),(641,120960574849172),(645,1130537661654278292),(657,14430027926),(660,118211393167510),(665,52232909922324),(668,1040449725517078678),(673,118208238616711),(674,1139548704904274066),(681,68726725247027),(693,2150173130585465956269840052797468),(714,1135030266232471708),(716,77380550627779193949782220),(717,515044718053547161499015979150),(739,9445881521099197178046),(742,117571947095157761389420610),(747,140204712960173),(749,15436906723),(758,1098998719897100436),(763,604185166959516967586600624276),(767,1062977070777794724),(770,468430992672546863),(779,1076488417469587590),(782,9408924972109419585698),(784,563007134804648013),(787,508966138433806372),(820,98531291680769657102983216),(821,508963938873499696),(822,212945636320730510279267368964),(823,7342524804698291224711),(832,13429734148748914294828),(833,13429788193594314162220),(834,1648379043718479918),(844,1080994217999302828),(845,1135039063399170220),(846,5172638443557390542735124527972524),(850,1648378493358686254),(851,8560320698775009566884),(861,1144046262788341966),(862,1080995317645164718),(863,1144046262788145326),(864,1144045712428351662),(874,17249050720),(879,21763099804354644795244548),(930,76473007717346079250292900),(934,1153060608667254972),(936,140202162667718),(940,140754603065534),(941,1035914782559625239),(953,1751936540138848260),(954,7010483411371720622227),(955,1769950938648330244),(956,1787965337157812228),(957,414377898519330836),(958,1751958533056086060),(959,1823994134176776196),(960,3318039),(961,3984965149814021595204),(962,468429890140897318),(965,15089760920264280948740),(968,3350797),(970,563009333223735334),(972,3252501),(975,3252503),(977,139104663568468),(978,3350807),(979,3186971),(980,1139540462862049332),(982,3350811),(986,29140078272532),(987,3318049),(989,3219749),(990,3252517),(991,3285285),(993,3350821),(994,1769972931565568044),(995,14352044320389790793794),(996,1783483730447679532),(997,14499618272979467206722),(998,1819512527466643500),(999,1842030525603495980),(1002,3285297),(1003,3350833),(1006,37480611392548597236351004),(1008,9408978949877092745246),(1009,5192923330250267910396295674830996),(1014,3350847),(1015,1148557009375518910),(1017,3219781),(1018,3252549),(1020,3318085),(1022,3187015),(1024,3252551),(1025,3285319),(1026,3318087),(1028,2515281263158786803703400460992540),(1029,14942340130748496445506),(1030,14610298737421724516418),(1032,544992186539229222),(1033,544996034964398118),(1035,3318097),(1038,262474119626695511910847709250),(1042,3318111),(1043,80273342496875),(1046,1148550408748392593),(1048,14462706763836066160646),(1049,1026900988382969956),(1056,900800198816596040),(1057,954843394345042004),(1060,1134987379439861884),(1061,139647775719556),(1062,1080944183911415920),(1063,963850593599782998),(1064,1035908187637710950),(1065,1008886589873487968),(1068,657604719426961424),(1070,10133848102),(1071,9445872508950864896200),(1072,1080973871395962929),(1078,981897982155816976),(1084,1031445275242807497),(1087,1148557009375502556),(1088,80273342496820),(1100,1044945627622998087),(1103,1139534415078768836),(1104,711649014467035166),(1117,1153060607123661005),(1120,309519165997544756919897989124),(1122,486445941139087380),(1123,81917173448740),(1125,9445872508951535780027),(1127,544994935452770340),(1131,9076879066384309362793),(1133,77380661434341676591579256),(1135,508960089911697440),(1136,623995532539951397781544075397),(1138,508963937866719277),(1139,307042076661112988414421516332),(1141,563007134804615245),(1143,77380661434356521609388238),(1145,4612231016111485501508),(1148,69218862391226615509000252),(1156,9335115478367811158180),(1161,1148557009039925461),(1162,486445941139210293),(1164,468429891147628597),(1166,1085494518890438791),(1168,125357748330601),(1169,1031445275377049801),(1170,2150098844208105591415719610859524),(1172,262463237818372264577114210310),(1173,71637415128354257066598598),(1174,3911178174619298734118),(1175,8892362091552025682056),(1177,119860593524856),(1179,80273342496888),(1181,47832916967455),(1183,77380587633871627382128813),(1190,93547249921231250682651869441436558726696766229594118),(1200,981901280825409620),(1209,119989023840511190087385094),(1217,995357646566178889),(1224,3837377677628765970468),(1236,468429889805131781),(1238,15089828501747421822980),(1242,67792777968065419576748815993490915332),(1249,463922444504809545),(1250,463924093772251215),(1251,51682885672982),(1252,6383316631413488566420),(1253,563009333223923780),(1254,4612194980716322824245),(1255,1148546560659128482),(1256,1148541614803255456),(1257,468430990793293846),(1258,463922444504735766),(1259,131401304367238),(1260,140754603065555),(1261,633901773896676373164203933900),(1262,544759509646406076895413289100),(1263,8254898198),(1264,51682885394454),(1265,4161183766),(1266,47832916992031),(1267,9445881522748330311893),(1268,563003285574426644),(1269,140202162667670),(1270,140202162667679),(1271,954846142989500446),(1272,51682885287958),(1273,9002970490153102114949),(1274,8744711522236567945300),(1275,495453140528439366),(1276,1148557009576755388),(1277,262472003637517751443241058334),(1278,10805313566),(1279,140202833838240),(1280,140202833838239),(1281,1031441426750709908),(1282,140202162692246),(1283,82469144133684),(1284,17249050744),(1285,17247993976),(1286,3837386685927666352135),(1287,74357498236005668642955430),(1288,9003024534998502449353),(1289,9445881522748867313852),(1290,118210990096519),(1291,88521289482268),(1292,116561051746388),(1293,990909029768831124),(1294,127008291610825),(1295,9445818456959310438560),(1296,3557064724),(1297,9445872508951536042172),(1298,262470492037476332793191841836),(1299,77380661380311127191584943),(1300,1148541610709139598),(1301,4026966036),(1302,5192923329947815094563755007525026),(1303,716158662482231432),(1304,81919253839900),(1305,1044947826982305928),(1306,1153060607593439420),(1307,17181712604),(1308,7382818917),(1309,1040449722295435396),(1310,10805313588),(1311,116559037857876),(1312,117658549485654),(1313,1153060607593250925),(1314,56631627382820),(1315,382843355748802580),(1316,1153045210403151953),(1317,140752589553823),(1318,1153045214363123867),(1319,83021986971678),(1320,563017030140600349),(1321,959379434061930644),(1322,905311496099233937),(1323,1099004217455689861),(1324,936835043887792261),(1325,563007134804353069),(1326,45633759518740),(1327,887266306565939270),(1328,1153061709319946478),(1329,262468981064678267941168398340),(1331,5111771407403575510474127448834244),(1332,4026966052),(1333,2150183033198643116711202311913476),(1334,37783101313563761207377956),(1335,1139531116677685405),(1336,76473561146694288360972484),(1337,4161183782),(1338,855771350442295329),(1339,42041825443638678169279933591151755396),(1340,436895898602479645),(1341,3837314627233714348040),(1342,9445818464106941382829),(1343,5192920853161189796119410466488524),(1344,1148555905367113890),(1345,508960090515300369),(1346,454914145604223049),(1347,7010605009111549714582),(1348,1026930671908069428),(1349,954849442665644116),(1350,563017029805252677),(1351,508960089106333704),(1352,4169432588350818664516),(1353,468430989384081446),(1354,563009333223923732),(1355,4612172464368527114300),(1356,68725651431484),(1357,563003285440069692),(1358,4169419070955336572998),(1359,9224362949183414722717),(1360,9408830389920510238877),(1361,382843355278901268),(1362,66497856775238581375606917),(1363,436895898602283028),(1364,436900846605959197),(1365,83019436843078),(1366,1148553160883396798),(1367,633901769136772302178475384885),(1368,9445881522749001547966),(1369,3557081110),(1370,47833453740054),(1371,8560320698775009263749),(1372,66497856775239681491239059),(1373,68725651243059),(1374,563000534983155732),(1375,1031445275242299525),(1376,855771900802088983),(1377,1148553160883134623),(1378,67623992074260),(1379,463926292795432998),(1380,7674732831760427630725),(1381,4868332964281059952614886513688712),(1382,139102516822173),(1383,66499000599473590939918484),(1384,562996686222671901),(1385,563017031214735452),(1386,135254360367254),(1387,9076897086833086128283),(1388,563017031214342189),(1389,113260906021007),(1390,65893467769502801943822478),(1391,9003056068993060806820),(1392,120960573808661),(1393,1098996520874180756),(1394,486445941139071012),(1395,1035937871297044532),(1397,562997787881807901),(1398,9445818464106941358256),(1399,113260906135695),(1400,562996688168656916),(1401,69521647356559219467255944),(1402,68725181653069),(1403,66497856833787026402869393),(1405,135254628819142),(1406,9003074083391569952837),(1407,66497856833789775383339156),(1408,468430992404308041),(1409,60480119693382),(1410,9445746396615486808224),(1411,9445872500153832251552),(1412,1863598395543464725528467277096069600172502855532513640452),(1413,1153054010859184288),(1414,1153045214363123869),(1415,563017031214735420),(1416,9076870067985173766183),(1417,9076838540034976899143),(1418,117111142907997),(1419,4169432575156343152648),(1420,468430991934144519),(1421,936859236700323909),(1422,4949452701291341344343972727504932),(1423,66497856896837421320347796),(1424,126457259958377),(1425,12819161239),(1426,9445872513900143747260),(1427,77380144830940816776732848),(1428,609139043659283615058012717222),(1429,77380661366797577248817318),(1430,887266306565939208),(1431,8781690634858913120422),(1432,9408911461862038323366),(1433,8892371100950437871782),(1434,468418346611146769),(1435,131956697145449),(1436,139654084034609),(1437,1080950779504418839),(1438,4058752127208035786790),(1439,9445818464105330507885),(1440,126459139006569),(1441,8560329696077853819015),(1442,6778429460),(1443,119989355976491107170304004),(1444,8781582534722819711121),(1445,77078097884015242771832994),(1446,1135039057157390385),(1447,1080980468465827889),(1448,122407650373614628820762655),(1449,1080989264558981169),(1450,14430052487),(1451,1139539361270186146),(1452,562996688168853533),(1453,9076870068535266418886),(1454,77380661402831871288901794),(1455,1153061709118619711),(1456,1080989263015518260),(1457,131954818097257),(1458,633902378027499746204184756383),(1460,9261364533069014925476),(1461,633902378211967155605198880927),(1462,9298185943824139460677),(1463,1080989268317249641),(1464,42540427933790804778730348264128422098),(1465,1026930674324283444),(1466,9298185943824139755625),(1467,4464621031974131597329),(1468,55529364168754),(1469,61964864639088881522802824),(1470,9003002017000365129797),(1471,563012082606768181),(1472,851249056633888821),(1473,14315051745353585434628),(1474,4612172464368527310884),(1475,4169432588350818648072),(1476,1153061709319946430),(1477,91816200634404),(1478,1053944579265675409),(1479,123314603042287727034376258),(1480,123314344747336099095494722),(1481,436899747496984607),(1482,436899193781739549),(1483,8634058124478226407589),(1485,544992186539212853),(1486,490942942623146004),(1487,4160929811),(1488,15301746793),(1489,53332421550148),(1490,1153061709319692478),(1491,127008023060627),(1492,77380587606841230235598915),(1493,436899197338517535),(1494,5192923331761572848961158693486764),(1495,4501496501875354673202),(1496,7010483411371250819207),(1497,140204712845471),(1498,57181517660230),(1499,57181517684806),(1500,7674777890300112208007),(1501,77380587633871627382005948),(1502,1148536116574019785),(1503,5192923328738667914020240177209492),(1504,1139527817807634633),(1505,5838880775),(1506,139652608147660),(1507,140204713099454),(1508,1067415241476603984),(1509,9408924948467973095583),(1510,4746623650774252489188737853563013),(1511,9261364524271848161428),(1512,62129588469840),(1514,88521222373392),(1515,118210990170247),(1516,58281029312565),(1517,436899747228540957),(1518,14314948152665208881180),(1519,309519165960714326864380198940),(1520,37783101295547713162223652),(1522,17614096554156082120650568836170743836),(1523,3910993503941141299230),(1524,544758000333995134207485255828),(1525,8389484636),(1526,25841073643542),(1527,68725651243067),(1528,68725651234845),(1529,1148555359906619582),(1530,936845489248256136),(1531,1148557009576886460),(1532,9408979022454189424813),(1533,9445881487010175377565),(1534,77380624248099210145284112),(1535,33853833920188962826453008),(1536,486445941138825221),(1537,127008023158985),(1538,6913040437),(1539,25390246441303524251942918),(1540,1148557009711145198),(1541,58830852235300),(1542,1148557009375387838),(1543,3288719382),(1544,27491079413798),(1545,119687751809980541771923502),(1546,68725651152941),(1547,247610980104290664207699984388),(1548,1148557009711120609),(1549,6912622614),(1550,9408924948467973087389),(1551,468430992672219143),(1553,486445941273698340),(1554,3837386691975651647561),(1555,11953868506667541897220),(1556,12818202662),(1557,1432212305697161246),(1558,77380661380308928101482672),(1559,486445941273698372),(1560,468429892825489444),(1561,47834460635158),(1562,17249050736),(1563,28110329535436439895031814),(1564,17247993968),(1565,1153061708514517182),(1566,9076870067985376272585),(1567,9408924972110828986569),(1568,4612154448318535409700),(1569,1153060606586691772),(1570,3837359659931050491912),(1571,108312969494662),(1572,37782769240639187515318308),(1573,57177154953221),(1574,1026940575633997924),(1575,1040449725718405270),(1576,1148550411634532553),(1577,139649855914000),(1579,46857153055949163572167315174467977228),(1580,623995532539951397781544075412),(1581,77380661434358721370620077),(1582,579421832775745762476176982148),(1583,995412079304810661),(1584,633902378211998689598012383389),(1585,2271899778577775274351287710793772),(1586,2150187984959095415146879673450502),(1587,68725651497020),(1588,77078097884011393944461478),(1589,981902380337037398),(1590,50583642480708),(1591,1148553160883462334),(1592,9408947495607060496546),(1593,140754603065503),(1594,3837377671030823256069),(1595,4094124070),(1596,9445881518900173791430),(1597,6913040463),(1598,77380661380308376600780976),(1599,4058752127208774099017),(1600,8892371093253386739848),(1601,1085487370991116408),(1602,4058752127208975425609),(1603,40545916528959928319303275651009159238),(1604,4949487368146208599243965603578004),(1605,633902378211998681352346288287),(1606,6913040454),(1607,906206264896267624863181963310),(1608,4612194982366664065072),(1609,8855446076609772716231),(1610,1085496165540438178),(1611,807167736690847856388574085126),(1612,14462706768234515324934),(1613,37783101295547713162223684),(1614,1080983771162443888),(1615,1010193228122421060965725913120),(1616,68726725247067),(1617,127008023060630),(1618,9076843046387410583686),(1619,1044949476249747589),(1620,70126110207823587592184006),(1621,77380661420849021933371598),(1622,140204712976543),(1623,7674750867053080666247),(1624,7564070402610823307400),(1625,923348437818286213),(1626,9408911461862038323398),(1627,66498484090639526938181777),(1628,9445881522748665798861),(1629,1648378491747811367),(1630,1144046262788169902),(1631,4612154448320548937801),(1632,1153054010859290825),(1633,277331515718200808123054522372),(1634,64987548235618360952504452),(1635,633901773527669425845073846420),(1636,56628204453895),(1637,1765472634030112814),(1638,1139528917520589001),(1639,7674638256168252850309),(1640,436893149621911583),(1641,77078097884011393944461510),(1642,1076486768202145926),(1643,981886983952621719),(1644,508960090515800137),(1645,1153045213558153376),(1646,3837377677628094857224),(1647,135254360342687),(1648,1044961020786016365),(1649,1148557009711120574),(1650,508960090515644448),(1651,4169450606599229276177),(1652,7785431311700773118084),(1653,51682885672991),(1654,1148557009039884445),(1655,510088726582195969156782882950),(1656,436899747228942367),(1657,9003074085041173471396),(1658,1108003720128938134),(1659,140204712829085),(1660,1076457625304793192),(1661,589329584920792348176835461254),(1662,65893467769502251583946894),(1663,9003042553245503996105),(1664,9445872506202488479932),(1665,454914145604149268),(1666,1153054010859135136),(1667,1085491219550249117),(1668,68725584339004),(1669,9408924972660920205478),(1670,1098999269653364869),(1671,13221855397),(1672,15089819494550180372486),(1673,1153061708514181295),(1674,77380661150594006259064982),(1675,1153061704084742294),(1676,67076786634805),(1677,936859236700815493),(1678,16980386012),(1679,990909029500035205),(1680,8634089656273023344775),(1681,139652406370436),(1682,74357424376962983069810822),(1683,8781695141207319584934),(1684,9408884439714182586569),(1685,116558702747783),(1686,1153061709118578919),(1687,140202162692255),(1688,1013430876330598560),(1689,51682885484566),(1690,1153061708514320574),(1691,14430101639),(1692,139102651064477),(1693,77379554422519023688474774),(1694,2150165700526935801809428260470790),(1695,1148536116775346377),(1696,468430992873914421),(1697,9335178530960543547549),(1698,5192923331761572821935160869372066),(1699,8855432568010047725680),(1700,1040449725517054102),(1701,262472306053458110236139733022),(1702,12818202646),(1703,140202431144134),(1704,716158662347915399),(1705,905310946343420049),(1706,1098995421161300116),(1707,1148544913002610895),(1708,1153045214430625949),(1709,1013427027905642644),(1710,135254360342663),(1711,87970057216021),(1712,37783470230429187420225597),(1713,76473561187228334476247204),(1714,1108003719927357575),(1715,135254628819079),(1716,563003285440184388),(1717,81917643235378),(1718,68723033743380),(1719,563017029805056045),(1720,562979093835128852),(1721,1031441426146295955),(1722,64078972100322948356833412),(1723,1153045213960470685),(1724,87970997764105),(1725,17614238560735380151456110419145769004),(1726,17181712592),(1727,1153061706366836926),(1728,633902075796053850299794063534),(1729,72845344589573134576918664),(1730,77380661380308926490812592),(1731,2597141),(1732,1837536825943253050),(1733,563000534513369133),(1734,131957436235919),(1735,47834259144711),(1737,14757827656764711616542),(1738,103907406004260),(1739,3837377684775725768740),(1740,9002979499001624297605),(1741,9408924972111030313161),(1742,8560329705974398500998),(1743,463918595878494230),(1744,5192923331761572848961157552636076),(1745,1031442526463664276),(1746,4169432590550513066057),(1747,1148538315932745878),(1748,140754602672239),(1749,77078097870491797090189462),(1750,631425893670518145924761886882),(1751,555361594152593699966346006912925086269446),(1752,1153025970829394077),(1753,1108003719927611415),(1754,589329584920792349826102902918),(1756,8449599694789079015572),(1757,73753035317191154398240964),(1758,1393940871248812579427992966671942448186441732),(1759,1153054010859290829),(1760,5838782483),(1761,563017029469773901),(1762,1648378493358686247),(1763,19949194611137382822494212),(1764,10773348927599706152964),(1765,436899746289025041),(1766,1144031963700273247),(1767,9408965512754147868847),(1768,711654512695975969),(1769,26296571781038489540403204),(1770,9445818456958303469725),(1771,508963937866604583),(1772,1153061709118619807),(1773,4612231016111485394997),(1774,20605326119329653072614739004164243522),(1775,15053002574194771812358),(1776,4464566973385440542788),(1777,1022438075987951764),(1778,53332622811168),(1779,86321663099000),(1780,12876304794493026664514),(1781,262463237744553761983627837444),(1782,1652857348336697348),(1783,1026938368556441637),(1784,4169459613798484222000),(1785,1008926177124515936),(1786,262470492037476332790507159556),(1788,3837359664329499680836),(1789,9445588753034396278929),(1790,495453140527923222),(1791,5192923329947888899567644306800796),(1792,55528894382100),(1794,8744747577974843482260),(1795,8486470661089399062662),(1796,579412159819473169523215024261),(1797,1153051809486839968),(1798,139642003669012),(1799,1143983031003349012),(1801,19949194611138482535448580),(1802,119687567288493311217205314),(1803,562996686692458525),(1804,17614096571487847391846150224063021060),(1805,120960574890117),(1806,8117526773515532419205),(1807,9076870067985174806567),(1808,9003074085041039229100),(1809,9999654948),(1811,9076870068535266394247),(1812,2150187984958800258232302042628102),(1813,6912720949),(1814,9003074083391569174565),(1815,436899746758762513),(1816,57181517250568),(1817,468414496642465809),(1818,2089338280268098726602635204411396),(1820,1765445692438200350),(1821,20771479616327491572077834781940203566),(1822,896282853213249574),(1823,3837386685927331012676),(1824,252563344724350999821138575364),(1825,68726724984891),(1826,9999712309),(1827,51682885648403),(1828,1148557009174192318),(1829,8043676736929299423367),(1830,11678310551),(1831,1139534415213011077),(1832,3394583752918373408805),(1833,36573806527537511708213286),(1834,468429893160902701),(1835,270245118056210477),(1836,262474420603564631530274086916),(1837,8707908163813708046500),(1838,212949263467218831024366600196),(1839,3837386693624247951413),(1840,68726725238869),(1842,14430027935),(1843,1652879341253935148),(1844,18777597050402363529304283675741339692),(1845,563012082741321781),(1846,117107921231941),(1847,1035941177416278159),(1848,9003074083391570214949),(1849,11544076437),(1850,68723436593188),(1851,8854932610720404930640),(1852,17614380569794184447909868890382024708),(1853,468429893161099269),(1854,544992186539368455),(1855,3837359658831538552840),(1856,1013430875927609489),(1857,262463237744553761985037221892),(1858,56631157776406),(1859,68726725271643),(1860,68726724976693),(1861,508967238012370989),(1862,436895898468458528),(1864,12684795957),(1865,1031445275242373253),(1866,716158662347989127),(1867,135256373649558),(1868,127008023158934),(1869,1153025970829262897),(1870,56630687711263),(1872,6912925715),(1873,468418346611163153),(1874,9039976579837755703462),(1876,4169450606598088532013),(1877,88255422205023813929861124),(1878,1432205708627492894),(1879,247610980067397176060280905734),(1880,10967408908076802142490429633855537156),(1881,579423948506633073266741813300),(1882,633902378211998689599824347293),(1884,8892371098750475092164),(1885,120954601340980),(1887,14764736564),(1888,432392298975100948),(1889,57177826041861),(1891,17282053281007387267680724229877284870),(1894,441397847553171506),(1895,7181320242),(1896,9408924972109151125670),(1897,508966138500735047),(1898,1067415241073745991),(1900,1783483730447704081),(1901,490949537008222216),(1902,563000536124137532),(1904,141570758379520595152160500824996038361092),(1907,168797668231353642107220548741203415629852),(1908,468407899371388964),(1909,4169450606598088417288),(1910,1148550411634647238),(1911,2150183035919168982243682177048642),(1912,1783487581959700529),(1913,14610298722576975142956),(1914,119688268305299409180672066),(1916,17614380493029811979157803170913107972),(1918,9445881521090068906014),(1920,980481760485000033621063688206),(1922,3837283095438514511909),(1923,441397847418880038),(1928,139654956818460),(1930,57177826254884),(1931,5704687621)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13dc2a48d1d1201 0x5c44d3442189ae 0x128632785fa8893 0x90a251c11d173d) (w 0x370419f8031004e 0x1086210890e8adb 0x244448281711215 0x11244cd46099206)) (q (w 0x3902224c98f1366 0x3aca32fc02f02fa 0x5f447d85cf0952 0x161c2b9887d01ea) (w 0x97c4838d1d0b06 0x1e2619e887c8e47 0x1524090874b0aca 0x1c3c392872309ea))) (q (q (w 0x241c4818911147a 0x1b5407784d71202 0x169c26b81230a32 0x48648784210b52) (w 0x8742b2c04f1d55 0x8742b285188e47 0x15963dd8777024a 0xf2a3c9c695041d)) (q (w 0x1c8c2b687fd043e 0x26d41ca87c30fe2 0x39c23e8c41b0846 0x30a43ac47d98ce2) (w 0x2c0c309869f0dde 0x72c0a247f7843e 0x1b323fec8a910ce 0x1f243048ef10176)))) (q (q (q (w 0xb8410b82191b8a 0x7b43dc86f31d56 0xfac19f87790ee6 0x14d43e883bf07d2) (w 0x208441e85ab0846 0x2ee07784d70aca 0xd0c5c487151209 0x1b5401780bb0946)) (q (w 0x1f446c940bb9222 0xf1c6cf8dc10016 0x135c28980bb043e 0x60a05dc02f01de) (w 0x904105827704ea 0x1d40e187e11de2 0x1bcc17082f71d56 0x106c29a8537182e))) (q (q (w 0x7b43dc85ab0846 0x1de43b987b11042 0x4946e98565067e 0x2ec28c87f701a6) (w 0xbc27980ef09ae 0x227205dc9110daa 0x1a403a87fd0662 0x34c60b83e714f6)) (q (w 0x11b40b68519022e 0x135c48880bb082e 0x2ee01780f101de 0x273a0e1c5d90941) (w 0x97c134427784be 0xcc612f834a84d3 0x299a19bc25f066d 0x97c199434b84be))))) (q (q (q (q (w 0xf1e12f8a7e8667 0x2d5a1f5c25f16c9 0x97c5b544a184be 0x4e12f80128a6f) (w 0x2e32366c25f1459 0x97c00c47e184be 0x7612f801c8033 0x3222403c25f1695)) (q (w 0x97c5e6480f84be 0x206e12f8c709033 0x63240fc25f1929 0x97c62e418d84be) (w 0x20be12f8d449057 0xada41bc25f1a41 0x97c5cb42b784be 0x1a7612f869c911f))) (q (q (w 0x36b2458c25f1c11 0x9b45ff425f84be 0xb843de8c0f1db2 0x363c13887230cd2) (w 0x15943ff865f02fa 0x3bc245fc02f09ae 0x1c8c33482e10f7a 0x197c0be87ff1b1e)) (q (w 0x5f601784d70aca 0x244439286d51df9 0x1cbc05e809f0242 0x1fb477583488cbf) (w 0x10f441482e10046 0xc0417f8dc7088e 0x144c69e8d4b0b56 0x1fdc6e08b1908da)))) (q (q (q (w 0x241c238865f043e 0x2ec27a85490a5e 0x3bc26b86d51222 0x27c39784210242) (w 0xb8437940bb817a 0x10f61708f068843 0x22744888cad1209 0x197e61586f288e3)) (q (w 0x2ec2d1809f08e1 0xa9417d4723817a 0x2c0c30986850dde 0x38bc36f48d3843e) (w 0x1684212843b0706 0x13cc05e80bb0b3a 0x1ee4755856d1b8e 0x3bc6e08b190ee6))) (q (q (w 0x249e017821f013e 0x10743318ec71605 0x87c6e08b19124e 0x40220ec0ef0e46) (w 0x11c2391cdc11896 0x1e5c3918927843e 0x156c2ab89070f8e 0x27c26b841d09ea)) (q (w 0x16742d085a301de 0x15b220ec0bd0176 0x241c0008b91124e 0x107427b84f90aae) (w 0x168c077809f09ae 0x2f405d859d0b42 0x10761708ecc8177 0x86406b865f0945)))))) (q (q (q (q (q (w 0x1fb4017856d067e 0x38540f580010adb 0x16742d085a3084a 0x15b46ef85188cbf) (w 0x1b9c0b98d8f1ba6 0x370c3a085c10dd6 0x10ec1c18443121e 0x2ec077809f09ae)) (q (w 0x13cc05e85a10b46 0x2fac4d74927805e 0x135c493865e933b 0x2674077809f017a) (w 0x82a32fc0bb09e6 0x35a4487492784f2 0x2ec04f84d70cbe 0x1440258eaa8cbf))) (q (q (w 0x9c46e486690a32 0x26d61e585189363 0x23d4474817111b9 0x1b424e7c1f511b2) (w 0x1b243528a2d8586 0x14641df87d094cb 0x2f426b81250002 0x1a02000c0ef013e)) (q (w 0x299e39c8d0904fa 0x3bc453289270481 0xbdc75583ef14ce 0xb8405e8535013e) (w 0x1cfc13c8eda94cf 0x3aac10c87cd065a 0xb8453385191d5e 0x10943dc85350de6)))) (q (q (q (w 0x1dfc60b883b03da 0x419f87790ee6 0x27c2b2883d017a 0x30ea533c4d701de) (w 0x241448583530ed2 0x1ff63fe889d1222 0x1ff43358bf11de1 0x45c53d806900ea)) (q (w 0x5b428c8779182e 0x135c07a8a6708da 0x3c405e80ef013e 0x5b601784f30cbe) (w 0x1fb41a483050e79 0x352c29a86f303da 0x35c6e084a30432 0x146423680011b8e))) (q (q (w 0x2f426b816d1ba6 0x13cc32f80ef013e 0x243c2798beb005e 0x15b2000c0bb013e) (w 0x1eec17788031362 0x16ac41088231052 0x105c20d8383005e 0x27c05e84d70002)) (q (w 0x1822000c65f01de 0x8641a287cd1d16 0x128c1f48dc5042e 0x6ac53588451b82) (w 0x16a401780ef16a2 0x146405e809f0b4e 0x5b626b80010246 0x3bc5ef80f502f9))))) (q (q (q (q (w 0x48c28c85a70b52 0x241c0b684430876 0x2f432f80010242 0x5b626b809f09e6) (w 0x22fc6e082170c11 0x169c28c890702da 0x135c00081230b52 0x6077809f017a)) (q (w 0x3bc6a58563121d 0x2ec04f80bd0a5e 0x135c00084f50cbe 0x1f3c06d831082db) (w 0x1cdc37981ed0f5a 0x182416486c90e62 0x85c10c82f705f2 0x159c6e98ec31896))) (q (q (w 0x13d429780ef013e 0x1464234800108e6 0x135c05e816d08da 0x5b605d809f121e) (w 0x1f3453284a70d95 0x128c37983450e62 0x10820bec84501ae 0x129c1fd441b8e3e)) (q (w 0x1822210c0231d86 0x1f34210810102fa 0x87410c8e290836 0x20543918dc5042e) (w 0x1f1c3cc81eb108a 0x159c2b18ef516a2 0x48c2d481210a32 0x197c077809f02da)))) (q (q (q (w 0x135c00084f50a5e 0x604f8907017a 0x1ce439e832d0d01 0x20d460f8a8f0dce) (w 0xcfc6cf83bd00da 0x4862128a6b0f8e 0x17040b6c1730e81 0x3d4090843b0886)) (q (w 0x2f42ce85a101de 0x135c6b4802f0ab2 0x28343df8dc88243 0x4046e3879b04e2) (w 0x5f6077809f09ae 0x10860fd82bf0481 0xbc0908ea102f9 0x27c26b8d69120e))) (q (q (w 0x2ec04f890f0002 0x75c0f288888243 0xbec351834882fb 0x11cc37788d317e2) (w 0x129e10f8b030c26 0x11b41de87d10b55 0x20843f28121094e 0x13d405e8565107a)) (q (w 0x3bc6258dc70ace 0x87c6e08b19013e 0x3b82090c4d70002 0x11140d181a7016a) (w 0xc046cf85190876 0x2f426b81230356 0x27c0778c4b1b8e 0x48410f8dc11632))))))) (q (q (q (q (q (q (w 0x312c6e3856709ea 0x135c10f8dc11632 0x241c00080ef013e 0x2ec04f890f013e) (w 0x2d600988808003 0x27c26b89e91d81 0x2ec04f890f0002 0x2ee72a832e8003)) (q (w 0x2eba090c04b0489 0x1df45ee41a78e62 0x177c182873e8357 0x14d43f6856d0692) (w 0x87c7148daf0b4e 0x1c6e084a30432 0x2a1427b862101de 0x11b426b800109ea))) (q (q (w 0x3bcc12244a7817a 0x13c170830103fe 0x1e646c7821d04e2 0x146425381011b8e) (w 0x13dc27a83911ba6 0x4077809f09ae 0x28941a28d4a894f 0x14d40ff8c408a6b)) (q (w 0x87c2368e290712 0x370425185190432 0x3bc26b8007023a 0x14bc2ac80010c42) (w 0x3be47804565817a 0x177c33f81a70836 0x31da0d3c0ef0ef2 0xcbc04582511612)))) (q (q (q (w 0x1e3c364873b04f6 0x3bc3bc87db0fa6 0x7040d385e90dce 0x11d423985a90a32) (w 0x1ecc77a846d08d2 0x3bc26b82710ef2 0x27c2ac8621017a 0xe241c884a70aca)) (q (w 0x1bac39d41a78002 0x704770829905f6 0x11a423a85a90432 0x3bd43e4808b0176) (w 0x1de43c787b30fb6 0x156431080bd01de 0xe442538565013e 0x106c2f281ff0712))) (q (q (w 0x135c00081a70bc6 0x14d41a38d4a8117 0x87428c830108da 0x69c0ff808b024a) (w 0x431080ef09ae 0x2f4253852f0ab2 0x14d449d8d4a8117 0x431080ef017a)) (q (w 0x2e60e080b88177 0x69e3e68bff0f6e 0x1f543d780b90599 0xc4406d87ab0f4e) (w 0x16a428c82f9034e 0x2ec236846908ea 0xa44d48c4b0432 0x1cdc3778dc70046))))) (q (q (q (q (w 0x9c4398867f0ce6 0x3bc04f85ef0bd6 0x159405e852f0ab2 0x135c04584f9094e) (w 0x17343cb40298002 0xb46e981010a32 0x159404584f90052 0x2f426b84a70a5e)) (q (w 0x431080ef013e 0x3be478a87c88053 0x177c33f841b0117 0x22a05cc0ef0ef2) (w 0x1cfa045c0ef0ef2 0x17a404586e7065a 0x22e13880b9064a 0x18842f28e871019))) (q (q (w 0x22c0778779017a 0x13d457880f501f6 0x135c0148567150a 0x159c3a040b98002) (w 0x3b8414c87948177 0x11d405d817302f6 0x1f2410c80b908d2 0x7fc05e80ef0ef2)) (q (w 0x22c2f285e30836 0x2a1457880f501f6 0xa42b384d709ea 0x154c6c740b98002) (w 0x3ec04585e50172 0x2bc454284f501ea 0x426b80290ace 0x26d2014c09f120e)))) (q (q (q (w 0x22e003811d1c6a 0x7fc33482990f99 0x39f428c82e10602 0x4946c7821d04e2) (w 0x202c400808b0ef2 0x22e2d0859d1c2a 0x169c05cc471121d 0x146410f846d1c52)) (q (w 0x135c003811d1b82 0x3ab4729400781de 0x175451c821f087a 0x2ee26b80b98172) (w 0x2ec2d485a71019 0x36e1c780ef0fce 0x1f142d387e50175 0x11b433482990a6a))) (q (q (w 0x1464170830103fe 0x363c10e82711cfa 0x36c4008779024a 0x3bc1c8808b000e) (w 0x135c54284f5071e 0x2f404f80290002 0x2e443f680b8800f 0x27c26b85a30b42)) (q (w 0x2f4003802901de 0x1c2a48ebb0002 0x1a62000c09f0052 0x1e3a784611c0a) (w 0x65a014c01d1091 0x644284007800e 0x2045c013003a 0x2612000c09f120e)))))) (q (q (q (q (q (w 0xfc204fc7690ece 0x6aa05cc46d08d2 0x6405a40bb8e3e 0x17f205ec01d016b) (w 0x3f40be40db8d16 0x7060e68a16834f 0x9a2128c3571a25 0xc5c0d9427b86ae)) (q (w 0x11a055c12d0156 0x1bac17442f9811a 0xc9635483c6862f 0xa600980190051) (w 0x14621c7c3170e79 0x36340d94391877e 0x9a438a83550eb2 0xd5c68a43c78a6e))) (q (q (w 0x1c541ab8dce88eb 0xf1e23a83c6894f 0x21521c8c1250721 0x215a29ac1c50396) (w 0x14d629a887703aa 0x214a2b2c6730bdd 0x9a22b6c107021a 0x65c0c9809102a2)) (q (w 0x1bf418e4337866e 0xf9423f87528b57 0x7400c801e8b9b 0x53c15b45df8026) (w 0x178e35186ca856f 0x225a0cac1070329 0x1a8c367465f8ab6 0x1bf61a181b28cd3)))) (q (q (q (w 0x386215bc129056d 0x6c15b47238716 0x146402583f6856f 0x9e41744731877e) (w 0x1e3e1378e568e7f 0x2e1a3ccc81f06d9 0x187a3cdc023005e 0x36340d847a78ba6)) (q (w 0x1eee33989028f67 0x1efe094812d126d 0x271a3e8c5751265 0x1b823e9c1230b46) (w 0x1de470a47d58d66 0x1a8c11286108fdb 0x205633c8e3a8ffb 0x72410c1291101))) (q (q (w 0x2f22411c5750b0a 0x18c33748298d3e 0x22fe0a989328cdf 0x3062469cc8b0a6d) (w 0x1f4249dc6b50e2a 0xe6c2ff47d18b0a 0x208c05a49a98d12 0xf4c00c40b58aea)) (q (w 0x15cc2c180bc9363 0x28361da8514936b 0x1d7250bc38119c1 0x24da533c1b31b1a) (w 0x12d44994a7b829e 0x291e0188a4694ff 0x2ba609681291095 0x103257cc21705fd))))) (q (q (q (q (w 0x15445124b098902 0xa745f345518ac6 0x1f325a5c2ff1633 0x2a1a5abc1bf0f6e) (w 0x325c2db4a8786aa 0x1ece38a87b296cb 0x1b925b3c4bb0ba1 0x1ecc6ec4b6b896e)) (q (w 0x35fc499872b149a 0x74c2e585cf08a2 0x6423d9c3530eb2 0x1cd427b419182a6) (w 0x2e361138dea949b 0x6ba5cbc5d30c35 0x160c49948bf917e 0x11ec4994b998ae6))) (q (q (w 0x2c1c2e585cf0ae6 0xfc25cfc98712a2 0xf843114baf890e 0x2f4e2c78bbe979b) (w 0x95a5eec6b514c1 0x124c4044bdf84ea 0x2f8e07e88969013 0x13e2607c1fb0c01)) (q (w 0x19c448a4c218712 0x17c1f04c2b8e9a 0x315624d8b349883 0x175462ec2030bd1) (w 0x32262eb827698e3 0xcf44fc4c8b8eae 0x1b5e36b8806992b 0x128413b86b70ea9)))) (q (q (q (w 0xcec19e888d10f6 0x1d45474c978e4a 0x1ca45d686cc995b 0xdb43f082cf05a6) (w 0x33863f0836c975b 0x2312391c3710e45 0x134a0f8c2f103e2 0x1a3c13b44d38d56)) (q (w 0x3486143820e9a2b 0x34f63f78d151425 0x22d26a2c6ab0dc5 0x363e1a1835313ca) (w 0x448689bf0fde 0x3f466388929b23 0x2f744df4cc781e2 0x15ec2c789331342))) (q (q (w 0x426b8a791126 0x2efa6c9c001121a 0xcf40eb8d93118e 0xb6c26b8a791126) (w 0x448682030bba 0x79466382ec918f 0x26846c888c7130e 0x243410185dd05b6)) (q (w 0x2a413448c78002 0x1cbc50588c6998f 0x9dc5c448c78002 0x364e4768d918bae) (w 0x44638995137e 0x231e000872f1416 0x343c1d6833b1885 0x193c2fd85fd008a)))))))) (q (q (q (q (q (q (q (w 0x343e2ec870f0d0e 0x26844638715137d 0x1c546c948c78002 0x36b624685b69b27) (w 0x1c3c2fd87930c01 0x1fbc68a86dc8f27 0x26da68ac18d0d52 0x26fc6c98d151742)) (q (w 0x231c312872f1416 0x26da6c9c9a111da 0x18430f4daf8c96 0x36de34f86dc80c3) (w 0xe6c44784ab0dc9 0x17f42fd8727103e 0x343e6878920911f 0x358a6e2c64312f9))) (q (q (w 0x7e432188d90e1e 0x22426b1c62503e6 0x1c1c4474dc78c92 0x1a1c3878b251196) (w 0x37263218998911f 0x343c6b1888f1a2a 0x19244dd4d0f8c4a 0x374e32489ce9b9f)) (q (w 0x17746e787151b22 0x2662687cd0f166e 0x1ab432186dd0d0e 0x358c40f8d150942) (w 0x39226b1c3350c4a 0x32242508dd98d6e 0x2cdc6e785dd1ba6 0x3642687cd0f1ac6)))) (q (q (q (w 0x13b46874d638e2a 0x128440f8a269a1f 0x267c3438b25066a 0x23743128b410c92) (w 0x231c68789a50e4a 0x190c4814a279b26 0x377e324890a9a1f 0x37ae3b687631b9d)) (q (w 0x231a6fbc649133d 0x231e5138d931bd6 0x289e4ca8c051219 0x364e4a888ed111e) (w 0x25446c98655144d 0xdb415f8784944f 0xd0c09188b5039a 0x243416d8e2b05fe))) (q (q (w 0xe8c44c4d93843e 0x45c0a087bf0a32 0x226647681cd078e 0x1d644c381e5173d) (w 0x2e7e09185170b46 0x1af4060847f0819 0x4f43df804705b2 0x17d42f982af0282)) (q (w 0x22641b683c70eb2 0x284c5cf88b5039a 0x265438785d71912 0x181c26b89bf1b26) (w 0x306513895111da 0x18b44db888f1329 0x30431288ed0c66 0x1cbc5058951118e))))) (q (q (q (q (w 0xb6631b80008183 0x28aa060c8c70182 0x224c18f85f381fa 0x3042fac90d067a) (w 0x2652060c8c705b2 0x22663928b25191a 0x364c4ca85d7078d 0x48c45a81cd1132)) (q (w 0xef426b8519022e 0x231c4df863911da 0x1cbc50585f50182 0x17d431a80008beb) (w 0x3452060c8c70182 0x9dc6ec45f58ca6 0x223a44cc4a10676 0xcc43cc488f8caa))) (q (q (w 0x4c00c88408f33 0x1ab425048c7803a 0x232c40f46ad8dba 0x134e1e884d29197) (w 0x3512513c39b14e1 0x45c6194a718956 0x1aa43558bc4973f 0x323634782689867)) (q (w 0x24ca68ac65312a1 0x64c0cb81530132 0x308e3168c229a8b 0x364e393857b0e9d) (w 0x1bbc16f82dd1cf1 0x9ee1aa827a9bb3 0x16fa1aac64f19e5 0x354c4344deb891e)))) (q (q (q (w 0x1a4c2c7874690d3 0x1d1c22989da9c07 0x38260368a8e93b7 0xba2708c6a11cd1) (w 0x4345524e1983fa 0x5140208600954b 0x912712c0830746 0xaec5e64e3580da)) (q (w 0x2a2a054c0ad0152 0x1c6461e40ad821e 0x26a632a89a89517 0x30da269c65309a5) (w 0x18b46a04bcd8882 0x30f631e8da4986f 0x380a0f1c1e31d01 0xdd45314d418e1e))) (q (q (w 0x305e1b88c1694c7 0x397a6d2c6371c61 0x3bc36f4e038c8a 0x384e0778e128dbf) (w 0x325a070c2e301c1 0x444584c978ec6 0xdc61b88a6a9163 0x3bba535c3731c51)) (q (w 0x54055437786ee 0x205633088148157 0x38423d9c7690f65 0xacc0544e118cc6) (w 0x8961128a928153 0x31c2159c35318c1 0xc147584a938c5a 0x31c65318dbc98c3)))))) (q (q (q (q (q (w 0x382315c62b1909 0x78445840e189be 0x32161958e169163 0x2aa1bbc66506ed) (w 0x41c15b40ab8862 0xace3b382b2856f 0x36f624980731be9 0x1d2c3a687291919)) (q (w 0x12ac35986e2991b 0x385e1a18e2a8d67 0x1b2a714c7070e9d 0x36f41fb4e3184fa) (w 0x1a0a6dec64b07e2 0x2eec50946839076 0x2d2635a8b489777 0x2f721abc35719f9))) (q (q (w 0x1f144184bdd8e2a 0x38de73386a49063 0x8a271dc153035d 0x194c2698a710552) (w 0x172c66d8b988553 0x1d864c3876112a2 0x5c2538c4991121 0x1fc0a24b998562)) (q (w 0x392632489849c83 0xeb2729c6371349 0x38821fec3fd089e 0x395e2ec8355050e) (w 0x397e46c862911b9 0x7e447a86a91661 0x18ec46c4b3183ea 0x18bc4824e6391d2)))) (q (q (q (w 0xe546364e679216 0x208609688209cd3 0x11c20f8c20303e1 0x22644fc44718b46) (w 0x3a0602085029cf3 0x3a3e1b682cf0d99 0x1c44392893f13cd 0x21ec2c68842927f)) (q (w 0x3a7e00d8011002e 0x264a750c2d106d9 0x2e3a753c90b118a 0x3ab62db8b6509ba) (w 0x65a757c6431189 0x6ca089c08d0226 0x160c4b04eb1814a 0x19443534eb38ae6))) (q (q (w 0x16244994eb78bb2 0x11e43114ebb8aee 0x161c4424cbd997a 0xc9c3e64ebd8afe) (w 0x30f44064ec18642 0x3b1628b8b4709ba 0xbaa763c44f075d 0x42c55c4ec985ba)) (q (w 0x3b2e38a8b889573 0x49417f80550a35 0x3b5e23d86229d9b 0x10dc00c801d06f1) (w 0x145276dc3ab074a 0x2a7a1b9c37306ea 0x2a7e2c6872709c6 0xb6c002c1fd0009))))) (q (q (q (q (w 0xd0c4f24edf81de 0x13ae275801c9dc3 0x3b8e2bb85890179 0x40a772c4dd0a2d) (w 0x3bbe07787730f2e 0x3bce777802d05d1 0x391a77bc0231ddd 0x71c19b4e4789be)) (q (w 0x3be60b98b78866f 0x289277dc21914e5 0x2840634efd8abe 0x3c061f9898a9dff) (w 0x1dac781c57f0b95 0x80c5728b788ed7 0x2df60788b7c95cb 0x3c1e38881f11232))) (q (q (w 0x2b8648c8ae105e1 0x1d34394868f0f31 0x3e43bf47998e96 0xebc44f4f0981e6) (w 0x3c267848ec0913f 0xd5257ec67115f9 0x3c044b44f0b8e1e 0xb6c5bc4f018182)) (q (w 0x82607c82089e1b 0x363e38a8d8f1711 0xb7e17882df180d 0x110c5fb831f05d2) (w 0x80c4678e7d0ce2 0x1402467c0c11736 0x1c442bb8f0f89c6 0x3c56084884c9e27)))) (q (q (q (w 0x2f9a78ccda91605 0x226469e4f1b864e 0x3a160918e849a7b 0x30144554f1d8b46) (w 0x128278fc31f164a 0x22ac5928f219a26 0x38ac1a18f1f16f2 0x3c7e16d87251e3a)) (q (w 0x3c245928e011319 0x12791c99b063e 0x3c8c51582e901f2 0x2f0c7238219068a) (w 0x22b42d189f113ca 0x1c9478f899b0eb6 0x21da002c0ef05b6 0x33dc002888d1e3a))) (q (q (w 0x237478e889a800b 0x3c844fc4005800a 0x2c942bb8c4c8eb7 0x32e4392871113f2) (w 0x3c7423a84a09e3b 0xd4c69a8711119e 0xb6c10f82ff022e 0x233c1de8f18919f)) (q (w 0x1d6a467c3530c6e 0x1c44467808b0aee 0xd4c69a81cd1972 0x2e6c46c475b800a) (w 0x15dc789887f0702 0x34d43ad843711ba 0x1665c800506a6 0x143adc7251a59))))))) (q (q (q (q (q (q (w 0x2e6e3278e56919f 0x2de44ca4e578d0e 0x16340e487989e33 0x232c4cc4f1d8e22) (w 0xd0c289836d1022 0xb6c10f8e2b05fe 0x3c7e47a89a5039a 0x2452790c1230a35)) (q (w 0x18e45804b7d96fa 0x13543768b1c9603 0x80c3228246963b 0x3c962d1889c9e47) (w 0x1d6c4828e851139 0x9441344f259e4a 0x3c9e19d8335117a 0x3c9c4fc85770179))) (q (q (w 0xd4c3888cb91a6a 0x9dc12f4f279216 0x138c386425f8676 0x7dc0fc84371e53) (w 0x3cb6393809c9e57 0x37ca57ccaf90c3d 0x244c2bb83591a6a 0x1c4465c887f17ee)) (q (w 0xd943b549138d0e 0x1a1c489898b1a02 0x1dae1c0891486cb 0x1422489c7090a01) (w 0x1f5265cc6031ce6 0x1f5619a84a1103e 0x17aa680c21f158d 0x39ce3228205071a)))) (q (q (q (w 0x34d2646c4a11919 0xef44d24f2f86a6 0x1c44686889e9e63 0x27f41e3489f8afe) (w 0xbfc08b81231152 0x240410f88d505b6 0x32245c4871512fe 0x3cce4c585d711aa)) (q (w 0x264a4e8c1e513a1 0x15fc51b4f3595ca 0x3cde3818508946f 0x1d2c282831f1ad5) (w 0x1c2444f4f398e22 0x15fc38889db1176 0x22ee21b837c913f 0x2efa4edc9e51149))) (q (q (w 0x87c4964f3b81e2 0x1d6c002897e925b 0xa846128c129e7b 0x1de43158ac71386) (w 0x35c16e802f180e 0xc7c5bc82f10de2 0x17a4221867117ee 0x17541018e7d186e)) (q (w 0x25f206bc0c1080e 0x2c8479e80d7000a 0x3c92203c7110eb6 0x101c480875b9e4e) (w 0x302c49644078d86 0x163444b49c38406 0xd1c28b8f09163a 0x3bc38889e50246))))) (q (q (q (q (w 0x22e458ec0f11816 0x190c1018b4516f2 0xb6c2868dcd1d9a 0x309619e8f1c9827) (w 0x1de42dd84911c29 0x3cc07c81730b82 0x3c743cc88970a92 0xc7c3888955039a)) (q (w 0x3bbc3ee8ec29e3b 0x302c47a8f1c8fbb 0x80c5a28b791786 0x3bc16d8c130c86) (w 0x101c4cc84071e02 0x304c20389109827 0x304e2af85c0880f 0x13946744f1d8922))) (q (q (w 0x30aa792c505028a 0x37942dd8c070a92 0x309445c4c078182 0x233c47a8b1d112e) (w 0xf9c7238c0702e6 0xc7c5a282030c86 0x2f1405582a8963b 0x7343cc85770b12)) (q (w 0x23d44d28dcd184a 0x2f0c18f8b1d119e 0x143416d892d16f2 0x190c1018c0b0e22) (w 0xaa43ad89108553 0x1b0c3ad42a98d86 0xaa615484068eb7 0xde23ccce1b1e49)))) (q (q (q (w 0x1e64281812d0252 0x17d400247999c36 0xaa446c89990eb6 0x35c4bf42a9880e) (w 0x1c442fa8b1d9202 0x37144be88d5080e 0x204a154c2a91316 0x1e62203cc23045e)) (q (w 0x16343cc45f5821e 0xef45d74c07821e 0xe7c76d89550faa 0x32e44d28e530702) (w 0x1c24393833b1cae 0x27451188f50e0e 0x276343871110fe 0x232c372864f1e3d))) (q (q (w 0x23d45e28dcd0faa 0x15dc343850d119e 0x227243fc09d0b12 0x121c43f89111e4e) (w 0x1b0c2dd85c10b46 0x1243fc09d0a92 0x1a1c3888a131cae 0xdb470b89a4800b)) (q (w 0x12cc37087d51866 0x2f140de887518a6 0x1b0c00288f5112e 0x16242bb858d0d0e) (w 0x1643f81b7013a 0x16002875b1221 0x276065828d0b35 0xaa2002c0050551)))))) (q (q (q (q (q (w 0x3cda002c00506ca 0x9dc5158ce301e2 0x214064428d8e22 0x1b2c24c8b53128e) (w 0x1a7c6c682af0d92 0x266414684a11cf2 0x1c4479a8ae511b2 0x114c3388b37063e)) (q (w 0xa3c34c845908c2 0xa3638185008193 0x1c4445e827719c6 0x101c36542a99222) (w 0x39e448282a90d3e 0x242c48188bd1222 0x19c459b87110192 0x326147869908b2))) (q (q (w 0x1c244cc8f071221 0x1c4406489e70e8e 0x3260028b37063e 0x2f1406b88990115) (w 0x35e6268437017a 0x128413b86b90eb1 0x3c3445e428f8676 0xaa618f828f11b2)) (q (w 0xaa44cc8f0d1221 0x15dc2c4831f01ae 0x1459b87110192 0x35e1ad80cc8193) (w 0xaa65d680a5010a 0x24443888b7d03e1 0x1d2c4cc86710e12 0x7c638889f90e9a)))) (q (q (q (w 0x2c428384e5085d 0x21403c8143075e 0x374406780cb00fe 0xa141488e0b06a6) (w 0x284c34c825904b6 0x22e2157c1b70e22 0x6e443a89550552 0x225c5e2849f0932)) (q (w 0x121c15788f51376 0x1c442dd85b7036e 0x309c0798a708553 0x109413887f5067e) (w 0x300421d86ed1c2a 0x3abc48a8c0b0bd2 0xabe2ce85a10406 0xd961a981cd06d9))) (q (q (w 0x168c45582af1139 0x19c434c828506ca 0x1ae659b80c11426 0x91c5d6806901ad) (w 0x21d436380a503a2 0x3734101849f055e 0x23d44dd8bc51222 0x143424386b91332)) (q (w 0x35e59b8ba90182 0x21dc5a2817315c9 0xa141b288ab113a 0x2cdc50986710d32) (w 0xb6c77c8b448d73 0x1ae44cc88971222 0xaa42d180d70b82 0x15dc2c685490e22))))) (q (q (q (q (w 0x35e59b81f10b12 0x5cc2dd82af0b81 0x1a620f8cae51d5e 0x32406b42a99c16) (w 0x283420640c9800a 0x35e5e0808509aa 0xbfc08b8d171675 0x242c4cf82db043e)) (q (w 0x23a44dd84a11132 0x3e419f42af800a 0x391c16d8a2b1786 0x252c26a8db88d73) (w 0x1ae40788b8f0986 0xc7c261c0ef1456 0x16ec2a785bf19ca 0x1c441468ab08d73))) (q (q (w 0x36340f0809c851b 0x322444c87e1051a 0x22f442d8335073e 0x33940b386b911f6) (w 0x1a4c2df849f090e 0x804777428d93ce 0xb6c51582e91786 0xc7c06086b99c8e)) (q (w 0x130a146c28d0f12 0xcf444b89110a9e 0x16ec2df8ce5051a 0x226c644428d863e) (w 0x1b2434f875906a6 0x95462b475b8c92 0x1e343d58b8f0112 0x7f43b9800b067e)))) (q (q (q (w 0xba45e180f901e6 0x127c24a82db1456 0x1f840e8809c84ab 0x1d6c2d88254813b) (w 0x3bc2d1859d063e 0x2c0c2898dfc8eb7 0x1e3610f87590d3e 0x1d6c45e84711912)) (q (w 0x11c64f386710c92 0xcfc4aa8f1d0849 0x3c407c80f30f32 0x26cc16d8a2b1786) (w 0x1d6e0e6893d11ea 0x14342388dcd1222 0x16742d0831f0e22 0x87c6e08eee88e3))) (q (q (w 0x22323ccc2db1786 0x1eae19e8c970e2a 0x87c5158c4b0f31 0x3043d5c7ab0f33) (w 0x3c443c4887f863e 0xabc324828d08e2 0x1eaa146c0050192 0xc7c06080ef04aa)) (q (w 0x16ec2d1859d0b82 0xa3c05e44718c92 0x11c623888cf917a 0x21d419a80a50139) (w 0x11c447a8dcd178a 0x16ec2e08487093e 0x16342bb85890a1a 0x276157828d0a92))))))))) (q (q (q (q (q (q (q (q (w 0x1c8471586050f99 0x137429d8ead0dce 0x16dc24c84c30846 0x7f4515816902ea) (w 0x1ddc3ff833f0efe 0xba410080ef1c8e 0x5a632482db1786 0xa6c3528e170eb1)) (q (w 0x211436486d10d3e 0x5a43bf85a10b6a 0x2f0c51580ef01e6 0x192416d82e90402) (w 0xa367238eee82d3 0xc7c06081690f55 0x5a64f386710c92 0x132405e839f1e1d))) (q (q (w 0x1f84051859b1afe 0x216c44e8c890942 0x24fc3888335117a 0x6f40dc89e70d26) (w 0x6dc0b4878902ce 0x3b42a28f3882d3 0xb6c0d981b10252 0x21d445c80a30662)) (q (w 0x225c48881bd0372 0xcf419a833b0942 0x3b60db816911ea 0x3b6c00e837f0e89) (w 0x16242bb80190026 0xd4c05281b08253 0x5c44d816310b2 0x4a4147801b0022)))) (q (q (q (w 0xba40de81b903f6 0x6dc18f82db10fe 0xcd42bb858d0c92 0x16242bb88cf0192) (w 0x28c1a78adc8253 0x6f40dc88751172 0x23d444b83350942 0x3b42c685770252)) (q (w 0x2740db80c9000a 0x45c6fe409d855e 0x6cc31b80ed843e 0x1a7c241899f039a) (w 0x32245c487590e2a 0x4a64748c9d1166 0x289445682c30bc5 0x58e44d88af1ac6))) (q (q (w 0x1a7c36582bf06c9 0x58a0b4c3530eb2 0x168412a83270642 0x19242dd85a30b3a) (w 0x5a443b85c1092a 0x192407785bb0b46 0x4a62dd85a30252 0x267c0b1c1171835)) (q (w 0x1c541e382db04ab 0x32240dc8b891166 0xa3e0db88e91122 0x32241b68cf90eb1) (w 0x6e40b4889b055f 0x6dc3888a130ce2 0xcd474f82ae866b 0x1d2c50986710182))))) (q (q (q (q (w 0x19240db87110e4a 0x14094828f055f 0x284c34986950ce2 0x15dc2c685490192) (w 0x27438887250e96 0x168c742899e8253 0x23a479388b31ac6 0x4a609480c9000a)) (q (w 0x358c644878d1159 0x16ec2d181691136 0x1d2c2a48a130ce2 0x4a432487110e4a) (w 0x4a20b4c0c9013a 0x5a4064809d055e 0xe7c489874a8253 0x33942dd89550a92))) (q (q (w 0x21d20b4c7110b46 0xa3e4dd8b3919ce 0xcc414781d11d1d 0x23d43a686710d2a) (w 0x184c1108778855f 0x269401086ed09be 0xf441e9837b0a32 0x1b2c34f8485076a)) (q (w 0x39c39487490ce2 0x6c415f87e1022e 0x23d41988bfd0366 0x21d405281d1127a) (w 0xa2430142219172 0xb4c3a480cb0e0e 0x74405282210d2a 0x38544aa8875073e)))) (q (q (q (w 0x121c24a8499093e 0x16242e085bb178a 0x22e415785490aee 0x26cc6e7871102d2) (w 0x3a3a0b4c9bb127a 0x19c445c828f1dc2 0x74647a874d055e 0x10341da8aab0365)) (q (w 0x12644aa839f010a 0x19c436884870b6a 0xafc3f087290e92 0x23d4388833117fa) (w 0x6f443a80a5036e 0x22e42bb8589178a 0x8862c688970372 0x255428384991659))) (q (q (w 0x33403480850286 0x29cc4d28217197a 0x1c1c38483431c56 0xb4c3a4836d0dfe) (w 0x29411082590d2a 0x6f40dc88751172 0x15dc2c48897178a 0x26ec38881d10b1a)) (q (w 0x373c0b48911036e 0x324002809d0252 0x2960428414813b 0x2c72064c21f1bf9) (w 0x1c444be88d51132 0x3ccc002809d1c92 0x4a6002809d1316 0x1c544548ee11711)))))) (q (q (q (q (q (w 0xa14611897f06ca 0x19c44be86990406 0x284c22e80051e66 0x1c444c587250e96) (w 0x2402002c09d0252 0x332002c005013a 0x1c24566409d86d2 0x43c0eb82531a86)) (q (w 0x304a094c33d0b1a 0x3e46134169892a 0x8866f4856e83a3 0xabe2d7876d0009) (w 0x80c48c81d105e1 0x7440bf8b4483a3 0x26cc40687f51222 0x28404e417f81de))) (q (q (w 0x2cdc060817e813b 0x339424689990ec6 0x16bc0028763186a 0x16fc2dd854f1bca) (w 0x30d4002417f855e 0x5d417841d18b5e 0xb7c48c433582f2 0x2d1216fc20316f2)) (q (w 0x91c02682df02e6 0x125424c86c70f0a 0x80c19a85b703e2 0x244219ac16701de) (w 0x16bc00284238ec6 0x3040bf81d1066a 0x26620bfc2af166e 0x140bf81d18ec6)))) (q (q (q (w 0x2f0c3bc417f8b5e 0x2d1416d80f301f2 0x3bc1018c0b101a 0x108c19ac59d0b42) (w 0x11c63978c3902d2 0x30419a867503e1 0x1cbc61c816701de 0x16bc00284710b66)) (q (w 0x5fc1578b370846 0x140e885af000a 0x1d8c44b417f8b5e 0xe345c341298252) (w 0x4a400241d180e6 0x4a60bf82af0b5e 0x5fe1b98e471359 0xcfc0bf89e11d99))) (q (q (w 0x16da0bfce4706e6 0x14620f8c4950abe 0x386c3c942af89be 0x17642fd8743073e) (w 0x212c4d8840c866b 0x107c04280d71e26 0x255443a839f1c36 0x145c0298a6a81af)) (q (w 0x1d8c06b44718a2a 0x121c61a8ce5093e 0x35e2dd85bf0a92 0x12161f88073072d) (w 0x239a261c499151e 0x151653286a50492 0x1fc441e84c3077a 0x377433187c70f96))))) (q (q (q (q (w 0x3b043ad44c38932 0x14343b184231b9a 0x1a8c2ce85a10e22 0x30e42e08ddd0a92) (w 0x1674405872f0bba 0x157e06b85a101de 0xf942408369199d 0x21404e840d1096)) (q (w 0x21d40e6839f083e 0x15be3b18dcd12aa 0x181c2af8487093e 0x177461c84c30a1a) (w 0x16842ce872f0182 0x37722afc0ef01ae 0xe7c05245458a8a 0x15bc4aa88750ca2))) (q (q (w 0x194420a40a58ec6 0x121c24f80a48adf 0x20f42af85450b37 0x30e4261850d0f96) (w 0x3bc06b85a10b3a 0x151639780c10bba 0x15142afc7631365 0x130e07784c28a8b)) (q (w 0x16bc00280d70251 0x8842cd85c081af 0x1684060850d01de 0x157c3978c390b3a) (w 0x16842ce8c390986 0x304397854501ae 0x4a42ee85af000a 0x20f46e0877681af)))) (q (q (q (w 0x1cc11a83bd14ca 0x105c73f83f10612 0x111c36884410832 0x1cbc61c84950b82) (w 0x255447a85f48443 0x140a184c8971b9a 0x1d8c1844419821e 0x168c388850d0a6a)) (q (w 0x111c36882cb0442 0x12540b485c10a92 0x1cbc06b8de51872 0xcd206bc5af000a) (w 0x1c445b18df7073e 0x88631b876d0c4a 0x4a42d7800501ae 0x14543788e0c81af))) (q (q (w 0x5e40ba84c3076e 0x12642db81f10a9e 0x1cc5a3883e83e3 0xe042238b8714ca) (w 0x137428885090986 0x321c1de83b709aa 0xc2624c85b70a92 0x6fc37982ef0f61)) (q (w 0xbbe059812305b6 0x2cd43388e2d048d 0x2ce443a828f00ea 0x211c039817e851f) (w 0x19c42208a65170e 0x1c6c298874f0986 0xc2428b828f05de 0xedc1de89a50bb2))))))) (q (q (q (q (q (q (w 0xcf40878c871222 0x30439781f1112e 0x152407785dd0e22 0x196a0bfc4990b6e) (w 0x7ec30185ff0bb2 0x1b4412383810ce2 0xf9c1658075166a 0x4a40bf8c3483e3)) (q (w 0x143b6876301ae 0x184c532417f8b5e 0x1ddc368883d046a 0xfc4039806d0886) (w 0x1bb426f850f151e 0x3cc488428f8b42 0x1f143bb814901c2 0x299477582c9107a))) (q (q (w 0x2e1c22183870da2 0x3c6c174414981de 0xbf417f82190462 0xefc0a4891105b6) (w 0x6120a4cd9f0a32 0xbec18582e9020a 0x1e5c77882e118ee 0x3bc08e87730ef2)) (q (w 0x1b4411c82350da2 0x1cc03684450886 0x5242898a8f07e2 0x1674261828f0b46) (w 0x1cbc06085dd0b42 0x174033410581de 0x28c03c812d1c96 0xcdc0a8884b069e)))) (q (q (q (w 0x64c0898a9f056e 0x225c2c6833d021e 0x23d40f88875020a 0x16cc6e68c390abe) (w 0x1d8c3b6817f0b6a 0x14388850d0e5e 0x35c0db81290b5e 0x4163b987f080bb)) (q (w 0x52625c84ad1789 0x146c088811706d5 0x103404e83b506f6 0x107c0428f130292) (w 0x23d443a88b9073e 0x1740db876312aa 0x6f42d780050252 0x52204ec0d70372))) (q (q (w 0x255443a839f1e26 0x14340de809d014a 0x1d8c02e80d70252 0x106204ec5af000a) (w 0x255444b839f0b1a 0x16bc0028763013a 0x1202ec05d0252 0x4a402e85af0442)) (q (w 0x2761cf850280bb 0x2960bc81751455 0x35e67284990b6e 0x28aa094c1111e29) (w 0x1c4460341499de6 0x5e61db8ec482eb 0x10d20bfc79b1ddd 0x18ac4cd4221823a))))) (q (q (q (q (w 0x198c73b42b78cc6 0xa8466542ef8cc2 0xadc3158ac70f96 0xc263b18c72856f) (w 0x3852185c48507f1 0xfc4220830b0fea 0x88415743358b82 0xe341c28e150ef2)) (q (w 0xabe1de849707e2 0x10d61da851315f1 0x188a222c0f31455 0x7140ba44858e0e) (w 0x52616d814882eb 0x130e4dd864712a9 0x23ea298c01306f9 0x141a29ac9050c6a))) (q (q (w 0x1b5400244018802 0x1dbc51b800580ba 0x3c47004005800a 0x151608881b480bb) (w 0x4a2afc4e31541 0x146a2c6c4ab096e 0x1904464417982f2 0x34c777459b91b2)) (q (w 0x265468089a08bc7 0x17d60028951000a 0x1a567008f0916f1 0x1a8e24d81bd0b7d) (w 0x144868d8f137d 0x1450445f58bea 0xe2464d45f58bea 0x31744c747218c7a)))) (q (q (q (w 0x269c24c82ee8e87 0x80c3228d968e8b 0x1d6e27085208e97 0x199433186370c21) (w 0x1e6e31b860e8f1b 0x1482355c6ab16b5 0x329c1bc47ab8df6 0x22be52e84f690ff)) (q (w 0x109c25b86c10501 0x864741428184b2 0x1c7c467ca730d83 0x3bd42aa8eee9227) (w 0x24fe0778779101a 0x26b616d8edf05d1 0x151628185450a01 0x2224d8c64b1be1))) (q (q (w 0x24bc4a9444b8896 0x24be4c48967132e 0x1b2a4f0c4430d01 0x16aa4f3c6730c7e) (w 0x19411445ab8dee 0xc72504c61b0c32 0x13e218ec6ff0e0a 0x15cc68e47058716)) (q (w 0x297637a8524941b 0x7de0fb81f90e19 0xcee347833b0e99 0x1d3647e80c111fd) (w 0x29ae00280c11085 0x6c008801711a2 0x2a7e1e7852094e3 0x3882550c389185d)))))) (q (q (q (q (q (w 0x2ca2144c5fd0512 0x3ae2555c3b50d3e 0x327404583791056 0x2ac600c801d0026) (w 0x2b1e4bb864312d9 0x2b3663580c112c1 0x1c64290870b0c45 0x2b9638b8c1895bb)) (q (w 0x2be623c801907c5 0x269458ec2db1835 0x2be429181171222 0x15cc0f2876f0b9e) (w 0x316c35e4b298b06 0xd441ac847b0df6 0x2e94572852104ee 0x2be4594876f0e2e))) (q (q (w 0x160c0f2876f0b9e 0xdf42904b2d8ae6 0x740098b5386f6 0x1c642b985830032) (w 0x2acc4884b5b965a 0x11ec08b8add042e 0xf6c49d85cf0a46 0x7943b78b2d16b6)) (q (w 0x2cb63b781e50b96 0x2ca25adc76f1af9 0x11e423d8ae515ba 0x160c59681f5086e) (w 0x2b965ad8d1d0ae6 0x2f123d5c6f50f55 0xdf44158b298ea2 0x10dc009801d0032)))) (q (q (q (w 0x28345728b0719b6 0x52a572c76f03ca 0xcb45f34b2d8dfe 0x157e2bc855e96b7) (w 0x32d2318c6311c7d 0x23ea5bec6b507b6 0x5c25d2c85b010a 0x3862032ceed00ca)) (q (w 0x2ec39c4ba98652 0x12740f840bb8e82 0x1f3c41d8318975b 0x2f061958b7e975f) (w 0x1cf45fec71d1029 0x2ff2603c56117e2 0x144ac4bfd8e3e 0x39c41784c138182))) (q (q (w 0x27467f80f10e16 0x1cf439d85490ce2 0x187a60cc39f0e26 0x1c641ea81f503f2) (w 0x359443f4c2591a2 0xf5438c8ba70816 0x23fc002874c90ff 0x309e2ba84368e9b)) (q (w 0x298c3ff843d0f89 0x9cc12043c98792 0x1f12139c1ff1846 0x307c41e82ff05c2) (w 0xf2600083c90d0a 0xbec02780dd1cb9 0x8943028da50602 0x7d459740dd843e))))) (q (q (q (q (w 0x1a1c78547ff83f2 0x138438881f6965f 0x309e2c28c269847 0x1b241f88a1711b1) (w 0x285e0f984990e42 0x3caa611c7251845 0x3b6c1d28c2b8e56 0x1ffa61ac6710c06)) (q (w 0x15243a04c5387aa 0x16040cb4c578a06 0x325e00088cc98bb 0x32d60fc81f31cb5) (w 0xade303871d056d 0x315e1c085e518ad 0x2322611c7171845 0x7cc31286350d4e))) (q (q (w 0x139c21b4cb983f2 0x1c943af8b24997b 0x1c3c34386029997 0x73a667c1f903e6) (w 0x3fc33641cf8b0a 0x2132336c2db01ee 0x397c4648cf99352 0x4400d86350c5e)) (q (w 0x33fe30381f3002e 0x1c5c24084831b55 0x1c5c0ae84369a2f 0x345e68b81b29a3b) (w 0x13da4b9c0f712e5 0x358e07b8d4389b6 0x10c467e84810a45 0x33f61a182650036)))) (q (q (q (w 0x33f667e8d1d11e9 0x1bb426c86051449 0x3b9a6b2c8e31186 0x359453c84f70ab2) (w 0x28ac176830504ea 0x363e16d88e31186 0x381a6d5cced11e9 0x293c67e84270c0e)) (q (w 0x5c00d8011109e 0x33e446c4db99136 0x1a46d2892d0596 0x36e452a814510b2) (w 0x10e467f8d8f01e2 0x73447181f319fa 0x5c00d884f1136 0x452496c011149e))) (q (q (w 0xf8c6a981e30312 0x6bc2918481015e 0x5c008801b0366 0x24b447640af84c2) (w 0x181c1a180af11aa 0x6c427889b039a 0x13b40088a4f002e 0x32e472f40af9c56)) (q (w 0x195435341158c0e 0x23d20c4c1f903e6 0x213c05788431a5e 0x226c00b80110036) (w 0x78e6b8801e815f 0x78a130c32b003d 0x4400d80f1015a 0x181448941e3802e)))))))) (q (q (q (q (q (q (w 0x2fc439e87cd0dce 0xb6c47185611b16 0x28ac07980f90efe 0x23d2302c8c30656) (w 0xd0c15f836d0ed2 0x5140348e2b1b4a 0x7c1a0860511aa 0x5c008801b04b6)) (q (w 0x4540f181cd04ca 0x99616d84ed11e2 0x31dc10082251dbd 0x1e641218da51b82) (w 0xa945f34341843e 0x35e41a046059606 0x125c0f1826502ce 0x238c002811511e2))) (q (q (w 0x13b444d81cd05b6 0x2bc16d816311da 0x233416c88ec822b 0x2342057c0af022a) (w 0x27aa08ac2db1d3a 0x138416d8c1b022e 0x6c0088843022a 0x45605788f5002e)) (q (w 0x58e2db81a30b81 0x167c5d5819b0a75 0x2bd45c78d650e3a 0x78e6c587cf02c6) (w 0x235447485590c5e 0x1d8c3b4876711e2 0x38ac1a283471096 0x2bc16d88e31186)))) (q (q (q (w 0x6c0088937022a 0x15640f14265802e 0x18bc16d88e31186 0x172a0f1c347068a) (w 0x78c46a8cdb184e 0x23c4568887b03ae 0xd0c42587171712 0xb6442780af05b6)) (q (w 0x6c0088937022a 0x38ac4748265002e 0x26a469a8d1c8683 0xd0c08b88d91096) (w 0x18dc71582ff1386 0x7cc1328341043e 0x45416c884f05b6 0x5c00d8011126e))) (q (q (w 0x1abc1f1852a84cb 0x1c5c3ab87590e12 0x1d9c1a18607022e 0x4400b801b1096) (w 0xb6442782db1836 0x4449b8265022a 0x99671580170036 0x1d642e7847b184d)) (q (w 0x5f443d87690b96 0xb6c0f18ad111aa 0x9944748937022a 0x2bc715884b0686) (w 0x2be00880170036 0x1c5c0578bc711e1 0x213c71583431096 0x6c49b811505b2))))) (q (q (q (q (w 0xf8a057c0170022 0x12a421b411588f2 0x172c2e785710afa 0x9962be8b0483c7) (w 0x13da0f1c76903c5 0x2bc45e43419532 0x2f1c1a9889a815f 0x16942db47998b4a)) (q (w 0x24b616c88d09227 0xed41e18523109d 0x220416d82ff022e 0x6c00b8011043e) (w 0x24b446643c3815e 0x21344d481891a3a 0x23641e186150d42 0x7cc17f8c7b022e))) (q (q (w 0x18dc10f80af08ca 0x212c44082db126e 0x232400880170036 0x12fc34486e08787) (w 0x213c42c8d1d05ae 0xfe428a876700ea 0x11ac23986ed109a 0x45c46c869f0d42)) (q (w 0xbfc63d86150c26 0xb6c42583c30772 0x24dc440821f0c6e 0x4400d80af08ca) (w 0x1da42e740af802e 0x7e40f98ade8787 0x29da2fec5fd0d36 0x6c31183db197a)))) (q (q (q (w 0x7e40fa80170022 0x270e5e48602925b 0x5e647188c302f1 0x23b253bc0af10a1) (w 0xe342fa88f111e6 0x271c0bc86ed1086 0x4400d85dd0a2e 0x17f20bcc3e7002e)) (q (w 0x17d60fc81f304b6 0x1cc1fd8afd14c9 0x20344058b47108a 0x146c2db83b70aba) (w 0x7cc4ea851709ba 0x126447188c303f2 0x191c00088430e26 0x5c00d8011126e))) (q (q (w 0x23c20bcc17911b2 0x6c49b817914d6 0x23b20bcc0170022 0x5c008801b14d6) (w 0x20cc5a288808bfb 0x2b7e00b80110036 0x28ac16d87350de5 0x321c440851106ee)) (q (w 0x2b456f85dd0e26 0x15742a6887b02fe 0x210c2db85490ac2 0x23c449b86470002) (w 0x5e4092811d0bfa 0x126400b80110036 0x2b4052801e82f3 0x16dc2a485051102)))))) (q (q (q (q (q (w 0x210c270849919ca 0x6c0088179109e 0x210c38980a5802e 0x5e600b801b0022) (w 0x1a4c1da8a5f0c05 0x17f64fc88f482ff 0x23c443d870f067a 0x297e2a485590ab6)) (q (w 0x5e624c81790b6e 0x34443068d8f14e5 0x11bc311842510a2 0x5c008801b0d3e) (w 0x238c46181f903ea 0x19c46d5460d876a 0x1bd4440860d0d92 0x21ec027833d0bfa))) (q (q (w 0x156c2a58b8711e2 0xe243908a9d0aae 0x5e441985b70a92 0x191c00b80110036) (w 0x197467d45fd8932 0x384451288dd08ca 0x296c14d869f1d12 0x153433986d10d92)) (q (w 0x1c4447888810aba 0x230c0fc81f50d86 0x20cc24c83e711c6 0x29400b80110036) (w 0x5e42db85fd1086 0x6c00884990c8e 0x2b4a052c8ed002e 0x1d743e5871b0aba)))) (q (q (q (w 0x1a941a98715107a 0x168c157889b11ba 0x1a7c74388e31186 0x1b2414d80a508e6) (w 0x19cc24c863d0da2 0x289474488bc82f3 0xaba2fec55d055f 0x14841da83f1070a)) (q (w 0x5e442784e10e2e 0x296c239829b11ea 0x19cc74386d10d92 0x4400d88330c7a) (w 0x126447188c3002e 0x1ce20bcc8f1014a 0xabe47188c30bfa 0xe041f883b50a41))) (q (q (w 0x7e40f986710c06 0x4442784e10e26 0xaba2fec0170036 0x12642fe873b1d52) (w 0x1c6c36185f50c4a 0x4442784e103ee 0x5e438980170036 0x3b6c4e142af91e2)) (q (w 0x7e40f9846508e6 0x34bc44d460d8e26 0x1cac30682af0b3e 0x213c38b84e103ee) (w 0x189400b801b0022 0x5e436187130bea 0x28b20fbc499014a 0x189424c81f70bfa))))) (q (q (q (w 0x213c38b86c30bea 0x1c4c00b801b0022 0x29d419a41f782f2 0x5c1da83e10902) (w 0x14341f388e31186 0x180a157c5a31136 0x1b2435a86711db6 0x1a7c61a86c8866b)) (q (w 0xabc0d986230906 0x12640fc81f503e6 0x226c38985dd09da 0x10ac61542af8b46) (w 0x1a7c19a45fd8862 0xcd638981f903e6 0x1b426f828f0fd9 0xed41fc851900e6))) (q (w 0x45c2fe83350c46 0x73405788dd055e 0x238c46181f903ea 0x1c4c2fa86250932) (w 0x226c1a986c302f2 0x5e60fb80a50b46 0x6c0bc871514ed 0xbcc0170022)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(2,139102516093015),(3,42041906573286160531337529889851154580),(4,121509256011858),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(20,1135026966690889852),(25,8117414157133615906949),(28,990909025943101573),(29,66800826099900788803485832),(33,7342691439533838475398),(44,9076843046387410083975),(45,14429528199),(46,81920394698802),(48,74357498236005667501695111),(50,1148550411634647175),(69,1035947774888738918),(78,1031445275242733716),(79,141304357847136),(82,734148868178690121),(84,609136323133382041685091147919),(85,932333094467502215),(86,86321663098964),(87,1335399),(90,8302030241950336262196),(92,468426593351049284),(93,309517654729598767095030841372),(94,119860593524788),(96,16979255381),(100,60480119693334),(107,4169401061504159490077),(109,73753367372096930460311716),(110,164713947643010271641226185777442778898436),(112,47830500802579),(114,60150036978055297937506438),(117,1466523),(118,83020510724199),(119,67),(130,1463706163987136516),(137,66498779238544706290983045),(138,1035942826683719814),(141,2662693),(144,468400752075923463),(148,1080981018557595760),(155,117658348609669),(164,3099323249499784232966),(165,1130538760830238870),(174,135254628819094),(175,9003056068993060733060),(176,140752589652176),(177,436899746759041055),(180,508960089374457885),(182,4612172457766893625365),(184,1148550411634647206),(186,9335011878529454563485),(188,77078319118802097913208905),(190,10805313564),(191,42041784841686105353740110576545824841),(192,1098999269652856979),(196,1085493418573504675),(198,1148550411634221218),(200,66499000473372251483439244),(202,4462669911486872350414054800662668),(211,725132322269470741),(212,62870636590030026458628232),(213,32038784983802034472189980),(218,1044961021792911492),(224,10804772892),(225,9003096605238333579460),(231,1013422629590401181),(232,4169432590551452557317),(241,9408852904619508261024),(244,222108194734179),(245,218259904036963),(246,224307217989731),(247,131398619684934),(248,604187283169560201598096449553),(260,454892702778236933),(261,10773348927599370608644),(263,11544076420),(264,15302230181),(265,15302172813),(266,15302172804),(269,262474420603587145679784525828),(272,1787976885251268612),(274,57181517258799),(276,11678310534),(277,15436464295),(278,15436406918),(294,1013430876397371444),(295,9445872500154369015956),(296,1153061708514058399),(297,594282856124500891624589729940),(298,1080990364540469298),(299,37480611392548597035008028),(303,9408979023553701060770),(304,47153494017794987226800181),(306,9445746392767196111008),(307,563003284902903825),(308,102266259734690),(312,468422195505561607),(313,468430992873725990),(315,140200551743650),(317,1148522919883980959),(320,628946386297930151885490462885),(321,8560329692229227577479),(324,9003074085041039229069),(326,28412966872730374338822148),(335,3355828239),(340,77380107959970117470109856),(341,77380144857966262831538351),(345,9408947495602228551837),(347,20771682447850262035998548050406088770),(350,71938096822548198350643345),(364,66527366406229),(367,257522056647699684107009564678),(370,12483715218),(375,131948576833616),(380,59243416400319521383055493),(388,140204713033887),(389,802216581217963559589350285382),(391,468395254383566855),(393,10256777048638680711186),(394,139103322210464),(395,67623992074276),(396,13429788191944442740780),(397,1153061708849701019),(398,9113547359708362563741),(402,5192928284126082183797983338430668),(408,105014904504479),(409,103915527094429),(410,42373990433536983394798570438916898896),(411,626464157218677831915835392145),(413,1153060609002799277),(415,1842008532686258180),(416,563000536660934676),(421,623995533130310267332200071364),(426,9003096605238333579428),(427,631415313355689950264559812750),(434,1153061704957296799),(437,141297311711368),(439,80273342496835),(440,262473514794756239832910438404),(441,6308945987),(443,30226798351064124178899015),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(455,563000534983155748),(456,47834259333127),(457,1351821),(458,11953940561512800755716),(459,11953940565911115702276),(470,954875284611965060),(471,1026932878649892996),(472,1026937276696404100),(473,1026937276964839556),(481,140202833739936),(483,633902377990326996945912193174),(484,6076921120926359558517743523849076584202354530036112127475716),(485,12027736546106405347334),(486,12027736550504854511622),(496,963883583378350214),(497,1035941177416278150),(498,1035945575865442438),(501,77380661380308374385868959),(505,16980386005),(510,954878033323925636),(512,73752334255334215948337289),(515,4464607521177263185969),(524,120960574849181),(525,68726054076475),(526,53881573187643),(527,125908377215123),(528,97317852872742),(529,17249050676),(530,15053020595190753755202),(532,923326993851793540),(534,9445872513900546457788),(535,932334193106534532),(537,986377388634980484),(538,609136625549358371544742027314),(539,119860593524899),(542,53881573171238),(546,32988905840659),(548,747659117976141924),(549,9887945740058032709636),(563,9003074083391570215053),(568,2150187986168168849249794175631432),(570,9445881479862276055190),(578,9261373541367915528358),(587,57181517570055),(592,139100905914530),(593,5838979091),(595,1148555359436529823),(609,1144046260170203241),(616,1080987069898621072),(617,1085494517682479270),(629,9224362942036186472595),(641,120960574849172),(645,1130537661654278292),(657,14430027926),(660,118211393167510),(664,65894242622850079749456006),(665,52232909922324),(666,1035937873579024436),(667,77380661402795036441329823),(668,1040449725517078678),(673,118208238616711),(674,9003056068992658219204),(680,2535563671855448907461402672087084),(681,68726725247027),(687,1148538315798208669),(690,4612194982366663966756),(693,2150173130585465956269840052797468),(694,1008892638194090080),(695,8523427200731180466312),(710,1085487370991116421),(714,1135030266232471708),(716,77380550627779193949782220),(717,1026930677142986857),(725,9039760383413524357277),(739,9445881521099197178046),(742,633902378359595182179548192902),(747,140204712960173),(749,15436906723),(751,981897982155915292),(753,3099179117818564100100),(758,1098998719897100436),(761,46733271146525),(762,9298258023415658881187),(763,604185166959516967586600624276),(766,9408947497255321641123),(767,1062977070777794724),(770,262474724200155164433950539806),(772,747659117640581172),(779,1076488417469587590),(782,9408924972109419585698),(784,563007134804648013),(787,508966138433806372),(789,495452590638293065),(792,4169428079254102941764),(815,1144000073769394261),(820,4169432591649823129647),(821,508963938873499696),(822,212951378866001688198241230854),(823,896304297448521863),(832,13429734148748914294828),(833,15053101672080754704428),(834,1648379043718479918),(842,262473816140654823666065055750),(844,1080994217999302828),(845,1135039063399170220),(846,631425591254555267487008948396),(849,436900845800628241),(850,1648378493358686254),(851,8560320698775009566884),(853,74357830281905344760897734),(854,5192923329041194570895913798467746),(857,77380144830928721678827695),(860,3468379745208492269596),(861,1144046262788341966),(862,1080995317645164718),(863,1144046262788145326),(864,32038969451238373051219972),(870,633901773675207329297907171490),(874,17249050720),(875,9408947495606993428642),(879,2656412220204165152772),(894,720663361621180479),(898,382851053202341893),(912,4612194980717128228937),(913,262470492295739760873408970758),(920,3837314625584044212231),(927,490925348289396781),(929,8412201745202163761205),(930,1080922741421121609),(933,454917444139032629),(934,139102583201844),(936,140202162667718),(940,140754603065534),(941,135254360367302),(944,9408978976266580131912),(949,887268507200036917),(953,1751936540138848260),(954,7010483411371720622227),(955,1769950938648330244),(956,1787965337157812228),(957,414377898519330836),(958,1751958533056086060),(959,1823994134176776196),(960,3318039),(961,3984965149814021595204),(962,468429890140897318),(964,139100904914972),(965,15089760920264280948740),(966,66527634972710),(967,29140413980717),(968,3350797),(969,9335097462319832662148),(970,563009333223735334),(972,77078356160909031961780303),(973,544996034964373574),(975,3252503),(977,139104663568468),(978,3350807),(979,9076843046385531273315),(980,1139540462862049332),(981,16443433158),(982,3350811),(985,1148549861475606648),(986,29140078272532),(987,3318049),(989,1026889442101403700),(990,3252517),(991,87421308928120),(993,3350821),(994,1769972931565568044),(995,14352044320389790793794),(996,1783483730447679532),(998,1819512527466643500),(999,1842030525603495980),(1000,1013431426018943096),(1001,53332153114655),(1002,633901773564598933446817456290),(1003,3350833),(1004,9003042556542897201189),(1006,168797668373308219157782227323025587585030),(1008,102266460979345),(1009,5192923330250267910396295674830996),(1014,2150175607069896720337864199553028),(1015,1148557009375518910),(1017,3219781),(1018,3252549),(1019,1153061699319554118),(1020,3318085),(1022,508963939410526255),(1023,1071983719337214115),(1024,3252551),(1025,3285319),(1026,3318087),(1027,9408947495607328972962),(1028,168798831488399070400004514319924462108700),(1029,14942340130748496445506),(1030,14610298737421724516418),(1031,604183655986723406334272274580),(1032,544992186539229222),(1033,544996034964398118),(1034,309519165997544756919495245870),(1035,3318097),(1036,539803519761609985081052635269),(1037,1148553161084338338),(1038,262474119626695511910847709250),(1039,132503634845858),(1040,87421308928052),(1041,1013431426018943123),(1042,3318111),(1043,80273342496875),(1044,1076490610653593680),(1045,65894390187793823386845316),(1046,1148550408748392593),(1047,633901773896676362166604251298),(1048,2150187981331801415933833607741446),(1049,1026900988382969956),(1051,1013429776953188487),(1056,900800198816596040),(1057,954843394345042004),(1060,1134987379439861884),(1061,139647775719556),(1062,1080944183911415920),(1063,963850593599782998),(1064,1035908187637710950),(1065,1008886589873487968),(1068,657604719426961424),(1070,10133848102),(1071,9445872508950864896200),(1072,1080973871395962929),(1076,68916188025306308254924816),(1078,981897982155816976),(1084,1031445275242807497),(1087,574474001627545014367587459234),(1088,80273342496820),(1095,77380587593330981982404770),(1100,1148557008704086178),(1103,633901773527669425848631042248),(1104,711649014467035166),(1111,414377898989232148),(1112,837764648178663557),(1117,65894242622850078675615876),(1119,510092958412860430718069817464),(1120,309519165997544756919897989124),(1122,486445941139087380),(1123,981897982156275784),(1125,77380587593330981109899426),(1127,262463237892181762718379950084),(1129,77380661402831870080860319),(1131,9076879066384309362793),(1133,77380661434341676591579256),(1135,508960089911697440),(1136,623995532539951397781544075397),(1138,508963937866719277),(1139,307042076661112988414421516332),(1141,563007134804615245),(1143,77380661434356521609388238),(1145,4612231016111485501508),(1148,69218862391226615509000252),(1156,9335115478367811158180),(1161,436899746759172127),(1162,486445941139210293),(1164,468429891147628597),(1166,1085494518890438791),(1168,125357748330601),(1169,1031445275377049801),(1170,2150098844208105591415719610859524),(1171,10773389486384832880644),(1172,262463237818372264577114210310),(1173,71637415128354257066598598),(1174,626472017819391810482799739043),(1175,623994622598536329341751165000),(1177,119860593524856),(1179,80273342496888),(1181,1148557008704381135),(1183,2535563671855190644012429787316228),(1190,93547249921231250682651869441436558726696766229594118),(1200,981901280825409620),(1209,14647097636781151133702),(1217,995357646566178889),(1224,3837377677628765970468),(1230,16912310364),(1236,1085493418036633764),(1238,262469584678947763226843168772),(1240,508967237542551600),(1242,1139534415615606836),(1250,463924093772251215),(1251,51682885672982),(1252,6383316631413488566420),(1253,563009333223923780),(1254,4612194980716322824245),(1255,89617714692196),(1256,140202833838288),(1257,468430990793293846),(1258,463922444504735766),(1259,131401304367238),(1260,140754603065555),(1261,7822131103828367884341),(1262,544759509646406076895413289100),(1263,8254898198),(1264,13429734148748914237484),(1265,4161183766),(1266,47832916992031),(1267,563012083211083824),(1268,563003285574426644),(1269,140202162667670),(1270,140202162667679),(1271,954846142989500446),(1272,51682885287958),(1273,9002970490153102114949),(1274,8744711522236567945300),(1275,495453140528439366),(1276,1148557009576755388),(1277,262472003637517751443241058334),(1278,10805313566),(1279,140202833838240),(1280,140202833838239),(1281,1031441426750709908),(1282,140202162692246),(1283,82469144133684),(1284,9076870068535266394286),(1285,17247993976),(1286,16980386011),(1287,74357498236005668642955430),(1288,9003024534998502449353),(1289,9445881522748867313852),(1290,118210990096519),(1291,38550918220047121570990814058422804550),(1292,116561051746388),(1293,990909029768831124),(1294,127008291610825),(1295,9445818456959310438560),(1296,3557064724),(1297,9445872508951536042172),(1298,262470492037476332793191841836),(1299,76473561146694288360972489),(1300,1148541610709139598),(1301,4026966036),(1303,716158662482231432),(1304,81919253839900),(1305,1044947826982305928),(1306,1153060607593439420),(1307,140754468741333),(1308,7382818917),(1309,1040449722295435396),(1310,10805313588),(1311,116559037857876),(1312,117658549485654),(1313,1153060607593250925),(1314,56631627382820),(1315,3136216737647807332357),(1316,1153045210403151953),(1317,140752589553823),(1318,4612240007916302082068),(1319,83021986971678),(1320,563017030140600349),(1321,959379434061930644),(1322,905311496099233937),(1323,1099004217455689861),(1324,936835043887792261),(1326,134704604528790),(1327,1031413931375829077),(1328,1153061709319946478),(1329,32039670540121858879045636),(1330,110620881945345169050697806),(1331,5172633493308612027631452107825302),(1332,4026966052),(1333,9334710100518767632471),(1334,37783101313563761207377956),(1335,1139531116677685405),(1336,139102583545977),(1337,4161183782),(1339,1035917534291869828),(1340,436895898602479645),(1341,5866771765802279403640),(1342,9445818464106941382829),(1343,8302016732800856170616),(1344,1148555905367113890),(1345,508960090515300369),(1346,454914145604223049),(1347,9408681738693791424662),(1348,1026930671908069428),(1349,1071983720276877513),(1350,563017029805252677),(1351,508960089106333704),(1352,4169432588350818664516),(1353,59380540940341),(1354,563009333223923732),(1355,4612172464368527114300),(1356,68725651431484),(1357,563003285440069692),(1358,4169419070955336572998),(1359,1108003719927685321),(1360,3984965150914137202761),(1361,382843355278901268),(1362,8117414157133615865989),(1363,436895898602283028),(1364,436900846605959197),(1365,609139043474784634827592032327),(1366,1148553160883396798),(1367,633901769136772302178475384885),(1368,4564081967666118052877509807964262),(1369,3557081110),(1370,47833453740054),(1371,8560320698775009263749),(1372,66498779238544706425299091),(1373,68725651243059),(1374,563000534983155732),(1375,1031445275242299525),(1376,855771900802088983),(1377,1148553160883134623),(1378,67623992074260),(1379,125358687723606),(1380,7674732831760427630725),(1381,4868332964281059952614886513688712),(1382,9335034403677772824780),(1383,66499000599473590939918484),(1384,562996686222671901),(1385,563017031214735452),(1386,135254360367254),(1387,9076897086833086128283),(1388,563017031214342189),(1389,113260906021007),(1390,1071983719337214118),(1392,66498778860209895488528420),(1393,1098996520874180756),(1394,16980386007),(1395,1035937871297044532),(1396,139648648274052),(1397,562997787881807901),(1398,9445818464106941358256),(1399,113260906135695),(1400,562996688168656916),(1401,69521647356559219467255944),(1402,68725181653069),(1403,66497856833787026402869393),(1404,8486484173537817460935),(1405,135254628819142),(1407,66497856833789775383339156),(1408,56631157776457),(1409,60480119693382),(1411,9445872500153832251552),(1412,7674777890300112265352),(1413,1153054010859184288),(1414,1153045214363123869),(1415,563017031214735420),(1416,9076870067985173766183),(1417,9076838540034976899143),(1418,117111142907997),(1419,4169432575156343152648),(1420,3910993503941007040542),(1421,936859236700323909),(1422,6912647190),(1423,66497856896837421320347796),(1424,126457259958377),(1425,12819161239),(1426,9445872513900143747260),(1427,77380144830940816776732848),(1428,8043748805519796175046),(1429,77380661366797577248817318),(1430,138003139313814),(1431,1139543212379906212),(1432,132506722295971),(1433,8892371100950437871782),(1434,468418346611146769),(1435,131956697145449),(1436,139654084034609),(1437,1080950779504418839),(1438,4058752127208035786790),(1439,9445818464105330507885),(1440,126459139006569),(1441,8560329696077853819015),(1442,6778429460),(1443,119989355976491107170304004),(1444,77077544328550300773507217),(1445,32038858784288028546547734),(1446,1135039057157390385),(1447,1080980468465827889),(1448,122407650373614628820762655),(1449,9076766447255224893572),(1450,14430052487),(1451,262460819450183661710485979152),(1452,562996688168853533),(1453,37782842856461102850752541),(1454,77380661402831871288901794),(1455,1153061709118619711),(1456,1080989263015518260),(1457,131954818097257),(1458,6612318099878378303702498200322054),(1459,9445818456959310471328),(1460,9261364533069014925476),(1461,77380144848956864352297136),(1462,9298185943824139460677),(1463,1080989268317249641),(1464,42540427933790804778730348264128422098),(1465,1026930674324283444),(1466,9298185943824139755625),(1467,4464621031974131597329),(1468,55529364168754),(1469,61964864639088881522802824),(1470,9408884439714182652111),(1471,563012082606768181),(1472,851249056633888821),(1473,14315051745353585434628),(1474,4612172464368527310884),(1475,4169432588350818648072),(1476,1153061709319946430),(1477,91816200634404),(1478,2150190453584585906418744278794244),(1479,123314603042287727034376258),(1480,123314344747336099095494722),(1481,436899747496984607),(1482,436899193781739549),(1483,9076870068535265902691),(1484,9408924972111030116527),(1485,9003096605238333579453),(1486,490942942623146004),(1487,83018967064646),(1488,15301746793),(1489,53332421550148),(1490,75321378766864),(1491,127008023060627),(1492,68723033915437),(1493,436899197338517535),(1494,73753330465034204296585233),(1495,307042076882518952194490089516),(1496,7010483411371250819207),(1497,140204712845471),(1498,57181517660230),(1499,57181517684806),(1500,7674777890300112208007),(1501,77380661434362020106969276),(1502,1148536116574019785),(1503,5192923328738667914020240177209492),(1504,563012082606710813),(1505,5838880775),(1506,139652608147660),(1507,140204713099454),(1509,9408924948467973095583),(1510,3431418694817707868166),(1511,9261364524271848161428),(1512,62129588469840),(1513,5192923328738667846466245766652052),(1514,88521222373392),(1515,118210990170247),(1516,58281029312565),(1517,436899747228540957),(1518,1153061709319823567),(1519,37480611392548597034950684),(1520,37783101295547713162223652),(1521,1144000072963760149),(1522,17614096554156082120650568836170743836),(1523,3910993503941141299230),(1524,544758000333995134207485255828),(1525,8389484636),(1526,25841073643542),(1527,68725651243067),(1528,68725651234845),(1529,1148555359906619582),(1530,936845489248256136),(1531,1148557009576886460),(1532,9408979022454189424813),(1533,9445881487010175377565),(1534,37783470270965980770877486),(1535,33853833920188962826453008),(1536,486445941138825221),(1537,127008023158985),(1538,6913040437),(1539,2535581007852144903101537122107421),(1540,1148557009711145198),(1541,58830852235300),(1542,1148557009375387838),(1543,9003056068993060732965),(1544,27491079413798),(1545,1139533859148005463),(1546,68725651152941),(1547,30225949719762040749342724),(1548,69218862391205173286895669),(1549,6912622614),(1550,9408924948467973087389),(1551,468430992672219143),(1552,454910297112125460),(1553,1148557007630540963),(1554,1044962120633180246),(1555,1013431426018992285),(1556,12818202662),(1558,77380661380308928101482672),(1559,486445941273698372),(1560,468429892825489444),(1561,1085498917339742412),(1563,56631627382837),(1564,17247993968),(1565,1153061708514517182),(1566,508962288800735305),(1567,9408924972110828986569),(1568,963883583378350223),(1569,1153060606586691772),(1570,3837359659931050491912),(1571,108312969494662),(1572,37782769240639187515318308),(1573,57177154953221),(1574,1026940575633997924),(1575,1040449725718405270),(1576,1148550411634532553),(1577,1071983719337238691),(1578,468427692459982865),(1579,64380760693730304969900069),(1580,623995532539951397781544075412),(1581,77380661434358721370620077),(1582,68009936513062992759390348),(1583,995412079304810661),(1584,1338795032723997551525299774078980),(1585,2271899778577775274351287710793772),(1586,2150187984959095415146879673450502),(1587,68725651497020),(1588,77078097884011393944461478),(1589,981902380337037398),(1590,50583642480708),(1591,1148553160883462334),(1592,170158797759864815615706548080821821030404),(1593,140754603065503),(1594,3837377671030823256069),(1595,4094124070),(1596,9445881518900173791430),(1597,6913040463),(1598,77380661380308376600780976),(1599,4058752127208774099017),(1600,8892371093253386739848),(1601,1085487370991116408),(1602,68725181423645),(1603,40545916528959928319303275651009159238),(1604,1148557008569884834),(1605,77380661434362020241383586),(1606,77380587606848379209236642),(1607,906206264896267624863181963310),(1608,4612194982366664065072),(1609,8855446076609772716231),(1610,1148557009576755357),(1611,954852739321233495),(1612,14462706768234515324934),(1613,37783101295547713162223684),(1614,1080983771162443888),(1615,1010193228122421060965725913120),(1616,68726725247067),(1617,127008023060630),(1618,9076843046387410583686),(1619,1044949476249747589),(1620,70126110207823587592184006),(1621,77380661420849021933371598),(1622,508960089106333713),(1623,7674750867053080666247),(1624,7564070402610823307400),(1625,923348437818286213),(1626,1062977070777933987),(1627,66498484090639526938181777),(1629,1648378491747811367),(1631,4612154448320548937801),(1632,1153054010859290825),(1633,277331515718200808123054522372),(1634,64987548235618360952504452),(1635,6862963503626974257287),(1636,56628204453895),(1637,1148557009375502524),(1638,1139528917520589001),(1639,1139543212245418147),(1640,436893149621911583),(1641,77078097884011393944461510),(1642,1076486768202145926),(1643,981886983952621719),(1644,508960090515800137),(1645,1153045213558153376),(1646,3837377677628094857224),(1647,135254360342687),(1648,77378263064863272210792593),(1649,1148557009711120574),(1650,508960090515644448),(1651,4169450606599229276177),(1652,7785431311700773118084),(1653,51682885672991),(1654,1148557009039884445),(1655,510088726582195969156782882950),(1656,436899747228942367),(1657,9003074085041173471396),(1658,1108003720128938134),(1659,140204712829085),(1661,589329584920792348176835461254),(1664,56631627538505),(1665,454914145604149268),(1666,1153054010859135136),(1667,1085491219550249117),(1668,68725584339004),(1669,9408924972660920205478),(1670,1098999269653364869),(1671,125352446599220),(1672,15089819494550180372486),(1673,1153061708514181295),(1674,1085495618804056136),(1675,77076954032733892203765910),(1676,67076786634805),(1677,936859236700815493),(1679,990909029500035205),(1680,12684927108),(1681,139652406370436),(1682,74357424376962983069810822),(1683,8781695141207319584934),(1684,9408884439714182586569),(1685,116558702747783),(1686,1153061709118578919),(1687,140202162692255),(1688,1013430876330598560),(1689,51682885484566),(1690,1153061708514320574),(1691,14430101639),(1692,139102651064477),(1693,77379554422519023688474774),(1694,77380661434358721370972322),(1695,1148536116775346377),(1696,9445872513899338244253),(1697,50583239294995),(1698,4462640200925449885942090529144952),(1699,8855432568010047725680),(1700,1040449725517054102),(1701,262472306053458110236139733022),(1702,12818202646),(1703,140202431144134),(1704,716158662347915399),(1705,905310946343420049),(1706,1098995421161300116),(1707,1148544913002610895),(1708,1153045214430625949),(1709,1013427027905642644),(1710,135254360342663),(1711,87970057216021),(1712,37783470230429187420225597),(1713,50583239565331),(1715,135254628819079),(1716,563003285440184388),(1717,81917643235378),(1718,68723033743380),(1719,563017029805056045),(1721,1031441426146295955),(1722,64078972100322948356833412),(1723,1153045213960470685),(1725,17614238560735380151456110419145769004),(1726,17181712592),(1727,1153061706366836926),(1728,633902075796053850299794063534),(1729,72845344589573134576918664),(1730,77380661380308926490812592),(1731,2597141),(1732,1837536825943253050),(1733,563000534513369133),(1734,131957436235919),(1736,9445881522749001474210),(1737,9335151509363181977757),(1738,103907406004260),(1739,3837377684775725768740),(1740,9002979499001624297605),(1741,9408924972111030313161),(1742,8560329705974398500998),(1743,463918595878494230),(1744,5192923331761572848961157552636076),(1745,1031442526463664276),(1746,66527366086664),(1747,1148538315932745878),(1748,140754602672239),(1750,508960090515800143),(1751,131949449257033),(1752,1153025970829394077),(1753,1108003719927611415),(1754,589329584920792349826102902918),(1755,9445818463007429492847),(1757,73753035317191154398240964),(1758,18777495598732707600222072009180463110),(1759,1153054010859290829),(1760,5838782483),(1761,563017029469773901),(1763,1080949680596918300),(1764,139653278539881),(1765,436899746289025041),(1766,1144031963700273247),(1767,139654083846249),(1768,711654512695975969),(1769,734153266762137700),(1770,9445818456958303469725),(1771,508963937866604583),(1772,2150192940647671120549324127567876),(1773,4612231016111485394997),(1774,20605326119329653072614739004164243522),(1775,131949516365876),(1776,4464566973385440542788),(1777,1022438075987951764),(1778,53332622811168),(1779,86321663099000),(1781,436900846203306001),(1782,1652857348336697348),(1783,1026938368556441637),(1784,4169459613798484222000),(1785,1008926177124515936),(1786,262470492037476332790507159556),(1787,1080990362527146086),(1788,3837359664329499680836),(1789,9445588753034396278929),(1790,495453140527923222),(1791,5192923329947888899567644306800796),(1792,55528894382100),(1793,463926292661215285),(1794,8744747577974843482260),(1796,508960089106333703),(1799,1143983031003349012),(1800,279808000370424893023302664236),(1801,1918587497101152796676),(1802,119687567288493311217205314),(1803,12818636853),(1805,120960574890117),(1806,8117526773515532419205),(1807,9076870067985174806567),(1809,9999654948),(1810,604184865318429932429323190405),(1811,9076870068535266394247),(1812,9335151509363719110844),(1813,6912720949),(1815,436899746758762513),(1816,4169459613796068098093),(1817,468414496642465809),(1818,468414496642482183),(1819,33551602663459632861003820),(1820,1765445692438200350),(1821,8080529676185585819798),(1822,896282853213249574),(1824,720658413684662405),(1825,68726724984891),(1826,9999712309),(1827,6308945939),(1830,11678310551),(1831,1139534415213011077),(1832,3394583752918373408805),(1833,139653412757609),(1834,468429893160902701),(1836,262474420603564631530274086916),(1840,68726725238869),(1841,1080989265834221673),(1842,14430027935),(1843,1080990362527146036),(1844,802215371997027567726993408004),(1845,563012082741321781),(1846,117107921231941),(1847,1035941177416278159),(1849,55531914469381),(1850,68723436593188),(1852,9408979022453518598306),(1853,468429893161099269),(1854,544992186539368455),(1856,990909029164556421),(1858,56631157776415),(1859,68726725271643),(1860,68726724976693),(1861,508967238012370989),(1862,436895898468458528),(1864,12684795957),(1865,1031445275242373253),(1866,716158662347989127),(1867,135256373649558),(1868,127008023158934),(1869,1153025970829262897),(1870,56630687711263),(1872,9445818437715709255840),(1873,468418346611163153),(1874,9039976579837755703462),(1875,8855464037675525013524),(1877,88255422205023813929861124),(1879,544994935318159380),(1880,7637807818416556523665),(1881,9335065932723455115348),(1882,633902378211998689599824347293),(1883,1040457422299799716),(1884,8892371098750475092164),(1885,1139532216055480440),(1886,1139534415614607388),(1887,14764736564),(1889,57177826041861),(1891,1026935627428962436),(1892,32989308690452),(1893,1153061709319823550),(1895,7181320242),(1896,9408924972109151125670),(1897,508966138500735047),(1898,1067415241073745991),(1899,74357461319990176701268134),(1900,1783483730447704081),(1901,1031444175731146949),(1902,563000536124137532),(1903,262469584605138265084973432836),(1904,105009199357983),(1905,1139532216055480372),(1906,51683154124822),(1908,468407899371388964),(1910,1148550411634647238),(1911,3099179116718851145732),(1912,1783487581959700529),(1914,119688268305299409180672066),(1915,3099179116718851170310),(1917,4161183791),(1918,17614238568165740544017971682778382365),(1919,62870046294216368882516103),(1920,139654956056663),(1921,1153060607929000096),(1922,3837283095438514511909),(1924,262463237855265752723526688774),(1926,6778486837),(1931,5704687621),(1932,1026886689765105714),(1933,32038858784289677948207133),(1934,436891499951816733),(1936,51682885550111),(1937,454903698095996936),(1940,75566940623001157109457074),(1942,9445872508951536042203),(1943,1153061708514320543),(1944,1144040755028369479),(1949,5192923328738667914020240177209365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c008801b14ed 0x5e60bc88f483ef 0x308c468800511d9 0x37d20bcc17911ea) (w 0x340c26d8c3d0046 0x2e8c47188c3150a 0x2a7402780a50172 0x20cc1c4863d07f6)) (q (w 0x233400b80110036 0xf32147c49902f2 0x155c4068801015e 0x2e41fd804f051e) (w 0x24dc0008ba3153a 0x6c419863d0712 0x238c46180170022 0x5e446680a50932))) (q (q (w 0x188c0bf892c851f 0x5e452f88cc82ff 0x7cc0bf42af851e 0x29dc38781f903ea) (w 0x12644618ddd0d3e 0x44427828f0bba 0x5fe47880170036 0x8c3bb80af1931)) (q (w 0x13d427d804f09b6 0x230c0bf838307e2 0x191c24c82af0002 0x23d20bfc179119a) (w 0x2ecc44d460d8f32 0x5fa31ec59f11ea 0x213c478863d0c1a 0x5e446686470002)))) (q (q (q (w 0x29400b801b0022 0x5fc38c8a7682ff 0x6c0088001109e 0x5e44668647002e) (w 0x183638b88f482ff 0x58c0d089e31101 0x170400b80110036 0xe0c33c89ca8f33)) (q (w 0x238c46189fa8f97 0x20f632387cb0002 0x185c496ca4f0a55 0x185e37b86fb0eba) (w 0xe0433883530c06 0x2e43648a1711ea 0x7e40f9847308da 0xa3c052849907ce))) (q (q (w 0x23343238001109e 0x6c008893702f2 0x17fa239c89b002e 0xe041a986030c2e) (w 0x3a1c5d188f50ce2 0x1e6444d8473107a 0x4427817f0c1a 0x4400d89370c8e)) (q (w 0xf9c0fc81f3002e 0x5e446680a50932 0x20bfc2af051e 0x4400d89370c8e) (w 0xabe0bc88cd002e 0x238c4618e8713f5 0x180c37d892c88e7 0x18343cc84730ce2))))) (q (q (q (q (w 0xa3c0fc81f30ab2 0xe0c1c082af109e 0xfe423683b507f6 0x191c0bf8179119a) (w 0x5c00d8011126e 0x29da239c0a50932 0x18f46ee869f0ffe 0xed4236847311e2)) (q (w 0x191c1fd83f90706 0x29424c88c3126e 0xa3c2ee8179119a 0x44157884f02fe) (w 0x29da052c0170036 0x213c05288c91806 0x5c00d801114d6 0x5c00d8011126e))) (q (q (w 0x353c5e9843682f3 0x75c47a86b50ec6 0x3c407e831f10f6 0x22f41018b4514d2) (w 0xf5462986511066 0x233405788dd184a 0x1b0c535884f02f2 0x4449b80a51192)) (q (w 0x10620bcc0170036 0x210c5c283810a92 0x19246ed8203122a 0x19cc00d80170022) (w 0x3adc64b8c2482ff 0x21ea147c1f30ca2 0x23c4440832b02fe 0x1924147883302f2)))) (q (q (q (w 0x232449b80af11ba 0x5c008801b014a 0x5fc5bf88bc82ff 0x2374324828f1066) (w 0x24dc05288c9015e 0x23c400b801b0022 0x153465040a582f2 0x5fe2c0850282f3)) (q (w 0xa3e31285f51cc5 0xcd2157c5710b95 0x19cc46c87130bfa 0x15c421b43358d92) (w 0x1c4c14744738afa 0x7941e1428f9cc6 0x7d423c8ed68beb 0x1a7c19a45fd83f2))) (q (q (w 0x121c2fe83e10c46 0x2bc46e87150bea 0x1b0c14781e503c6 0x29446a81f903ea) (w 0x24dc53588f10a1a 0x23d400b801b0022 0x18bc31d8dd283c7 0x24dc0f188cd0002)) (q (w 0x78e00d8011002e 0xf0c2e585fd184d 0x21ec0ef87690e2e 0x213c44088f1190a) (w 0x5c00d801103c6 0x2b9453b80a511aa 0x29446a81e3109e 0x233400d8011002e)))))) (q (q (q (q (q (w 0x172c2fe8472851f 0x2bc0f283c311ba 0x235438b828f0ed2 0x440f1884f014a) (w 0x29647a80170036 0x1bb42a48a430bcd 0x2eac64f41e389f6 0xcd62b187ca851f)) (q (w 0x187c30c82b50d7d 0x17f62ac85b68ac7 0x183628180ad0bbd 0x2d4a30bc7e313f1) (w 0x18664258717014a 0x7c1958ac51831 0x210c50180f1015a 0x2e140788b148c7b))) (q (q (w 0x20cc33982031d5e 0x192400088430c7a 0x1864635837d06f2 0x2942198429085e) (w 0x1e6616586d08c7b 0x24dc535863d1091 0x10a4217861918d6 0x10cc46380a50866)) (q (w 0x18f60528429085e 0x15742a685a11449 0x1b442e085bf0536 0x81c18b47cb8d92) (w 0x2202103cad90652 0xa1c57f43178c7a 0x183231ece050c06 0x2202306c5490aaa)))) (q (q (q (w 0x14042c087e384c2 0x21ee2ce85b6907b 0x1c4c41e8df30932 0x1834569873d189a) (w 0x210c1be83790e3a 0x29ac42486470002 0x10a4217861918d6 0xc5c49b80a50866)) (q (w 0xb0c6eb82408c1b 0xddc3798307102a 0x1fd40fd830b0a1e 0x168470a87130c06) (w 0x16dc62686710cf2 0xdfc569873d0e72 0x210c1bc836f104e 0x29ac42486470002))) (q (q (w 0x10a4217861918d6 0x183449b80a50866 0x88241ec3170932 0xedc6fc851b071a) (w 0x1f2c3e48a250b66 0x1b243688e890536 0x142438988330ce6 0x22042ef8ad9015a)) (q (w 0x20f42a4855d0ac2 0xde41b788270932 0x191c000884306fa 0x18646358a6b1092) (w 0x2942198429085e 0x16ce3068317126e 0x20cc00f832b161d 0x14042818713021e))))) (q (q (q (q (w 0xdf44408a6b1092 0xc5c32380011086 0x10bc30c8c6b126e 0x2941bc84330852) (w 0x1604130873c8bbf 0x37cc44085df0a92 0x191c00088430b66 0x18646358a6b1092)) (q (w 0x2942198429085e 0xba2130c317126e 0x3134389860303f6 0x16ce3a086710ce6) (w 0xde41bf801f0656 0x212432380011086 0x10bc30c8c6b14d6 0x24dc05284330852))) (q (q (w 0x177e13086eb062e 0x210c1bc837f0b65 0x98437586470002 0x31ac49b8a6b1092) (w 0x10cc214842f0c32 0x31322d9c317014a 0x32fc37a81bf03e2 0x1f14512875d0f62)) (q (w 0x1b4434f829b06a6 0x16cc39983290d92 0x16dc2d085a31142 0x209c36184990b82) (w 0x183418b864706de 0x212c38f86e70e36 0x24dc535884904c2 0x10a4217861918d6)))) (q (q (q (w 0x177c0b380a50866 0x16cc0bf8df28b67 0x210c1bc85df015a 0x24dc18b86470002) (w 0x10a4217861918d6 0x2ea2d9c0a50866 0x1b243688c150536 0x16cc44045df8e66)) (q (w 0x44218b150b67 0x31ac49b83170c8e 0x10cc214842f0c32 0x22046b580a506f2) (w 0x98437585b30e6a 0x31ac49b8a6b1092 0x10cc21784290c32 0x7944ff4261814a))) (q (q (w 0x16ce3958f28862f 0x18362058dbb0695 0x114c1078037081d 0x18661a585fb0516) (w 0x141a3e5c6e91509 0x295c1bf483d8222 0x1c042928d5d0256 0x1ce2461c70b0df2)) (q (w 0x13c63247cb8f96 0x126454e8b871da6 0x23661c485570a96 0x2de203dc07b1dfd) (w 0x19341fc48e39576 0x14346e685ba925b 0x270e0db81cd0ac2 0x19e42db87310fd9))))))) (q (q (q (q (q (q (w 0x26ec6e784990702 0x17641aa89550c06 0x19c449e89b31d6e 0x23e44aa47318e26) (w 0x394c10d8613077a 0x80c4cc8731134a 0x1ba4373893d1366 0x1d0413c81fb0e7a)) (q (w 0x383c07880f901e6 0xcac5f88969071e 0x270210dc561190a 0x264427a47318ab2) (w 0x24f61db880a8fdb 0x2646248855d0b81 0x141a355c3db0d55 0x11474045f78bee))) (q (q (w 0x33c23e80c493ff 0xe3a0edc1db142f 0x28b60fd89ff0a92 0x2442521c64d12a9) (w 0x296e07881fb1442 0x32a52fc9691b46 0x173c04383690512 0xf7424081e5028a)) (q (w 0x148c51d8edb15f2 0x355428288f50ae2 0x17e42f88a5f0bee 0x138428380451a46) (w 0x21e4b4871314b6 0xed44dd8b331349 0xfdc5c38217043e 0x514034864d0486)))) (q (q (q (w 0x126c3268b348197 0x7ec06581e110ea 0x141c0228d230702 0x296c4aa871309c2) (w 0x262c4df896914be 0x1846524087810e 0x15e40ed801280c3 0x15e400940cb8b16)) (q (w 0x335c0c742898b16 0xcac44b857903ae 0x97414389c1071e 0x141c48882110e22) (w 0x27fc02280410a92 0x13840fd812f1a46 0xf6c29042118426 0x21c10a42138e32))) (q (q (w 0x138452e850687bb 0x8441ee8041008a 0x1b82020c969010e 0x15f45b34045889e) (w 0x8462a08164810f 0x1a121eec3230d81 0x5b405d45f19bda 0xcb433d87408177)) (q (w 0x25541cf81c282db 0x1c4c729864d1b9e 0x11a425245f79b92 0x372a252c5c10b76) (w 0xbc448845f98ac2 0xbf2342c1fb01e2 0x12645ff4a5b9696 0x107c19181bb12aa))))) (q (q (q (q (w 0xa5c1c785bb0b6e 0x91c121854902ca 0x27242fb81970a82 0x974135828b050e) (w 0xe4c10a820f112e 0x22e40fd89b30436 0x24440b2c0051382 0x25a46e6814500d2)) (q (w 0xa5e020897b137e 0xe0449681c31e61 0x21d459c8c550936 0x212c03e807912aa) (w 0x27242fb814f048e 0x83c44b87130516 0x1a40fd821b042a 0x17e210ac0051382))) (q (q (w 0x854488428b837a 0x25a414b898b028a 0x1044bd89bf1316 0x128c2d18b18842b) (w 0x2f0c7778e471b82 0x288416d82e91752 0x85401089110436 0x144e081fb1366)) (q (w 0x25ec4df898b12d2 0x86c44b42158082 0x144e08911021e 0x26fc4b4804112f6) (w 0x391c5e18ef6852f 0x373451082db02ca 0x86c14b81fb15d2 0x1044bd80051382)))) (q (q (q (w 0x2c620b2c9bf12d2 0x2ea417e82ff0332 0x45c16d8a69026e 0x27040fd89b302ca) (w 0x25a4020897b000a 0xa5c10a8911137e 0x270c44b41659316 0x27044c5816503ae)) (q (w 0x25a4020897b000a 0x317444b4165937e 0x83c1438a690656 0x79400289c103f6) (w 0xcac51642158726 0x8544ff8581112e 0x8564bd80051382 0x43c44b832b0d09))) (q (q (w 0x27040b28911042a 0x26fc020897b000a 0x24fc633404192d2 0x21740a24165901a) (w 0xe5a10ac0690462 0x122c404421b8876 0xa5e1ea8eb8850f 0x225a21dc3a11079)) (q (w 0xe0461b45f7821e 0x1a163738d608bf3 0x5fa404c3ab05f1 0x15bc1f2417f821e) (w 0x17022b7c00d0106 0x2daa41ec55915ea 0x1f444046918d22 0x149a496c0350212)))))) (q (q (q (q (q (w 0x10c42cb49c38256 0x5ac39e49c9884e 0x16ec26e871d0a76 0x5ae2b08e15101a) (w 0xefe1df81250a35 0x222516c31f1059 0x28b40c1874104fe 0x24443d68791029a)) (q (w 0x168c2da8425113a 0x216c3bc83bf0b3a 0x242c2b08bf10516 0x243c244816b0932) (w 0x23dc483850d0e9a 0x1eb40a681848113 0x17ac212802d0056 0x2412015c38d1bf2))) (q (q (w 0x168415b87671a5a 0x158436188f70b6e 0xac044414d8e36 0x60a015c90711ee) (w 0x391a044c18701aa 0xc22580890b6a 0xc5ed802a8007 0x53424484250f22)) (q (w 0x19f433f86731216 0x1cf43a086e70e3a 0x2dcc145891117e2 0xf9c481890711ee) (w 0xf3c00940038ac2 0xe946ad402b9056 0x3562b880bc8113 0x53625e84b10179)))) (q (q (q (w 0x2c20b5c10d0289 0x4ac44041838576 0x2c2452c41858262 0x2d4a0c3c083095a) (w 0x4d651d81350266 0x2a745c3806d0799 0x2f213fc4990c96 0x172a15bc4af0976)) (q (w 0x2d65858dd5016a 0x172c585808701a9 0x216c03a8da481ab 0x6e4410889c8577) (w 0xe3647e8a310222 0x2c0a1dfc2e10d81 0x54c0d8444b876a 0x1eb63388db68f23))) (q (q (w 0x20ae32582c90da1 0x1d52516cd4d06d9 0x2f452cc3510e56 0x34a463e86a90452) (w 0x182438a818d00ca 0x23ec48285d91222 0x190c687864d0c6e 0x243445e80010c4a)) (q (w 0x17543cd46098d86 0x1a244958903076a 0x13b457686e50d3e 0x23fc6288905121a) (w 0xf0a495c4b70c12 0xf2252ec901147a 0x28e43098c7b01ba 0x240c2ea82731cf6))))) (q (q (q (q (w 0x23dc21c892b0caa 0x87c1f386c3120e 0x244462889050c6e 0x376486860911fe) (w 0x204434f83b518f1 0x9ce10f87171472 0x2f434f844b1a9d 0x19543458d850dba)) (q (w 0x241431b82731206 0x1c5c40d890d18a2 0x9ce45e860911fe 0x22f413982d51035) (w 0x9ce30488ff0e2e 0x7ec40989a91205 0xafc40382410d3e 0x87c31b827301ba))) (q (q (w 0x1c5c45e8c51120a 0x243430488ff1222 0xb5c15d890481bb 0x243445e82bf031a) (w 0x33c04a881a84e7 0x1d442d81e1097e 0x23fc38b88bd00d2 0x1c243ab40958c12)) (q (w 0xd0c1a2889d13da 0xaee38b82e105f6 0x31541c4838b1d55 0xaec3e48bff0f7a) (w 0x3694121822504da 0x24343268907043e 0x1e0c2ac890e84db 0x121c37086710d1a)))) (q (q (q (w 0x193c4818a8907f6 0x9b448286a915da 0x25430488ff0d86 0x23ec486864d04e6) (w 0x240425d8a5c812b 0x25648880dd012a 0x196451c87ad1541 0x9b62ee88fb120a)) (q (w 0x15642598b3f0f95 0x2984395890f017a 0x216c13686a91a5a 0x23ec326838918aa) (w 0x1aa432786dc8577 0x2be46d983008793 0x276437083430e56 0x112e38b87590ea6))) (q (q (w 0x2f408b83b51b4d 0x1a7c3578dfd0c2a 0xf24482821f0896 0xf2647d864d0d16) (w 0x240452e872b056d 0x240c13682bb1a5a 0x9cc04a881b0792 0x22f406e88fb0c9a)) (q (w 0x23fc4888717121a 0x12dc59340958c12 0xb4425088ca81bb 0xaee0a8818e84db) (w 0xf264808a3d01a9 0x1c32225c0e30a49 0x141429f8a3b01d2 0x1c6438984e10896)))))))) (q (q (q (q (q (q (q (w 0x1c64355444b8bb2 0x3b6c34481c2897f 0x1aae32688fa8d1b 0x300c3d6c6371209) (w 0x386c0c247cb8d56 0x112e007844a900f 0x13842928a570309 0xf8a465c7190e26)) (q (w 0x216a495cd4f1ace 0x120c0c14a578516 0x23ec323890a8307 0x102438983ae94bf) (w 0x10262818505089e 0x28ec29184050229 0x165a007c015001e 0x20840d68159029e))) (q (q (w 0x1fc06180791102 0x3a05fc451017e 0x227467888ff030a 0x1fc03c80bf1102) (w 0x24042a48487117a 0x2fe732889c801f 0x15242e040c38376 0x29de572874c94eb)) (q (w 0xd6c48883691afd 0x216c03f808d03b6 0x21f424385c10376 0x152424385c10372) (w 0x22740c28a771202 0x1d3423c8523025e 0x22745d98910950b 0x152424385c10372)))) (q (q (q (w 0x2f42bd887d0e9a 0x2a144da890108a2 0x1314717885a936b 0x353c1ea87ac950b) (w 0x2b163b38d2c9577 0x14fc55d84c90a6a 0x26d422885910862 0x1941f045359222)) (q (w 0x1d9c30443e19dda 0x244429a88ff1bbe 0x13046ef453591fa 0x2f229ac5350d56) (w 0x297a304c4a9143a 0x15c405e82b70952 0xd2a55dc53508a2 0x2d841cf87130bb2))) (q (q (w 0x121c5428adf8c4a 0x24044da84510a92 0x15e443e86ab1576 0x399a3d6c7ad0a6a) (w 0x1eb405e84ab15be 0x26d422885350d56 0x1c244f988208a6b 0xd4c3ae81b30dee)) (q (w 0x227408789110e2a 0x165c2e08cf1036e 0x11ec23e84a91202 0x11442a48487017a) (w 0x1aae60188ff136a 0xe343648a030f75 0xd4c3ae81af0d3e 0x6dc44e89110e2a))))) (q (q (q (q (w 0x150448085c119e2 0x1aac27185710a7e 0x121c2768c0311fe 0x26d448785350a92) (w 0x164429e85208d57 0x23fc38c860907aa 0x114435588fd0002 0x18264858535136a)) (q (w 0x1bc426d86c105fd 0x1b045f687cc8d57 0x1aac57880f50efe 0x2fc40b683f900da) (w 0x6141da889d0042 0x5742908cdf022e 0x21f400088ff0e32 0x15c42ba853d11fa))) (q (q (w 0x121c48388f7017a 0x242c29a84510a92 0x182447d89b5121e 0x17647528bac82db) (w 0x1b4410b85e51206 0x1d41228247162e 0x12c442d890b0596 0x121c0b6847b08f2)) (q (w 0x5b630488fb0a6a 0x2340c588210359 0x1f84062418b83aa 0x244438a8ac30316) (w 0x121c45e8cf1113a 0x11f423d89010a92 0x272426881d5001e 0x1144304816d0992)))) (q (q (q (w 0x1c643ad400f936a 0x164400788ff0317 0x5b42648c930862 0x3e30489b508a2) (w 0x1c6429083b51d45 0x14f447e800111fe 0xadc47d885b0ae2 0x14d424384c1098e)) (q (w 0x2b14488416d801e 0x5b42c884c78a7e 0x134600789b508a2 0x131c05e84790eb5) (w 0x134438c800f08a2 0x134629f8ac4898f 0x1c5426882b30b2d 0x23fc678889d1222))) (q (q (w 0x152424388bd098e 0x5b4480800f08a2 0x100c291400f936a 0x230c088834b030a) (w 0x11441cf8da30e26 0x1d7434f879a82db 0x353c65583b506be 0x240c2ea89110e2e)) (q (w 0x3c48289b502da 0x24420b6c53f0862 0x32ac48844c79a9e 0x27ac48844d18a3e) (w 0x1e6e0dd85c08c13 0x1314260885b1202 0xd9c0c747ad890e 0x4340468cab0f77)))))) (q (q (q (q (q (w 0x17042ca81b71222 0x121c48084cf02da 0x147c2a0853f08f2 0x4bc44e87ad030a) (w 0x22f4015853d0c12 0x26d42a4800f08a2 0x5b42e184d082db 0x1824097889d0f5a)) (q (w 0x11e4015853f0a7a 0x3c2288549117a 0x12a426380bc82db 0x2f2268c16d08a2) (w 0x244442d8d4f095a 0x134448085c10376 0x5b4291812f113a 0x5b62288549090e))) (q (q (w 0x18c0d6c0a10359 0x22740978523022a 0x24443b3809489a3 0x2f42bc809591fa) (w 0x134228fc4510966 0x5b4007887d0372 0x2f42a0851f036e 0x121c2e084510966)) (q (w 0x11e405f44b38a92 0x12cc42d84cb0376 0x152424385af0b82 0x150a05fc16d08a2) (w 0x45426344b39a56 0xadc0b681158966 0x170c2e280b501aa 0x2d600780bf1202)))) (q (q (q (w 0x5b42b885750229 0x1d4205fc5c5001e 0x11ec48880d593b2 0x170c05f80bd15f2) (w 0x2fe007816d08a2 0x164427087511221 0x2fc2648c930862 0x26d40b680b508a2)) (q (w 0x1bac630873c816b 0x87c18082ff1b82 0x23dc24b88210042 0x45c44e816711fe) (w 0x6dc44e83530366 0x2f42e08cf108fa 0x121c2c085791202 0x447e84510a92))) (q (q (w 0x243c29a80b511fe 0x2fe0078905136a 0x216c47d8ae71d45 0x15c405e814d0952) (w 0x447e8451090e 0x3c29a80b511fe 0xe8437a8506822b 0x3634410838d0eba)) (q (w 0x22741a981b1035e 0x150429e84c9036e 0x27242e08cf10a7e 0x2fc08a89010b2e) (w 0x3c2288549090e 0x2d447f800111fa 0x2fe4da86c30a6a 0x6ba08ac571056d))))) (q (q (q (q (w 0x2f434f854101da 0xd4c3b38d7f0eb2 0x170467881b7113a 0x2fc48581151202) (w 0x24142288549090e 0x23fc00088fd001e 0x3e4888535016a 0x2d623d847901a9)) (q (w 0x243205fc68b0385 0x307c66440ed801e 0x1db4250888e822b 0x5b6687890c829b) (w 0x1acc0768f2d0179 0x9b40a680dd0dca 0x1a1c31288bd0eda 0x5364868ddf02da))) (q (q (w 0xdc20b6c76d04d9 0x1c5c6c841b1805e 0x1d8c38b8c8a84db 0xe365728900856f) (w 0x9b2259c92d0819 0x1d3445e84cb8ec6 0x4bc6a944d1921a 0x1344488451f81e2)) (q (w 0x14d6015852289a3 0x176432882b50c3d 0x1aec35f871907aa 0x14fe03e840c856b) (w 0x24422a1c08319d1 0x2a9c2a4887d192a 0x150c0a280f109ee 0x13a426a86fb117a)))) (q (q (q (w 0x24343a684e111fa 0x245524595836e 0x2f443e8789030e 0x61444e8cb30372) (w 0x1474061885b025e 0x139c26a81b70b2a 0x24343a684e111fa 0xb4c1b48da08013)) (q (w 0x12b420683b31032 0x1a061c1d7067a 0x1bec38484d114ea 0x4340c28522800f) (w 0x30c42d849f000e 0x1b0c26880bd0056 0x138427386fb0e12 0x1d3427485430012))) (q (q (w 0x75c19e88bd121a 0x434662840c800f 0x1d3c129845908a6 0xcf40eb80070b1e) (w 0x1bec38486c309a2 0x24343a684e90a86 0x6146ba4007917a 0x2a9a061c4e109d2)) (q (w 0x1b320c3c14501e2 0x164c053836306d2 0xfc56480cf017a 0x127c206885b073a) (w 0x61c28e85c1090e 0x139c26a86fb0186 0x13a42a180090b5e 0x1c43e855b117a))))))) (q (q (q (q (q (q (w 0x24343a684e111fa 0x216c24f85c0814f 0x21f42ad80a703c2 0x1d3427088fd000e) (w 0x1d341c68009121a 0x2ef44884007921a 0x24343a68007017a 0x29e47789108013)) (q (w 0x1d3426380c387aa 0x2421886c3121a 0x109c36180c28013 0x1d32061c90d0e9a) (w 0x109c361890d014e 0x1c6429040a78012 0x24343a68007014e 0x1e21180090186))) (q (q (w 0x2ed2004c7171811 0x240c2ea83b5029a 0x1d341ea890509a2 0x150c20640a7921a) (w 0x148405e84e908ae 0x1c5c05388bd1a9e 0x3e486800f0e9a 0x22f400787ab105d)) (q (w 0x2460682b9014e 0x242c3af87250e9a 0x3e4868911000e 0x22053c2d71bf5) (w 0x53648880c38d5e 0x1d34003890b001e 0xb427c4007921a 0x12fa007c20b0716)))) (q (q (q (w 0x13c1e641878c9e 0x172a1c6c3f107f6 0x206a1d9c5cf01da 0x97c62d43cd8e2e) (w 0x108e3b68717079a 0x352225fc3531761 0x4ec01c44c787be 0x44401c44d1830a)) (q (w 0xece3b483b28073 0x138448889eb027e 0x23ec24d879a827f 0x20c44e854910b6) (w 0x61409784d100fe 0x1346276850d140e 0x4fe268813f1201 0x232c12381ff1205))) (q (q (w 0x87c3608905058e 0xbf418082e105c6 0x13463e5890711ee 0x1d9c2f28c550791) (w 0x1ef4485873b1d56 0xb1c76c82cb0356 0x1bac17982450486 0xd1c1a28167120e)) (q (w 0x1f2c03a84d11222 0x45c0c28021121a 0x30ea163c12f113a 0x19cc3cc42f38ece) (w 0x240c179890b093a 0xbfc10f89051196 0x13441a18911058e 0x61408b802100ea))))) (q (q (q (q (w 0x2972163c90d0f96 0x17a21e4c4870932 0x1b24117869f172e 0x197433983c90da2) (w 0x232c17989031216 0xf9c10b821f120a 0x1c5c1a1890d0f96 0x3a4c48144d19222)) (q (w 0x33c0d580ed161e 0x59c48382bf0592 0x2024481451d811a 0x90436881fb0ce6) (w 0xb1c42d83c90a3a 0x1bac4888347068a 0x22740eb84d105fe 0x6140888117025e))) (q (q (w 0xb1e48687cb027e 0x1d9c1398eb506d9 0x244438b82c71216 0xb1e0eb88bd0686) (w 0x240c0ff867f0bd1 0x87c36089051196 0xc0437782e105c6 0x241c47b82c705fa)) (q (w 0x61448687cb0042 0x19fc48142c7822e 0x241419688cb0e76 0xb84171821f0d82) (w 0x23dc17e83010dd6 0x295c51e42e1920e 0x167c51243c983c2 0x16ec19684890a3b)))) (q (q (q (w 0x158478e873d0b82 0x1bac1d989010372 0xd1c268891105fe 0x21f41e482e1068a) (w 0x8448388f7058e 0x45c0c2812f113a 0x12640a6890a858f 0x152477181b90b82)) (q (w 0x393c43e8d0d1202 0xb1c4878d390e22 0x4bc44e818509c2 0xf545db8904829b) (w 0x3b4481840d076a 0x23ec4038da30742 0x44448687cb029a 0x4fe502813f030a))) (q (q (w 0x220417d805f0df9 0x184c08881090dde 0xed40e6821f028a 0x4fe09f8910829b) (w 0x61643e8a31145d 0x10e28080430a8d 0x32aa0c8c5790321 0xae453042c78e56)) (q (w 0xae63928757105e 0xae2170c48919a1 0x6fa1e4c7110ebe 0xeb2268c24500ea) (w 0x31a21d6c03f08b6 0x1ea2cac6f90dea 0x119c231407b8972 0x170e130884c88cf)))))) (q (q (q (q (q (w 0x1d3a2e2c0a511d1 0x16cc00c45d58b12 0x2b4444345b38d6a 0x18264ab88ff12f2) (w 0x1ace5b18daf12a1 0x24344de8ad11125 0x447f46bb92ca 0x25da35fc8fd121a)) (q (w 0x1e0a37ec9650182 0x444217475f8712 0xe7c05f47ad8212 0x12dc20a40bf8e26) (w 0x13c0268ab4896f 0x242c479890e809b 0x317c59747cb9206 0xe420e1c6870386))) (q (q (w 0x8843bf82fd0de2 0x395439d48078946 0x1ba433f86ed0c82 0x216416b8bf49013) (w 0xfc40348075090e 0x2324058838919ba 0x30fc31283b507b6 0x273c59886a90ffe)) (q (w 0x4400d80af11ba 0x29447481f9002e 0x2cc23ffc35306a2 0x206605288e90ca6) (w 0x138417e81170a49 0x1c5416d89e5109e 0x286405788dd117a 0x5c008801b0686)))) (q (q (q (w 0x20be13b83531136 0x43128b3103ed 0x23a441787ff11a2 0x24223ffc277014a) (w 0x7e40f986870caa 0x273a0f9c0a511d2 0x7e605286410c6a 0x16ec2df854d1af5)) (q (w 0x15f4499482f9bca 0x2944e7484d8ae2 0x226e66785c4814b 0x37da0c4c1890b89) (w 0x1d9c79748c38c6e 0x23a62bf8eb29197 0x2a92458c25d1161 0x1c3c51348f383aa))) (q (q (w 0x37632a80dc9213 0x1752496c4e91385 0x1d8c69e45d58e22 0x223e3b6888e936b) (w 0x2eba4e1c76d1919 0x1c6409a49cf8cc2 0xf1e2e283c6826b 0x7423eac76d0fa9)) (q (w 0x18dc58141d18c8a 0x10de21b8ab0940f 0x1fb243fc1f510fd 0xdcc5a347ed8712) (w 0x1516389854486e7 0x19b2382c0ff0e09 0xdd4355466d81de 0x177e5e885de86eb))))) (q (q (q (q (w 0x2c20f8c64b03e1 0x31e06780c7055a 0xab665287151b9d 0x2e7a355c6491371) (w 0x10142e44a19876a 0x41c4118a19028a 0x7941e883d90b86 0x135c5ac8dc71186)) (q (w 0x46ef80c10d56 0x189400a82ac880b 0x44618b370bb2 0x15d418b8dce802b) (w 0x170c03e8413106e 0x371c3128405002a 0x30435584d716b2 0x104200ac0011bbe))) (q (q (w 0x4341d181451432 0x2d646e380150106 0x30459b8ddf0d56 0x794000862509ae) (w 0x1dc40f28d04802b 0x13dc5f581b0855b 0xdec77641b189ea 0x2f1400e80190026)) (q (w 0x104e3958d2c880b 0xab400a45c98eca 0x289e32189969433 0x231c20286411899) (w 0x172453e84af0976 0x96c3b286250d52 0x7e446444059642 0x24845cc8a8083f3)))) (q (q (q (w 0x7e43548d2d0eb2 0x1ffc3ac41f98eca 0x10140fc8b208c83 0x35620fcca190002) (w 0x4c2e144058ed2 0x40fc86b29193 0x207437941f99432 0x19344a946b39d9e)) (q (w 0x28645218000903b 0x156439e41f983f2 0x295e31b895c945f 0x1cf253ec7651495) (w 0x256a552c71d0a5e 0x12447464ab18182 0x2aee6088240956b 0x2b0e32883a30c01))) (q (q (w 0x2b26183830505f9 0x1c642ec8651141d 0x1a1c5b48b24941f 0x3572568c70f0eda) (w 0x15f44634adf8e2e 0x42c0c04ae98ae2 0x304002895c8217 0x6ec2d185be8303)) (q (w 0x19e45f24af1893e 0x1cf439c8ac904fa 0xa74152861495fb 0xfe410d83f695ff) (w 0x2c260e28e3a960b 0x2c562e584510b9d 0x5aa21ac4350a31 0x87c4e9416b8106))))))))) (q (q (q (q (q (q (q (q (w 0x73c01549d38c6e 0x54c2ba8546839f 0x138c2b8887882a7 0x2c9e1868d88964b) (w 0x18741148a590051 0x1aa438a88f10ece 0x176403281711a52 0x289c40e86371346)) (q (w 0x431289c10d56 0x1cac3ab46ab937a 0x23c632983e4903b 0x2882026c04b0099) (w 0x2122513ca691e12 0x30b252cc07f00f2 0x1842954b2f8ece 0x1862030c4e70e32))) (q (q (w 0x1c4c2ec8eb7073e 0x4c409588488c33 0x136426d87229663 0x268a59ac4fb09ee) (w 0x2ce610b821f02e2 0x29f2314c629185d 0x23c42064a7d8982 0x20c70d80ed082a)) (q (w 0x4fc09688210742 0xed440889029043 0x204620a840d0caa 0x240c478cda91471) (w 0x204610f8811073e 0x2414329818d165d 0xd4c3b388bd1022 0x20442438a849023)))) (q (q (q (w 0x29f448081850ac2 0x232c4108007121e 0x3b4204418591fa 0x16542008ed08813) (w 0x36941228905042e 0x8142f8440180d2 0x90c73e8a3918f6 0x194c5974595843e)) (q (w 0xafc1608595120a 0x1b0c09f88ff11ee 0x240c68784090802 0x3442728109083e) (w 0x20c03e8ba51102 0x23f448688fb00d2 0x1d8c45e82b88583 0x100645e84228573))) (q (q (w 0xadc4818a890f05 0x4fc47e88bd0ce2 0xade2a48725000e 0x1e24204c1b90b81) (w 0x297c24c82b71426 0xae42a484011216 0x1d8c5d988fb113a 0xade38b890d000e)) (q (w 0x1d045fe85a51b59 0x127c3cd42b98e7a 0x205418382fc8803 0x16940d0859f0e72) (w 0x17042db81a30bbe 0x1f2a15cc8f70572 0x106404e86ed0702 0x153443e8a3108e2))))) (q (q (q (q (w 0x243c48385490ac2 0x126447d848d092a 0x1c7423844239216 0x123421187390dd2) (w 0x241c3688499092a 0x108e000890f1216 0x12e405e84e310f1 0x21420684ad01da)) (q (w 0x15845184471873e 0xeca2cac5b7190e 0x33022f8c901147a 0x4fc3a647898eca) (w 0x29dc487479b921a 0x1ea443e47cb921a 0xe2427d85490ab6 0x1ea6338800711f6))) (q (q (w 0x24142f587190f4d 0x204610b821f0462 0x1bbc2ad8e1305fd 0x20861c485eb0fda) (w 0x200421e8e1104fd 0x26c4237880d14c6 0x1ea441082390bc2 0x23dc48386750cee)) (q (w 0x1b40e88ba30a1a 0x12646f083b51022 0xe243e58901170e 0x1974486874d11f6) (w 0x1b0c2ee890f000e 0x2a8446c41d18c7e 0x1f2c48081d10f06 0x1d3428688f7120e)))) (q (q (q (w 0x1c47d863f0712 0x23f20e8c90d121e 0x243c3a681d1027e 0x1f1c5c141d1921a) (w 0x1d04102871d0d0a 0x19cc31f8b8515a6 0x2ee05d8a9484ff 0x9fa21ec5f11221)) (q (w 0x241c21e84990b62 0x18fc0e888eb11ee 0x1a141f48514887b 0x2b4c3a0827f0dd2) (w 0x18fc47580010ce6 0x9fc2a4824c84ff 0x10f42118901147a 0x279c368846b090e))) (q (q (w 0x241c28680010d7e 0x1cbc31f86c311ee 0x9360e8890d0ce6 0x23f42ac8a5d1221) (w 0x74412688ff027e 0x1e0c5d28b1a84ff 0x24441ea8a5d093e 0x18fc13f875f11f6)) (q (w 0x23f40e889050ce6 0x121c12688ff027e 0xe041ea840c849b 0x127c64d88fb174a) (w 0x121c09f88fd0e42 0x18fc12686d084ff 0x2442126c1d10ce6 0xb2c42d81e10766)))))) (q (q (q (q (q (w 0x2ec2e043b3849a 0xecc480855904fe 0x18fc48384ed0d7e 0xb0c0e889050ce6) (w 0xbfa05dc24d0592 0x8bc38f8ef10442 0x2e145698553040a 0x19cc31f88f7120e)) (q (w 0x23f409f88ff049a 0x17a213fc1d10176 0x1b9c39a85e718ae 0x28c433988fd0c7e) (w 0x2ec0e8827f0ac2 0x85c15e889c8767 0x9dc17d81230d6e 0x9a448888bd05fa))) (q (q (w 0xc0c18283070122 0x2c3c18f81ab032e 0x158443e8a310766 0xafc4828907117a) (w 0x216c0f082c90586 0x4fc47f824d0596 0x15240e880bb11fa 0x9fc2a48ebf04fe)) (q (w 0x23f420c887c8177 0xc5c48085590ac2 0x244431483810a92 0x74405d8673121a) (w 0x19cc20389e6849b 0x8bc71e841084ff 0xe1436888fb174a 0x1c7438f8e1111d6)))) (q (q (q (w 0x23dc059824d15a6 0x177430386570c7e 0x7fc31483810d86 0x243413f86730c4e) (w 0x17c205dc1d10176 0x2ec42d82cb19ce 0x744339863f1222 0x19cc0bc8b8e8177)) (q (w 0x1aa4315890483a3 0xedc622424d8d3e 0x174c70f824284ff 0x8163228e73040a) (w 0x1d4a15ec3a70a05 0x169451243078dee 0xf5c04280e4870b 0x109c218859081cb))) (q (q (w 0x6d401b86a6874f 0x1c4c1aa40378e16 0xece0398c7486ab 0xecc03983b50409) (w 0x17ec22e834a840b 0x1afc389839f0a8a 0xece486874d1bbe 0x83a1f4ca31032d)) (q (w 0x12242df42818502 0x10f60868e408847 0x1ce22c8c5690e81 0x16c62ae85b7087e) (w 0xc4e37884db0625 0x1de410e806d1d55 0xa3a2f0c8f70f7a 0xc145f387cf0346))))) (q (q (q (q (w 0xe5408d8926851f 0x9141208c6d004a 0xd1c10c866b13f6 0x1ce413e828f0586) (w 0x2ec47b89070e7a 0x243c2ac890d0002 0x3bc208dc8fb000e 0xbc33583950fea)) (q (w 0x1c7c27b84f50362 0x1ea147c6e90e3a 0x17fc65280bd0726 0xf5432885d900c2) (w 0x22740db885b120a 0x16942e082cb140e 0x1194246866b08da 0x18648680bb1206))) (q (q (w 0x22744fd851f0a65 0xae203dc8f7120e 0x216c2e0807b0372 0x416582c30d8e) (w 0x1c4878559121a 0x9c018824680f7 0x14cc28f889c8573 0x216c15c88c11756)) (q (w 0x1ec367849f0b6a 0x244438b838100c2 0x2ec14787390ce2 0x1c4878559120e) (w 0x24344858ddf11f6 0x87c507890480c3 0x1b14090407b842e 0x13d40178061182e)))) (q (q (q (w 0xc0437882e309ee 0xa3c39c811b05f6 0x15644868ddf120e 0x23ec03d8007121e) (w 0x18648580bb1206 0x1d0454a81730bbd 0x20f457a86790e72 0x1ba40d8411b8ab2)) (q (w 0x39a20d8ce610e72 0x1ee43e087c70ff2 0x9141208025124e 0x16dc24681b10d8e) (w 0x156403d811b00c2 0x241c47d8007121e 0x377c05d890311ee 0x1342003c90d1216))) (q (q (w 0xcbc16187df0f6e 0x1864838c770356 0x8640d58e131591 0xe2c0b98061043a) (w 0x31b42cf8aa50a66 0x15642db85c1120e 0x277c57e407b8932 0x27ec0b181a10372)) (q (w 0x16dc2e088f7120e 0x1ec438f87c48237 0x241c03081bf145e 0x18624c85590b82) (w 0x1dfc26d80f509ed 0x8d40308bf10f9a 0xb2c16183f900da 0x19ac23685a50716))))))) (q (q (q (q (q (q (w 0x241c03d811b0172 0x15642db800111ee 0x20aa030c90d0932 0x1264030807b8cf6) (w 0x2e638782b680c3 0x2e4487833500c1 0x1afc4818911000e 0x2544858ddf0176)) (q (w 0x1e486890111fa 0x211418583bd0d49 0x167470a880b0fea 0x32ec63b40618b42) (w 0x28944058e43108a 0x2541db8594812b 0x1842db85490a9a 0x241c36886c90536))) (q (q (w 0x240c38984ed11ee 0x412030c49900f6 0xc2c02680731c8e 0x1361db827f0b42) (w 0x180c1c98d2107d1 0x2b9c5c385d90702 0x1784185802100e6 0x1584406887d0fea)) (q (w 0x16dc0db85490a9a 0x240c4838e4719ca 0x23dc24c804d07ce 0x37c41528300812b) (w 0x106c40a82c30432 0xc2c28783770a26 0x2542ce8e150fea 0x241c0308671009a)))) (q (q (q (w 0x240c38984ed11ee 0xe1c403404d8932 0x5dc3e68b5b089a 0x1c7c2ef82c30f92) (w 0x1ce43a086d10b46 0x157433c85c10b6e 0x241c24c807b009a 0x1a7c503404d91ee)) (q (w 0xf843ac890515ce 0x168c44e88cb06a6 0x1863b388ff121a 0x2561da8eed15cd) (w 0x227448288cb07c1 0x146c3768123176a 0x242c03080950a2a 0x23fc48883e7009a))) (q (q (w 0x27fa026c903027e 0x634597820f01da 0x195445e80bf1d6e 0x2274160818480c3) (w 0x23ec48689d30246 0x3b401b8500812b 0xe7c389840b0822 0x1844828095076a)) (q (w 0xde47d84ed0caa 0xeca04ac6510c31 0x12ca05cc6510bb2 0x280c5da80ed076a) (w 0xe7c38585d310f2 0x1b443ec8240817f 0x2272076c49f0596 0x274c08b8123029a))))) (q (q (q (q (w 0x216c5d28471076a 0x241410f80bf01da 0xe7c01b890b0172 0x240c389804d11f6) (w 0x4fc47f8911121a 0x241410b8ed0806f 0x146c74289f1076a 0x2f2026c1230b46)) (q (w 0x22f438a861d103a 0x2e61a988cb0ece 0xd4c05c88f11209 0x4fc47f804d113a) (w 0x13605d890b0ece 0x152433880450a11 0xc39e873b1462 0x24342768365063e))) (q (q (w 0x1c6c3b3813f11fe 0x171c05e86f70e12 0x1c4658353103a 0x240447d82730ece) (w 0x202436040038e2a 0x27c428b8e47068a 0x227409185a31a66 0x241438a82050006)) (q (w 0x13447d824d1a02 0xdc2ee80bb1216 0x23dc483813f11fe 0x2444480890d000e) (w 0x241403089108007 0x193447d8ddf0c6e 0x1e6c48780031a1e 0x345a001c007121a)))) (q (q (q (w 0x140a003c12f06a6 0x16bc2f84037889e 0xb1a001c9110006 0x120473740458862) (w 0x115405584c8809b 0x28403c80cd018a 0x2ae10c8aba80c3 0x2b3205cc7d50e91)) (q (w 0x2c1c05dca0d19b6 0x26a421080dc817b 0x17643278a08817f 0xc5a062c7150d52) (w 0x1fbc4b740cd8ae2 0x4163928ac481db 0x46e2b9858318d5 0x207209fc4411519))) (q (q (w 0x1f3c593414d8e2a 0x145584177861a 0x6c62bc8ace830b 0x9361f88b130d9d) (w 0xaf2139c6731229 0x4c4263427f8afa 0xa6e17183be851f 0xade4bc86ab12cd)) (q (w 0x13da15eccdb1939 0x278427d42c18ab2 0xd3c3458d80858f 0x258a186c35b0662) (w 0x2fba19ac0050182 0x77c6bb434f8646 0xe1e14e8bde83bf 0xbfc17e8ac914f2)))))) (q (q (q (q (q (w 0x148c290811709aa 0x2b241c3438b85b6 0x238a1c3c2ff05fa 0x110c66143b38a92) (w 0xe3c3a085e5077f 0x1ba407f84f51b16 0xb6c2ac8a2f157a 0x23e45bc899287d3)) (q (w 0x29a417581fb01e2 0xb6c4a783e912c6 0x1dac28144219372 0x2d92220c5490e6e) (w 0x1d72226c80516a2 0x1ad41e88471890a 0x157c17d8c9d042e 0x269c4598be706a6))) (q (q (w 0x1132242c9bb0e2a 0x12ce16d8bc309ba 0x28942598d3f12e9 0x1f34498894f08ca) (w 0x1bb422644b3934e 0x170c2f589750092 0x64c0aa83811806 0x351c64e8e1b0a06)) (q (w 0x19f44dd84850966 0x2f644cf8441170a 0x2cdc10180ab0f9a 0xb6c49889a70bba) (w 0xca4191831f136e 0x22440eb810f14a6 0x253c4dc84210656 0x514328825482ab)))) (q (q (q (w 0x35cc38585430696 0x1714389839f1406 0x9540aa899284ab 0xb6c4a7810f14a6) (w 0x1084195889103ae 0xc3c17f41559372 0x3fc3e686c10efe 0x80c5a280ab01ee)) (q (w 0xe5212ac2db0c86 0xb0427d86e9027e 0x3b6417382010fea 0x267c10f8da50486) (w 0x1f443785c3174e 0x5ac0a28a5500d2 0x15641958891129e 0x24c4191832904aa))) (q (q (w 0xc3e0008975134e 0x85c10f8a0f133d 0x25d4187811705fe 0x264c16d894f0002) (w 0x24c4191832904aa 0x25cc510430f934e 0xa7410e82330f92 0x113616d89e305fe)) (q (w 0xd4c5848d291939 0x2e9c4ba8b3b1376 0x5ac0a2807d0b86 0x230c2ec844d022e) (w 0x75c4a7830f0c4a 0x9544c9832b1122 0xc8c194815512c6 0x269c49889b90842))))) (q (q (q (q (w 0x12460b430f936e 0x136c22180310bca 0xb0454a84fb0b86 0x3c4083810d1442) (w 0x179466141078ab2 0x288454a84fb0062 0xa64025823e889b 0x1df41118a7305fe)) (q (w 0x269c60b83950fe2 0x121607f80f705b6 0xd1c4dd89ed1165 0x1dcc3be822314e6) (w 0x1ce44ba8681106a 0x13d437484d509ae 0x3dc49889a7090a 0xb9c12a844d01fe))) (q (q (w 0x41c1878439089a 0x22440aa89630ab2 0x108419583230652 0x26dc49889a71372) (w 0xf5429f85c282ab 0x38a42334223974e 0x267c5ec89930e1e 0x118422a80970446)) (q (w 0xcf42c7819708b6 0x3c407e889103ae 0x19c47534255934e 0x1c946768d410c6e) (w 0x163c39789bb1872 0x1a4c3128ea6861f 0x39e43a785630ce2 0x14e459686fb0e16)))) (q (q (q (w 0xc3c4cf871907aa 0x59c2c78387022e 0x25d439789a70b8a 0xc3e18f8427066a) (w 0x269c38c83d50715 0xbfc14e8b8c8717 0x26ea210c2db13c6 0x29e426a85270e2e)) (q (w 0x45c4f589ba88c3 0xc41c5899f0842 0x29e427d84d509b6 0xc3c448855b0642) (w 0x9545108a2b04ea 0x1cbc16d8931134e 0x11212ac33512ea 0x26ec187c7170ec6))) (q (q (w 0x108408b84610056 0xc841c58031133e 0x28ac27d84db04ea 0x3f42ad8a791442) (w 0x1cbc49889a70b8a 0x170a1c5c33512ea 0x11860b5814500fa 0x3c45a2826d1325)) (q (w 0x9b62e2833512ea 0x2e9c496830f0055 0x1182187c7170b8a 0x25d418781d704da) (w 0xd0c5e3426d866a 0x9b4187c11713c6 0x22444dd8c390e2e 0x25d439782550716)))))))) (q (q (q (q (q (q (w 0x36642e14255866a 0x9b6098812b0252 0x368c57185f91325 0xe2e1368c4f133e) (w 0x9b41c58a150251 0x25d412a89630e22 0x1c5c0ae4129866a 0x26dc094815484ab)) (q (w 0x11464e4129929e 0x17d438b809f096a 0xf541e789bb130a 0x99406682bc82ab) (w 0x544b189bb013e 0x26140f2815512ea 0x15c418b89ba802b 0x25d46a789ba819b))) (q (q (w 0x33606689631432 0x27c2fa84b50579 0x5406681e51376 0x253c4db8129130a) (w 0x27e2be8a1a802b 0x129200ac0150005 0x95462c40cd907a 0x55616a86908253)) (q (w 0x9964bd81f912d1 0x9b644381f91109 0x1b9215ec6531849 0x1db4327868702da) (w 0x207c1998b1e866b 0x22121c5c1c905a2 0x10ba242c5590ac2 0x6044b74035806a)))) (q (q (q (w 0x12ce609896a8303 0x18320c2c18512d9 0x13462ec83d50746 0x44e0898ab904c1) (w 0x2e1446280f10881 0xf6c06a42618406 0x16742dd40d58d6a 0x1426618856a8883)) (q (w 0xecc28fc20315c1 0x1d2c37684f88767 0x158e3398a6c8a7f 0x14fa108c211031d) (w 0x163c4b0453f8712 0x27a4355456b8af6 0x1e41be45738182 0x3b922cac145087a))) (q (q (w 0x15342db459f8b3a 0xbec028866c8b4b 0x170a2dac2db05fa 0xa6c18045df8262) (w 0x1d6214dc0ef05fa 0xed41fa43018d6a 0x15fc44f85d087eb 0x179e2ef8a3a8bc3)) (q (w 0x3bc0558bc30d29 0xf722f8c20305b6 0xba41eec0ef0652 0x179c0958a3a8bf3) (w 0x3dc07f83dc8bcf 0x18361e88b488bf7 0x19cc54b8c570ac5 0x186602c8b428ac7))))) (q (q (q (q (w 0x12d425488370a61 0xf6402c84108a63 0x189e00988ba80b3 0x15d4314c0191191) (w 0x18a22bac5851046 0x1bbc7394629803a 0x2caa315c2fd0536 0x19cc6734675876a)) (q (w 0x1a162ce85a48cf7 0x18a2313c0190c4d 0x18a22bdc57b0b1e 0x39e4345c5770b12) (w 0x18a2348c5c501aa 0x17e417f4695896a 0x42c2e145f985b6 0xca439f873a8d4f))) (q (q (w 0x10c421385988d7f 0x42e2c0810a8b33 0x112362c4d71ad1 0x10c28247218e2e) (w 0x10e39385770e22 0x32aa337c66f07c9 0x1c9e37d86f7177a 0x1c5c3a8847f14c1)) (q (w 0x12342d085b68e7f 0x1d2e2b08bda8e93 0x11da3a6c9e30005 0x43c52943b98772) (w 0xd4c099877488ef 0x6844f141338392 0x16dc3a8c5c102c6 0xa3b5c4990ebf)))) (q (q (q (w 0x30723c1c2ff05b6 0x1c24283479b903e 0x1bdc5e747a98dee 0x1f1e1e78e648f63) (w 0xa3e5c6531a4d 0x29cc00147d58646 0x1f7e08b85388fb3 0x26a402c5e509f5)) (q (w 0x7240d881910672 0x3c46b6409b8856 0x6c61cf85448323 0xaae35882ab0ea9) (w 0x3902211c5a10845 0x10c449545458396 0x202637b8b68900f 0x9fa346c7130d19))) (q (q (w 0x144af427f8222 0x48c3154811935e 0x322413588a512b6 0x23341a1827706a6) (w 0x20443b187151712 0x25a400080050e5e 0xcea315c001000a 0x385c001433b8eda)) (q (w 0x6ec43180a71043 0x29e060876d067a 0xb442d5856b0d99 0x2fec3cd83531196) (w 0x1db419e80a7114a 0x29e0608969119a 0x218c41682510941 0x22140dc81bd114a)))))) (q (q (w 0x23343b68969014e 0x34d478040a78182 0x1db428684b311d2 0x7bc37042d18182) (w 0x27d4243851302da 0x16ec2e082ff030a 0x1cbc053821f180a 0x2334286876d0d86)) (q (w 0x29e00182db0182 0x29c0c0810512d1 0x29e2a480c10a1a 0x27d4447870f1735) (w 0x295c3218941030a 0x1434361872f0c9a 0xf7c0c1119a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,52),(2,139102516093015),(3,1148536116372308127),(4,1148557009375576279),(5,1805979735667294212),(7,722987209224468274106188791845),(9,119860593524869),(10,16107044936),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(20,1135026966690889852),(21,8043748802220925706402),(25,8117414157133615906949),(26,7637681711578803675270),(27,990909030037299348),(28,120960574365829),(29,66800826099900788803485832),(32,17047003220),(33,76472638723911762790596742),(34,9445881518900308132059),(38,126457260597391),(44,74357498236005667703390343),(45,14429528199),(46,81920394698802),(48,4868332962466785707419261637632135),(50,1148550411634647175),(61,563012081197588525),(67,9445818456958840709280),(68,1031448024021835924),(69,1035947774888738918),(74,76171182113334440891064518),(77,66196547653035009932132484),(78,1031445275242733716),(79,1013427027905683604),(82,10939580516),(83,626470505813449910734790860887),(84,609136323133382041685091147919),(85,57177960472612),(86,86321663098964),(87,1335399),(90,1153061706769506511),(92,5192923331761572853469155495108770),(93,633901772974204046095131680928),(94,77380587521265142345572512),(95,77380144817416823284498470),(96,16979255381),(97,1148557009375387855),(98,1148550411634647214),(99,515045321926098099812703469702),(100,60480119693334),(101,547233879157993619320214716549),(102,6815199145690284639452817552310288),(106,1153061707843297487),(107,4169401061504159490077),(109,73753367372096930460311716),(110,9445818459157327061168),(112,47830500802579),(114,64987179291709346206105745),(117,1466523),(118,77078356138419077612617814),(119,67),(130,140204713058535),(131,594258674693095143397573328949),(133,1099002018432000147),(137,4462657532085520261415322724122737),(138,468430992672440327),(141,9335065932723589333078),(144,468400752075923463),(148,42374254137046760619979012013244465300),(153,1148536113151058067),(154,1040449722295509124),(155,117658348609669),(159,68727664648261),(164,3099323249499784232966),(165,1130538760830238870),(166,1153061707843330238),(169,9224385467181551575197),(170,9445818460806594502829),(174,135254628819094),(175,9003056068993060733060),(176,140752589652176),(177,436899746759041055),(178,539028040540329225041730897541738329587716),(180,508960089374457885),(181,905311496569012357),(182,1139543212245262498),(184,1148550411634647206),(186,9335011878529454563485),(187,37481238784529428497416236),(188,68726725288027),(190,10805313564),(191,123709353918621),(192,1139537163924217958),(193,131402243891334),(194,1139536064412590180),(195,1085494519158989007),(196,125908377215139),(197,127008023158982),(198,1148550411634221218),(200,81922005311517),(202,4462669911486872350414054800662668),(211,725132322269470741),(212,62870636590030026458628232),(213,32038784983802034472189980),(214,5903674260600271282311),(216,1044961022397030601),(218,1044961021792911492),(224,10804772892),(225,626471413245770012429454573768),(231,557138912068595405627115962525),(232,1010196855158174859230102298690),(237,7637744766371566289032),(239,140752589594781),(241,5192923313018056930514795263197204),(244,222108194734179),(245,218259904036963),(246,224307217989731),(247,9335137985363582984279),(248,73753330465034202685972497),(249,139103590490275),(251,1884323),(252,123703179010133),(258,74357719596867475296821253),(259,563012082606710829),(260,454892702778236933),(261,10773348927599370608644),(263,11544076420),(264,4482878044082744748514611005898892),(265,127008023134415),(266,720657307595481097),(269,11953940565911451246596),(272,1787976885251268612),(273,72544072541028086879649924),(274,57181517258799),(276,11678310534),(277,15436464295),(278,15436406918),(294,40878446666603678975598469288791932976),(295,9445872500154369015956),(296,1153061708514058399),(297,594282856124500891624589729940),(298,140202431144086),(299,37480611392548597035008028),(303,9408979023553701060770),(304,64379912066943372080160821),(306,1144038014773264505),(307,563003284902903825),(308,102266259734690),(310,8301998720048258031644),(312,468422195505561607),(313,4612194982366663966773),(315,140200551743650),(317,1148522919883980959),(319,123709353992325),(320,628946386297930151885490397316),(321,8560329692229227577479),(323,20605326109423714648438051064108302364),(324,995412629462950021),(325,563003284634443793),(326,28412966872730374338822148),(327,127008023134343),(331,8892371098751414640836),(333,477415648314703876),(335,3355828239),(340,77380107959970117470109856),(341,633902378359595188228338614447),(342,16175079625),(343,1153045214363558048),(345,9408947495602228551837),(346,76775645059170552631640265),(347,138552828133500),(348,57179235549189),(349,56826413324834500674486412),(350,1085494517279514710),(352,563003285440184340),(355,901254202544546668358113001492),(360,76473450416668802678521943),(364,66527366406229),(367,257522056647699684107009564678),(368,436892599463444511),(370,12483715218),(375,131948576833616),(377,140203907670206),(380,59243416400319521383055493),(384,1153061707843231934),(387,1153061708850176238),(388,140204713033887),(389,802216581217963559589350285382),(390,5192925804921125558695575288037535),(391,1148557009710407733),(393,10256777061285279285278),(394,139103322210464),(395,17114603740),(396,13429788191944442740780),(397,1153061708849701019),(398,9113547359708362563741),(402,5192928284126082183797983338430668),(408,105014904504479),(409,103915527094429),(410,9335137995816192049314),(411,626464157218677831915835392145),(413,139104395952301),(415,1842008532686258180),(416,563000536660934676),(421,623995533130310267332200071364),(423,68725651234869),(426,8892393620049025999012),(427,631415313355689950264559812750),(434,1153061704957296799),(437,141297311711368),(439,80273342496835),(440,262473514794756239832910438404),(441,14647138180724011745284),(442,32039670540110861615415300),(443,30226798351064124178899015),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(450,17614238573117500627372516487536672799),(451,37480611392544198384386070),(453,72845897996400045136781460),(454,807168341448901064183173947460),(455,563000534983155748),(456,47834259333127),(457,1351821),(458,11953940561512800755716),(459,11953940565911115702276),(467,1135030266232471759),(470,116561655931021),(471,1026932878649892996),(472,1026937276696404100),(473,7858875982535073431605),(476,33249260492063837212188686),(479,33853944789817235360546820),(481,140202833739936),(483,77380661375772338360148118),(484,77078356160951921170620578),(485,12027736546106405347334),(486,1148550410560438434),(494,37782842847449505079640068),(496,77077913371533560258347208),(497,1035941177416278150),(498,1035945575865442438),(500,37783064370525570580578357),(501,77380661380308374385868959),(505,16980386005),(506,7342272559683012689928),(510,954878033323925636),(512,508960090381082641),(514,1148541614803255453),(515,4464607521177263185969),(516,436899746758778909),(521,1153061708514517211),(524,120960574849181),(525,68726054076475),(526,53881573187643),(527,125908377215123),(528,2150190453584585937943940529537028),(529,436896997912944672),(530,15053020595190753755202),(532,923326993851793540),(534,9445872513900546457788),(535,932334193106534532),(537,986377388634980484),(538,4990047236500343779694527425953814),(539,557138912068617926376648736870),(541,1098995421161267333),(542,720662262109577349),(544,436899747497435168),(546,32988905840659),(548,747659117976141924),(549,69823915677937124003561619),(550,2535578526833688868117143112482836),(560,72542965488657643831722130),(563,604186074244249557507080036548),(568,77078097870500593183211686),(569,1013431426489106595),(570,9445881479862276055190),(571,117111747322013),(578,954848891298914397),(587,57181517570055),(592,139100905914530),(593,5838979091),(594,831929559901807477600748306448),(595,1148555359436529823),(601,1139533865389334624),(603,8892375591354986168456),(607,9408560140953492529287),(609,1144046260170203241),(611,1040449725516660871),(613,1148557008570081442),(616,5111771407403501718994232245035141),(617,1085494517682479270),(629,9224362942036186472595),(641,120960574849172),(644,144297005587184194982026187192956491169820),(645,1130537661654278292),(654,17614238573113873849913672600012554271),(655,8117526716334215757877),(657,14430027926),(660,118211393167510),(664,68010121084113462272213138),(665,52232909922324),(666,8043748802220925403286),(667,77380661402795036441329823),(668,1040449725517078678),(671,454910296507981844),(673,950370033166598281),(674,716154814057291909),(680,2535563671855448907461402672087084),(681,68726725247027),(687,1148538315798208669),(689,64380760693736904388812860),(690,4612194982366663966756),(694,1008892638194090080),(695,567041223198826935265332330629),(697,53332153114644),(698,1080987620459790493),(701,1139542661952815261),(710,1085487370991116421),(712,563009332217085981),(714,522459663977790119690865098897),(716,9445867996554674700495),(717,1026930677142986857),(719,53332421566486),(722,563003286044237904),(728,563017030140936269),(729,42374132442593672772134381995492262023),(730,3173222820734786846741),(737,131951194325124),(738,1966243),(739,9445881521099197178046),(740,1148550411634614491),(742,633902378359595182179548192902),(746,9335178530960543686844),(747,140204712960173),(749,15436906723),(751,1080982118203539588),(752,633901773527669425848630968480),(753,3099179117818564100100),(755,1080990918591660164),(758,1098998719897100436),(760,3911178173518847582237),(761,46733271146525),(762,17114603728),(763,139652272136220),(764,37782842811411361070989316),(765,37782842955540295122739221),(766,563003286044188752),(767,1062977070777794724),(770,262474724200155164433950539806),(772,9298122900028573532210),(774,9408879922918737567889),(779,5192928284428276691146653620740244),(780,74357498236005668173193351),(782,9408924972109419585698),(784,563007134804648013),(787,981900731069595794),(788,131956026753228),(789,9335092899338389217353),(792,4169428079254102941764),(798,4949474988141426546028659145416852),(800,1153061708312707193),(815,1144000073769394261),(820,4169432591649823129647),(821,508963938873499696),(822,25995041347459373848502278),(823,69521130762155660617703578),(826,77380661366797576711749703),(829,37783101295547713161920529),(832,13429734148748914294828),(833,15053101672080754704428),(834,563003285842878544),(837,1139542661952872654),(838,72846304058987637320040653),(840,633902378470266644921249882325),(842,8855450585157538005193),(844,1080994217999302828),(845,1135039063399170220),(846,631425591254555267487008948396),(849,436900845800628241),(850,1648378493358686254),(851,73753330424556786788909188),(853,138546787311701),(854,5192923329041194570895913798467746),(857,2474706541639984282934696663859250),(860,3468379745208492269596),(861,1135023664799875122),(862,1080995317645164718),(863,563017027187785773),(864,32038969451238373051219972),(866,563003285574426692),(874,17249050720),(875,9408947495606993428642),(879,2656412220204165152772),(894,139102583947384),(898,382851053202612229),(912,9445881515601102069975),(913,262470492295739760873408970758),(915,633902378212016731488876421321),(920,1144052850327527509),(927,9445881522746920943823),(929,8412201745202163761205),(930,1080922741421121609),(932,508960090381541455),(933,563003285573984285),(934,507926),(936,3579096242847157231647),(940,140754603065534),(941,135254360367302),(943,436899746758959135),(944,9408978976266580131912),(949,4169401060404647862303),(953,1751936540138848260),(954,7010483411371720622227),(955,1769950938648330244),(956,1787965337157812228),(957,414377898519330836),(958,1751958533056086060),(959,1823994134176776196),(960,3318039),(961,311318),(962,468429890140897318),(964,1148550411231920329),(965,15089760920264280948740),(966,66527634972710),(967,29140413980717),(968,8080529676185585819790),(969,9335097462319832662148),(970,563009333223735334),(972,508966138500743185),(973,77077913177855133291372701),(975,3252503),(977,139104663568468),(978,3350807),(979,9076843046385531273315),(980,138003005079700),(981,16443433158),(982,959380530956247174),(984,1130524467044843668),(985,1148549861475606648),(986,29140078272532),(987,3318049),(989,9482347116149087568012),(990,3252517),(991,87421308928120),(993,3350821),(994,1769972931565568044),(995,118211393167519),(996,1783483730447679532),(997,8892402627247341117606),(998,1819512527466643500),(999,1842030525603495980),(1000,1013431426018943096),(1001,53332153114655),(1002,8389107771),(1003,3350833),(1004,507942),(1006,168797668373308219157782227323025587585030),(1007,1040449725517078551),(1008,102266460979345),(1009,5756041750219114651709),(1014,3837377681477190885412),(1015,1148557009375518910),(1017,3219781),(1018,3252549),(1019,1153061699319554118),(1020,3318085),(1022,508963939410526255),(1023,140200551743609),(1024,3252551),(1025,3285319),(1026,4021845122214286106644),(1027,9408947489558740263112),(1028,1130533264211607716),(1029,14942340130748496445506),(1030,14610298737421724516418),(1031,604183655986723406334272274580),(1032,558512881428783188),(1033,544996034964398118),(1034,309519165997544756919495245870),(1035,3318097),(1036,15503794339),(1037,1148553161084338338),(1038,1153061708849963198),(1039,132503634845858),(1040,1564775),(1042,3318111),(1043,80273342496875),(1044,1076490610653593680),(1046,1148550408748392593),(1047,20771337609746077662833545067477958688),(1048,2150187981331801415933833607741446),(1049,1026900988382969956),(1051,1013429776953188487),(1054,563003285440143392),(1056,900800198816596040),(1057,954843394345042004),(1060,1134987379439861884),(1061,139647775719556),(1062,1013431426489106552),(1063,963850593599782998),(1064,1035908187637710950),(1065,1008886589873487968),(1068,657604719426961424),(1070,10133848102),(1071,9445872508950864896200),(1072,1080973871395962929),(1076,68916188025306308254924816),(1078,981897982155816976),(1084,1031445275242807497),(1085,436899747497435216),(1087,70126220901799928511668391),(1095,9335137994714801209506),(1100,1148557008704086178),(1101,139103590449315),(1104,711649014467035166),(1111,414377898989232148),(1112,95117487751301),(1119,510092958412860430718069817464),(1120,309519165997544756919897989124),(1121,131956831363177),(1123,981897982156275784),(1125,140203907473567),(1127,262463237892181762718379950084),(1129,77380661402831870080860319),(1131,9076879066384309362793),(1133,77380661434341676591579256),(1135,508960089911697440),(1136,623995532539951397781544075397),(1138,508963937866719277),(1139,307042076661112988414421516332),(1140,1139534415615606868),(1143,77380661434356521609388238),(1145,990895282651799685),(1156,9335097462319832735945),(1161,436899746759172127),(1162,486445941139210293),(1164,468429891147628597),(1166,1085494518890438791),(1168,125357748330601),(1169,1031445275377049801),(1170,2150098844208105591415719610859524),(1172,262463237818372264577114210310),(1175,623994622598536329341751165000),(1177,119860593524856),(1179,80273342496888),(1181,1148557008704381135),(1182,1002763471676183598563062243394),(1183,2535563671855190644012429787316228),(1190,93547249921231250682651869441436558726696766229594118),(1209,14647097636781151133702),(1217,995357646566178889),(1224,563003284903239712),(1230,16912310364),(1236,1085493418036633764),(1238,262469584678947763226843168772),(1240,508967237542551600),(1242,9408979022454189777058),(1249,9335151512112028041378),(1250,463924093772251215),(1251,51682885672982),(1252,1135030266232430748),(1253,563009333223923780),(1254,4612194980716322824245),(1255,37480722248663321169739820),(1256,140202833838288),(1258,463922444504735766),(1259,131401304367238),(1260,140754603065555),(1261,7822131103828367884341),(1262,544759509646406076895413289100),(1264,13429734148748914237484),(1265,4161183766),(1266,47832916992031),(1270,140202162667679),(1271,954846142989500446),(1272,51682885287958),(1273,9002970490153102114949),(1275,495453140528439366),(1276,1148557009576755388),(1277,262472003637517751443241058334),(1278,10805313566),(1280,140202833838239),(1281,1031441426750709908),(1282,140202162692246),(1283,66527836299334),(1285,17247993976),(1287,1040457422434017446),(1288,9003024534998502449353),(1290,118210990096519),(1291,7637744768020833730696),(1294,127008291610825),(1295,9445818456959310438560),(1296,3557064724),(1297,9445872508951536042172),(1298,262470492037476332793191841836),(1299,32038969428721474224758790),(1300,1148541610709139598),(1301,4026966036),(1302,9445579739236997152790),(1303,563017030140862524),(1305,1044947826982305928),(1306,1153060607593439420),(1307,140754468741333),(1309,1040449722295435396),(1311,116559037857876),(1312,117658549485654),(1313,139651399491689),(1314,56631627382820),(1315,3136216737647807332357),(1316,1153045210403151953),(1317,140752589553823),(1318,4612240007916302082068),(1319,83021986971678),(1320,563017030140600349),(1322,905311496099233937),(1324,1134987380178100348),(1325,3910984490694438273046),(1328,1153061709319946478),(1330,110620881945345169050697806),(1331,5172633493308612027631452107825302),(1332,4026966052),(1333,9334710100518767632471),(1335,1139531116677685405),(1336,139102583545977),(1337,4161183782),(1338,121502545084448),(1340,436895898602479645),(1341,5866771765802279403640),(1343,8302016732800856170616),(1344,1148555905367113890),(1345,508960090515300369),(1347,9408681738693791424662),(1349,1071983720276877513),(1351,508960089106333704),(1352,4169432588350818664516),(1353,59380540940341),(1354,563009333223923732),(1356,68725651431484),(1357,563003285440069692),(1358,4169419070955336572998),(1359,1108003719927685321),(1361,382843355278901268),(1363,436895898602283028),(1364,436900846605959197),(1365,609139043474784634827592032327),(1366,1148553160883396798),(1367,633901769136772302178475384885),(1369,3557081110),(1370,436895898267099168),(1371,8560320698775009263749),(1374,563000534983155732),(1375,1031445275242299525),(1376,855771900802088983),(1377,73752998423703006441930885),(1378,140204511731943),(1379,125358687723606),(1380,4094124054),(1381,4868332964281059952614886513688712),(1384,9335137994714465665188),(1385,563017031214735452),(1386,135254360367254),(1387,9076897086833086128283),(1388,563017031214342189),(1389,113260906021007),(1390,1071983719337214118),(1391,140202162667655),(1393,1098996520874180756),(1394,16980386007),(1396,8302030245798761529416),(1397,562997787881807901),(1398,9445818464106941358256),(1399,113260906135695),(1400,508960090045538321),(1401,69521647356559219467255944),(1402,68725181653069),(1403,66497856833787026402869393),(1404,8486484173537817460935),(1405,135254628819142),(1407,468430990793498671),(1408,56631157776457),(1409,60480119693382),(1410,802216581217963555740656402436),(1412,986392782670373014),(1413,1153054010859184288),(1414,1153045214363123869),(1416,9076870067985173766183),(1417,9076838540034976899143),(1418,140752589529248),(1419,4169432575156343152648),(1420,3910993503941007040542),(1422,6912647190),(1424,126457259958377),(1425,12819161239),(1426,1031448024424554697),(1428,8043748805519796175046),(1430,138003139313814),(1431,9408924972660920287408),(1432,1135025313731870844),(1433,8892371100950437871782),(1434,32039928803546089866297350),(1435,131956697145449),(1436,9408974517204488781863),(1438,4058752127208035786790),(1440,126459139006569),(1442,6778429460),(1446,1135039057157390385),(1447,1080980468465827889),(1448,122407650373614628820762655),(1449,9076766447255224893572),(1450,14430052487),(1451,262460819450183661710485979152),(1454,77380661402831871288901794),(1455,1153061709118619711),(1457,131954818097257),(1462,9298185943824139460677),(1463,1080989268317249641),(1464,42540427933790804778730348264128422098),(1466,9298185943824139755625),(1467,4464621031974131597329),(1468,55529364168754),(1469,61964864639088881522802824),(1470,9408884439714182652111),(1471,563012082606768181),(1472,851249056633888821),(1474,4612172464368527310884),(1475,4169432588350818648072),(1476,1153061709319946430),(1477,91816200634404),(1479,123314603042287727034376258),(1480,123314344747336099095494722),(1481,436899747496984607),(1482,436899193781739549),(1485,9003096605238333579453),(1486,490942942623146004),(1488,15301746793),(1489,53332421550148),(1491,127008023060627),(1492,68723033915437),(1493,436899197338517535),(1494,73753330465034204296585233),(1497,140204712845471),(1498,57181517660230),(1500,7674777890300112208007),(1501,77380661434362020106969276),(1503,5192923328738667914020240177209492),(1504,563012082606710813),(1505,5838880775),(1507,140204713099454),(1509,9408924948467973095583),(1510,3431418694817707868166),(1512,62129588469840),(1514,88521222373392),(1515,118210990170247),(1516,58281029312565),(1518,1153061709319823567),(1519,37480611392548597034950684),(1520,37783101295547713162223652),(1521,1144000072963760149),(1523,3910993503941141299230),(1524,544758000333995134207485255828),(1525,8389484636),(1528,68725651234845),(1529,1148555359906619582),(1531,1148557009576886460),(1532,9408979022454189424813),(1533,9445881487010175377565),(1534,37783470270965980770877486),(1535,33853833920188962826453008),(1536,486445941138825221),(1537,127008023158985),(1538,6913040437),(1539,2535581007852144903101537122107421),(1541,58830852235300),(1542,1148557009375387838),(1543,9003056068993060732965),(1546,68725651152941),(1547,30225949719762040749342724),(1549,6912622614),(1550,9408924948467973087389),(1552,454910297112125460),(1556,12818202662),(1561,1085498917339742412),(1563,56631627382837),(1564,17247993968),(1568,963883583378350223),(1569,1153060606586691772),(1571,108312969494662),(1572,37782769240639187515318308),(1573,57177154953221),(1575,1040449725718405270),(1576,1148550411634532553),(1578,468427692459982865),(1580,623995532539951397781544075412),(1585,2271899778577775274351287710793772),(1587,68725651497020),(1588,77078097884011393944461478),(1589,981902380337037398),(1591,1148553160883462334),(1592,170158797759864815615706548080821821030404),(1593,140754603065503),(1595,4094124070),(1599,4058752127208774099017),(1600,8892371093253386739848),(1601,1085487370991116408),(1602,68725181423645),(1604,1148557008569884834),(1607,906206264896267624863181963310),(1608,4612194982366664065072),(1610,1148557009576755357),(1617,127008023060630),(1619,1044949476249747589),(1620,70126110207823587592184006),(1622,508960089106333713),(1623,7674750867053080666247),(1624,7564070402610823307400),(1626,1062977070777933987),(1627,66498484090639526938181777),(1632,1153054010859290825),(1635,6862963503626974257287),(1637,1148557009375502524),(1638,1139528917520589001),(1640,436893149621911583),(1641,77078097884011393944461510),(1642,1076486768202145926),(1643,981886983952621719),(1644,508960090515800137),(1645,1153045213558153376),(1647,135254360342687),(1648,77378263064863272210792593),(1649,1148557009711120574),(1650,508960090515644448),(1651,4169450606599229276177),(1653,51682885672991),(1654,1148557009039884445),(1655,510088726582195969156782882950),(1657,9003074085041173471396),(1658,1108003720128938134),(1659,140204712829085),(1661,589329584920792348176835461254),(1665,454914145604149268),(1666,1153054010859135136),(1667,1085491219550249117),(1668,68725584339004),(1669,9408924972660920205478),(1670,1098999269653364869),(1672,15089819494550180372486),(1673,1153061708514181295),(1674,1085495618804056136),(1675,77076954032733892203765910),(1676,67076786634805),(1677,936859236700815493),(1679,990909029500035205),(1680,12684927108),(1681,139652406370436),(1682,74357424376962983069810822),(1684,9408884439714182586569),(1686,1153061709118578919),(1687,140202162692255),(1688,1013430876330598560),(1690,1153061708514320574),(1691,14430101639),(1692,139102651064477),(1693,77379554422519023688474774),(1695,1148536116775346377),(1697,50583239294995),(1698,4462640200925449885942090529144952),(1701,262472306053458110236139733022),(1703,140202431144134),(1704,716158662347915399),(1705,905310946343420049),(1706,1098995421161300116),(1707,1148544913002610895),(1710,135254360342663),(1711,87970057216021),(1713,50583239565331),(1718,68723033743380),(1719,563017029805056045),(1726,17181712592),(1727,1153061706366836926),(1729,72845344589573134576918664),(1730,77380661380308926490812592),(1731,2597141),(1733,563000534513369133),(1734,131957436235919),(1737,9335151509363181977757),(1738,103907406004260),(1739,3837377684775725768740),(1741,9408924972111030313161),(1742,8560329705974398500998),(1743,463918595878494230),(1746,66527366086664),(1747,1148538315932745878),(1752,1153025970829394077),(1754,589329584920792349826102902918),(1758,18777495598732707600222072009180463110),(1759,1153054010859290829),(1760,5838782483),(1761,563017029469773901),(1766,1144031963700273247),(1768,711654512695975969),(1771,508963937866604583),(1772,2150192940647671120549324127567876),(1777,1022438075987951764),(1779,86321663099000),(1781,436900846203306001),(1783,1026938368556441637),(1784,4169459613798484222000),(1785,1008926177124515936),(1786,262470492037476332790507159556),(1791,5192923329947888899567644306800796),(1792,55528894382100),(1793,463926292661215285),(1794,8744747577974843482260),(1796,508960089106333703),(1802,119687567288493311217205314),(1803,12818636853),(1805,120960574890117),(1806,8117526773515532419205),(1809,9999654948),(1810,604184865318429932429323190405),(1811,9076870068535266394247),(1813,6912720949),(1815,436899746758762513),(1816,4169459613796068098093),(1817,468414496642465809),(1818,468414496642482183),(1819,33551602663459632861003820),(1820,1765445692438200350),(1821,8080529676185585819798),(1826,9999712309),(1827,6308945939),(1830,11678310551),(1832,3394583752918373408805),(1833,139653412757609),(1836,262474420603564631530274086916),(1840,68726725238869),(1842,14430027935),(1845,563012082741321781),(1846,117107921231941),(1850,68723436593188),(1852,9408979022453518598306),(1859,68726725271643),(1860,68726724976693),(1861,508967238012370989),(1864,12684795957),(1866,716158662347989127),(1867,135256373649558),(1868,127008023158934),(1869,1153025970829262897),(1870,56630687711263),(1872,9445818437715709255840),(1879,544994935318159380),(1880,7637807818416556523665),(1885,1139532216055480440),(1886,1139534415614607388),(1889,57177826041861),(1891,1026935627428962436),(1892,32989308690452),(1893,1153061709319823550),(1895,7181320242),(1896,9408924972109151125670),(1897,508966138500735047),(1898,1067415241073745991),(1901,1031444175731146949),(1902,563000536124137532),(1903,262469584605138265084973432836),(1904,105009199357983),(1908,468407899371388964),(1910,1148550411634647238),(1911,3099179116718851145732),(1914,119688268305299409180672066),(1917,4161183791),(1918,17614238568165740544017971682778382365),(1921,1153060607929000096),(1922,3837283095438514511909),(1924,262463237855265752723526688774),(1926,6778486837),(1931,5704687621),(1932,1026886689765105714),(1933,32038858784289677948207133),(1936,51682885550111),(1937,454903698095996936),(1949,5192923328738667914020240177209365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3c0c0864f0dc9 0xd0c1988e2b05aa 0x12bc466876d05a2 0x3af42f8818511d2) (w 0x257c0f780a70966 0xb4628680c10006 0xcd44528e9d12b9 0x12bc2f8818505a2)) (q (w 0x29c25988e91d7a 0x143400182db03de 0x287c06088cd12be 0x30428684b3147e) (w 0x124c1fd40a78eda 0x1da405a413f827e 0xa7c15341ef8bea 0x46410083dc853f))) (q (q (w 0x278c5398a2b1442 0x19241658246854f 0xcd6062896e85a3 0x2ea2b5c0fd0005) (w 0x34ea05dc5830ede 0xc4c1a1821d10ba 0x160e378876f0332 0x89c132893b12dd)) (q (w 0x160c453811f05fe 0x1bc426c84250f4a 0x2cd427d84f70706 0x119405d89431236) (w 0x255c4b885490236 0x161c13689570ad6 0x46e2ec8ac28177 0xc52113c2c31c69)))) (q (q (q (w 0xbfa05dc1e50176 0x17ec121426d8096 0x1f5415b43159442 0xc4c27b456b8176) (w 0xadc00185fb054e 0x1f343c089570176 0x15ac13e89710432 0x17ec001456b8fb2)) (q (w 0x15ac54a855305f6 0x255c05d82b712e2 0x1e7418986f28ad7 0x1f3c3e282a703da) (w 0x1afc19185fb1d5e 0x1cd44b882f70006 0x2ec15b856b0e6e 0x1d3410c821f12ae))) (q (q (w 0x13c439e42f78fb2 0x1b040f6871f0836 0x2ea4786821d067e 0x38ac51580ff01ee) (w 0xbdc00182db14e6 0x2ec15b891b12e2 0x13c437942f792ae 0x1c7c688873d03da)) (q (w 0xbfc360821d043e 0x3fc07b8ba91e1a 0x25c400182db1456 0x255c05d82b71236) (w 0xdd45268d188627 0x2d1451081eb0402 0x87c19485fb0f92 0xadc4b8829d0006))))) (q (q (q (q (w 0xc4c18289570176 0x1f32189c78305ee 0x1e840938345068e 0x3382005c00b0efe) (w 0x11d454389d70666 0x47c4538a290eb2 0x45c3b488d10092 0x229c2a48a008ad7)) (q (w 0x3dc06f811909ee 0x255c13280030626 0x37c78b800a81bf 0xc3048ba90ad6) (w 0xbdc1a1831305ea 0x255c48d897104ca 0x2ee0f280bb056e 0x37e07f8a4705e1))) (q (q (w 0x1be410b8aab0bfd 0x7ec33886cf07f2 0x12745d682450702 0x1d458b82d116ee) (w 0x191c1f386c30596 0x91458883f885eb 0x15e42c5862885ef 0xc72285048627)) (q (w 0xd9c2e5456b89c6 0x89a2c1c5af1482 0x2ff4212833f043a 0x1d04079871d0cf2) (w 0x25e4113c8870e7a 0x160c2a4857f0b02 0x25c4044862908ca 0x3c436180bb1236)))) (q (q (q (w 0x28ac16d82e9005a 0x25e43b785e08aff 0x2ec520896d0ac6 0x16bc51580f10d86) (w 0x93e3b7824e8b07 0x25c42a48581044d 0x25ea113c02d1236 0x25e411385cb0ed2)) (q (w 0x15fc3148465049e 0x3c417485830112 0x2ec52082db1456 0xc1f386c30b5e) (w 0x15ac3898582844f 0x2ec11385710006 0x12a434a422787ce 0x93c50e8720849f))) (q (q (w 0x17422bfc5cf1a0a 0x336c3e88b0d14fe 0xf5468d82228b07 0x2b74591875c8447) (w 0x148438485230d6a 0x1dfa2c3c3d50e32 0x180a2d5c6c11c6a 0x140c38581111a42)) (q (w 0x44455f45d18a02 0x5863b881608bc3 0x93a2ffc7711981 0x18a2304ce1d15f6) (w 0x1c8221bc4370d86 0x28742ff89a50ed2 0x1bd409c85048bff 0x13842948d31153e)))))) (q (q (q (q (q (w 0x1e243b487268273 0x138450886f5134a 0x4e42ff84368d2b 0x170a21bc6950273) (w 0x1824071840d00ae 0x10dc14b8c4f07aa 0xe6404f8a110dea 0x15e2708139096a)) (q (w 0x38e1eb8caf19e9 0x386c08480af06f5 0x42405784288273 0x284437a80e31c36) (w 0x138425a8399013e 0x4ec57940e380ae 0x357409c837919ea 0x386c303892309c2))) (q (q (w 0x4e602b80af0212 0x1bd42808b5506f1 0x386c08480af0272 0xde209cc05709c2) (w 0x140c1d08057015e 0x4e428286f51aba 0x39c2a3405789c2 0x2a7c02b801d02ba)) (q (w 0x4e428286f50dee 0x14a202bc4e101c6 0x15f42b8801d0256 0x16c01a40e380ae) (w 0x177a01ac4ff081a 0x1eac01a85070742 0x18a4127802b0a52 0x15f42b884e10b8a)))) (q (q (q (w 0x214202dc0e300ae 0xd428383a10262 0x1304071805711ba 0x1eac109852900b6) (w 0x10ba073c4e1079e 0x1eac270803513e6 0x39c69b80af079e 0x16c26080e300ae)) (q (w 0x4c1bd8b28806b 0x38c01a801908e6 0x138402b85710afa 0xbec3778bb4806b) (w 0x25942d780a680af 0x16c324896280b7 0x19344a0405b92ca 0x2f202dc96500b6))) (q (q (w 0x16c3158941147e 0x25944ae85af12ae 0xcac1c7405b8ede 0x38e6028002814f) (w 0x39e38b872b0ea5 0x166209cc0c10d55 0x2e74226413b8952 0x6f41334399952a)) (q (w 0xbec08a800a84cf 0x45637884db05fe 0x1fb202bc21f00ad 0x8440cb44378c8a) (w 0xbfa108c25d0672 0xc5a12ec21d023e 0x1fb2226c5f508a2 0x335a239c3891892))))) (q (q (q (q (w 0x12a656b852b025e 0x12d603e81310289 0xcde051857b066d 0x219227fc647044d) (w 0x6dc0f085c10936 0x45637681148a03 0x18dc563833512e9 0x32244bc43358c92)) (q (w 0x23444b88def054e 0x28841a988a70686 0xa841528a72854f 0x192416186cf0543) (w 0x151e1cb8b868a53 0x3c40878d6d110d 0x177e769830a8b33 0x5c45e58def1b29))) (q (q (w 0xbec4b78217031a 0xbca2ffc8d11c56 0x14c3fb460986a6 0x34c0fe800b0d2b) (w 0xc7c51582e91896 0x17fc3b3891b12e2 0x18dc10f8ab305b6 0x25dc001860912de)) (q (w 0x38ec44346ab839a 0x26a40698c6b1ada 0x1ac0fd89430016 0x9045d4807500de) (w 0x219415f89791b4a 0x1aac4168bcb1996 0x2acc602811712da 0x25bc10f86370bfe)))) (q (q (q (w 0x232c48d89710c12 0xc16d835312ee 0x7f400545ff839a 0xb6c51582e91896) (w 0x2ea4037800a8d57 0xb5c4bc8da510ca 0xc7c1b68ccb057e 0x301408c896d0d56)) (q (w 0x18dc7158ab304ba 0x1d9c48d8971043e 0x19c45cd46bf85b6 0xc7c174873b1bde) (w 0xdb44bc86f70e36 0x63435487ef0b8e 0x1d9c46886bf12de 0xfd44a146bf85b6))) (q (q (w 0x174c32984870c46 0x19c42f586dd0dc2 0xfd60118c01005e 0x25c41ee810512f1) (w 0x41438a83f4820b 0x25b46f78f0d1c02 0x46410b86a9018a 0x38ac17e82fb12de)) (q (w 0xd0c1ad8351066a 0x1d9c00182db0d7e 0x4164bb85ff114e 0x31410c8def144d) (w 0x25c41a1835105f6 0x2942062c2db1236 0x1fbc2e389790e36 0x1d9c16d825d018a))))))) (q (q (q (q (q (q (w 0x17fc45380030d52 0x4140eb88871482 0x7f4100800a818b 0x9741a38119144e) (w 0xc16d8e2b1566 0x25c4062896f043e 0x221c2ff88a71236 0x3164ba810503ae)) (q (w 0x4da082c10f1405 0x11a19ac36b06a6 0x11e10686030522 0xa462e683350eb9) (w 0x13b434d80410c05 0xcd6389870b008e 0xcd44df800512f5 0x1c0c38484e10522))) (q (q (w 0x11fc1e987ad06f6 0x19543288427081a 0xe7c20f8543082a 0x1d6402042918312) (w 0x514276836b06ba 0x83c12c86bd09fa 0x15bc32a845d0c06 0x194427083e500c6)) (q (w 0x150c1cf840d082a 0xa4431387130312 0x18e385841f09c6 0xcd66e08aff1dbd) (w 0x225410f80570642 0xd6e10089791346 0x223410f833500ad 0xd6c2cc83230656)))) (q (q (q (w 0xb6c51082011d9e 0x28ac27080f109aa 0x15843a0405781e2 0x10643498056866b) (w 0xc031809d08ce 0x19441da82910c4e 0x1c4c20a840d0c4a 0x150c271870b073e)) (q (w 0x2af202bc41f0312 0xa462b080638656 0xd6e4de89871126 0x11442cb435d81e2) (w 0xf962d185bc86d7 0x4a1b0c3610421 0x1d744bd43f588f2 0x4dc29d83310b3a))) (q (q (w 0x51c6eb8733102a 0x11840c782410da2 0xc7c07781d70596 0x4de1f3838f002a) (w 0x21ac233c1171639 0x39d40eb813708c2 0x4de1c981fb0c4a 0x396430587330de5)) (q (w 0x90419486d10d9e 0x260443382cb071e 0x3bc09b897f130a 0x4de0fd80210c4a) (w 0x22dc198875d1381 0x26e4439898915e2 0x1a6c301813712f2 0x13543848703008e))))) (q (q (q (q (w 0x13f42a484870a86 0x11940c4853106d6 0x1c2c1a584ad08f6 0x11e404a8713073e) (w 0x138c22886270956 0x2562708057083e 0x37343a9835f0eb9 0xd843ae41378b6e)) (q (w 0x1041c9820f0ea6 0xb2c36886710c06 0x354409b898510ce 0xd2c312809506fa) (w 0x189c255847b095a 0x152427e845106d6 0x1c0c1cf871309da 0x150c270870b0e12))) (q (q (w 0x62402b8531090e 0x1ff204ac41f09c6 0x1ed417589290dde 0x261444489810656) (w 0x1ff4492413792fe 0xbac0fe82010dde 0xb0c334434b85e2 0x1cdc43d881486c3)) (q (w 0x10e425686268727 0x1a141658a2510aa 0x27141b083930da2 0xcac1918329110e) (w 0x224424384d50696 0x4dc1778291111a 0x4b425f44fd890e 0x6e44e08873116e)))) (q (q (q (w 0x12fe2e081b7037a 0xc8425f854f1df9 0x1ed44e2834b06c2 0x26e44d188951312) (w 0x12427e89af12f2 0x3c431286550ca2 0x2740d8841906fa 0x3bc1cf80951c36)) (q (w 0x14c424384e109aa 0x107c271818900ae 0x6d448483f4812b 0x175204ec70b0822) (w 0x189c34584530ba2 0x6c627187090e26 0x180c27687630081 0x1020dac70b0e26))) (q (q (w 0x13b430181b514c2 0x10638587030e26 0x144ba879910c9 0x26dc3cc8870836b) (w 0x12b40208671036a 0x189432a81b108f6 0x13841cf8095013a 0x62402b84870a86)) (q (w 0x106001841f09c6 0xc7c02bcbf712f5 0x6d44ba86710696 0x133c4e480050302) (w 0x256243845105de 0x25ac443829112f1 0xd841c986d0813b 0x21543a4849f0596)))))) (q (q (q (q (q (w 0xa44191888d1122 0x127c71741b1957a 0x26e44398895036b 0x4dc4c441b18362) (w 0x1a2c04e81b1026f 0x152404a840d07a6 0x2ee431440958092 0xe7c592857d106e)) (q (w 0x107c2e1807d10f2 0x6c638980410876 0x21da177c4ad1771 0x16ec2d188b70522) (w 0xea1a5c1b70396 0x2d5a01dc40d00be 0xca4446889106c2 0x17e55e82910646))) (q (q (w 0x17c45b812d0359 0x17042db85410b46 0xd2c01d848706d6 0x1a2c04e8137133a) (w 0x3bc04a80b305de 0x1f4024854901e2 0x17e32882828077 0xc5aa88c30075)) (q (w 0x6c403e805f1406 0x1c4c21d841f0b86 0xe7c020810510f2 0x11e4345835c8077) (w 0x4140d88a030006 0x25602088790076 0xd5a04ec68b06b5 0xf9209bc22b04c6)))) (q (q (q (w 0x4dc03341ad837a 0x26fc0d688b50f7e 0x10c4256847d10e2 0x2544c38893013a) (w 0x280c0788003090e 0x25dc03e805f0a92 0x170c0d88b550076 0x21e4389843b083e)) (q (w 0x19e1cf8041020a 0x27204ac0f10521 0xec033840d07a6 0x107c2e1807d0362) (w 0x10ec082839f0006 0x21e450180f10e26 0x1f41bd403b8082 0x26f2033c4150816))) (q (q (w 0x19bc6e8409d8322 0x222209bc5c1036e 0xf5c09b892f00c6 0x17c20885410aee) (w 0xf9c2ee807d0032 0x280c078810509da 0x21e422884870a92 0x19c25584c50982)) (q (w 0x107c389843b0caa 0x104001803b0312 0x1e4c2cb405f873e 0x130402f843306fe) (w 0xec32a806708a2 0x10408288790876 0xe7c3898189083e 0x139427186268077))))) (q (q (q (q (w 0x17e3808c6e8083 0xcfa031c7651a69 0x1c4c679404f809e 0x4162c58cb680cf) (w 0x4de512855118cd 0x17f20c4ce9b0da1 0x34c09341ad8932 0x6c607e88ae824f)) (q (w 0x6f620184630055 0x278a024c0491669 0x362a028ca7300a2 0x25cc59a422b8dd6) (w 0xa0e24c828684c7 0x38d2143ce510fd9 0x30405d42ef8c9a 0x79405e434b89da))) (q (q (w 0x290478140bd8ede 0x1dbc2d780bd000a 0x2f40f28760817b 0x2f61f385af15ca) (w 0x25ec0608a3712d1 0x2f63b780bd15ca 0xd2e060834b12ed 0x9921abce2b0005)) (q (w 0x16c1de86350fee 0x2b941a580bb1282 0x16e1f980bd0ede 0xfcc02d8ae50df9) (w 0x2f626f8d9e80b7 0x2792030c1cb00c1 0x28544a8434b868a 0x1bd417a435b8262)))) (q (q (q (w 0x11cc48c41f183e2 0x20bc170851c86bb 0xfc4011804e8727 0x156454a404f87f6) (w 0x26f42ac8964873f 0x25a4060897a87a7 0xfce32283b287cb 0xbba1fac1fd14d1)) (q (w 0x2e1c58282cd00aa 0x250c326806d18aa 0x255c1cb87730076 0xbac07e80f301f2) (w 0x20e416e87d70ff2 0xc644e788351076 0x1cbc19e888707ea 0x25ac2ee89771236))) (q (q (w 0x1c3c338805700b6 0x12c1fd894280ab 0x1aac01d84950886 0xbfc079895700aa) (w 0x28ac2f9821f1c56 0xa54443818105b6 0xc7c250833d1132 0x246c4b8867117ee)) (q (w 0x19244b5870f11a2 0x1aaa02ac05b018a 0x38ac17f80f30d2a 0x25c416d8a2b043e) (w 0x31432487631236 0x60419e8887063e 0x62202bc8d11132 0xec4a184990a02)))))))) (q (q (q (q (q (q (q (w 0x3143b188d11912 0x2fdc338805b12d6 0x62638889f90a92 0x289c1b2825d114d) (w 0x1a646f782850156 0x1d8c48d89710312 0x2fdc22e8cf7110e 0x15c38889f905b6)) (q (w 0x62606286490d86 0x1a7c0c086c10c21 0x11742c98759029a 0x1c3c6448bf713f2) (w 0x136c1008def0642 0x1ed43bd88af0dda 0x25c4443855b154e 0x25ac3b188d11236))) (q (q (w 0x16c0c4895700ae 0x95a142c0c50c92 0x6043fe821f18ee 0x13dc5c486ed0e2a) (w 0x7f438789f90a92 0x28ac51082a7030a 0x1d8c3978971168a 0x19240c4895700ae)) (q (w 0xa161428167018a 0x87c24c826d0dbd 0x6043688da519ce 0x2e241b68715057e) (w 0x1d8c4688c8900aa 0x192402d805712d6 0xb6c07b80ff018a 0xa1407e888703ae)))) (q (q (q (w 0x1d4a02ac18912ae 0x30140c087150d6a 0x1c942bd805512da 0x221c06286c30ec6) (w 0x6244ab828501fa 0x3f444381d70c2e 0x6244ab828501e2 0x1d8c06286c300ae)) (q (w 0x15e0e58eb080ab 0x1120c4c6731709 0x11638b83cd029a 0x218c5a7867b12b5) (w 0x4ac098893684db 0xa9e66a875c850b 0x4e2166c02d047d 0x190c00042dd8d8a))) (q (q (w 0x26fa1fac8331086 0x20640fb440383f2 0x1d043a48c068817 0x1924000440d8ac2) (w 0x107e01d89448833 0x14542aa85691a95 0x1a8437386ed0e7a 0x87c1de8a070c26)) (q (w 0x2ddc339897c88bb 0x2231c2cb05ea 0x11f405844a18c5e 0x96416988b1019e) (w 0x36fa058c07f03c2 0x2dc43a342598b0a 0xcd619583348957 0x7b205cc76d0171))))) (q (q (q (q (w 0x19341a5841b08ba 0x14446de445d8656 0x1fc4559848b0436 0x3b7c3b983dd0a52) (w 0xb6c5e182010406 0x86e19184dd09be 0xbc09f893d07ed 0x2ac77787cd00e6)) (q (w 0x524191821b1442 0x3bc37484df09ba 0xb6c5d48bc30c9a 0x1bcc38e880a827f) (w 0x15940f683b70926 0xbc10f83f707f6 0x2992039c0731896 0x1c74399880b0926))) (q (q (w 0x2b4c74385088437 0x86c37981ed0ce6 0x391c28c8d9f08da 0x211c03987790442) (w 0x39d43e487cd0f9e 0x193451080ab14d2 0x1ce16d8ba91786 0x8bc3798bfd191d)) (q (w 0x1f3c6e081eb108e 0x80416d8edf0f92 0x14bc1bb421b8406 0x28ac39e828d0cf2) (w 0xc8c38f8e890836 0x912146c2db1786 0x14a410c82c307da 0x3bc1de828d0436)))) (q (q (q (w 0x4fc16d8ba90c9a 0x262a146c2030402 0xed41de897f1dda 0x25fa1bbc20312fa) (w 0x262c17987670fee 0x2c141188a730686 0x146408e87730fe2 0x3bc100820306ee)) (q (w 0x124e16d8bc30c9a 0x87c60d8c4b0441 0x11e437144ad81de 0x3bb435483e1031a) (w 0x22a223cc64f0ece 0xdb460e834313ca 0x262c46a818d0ece 0x22240eb84ad12fe))) (q (q (w 0x39d4513831f0f92 0x3bc51080ab14d2 0x2ea45e1864d1302 0x11e44c544ad85b6) (w 0x1bb41bb8bb512fe 0x12b4101849312fa 0xf9c46a850d0002 0x2bb46f943778c9a)) (q (w 0x28b2249c1870c9e 0x40c454817d0232 0x1df4444879717f6 0x260473a84730656) (w 0xc7c16d8e010406 0x114437041039e1a 0x1ffc6f986970676 0x261c38b8ce30186)))))) (q (q (q (q (q (w 0x1d9c07388d5031a 0x2ea408144738d52 0x193416d82050156 0x2b12081c203130e) (w 0x188a102cb7d0e0e 0xd44383852b1c9a 0xf6c1798ac513b2 0x12b63b387150d52)) (q (w 0x262438a81030005 0x634249897d08e6 0x12b46f9861d128a 0x2354354876701ce) (w 0xd0c4f280028207 0x40c4b583531152 0x2cbc6bf8df288e7 0x1cac46a818d15da))) (q (q (w 0x1aa438a84730eaa 0x48c4f844738ece 0x26241bb80028927 0x11cc32989450966) (w 0x11ce4c3810312d6 0x14fc27882871231 0x190c143caaf0712 0x3334021802a895b)) (q (w 0x29ea015c3d709c2 0x114400940438142 0x63c0ed80cf0a82 0x2341b38369032e) (w 0x12fe01685e287af 0x1d3a262c7251775 0x194c6ce44dd9012 0x1406256884089fb)))) (q (q (q (w 0x149c596831f0859 0x2acc338811714d2 0x13f4045821f1526 0xdfc2e184ad118e) (w 0xdf41bd8a6b109e 0x80c2148433085e 0xb6c02e408b9066 0x22c42187110a0e)) (q (w 0x176419837906fa 0xde42e182bd03ed 0xd52216c50d0117 0x186c2e783fd0da6) (w 0x1dc40f287191666 0x311c1bf85c303ee 0x7da1aac37903ea 0x170c1aa83fd8c9e))) (q (q (w 0x5842e1435586f2 0x3b1c1d883af0afa 0x23d20b0c42d06aa 0xde422b844f13a2) (w 0x1b4c6da81f686ab 0xde40fa837f196a 0x170c1aa84c1075e 0x170c26083af07fa)) (q (w 0x35f20fac35506f2 0x7d60fa85c30ee2 0x7d442181f911d9 0x5861bc8161109e) (w 0x24da045c08b0761 0xa045c08b07ea 0x1db4621831f1232 0x65c3f141f58702))))) (q (q (q (q (w 0x21640fa81e11092 0x380462a831f01e2 0x166c22b845b16f2 0xb6c49b8841075e) (w 0x170c0fb8003057a 0x58442983790702 0x41442c41f59066 0xc7c42083af18aa)) (q (w 0x7c0eb84ed015a 0x58442989190656 0xc1c088330c86 0x7d449b80051092) (w 0x22e1bc840b0116 0x1774056c0af0149 0x2b8a045c3790116 0x80c49b8a711c46))) (q (q (w 0x22c44d88330006 0x2be42488cd0e22 0x7dc49b82bd0a01 0x22c44d88330006) (w 0x2bc09c85c30eda 0x1db402e80af9092 0x212a02ec8490b86 0x1a1c3018d211996)) (q (w 0x22c1bf85c30e1e 0x10cc499805d1092 0x176057842f0852 0x189a0b0c1391021) (w 0x130412741f5803a 0x2be00d80ae849f 0x223a0d3c1a70005 0x73400341f383e6)))) (q (q (q (w 0xaf60ea843c800f 0x1a320bbc66702ed 0x1c5c4034355884e 0xebe6e1813886f3) (w 0x179a0e1c70f0385 0x198c71b43b18b8a 0x10b638b88d28817 0x2c21b0c63306c1)) (q (w 0x198463140b1801a 0x44e0e38112885f 0x172a065c08d0195 0x9dc02241c783ba) (w 0x77638a85b2808b 0x134221ec54d0881 0x7542ca44418ca2 0x115e3888690889f))) (q (q (w 0x6220dec3ff0379 0x1c4425541898c76 0x12ae1008ede87ff 0xa005c0ef0015) (w 0x9841d94107820e 0x12b63618bac84c3 0xa0f8c6c303e1 0x45c3c1405d80ba)) (q (w 0xdec42587170a4e 0x20ba268c21f06fa 0x67c1a281a5068e 0xb6c7158ab31752) (w 0x15345c944fd843e 0x2d4c38b884a8a03 0x2144776884a8a13 0x13461bd85c309a2))))))) (q (q (q (q (q (q (w 0x214228ac71519a5 0xdfc1bd85150c6e 0x2f64419451d8b86 0x1474000884f09a2) (w 0x145442888270006 0x14762e1837f06f6 0x210c01d80e31065 0x170c28a88510a3a)) (q (w 0x2532071c37b06fe 0x1b9c6e082a10b42 0x2c0471584fd1752 0xef45da821f140e) (w 0x147616d8635092e 0x7c429828b10b1 0x1740eb81e503c2 0xb5c71988588517))) (q (q (w 0x149e10185c3057e 0x140c24d81bb14e9 0x22c0bf810f10a6 0x162c048886c8a5f) (w 0x1ffc29782110af2 0x21441b6801f01aa 0x140c602831f0656 0x22845a280f107e6)) (q (w 0x170c02e8d2f0ece 0x149c425884f0116 0xff40af40d58516 0x354419871309a2) (w 0x213c1bf808b0b86 0x3014601885081ab 0x354420803b1066 0xec42040d5909e)))) (q (q (q (w 0x846321864d1066 0xecc02e40d581aa 0x209c1b7851c8517 0x1c4c0af864f10a2) (w 0xec420837f0116 0xece06a805d0b86 0xbac3da82011bb1 0x141c19580f105e2)) (q (w 0xecc429817f003e 0x7dc428837d077a 0x1c4c420815f0c9e 0x170c413836f0076) (w 0x84402e837f0116 0x301441940d581aa 0xac4114415f81aa 0x634311836d0563))) (q (q (w 0x212c61987670e2a 0x10a41bd837f0b86 0x96c32042f18866 0x212c17887670d52) (w 0x7c0eb815f10a2 0x174145831f0656 0x35441982110b86 0x294071401f8006)) (q (w 0x18dc32688411096 0x213c05684d0814b 0x7c42180a50002 0xe241ae40a59066) (w 0x1740fb82971082 0x190c421808b0b86 0xfd442780030406 0x142400f80a50bba))))) (q (q (q (q (w 0x2942ee83f5109e 0x12c005408b803e 0x17ec2fc8a730097 0x2e141c7827d062a) (w 0x15643bd80ff01ee 0x80c1fa808b10a6 0x209c05285dd0c86 0xc00f884300ba)) (q (w 0x1c4c301401f926e 0xb7c378827080bb 0x5e44fd408b85d2 0x14343158180814b) (w 0x3b4c1648318815b 0x3c8a06ac46f0d9e 0x2542071c0750596 0x10c421388ed0a6a))) (q (q (w 0x1c2402684a882bf 0x6cc0d786f70e0e 0x4bc38b8e3b14ce 0x122c1854179838a) (w 0x7de01e820e838b 0x13fa108c769137d 0x25e44a189750656 0x26b212dc76f0ee2)) (q (w 0x3e40798345068e 0x22e41958a2b13ca 0xc12d89c11366 0x96e3b482110ede) (w 0x119410f8ba90435 0x15ac28281f509aa 0x29a44cc87130112 0x1dc44dd82db0ac6)))) (q (q (q (w 0x1da44d9876f1382 0x9c6001810f0b02 0x1464232828d00e5 0x116c26a84e303ea) (w 0x9c418f819717d2 0x27941a283471566 0x48c0bf8581021e 0x26cc45c88970002)) (q (w 0x26ec4e0897b12aa 0x3bc2d784c304ca 0x1dc43b7800303ca 0x7d612d82110ed2) (w 0x250202ecde300b9 0x19cc130425b800a 0x1864653801e84e3 0x19442ec82b508f6))) (q (q (w 0xa2e1ea87191516 0x9c2144c2891a3d 0x1c2453342978c86 0x162c1d28502856b) (w 0x1bbc6148bf285e3 0x87c5818bb50d3e 0xc561d58ae28617 0x136291804d0365)) (q (w 0xc661cd8655096d 0x7a145cba70515 0x6cc0a78151198e 0x190c3c2414f835e) (w 0x3ac42968eda86bb 0x2acc4548dbd022e 0x78430183471b82 0xfbc1f6886703f6)))))) (q (q (q (q (q (w 0xbbc03a848b0482 0x1c4c2ec8945048a 0x19c4339897d0076 0x11cc4c286cb0d9e) (w 0x12cc4c48981123e 0xd0c001898b0a1a 0x2564152829d0532 0xdbe4c386250002)) (q (w 0x2cf41bdc41f12f9 0x261c00089591026 0xa74312836f12fe 0x204c4be436f854a) (w 0x2cf21bec97f130e 0x261c01d89450c6a 0x25621bec37d12fe 0x261c4bf837d05b2))) (q (q (w 0x261a16cc2a5053a 0xb6423989850832 0x19c4033437d9316 0x904365897d03f6) (w 0xdf44ac864906ba 0xdbc16c8473130a 0x261c14c829d054a 0x2c2033c0031316)) (q (w 0x19c77d408f811e 0xbc51040678006 0x1f1471c40b18062 0x19cc1038e89053b) (w 0x24fc28881c4854b 0x2fc422e87f10cf2 0x25143b9833f1d12 0xec10084ab097e)))) (q (q (q (w 0x2f9c4be8a691456 0x19c4c0891f054a 0x26245d48bc30c92 0xc16d850d0966) (w 0x11cc4c2841912b2 0x47409189871316 0xc440b78bf0838b 0xcac51384ab0e3e)) (q (w 0x4fc039416f85b6 0x28ac19184aa85b3 0xc4c08943119442 0x219c18f8eb100f2) (w 0x12fc03482d114d2 0xc440b78d5f1112 0x22a44fe8353038a 0x247c08b8123023a))) (q (q (w 0x26245e180671302 0xc16d850d0966 0x11cc4c2841912b2 0x25120b7c9871316) (w 0x15944be803b05b2 0x247c51385f9005e 0x143425989891302 0xb6c5e1864900ce)) (q (w 0x7164c3841912b2 0x24fc4a283b71609 0x2fc401d87f10cf2 0x25f43b98eef1d12) (w 0x80c10084ab0462 0x26244c0891f038a 0x1924033850d0966 0x10644ac82db1786))))) (q (q (q (q (w 0xdea0e2c9871566 0x26244c08203051a 0x10644ac850d0966 0x1cc41842d9930e) (w 0x146423682d91cea 0x7140798e4709be 0x10640338981123e 0x12cc4c48ba91786)) (q (w 0x1ce16d850d130e 0x391c26f866b0435 0x28ac188822f0646 0x5bc55980731442) (w 0x247c16d86491752 0x181c00180671302 0x261c28684b31312 0x1ce4c58473130a))) (q (q (w 0x145a0b7c3231d91 0x11720e2c51908da 0xcfc5da89850dda 0x12ac25f83bd06ee) (w 0x29a451589450402 0x2ea44be8be70076 0x2f0c6028123023a 0x260448f82db1c56)) (q (w 0x18dc000895900ce 0x2624039897f0006 0x2c744c3850d0966 0x19e039897f0006) (w 0x26144c5810312fd 0x19e033896a80e7 0x12ca081c8d50995 0xd0c5c4421b9a9e)))) (q (q (q (w 0xb6c259871705fa 0x131437d80030fbe 0x2f741ea821b1be6 0x86e46a88990966) (w 0x69c444857b177d 0x30820d3c0f101fa 0x25f41c481a703c6 0x69c22b8958834f)) (q (w 0x40c46a889917ba 0x1ac5ff41038966 0x3cc36087850486 0x2ac1938321144e) (w 0x82478682031c02 0x1c5c12f41a785b6 0x82638b82b283c7 0x2c1008c4b1441))) (q (q (w 0x87c7158ba90487 0xb6608c811f05b6 0x260410483279152 0x1434239897f11aa) (w 0x2564697832686bb 0x26041ae8889190a 0x2c74286847312fe 0x2624001847312fe)) (q (w 0xd760f18cca864f 0x2be0088017015d 0x80c07e855b0ef5 0x7f408c800a86df) (w 0x2c0c064824100a6 0x1b6c372869f057e 0x1fda064ce2b043e 0xec4cb4377877a))))))))) (q (q (q (q (q (q (q (q (w 0x1a0a1bec95306f7 0x10dc19f85ef088e 0x29cc07f80f7043a 0x2dd44a982030a7e) (w 0x5c43e5899716da 0x1ffc1a8826b0452 0x24e435482f30686 0xd4627682b70006)) (q (w 0x1b5c36c87050191 0x1a2445b836d12a6 0x8240eb8333017e 0x29e46d388950052) (w 0x184430a86ed076a 0x1d6434f86b10d5e 0x265c1a18b1d022e 0x18dc10f8bd914e6))) (q (q (w 0x2bc00183511346 0xadc38b8139135e 0x2d4371402989da 0x7cc0e140b58d5e) (w 0x1a1c35680c99446 0x26641c08ad08387 0x22bc68184fb063e 0xd464aa8a2103f6)) (q (w 0x225a1bfc643034d 0xe3e18f833d0be6 0xd441a18db117c5 0x288c4d285491c56) (w 0x13b40b680c903e6 0x70a064c003071e 0x2b420b6c16d0c9e 0xc7c0fd8dff1886)))) (q (q (q (w 0x1a1c38788af0ef6 0xdbc2ad80fd1332 0xa1c00141c389da 0xd461f3899316de) (w 0x4c00c801d003d 0x1c5c56f8d248027 0x7637a83068033 0xc1e390844d0c51)) (q (w 0x5340228353011d 0x11341d88629099a 0x1162e281ef0bea 0x62183c1ef060d) (w 0x13843ad875908fe 0xc040a686288033 0x7bc1bc8012829b 0x27421d9c44d03df))) (q (q (w 0xc04009857d0976 0x5c00f43018b92 0x2c72008c01b0022 0x15c4009401785b2) (w 0x35f404385cb095e 0x4a043c1e50037 0x7945858b0d04b2 0x172c2b8824e87db)) (q (w 0x1d144a543f39afa 0x3dc279804e87eb 0x1c8c0128b86809f 0x47c08c83fd867e) (w 0x13c5158a21070e 0x2eac170855b1722 0x126416d80ef0b82 0x3a2c3508424870f))))) (q (q (q (q (w 0x10842a58557009e 0x3bc0cf834502c6 0x28ac07b80df0932 0xee635083b881bf) (w 0x68468885b71722 0x37c4f18051033a 0x37e24c80ef1456 0x107e1a2834704ad)) (q (w 0xff62a583fd1721 0x1c8c1fe804f1545 0x16dc2a583b91722 0x1440ce81a10232) (w 0x37c472841f13c6 0x126407783870372 0x136414183fa81bf 0x288427d84f9004a))) (q (q (w 0x67607780ff0162 0x68668b8e3b0025 0x183a141c4891225 0x207400943b9878a) (w 0x12643a881ac878b 0xd4c0bc43fd8ab2 0x22541ae888a82f3 0x22dc1ae88aa8843)) (q (w 0x1da418340af815e 0x940118a20860f 0xe62012c0b1170e 0x33421ccc2db1b16) (w 0x136c68c4429891a 0x2c2475880128863 0x19e43a041cb8396 0x10ce77a8d09101a)))) (q (q (q (w 0x10de2ac8a990581 0x25aa223c5c50995 0xee222bc97f0942 0x23043738c170d42) (w 0x34243a0873d0cf2 0x2ea1dcc5591536 0x11143bc40bb83f2 0x1116512880d0642)) (q (w 0x6e42148169172a 0xa4c22984c882d3 0xa4e04880cf142e 0xd4661c83511371) (w 0xbfc539819f070d 0x44265445385b6 0x191c3b1810288bb 0x6942dd4103930a))) (q (q (w 0x814009446d833e 0x2bb4354876701ce 0x3a241628a24840b 0xe5c3398c91040e) (w 0x20343fa8801071a 0x1d7c21489910a9a 0x191c01284990376 0xed40a58756840f)) (q (w 0x2c743fb8343022e 0x38220a5c7171c56 0x19240a542c58782 0xe3606080550ec6) (w 0x192414384471319 0x30402a838d0ec6 0xf3c23d8ca88783 0x23bc5308657084e)))))) (q (q (q (q (q (w 0x1d8c38b80110996 0x1541c683c11292 0x132c4c9438d8182 0xe344cf80151c06) (w 0x30600880c100aa 0x288215ac2b513d9 0x2894688838d83fa 0x237c5d585bb1722)) (q (w 0xd1c0cf81a50852 0x38ac58e878d068a 0xb6c12e80ef043e 0x1c841d389dc8783) (w 0x7c04683d7018e 0x21452a84b50256 0x121c43581d7020e 0x1d7c200888d1292))) (q (q (w 0x268c2ac8c8507fa 0x31e06081990782 0x148c38483b50615 0x2c7408b87170a4a) (w 0xad21e7c649074f 0x7241a98717025e 0x22b4642888d056b 0x30406383cf1346)) (q (w 0xb14012800a818f 0xb163248b1d1c56 0x288416082010229 0x87c16d8ba901de) (w 0xee402986048583 0xb1416080ff0016 0xb6c5d48e6b0832 0x358c1e08b1d1c56)))) (q (q (q (w 0x25bc4b886490ab2 0x30420c80c7056e 0x13f415a88b280a7 0x32140008891018a) (w 0x269c00a89b90c6e 0x3040298931133e 0x306223898880a7 0x260416c82b51151)) (q (w 0x3214444897f0c6e 0x2c74602897d0182 0x25fc4c284a108ae 0x2ec183805380a6) (w 0xb0c120405380a6 0x32da060cb1917ce 0x25cc49240c783aa 0x1b41dd83f8856b))) (q (q (w 0x13cc782406d8916 0xb0616d8a2b05d2 0x13ac6d383df003d 0x65406342c58c52) (w 0x2982049c42b0126 0x1c543b18ced1052 0xa1c44541958c92 0x15240ca845d0ec6)) (q (w 0x192402984990ebe 0x2d142bd8f3a832b 0x1d8c0eb894717ba 0x44441889908ba) (w 0xb641878ca285b3 0x6560298715032a 0x237c1008499182d 0x288427d8d630ebe))))) (q (q (q (q (w 0x3f42ad81b906de 0xb12183c2db04ba 0x119404986290e56 0x2cc408c8779101a) (w 0x95c47989e30606 0xb0418f88e5083e 0x21cc2a4854b0aae 0x114c0dd875f0a52)) (q (w 0x3bc0ce83870932 0xb6c324825d0332 0xc1c44a81d7135e 0x88c22889dc8127) (w 0x4c1ce810d012e 0x2e9c6a785870762 0x75c049895307aa 0x6641838195112a))) (q (q (w 0xa1c455409380a6 0x25e5d9845d0ec6 0x4c43b858f1cf1 0x353c2c38e650f56) (w 0x4404b82d907aa 0x3c6c539409780a6 0x1d1424c86c10a52 0x22aa0cac3210c92)) (q (w 0x25c1b78bb308ba 0x29640a240978c92 0x3c44cb82f510e6 0x73416d8a2b16f2) (w 0x2c4a0cec133025e 0x265c4d88a8f0bb2 0x28845a2822f0462 0x29cc028866d042e)))) (q (q (q (w 0xb664728be6858b 0xb642f9819d1129 0x254c24c8529058a 0x22dc4d7812f1946) (w 0x14c38a8093012e 0x31c2049c6490a1a 0xcfc246849503a2 0x3bc12e83fd0ebe)) (q (w 0x358c5f58f1705b6 0x1c7c51740978ab2 0xb0c090419d8646 0x29cc559829d0016) (w 0x25c0ce81218d82 0x2ea42ac8beb1ac6 0x1924077850d0126 0x2512049cf1705b6))) (q (q (w 0x40e36a81030436 0x13c43e481ed0835 0x74651582b51a22 0x1f240f584310ef1) (w 0x7460e883230e6a 0xa841618347053d 0x1f220f5c2db0432 0x3bc6b18779069e)) (q (w 0x80c27985648437 0x7ac10d81d1168a 0x2ea478b80ef04ba 0xbe20e8c2db0c92) (w 0x7c1d4807f041a 0x28c05082690ada 0x2734231897d10ce 0x4cc0d08ca3128a))))))) (q (q (q (q (q (q (w 0xd4c0978a870366 0x22240be81d11152 0x26040818989190a 0x1c5430380110126) (w 0x13bc1f8409380a6 0x3560f480d5083a 0x19746cb83b50f4d 0x3542ee8203153a)) (q (w 0x1de43bf8835101a 0x95c56481190ee6 0x85c160854b11ca 0x1d1424c84530ebe) (w 0x3c5c077860707ce 0xc1c16d864904ba 0x11741a840d583d6 0x40e04989b9002a))) (q (q (w 0x86c360834714e5 0x6746c5825d1ac6 0x269c49882db1e2e 0x24c4c281030ab2) (w 0x2c14c82ee82fb 0x1b045398ab3053a 0xb6c78b819d1b16 0x4bc651894f1ac6)) (q (w 0x1434029817d1166 0x40c2ac89a71262 0x112005c093130a 0x1163b481e50afe) (w 0x154005c00b00a6 0x2ea409040538832 0x67416d80971e2e 0x14c15b85591ac6)))) (q (q (q (w 0x2c4b589711236 0x2c05d86490832 0x4326801480a7 0xc005805312ea) (w 0x14e04083d68017 0xa6c1a283470f91 0x1cac10980128103 0x129c67740938e12)) (q (w 0x2ee5c58622812f 0xec46a7839d0c51 0x40e1ea85870446 0xe4a090c1170395) (w 0x944a0417d9322 0x4645138ca31dde 0x80c7008219022e 0x256c4ae8a7313c6))) (q (q (w 0x2f1c265814b0686 0x1c5c48b895f0022 0x192412e876312b2 0xb6c5d988a512c6) (w 0x289a10dc00b0006 0x2aca14dc2db0156 0x28ac53484bf0462 0x1b4434f873705ee)) (q (w 0xa7e24c86491362 0x8e45128ed3151d 0x28ac510816f0e6e 0x153432482db1752) (w 0x1fd42a342a18aba 0x4645598081046a 0x176414f82a11dde 0x97401281690bba))))) (q (q (q (q (w 0x15740f582db1752 0xa8632484990ebe 0x174c0688e27003d 0x17a477788f30d3e) (w 0x80c700831f0d92 0x256c32e8f0d0ce6 0x218c2a484850542 0x81c3af895d02d2)) (q (w 0x250424c84fd004a 0x9745d4891712be 0x258c0f5864905b6 0x4c25c826c81a3) (w 0xec43d58d4f0882 0x257408183d50b0e 0x40e4b38963074e 0x256438b850d01a2))) (q (q (w 0x258c324821b12ce 0x90a068c00b0006 0x38ac58e821f0232 0x8a20b4c2db04ba) (w 0x19442ec80590d6e 0x1c5c1cd8a8b141e 0x8c421c854680b3 0x1f3c53981a10ff6)) (q (w 0x28840b78be7110a 0x2ea44af8a2b1ada 0x7341a9896705b6 0x14a401288a5025e) (w 0x34408189410932 0x19244ac821b0006 0xa4a0b7c00b12c6 0x9a400f820d00fe)))) (q (q (q (w 0x2a1c09983330fc2 0xd4c0d980a10146 0x233a099c1cd025e 0x12145f880f3053a) (w 0x218c0b78133110a 0x257c00885dd05ea 0xb6c5d48717122e 0x14a401288a512ce)) (q (w 0x34408189410932 0x19244ac821b0006 0xf72099c00b12c6 0x380453989e301a6) (w 0x4cc4ad8f0d054a 0x250424c80250a52 0xc16d80d10206 0x86c4b3895912be))) (q (q (w 0x34600589630c92 0x3441d3804512b9 0x34600589630c92 0x40e005805b12cd) (w 0xc22068c0d10005 0x2bc436788a50d3e 0x19244318b4f093e 0x2c4ab895912c6)) (q (w 0x3b2c4ae413381a2 0x48c4f28b1d0686 0x1d8c068800b12ae 0x2b61bb80ac82df) (w 0x2fec3f0831d1711 0x6861a98763067a 0x27bc58e811b12b9 0x1c3c2eb83c7022e)))))) (q (q (q (q (q (w 0xa6c2f881fb12b6 0x2b44a081a1110a 0x4cc0f0816f114a 0x257c00889670ec6) (w 0x2f0c4b18649122e 0x344005895705b6 0x1bc7778a2a815b 0x2c746d282d9023a)) (q (w 0xb6c5e186491c56 0x90425f831080df 0x186c10b8dc11566 0x257438a85d90ca2) (w 0xb6c5e1895f00de 0x1a7c0f889410a52 0x255c4b186490d9e 0x1032037c00b01a2))) (q (q (w 0x14a4037811b8656 0x2d3c136849f15e2 0x2564056864910c6 0x245c4b180d112ae) (w 0x1cdc769406f8016 0x2e3c53483cb0ebe 0x1f3c255813f1002 0x3c8472385170f92)) (q (w 0xd2c3a5859f163a 0x192409185a303d6 0x4ce16d8ba91786 0x16dc5fe859d0d65) (w 0x19e42ec829f0e92 0x245c64886d112b6 0x4fc16d8bc30c92 0x257424c852912be)))) (q (q (q (w 0x2f0c777831082df 0x8bc53441a185b6 0x6842518dc105b2 0x14a44ae871502de) (w 0x192424c80250a3a 0x255c4ac80ad0266 0x257c48b896301a2 0x80436f416f8016)) (q (w 0x369408e824103c3 0xb6c5e18b1d043e 0x391c26f8434840f 0x6842ec8651023a) (w 0x257c101820112b6 0x128c360420d85b6 0x39d41208ec31632 0xb6c5d48a2114d2))) (q (q (w 0x8a636f82448437 0x80410682191b82 0x81c4ae87150436 0x258c324891712be) (w 0x3444ab82db1786 0x682103c00b1282 0xa7408e8e750402 0xb6c5d48e2b163a)) (q (w 0x278c08b8d528437 0x288453480f117ce 0x86c4ae8715041a 0x5bc4a082070586) (w 0x1bc05982db1752 0x25640568133114a 0x245c4b180d112ae 0x37d2037c00b12be))))) (q (q (q (q (w 0xb407986790e3a 0xcd405387490e7a 0x1bc19585610522 0x258c48b895f015a) (w 0x255c16d8bc312b2 0x1be00180d10016 0x3b0c18840a78206 0x2d44723877f015b)) (q (w 0x2c744ae814d0872 0xd2c09183430f9a 0x2f0c32489e503d6 0x29c16d8ba90ed2) (w 0x245c4b180d112ae 0x40e037800b12be 0x1a7c36784871495 0x40c45283530eb2))) (q (q (w 0x258c03786490ed2 0xc7c53441038016 0x2acc1b6822f02df 0xafc4f281230686) (w 0x25041cb83fa840f 0x1fc46a986790d8e 0xa743b981171d12 0x8e45398dc11566)) (q (w 0x29a4078802d045e 0xd9418f8b7f1456 0xb6c5e18207114a 0x29c324891712be) (w 0xb0c15f80d112ae 0x1da45a781e70592 0x1bc00589630206 0x102c40a86ca8017)))) (q (q (q (w 0x2c001402d8b4e 0x2ad4170880a8017 0x1fbc4bf406f9756 0x3b415b40a79312) (w 0x2c843f7895281a3 0x265a076c64d0016 0x190c0058b410fde 0x366c1ae89a28207)) (q (w 0x4431b80ed0206 0xc9c4b541e78016 0x268a10dc001041b 0x3dc3604239981a) (w 0x2a6c4f087408487 0xad43e4426d8ab2 0x3bc1a3834504ba 0xd744c7429385b6))) (q (q (w 0xa7e0058011135e 0xa4c2108209015d 0xa7c78b80110be6 0x2c3618139018a) (w 0x156c6a1877e8527 0x97420f87cd01fa 0xb6c78b80ef068e 0xb541b242a1860a)) (q (w 0xc7c15080af085a 0x30e4008829f0526 0x2c3618139018a 0xc146058242815f) (w 0x3c341018b450f0a 0x3140f380ef015e 0xd0c00586c30272 0x9ac5ae41e79e2e)))))))) (q (q (q (q (q (w 0x1c5c61c801103ce 0x2c3618139018a 0x12a0f3c0030686 0xb6c5d48d631e2e) (w 0xfa417383988487 0x90c122823f0c9a 0x358c5d486c11566 0x3bc78b82db033a)) (q (w 0x90e3978559133a 0x1df43e1800f0155 0x1c7c41a883b077e 0x1d0454c8ec30dd6) (w 0xd0439e8a9b04da 0x3e3978559133a 0x6e427a806f0729 0x6ac1ba8af50fe2))) (q (q (w 0x11b40b1877d0f9a 0x15644ce80ef068e 0xe7a037c3050e5e 0x1292135c559058e) (w 0x1dcc2d5883d00d6 0xcbc13580f502e6 0x1ef440b883b0fb6 0x82c3dc87c10f86)) (q (w 0x1bc58c8241048a 0x1cbc2ac899d01de 0x13ea007c00f060a 0x1da035c2b91d86) (w 0x8740b18787091e 0x91c14e877d026e 0xe242f280ab0482 0x2a6c3a086eb0e3e)))) (q (q (q (w 0x1cbc4ce80ef0e7a 0x1be310855900d6 0x6e428083851551 0xc1407783470356) (w 0x1564402839e80ef 0xb8c06982fe826f 0xcbc6c3810081a7 0x27ec2f28ba28203)) (q (w 0x2aa42e08469014a 0x4dc069810102e6 0xc1403b8b190482 0x3bc007862100de) (w 0x1ac121872f133a 0x123c3c5400f8ab2 0xfbc1ca83710ff6 0x1cbc2ac899d02c6))) (q (q (w 0x1d40df85c080df 0xe5407a807787de 0x1fac3f987770f6e 0x87403783490fca) (w 0x110c13c8241048e 0xd0454d8d090e82 0x92c2ac806b01de 0x2bd403740a58492)) (q (w 0x16da037c55902c6 0xe5420b8af50b5a 0x1fcc3db882500ee 0x1bc1a487e50fd6) (w 0x91c73089cb043a 0x9d4196827d0482 0x92c2ac806b014a 0x19fc5c2406b8492))))) (q (q (w 0x1564007806b03fe 0x1d0401783be801f 0x1ae2ac84371536 0x6e427a883d0729) (w 0x2040d583750fea 0x15644ce834708da 0x332037c3050e5e 0xcbc0bd8173016e)) (w 0x205c41d87db04d6 0x82c3e087c30f7a 0x190c3268559047a 0xef)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66527433515093),(1,52),(2,139102516093015),(3,140202162643103),(4,1148557009375576279),(5,140203840405625),(7,2535600815799726173893329037025328),(8,163),(9,14631420108),(10,16107044936),(11,37782843041131780001669151),(12,633902378211949163749429543102),(13,1153054010859233440),(14,140754603122926),(15,9798992004),(18,4169432588350818525189),(20,42540468503560861633629297070907859029),(21,9335020892328396644514),(22,11419241675325810251774780492054786336110852538399),(25,8117414157133615906949),(26,123709488275657),(27,990909030037299348),(28,120960574365829),(29,15369674953),(32,117112150016204),(33,48060594305458320926867576),(34,1148549861878800599),(35,604183958513249633632395526277),(36,40805157536115261268631572),(37,262469282558110257122470076420),(38,69521167628617262470258838),(39,8295763047532366175352370523185173),(40,4161183751),(41,77680900222019817689981061),(42,9408979005953461108789),(43,932349587141869713),(44,9408879935014305374409),(45,2072801),(46,71335072956957909446852756),(47,140203706310846),(48,594278926082371301625245606023),(49,1148550411231813822),(50,1148550411634647175),(51,15034138720),(53,309518863434079988981514600492),(54,508963937799708679),(55,170157800778020746303978464638533909078020),(57,1008924521548005472),(59,93547158644294767548790039495675857574827840355024900),(61,563012081197588525),(64,14610298712129802518532),(67,140753663434965),(68,1031448024021835924),(69,2109620688964945342841769637093412),(71,95118360191109),(73,1148555909192671436),(74,671105070464933917),(75,42374213540035671206454088636401057926),(77,66196547653035009932132484),(78,1134989027767132189),(79,1013427027905683604),(83,77077913339986916349362272),(84,609136323133382041685091147919),(85,57177960472612),(86,2535563675180068585778040646287365),(87,42373442543525871041542088210464022572),(88,4630945797),(90,77380661380308927027732656),(92,626473226745224938659165888674),(93,609138438938087850114493579300),(94,463918595274096659),(95,77380144817416823284498470),(96,279806489249922257446500597790),(97,1148557009375387855),(98,140202094755926),(99,8117490733720443977873),(100,77380624540868923878555733),(101,66801010639403517983391877),(104,631422265712337052736947011670),(105,2550308883),(106,2743318368875484444029762064906219141567258655),(107,4169401061504159490077),(109,73753367372096930460311716),(110,9445818459157327061168),(111,20605326109426132869043689193063489567),(112,47830500802579),(113,508962288129450001),(114,64987179291709346206105745),(115,1153061708313092311),(117,1466523),(118,77076843320744250138632297),(119,67),(129,77077433670597804372729961),(130,64382863906313925882445969),(131,72541342125621965746774088),(133,1099002018432000147),(137,544757999522153730336105742449),(138,17614380569790558223929912805856428036),(141,309519165554809381753641615389),(144,7527127353424409141271),(147,10256777031044682653702),(148,42374254137046760619979012013244465300),(153,20771641885507841358019222385770012703),(154,1040449722295509124),(156,8322211925),(157,9445867996554674692297),(159,20771641885507840989070829563410817052),(164,3099323249499784232966),(165,9445881501848750055477),(166,9445881515601169055934),(167,470469204716153676760165302404),(169,9224385467181551575197),(170,9445818460806594502829),(174,135254628819094),(175,968387729405444168),(176,68177841971287),(178,539028040540329225041730897541738329587716),(180,32040371606473048892735519),(181,905311496569012357),(182,77380587593332083373277346),(183,12684009508),(184,1148550411634647206),(186,9335011878529454563485),(187,4575346525265165926444),(188,77077876473534115690569885),(190,20771337609739730543990115838153981983),(191,123709353918621),(192,1139537163924217958),(193,131402243891334),(194,1139536064412590180),(195,1085494519158989007),(196,4612231016111485452324),(197,127008023158982),(198,1148550411634221218),(200,81922005311517),(202,21923873908871803094247740581935935054697610756100),(206,563003285439995957),(208,2535563670042023171950323676889092),(211,33853834127383134330069021),(212,62870636590030026458628232),(213,32038784983802034472189980),(214,4612194978517903646793),(216,414377898989232157),(218,508960090381066257),(222,4787225613019065034864830427971724),(224,10804772892),(225,42540448223627141381087668933298135069),(226,47834259382294),(227,1153045214430208145),(229,7527127353424409182353),(231,557138912068595405627115962525),(232,309521583996830009556973559839),(237,7637744766371566289032),(238,5172618635912188359347474317852807),(239,140752589594781),(240,21762620274578221248356358),(241,9408979020803177160866),(243,631413497679321034711712129072),(244,222108194734179),(245,62125964124191),(246,224307217989731),(247,9408875429215654740168),(248,8449153783441662746641),(249,1139543212245459132),(250,1157548813655277726),(251,11544076429),(252,123703179010133),(258,633902378027517761156409909424),(259,9445453589511982686239),(260,9408924963310440538269),(262,77078319244936421980242006),(263,11544076420),(264,17248821368),(265,127008023134415),(266,720657307595481097),(269,631425591254519178208528302165),(272,1787976885251268612),(273,8855477605105967636676),(274,57181517258799),(275,557137699674391536141433643068),(276,257513290607170738262798024708),(277,563017579560869933),(278,15436406918),(284,77077913367022262438297702),(289,2535600815799467869936149969936432),(294,40878446666603678975598469288791932976),(295,123709689569481),(296,1153061708514058399),(297,594282856124500891624589729940),(298,140202431144086),(299,37480611392548597035008028),(300,1153054010859167901),(301,9334953287748799856712),(302,3355697159),(303,9408979023553701060770),(304,7858875984734298349621),(305,8052379083746471807875246555832326),(306,1144038014773264505),(307,563003284902879249),(308,102266259734690),(309,901258131664140883093967175700),(312,7858875987483077419061),(313,4612194982366663966773),(315,140200551743650),(317,1148522919883980959),(319,123709353992325),(320,628946386297930151885490397316),(321,436899746692014111),(322,118207634505848),(323,633901769136785821773651845173),(324,959379983817744517),(325,9372026980363983839433),(326,1393961290351249271869179603070685057858707484),(327,127008023134343),(328,563003283292266516),(331,7858875991881727909941),(333,32040371439821719597195270),(334,3910993502291873857566),(338,309519165886913823825929289758),(339,631424986976103876665886097542),(340,77380107959970117470109856),(341,633902378359595188228338614447),(342,16175079625),(343,1153045214363558048),(344,12819161222),(345,9408947495602228551837),(347,138552828133500),(349,56826413324834500674486412),(350,86321730297989),(358,216193674244063237),(360,544997679734857736),(364,279806489249998819740818456606),(366,53332153114692),(367,257522056647699684107009564678),(370,12483715218),(376,1031441426414805140),(377,140203907670206),(379,4990062091780815244786373967085576),(384,77380661380308377943056574),(387,4169401056555014807581),(389,9408965495703194099782),(390,5192925804921125558695575288037535),(392,37782842964543095861051410),(393,1080985420899664029),(394,9003042550496724418693),(395,17114603740),(396,1085493418036633736),(397,1153061708849701019),(398,9113547359708362563741),(402,5192928284126082183797983338430668),(408,105014904504479),(409,103915527094429),(410,563009333559205917),(411,5132043903208386771182552895070351),(413,139104395952301),(415,1842008532686258180),(421,47832715665439),(423,68725651234869),(426,8892371100950639321293),(427,843838),(429,118206560665672),(430,9408979020804116897954),(432,62129319837743),(437,9298167940976811319452),(440,262473514794756239832910438404),(441,14647138180724011745284),(442,32039670540110861615415300),(443,9445881440825787473993),(444,1148544363515273416),(445,1135024217575620708),(446,1135024212408041544),(447,36574138591452133742518301),(453,72845897996400045136781460),(454,3557138452),(455,1144053406257291317),(456,47834259333127),(458,11953940561512800755716),(459,11953940565911115702276),(463,563009333559468052),(470,116561655931021),(471,67076048461901),(472,131956899242116),(473,1148544363917926600),(476,170159960915535338322983123979337711370244),(479,33853944789817235360546820),(481,140202833739936),(482,9445881518898026217662),(483,77380661375772338360148118),(484,77078356160951921170620578),(485,12027736546106405347334),(486,1148550410560438434),(489,1135023662383767645),(491,77679387575490026620911749),(494,37782842847449505079640068),(496,77077913371533560258347208),(497,1035941177416278150),(498,139654957023444),(500,37783064370525570580578357),(501,77380661380308374385868959),(502,140753663434909),(505,1153045213960806560),(506,1080973868913197153),(511,633901773896658352168087757010),(513,139653076934741),(514,1148541614803255453),(515,4464607521177263185969),(516,436899746758778909),(521,1153061708514517211),(526,53881573187643),(529,436896997912944672),(530,15053020595190753755202),(535,277331515718263861816842534956),(537,980486294215325723835155103804),(541,1098995421161267333),(542,563003285842878496),(546,144294678971646624732074257953136798908420),(547,1148557009308393687),(548,747659117976141924),(549,69823915677937124003561619),(550,17114603725),(551,63776814436899185663033489),(558,140204712960215),(560,72542965488657643831722130),(563,10134282293),(566,436899745617928215),(568,77078097870500593183211686),(569,1148550411634606176),(570,9445881479862276055190),(571,117111747322013),(572,77077913371533560258298018),(585,51682885287967),(587,57181517570055),(593,5838979091),(595,1148555359436529823),(597,32039744214494417124630546),(598,9003042494414315921425),(602,968384431541878919),(607,3099219652964123844614),(610,9445881522748867059900),(611,1040449725516660871),(613,1148557008570081442),(617,1085494517682479270),(622,626471413061293559543624073380),(641,120960574849172),(645,1130537661654278292),(650,9408924972110828871878),(655,8117526716334215757877),(660,544997682687942703),(665,52232909922324),(667,77380661402795036441329823),(668,1040449725517078678),(671,454910296507981844),(673,950370033166598281),(674,716154814057291909),(681,68726725247027),(687,1148538315798208669),(690,4612194982366663966756),(697,53332153114644),(698,1080987620459790493),(701,1139542661952815261),(703,9445881507353758081184),(705,9445746386167106084984),(707,1148544913002586313),(710,1085487370991116421),(712,563009332217085981),(716,7896165812190323589173),(719,53332421566486),(722,563003286044237904),(728,563017030140936269),(730,3173222820734786846741),(737,131951194325124),(738,1966243),(747,140204712960173),(749,15436906723),(751,53836026009000789738041372813879246921),(752,125908847075461),(758,1098998719897100436),(760,3911178173518847582237),(761,46733271146525),(763,139652272136220),(764,37782842811411361070989316),(765,37782842955540295122739221),(766,563003286044188752),(772,140203907670175),(774,9408879922918737567889),(782,9408924972109419585698),(792,4169428079254102941764),(798,4949474988141426546028659145416852),(815,1144000073769394261),(826,77380661366797576711749703),(832,13429734148748914294828),(837,1139542661952872654),(846,631425591254555267487008948396),(849,436900845800628241),(850,1648378493358686254),(851,73753330424556786788909188),(857,2474706541639984282934696663859250),(860,3468379745208492269596),(861,1135023664799875122),(864,32038969451238373051219972),(894,139102583947384),(898,382851053202612229),(920,1144052850327527509),(927,9445881522746920943823),(929,8412201745202163761205),(940,140754603065534),(941,135254360367302),(943,436899746758959135),(944,9408978976266580131912),(949,4169401060404647862303),(953,1751936540138848260),(954,7010483411371720622227),(956,1787965337157812228),(958,1751958533056086060),(959,1823994134176776196),(967,29140413980717),(968,8080529676185585819790),(970,563009333223735334),(973,77077913177855133291372701),(975,3252503),(977,139104663568468),(980,138003005079700),(981,16443433158),(984,1130524467044843668),(985,1148549861475606648),(986,29140078272532),(989,9482347116149087568012),(991,87421308928120),(995,118211393167519),(996,1783483730447679532),(998,1819512527466643500),(1001,53332153114655),(1004,507942),(1006,168797668373308219157782227323025587585030),(1008,102266460979345),(1014,3837377681477190885412),(1017,3219781),(1018,3252549),(1023,140200551743609),(1025,3285319),(1031,604183655986723406334272274580),(1037,1148553161084338338),(1038,1153061708849963198),(1039,132503634845858),(1040,1564775),(1054,563003285440143392),(1062,1013431426489106552),(1071,9445872508950864896200),(1072,1080973871395962929),(1076,68916188025306308254924816),(1087,70126220901799928511668391),(1100,1148557008704086178),(1119,510092958412860430718069817464),(1125,140203907473567),(1127,262463237892181762718379950084),(1131,9076879066384309362793),(1133,77380661434341676591579256),(1136,623995532539951397781544075397),(1138,508963937866719277),(1139,307042076661112988414421516332),(1145,990895282651799685),(1156,9335097462319832735945),(1162,486445941139210293),(1166,1085494518890438791),(1168,125357748330601),(1177,119860593524856),(1179,80273342496888),(1209,14647097636781151133702),(1217,995357646566178889),(1224,563003284903239712),(1230,16912310364),(1236,1085493418036633764),(1240,508967237542551600),(1242,9408979022454189777058),(1249,9335151512112028041378),(1251,51682885672982),(1252,1135030266232430748),(1254,4612194980716322824245),(1258,463922444504735766),(1259,131401304367238),(1260,140754603065555),(1261,7822131103828367884341),(1265,4161183766),(1266,47832916992031),(1270,140202162667679),(1275,495453140528439366),(1276,1148557009576755388),(1280,140202833838239),(1282,140202162692246),(1285,17247993976),(1294,127008291610825),(1296,3557064724),(1297,9445872508951536042172),(1298,262470492037476332793191841836),(1299,32038969428721474224758790),(1300,1148541610709139598),(1301,4026966036),(1302,9445579739236997152790),(1305,1044947826982305928),(1306,1153060607593439420),(1309,1040449722295435396),(1313,139651399491689),(1314,56631627382820),(1316,1153045210403151953),(1317,140752589553823),(1319,83021986971678),(1325,3910984490694438273046),(1328,1153061709319946478),(1330,110620881945345169050697806),(1332,4026966052),(1335,1139531116677685405),(1337,4161183782),(1344,1148555905367113890),(1345,508960090515300369),(1347,9408681738693791424662),(1351,508960089106333704),(1352,4169432588350818664516),(1353,59380540940341),(1357,563003285440069692),(1366,1148553160883396798),(1369,3557081110),(1371,8560320698775009263749),(1374,563000534983155732),(1376,855771900802088983),(1378,140204511731943),(1380,4094124054),(1381,4868332964281059952614886513688712),(1386,135254360367254),(1387,9076897086833086128283),(1388,563017031214342189),(1389,113260906021007),(1394,16980386007),(1396,8302030245798761529416),(1397,562997787881807901),(1399,113260906135695),(1403,66497856833787026402869393),(1404,8486484173537817460935),(1408,56631157776457),(1409,60480119693382),(1410,802216581217963555740656402436),(1412,986392782670373014),(1418,140752589529248),(1420,3910993503941007040542),(1422,6912647190),(1424,126457259958377),(1430,138003139313814),(1435,131956697145449),(1436,9408974517204488781863),(1440,126459139006569),(1442,6778429460),(1446,1135039057157390385),(1455,1153061709118619711),(1457,131954818097257),(1469,61964864639088881522802824),(1471,563012082606768181),(1472,851249056633888821),(1476,1153061709319946430),(1480,123314344747336099095494722),(1488,15301746793),(1491,127008023060627),(1492,68723033915437),(1498,57181517660230),(1503,5192923328738667914020240177209492),(1504,563012082606710813),(1505,5838880775),(1507,140204713099454),(1509,9408924948467973095583),(1510,3431418694817707868166),(1512,62129588469840),(1514,88521222373392),(1515,118210990170247),(1516,58281029312565),(1518,1153061709319823567),(1519,37480611392548597034950684),(1520,37783101295547713162223652),(1521,1144000072963760149),(1523,3910993503941141299230),(1524,544758000333995134207485255828),(1525,8389484636),(1528,68725651234845),(1531,1148557009576886460),(1532,9408979022454189424813),(1533,9445881487010175377565),(1535,33853833920188962826453008),(1537,127008023158985),(1538,6913040437),(1539,2535581007852144903101537122107421),(1543,9003056068993060732965),(1546,68725651152941),(1547,30225949719762040749342724),(1549,6912622614),(1563,56631627382837),(1564,17247993968),(1568,963883583378350223),(1575,1040449725718405270),(1576,1148550411634532553),(1580,623995532539951397781544075412),(1588,77078097884011393944461478),(1593,140754603065503),(1595,4094124070),(1599,4058752127208774099017),(1600,8892371093253386739848),(1601,1085487370991116408),(1602,68725181423645),(1608,4612194982366664065072),(1610,1148557009576755357),(1622,508960089106333713),(1624,7564070402610823307400),(1637,1148557009375502524),(1643,981886983952621719),(1644,508960090515800137),(1647,135254360342687),(1650,508960090515644448),(1653,51682885672991),(1659,140204712829085),(1661,589329584920792348176835461254),(1666,1153054010859135136),(1667,1085491219550249117),(1669,9408924972660920205478),(1670,1098999269653364869),(1673,1153061708514181295),(1674,1085495618804056136),(1681,139652406370436),(1684,9408884439714182586569),(1686,1153061709118578919),(1687,140202162692255),(1691,14430101639),(1692,139102651064477),(1695,1148536116775346377),(1698,4462640200925449885942090529144952),(1703,140202431144134),(1705,905310946343420049),(1706,1098995421161300116),(1707,1148544913002610895),(1710,135254360342663),(1713,50583239565331),(1718,68723033743380),(1719,563017029805056045),(1726,17181712592),(1727,1153061706366836926),(1729,72845344589573134576918664),(1730,77380661380308926490812592),(1733,563000534513369133),(1734,131957436235919),(1737,9335151509363181977757),(1741,9408924972111030313161),(1746,66527366086664),(1760,5838782483),(1779,86321663099000),(1781,436900846203306001),(1784,4169459613798484222000),(1792,55528894382100),(1794,8744747577974843482260),(1802,119687567288493311217205314),(1803,12818636853),(1805,120960574890117),(1810,604184865318429932429323190405),(1813,6912720949),(1816,4169459613796068098093),(1826,9999712309),(1827,6308945939),(1833,139653412757609),(1842,14430027935),(1845,563012082741321781),(1846,117107921231941),(1850,68723436593188),(1860,68726724976693),(1864,12684795957),(1866,716158662347989127),(1867,135256373649558),(1868,127008023158934),(1872,9445818437715709255840),(1880,7637807818416556523665),(1885,1139532216055480440),(1889,57177826041861),(1893,1153061709319823550),(1896,9408924972109151125670),(1898,1067415241073745991),(1901,1031444175731146949),(1902,563000536124137532),(1904,105009199357983),(1908,468407899371388964),(1910,1148550411634647238),(1911,3099179116718851145732),(1924,262463237855265752723526688774),(1926,6778486837),(1931,5704687621),(1932,1026886689765105714),(1933,32038858784289677948207133),(1949,5192923328738667914020240177209365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15641cf83bf09f5 0x13d41df8552814b 0x34c025837505fe 0xa8c03b823f014a) (w 0x26740378b19053a 0xc14121872f0ab2 0x3c326864300d6 0x20d407d826a8097)) (q (w 0x8fa037c77d0356 0xb32013c031004e 0x86401384fb0046 0x1ac182804b00de) (w 0x90c3978559133a 0x3e00786430c9a 0x1b0c28682430005 0x1e6a013c1e70016))) (q (q (w 0x2b14456888d150e 0x45c41e81b702e6 0x1c6c5e182ff182e 0xc7c6e087390aa6) (w 0x440358b19077e 0x15644ce800b0d86 0x193431b87d30e5e 0xb7401780010c86)) (q (w 0x1bac5e140318ae6 0x71428c83af0796 0x1fcc4018221072a 0xd243f287e90fce) (w 0xbc018824b0492 0xb7431b864d0c86 0x426b87d30ae6 0x1b0c0f38027018a)))) (q (q (q (w 0x332a013c0ef0016 0x2f6438b897d04be 0x2624053896b0006 0x260400580110272) (w 0x25f46cd80668097 0x1934321897f128a 0x86c037c00b0c6e 0x2c013804b0e5e)) (q (w 0x113400940278686 0x31438b87570e56 0x18c3b281f90d86 0x9e1a1800b004e) (w 0x29cc0ce8d630d81 0x1cbc2ac899d01de 0x3c5c715807300c7 0x19415840778006))) (q (q (w 0x3a5c5fc406582e2 0x444d1825f079a 0x45c715800b0e2e 0xf7c01440a593c6) (w 0x1aa453089d90a56 0x1c5c4f18117014a 0xc00586c31872 0x2c36180770053)) (q (w 0xd5c0394077804e 0x2c3618077014b 0x2c36180c5004e 0xa406240778002) (w 0xa6000800b0d86 0xc053c2db1751 0x29403b80270052 0x9c00586c3018a))))) (q (q (q (q (w 0x15fc0f740778002 0x2c3b2844d03ca 0x34b42268092814b 0x31400580a50eca) (w 0x4049c00b0d86 0x366c081407780ee 0x268a052c00b01da 0x288418f85fb03e6)) (q (w 0x2d04539823314d2 0x2de31b899b1642 0x1dc013800b0006 0x17ec4da82b6819b) (w 0x288449083d50df2 0x1124685861b14d2 0x29cc10b823302e2 0x189401386c30022))) (q (q (w 0x1c5403b86430c6e 0x9e00580cd0d52 0x1de1a988cb0789 0x25b2013c0270005) (w 0x101c4cd40cd80ca 0x34e3308663131e 0x2be013878f015d 0x1a7c30886ef0006)) (q (w 0xd744d18b390eb2 0x406280110bba 0xd0c00586c31872 0x2f6411c40ed8052) (w 0xd0c00582db015e 0xa407680d30006 0x2c36180c5004e 0x208402540af8002)))) (q (q (q (w 0xa72025c0af12fe 0x1b0414c8ab308da 0x3c5c0ce8d6300c6 0x3054397899d01de) (w 0x9c00180af8ab2 0x12c397820d01a7 0xa025c00b0002 0x3b64d18ccb02de)) (q (w 0x1c5c0018b5f016d 0x361406e80130e56 0x9c15f8b410ece 0x2de590800b0c4a) (w 0xc401783bf0f29 0x2dc062857305ba 0x1bc0768559182a 0x190c11b823b1682))) (q (q (w 0x1b0c02586370c9a 0x1d62017c0270016 0x1b0c61c80290686 0x11cc005802f0d52) (w 0xa6069802f0016 0x4014807312d5 0x2c01786070d86 0x181c06680d08053)) (q (w 0x2941a187d88063 0xbc00581390062 0x9c01482370c86 0xa642368be68063) (w 0xc025ca731566 0x15644ce8c1500d6 0x2c36180310e5e 0xa411b86430c9a)))))) (q (q (q (q (q (w 0x2c0178473004e 0x9c0fc8092804f 0xa6101808a804f 0x18dc3b3814b0005) (w 0x36c134402f8016 0x1c0414d815b03f6 0x221468981af0dea 0x7340098b09103a)) (q (w 0x2fc32a88a51196 0xd0c4ad81170246 0xc7158bd9163a 0x1d9c48b895f0022) (w 0x87c31b80270016 0x255c1bb84971282 0x1d9c4ae8637005e 0xfda017c0270016))) (q (q (w 0xf7401183b50162 0x4647868b450c46 0x278c4ad88a5042e 0x1941a9894114e6) (w 0x31444b387070686 0x257c0048d2d0eb2 0x2c35487150ece 0x2482004c0270006)) (q (w 0x1d64628800900ca 0x2c01786a90ece 0xd0c1a989da8013 0x2c017800305e6) (w 0x26013800912ae 0x1c5c3ad8d5d054d 0xac290400b89c2 0x9e2e284e10e2e)))) (q (q (q (w 0xb92015c5770025 0x11fc386852b01d2 0x2f1c53085db069a 0x1c9426587110ec6) (w 0xbe00884e10e2e 0xc64d189f7132d 0xec46ab868b1a19 0x11c2035c71109c2)) (q (w 0x278c5598343042e 0x1ad41ed852b022e 0x1be00484e10e2e 0xd0c10b805f19f5) (w 0x149408b82fd1566 0x300c2708717051e 0x1be03782db0012 0x1ce125842f1d11))) (q (q (w 0x45c0178b1d1345 0x35743ad83e30a4a 0xbe00484e10e2e 0x335c01f81d70f75) (w 0x1bdc39687a918b2 0x444697800b0eb2 0xde4292812b003e 0x13846ae83e308fe)) (q (w 0x278a005c7170eb6 0x45c005803f8686 0x1c5c00484e10a4a 0x2632005c02f0e5e) (w 0x1a7c01882710616 0x133c04787ff0eba 0x1bdc20a801508a2 0x10ec1d080830cae))))) (q (q (q (q (w 0x34fc013803b1c36 0x7c46b800b07ce 0x35741da812b045a 0x1c5c697875b0a4a) (w 0x1d7a005c00909c2 0x22dc24c8a911cda 0xbe5b189531372 0x2a3a018c7130629)) (q (w 0xa5c4a389b1046a 0x6dc1898be88117 0xdfc0be831f1122 0x22cc4c983451e1a) (w 0x86434f808b129e 0x2acc03780a707ea 0x2d8c077802f13c6 0xed46ab806b1a5e))) (q (q (w 0x138429281170eb6 0x444018865d0e2e 0x240058c030762 0x261414b8988805f) (w 0x444018802f12fa 0x2c004806b0762 0x1f34036877e8017 0xcd45f88c0701e6)) (q (w 0xbe19585610522 0x1ae1f186590169 0x355c00e80e7101d 0x206c16a806b0d52) (w 0x7c08880310ece 0x1d6c2928d5d0256 0x2c00484e10e2e 0xfc3ab401d8022)))) (q (q (q (w 0x7c3b3843b0dee 0x2b546ae81170256 0x2c2708717003a 0x112005c0030012) (w 0xd0c3b480190602 0x45c01a871713c6 0xc004800b140a 0x6608780c68017)) (q (w 0x360a00ec111003d 0xaac199403f83aa 0x35545f484590dee 0x1d9c08781d70a06) (w 0x162c08780370022 0x269406f88b8806f 0x197c4b4406b92d2 0x28845ef8a2a80db))) (q (q (w 0x18f40fb84dc80df 0x1d3c0cb8707075a 0x80c3f6408b8e1e 0x270461c81c28127) (w 0x1b0c2d78897190a 0x1ac38c80d4814b 0x2c4dd83f50332 0x1b4423788e680d7)) (q (w 0x8c41178a8f1362 0x288403788e518ee 0x1be24c85291456 0x22c5488ed51721) (w 0x1bc07884f3009e 0x15240b380ef1332 0xe3c24c85570a96 0x302027c5591382))))))) (q (q (q (q (q (q (w 0x245478685b50cee 0x22e1018389168a 0x22e404581c9009d 0x2c28689bb00d6) (w 0x13e1fa85570ab2 0xa1c1c78a231331 0x13c36189c11872 0x13e00585490ab2)) (q (w 0x13ec299838300dd 0x1ae24c85b70126 0x4bc0d98057066d 0x1ac07885b50686) (w 0x26cc0b3850d1382 0x26640f8887517aa 0x12643af88b90126 0x15e008800b1376))) (q (q (w 0xd3c053829d00c5 0x12643af852900ae 0x2c4d98f171376 0x270461c80c880af) (w 0x18a035c0110d86 0x1ac05380af001e 0x14344cc80570d86 0x13c0498f170016)) (q (w 0x3e005895501de 0x13e007800b00d9 0x17cc4dd83070329 0x225c5f180a50f6a) (w 0x2c0278d631e2e 0x2c4aa800f01de 0x24413d814e801f 0xf22027c011011a)))) (q (q (q (w 0x7a02bc0110e2e 0x18e2708109051e 0x1ae0c383551265 0x1be25884bd0025) (w 0x139c0ae86ff02a5 0x29639889688117 0x2be008833b0799 0x26fa05acb7f1329)) (q (w 0xb6c70089950996 0x1e8c270850501e2 0x444de854912ca 0x1c3c64a89be816f) (w 0x156c44989bd0a92 0x291205fc987016e 0x3261018b4509e6 0x152409780330761))) (q (q (w 0x156c44981d7067a 0x21c447983b0819b 0x224c19e854901c6 0x26dc06489a10ab6) (w 0xec2068c987132a 0x1ca466b40d3821a 0x94c230874f1b26 0x75c19e80d30326)) (q (w 0x25441ea87ab174e 0x3244d080cd01a2 0x156c44980bf132a 0x26f44c38549016e) (w 0x2dc05789be816f 0x9c2057c549137a 0x313a05bc9951742 0x147a05fce1b050a))))) (q (q (q (q (w 0x25445f48645063e 0x265461b89a1017e 0x141428187130702 0x224c270810f03ae) (w 0x2bc2ac856112ca 0x272057c549130e 0x3c6204ec0af15ca 0x141438980bf85b6)) (q (w 0xcac4b284e1013a 0x2b944de85490ace 0x1dc41f6409d815e 0x3361d989be8193) (w 0x1144df40d1815e 0x3441088582808b 0x2bc04e889303ca 0x172c1b3803281a3))) (q (q (w 0x3240f2812f0762 0x32402280d08067 0x276057809d1126 0x4a057c451019d) (w 0x1f22067c58b0af2 0x15a068c3230652 0x4a02bc0c31d76 0x2e044ca40c382ba)) (q (w 0x356008827681a7 0xcc206dc01104d1 0x4454040df8022 0x3a6008833281c7) (w 0x14da076c01107d5 0x443f040f58022 0x406008861c81f7 0x207a081c0111035)))) (q (q (q (w 0x440c6410d8022 0x4de0088a3a8257 0x26d20a5c0110565 0x4444c414f8022) (w 0x56e00889c282a7 0x112a0aec01102e9 0x442a141638022 0x39600880e482df)) (q (w 0xc320b8c011039d 0x4409a41738022 0x5d6008838a826b 0x2e20bdc011089d) (w 0x443cd40b98022 0x63600881bc830f 0x8220cac01108f1 0x440f1419d8022))) (q (q (w 0x46008816c8357 0x26520b1c163003d 0x1cfc345416d8a7e 0x1c94270845d07fe) (w 0x14fc22e8994836f 0x282c0db896501fa 0x2544449872f137e 0xde44708284836f)) (q (w 0x6f638b84e115aa 0x18e14280630251 0x2592094cbc11329 0x44401841c3990a) (w 0x1c4c0de80630223 0x26f4449812909c2 0x6dc4de81c3137e 0x26fa031c9b71126)))))) (q (q (q (q (q (w 0x2652013c965004e 0x26fc07e8b45088e 0x9e4498063004e 0x2dfc4ca803b0385) (w 0x26f44db88930656 0x332013c063004e 0x15fa031c027008a 0x794094c9bf0ed2)) (q (w 0x3162013c02700c6 0xde427087131c8a 0x9c02b89bd0656 0x26f419580bf1126) (w 0x26fc013889300ae 0xcac66589bc80c7 0x2d144ca81b1063e 0x26fc031896501fa))) (q (q (w 0x18e0138893013a 0x9c4b28057137d 0x3f4008816c8363 0x224c3b681b109da) (w 0x58a008c951004e 0x1384147806b0222 0x26541958f0c80d7 0x26f4013889300d6)) (q (w 0x18c00889bd0386 0x321444940119126 0x1dc400d896500c7 0x2b944de81e5004e) (w 0x97416f40118022 0x2a4c316832b0cfa 0x15c4ca88b5137a 0x224c276803b1a5e)))) (q (q (q (w 0xb6c00883e7004e 0x1ae0d581f280af 0x26540358c851379 0x15c4b280fd168a) (w 0x440138893137e 0x20c14040579342 0x1ae32a83191352 0x353c3858c8310fd)) (q (w 0xf544df85151da2 0x9c02b80fd8ca6 0x1246f340118022 0x2e22013c9ab01e2) (w 0x26844de8a0b1c2e 0x68c71540498e2e 0x12424c81ad0b82 0xc44ca405792ca))) (q (q (w 0x26f42928e6b050a 0x268467b810f09c2 0x22d402b80110e2e 0x261c008809d02f2) (w 0x26fc4a889a1136e 0x2c740d285b88063 0x15e24d81bb1c56 0x58e29284e902f5)) (q (w 0x50c01f8d371265 0x23c081403f9bce 0xb5c01f8163050a 0x22d41bc805710e2) (w 0x2744df8717033a 0xc44a889a10022 0xd6c6f34031930e 0xfe01883e70022))))) (q (q (q (q (w 0xfc0a280690489 0x75c4db86330596 0xfe4d08011043e 0x21c404280e51961) (w 0x954499839b007e 0x26fc1f3801102be 0x39ac4ca84670062 0x26844df8049136e)) (q (w 0x2d1418c8994807f 0x1492024c0f10286 0x12425a893709d2 0x57c12a816b1266) (w 0x26fc38b81d707ce 0x119c01f80310022 0x4643bc40319342 0x334018403f823e))) (q (q (w 0x1240ec81288093 0x36a018c0110062 0x135426340498d6e 0x15e0788de709ee) (w 0x14fa047c0931329 0x2f744ca857b1e76 0xc40a9876308ba 0x24e4b2801103ae)) (q (w 0x80426d86c105f5 0xb6c6c582ed09ee 0x3dc46740cd869e 0x362c1a780cd01fe) (w 0x26ac49a809d05b6 0xdd2066c9bd12ca 0x13dc1768201007e 0x25ca01fc7c905b6)))) (q (q (q (w 0x362c3e4803f04ba 0x3341a2834705b6 0x25944d58935013a 0x1c4c069403f937a) (w 0x355c189850517d2 0x43c27089bd137e 0x75c4db80311a72 0x151404b40cd8022)) (q (w 0x1c1a98709001a 0x15c4df89ed026a 0x4bc00881d7013a 0x24c4df40078062) (w 0x259400388b5007e 0xbda003c951019a 0x39c499403f8d3e 0x1aa43b38d57006e))) (q (q (w 0xc44df84e10e32 0x81201bc0070022 0x15e09587670d52 0x15c312864f011d) (w 0x2594018809d137e 0x1e4a88007006e 0x2efc51a828f1bcd 0x161c22387630af6)) (q (w 0x1c018833d137e 0x2f8201bc01103ae 0x26545d089650406 0x353c499805908ee) (w 0xdc4de89bf0b0e 0xc400383d50022 0xc40228987136e 0x1e018800701fa)))))))) (q (q (q (q (q (q (q (w 0x3a2008c3d1081d 0x142a018c7590d6e 0x116c49940378dee 0x1d7407486b5032e) (w 0x1c542818037094e 0xde0e4855f06a6 0x22fa022c0e90225 0x268202bc77104b2)) (q (w 0xb6c5e38c1b0e2a 0x25dc2d188b506a6 0x26f44df85bf000e 0x1664db89510932) (w 0x26fc50583531d95 0x26f416d8c1b1342 0x224c67b89be811f 0x16404788b50372))) (q (q (w 0x16600389bd0dfa 0x164047c03b017d 0x16600389bd0dfa 0x53c049cb1d1341) (w 0x4e43d18059137e 0x1660038977137a 0x1c5425387070151 0x1c3e98976812f)) (q (w 0x1de407980e0813b 0x1041c884391c2a 0x51c06d8ad709aa 0x6cc0d78eb1012e) (w 0x117c0d440978e2a 0x272429e836b0082 0x11c04b85e10a0e 0x1cbc2d780210756)))) (q (q (q (w 0x2ba020c7130bb2 0x24cc76d87b108be 0x139407581590e1a 0x1efc2e181af1d62) (w 0x26ac49a80610082 0xb6c35d80950e26 0x15840da88710e5e 0x26542ec87151126)) (q (w 0x25dc4a885af16fe 0x3d2020c9b7000e 0x10416782d306d2 0x158466c81b510e2) (w 0x306c4d087151126 0x26fc1a981cd05b6 0xda023c9b712a2 0x15241e98037821e))) (q (q (w 0xb6c60d89a100c3 0x1d7438d873c812f 0xc4c01b40a98e2a 0xe444b98432815f) (w 0x2bc4b284d7157a 0x33642d080a90d6a 0x306c4d0872f012e 0x25444df835305b6)) (q (w 0x26ac0038977136e 0x139462c4097926a 0x1fe03f85ed0b86 0x6d443881af00f2) (w 0x158438981410286 0x25c44986bb008e 0x265439781cd06a6 0xb6c4db89bf16fe))))) (q (q (q (q (w 0xd2c51240478b5e 0x1c6c0718ad9052a 0x1ad40ed875d0122 0x77204bc71508ca) (w 0x3a4063819301d6 0x310431186b70306 0x1c5404b8acb15de 0x64a04bc10f03ae)) (q (w 0x3ec1b183690636 0x43c0eb8715012e 0x1c4bb89ab126a 0x265438988b50bb2) (w 0x2bda04bc9b716fe 0x1a9a054c0d506b2 0x2a404b803900f2 0x75c0878a8310e2))) (q (q (w 0xf4c2b087131126 0x33642d285490aba 0x26fc02388b50b46 0x265416d8c1b1342) (w 0x1c4bb872f16fe 0x26dc4a884990b5e 0xec05a403980b2 0x18e031804792ca)) (q (w 0x2af407f83711535 0x1e62d0859d0ab2 0x1efc09683d713ad 0x2c2440e8aad0f22) (w 0x26ac03c84391266 0x2af40788353039a 0x271c00389770ab2 0x1c5432885d91a52)))) (q (q (q (w 0x2dfc4ca8b1d1342 0x11c4df806307ce 0x11e4db800712ee 0x26fc35d83530ee9) (w 0x2dfc4ca82db0076 0x1efc2e181cd0e5e 0x26dc023808300fa 0x265401d8964808f)) (q (w 0x11c45a8b7f013a 0xe602c89b70072 0x3c62023c609137d 0x306c4d089bf032a) (w 0x24ca02cc00705b6 0x4ac0808d850826 0x24c68a89bf0ece 0xe601c805907ce))) (q (q (w 0x1663b185d7078d 0x224c02c85f11329 0x26dc32589bf19ee 0x22d40e681171356) (w 0x26f437e80390246 0x18e4a8800712ee 0x56a03ccb011341 0x26fc4658ebb04a2)) (q (w 0x48c45a80630eda 0x26f43d186fd0072 0x23c00389770272 0x18e00389bd0dfa) (w 0x254203ec5131959 0x260c01b408f8d46 0x23c4498b011342 0x254409188b500fa)))))) (q (q (q (q (q (w 0x1f60038977136e 0x18042e181591db5 0x17c53481fb156e 0x2654389865b1b1a) (w 0xf1a047c9b716fe 0x10204bc2d306d2 0x59c04a808f00fe 0x2654389872f0b5e)) (q (w 0x10605089b716fe 0x10444983130089 0x6cc05080a3012e 0x21c475889b7035e) (w 0x73408b835300fa 0x1c4bb8123116a 0x1162b08cd88083 0x224c08782f10395))) (q (q (w 0x1f44388041008a 0x2dfc4ca8951022e 0x48c45a8353136e 0x6b2020c00712ee) (w 0x25cc27a83831c2a 0x259426b8559157a 0x24d44db89bf0082 0x18c01c81251356)) (q (w 0x106003897712a2 0x268434f86391605 0x1d9c02385130eb2 0x25dc09188b506a6) (w 0x65405f4045800e 0x26fc0228079000e 0x104003897712a2 0x3b7460b40418072)))) (q (q (q (w 0x156455e80ff05ba 0x2dfc4ca803b12ca 0xe4092811d136e 0xf9c031800712ee) (w 0x157c49940458082 0x15844b2889308ee 0xf415d40478ab2 0x5540868363041e)) (q (w 0x3c449980dd1352 0xb6c35d8abd1612 0x232c3b3872f039a 0x265401d865506a6) (w 0x26fc46580471e1a 0x25dc09188b5022e 0x18c0208045000e 0x239412b40398072))) (q (q (w 0x56c06f8ea0807b 0x45c04940418676 0xd4c1548bdd00b2 0x102445a4045839a) (w 0x27e42a484c5008a 0x25dc09c87a317ee 0x282c46d8cf71126 0x1c37e8039063e)) (q (w 0x26dc24c89bf137a 0x48c58e404592a2 0x53c45a89a1008f 0x1e8c46d80451196) (w 0x26f409c8a0b0dfa 0xe418f800712ee 0xb2c17b4045937e 0x1efa02cc64b00ea))))) (q (q (q (q (w 0x21c475881410196 0x1d6402f836900b2 0x254401b80af0d6a 0x1c541a989b703ae) (w 0xe0c1318e14806f 0x135c1c885a109ea 0x6bc15e804280b3 0x1644b240438366)) (q (w 0x24d40498061006e 0xcac449872f1356 0x26dc24c8039008a 0x1c4bb89bf12a2) (w 0x32b40218870806f 0x254401b81170a26 0x224c0eb800712ee 0x26dc01c80450656))) (q (q (w 0x26fa01bc9bf06a6 0xcac449872f00c2 0x25dc03c8039008a 0x336401b8951000e) (w 0xde4db8951006e 0x22d42d18a83136d 0x10e0038977006e 0x28943ae829501c5)) (q (w 0x16638a84650d6a 0x1cac0ab80490eb9 0x26ac49a80591266 0x64c0cb80910e2a) (w 0xf4c08780190152 0xc7c2a4854d0aba 0x33644d081d70e5e 0x48c4ea804310e2)))) (q (q (q (w 0x26fc01b88b50b46 0xcac44983290646 0x1c4bb8039008a 0x52a00cc9b712a2) (w 0xde1a98187063a 0x1e2021c5a3116a 0x28b2024cbcb0256 0x48c58e89a10256)) (q (w 0xb6c0218049116a 0x224c0eb80190ece 0x25444df80450656 0xe418f800712ee) (w 0x131401d82a88033 0x282c37e87a317ee 0x26fc4bb89bd0272 0x38ac1b08be6808b))) (q (q (w 0x25dc2d183291356 0x12624f8039000e 0x1664ca8ba11921 0x18624f82cb0076) (w 0x186c30f83d913ad 0x19442ec8d2915b6 0x45c52d40638e2a 0x1244d080630366)) (q (w 0x21c4165849f00b2 0xd4c0e680191356 0x168c45a82db0652 0xe40038977137e) (w 0x13c04b8b7a8093 0x2141a981cd0396 0x63c0a880fa809f 0x1efc029808d17f6))))))) (q (q (q (q (q (q (w 0x13e0e6804f027a 0x11419588930092 0x26fc45a81cd06a6 0xc7c00389770b46) (w 0x1164db80190072 0x26dc31f89ab0be1 0x224c4bb803b132a 0x26f437e801902ba)) (q (w 0x17f44b24049800e 0x124022801900c2 0x21c2029c9b7093e 0x224c4df8053009e) (w 0xe418f80490656 0x2e842f840498032 0x26544df8cf71126 0x26ac4de86fd0076))) (q (q (w 0x1c4bb89b70032 0x6401d80b6809f 0x2592027c04f136e 0x25dc091804f138e) (w 0x12445a8045000e 0x19c454989a0808b 0x26544df8bf7029e 0x26f409c87a303e6)) (q (w 0xe418f800712ee 0x5d2024c0450032 0x13e5e588cb019e 0x1b746c280cf1c09) (w 0x3454354812b0d3a 0x43c4ca8c051342 0x75c3b383e70076 0xdc67588b480a7)))) (q (q (q (w 0x26fc021805312ca 0x124397832b1126 0xe418f8019008a 0x7200cc00712ee) (w 0x1da41f9401d8212 0xe62ba8d44806f 0x173c3ac847b1099 0x3b843b481e5062e)) (q (w 0x26fc3d988b50087 0x1c4bb8019130e 0xc5c2a48026808b 0x22d409189c70b52) (w 0x12c41e140278f66 0x21c4024c1c70aea 0x3a4241803880a7 0x28a423a83c70eb2))) (q (q (w 0xbda01cc76906a6 0xc202cc7150d6a 0x133422a819706b2 0xc62ba8769080a) (w 0x224c0ec80270289 0x261c4df813915d6 0x254402289650032 0xc2030c00712ee)) (q (w 0x2cc165849d00b2 0x26840ec89b70c96 0xb6c45a81231836 0x1c4bb8019130e) (w 0x184029806912a2 0x48c60d89a10bb2 0x1da40138039116a 0x26dc4e68995137e))))) (q (q (q (q (w 0x2544575889303b2 0x1144b2813905b6 0x644c3800712ee 0x1c0218976804f) (w 0x644c387b3116a 0x10e09e80268073 0x10c02c81e50061 0x21c403a82cb093a)) (q (w 0x306c4d085d90c96 0x2bac44989cd132a 0x2594003897705b6 0x16c4de81170072) (w 0x9c4a889b7137e 0x224c0248019130e 0x1da401c896515d6 0x79402d89bd137e))) (q (q (w 0x644c3800712ee 0x261c3b28086804f 0xc601389bf0032 0x259400c8403130d) (w 0xe600389770062 0x10e1a988cb00ad 0x80c29f80f70bf1 0x306c4d08195132a)) (q (w 0x1c1409c80271356 0x259426b82db12a2 0xe400389770062 0x48c02188b4808b) (w 0x7640138045022e 0x259409c8aeb1126 0x261c00389770062 0x70a003c0390032)))) (q (q (q (w 0x16c3b489bd07e6 0x1c00c898703ca 0x15d2013c893137e 0x1da41f983170276) (w 0x9c0ec876103b2 0x644c3800707ce 0x7646824031937e 0x26fc0188765004e)) (q (w 0x1e00c8987000e 0x661748f0905d9 0x215a013c06f0999 0xec4cc4031838e) (w 0x303c174403992aa 0x38c2021c6ef0ba6 0x3c4b4404584de 0x6044d1400f800e))) (q (q (w 0x225400288868093 0x296c1468a6880a7 0x4fc08e81c50a32 0x94294802f0342) (w 0x1ec07782db0266 0x25e202bc0070932 0x144e0405980b6 0x31ca030c50d04ca)) (q (w 0x3144bd40638ed2 0x2694005896e80df 0x2704005897880f3 0x1984332874280f7) (w 0x229c00588b880fb 0x216005898a80ff 0x89414e408d92d6 0x23e0038e2b1b4a)))))) (q (q (q (q (q (w 0xfc2048c50f07e1 0x24e248855d1dba 0x25aa015c5890055 0x16c4c5405980b2) (w 0x16e03d80590016 0x2564cc800b12d9 0x25e4ba800b1375 0x250a04ec16112e1)) (q (w 0xd44b440a184b6 0xd600589551316 0x4c18f84390051 0xec465804f132e) (w 0x242af813912a6 0x2552014c1c9000e 0x2a64a180a38016 0x2be44b800b110d))) (q (q (w 0x35ba059c00912d1 0x74c1f940b58456 0x2cc4b5897b0ed2 0x5c201ac0a9006a) (w 0xd403f408b8116 0x7ec338805c806b 0xd3c73a8e890a92 0x7943b8801a80bb)) (q (w 0xba425f82ea8037 0x2ce16d81250153 0x1c624d807107f5 0x2de09787c70185) (w 0x125c05980bd0291 0x7a05ec0070c6a 0x29a2041c083174e 0x5a410f81fd1dd2)))) (q (q (q (w 0x2c28689b300fe 0x1c00589a5000e 0x340988136817f 0x320450e858c801b) (w 0x11423586a48187 0x45c5648081007a 0x75c4b9816b107e 0x2540578f0d168a)) (q (w 0xa2c0f5830703a2 0xb6c12e80c3002a 0x25a44d9898b00fe 0x20c00f80211806) (w 0x2fc3038ba7001a 0x2c1f3850d01de 0x5c4d24045800e 0x14344e089b300fe))) (q (q (w 0x11457280070016 0x2541c08272802f 0xab400a828b0446 0x5c50e824f00b6) (w 0x2c28680450b5e 0x269200bc3e7000e 0x1c00b86370016 0x10441d18094808b)) (q (w 0xf54006801f0106 0x18942868045174e 0x3600380170c86 0x43c0098d530135) (w 0x265a00bc4770512 0x5ca022c9a3180a 0x7c0ac81af06be 0x1bd43808e2517ae))))) (q (q (q (q (w 0x1ac32a80b70026 0x73409780070016 0x632035c00d0f8e 0x2cb410789090132) (w 0xe6c3a784dd0e0e 0x29bc2bd80130d26 0x734097833d02d6 0x20e387800d0f8e)) (q (w 0x1b41c6811509ed 0x26cc28680ef17c6 0x2c4b48f17043e 0x854060406d800e) (w 0xd3c1dc8107011e 0x29403d8d63016a 0x5478b806d0106 0x25401d806b12d2))) (q (q (w 0x26947158c0505b6 0xf9c28689b31316 0x2c00681cd0332 0x2d1404a406d800e) (w 0x51407880070a1a 0x5bc5198651039a 0xf545d3812f0a72 0x1b40068719016e)) (q (w 0xd464280ae80db 0x6641f3850d00b6 0x39940458007001a 0x734097806d0b5e) (w 0x1ac5a04035801a 0xf9c0038649002a 0x2dc0b78a3280d7 0x1c645d383d50a72)))) (q (q (q (w 0x34097862500d6 0xd0c026400d806a 0x4bc00689a31c56 0x3a440204035839a) (w 0x1c443b681cd0a0a 0x37c34780b88083 0x149457c804d0dfe 0x1042c4802b1cca)) (q (w 0xd43b6871110be 0x734097800d09c2 0xd1c0fe8a26806b 0xd403f825d02d2) (w 0x3c7158d39015e 0x26cc02d89a500f6 0x2c006850d01de 0x13201ac2db000e))) (q (q (w 0xd0c020c1cd001a 0x2c74715807f022e 0x29c4d989a502d2 0x1c005850d006a) (w 0x29c672805a806b 0x14340b481a5033e 0x1c00589551366 0x1fa026ce2b001a)) (q (w 0x45c1a1804d0082 0x26944dd8b1d1c56 0x1c005850d006a 0xac1ed818a806b) (w 0x143403d87110a0a 0x1384147801d000e 0xa0c512402b806a 0x1ccc39b867d0a76))))))))) (q (q (q (q (q (q (q (w 0x9840d1819b01b2 0x2540be8f0d168a 0x4441a383450d82 0x348c4f18ab30042) (w 0x255403f8e99022e 0x3428680ef1366 0x2c01580a7006a 0x138438c8cdf000e)) (q (w 0x143402d4021806a 0x1dc404b4041800e 0x2540098297055e 0x3a64691811104fe) (w 0xac04681e50426 0xd4003800b0a1a 0x3992010c02109c2 0x34007402b87b6))) (q (q (w 0x3e01080070016 0x15d401940418082 0x1c00589688067 0x26ec06480ae809b) (w 0x262c286804d190a 0x2c010800f0082 0x844b4405b800e 0x1fa035c0070016)) (q (w 0x16c03589b303a2 0x181c003800b0a1a 0x1a005c041006a 0x2ba007c00f010a) (w 0x3214007802b0066 0x2c02d86c3009a 0x1c28680210082 0x34051400b806a)))) (q (q (q (w 0x2e003800b0c9a 0x1c4538005116d 0x30140c2400d8016 0x2c00380450092) (w 0x12045608ab2801f 0xf847768b3900ca 0x643ee40218016 0x391c2558a691442)) (q (w 0x27941a585a3068e 0x1c005809d01de 0x1544bd401985b6 0x97400c89790057) (w 0xb6c27680070016 0xce407680488033 0x26e4014804f06ee 0x6400681cd1872))) (q (q (w 0x14c08789791382 0x2ea014c0070016 0x1ad41e88b4d00be 0x80c00987150c1a) (w 0xec1bd8477001e 0x1444547400f8abe 0x2d140f68231083a 0x128c777833f1442)) (q (w 0xf47158a7313c6 0x2c04e80ef05b2 0x14a401282db1786 0xfa019c0070932) (w 0x1242ec8df10e2a 0x2acc4cb822f0462 0x2cc7868a69017a 0x3c4a984990066))))) (q (q (q (q (w 0x13b402980290d86 0xd4c003800b12f2 0x3e00c800d1382 0x26e41bb80210091) (w 0x2c4bc80071872 0x128c25540219382 0x26c2014cf1b0642 0x38ac53986a5045e)) (q (w 0xce00384990a52 0x196c5da83810085 0x1b0c30383bd0c62 0x1bcc2218090806b) (w 0x5dc01a81e914ca 0x1de43bf883f0066 0x11140148a2b01e6 0x35c29485a10b3a))) (q (q (w 0x80438980210932 0xdec4cb837d03fa 0x2f0c00785f10536 0xb6c04e80ef12f2) (w 0x1c00c800d039a 0x14015400f8016 0x16003800b001e 0x1241808b150299)) (q (w 0x2c4f280470686 0x3e00381e50ed2 0xabc2be8d7f004d 0x280400d83531496) (w 0x1da401b800f001a 0x19c02c81e500c2 0x16003800b000a 0x1cdc51287f50bbd)))) (q (q (q (w 0x36077832301a2 0x8bc3fa83970499 0x2a45598081042e 0x15742a6800d14d2) (w 0x7ac24c80250ebe 0x25b401d85d91286 0x1c5416d825d09da 0x25c4053816900f2)) (q (w 0x36005800712f6 0x250a007c297000d 0x3401d85610ed6 0x2c037800f12da) (w 0xec138896c801b 0x414090400f8016 0x6616d831f14b6 0xb6c4f180510151))) (q (q (w 0xe9452781ca8043 0x8414e805d0756 0x1c4c25688650032 0x16644b880a709da) (w 0x1bc0078943114e 0x9e00380af0016 0x296c028879f024d 0x3c345a282a501a2)) (q (w 0x14a4017802712da 0x3c4a18499004a 0x7344bd806f06a6 0x3bc4b8800d114e) (w 0x1c05382db0016 0x28940dd8dea801b 0xc4476185b117fe 0x145c72386c10dd2)))))) (q (q (q (q (q (w 0x4cc1a38ab30b3e 0x2794091834b0b46 0x9600380a701de 0x13c58e831f0165) (w 0x228c4418949021e 0x13b4005803b032a 0x11dc00940278382 0x222c4a388cb0abe)) (q (w 0x9e01c80271156 0x228c456871518d1 0x134c00b40299172 0x2f2c4aa8897134a) (w 0x17ac15f85d30052 0x29cc0588ec3042e 0x296c5f381170442 0x2d14055831f01a2))) (q (q (w 0x9c1018c051e1a 0x29c16d80ef0382 0x5e276800d004a 0x1a0414c82670451) (w 0xcfc360883b14e6 0x3cc07c834f0956 0x35b42b083350536 0x3bc00a80170be2)) (q (w 0xb6c0068bc3014e 0x3b0c0388bfe802f 0x47411083110162 0x3bc19180d114b6) (w 0x1ca013c0a705b6 0xa742d0834f0aba 0x2cc01086b90b3e 0x9405380ef004e)))) (q (q (q (w 0x108c21e84248053 0x91403a81bf1322 0xcfc3b982990f5e 0x2ac6e08a730402) (w 0x2f0c07780290432 0x9a014c02505b6 0xb6c1018f0d0156 0x24c28985b6804f)) (q (w 0x20ec5598681087e 0x3e41a7833f0d82 0x1584195833501e6 0x5c01380291ada) (w 0xb6c5e180a701de 0x5e276800d004a 0x9e451803b1155 0x62014c03b10d1))) (q (q (w 0x220c4aa886106a6 0x8c76182d10052 0x474100831101e2 0x34452d8221022e) (w 0x1b0c05382db01de 0x1c00b8057004e 0x13b400680250382 0xd3c2ae86b28033)) (q (w 0xa7426f85a10e3e 0x52435c8b1d0b3e 0x3bc00c80b30042 0x9416d8bc3014e) (w 0x78200cc4ed001a 0x2ac122849f1b82 0x2f0c16185290432 0x46a010c00705b6))))) (q (q (q (q (w 0x128c5e6402381de 0x2d142b28189054a 0x8401180190406 0x2f0c012801700ae) (w 0x13b4006800705b6 0x31fc0ca899a802f 0x1f401d894b07ea 0x5c33186651366)) (q (w 0x221a006c00b001a 0x25b44ba81a71a0e 0x19c077803b001e 0x3e0058971001a) (w 0x89c19581df015d 0x250c4bd806f0ed2 0x340338007001e 0x6c00a400f8016))) (q (q (w 0x391c0568372802b 0xd1c1a587c90246 0x267a00bc0a713ca 0x21c58a89bb029a) (w 0x19c0f283e703ea 0x27941a18199001a 0x140078123163a 0x3403380150016)) (q (w 0x4a00ac00b000a 0x15c46be801988f6 0x280403187690afa 0x5400d88b31376) (w 0x2c002800d00ce 0x6e08782f0802b 0x6c04481911105 0xdc4a38949029a)))) (q (q (q (w 0x6e0f280390ed2 0x81c00b85a90059 0x2c7400d83e703ea 0x48c1a58343068e) (w 0x29c077819913ca 0x9c4361800f03ca 0x2c0068067002a 0x11ec6be4017800a)) (q (w 0x18c3b4803715d2 0x79401380391402 0xeac74a801e8037 0x12b40bf810b10ea) (w 0x225c2fb88b90e26 0x1604018401f9332 0x22ac43b8713095a 0xabc2be80188043))) (q (q (w 0x8450080631496 0x6c0f2801f0ed2 0x3bc3bc81648033 0x7c33c8590803f) (w 0xcfc3fd8b05076e 0x3c407980f9042a 0x646b6832b0536 0x13b407780170036)) (q (w 0xb6c0078bc303ca 0x34033801504e2 0x2922007c0050016 0x26cc5f58bd10ed2) (w 0x19c0f28015001e 0x16002800b001a 0x3600483e5056d 0x14007c00912f5))))))) (q (q (q (q (w 0x25a200ac0070016 0x1400480150002 0xec0c24001800e 0x190c326800b0142) (w 0x1627680070002 0x2c4a1803b12d9 0x1c00086430c9a 0x2c840ca8038802b)) (q (w 0x1934005803b16c6 0x5e00380010c86 0xd0c10b87670ce9 0x27942d184930a36) (w 0xe435480150246 0x2cdc5a0864d0c86 0x560038001002e 0x9c3b3810100ed))) (q (q (w 0x1c544908b37002a 0x2d0432686430072 0x560008007002e 0x27c01c87650649) (w 0x2d0448e84c1003a 0x189400b8b371242 0x4321864d000a 0x2c00a8067000e)) (q (w 0x1c005800d000b 0x247298000801b 0x3a00ac007000a 0x3e0058007000a) (w 0x6cc009847d0021 0xd0c11f80691612 0x45c539804b0872 0xf741c08c1705ce)))) (q (q (w 0x2f0c45c81c114b6 0x2f8c05a8d6305b6 0xfa478b82dd0ae6 0x2944d987d3190a) (w 0x189400a800f12d2 0x432186490c9a 0x1cbc00380050012 0x994033400d801a)) (w 0x14004800b001a 0x290c000400b800e 0x2c00380050012 0x6)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h20 h27 h44 h58 h59 h63 h64 h76 h92 h96 h108 h111 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u20 Z897 20),Z1848,Z2591⟩,⟨⟨Z180,Z3948,Z180,Z180⟩,(R u85 Z1103 85),(R u101 Z1997 101),Z2776⟩,⟨⟨(R Z480 u12 12),(R Z4041 u90 90),(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2164 u108 108),(R u121 Z2936 121)⟩,⟨⟨(R Z694 u142 142),Z4135,(R Z694 u142 142),(R Z694 u142 142)⟩,Z1712,Z2368,Z3326⟩⟩,⟨⟨⟨Z35,Z3752,Z35,Z35⟩,(R u20 Z946 20),(R u37 Z1879 37),Z2645⟩,⟨⟨Z331,Z3968,Z331,Z331⟩,(R u21 Z1142 21),Z2032,Z2812⟩,⟨⟨Z530,Z4086,Z530,Z530⟩,Z1506,(R (R Z2217 u108 108) u111 111),(R u57 Z3124 57)⟩,⟨⟨Z731,(R Z4151 u124 124),Z731,Z731⟩,Z1753,Z2387,Z3427⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3822,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R u20 Z1011 20) u28 28) u148 148),(R u37 Z1910 37),Z2661⟩,⟨⟨Z395,Z3990,Z395,Z395⟩,(R u20 Z1188 20),Z2054,Z2858⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4103,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R Z1551 u90 90),(R u101 Z2311 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z800 u12 12) u32 32),(R Z4167 u63 63),(R (R Z800 u12 12) u32 32),(R (R Z800 u12 12) u32 32)⟩,Z1775,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3495⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3906,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1065 85),(R u101 Z1941 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z429 u137 137),Z4006,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 (R u27 Z1248 27) 57),(R u121 Z2093 121),Z2909⟩,⟨⟨(R Z668 u69 69),Z4119,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u96 Z1642 96),Z2345,Z3293⟩,⟨(R u96 (R u76 Z820 76) 96),Z1813,Z2548,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,Z903,Z1857,Z2606⟩,⟨⟨(R Z270 u5 5),Z3952,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1108 85),Z2016,Z2791⟩,⟨⟨(R u76 Z489 76),(R Z4045 u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,(R u21 Z1456 21),Z2168,(R u121 Z2940 121)⟩,⟨⟨Z704,Z4139,Z704,Z704⟩,Z1726,Z2372,Z3352⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3757,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z983 u84 84) u91 91),(R u101 Z1890 101),Z2649⟩,⟨⟨Z343,Z3972,Z343,Z343⟩,(R u85 Z1156 85),Z2042,Z2837⟩,⟨⟨(R u76 Z539 76),Z4090,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1518,(R (R Z2221 u108 108) u111 111),(R u121 Z3138 121)⟩,⟨⟨Z755,Z4155,Z755,Z755⟩,Z1757,Z2400,Z3445⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,(R u21 Z1044 21),(R u37 Z1914 37),(R u20 Z2665 20)⟩,⟨⟨Z402,Z3994,Z402,Z402⟩,(R u20 Z1195 20),Z2058,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z624,Z4107,Z624,Z624⟩,(R (R Z1577 u32 32) u63 63),Z2329,Z3206⟩,⟨(R u96 Z806 96),Z1787,(R (R Z2483 u108 108) u111 111),Z3521⟩⟩,⟨⟨⟨Z141,Z3910,Z141,Z141⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z446 65),Z4010,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2106 121),(R u57 Z2924 57)⟩,⟨⟨Z672,(R Z4123 u63 63),Z672,Z672⟩,(R u96 (R u92 Z1650 92) 96),Z2349,(R u96 Z3300 96)⟩,⟨Z830,Z1819,(R (R Z2563 u58 58) u178 178),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z931 u84 84) u90 90),(R Z1868 u108 108),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z287,Z3957,Z287,Z287⟩,(R u85 Z1112 85),Z2022,Z2795⟩,⟨⟨(R u76 Z500 76),(R (R Z4049 u63 63) u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1470 u157 157),Z2185,(R u121 Z2978 121)⟩,⟨⟨Z719,Z4143,Z719,Z719⟩,Z1732,Z2376,Z3380⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u20 Z992 20),(R u101 Z1895 101),Z2653⟩,⟨⟨(R Z352 u69 69),Z3976,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1166 85),Z2046,Z2841⟩,⟨⟨(R u76 Z547 76),Z4095,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1524 u32 32),(R u37 Z2284 37),Z3166⟩,⟨⟨(R Z774 u111 111),Z4159,(R Z774 u111 111),(R Z774 u111 111)⟩,Z1762,Z2437,Z3470⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3871,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1050 21),(R u101 Z1933 101),Z2676⟩,⟨⟨Z406,Z3998,Z406,Z406⟩,(R u96 Z1217 96),Z2062,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z647,(R Z4111 u124 124),Z647,Z647⟩,(R u96 Z1588 96),Z2335,Z3210⟩,⟨(R u96 Z811 96),Z1797,(R Z2487 u108 108),Z3545⟩⟩,⟨⟨⟨Z154,(R Z3915 u124 124),Z154,Z154⟩,(R u21 Z1079 21),(R u37 Z1971 37),Z2753⟩,⟨⟨Z459,Z4014,Z459,Z459⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2124,(R u57 Z2928 57)⟩,⟨⟨Z681,Z4127,Z681,Z681⟩,(R u37 (R u1 Z1666 1) 37),Z2356,(R u96 Z3310 96)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1839 u44 44) u164 164),Z2577,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 (R u20 Z941 20) 27),(R u37 Z1874 37),Z2641⟩,⟨⟨Z293,Z3961,Z293,Z293⟩,(R u21 Z1131 21),Z2028,Z2802⟩,⟨⟨(R u27 Z524 27),Z4082,(R u27 Z524 27),(R u27 Z524 27)⟩,(R u85 Z1490 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨⟨Z724,(R Z4147 u63 63),Z724,Z724⟩,Z1749,Z2380,Z3415⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u20 Z1001 20),Z1905,(R u20 Z2657 20)⟩,⟨⟨(R Z375 u136 136),(R Z3980 u63 63),(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1170 85),Z2050,Z2852⟩,⟨⟨(R u76 Z592 76),Z4099,(R u76 Z592 76),(R u76 Z592 76)⟩,(R u96 Z1540 96),(R u37 Z2296 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z781,Z4163,Z781,Z781⟩,Z1771,(R (R Z2457 u44 44) u176 176),Z3488⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3899,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u101 Z1937 101),(R (R Z2697 u84 84) u124 124)⟩,⟨⟨(R u1 Z415 1),Z4002,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1231 u84 84),(R u57 Z2070 57),Z2895⟩,⟨⟨Z657,Z4115,Z657,Z657⟩,(R u96 (R u92 Z1633 92) 96),Z2341,(R Z3261 u111 111)⟩,⟨(R u76 Z816 76),Z1801,(R u121 Z2516 121),Z3598⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3941,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1083 21),(R u101 Z1985 101),Z2767⟩,⟨⟨Z476,(R Z4037 u90 90),Z476,Z476⟩,(R u27 Z1358 27),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2932 121)⟩,⟨⟨Z687,Z4131,Z687,Z687⟩,(R u101 (R u65 Z1692 65) 101),Z2362,Z3321⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1843 u44 44) u164 164),Z2586,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u20 Z898 20),Z1850,Z2592⟩,⟨⟨(R u76 Z182 76),Z3949,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1105 85),(R u101 Z2000 101),Z2777⟩,⟨⟨(R Z481 u12 12),(R Z4042 u90 90),(R Z481 u12 12),(R Z481 u12 12)⟩,Z1447,(R Z2165 u108 108),(R u121 Z2937 121)⟩,⟨⟨(R Z695 u142 142),Z4136,(R Z695 u142 142),(R Z695 u142 142)⟩,Z1723,Z2369,Z3327⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3754,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u27 Z953 27),(R u37 Z1885 37),Z2646⟩,⟨⟨Z334,Z3969,Z334,Z334⟩,(R u21 Z1143 21),Z2033,Z2813⟩,⟨⟨(R u27 Z531 27),Z4087,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1507,(R (R Z2218 u108 108) u111 111),(R Z3129 u63 63)⟩,⟨⟨Z734,Z4152,Z734,Z734⟩,Z1754,Z2389,Z3428⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R u20 Z1013 20) u28 28) u148 148),(R u37 Z1911 37),(R u20 Z2662 20)⟩,⟨⟨Z397,Z3991,Z397,Z397⟩,(R u20 Z1189 20),Z2055,Z2859⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4104,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1553,(R u101 Z2320 101),Z3198⟩,⟨(R (R Z802 u12 12) u32 32),Z1782,Z2475,Z3496⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3907,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),Z1957,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z434 65),Z4007,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 (R u27 Z1251 27) 57),(R u121 Z2096 121),Z2910⟩,⟨⟨(R Z669 u69 69),Z4120,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 (R u92 Z1643 92) 96),Z2346,(R u96 Z3294 96)⟩,⟨(R u76 Z821 76),Z1814,Z2551,Z3606⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z908,(R Z1865 u108 108),Z2607⟩,⟨⟨(R Z272 u5 5),Z3953,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1109 85),Z2017,Z2792⟩,⟨⟨Z492,(R Z4046 u90 90),Z492,Z492⟩,(R u21 Z1461 21),(R Z2169 u108 108),(R u121 Z2942 121)⟩,⟨⟨Z706,(R Z4140 u63 63),Z706,Z706⟩,Z1727,Z2373,Z3359⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z984 u84 84) u91 91),(R u101 Z1891 101),Z2650⟩,⟨⟨Z344,Z3973,Z344,Z344⟩,(R u85 Z1157 85),Z2043,Z2838⟩,⟨⟨(R u76 Z542 76),Z4091,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1519,(R Z2222 u111 111),(R u121 Z3143 121)⟩,⟨⟨Z771,(R Z4156 u124 124),Z771,Z771⟩,Z1758,(R Z2406 u63 63),Z3446⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1046 21),(R u37 Z1915 37),(R u20 Z2666 20)⟩,⟨⟨Z403,Z3995,Z403,Z403⟩,(R u20 Z1201 20),Z2059,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z640 u5 5),Z4108,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u96 Z1582 96),Z2330,Z3207⟩,⟨(R u76 Z808 76),Z1788,(R (R Z2484 u108 108) u111 111),Z3522⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3911,(R u20 Z147 20),(R u20 Z147 20)⟩,Z1076,(R u37 Z1961 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z449 65),(R Z4011 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2109 121),(R u57 Z2925 57)⟩,⟨⟨Z674,Z4124,Z674,Z674⟩,(R u96 (R u92 Z1651 92) 96),Z2351,Z3304⟩,⟨(R u21 (R u1 Z836 1) 21),Z1822,(R (R Z2565 u58 58) u178 178),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z932 u84 84),(R Z1869 u108 108),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z288,(R Z3958 u124 124),Z288,Z288⟩,Z1128,Z2023,Z2796⟩,⟨⟨Z503,Z4079,Z503,Z503⟩,(R u85 Z1475 85),Z2188,(R u121 Z2980 121)⟩,⟨⟨Z720,Z4144,Z720,Z720⟩,Z1734,Z2377,Z3384⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u20 Z993 20),(R u101 Z1898 101),(R u20 Z2654 20)⟩,⟨⟨Z353,Z3977,Z353,Z353⟩,(R u85 Z1167 85),Z2047,Z2842⟩,⟨⟨Z551,Z4096,Z551,Z551⟩,(R u96 Z1529 96),(R u37 Z2287 37),Z3167⟩,⟨⟨(R Z775 u111 111),(R Z4160 u63 63),(R Z775 u111 111),(R Z775 u111 111)⟩,Z1763,Z2439,Z3471⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3872,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1053 21),(R u101 Z1934 101),Z2679⟩,⟨⟨(R u1 Z408 1),Z3999,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1222 96),Z2063,Z2888⟩,⟨⟨Z648,Z4112,Z648,Z648⟩,(R u96 Z1589 96),Z2336,(R Z3258 u111 111)⟩,⟨(R u96 Z813 96),Z1798,Z2488,Z3547⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3916,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u21 Z1080 21),(R u37 Z1972 37),Z2764⟩,⟨⟨Z465,(R Z4015 u63 63),Z465,Z465⟩,(R u27 Z1352 27),Z2135,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z683,Z4128,Z683,Z683⟩,(R u37 (R u1 Z1672 1) 37),Z2358,Z3317⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1840 u44 44) u164 164),Z2579,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3742,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u20 Z943 20),(R u37 Z1875 37),Z2642⟩,⟨⟨(R Z296 u69 69),Z3962,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1133 21),Z2029,Z2803⟩,⟨⟨Z525,Z4083,Z525,Z525⟩,(R u85 Z1493 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3105⟩,⟨⟨Z727,Z4148,Z727,Z727⟩,Z1750,Z2381,Z3417⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u20 Z1002 20),(R u37 Z1906 37),Z2658⟩,⟨⟨(R Z376 u136 136),(R Z3983 u90 90),(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1171 85),Z2051,Z2853⟩,⟨⟨(R u76 Z593 76),Z4100,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u96 Z1541 96),(R Z2299 u173 173),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z786,(R Z4164 u63 63),Z786,Z786⟩,Z1772,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3489⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3901 u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1061 85),(R u101 Z1938 101),(R (R Z2698 u84 84) u124 124)⟩,⟨⟨(R u1 Z417 1),Z4003,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 (R u27 Z1239 27) 57),(R u57 Z2074 57),Z2906⟩,⟨⟨Z660,Z4116,Z660,Z660⟩,(R u96 (R u92 Z1637 92) 96),Z2342,(R Z3262 u111 111)⟩,⟨(R u96 Z817 96),Z1808,Z2537,Z3601⟩⟩,⟨⟨⟨Z174,Z3942,Z174,Z174⟩,(R u21 Z1084 21),(R u101 Z1987 101),Z2768⟩,⟨⟨Z477,(R Z4038 u90 90),Z477,Z477⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2933 121)⟩,⟨⟨Z688,(R Z4132 u63 63),Z688,Z688⟩,(R u101 (R u65 Z1698 65) 101),Z2365,Z3322⟩,⟨Z883,(R (R Z1844 u44 44) u164 164),Z2588,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u20 Z899 20),Z1851,Z2593⟩,⟨⟨(R u76 Z185 76),Z3950,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1106 85),(R Z2009 u111 111),Z2778⟩,⟨⟨(R Z483 u12 12),(R Z4043 u90 90),(R Z483 u12 12),(R Z483 u12 12)⟩,(R u21 Z1449 21),(R Z2166 u108 108),(R u121 Z2938 121)⟩,⟨⟨(R Z696 u142 142),Z4137,(R Z696 u142 142),(R Z696 u142 142)⟩,Z1724,Z2370,Z3328⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3755,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u27 Z954 27),(R u37 (R Z1888 u5 5) 37),Z2647⟩,⟨⟨Z335,Z3970,Z335,Z335⟩,(R u21 Z1144 21),Z2034,(R Z2830 u63 63)⟩,⟨⟨(R u27 Z532 27),Z4088,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1510,(R (R Z2219 u108 108) u111 111),(R u121 Z3132 121)⟩,⟨⟨Z743,(R Z4153 u63 63),Z743,Z743⟩,Z1755,Z2391,Z3430⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R u20 Z1014 20) u28 28) u148 148),(R u37 Z1912 37),(R u20 Z2663 20)⟩,⟨⟨Z400,Z3992,Z400,Z400⟩,Z1192,Z2056,Z2863⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4105,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R u27 Z1565 27),(R u101 Z2322 101),Z3204⟩,⟨(R u76 Z804 76),Z1784,Z2476,Z3517⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3908,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1069 85),Z1958,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z437 65),Z4008,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1282 u90 90) u91 91),(R u121 Z2100 121),Z2911⟩,⟨⟨(R Z670 u69 69),(R Z4121 u124 124),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 (R u92 Z1644 92) 96),Z2347,Z3298⟩,⟨(R u96 (R u76 Z822 76) 96),Z1817,Z2560,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,Z928,(R Z1866 u108 108),Z2613⟩,⟨⟨Z284,Z3954,Z284,Z284⟩,(R u85 Z1110 85),Z2019,Z2793⟩,⟨⟨(R u76 Z496 76),(R (R Z4047 u90 90) u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,(R u21 Z1462 21),Z2170,(R u121 Z2945 121)⟩,⟨⟨Z715,Z4141,Z715,Z715⟩,Z1728,Z2374,Z3372⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z986 u84 84) u91 91),(R u101 Z1892 101),(R u20 Z2651 20)⟩,⟨⟨Z346,Z3974,Z346,Z346⟩,(R u85 Z1158 85),Z2044,Z2839⟩,⟨⟨(R u76 Z543 76),Z4092,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1520,Z2276,(R u121 Z3144 121)⟩,⟨⟨(R Z772 u111 111),(R Z4157 u124 124),(R Z772 u111 111),(R Z772 u111 111)⟩,Z1760,(R Z2408 u63 63),Z3449⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1048 21),(R Z1931 u166 166),(R u20 Z2667 20)⟩,⟨⟨Z404,Z3996,Z404,Z404⟩,(R Z1206 u32 32),Z2060,(R Z2882 u184 184)⟩,⟨⟨(R Z644 u5 5),Z4109,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u96 Z1583 96),Z2332,Z3208⟩,⟨(R u96 (R u76 Z809 76) 96),Z1791,(R Z2485 u111 111),Z3524⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3913,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u21 Z1077 21),(R u37 Z1969 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z450 65),(R Z4012 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2117,(R u57 Z2926 57)⟩,⟨⟨Z677,Z4125,Z677,Z677⟩,(R u96 Z1656 96),Z2353,(R u96 Z3305 96)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1825,(R (R Z2566 u58 58) u178 178),Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z933 u84 84) u90 90),(R Z1870 u108 108),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z289,Z3959,Z289,Z289⟩,Z1129,Z2025,Z2797⟩,⟨⟨(R Z510 u90 90),Z4080,(R Z510 u90 90),(R Z510 u90 90)⟩,(R u85 Z1481 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3036 121)⟩,⟨⟨Z721,(R Z4145 u124 124),Z721,Z721⟩,Z1735,Z2378,Z3385⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u20 Z995 20),(R u101 Z1901 101),Z2655⟩,⟨⟨Z370,(R Z3978 u124 124),Z370,Z370⟩,(R u85 Z1168 85),Z2048,Z2849⟩,⟨⟨Z556,(R Z4097 u124 124),Z556,Z556⟩,(R u96 Z1530 96),(R u37 Z2290 37),Z3168⟩,⟨⟨(R Z776 u111 111),(R Z4161 u63 63),(R Z776 u111 111),(R Z776 u111 111)⟩,Z1765,Z2444,Z3472⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3896,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1057 21),(R u101 Z1935 101),Z2685⟩,⟨⟨(R u1 Z411 1),Z4000,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u96 Z1223 96),Z2064,Z2889⟩,⟨⟨Z651,(R Z4113 u63 63),Z651,Z651⟩,Z1595,Z2339,Z3259⟩,⟨(R u76 Z814 76),Z1799,(R u57 Z2490 57),Z3548⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z3917 u63 63),(R u20 Z160 20),(R u20 Z160 20)⟩,(R u21 Z1081 21),(R u37 Z1973 37),Z2765⟩,⟨⟨Z466,(R Z4016 u63 63),Z466,Z466⟩,(R u27 Z1353 27),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2930 121)⟩,⟨⟨Z684,Z4129,Z684,Z684⟩,(R u37 (R u1 Z1677 1) 37),Z2359,Z3318⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1841 u164 164),Z2580,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3746,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 (R u20 Z944 20) 27),(R u37 Z1876 37),Z2643⟩,⟨⟨(R Z298 u69 69),(R Z3964 u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1140 21),Z2030,Z2804⟩,⟨⟨(R u27 Z528 27),Z4084,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1496,Z2211,(R u57 Z3111 57)⟩,⟨⟨Z729,Z4149,Z729,Z729⟩,Z1751,Z2383,Z3424⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u20 Z1005 20),(R u37 Z1907 37),Z2659⟩,⟨⟨(R Z377 u136 136),(R Z3984 u90 90),(R Z377 u136 136),(R Z377 u136 136)⟩,Z1180,Z2052,Z2855⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4101 u63 63),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,(R u96 Z1542 96),(R u101 Z2307 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨Z792,(R Z4165 u124 124),Z792,Z792⟩,Z1773,(R (R Z2459 u64 64) u176 176),Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3904,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1062 85),(R u101 Z1939 101),(R (R Z2699 u84 84) u124 124)⟩,⟨⟨(R u1 Z420 1),Z4004,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1242 57),(R u57 Z2076 57),Z2907⟩,⟨⟨(R Z665 u69 69),Z4117,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u96 (R u92 Z1638 92) 96),Z2343,(R Z3263 u111 111)⟩,⟨Z818,Z1809,Z2541,Z3602⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z3944 u90 90),(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 Z1085 21),(R u101 Z1988 101),Z2770⟩,⟨⟨Z478,(R Z4039 u90 90),Z478,Z478⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2150,(R u121 Z2934 121)⟩,⟨⟨Z689,Z4133,Z689,Z689⟩,(R u101 (R u65 Z1703 65) 101),Z2366,Z3323⟩,⟨(R u20 Z894 20),Z1845,Z2589,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,Z901,Z1854,Z2594⟩,⟨⟨(R Z190 u84 84),Z3951,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u85 Z1107 85),Z2011,Z2790⟩,⟨⟨(R u76 Z486 76),(R Z4044 u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,(R u21 Z1452 21),(R Z2167 u108 108),(R u121 Z2939 121)⟩,⟨⟨(R Z697 u142 142),(R Z4138 u124 124),(R Z697 u142 142),(R Z697 u142 142)⟩,Z1725,Z2371,Z3351⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z956 27),(R u101 Z1889 101),Z2648⟩,⟨⟨Z336,Z3971,Z336,Z336⟩,(R Z1154 u151 151),Z2035,(R Z2832 u63 63)⟩,⟨⟨(R Z534 u12 12),Z4089,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1517,(R Z2220 u108 108),(R u121 Z3137 121)⟩,⟨⟨Z744,Z4154,Z744,Z744⟩,Z1756,Z2395,Z3441⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,(R (R (R u20 Z1015 20) u28 28) u148 148),(R u37 Z1913 37),Z2664⟩,⟨⟨Z401,Z3993,Z401,Z401⟩,(R u20 Z1194 20),Z2057,Z2875⟩,⟨⟨Z618,Z4106,Z618,Z618⟩,(R u27 Z1570 27),(R Z2325 u111 111),Z3205⟩,⟨Z805,Z1785,(R (R Z2482 u108 108) u111 111),Z3519⟩⟩,⟨⟨⟨Z139,Z3909,Z139,Z139⟩,(R u85 Z1073 85),(R u37 Z1959 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z443 65),Z4009,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1305,(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨⟨Z671,Z4122,Z671,Z671⟩,(R u96 (R u92 Z1645 92) 96),Z2348,(R u96 Z3299 96)⟩,⟨(R u96 Z823 96),Z1818,(R (R Z2562 u58 58) u178 178),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z930 u84 84) u90 90),Z1867,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z285,Z3955,Z285,Z285⟩,(R u85 Z1111 85),Z2020,Z2794⟩,⟨⟨(R u76 Z498 76),(R Z4048 u90 90),(R u76 Z498 76),(R u76 Z498 76)⟩,(R u21 Z1467 21),Z2181,(R u121 Z2977 121)⟩,⟨⟨Z718,Z4142,Z718,Z718⟩,Z1729,Z2375,Z3375⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u20 Z990 20),(R u101 Z1894 101),Z2652⟩,⟨⟨(R Z349 u69 69),Z3975,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1159 85),Z2045,Z2840⟩,⟨⟨(R u76 Z545 76),Z4093,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1521 u32 32),(R u37 Z2278 37),Z3158⟩,⟨⟨(R Z773 u111 111),Z4158,(R Z773 u111 111),(R Z773 u111 111)⟩,Z1761,Z2435,Z3469⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3870,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1049 21),(R u101 Z1932 101),Z2674⟩,⟨⟨Z405,Z3997,Z405,Z405⟩,(R u96 Z1216 96),Z2061,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z645,Z4110,Z645,Z645⟩,(R u96 Z1587 96),Z2333,Z3209⟩,⟨(R u76 Z810 76),Z1796,(R (R Z2486 u108 108) u111 111),Z3525⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3914,(R u20 Z153 20),(R u20 Z153 20)⟩,(R u21 Z1078 21),(R u37 Z1970 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z455,Z4013,Z455,Z455⟩,(R (R Z1313 u58 58) u154 154),Z2122,(R u57 Z2927 57)⟩,⟨⟨Z678,Z4126,Z678,Z678⟩,Z1659,Z2354,(R u96 Z3306 96)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1831,(R (R Z2567 u58 58) u178 178),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3694,(R u65 Z26 65),(R u65 Z26 65)⟩,Z936,(R u37 Z1873 37),Z2626⟩,⟨⟨Z291,(R Z3960 u63 63),Z291,Z291⟩,(R u21 Z1130 21),Z2026,Z2799⟩,⟨⟨Z512,Z4081,Z512,Z512⟩,(R u85 Z1487 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3037 121)⟩,⟨⟨Z723,Z4146,Z723,Z723⟩,Z1737,Z2379,Z3412⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3814,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u20 Z996 20),(R u101 (R Z1904 u69 69) 101),(R u20 Z2656 20)⟩,⟨⟨(R Z374 u136 136),Z3979,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u85 Z1169 85),Z2049,Z2850⟩,⟨⟨(R Z564 u91 91),(R Z4098 u124 124),(R Z564 u91 91),(R Z564 u91 91)⟩,Z1536,(R u37 Z2291 37),Z3178⟩,⟨⟨Z777,(R Z4162 u124 124),Z777,Z777⟩,Z1770,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3473⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3897,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),(R (R Z2695 u84 84) u124 124)⟩,⟨⟨(R u1 Z414 1),Z4001,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u96 Z1228 96),(R u57 Z2067 57),Z2892⟩,⟨⟨Z654,Z4114,Z654,Z654⟩,Z1599,Z2340,(R Z3260 u111 111)⟩,⟨(R u96 (R u76 Z815 76) 96),Z1800,Z2511,Z3551⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3940,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1082 21),(R Z1983 u167 167),Z2766⟩,⟨⟨Z469,(R Z4036 u90 90),Z469,Z469⟩,(R u27 Z1355 27),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2931 121)⟩,⟨⟨Z685,(R Z4130 u124 124),Z685,Z685⟩,(R u37 (R u1 Z1678 1) 37),Z2361,Z3319⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1842 u44 44) u164 164),Z2583,Z3637⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3749,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u27 (R u20 Z945 20) 27),(R u37 Z1878 37),Z2644⟩,⟨⟨(R Z326 u5 5),Z3967,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1141 21),Z2031,Z2806⟩,⟨⟨(R u27 Z529 27),Z4085,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1500,Z2216,(R u57 Z3112 57)⟩,⟨⟨Z730,Z4150,Z730,Z730⟩,Z1752,Z2386,Z3425⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R u20 Z1010 20) u28 28) u148 148),(R u37 Z1908 37),(R u20 Z2660 20)⟩,⟨⟨Z386,Z3989,Z386,Z386⟩,Z1182,Z2053,Z2856⟩,⟨⟨(R u76 Z596 76),(R Z4102 u63 63),(R u76 Z596 76),(R u76 Z596 76)⟩,Z1546,(R u101 Z2310 101),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R (R Z798 u12 12) u32 32),(R (R Z4166 u63 63) u124 124),(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,Z1774,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3493⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3905,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1064 85),(R u101 Z1940 101),Z2700⟩,⟨⟨(R u1 Z421 1),Z4005,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u57 Z1245 57),(R u57 Z2080 57),Z2908⟩,⟨⟨(R Z666 u69 69),Z4118,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u96 (R u92 Z1639 92) 96),Z2344,Z3292⟩,⟨(R u96 Z819 96),Z1811,Z2547,Z3603⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3947,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1086 21),(R u101 Z1996 101),Z2771⟩,⟨⟨Z479,(R Z4040 u90 90),Z479,Z479⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2161,(R u121 Z2935 121)⟩,⟨⟨Z690,Z4134,Z690,Z690⟩,(R u101 (R u65 Z1704 65) 101),Z2367,Z3325⟩,⟨(R u20 Z896 20),Z1847,Z2590,Z3644⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
