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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001475) (lf 57349) (lf 57349)) (lf 1925307) (lf 62128917192721) (lf 9445818464106941382832)) (node (node (lf 13490004101) (lf 17047519332) (lf 13490004101) (lf 13490004101)) (lf 4228276247) (lf 14832853147) (lf 17249050865)) (node (lf 2080563219) (lf 55530505183301) (lf 6510313504) (lf 3195211)) (node (lf 10805813393) (lf 1044945627757707400) (lf 1925227) (lf 10940039198))) (node (node (node (lf 1409359877) (lf 16912449603) (lf 1409359877) (lf 1409359877)) (lf 12684992653) (lf 132505178546321) (lf 2023635)) (node (node (lf 96217938927759) (lf 138554572243056) (lf 96217938927759) (lf 96217938927759)) (lf 9224227824150620029082) (lf 68725718556749) (lf 3244301)) (node (lf 87970997764232) (lf 117111747289221) (lf 486445941139210276) (lf 3342701)) (node (lf 1859747) (lf 1925339) (lf 68726792429613) (lf 426019))) (node (node (node (lf 13221798021) (lf 123159530176596) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 14430134419) (lf 13946297033705294348346)) (node (lf 7674638256168252833928) (lf 139100905906333) (lf 139103053717709) (lf 3309861)) (node (lf 51131384602653) (lf 98530627489893313900199942) (lf 8781695141208057757862) (lf 9664225296)) (node (lf 6912532487) (lf 15906480325) (lf 1957999) (lf 15435874339))) (node (node (node (lf 13355901063) (lf 138552827412566) (lf 13355901063) (lf 13355901063)) (lf 16174686381) (lf 1098999269653250196) (lf 139104127525053)) (node (lf 46732801122323) (lf 1548449) (lf 17114554583) (lf 3211583)) (node (lf 10805829787) (lf 40136939708425) (lf 7584161893) (lf 10469408796)) (node (lf 57177826181128) (lf 13893165199) (lf 9372026984762365821102) (lf 13422362676)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301640259) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 132505178595529) (lf 1007667)) (node (node (lf 86321394720901) (lf 15436021862) (lf 86321394720901) (lf 86321394720901)) (lf 4161159190) (lf 1810525) (lf 3187075)) (node (lf 5838659591) (lf 55531042086981) (lf 1859683) (lf 3342667)) (node (lf 15100813469) (lf 647235) (lf 1007723) (lf 109961766567966))) (node (node (node (lf 2483200005) (lf 116561655005256) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 8855446076609906933904) (lf 1859763)) (node (node (lf 927837191354318991) (lf 17047715964) (lf 927837191354318991) (lf 927837191354318991)) (lf 68723570860061) (lf 123709890978005) (lf 3277077)) (node (lf 120407194837147) (lf 8412670170696942895236) (lf 9003056068993060733092) (lf 3285391)) (node (lf 3557072901) (lf 6241787981) (lf 139104396091621) (lf 1335363))) (node (node (node (lf 2617319431) (lf 15772319828) (lf 2617319431) (lf 2617319431)) (lf 8781505959783715618958) (lf 51132995510293) (lf 17114816731)) (node (lf 5570207763) (lf 4228243487) (lf 9298167940976811344076) (lf 3244331)) (node (lf 121506572181645) (lf 127007486189767) (lf 1908841) (lf 117657408552976)) (node (lf 95668720124038) (lf 15906480269) (lf 13503516619794991923246) (lf 1335403))) (node (node (node (lf 1140924423) (lf 15033262176) (lf 1140924423) (lf 1140924423)) (lf 3557187603) (lf 5839142934) (lf 9445872513899808129212)) (node (lf 46732801122309) (lf 1153025970829394080) (lf 14430101663) (lf 3350935)) (node (lf 53328528793629) (lf 3837283095438648967176) (lf 66528037642313) (lf 116558702215196)) (node (lf 385059) (lf 1712209) (lf 62129722499121) (lf 15301640244)))) (node (node (node (node (lf 1597573) (lf 876611) (lf 1597573) (lf 1597573)) (lf 4094009357) (lf 132505178595473) (lf 67076786634802)) (node (node (lf 112710479093893) (lf 16108052592) (lf 112710479093893) (lf 112710479093893)) (lf 4228358203) (lf 68725718605909) (lf 3260675)) (node (lf 10671546503) (lf 97926681115943859833552900) (lf 1876069) (lf 3195235)) (node (lf 1335331) (lf 1695949) (lf 2056427) (lf 125354929586206))) (node (node (node (lf 10000343173) (lf 126457259802696) (lf 10000343173) (lf 10000343173)) (lf 3154436111) (lf 6107603027) (lf 16443547861)) (node (lf 2951695233922430500872) (lf 11658617006051033448476) (lf 121510733455517) (lf 3293463)) (node (lf 981886983952621714) (lf 56630151028807) (lf 61029808365639) (lf 3187075)) (node (lf 55528894275589) (lf 5167947789) (lf 139104396091565) (lf 14227767331))) (node (node (node (lf 4765048839) (lf 17047388244) (lf 4765048839) (lf 4765048839)) (lf 62125695688721) (lf 50583239688212) (lf 68727731888189)) (node (lf 12013707411) (lf 12819226783) (lf 17114603739) (lf 3178801)) (node (lf 8117414157133615939724) (lf 127007083520135) (lf 7047274597) (lf 15771762704)) (node (lf 7046750245) (lf 7449747535) (lf 140203907735759) (lf 983075))) (node (node (node (lf 4899020805) (lf 138553498501216) (lf 4899020805) (lf 4899020805)) (lf 102266595197074) (lf 118211661586583) (lf 9445881521099734106302)) (node (lf 14295408787) (lf 680003) (lf 1008926177661403294) (lf 3260741)) (node (lf 1297089471455674396) (lf 114912455614661) (lf 132506789404901) (lf 126454307012636)) (node (lf 1433773) (lf 53331750412305) (lf 508966138500743216) (lf 16107044916)))) (node (node (node (node (lf 1335443) (lf 16107044931) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 132506252353741) (lf 2007251)) (node (node (lf 9961593105864873598982) (lf 16913358972) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4501284810151336230938) (lf 53332555767837) (lf 3350935)) (node (lf 1237141) (lf 125908377215173) (lf 59930162274341) (lf 3178861)) (node (lf 811043) (lf 1695939) (lf 62129722662957) (lf 131951999451166))) (node (node (node (lf 11074117765) (lf 13422755912) (lf 11074117765) (lf 11074117765)) (lf 4058562945784431820814) (lf 14430150867) (lf 2056315)) (node (lf 7674566190327676371080) (lf 139100906021021) (lf 123709890928797) (lf 3244321)) (node (lf 33537051025429) (lf 56629748359175) (lf 468430992672604198) (lf 85771570872336)) (node (lf 385063) (lf 14832771277) (lf 139104127393965) (lf 15033172003))) (node (node (node (lf 13355786375) (lf 14362173526) (lf 13355786375) (lf 13355786375)) (lf 11216124826914795126800) (lf 990909030104334484) (lf 68727664771132)) (node (lf 14161240211) (lf 1564849) (lf 15101255839) (lf 3244349)) (node (lf 34636831121435) (lf 8486430125394151096454) (lf 8121032807) (lf 17046831120)) (node (lf 7046832165) (lf 14027448519) (lf 140203773452463) (lf 2080803))) (node (node (node (lf 110510650499207) (lf 15772450916) (lf 110510650499207) (lf 110510650499207)) (lf 29140413874196) (lf 8255152219) (lf 141304358904033)) (node (lf 14295408773) (lf 1728707) (lf 1144034166482518174) (lf 3227975)) (node (lf 10805829777) (lf 128106595147913) (lf 131957033582820) (lf 10469965852)) (node (lf 1433763) (lf 53331750395921) (lf 9445818464107210014928) (lf 13422362691))))) (node (node (node (node (node (lf 155653) (lf 14362894422) (lf 155653) (lf 155653)) (lf 1053944579064430754) (lf 101553901350691461298487368) (lf 9445818463007429755056)) (node (node (lf 13490069641) (lf 15435915366) (lf 13490069641) (lf 13490069641)) (lf 3422871575) (lf 1794259) (lf 17249050849)) (node (lf 5838659603) (lf 55531042054213) (lf 6510215200) (lf 3244363)) (node (lf 1319069) (lf 1044949476249747592) (lf 893035) (lf 10603626526))) (node (node (node (lf 2483101701) (lf 16913031292) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 8855446076609906966728) (lf 2056419)) (node (node (lf 113810124972175) (lf 17047617648) (lf 113810124972175) (lf 113810124972175)) (lf 1548349) (lf 68725718556701) (lf 3244303)) (node (lf 10404369013426501148690) (lf 125908377182341) (lf 9003074085041039229124) (lf 3211631)) (node (lf 1351717) (lf 1053962173398220994) (lf 110016382146554406048989228) (lf 1335348))) (node (node (node (lf 7231862348606289805445) (lf 125358553464916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745419407) (lf 1744981) (lf 17114833147)) (node (lf 1204243) (lf 1135011022429847708) (lf 121510330736797) (lf 3326245)) (node (lf 51131384569877) (lf 98531217785703672605851654) (lf 9076843046387410583718) (lf 13087408144)) (node (lf 3154436103) (lf 13758931085) (lf 62129856897103) (lf 15436374118))) (node (node (node (lf 13356032135) (lf 17047404630) (lf 13356032135) (lf 13356032135)) (lf 16174686353) (lf 1761367) (lf 9445872513900345131228)) (node (lf 29139004465157) (lf 2105533) (lf 14698602655) (lf 3244351)) (node (lf 10671579279) (lf 44535120453641) (lf 66527500738633) (lf 10469531676)) (node (lf 57177826164744) (lf 1958095) (lf 9372022478413690945710) (lf 14227767348)))) (node (node (node (node (lf 1106053) (lf 15302418532) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 114912858284177) (lf 811091)) (node (node (lf 112709673787525) (lf 138553901154406) (lf 112709673787525) (lf 112709673787525)) (lf 3355754518) (lf 53332555817045) (lf 3195139)) (node (lf 10256777031044682629126) (lf 55531042021381) (lf 6913040483) (lf 3342673)) (node (lf 1319057) (lf 745551) (lf 1941739) (lf 116558836432926))) (node (node (node (lf 4630683653) (lf 117661166649416) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 8855446076609772716176) (lf 9224480056518695862450)) (node (lf 927837191354310790) (lf 33538661785629) (lf 139103322218715) (lf 3211543)) (node (lf 102814874558611) (lf 8412670172895966150788) (lf 9003074083391570215076) (lf 3309935)) (node (lf 6778429477) (lf 7315529805) (lf 132507057823949) (lf 1597603))) (node (node (node (lf 4764803079) (lf 131955623329876) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 50583239802948) (lf 17114816699)) (node (lf 3422740499) (lf 1432179320012783646) (lf 8265136760400524181660) (lf 3260715)) (node (lf 6936696433977169445004) (lf 113812943986823) (lf 62129454243941) (lf 123154966773776)) (node (lf 126455515504802) (lf 8707854109071898083468) (lf 140203907735783) (lf 1925283))) (node (node (node (lf 4899020807) (lf 15772418144) (lf 4899020807) (lf 4899020807)) (lf 483379) (lf 47834259308566) (lf 9335178535360133824700)) (node (lf 10182836931262867980292) (lf 1597507) (lf 17114521759) (lf 3178821)) (node (lf 53328528793617) (lf 468414498119122952) (lf 8121098345) (lf 117658213859356)) (node (lf 483375) (lf 53331750412361) (lf 508967238281003088) (lf 15435874356)))) (node (node (node (node (lf 1204359) (lf 1925187) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 123709085556937) (lf 2023669)) (node (node (lf 112711552966797) (lf 983147) (lf 112711552966797) (lf 112711552966797)) (lf 4094124083) (lf 68725718605853) (lf 3293443)) (node (lf 14429708439) (lf 117111747322053) (lf 59930162520133) (lf 3228003)) (node (lf 303139) (lf 1679555) (lf 1941613) (lf 126454441230366))) (node (node (node (lf 11074084997) (lf 13422649416) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 5704933395) (lf 17114783975)) (node (lf 2951695242168969052172) (lf 11658900734477227884572) (lf 139103053766813) (lf 3326235)) (node (lf 1286173) (lf 43435608825863) (lf 61029808136231) (lf 3219847)) (node (lf 88255274414894044026257412) (lf 7315628109) (lf 132507057627309) (lf 14228414548))) (node (node (node (lf 9597689991) (lf 123159664394326) (lf 9597689991) (lf 9597689991)) (lf 3288702993) (lf 121510330785941) (lf 68726792364093)) (node (lf 10403111059) (lf 17114325167) (lf 15101288607) (lf 3244337)) (node (lf 8117414155484147122316) (lf 127008023109831) (lf 66528037642343) (lf 131951059927056)) (node (lf 3288653833) (lf 7449731143) (lf 140203907735727) (lf 1335416))) (node (node (node (lf 4899086345) (lf 17047486560) (lf 4899086345) (lf 4899086345)) (lf 33538661720085) (lf 14430036119) (lf 141304359002353)) (node (lf 117108525670547) (lf 811075) (lf 1144037465285902494) (lf 3293509)) (node (lf 10805829789) (lf 128106595147973) (lf 128108608659657) (lf 10469859356)) (node (lf 1417379) (lf 53331750395977) (lf 132507192107217) (lf 983092)))) (node (node (node (node (lf 1597587) (lf 16107724912) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 123709085556881) (lf 2007219)) (node (node (lf 87420906365063) (lf 2080875) (lf 87420906365063) (lf 87420906365063)) (lf 12685107379) (lf 68725987057741) (lf 3178761)) (node (lf 1237129) (lf 117111478853765) (lf 486445941139456068) (lf 3244397)) (node (lf 1351843) (lf 1794255) (lf 68727060930637) (lf 10604183582))) (node (node (node (lf 13221601413) (lf 138551887888456) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 14698586323) (lf 8389615707)) (node (lf 7674638247921714299016) (lf 12684992669) (lf 139103322218701) (lf 3277089)) (node (lf 51129237069845) (lf 56630687948871) (lf 495453140528185382) (lf 86871082516496)) (node (lf 6912598055) (lf 15906513101) (lf 8855504637150434525356) (lf 15033720928))) (node (node (node (lf 11208351879) (lf 15772336214) (lf 11208351879) (lf 11208351879)) (lf 11879702673) (lf 1098999269653364884) (lf 68726725247036)) (node (lf 7748434236364146507923) (lf 1564833) (lf 17114603727) (lf 3277117)) (node (lf 18144022421519) (lf 8486466157489704943750) (lf 7047274569) (lf 86871887822876)) (node (lf 26390829498376) (lf 1712335) (lf 131407143362735) (lf 2080931))) (node (node (node (lf 13490004103) (lf 131956697071716) (lf 13490004103) (lf 13490004103)) (lf 270245118056103956) (lf 549489738181656602) (lf 17249067249)) (node (lf 117108525670533) (lf 1859779) (lf 1843297) (lf 3293511)) (node (lf 1319071) (lf 114912455598217) (lf 128108541542600) (lf 138548935098396)) (node (lf 1532079) (lf 62128917192777) (lf 9445818464107210014896) (lf 13423370312))))) (node (node (node (node (node (lf 286725) (lf 15033172035) (lf 286725) (lf 286725)) (lf 1417261) (lf 101553310987325458780586000) (lf 1007715)) (node (node (lf 900799099506311300) (lf 15772467302) (lf 900799099506311300) (lf 900799099506311300)) (lf 4228177943) (lf 2056411) (lf 17248952545)) (node (lf 2080563207) (lf 46734143692805) (lf 53332488618016) (lf 3260747)) (node (lf 10805813393) (lf 1044949476249731208) (lf 909419) (lf 10603749406))) (node (node (node (lf 4630585349) (lf 2080835) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 8855378520966094717072) (lf 2056403)) (node (node (lf 113811198713999) (lf 16912449656) (lf 113811198713999) (lf 113811198713999)) (lf 33539064504349) (lf 68725718491165) (lf 3178773)) (node (lf 87421711769747) (lf 7822338331541218279556) (lf 9003074085041039229092) (lf 3244399)) (node (lf 3557138469) (lf 1679437) (lf 110016824881924623630434348) (lf 548899))) (node (node (node (lf 1105927) (lf 126458065109076) (lf 1105927) (lf 1105927)) (lf 16040452263) (lf 51132995625029) (lf 16980599003)) (node (lf 1543675923) (lf 1564735) (lf 139103053717661) (lf 3162411)) (node (lf 3394471141484863324172) (lf 98531217821735768159698950) (lf 9076870068535266164902) (lf 109960827043856)) (node (lf 6912598055) (lf 15906611405) (lf 62129856897071) (lf 876579))) (node (node (node (lf 7305658333200028598407) (lf 125359358771296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 434227) (lf 47834326425623) (lf 9445872513900345131196)) (node (lf 46731190509573) (lf 2105521) (lf 17114554527) (lf 3277119)) (node (lf 7010483411371519295630) (lf 44535120437257) (lf 8121032805) (lf 13087506460)) (node (lf 385069) (lf 1695887) (lf 1974385) (lf 14362001460)))) (node (node (node (node (lf 1204357) (lf 15435874371) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 132506252353743) (lf 811059)) (node (node (lf 95118293082253) (lf 17047535718) (lf 95118293082253) (lf 95118293082253)) (lf 4161060886) (lf 68725987057755) (lf 3227907)) (node (lf 10671546515) (lf 97926090784102505085681668) (lf 106993846205060452603936802) (lf 3342685)) (node (lf 1843361) (lf 876635) (lf 1958123) (lf 117658348077086))) (node (node (node (lf 4630814725) (lf 123158724870216) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 1728595) (lf 16980549861)) (node (lf 1187857) (lf 68723570810925) (lf 123709890977949) (lf 3227927)) (node (lf 981871590655615122) (lf 1630279) (lf 9003074085041038983332) (lf 3342703)) (node (lf 6778298373) (lf 6241755205) (lf 132507057823917) (lf 13422362659))) (node (node (node (lf 2617434119) (lf 14228062292) (lf 2617434119) (lf 2617434119)) (lf 3288719377) (lf 50583239802900) (lf 2072701)) (node (lf 10134659219) (lf 12819325087) (lf 9298167940976811278492) (lf 3309867)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 66527500755045) (lf 125353990062096)) (node (lf 3288653861) (lf 1695823) (lf 132507192058063) (lf 16107044899))) (node (node (node (lf 1140924421) (lf 131956428636256) (lf 1140924421) (lf 1140924421)) (lf 417811) (lf 5839044630) (lf 9445872510601273245884)) (node (lf 10182981046450943836164) (lf 565315) (lf 17114456223) (lf 3195205)) (node (lf 53328528777233) (lf 468418346611163144) (lf 7584161865) (lf 123155772080156)) (node (lf 483363) (lf 62127843434569) (lf 508967238281003056) (lf 876596)))) (node (node (node (node (lf 1335431) (lf 1597547) (lf 1335431) (lf 1335431)) (lf 11879686309) (lf 132505178579145) (lf 2056437)) (node (node (lf 918828891648401540) (lf 1925240) (lf 918828891648401540) (lf 918828891648401540)) (lf 8254890043) (lf 53332555767885) (lf 3318163)) (node (lf 14429642887) (lf 125907840344261) (lf 59930162520101) (lf 3309923)) (node (lf 319523) (lf 1794253) (lf 68727060930661) (lf 10604077086))) (node (node (node (lf 13221568645) (lf 15772221512) (lf 13221568645) (lf 13221568645)) (lf 4228243471) (lf 6107619411) (lf 17114783959)) (node (lf 79724190736521) (lf 12685107357) (lf 123709890928845) (lf 3178785)) (node (lf 18143888236565) (lf 56630687899719) (lf 495453140528414790) (lf 3309947)) (node (lf 94569074278532) (lf 6241755149) (lf 139104127590605) (lf 14362001443))) (node (node (node (lf 10134560903) (lf 125358687682646) (lf 10134560903) (lf 10134560903)) (lf 7583703085) (lf 121510330671253) (lf 68727664902236)) (node (lf 12013723795) (lf 17114325151) (lf 15101255887) (lf 3326257)) (node (lf 8117414157133615890572) (lf 127008023044231) (lf 7584161895) (lf 9664659472)) (node (lf 7046832167) (lf 5302181903) (lf 132507191861423) (lf 16912449571))) (node (node (node (lf 9740205138888510980100) (lf 126459138850916) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 32988906012708) (lf 1108003719927611542) (lf 141304359002337)) (node (lf 10537312389) (lf 1614019) (lf 1144037465285836958) (lf 3342661)) (node (lf 88521357631633) (lf 110514274869385) (lf 132506789404873) (lf 15771861020)) (node (lf 1532077) (lf 62127843418185) (lf 132507192107185) (lf 16912449588)))) (node (node (node (node (lf 873787397950718084) (lf 983107) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 132505178579089) (lf 2056439)) (node (node (lf 96216999387271) (lf 2081003) (lf 96216999387271) (lf 96216999387271)) (lf 12685107355) (lf 53332555702301) (lf 3211529)) (node (lf 1319061) (lf 125907571875973) (lf 486445941139456036) (lf 3260781)) (node (lf 1368227) (lf 1925327) (lf 68727060930605) (lf 138549069316126))) (node (node (node (lf 11074183301) (lf 17047289928) (lf 11074183301) (lf 11074183301)) (lf 11879702671) (lf 14295916691) (lf 8389615675)) (node (lf 7674638256168252850316) (lf 16980091053) (lf 123709890863261) (lf 3178789)) (node (lf 33537319477269) (lf 56630151012359) (lf 9076870068535266394310) (lf 10939924496)) (node (lf 319495) (lf 14027432077) (lf 9298240007368015970476) (lf 15301640227))) (node (node (node (lf 13355835527) (lf 131955757547606) (lf 13355835527) (lf 13355835527)) (lf 16174686383) (lf 1098995421161226388) (lf 141304224653533)) (node (lf 1220629) (lf 2105535) (lf 15101190303) (lf 3326269)) (node (lf 34636831121431) (lf 1646665) (lf 66528037642341) (lf 10469269532)) (node (lf 57177826181156) (lf 16040730831) (lf 9372026984762366017742) (lf 548916))) (node (node (node (lf 9731907717) (lf 15301804132) (lf 9731907717) (lf 9731907717)) (lf 32988905898004) (lf 1810651) (lf 17249067233)) (node (lf 954848892909928580) (lf 1613893) (lf 6510313552) (lf 3342663)) (node (lf 15100813471) (lf 1044949476249747652) (lf 131957033582792) (lf 17046929436)) (node (lf 1925295) (lf 53331750363153) (lf 8892402629997261095088) (lf 14227767363))))) (node (node (node (node (node (lf 286739) (lf 15033983072) (lf 286739) (lf 286739)) (lf 3288703013) (lf 123709085573321) (lf 1007699)) (node (node (lf 9887797121271134789636) (lf 131956831289446) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4161159206) (lf 1794203) (lf 3162371)) (node (lf 5838725143) (lf 55530236715013) (lf 1153045214430625952) (lf 3293515)) (node (lf 123705863938193) (lf 647245) (lf 876643) (lf 13087522846))) (node (node (node (lf 2483134469) (lf 2080963) (lf 2483134469) (lf 2483134469)) (lf 1433647) (lf 8855446076609906966672) (lf 1859795)) (node (node (lf 927837190414786694) (lf 2080888) (lf 927837190414786694) (lf 927837190414786694)) (lf 68723570860085) (lf 105181121531399715726917660) (lf 3227925)) (node (lf 102815008792731) (lf 8412634141899923931268) (lf 8707908163813707907236) (lf 3260783)) (node (lf 6778363941) (lf 5436448837) (lf 110016824868412175078228012) (lf 1597475))) (node (node (node (lf 1543577607) (lf 14227955796) (lf 1543577607) (lf 1543577607)) (lf 16040452239) (lf 51132995624981) (lf 16980598971)) (node (lf 3422724115) (lf 4228341791) (lf 139103053652125) (lf 3195179)) (node (lf 103914386186381) (lf 118211393167559) (lf 9076870067985174806694) (lf 116557896908816)) (node (lf 6912532487) (lf 14832738445) (lf 13503521126143666798638) (lf 1925155))) (node (node (node (lf 1122313) (lf 126458870415456) (lf 1122313) (lf 1122313)) (lf 3959857203) (lf 5839142982) (lf 9445872513900345000124)) (node (lf 46732801187861) (lf 2105505) (lf 17114521807) (lf 3309887)) (node (lf 1318945) (lf 468418346611163204) (lf 7047258185) (lf 109961632350236)) (node (lf 483373) (lf 16040714383) (lf 62129856946225) (lf 15033172020)))) (node (node (node (node (lf 1335429) (lf 15436636262) (lf 1335429) (lf 1335429)) (lf 7315234853) (lf 123709085573265) (lf 679987)) (node (node (lf 112710479126669) (lf 16107044971) (lf 112710479126669) (lf 112710479126669)) (lf 1531963) (lf 53332555816989) (lf 3252619)) (node (lf 14429642899) (lf 97926681079912863791333380) (lf 15504023779) (lf 3318163)) (node (lf 15100813457) (lf 12175328519692063703106) (lf 1925347) (lf 123155906297886))) (node (node (node (lf 9463472261) (lf 125357748158536) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 5839167571) (lf 16980549845)) (node (lf 2951623176328392572936) (lf 68723570810909) (lf 139103053766869) (lf 3277079)) (node (lf 981886983952629915) (lf 47834058006599) (lf 1892455) (lf 3252619)) (node (lf 55528894341157) (lf 7315497029) (lf 139104396091597) (lf 13423108168))) (node (node (node (lf 4764917767) (lf 138552693194836) (lf 4764917767) (lf 4764917767)) (lf 7583703087) (lf 46734747664404) (lf 68727732019261)) (node (lf 10403094675) (lf 17114325179) (lf 15101288663) (lf 3326251)) (node (lf 8117414157133615939732) (lf 118210990497927) (lf 57731273498697) (lf 126453501706256)) (node (lf 2617548809) (lf 5436465223) (lf 132507192058031) (lf 16107462768))) (node (node (node (lf 40133315338245) (lf 15033368672) (lf 40133315338245) (lf 40133315338245)) (lf 12550824083) (lf 14430134423) (lf 17114718399)) (node (lf 10537312403) (lf 581699) (lf 1144037465285902542) (lf 3227973)) (node (lf 1297054836638056464) (lf 468418346611146760) (lf 8121032777) (lf 125354795368476)) (node (lf 10994736881380318609442) (lf 62128917192783) (lf 508967238012370992) (lf 1925172)))) (node (node (node (node (lf 1597575) (lf 1925315) (lf 1597575) (lf 1597575)) (lf 11879686285) (lf 114912724066449) (lf 2007267)) (node (node (lf 918828892453707908) (lf 16912449643) (lf 918828892453707908) (lf 918828892453707908)) (lf 8254906427) (lf 68725987057749) (lf 3326211)) (node (lf 10134659209) (lf 112713432342661) (lf 55531981545509) (lf 3342691)) (node (lf 417827) (lf 1925325) (lf 62129722662989) (lf 15771877406))) (node (node (node (lf 10000375941) (lf 131954818023496) (lf 10000375941) (lf 10000375941)) (lf 7449600047) (lf 5839151123) (lf 16577781975)) (node (lf 6493974569610265067656) (lf 16980091067) (lf 139103322218709) (lf 3211553)) (node (lf 33537319477275) (lf 47833655336967) (lf 495453140528414758) (lf 3342715)) (node (lf 1368103) (lf 14027432133) (lf 139104127590573) (lf 14362632278))) (node (node (node (lf 11208302727) (lf 126458199326806) (lf 11208302727) (lf 11208302727)) (lf 7583703057) (lf 1098999269653364932) (lf 68727664902204)) (node (lf 12013756563) (lf 1564861) (lf 17114603735) (lf 3178813)) (node (lf 1302559) (lf 7896134315035445444742) (lf 66527500755017) (lf 138548129792016)) (node (lf 3288637449) (lf 495439944778039310) (lf 140203773452495) (lf 16912769148))) (node (node (node (lf 9731907719) (lf 15301697636) (lf 9731907719) (lf 9731907719)) (lf 32988906012692) (lf 1794139) (lf 17249067261)) (node (lf 14295474325) (lf 1630403) (lf 1144037465017401502) (lf 3211591)) (node (lf 10805829789) (lf 128107132035271) (lf 132506789388489) (lf 131951865233436)) (node (lf 1925293) (lf 62128917192781) (lf 132507057856689) (lf 2080820)))) (node (node (node (node (lf 1089541) (lf 1597560) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 132506252353737) (lf 2023651)) (node (node (lf 113809185431687) (lf 16107110512) (lf 113809185431687) (lf 113809185431687)) (lf 12550824091) (lf 68725987057693) (lf 3326217)) (node (lf 1220745) (lf 125908377247941) (lf 468429893160960036) (lf 3309933)) (node (lf 1466531) (lf 1794243) (lf 68726792429645) (lf 17046945822))) (node (node (node (lf 13221666949) (lf 117661971955796) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 14698602707) (lf 8255135803)) (node (lf 7674638256168252850312) (lf 16980091037) (lf 139103322218653) (lf 3227941)) (node (lf 51129505521685) (lf 56630687883271) (lf 9076870068535266394278) (lf 9664102416)) (node (lf 843815) (lf 14832738501) (lf 9298226494919463764140) (lf 15302156388))) (node (node (node (lf 11208417415) (lf 14362280022) (lf 11208417415) (lf 11208417415)) (lf 11879686289) (lf 9003002017000365523092) (lf 139104664527069)) (node (lf 29139004465171) (lf 1548465) (lf 17114603679) (lf 3162431)) (node (lf 34636696870935) (lf 44535120453701) (lf 62129454227529) (lf 10940022812)) (node (lf 57177155076104) (lf 1695943) (lf 8855513644349823500462) (lf 1597492))) (node (node (node (lf 110510650499205) (lf 138553766936676) (lf 110510650499205) (lf 110510650499205)) (lf 4228276263) (lf 16846135515) (lf 141304224686305)) (node (lf 1237015) (lf 46734412161093) (lf 53332488618016) (lf 3162443)) (node (lf 10805829777) (lf 936859236700815496) (lf 131957033566408) (lf 10603487262)) (node (lf 1532067) (lf 62127843385361) (lf 9445818464107209818288) (lf 14228676692))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x119a320c5890c81 0xcec23348ab866a 0x22be2178468915b 0x22c632a86070895) (w 0x1654181855f0a41 0xb3c16982029167 0x22d633e8506859f 0x19a245bc3c30129)) (q (w 0xa2a334c66d0c2a 0x11b2336c5390c1a 0x185c29648b9866a 0x6e414345278a4e) (w 0x16a401f83268a5b 0x1914331845708b6 0x4c245dc43b0c5e 0xa760a68155053a))) (q (q (w 0x116245ec60f08d1 0x116a22cc4610c32 0x118631786630c4a 0x41c45fc2650511) (w 0x18bc32186629183 0x2316217844c9187 0x1172463c10708d5 0x16a442148c98636)) (q (w 0x198a465c84b109e 0xb4410148cd8c3a 0x142c29a42cd859a 0x190c33b8666919f) (w 0x1c76394871c91a3 0x234e0c6817b0f1d 0x1fda46ac6430ccd 0x1f9446bc78309d6)))) (q (q (q (w 0x1961a7806491b3 0x229446dc677114d 0x237e305851e91bb 0x11d2470c34d0a85) (w 0xc4c22b48e3869a 0x239e321866491cb 0x219246ac67511a9 0x60c3ad48e98a9a)) (q (w 0x23b60b9816491d7 0x1ecc42482cf10a1 0x8d4118828691df 0x23c618984588463) (w 0x9e2479c41f0a0d 0x16a433448f584ca 0x1a5634a86b091ef 0x1c1a358c62f1099))) (q (q (w 0x7bc1c786cd0e1e 0x23ee1a7801c91f3 0x1b3a47ec5d30bf5 0x482367c1ef0d32) (w 0x183428f48ff81ee 0x240e32382029203 0x1ab2482c1730241 0x3dc3f146ad8e5e)) (q (w 0xedc1c149078ec2 0x207c00e49098702 0x1864333481f8fa6 0x19a2486c4751217) (w 0x11d2487c4c70b5e 0x6343f34911869e 0x23ee17b88fa9227 0x214a48ac18d1081))))) (q (q (q (q (w 0x164c3344917831a 0x246e307844e9233 0x141a366c6cd03dd 0xefc1d1491d8912) (w 0x247e28383df08fa 0x1e1e3c087870039 0x23c2490c49f0cb1 0x20c09049238986)) (q (w 0x249e191845c924b 0x5941ef848709dd 0x24a618c852889df 0x9da495c2af04e9) (w 0x1cbc346492d8c1e 0x24c600486c9125f 0x148c294821f0b79 0x2449787029267))) (q (q (w 0x99413a492f871e 0x24de3978702926b 0x148a49cc6050a39 0x994143493b8b6a) (w 0xae41608202927b 0xb0634c86968573 0x1a5e225860b0a35 0x113234cc1ab03b9)) (q (w 0x147a49fc49901ce 0xba24a0c1ab0ace 0x8642fc49438546 0x192c10149458c02) (w 0x251e20085028c97 0x224a4c3030895 0x1132346c68f0d1a 0x16fa347c2790c1e)))) (q (q (q (w 0x16fe2fd86010776 0x252e3f083030fd1 0x19524a6c6cf0e59 0x15b41b6494f875e) (w 0x24c40f7495187f6 0x254e1fd83669263 0xa1a364c6c903dd 0x181c32a49558c1a)) (q (w 0x181428d4957889a 0x1c0e381838e92b3 0x112c4adc6070cb1 0xc0c2af836692bb) (w 0x258648d827892bf 0x1d1206bc0d704e1 0x5524b1c3fb0802 0x1a1c00449658112))) (q (q (w 0x126422646878d12 0x259e24c85008d13 0x192a4b4c0ff08d9 0x190c338464b8b22) (w 0x25b6132828a92d7 0x25be235860f0515 0x2f24b8c125029d 0x182432c4973811a)) (q (w 0x11624bbc27712eb 0x182413b49798646 0xec03e80b892f7 0x2dc1de842292fb) (w 0x131422d497f817e 0x260e094814e9303 0x9da4c2c12502c9 0x2626157898781ce)))))) (q (q (q (q (q (w 0x19524c5c3fb06d9 0xab432b498d8b2a 0xf04292498f8b3a 0xbf422c49918a52) (w 0x265621c845c9327 0x9e44cbc60d0a39 0x39c25188c49333 0x18041dd85fa9337)) (q (w 0x90e12180aa933b 0x15e24cfc4a30899 0x26861bf8381083e 0x80a4d1c08d02a9) (w 0xaec10149a58bb2 0xbf429549a7856a 0x1bb639986ec9353 0x14e24d5c21d02a9))) (q (q (w 0x6fc29d49ad8c16 0x26c62098506935f 0xd8c2f749b38976 0x24761f4891c936b) (w 0x151a4dbc5950cad 0x26ee2e089b9865a 0xdba4dec48908b1 0x28412449bf87fe)) (q (w 0x27064d6846a8493 0xdfa4e1c1270541 0xbf428f49c585fa 0x2726093814e938f) (w 0x272e2b785591061 0x150a4e6c5a90cc9 0x151c2be49cf80b2 0x151c311867093a3)))) (q (q (q (w 0xbf41b749d38c66 0x275e31b854693ab 0x224ecc3bb0a0d 0x18cc29f42c18582) (w 0x15c431b854293b7 0x1cc1b749dd8a1e 0x15ac2b2887a93bf 0x228c12b875893c3)) (q (w 0x2796083879893c7 0x14da4f3c3350a75 0xd441c149e98a16 0x27b6285853893d7) (w 0x192c33849ef866a 0x1d1c12b884a93e3 0x107c2ba838293e7 0x20dc12b874493eb))) (q (q (w 0x21ec12b874c8e8b 0x27e625b845a93ef 0x27ee15e82b70405 0x14f24cfc0e7133d) (w 0xd444fa49fd8a1e 0xe3c49b86ee93eb 0x16542cd8937861e 0x15bc2b5883693ff)) (q (w 0x280e083879c9403 0x198c502c6230a55 0x28260838792940f 0x282e41d830310fd) (w 0x90a45bc03b116d 0x6740e5405b80b6 0x90e0cf82708397 0x1772138c58d0bc5))))) (q (q (q (q (w 0xbdc1ad45dd8b1a 0x177e2c685de86b7 0xd5a1acc2f706b1 0xbd4195435785ee) (w 0xc9617a83248657 0xca2193c2f5064d 0x6740e4432985ea 0x17862c685e08393)) (q (w 0x16f22ddc58b0b75 0x66c0da45bd8b16 0x35e14f80d6836b 0x169214fc5830b4d) (w 0x160c2d145a58b06 0xc4617683108b47 0xd02187c2ed061d 0xbbc1a2434185de))) (q (q (w 0xd0e1778342868b 0xc322d3c5850b8d 0x16142e4430d85da 0x14362c3850c8b8f) (w 0x24a20d9c1930365 0x153c4f745c98c62 0x24a63168a068bc7 0x22ea48fc2f5123d)) (q (w 0x160c4ff48bb873e 0x1a4e349800893df 0x22345c68b0011 0x1b140f740098d22) (w 0x1b1636381ee8d23 0xe3a0f7c6cb03dd 0x1c041c746c78dfe 0x1bfe382838e8d97)))) (q (q (q (w 0xe3a380c707071d 0x1c4c286438f8e12 0x1c1e38b850c8e0b 0x1432384c7110a19) (w 0x1cdc320450d8e2a 0x190639a86408e23 0x1a4236fc7310dbd 0x1cc436346918e62)) (q (w 0x1a2e399868a8d8f 0x1b2a362c7330d89 0x1ccc38446cb8e66 0x1a9e39786a68e13) (w 0x1bba35fc72f0d7d 0x1cbc37c46ef8e5e 0x1c1639787048df3 0x1bc2389c7290e4d))) (q (q (w 0x1ca400446f18e52 0x7be39481ee8013 0x1bca37fc7290dfd 0x1c3c37d46f38e1e) (w 0x1a4e38786928df7 0x1b0a380c70f0e01 0x1ba435946c38dd2 0x1a7e374869e8d67)) (q (w 0x1b5236ec6e90db9 0x205c00e46d58dd2 0xe661cc801c8dd3 0x7217cc2f90039) (w 0x1e9c00e42f585ea 0x1c5640a801c8e1f 0x72175c2eb0039 0xbec00e42f785ee))))))) (q (q (q (q (q (q (w 0xe4e1c9801c85f7 0x721cfc39f0039 0x1fec00e47179016 0x1ca63ff801c8e4f) (w 0x72397c8230039 0x206c00e4731904e 0x1cd6401801c8e67 0x7239bc80f0039)) (q (w 0x1f7c00e47a7900e 0x1d0e3a1801c8fbf 0xe8a00ec7650039 0x1eac1d1401b8036) (w 0x4600883a28ecb 0x1d9200bc0170745 0x1f2c37443a38f96 0x35e0cf80d68dd3))) (q (q (w 0x1c52387c1910e1d 0x1ea417547158f92 0xbee0d082fa85d7 0x1432383c1990e0d) (w 0x664384450d8332 0x1c160cc87048e13 0x1c9a38bc7bf0e2d 0x1ecc39447278f5e)) (q (w 0x1cbe3eb872e8e53 0x1cca398c7db0e61 0x1edc39a47338f9e 0x1cde3e187368e6b) (w 0x1f7a3b2c7bb0f4d 0x1cf43a147a78f46 0x763af801c8e7b 0x27ba3a1c3951175)))) (q (q (q (w 0x6ac4cc47ab85da 0x196c2c9852a8fbf 0x116422e84890c4e 0x6ac29047fb8c62) (w 0x6ac48082748fff 0x201e03d89f49007 0x202e2b78565105d 0x203e13482671261)) (q (w 0x205613e82770352 0x4400b801b103d 0x136c00b4817912a 0x88c333481b89a2) (w 0x1894413c5bb1047 0x18bc22d84590782 0x9da230c4b708c2 0xcd43f548bb84ca))) (q (q (w 0xcdc34649018fc2 0x2666234846d086e 0x27be2ae8569105d 0xf04413c8270cc5) (w 0x158c3f449f588ae 0xffc2f849ff8fc2 0x6ac13a4a078ad2 0x283e17e845e941b)) (q (w 0x28464db86091419 0x1bac1864a138546 0x14743028654942b 0x10cc218892e942f) (w 0x28661fd836e925f 0x240a48dc91b04ed 0x240e33486670432 0x6ee0dd81c11261))))) (q (q (q (q (w 0x286e12f825b0405 0x28761f783f7071d 0x27a250fc62508e9 0x123c2804a21837e) (w 0x6540c981dc9447 0x289e245838e944b 0xa7a514c34d0a8d 0x1142515c7010e3e)) (q (w 0x9b41444a2d875e 0x15ac2b0887c945f 0x28ce245844a9463 0x140251ac4891231) (w 0xf142dd4a378916 0x138440b4a398cca 0x28f61e180969477 0x142c51fc1bf0a71))) (q (q (w 0x290e1a5837e9483 0x205a522c3c50ccd 0x239c33383c5095e 0x13044724a478c86) (w 0x13a427188169493 0x29360de828a9497 0x227400880170e61 0x294616a82e8949f)) (q (w 0x1fc008840b0181 0xfdc2824a538112 0x160c2c285ea94ab 0x66428e87bc94af) (w 0x165428d4a598326 0x162432b889694b7 0x1b5c1584a5d8b06 0x165424b8a168daf)))) (q (q (q (w 0x298631d8a1c94bf 0xa4416581ef0dc9 0xf0c01d832694c7 0x299e2c4865494cb) (w 0xaa4534c63d0cb1 0xbc4176844a8553 0x29b633b88e694d7 0xba2537c17714a1)) (q (w 0x19ec5284a71859a 0x96434886d094a3 0x29ce01585208da3 0x1bd253ac20b0b49) (w 0xbb4015830d0582 0x29e62c3851c94ef 0x299a53dc22b050d 0x64c0ef4a678b06))) (q (q (w 0x82432d4a7d832a 0x167c184869694ff 0x2a0e0bf8a509503 0x167c1d389590ca9) (w 0x2a1e0bb8a50950b 0x27a2544c04f0a71 0x1472545c22d0452 0x1345444a8d8a16)) (q (w 0x2a3e275879c9513 0x29d2548c3a70619 0x2a3c4544a938756 0x1e7c0bf8a70951f) (w 0x29c63ed889d0eb2 0x146a54ac5cb0c01 0x6b45394a978a16 0xeb41d9852094e7)))))) (q (q (q (q (q (w 0x208434088189533 0x2a7621c845a9537 0x160c53a86cf0e41 0x19dc34088a294eb) (w 0x2a862248a76953f 0x2a7c450867b1151 0x2a961a6853c9547 0x117a553c5cb0aea)) (q (w 0x160c53c4aa98872 0x1684104865694f3 0x25664ac86569557 0xbd2556c3eb06d9) (w 0x194c2904aaf8082 0x168449c8aaa9563 0x2ace01481de9557 0x4400d80170e2d))) (q (q (w 0x29fe1058a7e956b 0x2aba55bc43911c5 0x98c4514aaf8336 0xefc2664ab98eb2) (w 0x6c17b4abb88ba 0xe9c1d588b0957b 0x1c0438f85a2957f 0x2b0e37c87029583)) (q (w 0x18ec32c4ac5868a 0x15d42e5853e958f 0x4400b87349593 0x11ea565c85b0036) (w 0x10c422541398272 0x2b3e323866a959b 0x98412e82cf13e1 0xc1c1b549f18cf6)))) (q (q (q (w 0x2b4e285851e95a3 0x154451083d30a71 0x267256ac1bf0a16 0x27c456bc5750b96) (w 0x2aa56cc67b0b96 0xd341c14adb8026 0x105440b4add8aea 0x191c3324adf8812)) (q (w 0x2b8e17e836a95c3 0x28ca572c017155d 0x6c5274a338862 0x13ac3c54a4f913a) (w 0x13ac3c44ae790a2 0x171c2f64ae9907a 0x2bb62ca85f095d7 0x80a1fcc3f90a09))) (q (q (w 0x11d2577c26104ba 0x165434b4af186aa 0xd3c55e4af3892e 0x5c3994abd868e) (w 0x195257ac8910036 0x9140e44af78c76 0x109a57cc5430a7a 0xdf257dc3831212)) (q (w 0xdfa57ec383006a 0x105c1bf4aff80aa 0x1fe03f83171603 0x230a581c08f02a9) (w 0x171a582c5af0982 0xf742f04b07837e 0x7144a685a69613 0x2c2e53587fc929b))))) (q (q (q (q (w 0x168c18786f30e3d 0x2c3e1a782f8961b 0x2c462cf83091161 0x14d2589c1c70515) (w 0x2c5628183d1079e 0x2c5e2e585750a79 0x4c2553c635154d 0xfec27e4b1981a6)) (q (w 0x2fc01780969637 0x52404b402f817a 0x2fc10b8037078e 0xf7c1ad40378172) (w 0x85e25b84588293 0x27c258ec5a90cc5 0xdaa58fc6330b96 0x1641ac4b218606))) (q (q (w 0x15e02b89ce9647 0x14024e7c5ab0c05 0x19dc4b54b25893e 0x2ca61fd8502964f) (w 0x17c2595c0a102c9 0x1ec17c4b2d8802 0x2cc61ef8358965f 0xc3a599c107115d)) (q (w 0x22aa59ac6870dd6 0x143c29249ad935a 0x2ce621c8474966f 0x2cee15f84c511a1) (w 0x115a59ec43908ad 0x12dc3344b3f8632 0x2d0e18184509683 0x152e285854b0a39)))) (q (q (q (w 0x2d160ca8197050d 0x116a5a3c50f0c55 0x29aa01fc457007e 0x33c1754b49892e) (w 0x5ac4a340cf81f2 0x2d2e1328610928f 0x2d3607d831b08b1 0xbb4177856912a5)) (q (w 0x2d4618c87f8969f 0xbcc176855d0a35 0xbbc4634b538b2a 0x20c3a048c785e2) (w 0x2d5e1a4853c96ab 0x147a5acc6330bae 0x24414e4b5b8aca 0x204c175812d0022))) (q (q (w 0x2d7e2b7836a96bb 0x2d8617682ef00ce 0x1e1446384d71001 0x441754b6389be) (w 0x12245354b658036 0x6ac5694b678ffa 0x149c2ac880916d3 0xdd41bc83c5101a)) (q (w 0x139c23a801b069a 0x2dae17688130c6a 0x2db60c1817b0259 0x4840408b610ff1) (w 0x2d7a5b0c2eb16da 0x20925afc2ed05de 0x204c261801b09ce 0x2dc631b847496df)))))))) (q (q (q (q (q (q (q (w 0x7d40da8b6b1049 0x2dbc0068439025e 0x13ac412412f8fba 0x19c5af87f9025e) (w 0xbb40d58b5a825f 0x1cc5af4b5b85e6 0x18c422e83190ff2 0x62c3a08b5b1012)) (q (w 0x10e43ee812f0242 0xd342878af8825f 0x34c0974b6b8c6e 0x18c422e832305d6) (w 0x4be5b38439019e 0x4bc5b7cb5b1011 0x6d2097c4870fba 0xc643fd4b73843e))) (q (q (w 0x11745af8b5096eb 0x2d8409080d900ce 0x1e1407f863102f6 0x2d6c463846b1012) (w 0x1f7406782f105de 0x2d9c097880101b3 0xafc334412f890e 0x116c3188b6e96a3)) (q (w 0x33c06c88010872 0x126458540cf8fba 0x6340c188050ec6 0x175c2a340d98ffa) (w 0x18dc5ae8353104a 0x2002585c0d30226 0x20342878b0b08d6 0x3fc14581b7037e)))) (q (q (q (w 0x1d8a585c2f105de 0x2d843c280e7024a 0xbb417888c7089e 0x238e31b88e2918f) (w 0x2d7617982ef147d 0x19dc31682bf0ccd 0x24fc410876316bf 0xbc426b88051692)) (q (w 0x231c40088250c72 0x2d6c30888091616 0xbcc17887dd04ca 0x4bc06780d90ffa) (w 0x37422748c7890e 0x33c3fe88c71617 0x4bc24382ed05e2 0x4be18c845c819f))) (q (q (w 0x231e31784c50cd5 0x18b432182bd0cc9 0x2d9e162828896c3 0x27e25b0c5b716c1) (w 0x18e43084b6f8c5e 0x11d25bbc2f305e2 0xbbc2354b7987be 0x5e44924b7b85e2)) (q (w 0x33e067881c96fb 0x2dfe22d83bf08b9 0x116255dcabb08b5 0x193c28d4b81896a) (w 0x2e162d485249707 0x1fea5c3c05f08e9 0x9d413b81a301ba 0x2e2606e82768ff7))))) (q (q (q (q (w 0x2e2e17882ef08cd 0x2922097c631025d 0x2e3621c8a498c5e 0x260631780f71301) (w 0x2c2c0904b8f8872 0x121c5b682ed05e2 0x4c5a787f900f6 0xb9c0904b0b822a)) (q (w 0xbcc1788b4a85cf 0x2e4e15782769723 0x121c09680f705cd 0x10e4275847500b2) (w 0x2e5631a81150026 0x1ff433d8b0b1031 0x2e2c4008825172a 0x2432585c81d019e))) (q (q (w 0x1d8c09082bf00b2 0x364244849901ba 0x20843218a6b089e 0x45417682f11692) (w 0x4b2486c4430c6a 0x1642438b6d11fe 0x1ff421c84eb08ea 0x4540098635121a)) (q (w 0x1894485412d904a 0x2c2c09680ce91ff 0x4b65c58800819f 0x4b2485c18b017d) (w 0xd441c040cf819e 0x24363168b1c825b 0x19a2535c6250ccd 0xabc3b149d993b2)))) (q (q (q (w 0x2c2e132827701ee 0x209258ec2651725 0x3f40904b6396c6 0x33c5b1880481fb) (w 0x2db60c68506819f 0x2bba5cac43d08b5 0x5c5b24b978c8e 0x2d765ae880c96cb)) (q (w 0x2d92570c5a915c1 0x8ec2ff4b659026 0x15242b98b5c8477 0x2e6e06e81209733) (w 0x4ba5cec2250b79 0x19c0904b9f887a 0xbb4177836a9743 0x273631689cc9747))) (q (q (w 0xbb417880e7089d 0x2cee3178b3a974b 0xeec22b86250cc5 0x2c2a5d3c62f076e) (w 0x2041bf4b0b81ba 0x18dc1a685449753 0x5f60be84f89757 0x30227cc44111c5)) (q (w 0x18025d6c41d011e 0x1a9c36c4baf8812 0x15242b88b5c8d4f 0x20745ad87dc96bb) (w 0xf6c1bf4bb19012 0xbaa5dac07b1767 0xbaa5dbc115021e 0x2edc23a80db069e)))))) (q (q (q (q (q (w 0x6bc4a64bb9819e 0x147c31e89ed0a6a 0xe24177854d0c22 0xbb440887a505e2) (w 0x99440e8b5305e6 0x20465ad881c8713 0x98c5b285d10c01 0x1d0433d84b10986)) (q (w 0x1e140b4816b0ec6 0x13f440083e909d6 0xbc417784670a02 0x1e162448b63100a) (w 0x1e12493c0f9124d 0x2044404882516ba 0x10045aa83848f0b 0x2e6418c84fd07d2))) (q (q (w 0x1e1440c8b4f0ff2 0x2d8c40288111012 0x1e163ee881d0912 0x17fa408c1690a01) (w 0x112c3fe494d87b6 0xbb417884890f0a 0x2d4e24b844a8f0b 0x116c18d861b1771)) (q (w 0x2d5621c878508b2 0x1f745a48b0b0ff9 0x2c2e5b188051042 0x2d545adc4671001) (w 0x20241c4880d0c66 0x209417882ef0632 0x1ff4585878508b2 0x201441087dd1692)))) (q (q (q (w 0x98c0604b5d96c6 0x2dec4008bb70076 0x1d040c5812101fe 0x206403383e907fa) (w 0x1fe45a78ba306ce 0xbb4177845916ba 0x20145a487fd0f0a 0x2c2c40e882116c6)) (q (w 0xb1433d86708e83 0x172c29f81b7127a 0x18e428788250c66 0x2e4440c880d1012) (w 0x1f745a785570ac6 0x152440e8b63100a 0x244417547418e82 0x2d5407c80f1176e))) (q (q (w 0x1ff421c87410ff2 0x2d8c40288211692 0xc641c48808904b 0x184c31b8457101a) (w 0x1ff43c28439104a 0x201441087dd1692 0x2d6c3a087f916c6 0xa2a1c4c2f105de)) (q (w 0x2a6c331474181fe 0x1e143ee826516ee 0x20642d4862d0c9a 0x2cf2404c3891762) (w 0xafc0a7480d8632 0x1d8c22780dd01b2 0x33c17682f1174a 0x2d3c3fc880d0ffa))))) (q (q (q (q (w 0x20745b188051012 0x20045d883890c5a 0x33e3ee87851716 0x148a06cc6270a45) (w 0x189c1c4c52916e6 0x3c45cf47638c32 0x1fe633f88f68f0b 0x190c2d486730cc5)) (q (w 0x18bc22b48098c5a 0x19d44614825896e 0xe5427a4911896e 0x87610e81b49537) (w 0xdf457e83c10655 0x2cf645e828a9617 0x5c008801b0e51 0x3d43944b499092))) (q (q (w 0x10bc2354b4f81de 0x2d6e319853c96ab 0x14fc2a0863706ad 0x2ade31b8ab696bb) (w 0x2d8e2e586330a89 0x2b3a5b2c0410369 0xb02567c2030572 0x25725b9c0e101d2)) (q (w 0x104c00b495d892e 0x22f41444b77880e 0x22440088af496f7 0x2e4626184b115eb) (w 0x2032407c80f04ed 0x444482480d8c62 0x248615789209733 0x140a5d1c2ad0cb1)))) (q (q (q (w 0x2ec61fe8ba582d6 0x2932472c4b511c9 0x1b343498a4d8212 0x2ee6107865a976f) (w 0x91e12383e70bbd 0xf9e1568bb904e9 0x11b25dcc3cf0685 0xc0c28f4bbb865a)) (q (w 0x2efe2878aa6977b 0x1ef25e0c63715f1 0x15943d687c116d6 0x2dae2a4856f0ab2) (w 0x2f0e0cb81950515 0x1c3a5e2c5bb0cc9 0x2f1e00880170036 0x25aa5e4c439025d))) (q (q (w 0x1d25e5c5cb0c66 0xa8c335469f8d3e 0x143c5524bcd8b26 0x2f3e24484fc954b) (w 0x18425e8c5590f81 0x2f4e0cc8197085e 0x1ee25eac4971189 0xf8c00b4bd789fa)) (q (w 0x1ef42ca8a5897b3 0x15041ec8b5c94b3 0x19ec2e585be97b7 0x2f7e1af84fc97bb) (w 0x3dc13d82af0eb9 0x1e840c9819701ba 0x14742cf830c84f7 0x6640c980050a3e))))))) (q (q (q (q (q (q (w 0xc342b287d0861b 0x9e407686a90de2 0x1c0028197055e 0x1ef413a87a10326) (w 0x64c0cb87ad025e 0x117a186c27b0f42 0x2962354c6310632 0x2eba378c7bd0aba)) (q (w 0x41c1654a598ba2 0x1a9436f8b450516 0x140cb819501da 0xabc0f681e9000e) (w 0x64c0cb827904ea 0x2c7c5e840078f42 0xba433e8bd68dbf 0x2ebe3ec85f10496))) (q (q (w 0x2a1c29b8b1f0f81 0x2afc5d787cd0b4e 0x1bb4389830f070e 0x112c28e86e10dca) (w 0x1d743ec82cb02f6 0x267c15186510c9e 0x65c0ca8bd304ea 0x64c00287c70322)) (q (w 0x1e840f681e90332 0x1dfc1628007085e 0x1f6436f8a86800b 0x26243ae82750546) (w 0x64c3e38191032e 0x1f320ccc0070f42 0xd7400281990ad6 0xa2c083877f168a)))) (q (q (q (w 0x160cb81950fa2 0xbfc37f832f08cd 0x1944165844b0dca 0x1eb45e982750c76) (w 0x2d141458107000a 0x7a40c98197032a 0x1e843e287a503da 0x2462002c007085e)) (q (w 0x64c47a40078546 0x8942dd41998f42 0x55431681e98792 0x5bc28141ed8cd2) (w 0x1b9624a8a548dbf 0x15943e689cd0f79 0x189422f46ed8ad6 0x1c4e06e89928dff))) (q (q (w 0xba43d2c2a304e9 0x1e840c9819702f6 0x2d14512824b058a 0x65414581070efe) (w 0x174c4fd47c5832e 0x1bb45cb87cc9327 0x9d415182e90ad6 0x64c3e381910f8a)) (q (w 0x5ec5a282c50f42 0x65414581070efe 0x1f4400287d5032e 0x29f403382e68ddb) (w 0x1f340cc80dd0ad6 0x1f4400287d50d02 0x65414580ff0dda 0x29ac4fc4005832e))))) (q (q (q (q (w 0x141a0ccc62f096e 0x1dfe0c686ed87b6 0x19c02c8b6b14f9 0x143da84750242) (w 0x3fc5e147c58fa2 0x1d740c187c513f3 0x65c13c80dd01ce 0x186430987a10326)) (q (w 0x2f1a3e2c62f0f62 0xa8c51a4a558f8e 0xc740408380946b 0x13e608784f894d7) (w 0x238c484843f17b1 0x13e4387811500ae 0x143c1a6853d14d6 0x143da87c70c6e))) (q (q (w 0x29ae0338a7c8e1f 0x15bc3de870f0f59 0x9e2387c7d10aca 0x10e446447ad81ba) (w 0x232602083248f7b 0x92c5b5c18305d1 0x14f25cbc2c50546 0x29522edc3530bb6)) (q (w 0x239c1e284e109ce 0x65c13a82a30cce 0x143da87a10326 0x1f163e287d90c86) (w 0x14024ecc4bb13b1 0xafc4874a55827a 0x2f0e20c8b6c975f 0x2d123e2c7c50fa9)))) (q (q (q (w 0x18c453247d5972e 0x299622d815508b2 0x92c58f8bd11449 0x9d416282a305d2) (w 0x1f1c0c88197168a 0x1f643d087d10326 0x60c495875c8323 0x1e840c981970322)) (q (w 0x10e418641918f8a 0xc3600287b50f62 0x9d42b587d503b9 0x26243ae8193032a) (w 0x65c3d081910f9a 0xdba0cac7d10f8a 0x60c17e812100ce 0xabc318875d08ba))) (q (q (w 0x9ec37883fb0ad2 0x65c4fc830d04ea 0x6443e687a10326 0x1ed421c87d10f8a) (w 0x160ca87b1000a 0x374090856b14d5 0x1e840c989f911ea 0x6343e881910f9a)) (q (w 0x1f02002c0050f72 0x1f442a485590e1e 0x19c4fc82e68323 0x1413c80dd14fa) (w 0x6440c987a1032e 0x646179850c800b 0x1c1a0c9c2f30e09 0xbcc384419585e6)))))) (q (q (q (q (q (w 0x9ee1e48b9c832f 0x2d82186c5e91525 0x19cc5e5450d8cee 0x1c163408bae8de3) (w 0x27a2383c54d13d9 0x98c54147098a9a 0x1d763188b3e8e1f 0x2b823d0c3b9174d)) (q (w 0x12bc3a147b18c5a 0x1ed62a68a8c8e87 0x291a3dcc4a11621 0x160c51547c18c5e) (w 0x1f1e3198ad88f8b 0x28823e6c55d14b5 0x154456947d18aa2 0x1f661038aaa8fab))) (q (q (w 0x10a621583910851 0x10ae279839b09ed 0x13ce2a0861f0a89 0x2a0227bc3970f8d) (w 0xea454245418942 0x1f1e2508abe8a8b 0x24ae2ac856510e9 0x112a4f4c1ab11e9)) (q (w 0x1ac4978b73144e 0xd9c1b583f307d6 0xe3a4f6c00501d2 0x2b924fcc48b092a) (w 0x15345b44a218036 0x252451a87fe944b 0x552513c5631006 0x28ae33481e983d2)))) (q (q (q (w 0xa440628a891261 0x77413c82750456 0x6fc132893d0516 0x82413a4931800a) (w 0x6fc132893103ba 0x24c401082789263 0x77c498c0cf04ca 0x142c0df8551146b)) (q (w 0x1f442c28a478356 0x1f442c2893094b7 0x142c0df855103be 0x6c60d882789263) (w 0xa2a535c0051669 0xf043344a7d837e 0x2a0e1f4836c9503 0xa1a464c3bf1191))) (q (q (w 0x14da542c2910526 0x2556116822b12aa 0x142c549c3350a69 0xd9c2168a0e9557) (w 0x21e455a4abf88ce 0xafc25f8a2a956b 0x2b6633b8b5095a7 0x107c25c81890a0d)) (q (w 0x43c3984ae18d0a 0xcd42354ae5822a 0xc042cb851a9623 0x12442254b358c16) (w 0xb045358b45871e 0x9b41454b61800a 0x1a940754b978206 0x6ca5cec0050d0e))))) (q (q (q (q (w 0xff42824ba7840e 0x21ec2b18836975f 0x24e44db49ef93de 0x1cec0b6875a9273) (w 0x5a40b58738978f 0x16344d24bc7978e 0x20da4d2c6330a8e 0x1cf25e5c40107fa)) (q (w 0x1d4400b80110036 0x2f4e2688aca97a3 0x214c33b818d1366 0x11243ff4bd79056) (w 0x15942ca8a170fbe 0x82c3e24bd98356 0x42a5f0c5eb0bde 0x2f8e1448287009a))) (q (q (w 0xd9a5f2c6fd0685 0x103c0084be78ac6 0x16dc3314be98836 0x189c22f4beb904e) (w 0xea42804bed8c2e 0x1440a4bef8a06 0x6ee00281ba902b 0x22343c0050d0d)) (q (w 0x143454009800a 0x24be002892e8d17 0x1a32160c0050581 0x14349468d800a) (w 0x1b3600286cc8d27 0x1b22367c0050d9d 0x1434846c9800a 0x1b1600286c48d23)))) (q (q (q (w 0x26620f7c00503dd 0x1447c4999800a 0x1b4600286d091f3 0x29da550c0051541) (w 0x1453a4a77800a 0x298e0028a6294eb 0x2dca407c005101d 0x145db4b73800a)) (q (w 0x2ede23e84f0800b 0x207a5f8c3eb11f1 0x13d25f9c0ef01ea 0x15cc5524bf588fa) (w 0x2fde34986cc954b 0x21525fcc68d0e49 0xff43ab4bfb8356 0x8542fe4bfd9076))) (q (q (w 0x1a1c34d4215843e 0x17f61fd85ee843f 0x6c00880170ec9 0xb041c74bff90d6) (w 0xd9a601c3cf1803 0x256a602c3eb065e 0x301e24b845104e6 0x552604c18505d1)) (q (w 0x2a020a9c15302c2 0x19142654161877e 0x9e2540c6650cd2 0x264c5934c0b8356) (w 0x25ac30986629327 0x88c0aa4c0d8c86 0x8641744c0f844a 0x9dc3fb4c118446))))))))) (q (q (q (q (q (q (q (q (w 0xcdc5b981949827 0x3145ce4c15866a 0x305e1f5892e973b 0x306625180e712ed) (w 0x116260dc2ff1801 0xdfa60ec31b01f2 0x307e18d84590062 0xa82459c1ab1165)) (q (w 0x26e2150c6230c52 0x18b43324629836e 0x151a4dcc58b0b22 0x19a444c4c21836e) (w 0x308e2c58489092e 0x162c2c8862f0cc9 0x14945b28522984b 0x30a606e88f4984f))) (q (q (w 0x78a615c5710a7d 0x18c29e4c2d8356 0x1be41a14c2f8a7e 0x2ccc3cb4c318e06) (w 0x30d60df893c9867 0x141261bc1a31351 0x2d942924c3982da 0x30ee2c7858b03ee)) (q (w 0x1cc61ec1bf03c1 0x2f4461d8577106a 0x30ee1cb83a1073a 0x20d461fc07303c5) (w 0x148c29585770346 0x2f442c7858b1876 0x92c1cb83a1073a 0x30ee44a855904c6)))) (q (q (q (w 0x16342c886711139 0xb6461d861305ca 0x125c603844a9877 0x137c619885a980f) (w 0x16342c886710c6a 0x2d82619c849113a 0x4241fb844b0056 0x22b446281bf172e)) (q (w 0x22bc27e842f1156 0x2274338863510b6 0x22646198bff1846 0x164442482df1372) (w 0xe841ce83970b1a 0x224416c88130b02 0x231617288791876 0x149429583190af9))) (q (q (w 0x26e6318858f0b16 0x68c2aa81bf03b9 0x14bc12588c51372 0x231643c8c3b1122) (w 0x1fba611c59d11f1 0x30ce12581dd0356 0x30ca61dc32d0e0d 0x23164628551037e)) (q (w 0x2f92619c6330ce1 0x184c2924be58582 0x68c0d5853f10f2 0x16340f081e3036e) (w 0x2272620c58f0b16 0x16342c882e51866 0x2316462888505b2 0x11a2621c0dd1175))))) (q (q (q (q (w 0x18cc5934c458206 0x17e02f81c8988f 0x48407a80ef05ed 0x10e44124c498302) (w 0x271e4e3845e9897 0x1472626c27308a1 0x1a62627c20d0426 0x1492628c551037e)) (q (w 0xb0437e4c538c62 0xc0c5b44c558682 0x26b619a89ac98af 0x270210fc21f00e9) (w 0x26b24e0c33f0212 0x18d442d8c59837e 0x316e2c685910ce2 0x195262ec4550cd5))) (q (q (w 0x2e6a62fc63b0922 0x2c8c0904b9b81fe 0x15dc43c4c6188ea 0x18c5c34c63906a) (w 0x31962e288f8970f 0x319e2ca81ab0a95 0xd62634c63b11f1 0x68c2954c6b80ba)) (q (w 0x31be01e81b498db 0x9d2638c2a304ed 0xc2c28f4c7384ce 0xcfc3834c75835a) (w 0x18bc54e41c18382 0x1b240de868c867f 0x19aa63bc28b153b 0x6fc59e4c798c5a)))) (q (q (q (w 0x31a631e8c6898f7 0x31f631e82a70cad 0x31fe2f7820b0bd5 0x14aa640c4950a09) (w 0x320e2c7858b0c5a 0x1162642c2a31885 0x12fc5a84035806a 0x3ec4bc4b518d06)) (q (w 0x2e6603b8b98990f 0xb1416a88c10f2d 0x6fc083828a9913 0x137c44287971917) (w 0x16342c88c891866 0x21ac3f782650cfa 0x135c42d4c8d913a 0x21ae435889d191a))) (q (q (w 0x200a646c20704e9 0x2eec4d24c8f8606 0x1f2c0fb81b7050a 0xfe2100c58f0402) (w 0x80444243f98936 0x22f41448201837e 0x21e23e5c107167a 0x132c0d181ab1372)) (q (w 0x303415182bf04ea 0x163433b8c4705d2 0x23142c583a1072e 0x1a325ddc86b09f6) (w 0x100410f4c918212 0x21ac40985fd0bde 0x127c24b80ec9927 0x298432c4c9590d6)))))) (q (q (q (q (q (w 0xb043528c9509fa 0x2e5c59e81090d0e 0x298643588130b02 0x15cc19689511069) (w 0x221462086330a8e 0x6dc0df81cf039a 0x28440d4887914c2 0x163c2c688bb04ea)) (q (w 0x21ac3f78265113a 0x7740d48c9294c3 0x93c11b810903c2 0x8045318b97167a) (w 0x22743f787cb0b02 0x95c03681e28403 0x1adc349816f0352 0x40c0dc86c50d9a))) (q (q (w 0x80414482870212 0x298415382ad055e 0x1f2c13288130b02 0x1b3a620c89d0fde) (w 0xa9c15682010a5a 0x298424683ef071e 0x1604280850317de 0x21ac3f782651026)) (q (w 0x5ec5dd88991882 0x1e5c13288911912 0x80644e87ef0f96 0x9d462d81ab18c5) (w 0x30cc2fd82a3110a 0x32240bd867b14a2 0x23142c5858d0b22 0x1fbc3e5879704ca)))) (q (q (q (w 0x1992100c201113a 0x71c4e0452d8c26 0x8bc11b85368f97 0x24f40e682749383) (w 0x2f8c00486ae94c3 0x1e5c4c287749777 0x5ac0b680a70dd2 0x4843a8807b0102)) (q (w 0x21ac1ce81fd124a 0x13ac44e498582ce 0xb240ae8c769883 0x3846208797058e) (w 0x1e5e13288130b02 0x14ac196806715c5 0x10e431884750242 0x163c2c587971092))) (q (q (w 0x3744c2883502ce 0x1e5e100885b058a 0x1fbc3cb86351139 0x22723cbc20110b6) (w 0x16342ff8ae38cf6 0x31061f488c50b16 0x20d43a8818b1249 0x310444883fb0802)) (q (w 0x37443587970a06 0x221423985468f2f 0xa2c44e81bf0c6a 0x7f42c680ff00be) (w 0x1e5c43c405f8b1e 0x68c0d481ab034a 0x99445d805f04ea 0x7f6100885b0fde))))) (q (q (q (q (w 0xc0c448857110f1 0x14fc196836b12a2 0x6fc44286370a8e 0x21ac2c7858d036e) (w 0x1dd23cbc20110b6 0x21ac0b3818312ce 0x20d44c588909883 0x21e4196834d0ae2)) (q (w 0x73c31b85470a7e 0x9d40db88850356 0x1634132893d186a 0x80442d886b0b1e) (w 0x28a20fec7ef03fa 0x6dc0df88850c6e 0x22724c5c58f0b1a 0xdfa44ec8990cee))) (q (q (w 0x301c27e82fd07d2 0x1ba41a7889d092e 0xba4100885b01de 0xa8c46282c5023e) (w 0x1fbc4358c4103fa 0xabc63c88989453 0xe5c2c887750996 0x21ac27d858b0742)) (q (w 0x28a449e4c5b8546 0x3d4100885b1316 0x9e40d5887918b6 0x1fbc221826501ba) (w 0xbfc60b4a2983fa 0x125c60384fd089a 0x20d41928c831132 0x204c2c083971452)))) (q (q (q (w 0x1ba402281a90346 0x21e462d80f501de 0x99406e82790356 0x7f43f7844310d6) (w 0x140424b889c872f 0x24f4162898505d2 0x80442d88c51316 0x31041cb81fd0546)) (q (w 0x17c21cbc7ef10d6 0xba24c2c2550426 0xa8c46282c5113a 0x224244ecc4103fa) (w 0x125c27e83fb15c6 0x231416282e9113a 0x21ac62081fd0546 0x11241b284fc913b))) (q (q (w 0x151c47a832d13da 0x1e5c44281cf0c6e 0x227449e8c35036e 0x16042c68397106a) (w 0x80442d88130b1e 0x26e21cbc7ef10d6 0x6d443c85c90aee 0x7dc06e80f913d2)) (q (w 0x28d23cbc7ef0b1e 0x21e4409c1ab0a16 0x22144c58797025e 0x212421c858111c6) (w 0x1fbc100885b072e 0x226462e852a8b03 0x1dd443c82af0c62 0x3e407b89e9036a))))))) (q (q (q (q (q (q (w 0x162c2c881f701ba 0x7de3f782a30b1e 0x19ac44884891635 0x164461286810c5e) (w 0x52a2c7c86b0b16 0x13d40928165016a 0x1f416e867b0dd2 0x22443a885ff00ee)) (q (w 0x13f41f483fb07fa 0x60c53281210912 0x163c44c82af0eea 0x16342c0883503ee) (w 0x23142c583a1073a 0x7f4151886b09f6 0xe5c42484390fde 0x17a05ac20110b6))) (q (q (w 0x80442d80b504ca 0xc0c46f405f8fde 0x5963168524816b 0x17ea0fbc0e90d19) (w 0x16342b5889115c6 0x17c2a488c50b16 0x13c5ce405f912a 0x10bc457846703fb)) (q (w 0x4241604201819e 0xe5e535844a85bb 0xe7637a830f1689 0x129a1d0c4790c21) (w 0x2ee4233438b8716 0x162e2488ac68b03 0x195a2c6c6e10595 0x17ac447458f8c7a)))) (q (q (q (w 0x1b8612582e88b23 0x77a320c6410c21 0x1b040df8c3d174e 0x782374c69317ca) (w 0x1b6a3a8c1df174e 0x8240f7c2b303de 0x1dd633f88f28db7 0x1e5e2ba841f06f9)) (q (w 0x1fdc26f81070f05 0x20d645787ef8fce 0x2126182832f1801 0x101242dc68111ed) (w 0xa54308440584ae 0x17d42f587f090d7 0x2c9c17483cf07a6 0x1e0c16082d513f2))) (q (q (w 0x164c3098b330206 0x2b640c182bf0cce 0x1fdc3b086430cee 0x1224067830b0fea) (w 0x22bc2178467009e 0x1aea2fac499092e 0x17ac0b7829f0e3a 0x1c763218b5e8d77)) (q (w 0x1fd43fb87e90ec2 0x126424b84890bea 0x113422788350fda 0x8455945f5885e) (w 0x8401481e2906b 0x16242c3861090f3 0x22162ba8b628b13 0x22461e783d30bd5))))) (q (q (q (q (w 0xbfc1c748958b26 0x227612686c89133 0x148440182130565 0x237e18681e2918b) (w 0x262e20f857706f9 0x78c4dcc0b3043d 0x33c104821113db 0x289e1818a268423)) (q (w 0x28a645688ab126d 0x28d64fc86dd0565 0x2d6a559c20903b9 0x2b8e2b885cb0a1e) (w 0xcbc19a87010321 0x1d420180b2968b 0x1902059c1e10bda 0x19061978b450e02))) (q (q (w 0x2d6e12a824f0d91 0x1c0a5afc3b3053d 0x22725d3c4a10922 0x87c0ef489d84a6) (w 0x1a34364889d0452 0xa9c6394229819e 0xe2e1c3838a980f 0x100c60bc0af04b1)) (q (w 0x100c20285ea8807 0x10164dc81e08807 0x33c0dd822903b9 0x2f94329838a8377) (w 0x11243ff8b691006 0x2dcc38680e901ce 0x101606784049373 0x309605785eb04b1)))) (q (q (q (w 0xeb442481910741 0x23d4226844f0356 0xcd421782650b12 0x31060e7836e8743) (w 0x6e43644c5b927a 0x113c1d68a6a98bb 0xe2c1cb4c63889a 0xa54388438b870e)) (q (w 0x1984295439788f2 0x6a447a4c738c5a 0xe846314c7781d2 0x31dc349842f13d2) (w 0xea414b8c5a8743 0x112423c84a70e22 0x782253c0e70e1a 0x140dc893d0456))) (q (q (w 0xd8417f838f0c7e 0x10bc0d284a70896 0x78a17fc32f04ca 0xacc225820906c2) (w 0xbfc13a8295072e 0xbfe0738265085e 0x2e9c31d88990895 0x162460a861105fe)) (q (w 0xcbc36c842f04ca 0xd864da81e285ff 0xd840e9830d06dd 0x16940f58a850b8e) (w 0x2e9c54c8213118a 0xc0c4a48c8f0ffe 0xcbc19a82ff0356 0x1c8421782650b12)))))) (q (q (q (q (q (w 0x1a3436c82c10e5a 0x4241d080e718ee 0x1c341c542ff8206 0x21c059430d8582) (w 0xed41d484048167 0x8c411b80b306c3 0x1a3435082c10e16 0xe2e067868b0d3a)) (q (w 0xd8430885310165 0xe2c0028099052e 0x1a84160870b0b12 0x1a2c34e868d0d46) (w 0x2ce0678be5037e 0x30921b0c0870805 0x14c41b083b50752 0x1404c82970c22))) (q (q (w 0x2d7c059895503ae 0xb04390870b0b12 0x6fc36986a30d42 0x1a3435c817117ca) (w 0x8d404c40b3819e 0x184429885ea8133 0x14057829704b2 0xec4202895503ae)) (q (w 0x112c53583a7075e 0x16240d281710166 0x6fc36986b904ca 0xc345f28c350132) (w 0x1a34351842f01ce 0x2a141144099819e 0x2640ee82750412 0x33c1868be5037e)))) (q (q (q (w 0x39c21782650b12 0x2be06789ec8133 0x17ac05781d3182d 0x2a1414a86110a26) (w 0x84404382b303d6 0x5c418483d307aa 0x9d42258be51772 0x2640d589b91262)) (q (w 0xb0437e842f04ca 0x1b6436986b90d42 0x26607380cf0d1a 0x21c31e8c5d0809) (w 0x6441c383d50c22 0x1a4c2c48be51772 0x1a3435082c10dfa 0xebc32d40b3819e))) (q (q (w 0x2e9c5b0844b03d7 0x8ac36442118d1a 0x18440e6863d127a 0x84419d81910166) (w 0x9942c481a504e6 0x33c349868d085e 0x6ec059421181ce 0x9d415382ad0452)) (q (w 0x9942c481710422 0x33c34686b9085e 0x8a405740b381ce 0x21c153817107aa) (w 0x9d41f38be51772 0x6ac4dc89310f72 0x39c17f80990166 0x1bf435086b90742))))) (q (q (q (q (w 0x162463b82c10d1a 0x40c067842f04ca 0x1f4204cc109020e 0xb043968be50b4e) (w 0xa1c14b8610815f 0x9ac0e685170167 0x2f9454580ae82e3 0x119c04c87ee815f)) (q (w 0x4e204cc8af085e 0x128c217858b0c76 0x1b240b887b48273 0x2a2c12a85850bce) (w 0x1a345f280af0fa2 0x5c63048654815f 0x1c7444b4211850e 0x8a644d877310ee))) (q (q (w 0x9da11acbdf0895 0x2124134864110d6 0x162217fc42f168a 0xbfc227430984ca) (w 0x122c24a89f916e6 0xc2411a832f085e 0x22bc233804f019e 0x125c11a42ff885e)) (q (w 0x8d6217846705fe 0x16243088a290321 0x69436e82b3052a 0x9dc13c86f50de6) (w 0xe0018269061e 0x11240018c7714d5 0x119c027893f019e 0x122c11a88af085e)))) (q (q (q (w 0x2c436f4003892a 0x9d449e8087039e 0x1c441cb829703ce 0x64413281070c22) (w 0x1a4c45683cf07aa 0x31434686b90d42 0x21e0678467009e 0x1c441cb829714c1)) (q (w 0x21c0c882650c22 0x1a4c11489f9115a 0x113c06280e916e6 0x122424584950006) (w 0x119c027893f019e 0x13f2001c8af085e 0x3140748a6b074e 0x33c001844d0896))) (q (q (w 0x22bc2178467009e 0xe72001c099046a 0x3a45b983cf074e 0x11342258a6709fa) (w 0x13c11a8003092e 0x33c21788af08ce 0x20243f840038132 0x21e3fb87e90fea)) (q (w 0xf3c1e986bb0a05 0x95412b8a191862 0x119c08381bf010e 0x8401481e303be) (w 0x10bc45782010002 0x112424a848b019e 0x122411480030bea 0x604c8499092e)))))))) (q (q (q (q (q (q (q (w 0x1ba427f816d043d 0x33c5358387074e 0xac027820117be 0x22bc062844b08ce) (w 0xc2fa8099085e 0xac0fe40018002 0x10bc457844b08ce 0x1b641594003819e)) (q (w 0x84c13482670d1a 0x9e413e84970616 0x33c226844f0fbe 0x5ba043c1ab127e) (w 0x140c2f78257020e 0xf3c1e982130b4a 0x11244fc87ff1006 0x2dcc390893f092a))) (q (q (w 0x384067868d0d72 0x22bc027808701d2 0x6ac53c842f08ce 0x29c00580948163) (w 0x80c09388ed0296 0x1c14130825d0f86 0x1e4c3b882d5150e 0x2bd2053c05f110a)) (q (w 0x1ddc51584b3098e 0x1e2416a86f083fb 0x2a1444e42299062 0x29c114423583ba) (w 0x293c2598982814f 0x29c3be879f0e0a 0x221444540a783fa 0x29c45488a11416)))) (q (q (q (w 0x5bc0568235036e 0xa8c1e684ff02ce 0x24c413a8be51772 0x14445518265020e) (w 0x374196893f01fe 0x1a3435c8b730dfa 0x21c07480e1019e 0x29e423388af009e)) (q (w 0x2c422589490356 0x29e000842f0132 0x2ee410f88df0f69 0x252405384fd0802) (w 0x38407481ab0162 0x21c5b987210dfa 0x13c06780990002 0x29e457842f08ce))) (q (q (w 0x6ec1c782a70b15 0x13f42d083cf1772 0x125c3dc8a171292 0x2dcc07086fd014e) (w 0x119c027808701d2 0x10bc0d588af14f2 0x21e0008099019e 0x1fd4053cad90fed)) (q (w 0x80453985930ec2 0x404c84890932 0x30f2058c0870bea 0xf3c5dc821f015e) (w 0x1bf428084fd02da 0x112c18582010582 0x26406780b11292 0x21c2fa80c50002))))) (q (q (q (q (w 0x22bc2178467009e 0xc2c09c8c02815f 0x299c225800309fa 0x13c05784970f72) (w 0x10bc45780c508ce 0x17d40008099019e 0x11c0ef4001810e 0x21e01c821c8007)) (q (w 0x1a0c43940998a56 0xaac13e40af8cee 0x172c61940b1834a 0x143c2e58c2a8273) (w 0x7f644781bb8c66 0x28ba100c5710a45 0x6ec3f8421d8206 0x8a63f487f70fd6))) (q (q (w 0x21dc44d81fd1105 0x8d615f876083fb 0x31b214ac5b70369 0x143c10042978b26) (w 0xace02f82ce8403 0x247a101c05f0405 0x17c16642cf80be 0xbfe02f85be859b)) (q (w 0x24ca15cc05f0571 0x17c4d3430b80be 0xd8602f89fa861b 0x240a008c05f0021) (w 0x17c50d438780be 0x5e02f80168717 0x206a00dc05f0035 0x17c4f8439780be)))) (q (q (q (w 0xe8602f8a52873b 0x2c7a1d4c05f15dd 0x17c55e43b180be 0xf5602f8b76876b) (w 0x2fa2201c05f159d 0x17c510440580be 0x129e02f8bdc8947 0x184202fc05f1325)) (q (w 0x9ac05944ff84d6 0x144e135886a8167 0x6ca28bca67112d 0x6ec3e14531841e) (w 0x6743df87db0f9e 0x171c12785f08b7f 0x18f427f45e78bd6 0x17d609e865a89ff))) (q (q (w 0x19060d1824b03b9 0x1a760c1818d0ed9 0x782350c0110f4d 0x1a4436b46a3808e) (w 0xf2460785ba8d73 0x6c39746bb8cd6 0x1aee35d81548da7 0x4400d80170e6d)) (q (w 0x19f433d886c8daf 0x1b7e31e86b88dbb 0x1ba600d80170d41 0x23aa37ec0e70d39) (w 0x224021470b82f6 0x1c3630482748087 0x1b4e00880170da5 0x1482388c70d0cb1)))))) (q (q (q (q (q (w 0x49c101471d8b2a 0xae40aa814f011a 0x1fbe30d89c28f73 0x7240dc5d30bfd) (w 0x2126008801b002e 0x2352435c63b08f5 0x12643be48998c5a 0x235605080b8918b)) (q (w 0x306a46fc5c50bdd 0x83c13a48eb860a 0x240e1048c8c91db 0x286248fc3a905d1) (w 0x150a498c0210056 0x17542ff49338a12 0x264e27288169293 0x80a4d3c67f1219))) (q (q (w 0x5f428349b58b6e 0x198c1c883950776 0x71429b417d904e 0x166c61145c58b8a) (w 0x270e08687a69373 0x27b625684bd0035 0x27c62d583150a4d 0x27ee26884db102d)) (q (w 0x132a50dc4ed1325 0xd2c00b4a2188fa 0x28be19684669453 0x14a248dc02d1235) (w 0x23e230fc6130c3e 0x298a248c4a10922 0x294e14584a1845e 0x141a2c0c58109f9)))) (q (q (q (w 0x10543014a618832 0x2a6626888169517 0x1132094c1290299 0x71c5fb4abd8ca2) (w 0x2b3e284853e838f 0x2bbe25584bb102d 0x20e258fc3e906cd 0x28aa5afc86f1366)) (q (w 0xa8c0aa4b77898e 0x2f7610681ee9773 0x113a5efc0e70ef9 0x1741ab4be58606) (w 0x2fde1fe89de97d3 0x142c601c1ab0a39 0x305e28682b2982b 0x19c260dc2bf11a1))) (q (q (w 0x1d7c1b082b30bb2 0x190c15e82bf0ee2 0x190c1f186709847 0x191c51c8386984b) (w 0xba41c5825b04be 0x23ae17688ea9473 0x1ba2615c0b11029 0x1c3ef4c5b88fa)) (q (w 0x1734279400784fa 0x318e2d882b298bb 0x239a63cc21b0369 0xdaa641c6f118c6) (w 0x23043cd4c89865a 0x1bc4646c2c505aa 0x323e00087f3114e 0x3740738ad30ef1))))) (q (q (q (q (w 0x229c16a8c2495a7 0x205c45781070f36 0x24fc3bc84b3098e 0x324e000842f0fe6) (w 0x60c64987ad1455 0x10bc49f8779057e 0x1fcc0d5851104ca 0x2b4c13c47ad8002)) (q (w 0x323c3d6886f031a 0x6ac28882651112 0x193446e80010fe6 0x11f440b47ad8002) (w 0xd8447388d1078a 0xacc6238c250bb2 0x143631687d30a1a 0x1eb443e8889114e))) (q (q (w 0x432688dd0002 0xc9415e81608f5b 0x148c292804116ca 0x143c31685a90ae2) (w 0x1eb431988a695a7 0x14323d6c0011112 0xa54294450d8c66 0x17ea14ac62d0a46)) (q (w 0xec42e586f118c6 0x14a4518889e8a53 0x193446e88a70a1a 0x22243e987ad0a92) (w 0x2d962b6889e8a1b 0xc5425184090c05 0x149429186450752 0x318e569880a8947)))) (q (q (q (w 0x15943df862d1709 0x2e162a4819b0342 0x128a647c56b0eed 0x18b44e687b10c46) (w 0x159444044a38b52 0x2e1425185291927 0x228a631c54918c6 0x15ac2df4c958ad6)) (q (w 0x4417a8294992f 0x309423e80170036 0x239c1e28c97182e 0x143c64a863311a2) (w 0x318c4f085110c5a 0x16a44404c638a92 0xd842e785650bf6 0x15245c283a90a52))) (q (q (w 0x17646234529856e 0x325c60b83610b9f 0x14a44f08c950a22 0x23f2294c44318c6) (w 0x273415b83610752 0x24ac2b588870b52 0x223432187c30a92 0x14a628687ad0a52)) (q (w 0x1fc247ec5650fd1 0x19dc64a4b858ad6 0x15ac4434c478d02 0x143462387ac98c7) (w 0x92c34c450d8a52 0x41c3cd817b05d2 0x99461a828b058a 0x11a2294c1bf0fe6))))))) (q (q (q (q (q (q (w 0x286c3cd47ad820e 0x18b447385b50f5a 0x10bc453852910fa 0x227c251887c8f5b) (w 0x15243e985550aa2 0x237441c850d0f5a 0x156400047ad8c9a 0x1eb628687ad188f)) (q (w 0xa8c64cc0e71175 0x326e3f982bf0ef2 0x1eb62868c470f5a 0x239c46883c51435) (w 0x1e6c294887d0c5a 0xcd4217846b020e 0x1eb428688a70ab6 0x14a632688dd1936))) (q (q (w 0x1eb429485570001 0xacc2e7450d8a1a 0x128a294c361057a 0xb3448f44a38aee) (w 0x4400b87268b9f 0x1ec41d447ad8036 0xd261a48c5c8f63 0x2d5248fc3151275)) (q (w 0x1734527493b81fe 0x16c41014b558b96 0x326e2ba883898bb 0x2a325abc5cd16ad) (w 0x12cc3354a8d8aa2 0x15c459b4c9d8c8a 0x177e2ef896a993f 0x1d32650c3f10a05)))) (q (q (q (w 0x191c4da474d96fa 0x16d42638662936b 0x139427687ac9947 0x329e1dd8826994b) (w 0xae433389b50cd1 0x177e61285de8573 0x14aa4dacca70cc5 0x1ac4a84ca78436)) (q (w 0x31962e18c649953 0x542655c1a504e9 0x3d44b24cad844a 0x32be243813092cb) (w 0x28f2658c06b03c1 0x3dc5a74a3d8076 0x2a9631b8aa4969f 0x27c2659c1330e15))) (q (q (w 0x15d41a449f18aee 0x2a861d68aa08693 0x2cd25b4c55116d1 0x15d45ab4b358abe) (w 0x328e3168ca296af 0x29d2497c2f1125d 0xbb45354a758416 0x30f62ac8c3c94d7)) (q (w 0x87a62bc56718ad 0x33c5ce421f819e 0x308e33b8c22973b 0x24da15cc62d0571) (w 0xbbc61842ed85da 0xbce1798b4485df 0x319249bc5831371 0x7144aa49b98b0a))))) (q (q (q (q (w 0x25562a88c14838b 0x2aaa5a2c92f16c1 0xabc60c454f8a9e 0xbce2c382f29557) (w 0x2d861fa80711801 0x199c334864718b9 0x10242ea8600982b 0x30661628c348bab)) (q (w 0x30c632284ab02f9 0x17b262ec6230cd5 0x101c0084c658426 0x2d841b54cb58826) (w 0x239a5b0c56d06ce 0x13441ea4a45948a 0x2a663768a98996f 0x2d7c54c84db15dd))) (q (q (w 0x48233ac86f0cea 0x39c3b74a9980fa 0x6c3504b5f8fd2 0x136c350c4d1072e) (w 0x22de45b81549973 0x223265dc56b10d9 0xedc1924cbd8ab2 0x86c613437186e2)) (q (w 0x219a65fc50f193e 0x15343e148e991d2 0x172c4ed4cc18f7e 0x276e0ce81a10fb6) (w 0x5c00d801105f5 0x1f3c2ae87be9987 0x2b361878acc998b 0x2bd24e1c1111385)))) (q (q (q (w 0x6ac0034cc789a2 0x209e3228826800f 0x172414a803d042d 0x332628785730632) (w 0x1162665c52911a1 0x96c1c34ccd807a 0x208c4614ccf85d2 0x1ca2411c62f0c86)) (q (w 0x3c00a875f098a 0x9741744cd18032 0x1fc43ef887a99a7 0x160421a8a1c99ab) (w 0x15943ef4cd789fa 0x22407d815499b3 0x12ac25d8b4899b7 0x143c2b985c899bb))) (q (q (w 0x33861ed80be99bf 0x338e25784c1102d 0x2c2658483d90a8d 0x339625784c11091) (w 0x12fe25b84bf0ed1 0x339e15282ab0d99 0x266421a8b350e05 0xedc1934b3588d2)) (q (w 0x33ae133827699d3 0x338a4b8c0f312e1 0x33b63198ccb184a 0xbd2677c3dd0a8d) (w 0xc7c1d180170036 0xbf44014cf18646 0x160d2800499e7 0x230267ac0cf04ca)))))) (q (q (q (q (q (w 0xe542784cf7858a 0x13043744cf98722 0x10d42344cfb895e 0x1a1c35280ec99fb) (w 0xa413a4cff819e 0x10dc6224d0199fe 0x1ee60ba87b89a07 0x23e2682c1b91279)) (q (w 0x3e43b24d07893a 0x26c05c4d0981e2 0x27604e80b69a17 0xd8416f8a3d084a) (w 0x199c5f588251992 0x5c322843b1862 0x1a0c28386ed0f42 0x47c08e8731002a))) (q (q (w 0x3c425b862f08c6 0x33c205bc0f701f2 0x12dc34184610dda 0x6345b7843b042e) (w 0x209205bc873016e 0x6c1d182f905ea 0x1d0c20c80170022 0x12dc47985070dda)) (q (w 0x85e0c6811d8cfe 0x265c50640b7816e 0x374507467f8356 0x18bc00388030e87) (w 0x200c389827c932f 0x191c2d885ce8e27 0x1a4a2e7c6670cd2 0x21ca51ec0df01c6)))) (q (q (q (w 0xc9c41240b7816e 0x28f651e8ce697d7 0x327a4d4c5931351 0x2dc4284cc98c5a) (w 0x9945064ce78a1a 0x15dc06c812e9a1b 0x36631785a90632 0x30920d8c0e30361)) (q (w 0x18cc29487c1191a 0x9a453b4c8d8fa6 0xa8c13a826984fa 0x7042c983af14da) (w 0x143451281ab0f6a 0x343e4f28c7a944b 0x12bc688c43b08ad 0x16d44614d138c5e))) (q (q (w 0x13b457a84c11a2b 0x21ec18c8d131a1e 0x343e1ae862f144a 0x13b450d8ce31a29) (w 0x3456078873299c7 0x320a68bc2ab14c5 0x41c63d4c838a52 0x273452d879098f7)) (q (w 0x26b43c44d198546 0x22ec3c880dd01b2 0x15640df8d19141a 0x3466132864318f6) (w 0x28f44e68c0b10e9 0x1268dc8830546 0x346c45d827501c6 0x293468181b9058e))))) (q (q (q (q (w 0x28243c98b3d1182 0x9943218d191106 0x31ec3ad4005819e 0x1659d80050ee2) (w 0x23444e684af1569 0x282658286430c5e 0x139465280d91569 0x282415188bb01ba)) (q (w 0x13b4582862f144a 0x3662ac81bf135a 0x2c1406c84e50dad 0x13c2002c00509da) (w 0x3662578661129a 0xd5a330c1ab0f69 0x276c2a3857507be 0x1ed600a819d0342))) (q (q (w 0x282631985cb1906 0x2896002862f08c6 0x16a465fc571197d 0x346e506887c9a33) (w 0x18bc26281770b9d 0x1f4c3178cec9a3b 0x347e083846c99db 0x31623a1c7430ffd)) (q (w 0x182c4e3455b8ab6 0x159c0f149c7885a 0x31ec3c14d218356 0x18bc2318a090fd6) (w 0x348e27286e89413 0x34963f88b0509da 0x17e15e82b300bd 0xe8c693c43b0c55)))) (q (q (q (w 0x2432694c19f0342 0x13b406c4d2b8c8a 0x12bc16f8bff0ba2 0x2c144048a6d1222) (w 0x47206cc5a90c5e 0x3644398b4105c2 0x1ffa06cc5a908c6 0x189422b42e185fa)) (q (w 0x14ac637845e8ba3 0xd841d489489683 0x6fc2f14949856e 0x6b4183851e8bc7) (w 0xd8460a4c6f8ace 0x12bc2608bfe982b 0x18bc01f8bea9a5b 0x283c5b04beb896e))) (q (q (w 0x26bc5cb80dd0b86 0x9940df8a4d1176 0x219c4348805066a 0x234415187bb1996) (w 0xc646894a0f8c5e 0x10ec23b8a0f105a 0x1f9c46185b517fe 0x1e3a507c8731a5a)) (q (w 0x994145810709da 0x18cc43387e7037e 0x21b465d8a0f184a 0x283e43987bb182e) (w 0x26d4697c18d1169 0x34c625b862f0c86 0x2092699c67f10f5 0xe8c008801b05f2)))))))))) (q (q (q (q (q (w 0x16d4268839719e2 0xbd422b4d359222 0x3c43d083a3002e 0x141c618862501f2) (w 0x18bc0c6817d08c2 0x1dc04e417d896e 0x12dc3bf409d873e 0x30c6310845e88c3)) (q (w 0x5f625b877f02f9 0x26d43d0862517d5 0xbe24dac4b70c5e 0x23043c54beb8746) (w 0x34e606e8a2a9a6f 0x29da409c1bf1025 0x9f430780c71156 0x164c53682a3141a))) (q (q (w 0x7045b4851d075e 0x31e286850b0356 0x2894504cd251411 0x29e44094a258bca) (w 0x29de2a688138356 0x28f44e384c50ef9 0x230408382c908d2 0x37453c80cf0c5e)) (q (w 0x6ac4f48a0d0f3e 0x271e1328a4d0aca 0x173c3be848914a9 0xa8c317817b1a3a) (w 0x33fc36d88788b9f 0x28343ed85ce8db7 0x173e13289c713d2 0x29dc2e78ce710cd)))) (q (q (q (w 0x173e5128881144a 0x173e2e78a250fed 0x2cba4e3c49d0a09 0x289622d8121087a) (w 0x2892504c5e51411 0x43417a4a25983a 0x307451284590222 0x1f9c0638866821b)) (q (w 0x2a340e68708944b 0x3dc262810c94ef 0x252419a8b1e821b 0xbf418c8cf1107a) (w 0x34645a0888d197a 0x188c3128645057a 0x202448688f70fb6 0x1402404c5a90c5e))) (q (q (w 0x32f64048b1f8912 0x18bc4738d190009 0x306444640058b52 0x17fc4a48b5505d2) (w 0x5b43ac8ab90822 0x143ed877d149e 0x12bc26285a90bca 0x32f40b388090982)) (q (w 0x1450487f6800b 0x2f4110802e800b 0x188c15e8c268823 0x20262d4890d11ee) (w 0x173a002c0050b9d 0x30c2002c00501b2 0xacc45d8b2701ba 0x20c05d40d98c5e))))) (q (w 0x17b41fd89f7105e 0x1704123823f0bd6 0x220406c83611996 0x18bc699867f0f7e) (w 0xeec2c989e10546 0x88c2dd83c10792 0x177 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,468395254383566855),(2,77380587593328234008092759),(3,77380587498686663618895892),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(23,515044718053547161499015979150),(26,990909025943101573),(27,66800826099900788803485832),(31,1098999269653364869),(33,59243416400319521383055493),(43,9076843046387410083975),(45,113260906135695),(47,9408979023553701060770),(50,64987179143083960426365063),(63,923348437818286213),(67,1351821),(76,9003074083391570215053),(78,4442283510990026350577335271522436),(83,1139540462862049332),(87,17249050720),(88,29140078272532),(89,53881573171238),(90,3837377677628765970468),(91,9372085527158064939095),(93,42041703731855336391999692851620094005),(99,5172640920339993937514858277429301),(103,67),(107,1466523),(126,64078972100322948356833412),(134,626471412212617199475164962973),(142,1139543211977121952),(148,66499000473372251483439244),(150,8560329692229227577479),(151,1031441426750709908),(156,9445881521099398504638),(164,126458200121478),(169,8117414156583860076684),(176,1153060606586691772),(178,9335115478367811158180),(184,68726725247027),(190,633902076238793720267974295765),(200,222108194734179),(201,218259904036963),(202,224307217989731),(203,216060880781411),(204,9445872500154369015956),(216,454892702778236933),(217,10773348927599370608644),(218,11544076420),(221,1148550411634647206),(224,544992186539368455),(226,57181517258799),(227,2150190453584585906418744278794244),(228,11678310534),(229,15436464295),(244,594282856124500891624589729940),(245,563000536124137532),(246,5192923330250267910396295674830996),(247,37480611392548597035008028),(251,119989023840511190087385094),(254,747659117976141924),(256,9003096605238333579460),(257,102266259734690),(264,563009333223735334),(266,8892402627796626940069),(267,139104395993301),(270,5838979091),(271,2656412220204165152772),(276,747659117640581172),(280,3355828239),(282,139100904914972),(285,77380144857966262831538351),(289,12483715218),(291,131957436235919),(292,71938096822548198350643345),(308,1703910595355922367403968960954374),(312,1144045712428351662),(317,138554573168781),(330,9335097462319832662148),(331,9003042556542897201189),(334,544759509646406076895413289100),(335,13429788191944442740780),(336,1022421581635739802),(340,68725651234845),(345,140200551743650),(348,77380587539282836839481501),(352,1842008532686258180),(358,105014904504479),(359,9445746390018014355616),(366,15089828501747421822980),(368,887268507200036917),(371,141297311711368),(373,80273342496835),(374,262473514794756239832910438404),(375,262474119257666047147497807878),(377,30226798351064124178899015),(378,887298196832829572),(379,896305396087570564),(380,950348591616016516),(381,124804368744580),(383,633901471333153050184327233708),(388,7181320245),(389,623995533130310267332200071364),(390,103915527094429),(391,11953940561512800755716),(392,11953940565911115702276),(402,954875284611965060),(403,1026932878649892996),(404,1026937276696404100),(405,1026937276964839556),(415,1139531666433941652),(416,12027664488512367419398),(417,12027736546106405347334),(418,12027736550504854511622),(420,1085494517682479270),(427,963883583378350214),(428,1035941177416278150),(429,1035945575865442438),(432,139100905914530),(440,954878033323925636),(451,633901773675207329297907171490),(452,9003056068993060733060),(453,102266460979345),(455,15053020595190753755202),(457,923326993851793540),(459,140202833707143),(460,932334193106534532),(462,9408947495607328972962),(463,986377388634980484),(464,539803519761609985081052635269),(465,119860593524899),(468,132503634845858),(472,1148550411634221218),(474,65894390187793823386845316),(490,1013429776953188487),(499,563000534513369133),(508,563003284902903825),(513,626471413061253001856599474333),(514,1013429776952729733),(520,515044718533180521813973803150),(532,1080987069898621072),(533,139653010866334),(556,120960574849172),(560,1153060607929000143),(584,2535563671855448907461402672087084),(592,3910993503941007040542),(593,77380587593330981982404770),(595,631425591254555267487008948396),(607,1139534415614607388),(631,5152286701149998147341654684778638),(633,1071984270166769830),(635,9408924972109419585698),(636,127008023060627),(639,68726054076475),(646,16979255381),(649,53881573187643),(651,16912310364),(659,1062977070777794724),(660,1148557008704086178),(662,9445872513900546457788),(664,10773389486384832880644),(672,563007134804648013),(674,563007134804615245),(677,508966138433806372),(679,495452590638293065),(685,6912925769),(704,807167736801550841577814425606),(708,7181320242),(709,68725584339004),(710,1765445692438200350),(711,68726724984891),(712,8854932610720404930640),(721,13429734148748914294828),(722,13429788193594314162220),(723,1648379043718479918),(733,1080994217999302828),(734,1135039063399170220),(735,89617714692196),(738,508963939410526255),(739,1648378493358686254),(740,8560320698775009566884),(744,1130537661654278340),(746,77380144830928721678827695),(749,74357498236005668643004591),(750,1144046262788341966),(751,633902378470275652120437309614),(752,1144046262788145326),(753,56631627538505),(755,110620881945345169050697806),(762,4612172457766893625365),(766,4169459613798484222000),(783,1112516666678870180),(788,9076870067985173766183),(800,97317852872742),(805,1148555905367113890),(816,544994935452770357),(820,1153060608667254972),(822,468430990793293846),(826,9408978976266580131912),(831,486445941139144757),(835,1751936540138848260),(836,436895898602283028),(837,1769950938648330244),(838,1787965337157812228),(839,414377898519330836),(840,1751958533056086060),(841,1823994134176776196),(842,3318039),(843,3984965149814021595204),(844,468429890140897318),(846,10805313564),(847,15089760920264280948740),(848,1148541613863698484),(849,468400752075923463),(851,2597141),(852,8449599694789079015572),(854,3252503),(856,139104663568468),(857,3350811),(860,32038784983802034472189980),(861,42041906573286160531337529889851154580),(863,3252517),(865,3350821),(866,1769972931565568044),(867,14352044320389790793794),(868,1783483730447679532),(869,14499618272979467206722),(870,1819512527466643500),(871,1842030525603495980),(872,33853833920188962826453008),(873,1135026966690889852),(874,3350833),(875,1035947774888738918),(877,168797668373308219157782227323025587585030),(878,141304357847136),(879,309522188201282710365987504156),(880,1153025970829262897),(882,508960089911697440),(884,119860593524788),(886,1153045214430617760),(887,3252549),(888,1148557009375518910),(889,3318085),(892,3252551),(893,3318087),(894,725132322269470741),(895,9261364524271848161428),(896,14942340130748496445506),(897,14610298737421724516418),(898,139104395829405),(899,544992186539229222),(900,544996034964398118),(901,10804772892),(902,67623992074276),(903,1148550408748392593),(904,563000534983155748),(905,66498778860209895488528420),(906,80273342496875),(907,1026900988382969956),(910,4612194982366663966756),(915,900800198816596040),(916,954843394345042004),(919,1134987379439861884),(920,139647775719556),(921,1080944183911415920),(922,963850593599782998),(923,1035908187637710950),(926,657604719426961424),(928,10133848102),(929,4949452701291341164199987632316437),(930,1080973871395962929),(934,68916188025306308254924816),(936,88255422205023813929861124),(942,1031445275242807497),(945,1044961021792911492),(946,1008886589873487968),(954,9335137992517053128864),(959,140752589652175),(962,125908377215123),(963,711649014467035166),(971,8892371098750475092164),(976,1153060607123661005),(978,103907406004260),(979,80273342496820),(981,309519165997544756919897989124),(982,981897982156275784),(984,77380587593330981109899426),(986,9076883582632683290787),(988,626464157218677831915835392145),(990,9002979499001624297605),(992,77380661434341676591579256),(994,307042076661112988414421516332),(995,68725181653069),(997,57181517570055),(998,4612231016111485501508),(1000,7382818917),(1002,56631627382820),(1004,563007134804353069),(1007,486445941139087380),(1015,75566903486297736943493277),(1020,9335137994716412084412),(1021,69218862368687170989236274),(1023,486445941139210293),(1025,468429891147628597),(1027,1085494518890438791),(1028,77380587606848380014993628),(1029,125357748330601),(1030,1031445275377049801),(1031,2150098844208105591415719610859524),(1032,53332488216605),(1033,57181517684789),(1034,262463237818372264577114210310),(1035,119860593524856),(1037,77380661380311125580972207),(1039,80273342496888),(1041,9445881522747256512685),(1042,1139534415078768836),(1043,633901773675297423283573186764),(1050,57177154953221),(1060,981897982155915292),(1069,1139543212245614780),(1077,563000537063768090),(1084,57177826041861),(1090,9408924972109151125670),(1096,508966138500735047),(1098,1067415241073745991),(1100,9408979014206778736828),(1102,1783483730447704081),(1109,56630687973449),(1110,56630687973455),(1111,5839167510),(1112,563009333223923780),(1113,4612194980716322824245),(1114,1148541614803255456),(1115,544753163818933820264635596944),(1116,56630687899670),(1117,4026966036),(1118,5838888982),(1119,4161183766),(1120,47832916992031),(1121,9445881522748330311893),(1122,1144000073769394261),(1123,9335178530960543547549),(1124,995412079304810661),(1125,8744711522236567945300),(1126,9445872512251077689564),(1127,495453140528439366),(1128,1148557009576755388),(1129,10805313566),(1130,62870599701049876713406600),(1131,14428831774),(1132,5771788318),(1133,17249050744),(1134,17247993976),(1135,4169432591649823129647),(1136,74357498236005668642955430),(1137,1040449725517078678),(1138,9003024534998502449353),(1139,9445881522748867313852),(1140,8486529217774857560160),(1141,262470492295739760873408970758),(1142,490925348289396781),(1143,116561051746388),(1144,990909029768831124),(1145,9445818456959310438560),(1146,3557064724),(1147,9445872508951536042172),(1148,262470492037476332793191841836),(1149,7933005284632488460420),(1150,125352446599220),(1151,1153060607593439420),(1152,1035937871297044532),(1153,29140413980717),(1154,716158662482231432),(1155,81919253839900),(1156,1044947826982305928),(1157,936845489248256136),(1158,9445872513900143747292),(1159,9445872508949925167261),(1160,1148557009039925461),(1161,10805313588),(1162,116559037857876),(1163,117658549485654),(1164,1153060607593250925),(1165,3136216737647807332357),(1166,1153045210403151953),(1167,76473561146694288360972489),(1168,563017030140600349),(1169,959379434061930644),(1170,905311496099233937),(1171,1099004217455689861),(1172,77380587570812985120686244),(1173,126459139006569),(1174,45633759518740),(1175,32039670540121858879045636),(1176,4169432588350818263045),(1177,9076843046385531273315),(1178,4026966052),(1179,309519165997544756919495245870),(1180,37783101313563761207377956),(1181,83018967064646),(1182,4161183782),(1183,436895898602479645),(1184,454917443333685301),(1185,1153025970023956541),(1186,9445818464106941382829),(1187,62128916783121),(1189,1026930671908069428),(1190,9445818464107209810096),(1191,563017029805252677),(1192,508960089106333704),(1193,4169432588350818664516),(1194,59380540940341),(1195,563009333223923732),(1196,4612172464368527114300),(1197,68725651431484),(1198,563003285440069692),(1199,4169419070955336572998),(1200,382843355278901268),(1201,900799097895395409),(1202,8117414157133615865989),(1203,53332018462749),(1204,10134151238),(1205,9445881522749001547966),(1206,3557081110),(1207,47833453740054),(1208,66498779238544706425299091),(1209,62870636653085369849487502),(1210,68725651243059),(1211,563000534983155732),(1212,1031445275242299525),(1213,67623992074260),(1214,7674732831760427630725),(1215,4868332964281059952614886513688712),(1216,139102516822173),(1217,66499000599473590939918484),(1218,508963937866719277),(1219,382838957232504861),(1220,562996686222671901),(1221,8892362091551220351172),(1222,563017031214735452),(1223,563017031214342189),(1224,9003056068993060806820),(1225,1148531168368648312),(1226,1098996520874180756),(1227,5192923322693485368542703294840885),(1228,14647106647829568995332),(1229,562997787881807901),(1230,9445818464106941358256),(1231,562996688168853533),(1232,69521647356559219467255944),(1233,66497856833787026402869393),(1234,631419243840446821342454792354),(1235,9335178533710396661980),(1236,9003042556540749717573),(1237,66497856833789775383339156),(1238,468430991934431270),(1239,60480119693382),(1240,9445746396615486808224),(1241,9445872500153832251552),(1242,633901773527669425848631042248),(1243,563017031214735420),(1244,279808000370424893023302664236),(1245,9076838540034976899143),(1246,117111142907997),(1247,4169432575156343152648),(1248,468430992672546863),(1249,87421308928052),(1250,936859236700323909),(1251,436893149487693853),(1252,66497856896837421320347796),(1253,126457259958377),(1254,9445872513900143747260),(1255,77380144830940816776732848),(1256,609139043659283615058012717222),(1257,77380661366797577248817318),(1258,887266306565939208),(1259,8781690634858913120422),(1260,9445872500153832145056),(1261,132506722295971),(1262,8892371100950437871782),(1263,468418346611146769),(1264,131956697145449),(1265,139654084034609),(1266,1080950779504418839),(1267,4058752127208035786790),(1268,6778429460),(1269,8560329696077853819015),(1270,1013431426018943123),(1271,1080989268317249641),(1272,1085493418036633764),(1273,1080980468465827889),(1274,42540427933790804778730348264128422098),(1276,123314344747336099095494722),(1277,140202833707128),(1278,9076870068535266418886),(1279,1026930674324283444),(1280,131954818097257),(1281,1134993975838171159),(1282,9261364533069014925476),(1283,4464621031974131597329),(1285,9298185943824139460677),(1286,55529364168754),(1287,5192923328738704825536527383396439),(1288,563012082606768181),(1289,851249056633888821),(1290,14315051745353585434628),(1291,4612172464368527310884),(1292,4169432588350818648072),(1293,140201424052344),(1294,123314603042287727034376258),(1295,1130538760830238870),(1296,1008927826794610844),(1297,53332421115933),(1298,42374274419458177992005861787503951959),(1299,633901769136772302178475384885),(1300,981896882443313287),(1301,5192923328738667914020240177209492),(1302,490942942623146004),(1303,13355376722),(1304,15301746793),(1305,53332421550148),(1306,168797668231353642107220548741203415629852),(1307,53332421550112),(1308,42540427918934314938552621390523269265),(1309,1148536116305559672),(1310,262463237855265752723526688774),(1311,57181517660230),(1312,57181517684806),(1313,7674777890300112208007),(1314,77380661434362020106969276),(1315,58281029312565),(1316,1139527817807634633),(1317,118211191496824),(1318,5838880775),(1319,139652608147660),(1320,9408924948467973095583),(1321,32038858784288028546547734),(1322,436899745483694101),(1323,62129588469840),(1324,77380661380308926490812592),(1325,6913040437),(1326,16912310332),(1327,37783101295547713162223652),(1328,9445818456959310471328),(1329,3910993503941141299230),(1330,544758000333995134207485255828),(1331,8389484636),(1332,68725651243067),(1333,30225949719762040749342724),(1334,1148557009576886460),(1335,9445881487010175377565),(1336,77380624248099210145284112),(1337,486445941138825221),(1338,37480832969660160073408558),(1339,4464607521177263185969),(1340,58830852235300),(1341,27491079413798),(1342,6912622614),(1343,68725651152941),(1344,5192923329947888899567644306800796),(1345,941309501624598536),(1346,4094124070),(1347,9408924948467973087389),(1348,468430992672219143),(1349,77380144848956864352297136),(1350,59380540940324),(1351,138552894521374),(1352,11953868506667541897220),(1353,4058752127208774099017),(1354,77380661380308928101482672),(1355,486445941273698372),(1356,720658413684662405),(1357,1144037464480522398),(1358,262463237744553761985037221892),(1359,17249050736),(1360,3431418694817707868166),(1361,17247993968),(1362,1071983720276877513),(1363,9408924972110828986569),(1364,9003002018100078477460),(1365,68725181423645),(1366,3837359659931050491912),(1367,108312969494662),(1368,37782769240639187515318308),(1369,468407899371388964),(1370,1026940575633997924),(1371,1040449725718405270),(1373,623995532539951397781544075412),(1374,4612240007916302082068),(1375,4949452701289053749911101880475718),(1376,2271899778577775274351287710793772),(1377,12064648055249806393410),(1378,2150187984959095415146879673450502),(1379,68725651497020),(1380,77078097884011393944461478),(1381,981902380337037398),(1382,802215371997027567726993408004),(1383,9076870068535265902691),(1384,3837377671030823256069),(1385,77380587593332083373277384),(1386,6913040463),(1387,77380661380308376600780976),(1388,1148557009039884445),(1389,927837191354343567),(1390,8892371093253386739848),(1391,1085487370991116408),(1392,1085491219550249117),(1393,1148550411634647238),(1394,139652406370436),(1395,118211727753246),(1396,118210922348574),(1397,906206264896267624863181963310),(1398,4612194982366664065072),(1399,1139534415615606904),(1400,9076838533990616055943),(1401,37783101295547713162223684),(1402,1080983771162443888),(1403,68726725247067),(1404,9076843046387410583686),(1405,594281344819589377503037358216),(1406,1044949476249747589),(1407,7674750867053080666247),(1408,7564070402610823307400),(1409,66498484090639526938181777),(1410,9445881522748665798861),(1411,1648378491747811367),(1412,5152341178370925285346085134778534),(1413,71637415128354257066598598),(1414,277331515718200808123054522372),(1415,64987548235618360952504452),(1416,463918595878494230),(1417,56628204453895),(1418,3837386691975785865248),(1419,77078097884011393944461510),(1420,981886983952621719),(1421,62128917282889),(1422,68723033743380),(1423,14831853600),(1424,3837377677628094857224),(1425,1035941177416278153),(1426,68725986557981),(1427,1148557009711120574),(1428,62128917127200),(1429,57430433512784046031290513),(1430,4169450606599229276177),(1431,7785431311700773118084),(1432,126457260597382),(1433,5839167519),(1434,2292174759029554288583437671645188),(1435,9003074085041173471396),(1436,1108003720128938134),(1437,140204712829085),(1438,5838782486),(1439,9003042553245503996105),(1440,4949492320208892375100748774015148),(1441,454914145604149268),(1442,170158797759864815615706548080821821030404),(1443,75566940623003906559590578),(1444,981901280825409620),(1445,67076786634805),(1446,990909029500035205),(1447,86321663098964),(1448,139104060448925),(1449,563003285440184388),(1450,1085498917339742412),(1451,9076883578784056991945),(1452,9408884439714182586569),(1453,1783487581959700529),(1454,589329584920792348176835461254),(1455,1026906483659022357),(1456,18777495598732707600222072009180463110),(1457,9408924972660920205478),(1458,131949449257033),(1459,12818202646),(1460,56631627382837),(1461,1153025970829394077),(1462,140752589652176),(1463,1139534415078768788),(1464,1040449725517054102),(1465,15089819494550180372486),(1466,69218862391226615509000252),(1467,5192923328738667846466245766652052),(1468,1108003719927685270),(1469,5838979094),(1470,905310946343420049),(1471,1098995421161300116),(1472,1013427027905642644),(1473,37783470230429187420225597),(1474,131949516365876),(1475,1108003719927357575),(1476,81917643235378),(1477,712771),(1478,1139528917520589001),(1479,139102651064477),(1480,8855432568010047725680),(1481,562979093835128852),(1482,1098999269652856979),(1483,5838782483),(1484,716158662347989127),(1485,87970057216021),(1486,1918587497101152796676),(1487,1031441426146295955),(1488,87970997764105),(1489,563017029805056045),(1490,53331682910225),(1491,119688268305299409180672066),(1492,936859236700815493),(1493,8781695141207319584934),(1494,72845344589573134576918664),(1495,436899746289025041),(1496,53331213148177),(1497,932355637073445000),(1498,932355637073444999),(1499,1008927826928844958),(1500,8117288054694178029629),(1501,212945636320730510279267368964),(1502,3837377684775725768740),(1503,9408924972111030313161),(1504,8560329705974398500998),(1505,1153054010859290829),(1506,5192923331761572848961157552636076),(1507,711654512695975969),(1508,1031442526463664276),(1509,1080973868241920017),(1510,9335178535359059173437),(1511,14831853648),(1512,981897982155816976),(1513,9408852905169599955030),(1514,563003285574426644),(1515,77078356016817483318739016),(1516,4612231016111485394997),(1517,589329584920792349826102902918),(1518,37480611392548597034950684),(1519,1144000072963760149),(1520,20605326119329653072614739004164243522),(1521,10256777048638680711186),(1522,454910297112125460),(1523,4464566973385440542788),(1524,963883583378350223),(1525,65894242622850078675615876),(1526,1022438075987951764),(1527,6510190624),(1528,17614238560735380151456110419145769004),(1529,86321663099000),(1530,1144037465487163550),(1531,468427692459982865),(1532,1652857348336697348),(1533,1026938368556441637),(1534,9298059812248247607377),(1535,1008926177124515936),(1536,262470492037476332790507159556),(1537,486445941139456053),(1538,3837359664329499680836),(1539,68723436593188),(1540,9445588753034396278929),(1541,55528894382100),(1542,77380661434355422500454590),(1543,8744747577974843482260),(1544,1153051809486839968),(1545,139642003669012),(1546,77380587606848379209236642),(1547,1148557008569884834),(1548,12818636853),(1549,1148557009576755357),(1550,120960574890117),(1551,8117526773515532419205),(1552,9076870067985174806567),(1553,9408979023550210687004),(1554,9445881522749001294014),(1556,9999654948),(1557,262463237818372264576107577350),(1558,468429890140897288),(1559,9076870068535266394247),(1561,9445881521099197178046),(1562,6912720949),(1563,9003074083391569174565),(1564,436899746758762513),(1565,896282853213249574),(1566,66527366086664),(1567,468414496642465809),(1568,3837283095438514511909),(1569,9999712309),(1570,5839142931),(1571,66527366406229),(1572,60150036978055297937506438),(1573,1139534415213011140),(1574,3394583752918373408805),(1575,468429893160902701),(1576,56631627259952),(1577,8707908163813708046500),(1578,212949263467218831024366600196),(1579,463926292661215285),(1580,57181517570121),(1581,121509860966452),(1582,9335151509363719110844),(1583,68726725238869),(1584,4990042279903893563866238705385620),(1585,1080990362527146086),(1586,4169459613796068098093),(1587,563012082741321781),(1588,309522188201359284755134529580),(1589,1035941177416278159),(1590,9003074083391570214949),(1591,55531914469381),(1592,103907406004244),(1593,76473007717346079250292900),(1594,468429893161099269),(1595,5704687621),(1596,12684927108),(1597,6912925727),(1598,68726724976693),(1599,508967238012370989),(1600,436895898468458528),(1601,77380661434358721370972322),(1602,12684795957),(1603,1031445275242373253),(1604,896273505350877192),(1605,56630687711263),(1606,633902378470208083275236958261),(1607,1080949680596918300),(1608,14647106643978392584196),(1609,139653278539881),(1610,139654083846249),(1611,734153266762137700),(1612,46733271146525),(1613,1085495618804056136),(1614,9335151509363181977757),(1615,9003096605238333579428),(1616,53331615809553),(1617,9445872513899338244253),(1618,1148530068588585032),(1619,73753182891143743202107565),(1620,508960089106333703),(1621,32988906012717),(1622,71636972226331059244212378),(1623,102265185853586),(1624,468414496642482183),(1625,10805813278),(1626,1013429776953188485),(1627,1148541614065000583),(1628,140202833707060),(1629,1080987063992262752),(1631,9003096605238333579453),(1632,1035953269560516713),(1633,124809201172684),(1634,1080989265834221673),(1635,9408920465211324465264),(1636,9335137998565105508516),(1637,9408979022453518598306),(1638,990909029164556421),(1639,5192923329947298450621701312217233),(1640,1139532212699037724),(1641,9445818437715709255840),(1642,8855464037675525013524),(1643,555394991147974567026202930893013069086726),(1644,544994935318159380),(1645,66498779238544706290983045),(1646,9335065932723455115348),(1647,1040457422299799716),(1648,7637744768020833747080),(1649,77380661434350473154125944),(1650,9335047913926496059420),(1652,1026935627428962436),(1653,32989308690452),(1654,77380661434351572666007672),(1655,74357461319990176701268134),(1656,1031444175731146949),(1657,887266307975118901),(1658,262469584605138265084973432836),(1659,105009199357983),(1660,123159665287326),(1661,1139532216055480372),(1662,6107619350),(1663,3099179116718851145732),(1664,207992062442818172809826680838),(1665,712723),(1666,4161183791),(1667,17614238568165740544017971682778382365),(1668,1008923424519667808),(1669,62870046294216368882516103),(1670,6778486837),(1671,348491518001450536105390037244552508268597),(1672,1098999270056042692),(1673,139102919499972),(1674,8855396504023824629872),(1675,32038858784289677948207133),(1677,1026886689765105714),(1679,5839044639),(1680,454903698095996936),(1681,1148531168368648244),(1683,75566940623001157109457074),(1684,75566940622994009411387555),(1685,9445872508951536042203),(1686,9335061429123894853728),(1687,140202833838288),(1688,77380661434356521475252437),(1690,9408979014206778679502),(1691,7822131103828367884341),(1692,5192923328738667914020240177209365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c9c06cc62108ad 0x1fdc31787a30566 0x170453b85ec8b9f 0x1fdc66587eb0b9e) (w 0x2ec3f887e90f46 0xf042c989e10c5e 0x1fda05dc2230b76 0x198c3128881132e)) (q (w 0xa8c31780bb1186 0xba05dc00513c2 0x1b5a111c38b014a 0x1ba452780c70a52) (w 0x1e8a063cab50746 0xbc1c587bf1a1a 0xa8c27683e5178e 0x173e15e82b702ce))) (q (q (w 0x173c4408d0d0fed 0xd82063c2a3018e 0x88e15e82b70446 0x140427e83e9018d) (w 0x122426284af0982 0x144f0862f0176 0x20c16c80be8177 0x1a063ca390146)) (q (w 0x18943fb862f0e86 0x19a433388810b26 0xe62003c62f11a2 0xc9c055845d087a) (w 0x1f40418077023e 0xb545e380c1017a 0x7cc10c82251822 0x18bc47385bb03e2)))) (q (q (q (w 0x31c3cf422582ce 0xfec0b48759107a 0x228c3be8a4f0802 0x59c1f482250fb6) (w 0x31e317850109fa 0x89616a817b05d1 0x12bc2628489018d 0x1e4f080070982)) (q (w 0x31e33f8a5519b1 0x1e00280bb000d 0x20c2168a2f06fd 0x343c41b40bb9492) (w 0x156444381bf135a 0x228c29487f1110e 0xb022e7c0050f9e 0x99445d8a4d01c6))) (q (q (w 0x10b435446219a06 0x37450e83091066 0xc2606788bb0c42 0x123c2818b290546) (w 0x3644b546218a02 0x62c20840d98c5e 0x14a41c580d9048e 0x1cfc15b8319182e)) (q (w 0x4cc31087e10f46 0x140c20083e91652 0x33fa06cc8c30b6a 0x22ec13a8a4d0352) (w 0x1434123cd0304ca 0x36606c82350546 0x1df43fb848f0611 0x140c59480d9057e))))) (q (q (q (q (w 0x33fa06cc2a30a02 0x99452681bf172e 0x308c31987708823 0x20d42084621857e) (w 0x1884208c1bf1176 0x19fe151850d0c43 0x1400380d90b9d 0x270436640d9963e)) (q (w 0x335c302863f186a 0xc241c6843508f6 0x4d409f84fd07f6 0xb0434981a51176) (w 0x33c681868b0dee 0x99452682750352 0x340c67f43098ad6 0x14341848620871b))) (q (q (w 0x3442310c56b0546 0xf6c21186e90632 0xd841c580a1005e 0xadc3d1873f0f06) (w 0x230c2da88230c5e 0x8d4099816d02d2 0x1fda017c1670c42 0xbc15f877d0612)) (q (w 0x88c39d402f8546 0x31ca050cbb70f02 0x44678801b05f6 0xc2626084af002e) (w 0x13141f484ed0141 0x68c27e83090982 0x19fc13a816d02d2 0x59c151846304ca)))) (q (q (q (w 0x28600384890ad6 0x5a437484ed0f05 0x130425780a1046a 0x1d641ed82228143) (w 0x1f6c3be8a4f02da 0x131425784c10142 0x59c0038005005e 0x29f2017c5cf01b2)) (q (w 0x36644380a181fe 0x2bd40b484ed0f31 0x20c1bf42238eee 0x1e241ef83190613) (w 0x5b42318bb70e76 0x122427e83e902d2 0x20c17b837e8847 0x44678801b17a2))) (q (q (w 0x13b465283a3002e 0x13f41f483fb0846 0x239c2da816d0912 0x18bc3218667095e) (w 0x31ec276875a8847 0x305c61286330ee2 0x14342118ce519a2 0x18bc3218667098a)) (q (w 0x16d400285010446 0x1314244800711ce 0x18bc3218667095e 0x17443334223805e) (w 0x140441e84890632 0x1d62211c62f1652 0x173e45189e3165a 0xb342e7817f199d)))))) (q (q (q (q (q (w 0x1f6c33485930b6e 0x108e21188a282ff 0x1e7c2e78cf7199d 0x1f6c334817f0b26) (w 0xcb44b484ee82ff 0x20f418c808306fe 0x164c2f883e907f6 0x92c1c586470cca)) (q (w 0x18bc23182cd14e2 0x1d6405181670fb6 0x12bc2608a4f02da 0x13143be81690f3e) (w 0x11741fd89d489df 0x19c041811f107a 0x22340db8b09017e 0x18941628c35127a))) (q (q (w 0x1994174861d0c46 0x13bc0f885b704be 0x5a43ac879f0146 0x13043be8a4f02da) (w 0x18bc0bf84c5095e 0x108c3fb81671146 0x140178223192a 0x14a45124007800e)) (q (w 0x32ec31788650f76 0x21cc5078005000e 0x3092017c005000e 0x894319878f19ee) (w 0x6ac10c8a8d10ce 0x283c2c988650b76 0x34b447383c5000a 0x18bc43986430cce)))) (q (q (q (w 0x1f9a017c007005e 0x2fa003c02f000e 0x18944c0402f85ca 0x3dc0c181e9118e) (w 0x271a051c2bf098a 0x38c548417f87ee 0x13ec34080068447 0x200c111827c8847)) (q (w 0x50c4f442238356 0x1c0c37787f70446 0xba0a1c0cf1136 0x14340a1402f8136) (w 0xfbc440867713c2 0x1c33b8a9f1652 0x14042478bef09f6 0x1a04dc4230a06))) (q (q (w 0x9f20a1c4fb153e 0x200a111c141027e 0x9a60d58a0d04d2 0x124134813d13d1) (w 0xfec2f4869903c6 0x88c27e80c707ee 0x19dc3fb40c78356 0x31c27d80070447)) (q (w 0x2784286809b0286 0x19dc440409b8846 0x26e27d80070136 0x28e05186770ef9) (w 0x31e03883071431 0x108c27d80a3000d 0x340c16e409b8136 0x22f452640a39716))))) (q (q (q (q (w 0x340c5c582c10146 0xfdc24e84fc8147 0xc6460e82948287 0x9a628785230cba) (w 0x344c3988a2906fd 0x30743c280830176 0x2ee41e87590632 0x119c234804f05dd)) (q (w 0x100433b80ba85bb 0x12241f48a9f1652 0xc4205dc5010a06 0x2544177c36700e2) (w 0x7943e2442387f6 0x108c19a85e70b8e 0x1b1c36586eb0e46 0x33c1fd8be10b0a))) (q (q (w 0x1c05d809a8847 0x3dc22c40bb89f6 0x318c18c8268893b 0x1a042a4862f1402) (w 0x183c60942698ab2 0x4fc211832f08ce 0x13f40a1848f0282 0x2664392414387f6)) (q (w 0xecc50c85e700e2 0x119422f842305fa 0xcd4197842d086a 0xfec27e8489157e) (w 0x18440cb86b689df 0x2b4083826502de 0x164c61b81e2832f 0x1d642e7807313be)))) (q (q (q (w 0x1c405145b793c6 0xeb42f38a190e5a 0x11e433584230b26 0x11a42db81970c72) (w 0xcd4446850f09de 0x3dc55f87f7065e 0x19340a1877d057e 0x33c288862f0a1a)) (q (w 0x28e1fd84fd0912 0x14ac293850f0af9 0x78c17e85930346 0x95c03989df0be2) (w 0x28c54f414386ba 0x1a0433b80bb0136 0x1baa051c4fb000e 0x102c52741978d0e))) (q (q (w 0x3fc1734423882e 0xcb417b846d01f2 0x344c211837f005e 0x1e7c18c87850106) (w 0x19dc41e87db0eb2 0x1c04d80a302ce 0x2ec0b4816d09f6 0xc64262849c805f)) (q (w 0x19dc017883d0efa 0x28c04d84fb000e 0x13ec1348006805f 0x1162017c09b005e) (w 0x5a43cf409b8632 0x4fc45d40a38efa 0xfec27e80bb8282 0x3e468a41419652))))))) (q (q (q (q (q (q (w 0xb9e68088ba84d3 0x2cd2086c62f0219 0x24c467f4423865e 0x13160818c9088f3) (w 0x13be2c185850b21 0x22ea177c2ef06d9 0x5cc086457d81be 0x5ce13282e6821b)) (q (w 0xb9e45185691079 0x11722c8c01105f1 0x85c002437586ea 0x329c5a040058d02) (w 0xbc05780068b6f 0x5f6698817c800f 0x173e003800508c6 0x22ac17e842d1049))) (q (q (w 0x63428383e906ce 0x34d22e8c335096e 0x174441e462188c2 0x22322e8c6211402) (w 0x142e785d10c42 0x173e0038683000e 0x1d8a2e8c0dd1815 0x1a0c0be463f81f2)) (q (w 0x16002800708c6 0x16d4310877f149d 0xc64689862f0cc6 0x1a0c25b875d0c4a) (w 0x5f62e78007000a 0x11b22e7c4db198d 0x158c3d744238846 0x31467f465d8f7e)))) (q (q (q (w 0x2dc33b86208ccb 0x1c002817d005e 0x21f42f18888800b 0x1e0028839000a) (w 0xbe6058a3d1419 0x143f98c8d114d 0x1446d4007800e 0xc0c5794007800e)) (q (w 0x300c43b40b78abe 0x223c1fd84ee8abf 0x6ac2b38bbc8c43 0x16142ac85368cff) (w 0x156429a468b8b0e 0x17362e689fc8d53 0x113235bcafd05e9 0x9c410a4743925a))) (q (q (w 0x8560f88391082a 0x24f4411c1b91539 0x33fa455c63d104b 0x1a343818ba70926) (w 0x33d413a48bd819e 0x18fc22b48c784ca 0x15b42fe463f88b2 0x24b61d785a291b7)) (q (w 0x24c62ca85610bd9 0x7223f7c6150fdd 0x252629f853d00c6 0x18aa4b4c305089d) (w 0x19a20cfc19f0342 0x1f922d8c5b1057a 0x1ac24c0c7e30a1a 0x1ca24cbc85f0a1a))))) (q (q (q (q (w 0x1edc4e3c0050a1a 0x275600c800f002a 0x27424f1c303152d 0x272a4e8c32d0b82) (w 0x27de3418a0115a6 0x1b5c17a83b50f2d 0x5c00d801115ea 0x217c2b2885493fb)) (q (w 0x2b2c2868b489413 0x12ac25d8a4e941f 0x28a61328a7c944b 0x289626a84d71449) (w 0x1de251cc4d7149d 0x68c0f14987930e 0x15b461688431252 0xedc039884b13e6))) (q (q (w 0x1d1c3f184190776 0x1bb45b688291692 0x2926341818d099e 0xeec1db892916bd) (w 0x39c0d18849141a 0xafc13288bb04ea 0xc0c55a4a718546 0x1eb45e885a913be)) (q (w 0x29c433489d9084a 0x29c61f486830dda 0x27de53889f71015 0x276415182bf130d) (w 0x2db413289f7102e 0x1a0c0c684cf0dda 0x135c3fb89879492 0x2db4374841b144a)))) (q (q (q (w 0x1a0c0c684cf0dda 0x261c20d8a4e93ef 0x1bb426784d713ee 0x110c341818d16da) (w 0x27de26a8a38930f 0x33724c3ca25130d 0x28964c384b709aa 0x6c1d182f51895)) (q (w 0x106c2028b49002e 0x4743d08424880b 0x1bb426784051492 0x1a0c4c38a2516da) (w 0x184c4664405831a 0x10144d989f6919b 0x1016341818d099e 0x13d230ec61d143d))) (q (q (w 0x2a2241c4750906 0x20c3f040a987ca 0x18c0dd49878e7e 0x12d422b406395c6) (w 0x287e31887ad19e2 0x1952512c2ad1955 0x50a36fc65b0dbe 0x1c8414f4a3987fe)) (q (w 0x18ec49b4a498d9e 0x127c1548659126f 0x24de31e893694e3 0x2a4628680051081) (w 0x3743138c6d04f9 0x12242c9809b167e 0xc6431886590cae 0x6740d08542953b)))))) (q (q (q (q (q (w 0x2a7e3db8637069a 0x2ae627384e10dd1 0x13e41be8b870d6d 0x260235bc34d0c6e) (w 0x1b124c0c7e5000a 0xd0449786f70166 0x2a3410581dc8def 0x9ac362420b834e)) (q (w 0x169c54487230516 0x315237bc0010dee 0xa34143804b0196 0x6fc0e289c1187a) (w 0x6840ce89d68197 0x2b4e2d48cc893af 0x190c21c862f033d 0x2c263248d28833f))) (q (q (w 0x196a58fc34d13ad 0x1eca59ac4590912 0x66c6294b3f8002 0xa1445c4b418342) (w 0xbf428c8b34850b 0x2d7e31a819e966b 0x15242ab85c90f5d 0x30aa5d3c1a10336)) (q (w 0x16d42954be181ce 0x18b40d0819b062a 0x138427383a29807 0x190c33989cc9823) (w 0x18b42d4852a9827 0x2eea611c1a10336 0x2eee13280e101d2 0x11320fbc0e103ed)))) (q (q (q (w 0x30ae0708c278866 0x182c21889c111f1 0x28d2218c7c90f52 0x10c449f844d092e) (w 0x22ec13c8291041a 0x28d613287c90f52 0x1f6a618cad90fb5 0x3c39a878109d6)) (q (w 0x330261bc0150032 0x17225d3c52f174e 0x312e0d0819b0aee 0x72629c8130e2d) (w 0xabc00e4b939726 0x3745a78b9298ab 0x2e4e00a800f0032 0x1b3430289c11155))) (q (q (w 0x127c1f382a90cb2 0x38c34982650f92 0x1ea415788bb01be 0xba433e87da9157) (w 0x30d461e82c50496 0x22ac3dd812100ce 0x640f9801d0586 0x5ec0ff8015001e)) (q (w 0x110c3eb8ba71726 0x71467a41ff84ca 0x30f45cb8a850352 0xb0e0df841103be) (w 0x10464d7823714c5 0x7fc0998ba10585 0x2e9c3eb87cb1726 0x99429787c902fa))))) (q (q (q (q (w 0x1f4c221878102f6 0x30dc13280a102fb 0x1ecc62387d28143 0x1eda050cc370142) (w 0x314a0ffc2651916 0x3c00c87af1792 0xd62161cba7002a 0x29f407f847509ce)) (q (w 0x1f5c5c982c306ba 0x9942978635033e 0x3c39481ff0872 0x67e3ed80150032) (w 0x2820ffcb930585 0x64007881f033e 0x56423d419f802a 0x2874218863b146e))) (q (q (w 0xf9c36784fd0f8e 0x1f3c24b85530587 0x19f433d87d70f76 0xb1c16487310cee) (w 0x9943e487a9186a 0x3c40f819f0142 0xb0a1acc0150032 0x9943e487a9092e)) (q (w 0xb0e16482c70aa6 0xb0c218c4d70f75 0x18d42ef87d70587 0x14bc0fc82c50e62) (w 0x67c62387350142 0x5400c800f103e 0xd6661a87cf06b2 0x1efc39889f11821)))) (q (q (q (w 0x66c1ac85591026 0x207c0cf8c470e6a 0xd6600a8019001e 0xe3c382886b0fad) (w 0x2dcc3af892f13f2 0xe9451a80e701d2 0x57c26b8c110f76 0x155c3e487a9020a)) (q (w 0x5400c87310e4e 0x2841328a7d001e 0xd640cf8c470e6a 0x5400c800f103e) (w 0xb0c39a415f986a 0x1f3c40f819f188e 0x28461a873102be 0x28600780150032))) (q (q (w 0x2843eb86770bbd 0x30d416287310c6a 0x67c623873502be 0x540078019103e) (w 0x1ca2050c52f03f2 0x54007801903fe 0x12d44d8415f84ca 0x136c26883a3033f)) (q (w 0x256c22641f98cfa 0x28605087a283ff 0x13f41e883cf135d 0x1564050815f092e) (w 0x11b407f817c82bf 0x311c19d87291a3e 0x3c00c815f0f6e 0x1eda0afc0a1002a)))))))) (q (q (q (q (q (q (q (w 0x57c3eb417d988e 0x135c60887bb1806 0x1ebc398833b0e6a 0x2b543df881f0f4e) (w 0x28400c8015001e 0x30440be87b282bf 0x170c39989f11896 0x2b543df815f0a76)) (q (w 0x15640df80a10336 0x5400c8731103e 0x17fa0afc7af001e 0x3044131841d0b56) (w 0x19ec03987350e7a 0x182c399836d08ce 0x1efc2e085c307a2 0xcc456a853b0a72))) (q (q (w 0x6fc2ac873102be 0x3c00c80a1103e 0x66c4c840a1802a 0x57e29285bd0342) (w 0x5f63e487a90845 0x1f4a161c0a10e6d 0xc1c00387d70f9a 0x22bc0be860b0e52)) (q (w 0x3c00c851108d2 0x57a0bec35d002a 0x57e0d0819b03e6 0x1c41b789a90bcd) (w 0x1c0c38089990e56 0x11b427e832f0936 0x66c45c8469086a 0xfec3e487a90342)))) (q (q (q (w 0x15a400087290c62 0x5400c800f103e 0x1f5a0bec17d0f7e 0x6440f817d138e) (w 0x1f4a0bec015001e 0x540078019138e 0x1c5c4f487a68677 0xd6600a800f0032)) (q (w 0x22ec13286510c21 0x2afc3d3846505e6 0x2d3c1ac85110c62 0x126c246875f08f2) (w 0x1ca427e8489093e 0x1f5c40f85690002 0x5f408481030676 0xfec00a800f0032))) (q (q (w 0x2d3c05d801c82fb 0x13f4244845b0f4e 0x1ca421c83fb1652 0x64007817d0e6a) (w 0x1ca431880bb802a 0x5f600a8019001e 0xafc179c8d10fb5 0x12643eb875f0c5a)) (q (w 0x5f427e8489092e 0x28d449e417d87f6 0xe3c39b8b730a66 0x642e083d30a8e) (w 0x6840ce8015001e 0xcee19687c90f52 0xcec2f585931861 0xafc17986130f4e))))) (q (q (q (q (w 0x28643eb875f0096 0x257c24a84990916 0x13f42448303016e 0x3c00c817d0e2e) (w 0xbce1fd8569002a 0x1f0c1e6857f16b9 0x170463e89b911f2 0x17c42f587d9045a)) (q (w 0x1e9c24d848d0b2a 0x6742f2862f0fae 0xd743e487a90342 0x3c00c871707f6) (w 0xbcc39480bb002a 0xfec2b4817d09fa 0x1f4c00a8019001e 0x164c678852a8177))) (q (q (w 0x2c220bec5eb0bae 0x5f2179c39b072a 0x18c40d0819b0b82 0x3c00c82c282fb) (w 0xf8c58f433b802a 0x1cd405d87af0586 0x5400c800f138e 0xa8c45d87a68587)) (q (w 0x203406e85bb0cd6 0xe8c2578645067e 0x17945c6862f0586 0x1cd405d87af03e6) (w 0x64007881f138e 0x2b0c1a042c3802a 0x13845bb83a2867f 0x60c3ed85d70cee)))) (q (q (q (w 0x37407382a30ebe 0x1e8c0d589e9126a 0x2a7c58f85730e2e 0xb0c3d980a10f86) (w 0x1ebc2f289c70e6a 0x64007881f0176 0x122424e42c3802a 0x1ffc3948a1705fa)) (q (w 0x3c2b58bd90356 0xd062ca8019002a 0x15cc66f8b3f153d 0xd043af43598336) (w 0xb0c3eb87a7055e 0x1f0c2b583590e2e 0x2ec3d7881f0142 0xd0600a800f0032))) (q (q (w 0x1c5c1a08a110f45 0x2843e1856b06b2 0x3c40f80bb0f5e 0xb0c3eb80150032) (w 0xb0e2468af68177 0x33121a0c4b908b1 0x5f20afc54902be 0x16543df863105e6)) (q (w 0x12a41d1417d8bd6 0x18c40af42f3896a 0x136c179415f998a 0xf6467743599a5e) (w 0x5f21e7c1a1033a 0xf3c1ab85470b82 0x1f0c319835907d2 0x57c0c681f90142)))))) (q (q (q (q (q (w 0x1eec0d0819d0bca 0x271c3eb84630176 0x5400c800f103e 0x157464b415f8fb6) (w 0x57c3d980010aa6 0x640078015103e 0x1cd405d843082bf 0x5400c800f02be)) (q (w 0x246428d40bb8fb6 0x57e228860b0912 0x150c29e82450bc1 0x7e624b84fc82fb) (w 0x10043d683090e79 0xbd41cf83e907f6 0x2ec1c9839905ee 0xd6606e87de8613))) (q (q (w 0x18b451887171456 0x2b643d388d10b26 0x1cbc4248677057e 0x122424b849902ce) (w 0xc242f284fd0a06 0xe6439884d717fe 0xf3e05d839f0726 0x108e22c8b4f1091)) (q (w 0x13f4281848902d2 0xc24275878705ea 0xe6439884d717fe 0x1ca405d839f0726) (w 0x7b44684309879e 0xabc4bd8a9c83db 0x4bc06e8b4f003a 0x3744de43cf8e52)))) (q (q (q (w 0x16540d58cd9142e 0x439483cf0e2e 0x2b2c17c82f50ad6 0xe7c1c983990612) (w 0x95c2f843cf8176 0x271c1e7872e8863 0xe641848acb103e 0x1eb405d839f0726)) (q (w 0x2ec1c98399073e 0xab40d7870c879f 0xf3c3d341af931e 0x14ac10d89aa879f) (w 0x124c211421b981e 0x31543d344238912 0x124e22b84b908f3 0x18c42498b1b17fd))) (q (q (w 0x108c4c68659156a 0x1ca417c82f50c76 0x271c39785690002 0xe4c1cc83091596) (w 0xf3c40f80bb073e 0x124e58d83ce8847 0x301423683070989 0x8b436488f9065e)) (q (w 0x16542f585f118fa 0x2d3c22f86310e2e 0x127c3d38849131e 0xfec24984890936) (w 0xbe417a82eb0e2a 0x1cbc2b480010e52 0xe641848acb138e 0x207c05d839f0726))))) (q (q (q (q (w 0x26da175c423079e 0x3dc38b801d055e 0x1cbc22b84590c62 0x1ca417c87a7138e) (w 0x207c1e785690002 0xe4c1cc83091596 0x108e05d82f5073e 0x122425c8c550cb1)) (q (w 0xbac5ff87a70846 0x1cbc2b480010e52 0xe641848acb138e 0x207c05d839f0726) (w 0x68c13a42eb879e 0x165455a86310a56 0x74157865b0b26 0x439482f505f6))) (q (q (w 0x2b2c4e3872f0ad2 0xe7c1c983990612 0x18241e7881f0176 0xd045ff442385d6) (w 0xbd42118b4f0926 0xf3c2b480010e52 0xe641848acb103e 0x108e05d839f0726)) (q (w 0x17c453f822d0dbd 0x1e9a249c64f0bd6 0x1ca44de84238846 0x207c1e785690002) (w 0xe4c1cc83091596 0x2e2405d82f5073e 0x182421186510f4e 0x207c4e3872f05d6)))) (q (q (q (w 0xe641c983091596 0x349a175c0bb073e 0x3e422e43cf8c92 0x22440258ac48847) (w 0x122c1fd895f1432 0x342a292c303092a 0x25d4506407980f2 0x14f624b88a88a67)) (q (w 0x1c0205ac0b50895 0x126c28245bd865e 0xd4c2e645df87e6 0x1060208ccc8b9b) (w 0x33c2386c56f1079 0x10e423a847d07be 0x12c4008475f8c6e 0xedc2ff47a98986))) (q (q (w 0x1f2625a8a608f7f 0x208a098c4810261 0x2fe42d34481854e 0x17d62fa86de8fb3) (w 0xa2236fc49f175d 0x5b436f481394a6 0x1c0c45e8ac68dbf 0x73c3a081209093)) (q (w 0xe9c188474180ce 0x22ae2718cf0874f 0x108a3cbc34d0f2d 0x3dc3be44238636) (w 0x25d617e8b689233 0x10a4bdc6051705 0x3dc1a040438646 0x263e33c8a948683))))))) (q (q (q (q (q (q (w 0x264624b87c70a09 0x1e9a4d4c5b31515 0xc601880f100f6 0x13324d5c10f08e9) (w 0x19624d8c3910736 0x10d431d847b026e 0x4de24f87030a02 0x1a3419b810908d9)) (q (w 0x26043fa83eb026e 0x4de3ee87ed08c6 0x9c35981230289 0x301428f838f0052) (w 0x127c27e4027860e 0x1f7401381368247 0x48c68188110fda 0x196c302863b0b3e))) (q (q (w 0x1fa44ff82a90cb2 0x109a013c49f06ba 0xd1c008412387b6 0xee43744137876a) (w 0x2e020a2c47d07b6 0x12a43744307863e 0x106c20786e8866f 0x103e07a8120876b)) (q (w 0x1ace08a810f0f4d 0xd124decc171849 0x15b44af8a1900d6 0x106437449c187f6) (w 0x27fe28384cf081a 0x27fc26a87c9066d 0x1cfc0398c3c866f 0x17e412e827093ff)))) (q (q (q (w 0x28d6135882284e3 0x1d82138c2710c05 0x9542f84a5382d2 0x2d9c1744a618ada) (w 0xb4c32486709517 0x172c0e486e9153b 0xec40318b5915ae 0x143c3fb82290c66)) (q (w 0x15bc2ac87e10fd6 0x42a4856511fa 0x8a62f287f30f46 0x1e8c1d88ad71571) (w 0xcb428586a89587 0x17042d58b0b0fd2 0x1fcc221899d0c06 0x8a43f28ac30fd6))) (q (q (w 0x135c3f346a9882a 0x2b5406586f6958b 0x82c63a87d10a72 0x1aa42bb87e90a16) (w 0x17943f687dd074a 0x1fac2ac81bf06ba 0x8a43f287f71586 0x2ae43f240cb8fe6)) (q (w 0x27c43f4420b8452 0x7742e081a30e12 0x82c065824b073a 0x2b0c3f581bf0ab2) (w 0x1f943fb86350f46 0x1faa065c7f30452 0x92c1d8826313fe 0x2b6a105c7f30f46))))) (q (q (q (q (w 0x17fc07e84eb0ba6 0x23c04583c90d66 0x62c20e80c1017e 0x110c03380730e7e) (w 0x14e61c882290fca 0xa1c16384eb0f05 0xc143a846a984d6 0x1b4435f8bf70606)) (q (w 0x71410386a90d92 0x1fb40df8c3d03be 0x1fd2103c7f30ade 0x164c2d78697092e) (w 0x252c1b783e90bfe 0x172c4ce85710fd2 0x1f942f282070fd6 0x15bc10585390452))) (q (q (w 0x1f9456287e10fe6 0x2ae43fb80cb0452 0x32e11487e50fee 0x1ec2103c415139d) (w 0x52a114c25d06c2 0x3dc45b4539824e 0x1aa618683410972 0x149c5bc85ab18b5)) (q (w 0x3e435981b50c3e 0x10e4318845d0c7e 0x1f9c48983368c3f 0x9be13780da866f) (w 0x34606884850c55 0x11fc3af80d50c55 0x10e4068845b08ba 0x34628786370c62)))) (q (q (q (w 0x80206ac6370b99 0x1f8223fccf10b56 0x5141be45cd8ade 0x15643f546f7869a) (w 0x173418c880d0dee 0x307435945cd8a92 0x17362e688fc8def 0x18ac2f081fb0485)) (q (w 0xd542428ab90a8e 0xe5431b8439170e 0x7ec49387a683f7 0x143c318843901a2) (w 0xd54359847483f7 0xf407886370f4e 0x2dfc22b83c50a56 0x10e40fd86e919e2))) (q (q (w 0x1aca01ec50f0c62 0x10e401e8b79124e 0x117201ec6370c62 0x10e407880d119e2) (w 0x2bc41cf40d18c62 0xc8c67886b301a2 0x34631b84390f46 0x18c410085ad0c3d)) (q (w 0x15c406a80d10ae2 0x15a43f8403d807a 0x18c419340d18fc2 0x116c1db837b03f7) (w 0x1224282424388b2 0x1216202898086f7 0x187e2108c390e7d 0xd5e571806306ad)))))) (q (q (q (q (q (w 0x183c21988230515 0x1d7e0b585048c57 0x1f8c3fb867b0195 0x22de27387f68f63) (w 0x1fda2d6c5ad0401 0x2c4a493c4750c6a 0xd84251494b9512 0x23f43f949cf8d02)) (q (w 0x51469586e893ff 0x273c10386030baa 0x15243d186810452 0x1fcc5c289ff0b52) (w 0x8a634082288bab 0x26f24e7c02b05d9 0x5a44b349bd8c6a 0x1f9a544c76113ff))) (q (q (w 0x12143f94ac3880a 0xc6018837e95af 0x1f8a56dc6771379 0x2ae45c68ca31512) (w 0x19dc32184eb0f06 0x1fcc56b87e71302 0x9142a14a898fee 0x18dc1a6850f0ae6)) (q (w 0xdfa122c5dd0bc2 0x204597454380f6 0x1d8460d87f68bbb 0x37422686890912) (w 0x18643d185dd0242 0x10e43f18441085a 0x11bc0b387f31302 0x2f12237c7f31302)))) (q (q (q (w 0xcac1d0825f05ca 0x60c15f840b06fe 0x2a241bd86ba8743 0x2eca2f0c6190c4a) (w 0x10042f080f50656 0x1ba409b83a10e7e 0x186431285e51512 0x17742378439087e)) (q (w 0x1e8c3f989810882 0xdfa1d0c183057e 0xf041dd80f5161e 0xe84263866b03d2) (w 0x179454482bf0306 0x11042ee86190c4a 0xe863d187f31302 0x10e422086b301f9))) (q (q (w 0x48406e868881fb 0xb7c17283868bc3 0x30437484cb014a 0x1cfc18b803b12fa) (w 0x14141f4840106fe 0x186407e85e108e2 0x11bc27d843f085a 0x12643d184410bba)) (q (w 0x10e43f183a10ec2 0x1412052c7f31302 0x2940c5873f0802 0x1f8c1d087610932) (w 0x11bc3f989810872 0x2963f989811586 0x1fcc4c08ab90fed 0xc5e529850081fb))))) (q (q (q (q (w 0x16e43348489098e 0x25ac3c182b3057a 0x1fdc2e0863509d6 0xcb41a687eb119e) (w 0x2a243f485d50f46 0x1fcc56b87e71302 0xeec2bc837c857b 0x8d426381610cd2)) (q (w 0xaf42f289ff0ec2 0x3f45c687e31512 0x1fcc56b87e71302 0xaf63f9898111ae) (w 0x29415e811311c5 0x1cfa052c7f31302 0x17b4200824b1812 0xacc59385c10bd6))) (q (q (w 0x131c33485930b72 0x13d44ff85290ec2 0xaf431b80a50f06 0xe541c885d50f46) (w 0x1f9c4c08b8d0fc6 0x88c07e87f315ae 0x3f61c88a9a814b 0x32e3fb86730195)) (q (w 0x2e343f180a50fe2 0x1fcc4c087f71572 0x88e1318c08814b 0x6cc1828029089d) (w 0x3562b880d4857b 0x19a2182c0771a15 0x1e8c55c85af00be 0x1fdc33989810c6a)))) (q (q (q (w 0x32c3f143a18fe6 0xd12065c3a119f6 0xd161b3836f0096 0x22d204bc221012d) (w 0xd545b84221996e 0x36c24381368743 0xc4c3d186f71356 0x116c30d861308b2)) (q (w 0x45449340db8872 0x10fe3f08439069e 0x11be35981170069 0x1fda01ac0f90069) (w 0xff43af447189ae 0x122439f87e10b5f 0x11bc03e80810f06 0xc5a237c6b30226))) (q (q (w 0x12243fb8ab90986 0x3c406d831791ae 0x1f8421f80810f4e 0xbf4644847481b7) (w 0xc5c22d84590c26 0x19c21c87a701e2 0x1cfa18bc0db0b9a 0x36c03b85d59762)) (q (w 0xc5c03e85d48bc3 0x1f9a03ec0db0bc2 0x235c03e80db88e2 0x11bc06d407d8fe6) (w 0x69c3f4407d80fa 0x1fac129803d03c6 0x9ac13681bf1046 0x1fb43ee8289051a))))))))) (q (q (q (q (q (q (q (q (w 0x2fdc19b43178b9a 0x195c3a8867b0a32 0x95c35c86bf0fe2 0x7840ef8253113a) (w 0x4cc3f6860904fe 0xc5c3fb82c9058e 0x7c3f985cd00e6 0x44c3c180ff0d66)) (q (w 0x172c23989d284a7 0x1654218427f8cf6 0x1fa413f87f107fe 0x6dc0df87eb007a) (w 0xb143fb82530516 0x3fc00f8073062e 0x94e3f985cd0d66 0x147218bc3fb1589))) (q (q (w 0x17ac0e685c1159e 0x15fc2ca83170be2 0xf413f87e90fe2 0xd740db81bf0fd6) (w 0x18d416287f30b9a 0x321c3f4427f8fee 0x30435c8145136e 0x4cc3f6824b04aa)) (q (w 0x10c3f443378112 0x7742f881a30b2a 0x94c39f8317066e 0x18243fb82c9058e) (w 0x1e0c0c1827f0516 0x1acc07c80ff0226 0x10e3f985cd00fa 0x82c060841d1571)))) (q (q (q (w 0x60c3fb80430fe2 0x94c39f808900fa 0x168428e40438d66 0x1fac01e87e9034e) (w 0x9ac13681bf1046 0x10c144828d0c1a 0x173400f87ed0fba 0xf607f86b30fe6)) (q (w 0x1f9c021c1691649 0xf43b087f709ae 0x33ea01ec1130f06 0x1fd4317803f116e) (w 0xf63598439007a 0xcb41a68a410fd5 0xc6c0a287e906fe 0xf43f086f71792))) (q (q (w 0x1acc07c87f30b9a 0x31a44c6403d80fa 0x2cd422c8c4f0912 0x2ca421f425385fa) (w 0x241c078830902d2 0x110c23188d901f2 0x152a135c4d70fce 0x1fd42ca8a9704a6)) (q (w 0x170c1358b7f0c5e 0xe942e687ed0fba 0x94e28584391572 0x1b1415481830ec1) (w 0x123432c86550426 0x169c39186cb0c76 0x59c58a87ed0fba 0x241a135c3a50242))))) (q (q (q (q (w 0x32c3fa826b0086 0x1c1c11982530fe2 0x173403e850b119e 0x110c23188d91572) (w 0xcb426b87e716f2 0x10e401e863508ea 0x1fd406587f084a7 0x1404281849f07f6)) (q (w 0x1cfc624876102d2 0xd341aa87e11762 0x1f43d182530fd6 0x2de423a846311b2) (w 0x10e426b87e70c6a 0x1224408407d807a 0x33c422e8457120e 0x236403e87e90c62))) (q (q (w 0x18d45bc844308c6 0x10e427084d70fce 0x241201ec7f7007a 0x1fca03ec761120e) (w 0x12d4374403d807a 0x94e10685208197 0x4a2135c6850f91 0x19cc58241298962)) (q (w 0xc261f5850284ff 0xc92065c4a90195 0x53218bc03b0786 0xde459140d381a6) (w 0x2b22192cb7908ea 0x1e219bc6170c26 0x2641e54079882e 0xde617587328133)))) (q (q (q (w 0x19aa21fc0bb0f9d 0xf3c00b446f8982 0x2d9441c43cf8bae 0x26243bc45a79402) (w 0x173642687f3114a 0x1f8c3f980010fc9 0x2134286885e8bab 0x186e18186968bc3)) (q (w 0x16b631883190b59 0xbd41bc85750701 0x10541c2467385ee 0x12c024896e8d13) (w 0x1fc43e687f48093 0x232456946b38fd2 0x195a100c5a90402 0x16843058563189e))) (q (q (w 0x98c48546bb8c0e 0x19c03983e90e7a 0x2ac1818b2106ce 0x152419683530f5e) (w 0x276c2e589d7154e 0x6405087c30b7e 0x1f3c0d08015001e 0xd4e16a82d30176)) (q (w 0x2ec3e7857513b5 0x60c2618a648def 0xabc00e8c110e67 0x24d43eb80dd0546) (w 0x6ac21c8b5f11ea 0x1e8c37b88c10e6a 0x23bc05087c30b7e 0x540078019058a)))))) (q (q (q (q (q (w 0xacc16a87810176 0x15244ed833a8f03 0x1e041a987b70002 0xd4e15980bb0f9e) (w 0x66c2d4857702c9 0x59605d87cf0342 0x2ec2b185570b7d 0x6863188b468337)) (q (w 0x1404281848d17e1 0x2ec2df478197de 0x16fe611843e8177 0x318a3e1cc4b087d) (w 0x12dc66e47cd8ab2 0x22de25b8d2c8f9f 0x247a464c18112c9 0x15dc10348cf8c5a))) (q (q (w 0x235e22089aa840f 0x320a237c62f08dd 0x1a0425148d98cee 0x1ed63da843e8947) (w 0x2922482c6811829 0x1a04404490b8b06 0x31e2b380c69013 0x27f248fc559135d)) (q (w 0x67435b43a38746 0x2d618180b48d6f 0x18fa493cb8b1331 0x624354463f8c62) (w 0x1aa65bc8c608313 0x25a22dbc6310b6d 0x33c5dd496581d2 0xbc6178862a92d3)))) (q (q (q (w 0x50a249ca570925 0x8f405541438ada 0x3252055c0c10172 0x228211ecaf90c66) (w 0xcb449d462b8ad6 0x25be2178a2e9277 0x143c2a480130479 0x4e00087cd13c2)) (q (w 0xf5425682211929 0x4c1bc807b0706 0x323c0c6854912de 0x1434315842f133e) (w 0xe02009c001170a 0x3d418e81211276 0x267c64780130102 0x14344f08b850c56))) (q (q (w 0x6340008549085e 0x88617e898a8027 0x112c2268a67139d 0x4417b8ae2847b) (w 0xe0e527801b002e 0x119c225832d0441 0x1a140c688f30912 0x2110c013085e)) (q (w 0x21fa49dc2211256 0x28bc585496f8aca 0x324c2e586790bf2 0x42a4842f0886) (w 0x24ec1108013083e 0x17e61d8898e8443 0x1eb41c185631569 0x13444a2840d0832))))) (q (q (q (q (w 0x7cc33c85490b96 0x66c3d741f39396 0x8844e580008337 0xd5c1d882fe8707) (w 0x118c26d83830b96 0x19e40cd85490a1a 0x66e000822103e6 0x169a0f9c01106f1)) (q (w 0x66e11080010336 0x217fc56f1075 0x66e0cd82210e1a 0x2112110c4970cb1) (w 0x143442143838ab2 0xfce1f98c808e1b 0x1d923d7ca7b03b9 0xa2249dc10f022a))) (q (q (w 0x23824a2c2930522 0x238631b850f0ae6 0x1a042d48a051399 0x23c03c497d8c5a) (w 0x546046815080f3 0x21124c4c0f31729 0x14ea4c5c50d000a 0xdaa29dc22f046e)) (q (w 0x2ee24c7c36d074e 0xf1c06049998912 0x103e040840e933f 0x19b62ac81bf0cd9) (w 0x26ae21d84a90eb9 0x13dc0e48a9d0da5 0x172c31987d70cf6 0x143c03181bb16b2)))) (q (q (q (w 0x25bc17f85591116 0x42a488a90c56 0x15d41ad42ff914a 0x12602380488c57) (w 0x1f5e49a8a3d11e9 0x1cba4b7c67b1529 0x222a4e7c115021e 0x275e0db81bf0376)) (q (w 0xdfa2a6c54d152d 0x30740a283850c56 0x4444e1831b0102 0x1c1c3f44111807a) (w 0xe141bf8577065a 0xc4c27280168c57 0x25ba383c1bf0c56 0x1c1c3f585750762))) (q (q (w 0x187a383c4ed0f46 0x3c43d3870707d2 0x1f4090849f01f2 0x1fd426f87e702f6) (w 0x1f8c2768111014a 0x4460a2824280fb 0x6dc19b83751109 0x19c61e81e10fd6)) (q (w 0x2b540d687d88487 0x6fc0ef81c10fa2 0x1fac2ba896e8383 0x1f74125824d0382) (w 0x90c2f2803d0fca 0x1e143f488fd0222 0x1e9c061843d01e2 0x19c040807b130e))))))) (q (q (q (q (q (q (w 0x4463f187f30fc2 0x17c0b48b290fe1 0x1e8c60d86670ec2 0x2943f086770c86) (w 0x90e1e28ab88383 0x18d43d1805f14da 0xcde0b48504849b 0xfec12188e7046a)) (q (w 0x704244824d0fe2 0x19dc27587e10f06 0x1d7a0e0c635014a 0xbf435942358802) (w 0xb7424e809b0c16 0x127c2468761120e 0xfdc3fa87ed0912 0x1fc41fd87e107de))) (q (q (w 0x181c31d82dc8487 0xfdc1f782430caa 0x1fc43f685f107f6 0x1d72121c0010fea) (w 0x51420b86e90876 0xc64041837f0816 0x2afc24f8906849b 0x1f2465c42dd89fa)) (q (w 0xf44c043758cf2 0x12143fa461f8fe6 0x29c3b044858fe6 0xc0c22884890932) (w 0x29e2c980a50fc2 0x1fac28f86371265 0x19e60db81bf039e 0x183424c8b9d0515)))) (q (q (q (w 0x1ace181851f016a 0x1be405989b91381 0x236c1e98703125e 0x29c35981d70a2a) (w 0x1f743f685970b32 0x1ac0638a3308c6 0xfec5f3832d0cf2 0xc0c24287e71432)) (q (w 0x15fc3f989810fc2 0x179428887f5014a 0x278c29240a78ac2 0x12143f380a70d2e) (w 0x260423187dd0fda 0x2943f085610606 0x1f8a053c7f30fea 0x1fd44c080a7007a))) (q (q (w 0x1b1c50a40a78fe6 0x196c0d6863b12f6 0x16542b08a17131a 0x31e2fa89568167) (w 0x181c4bd835f08cd 0x16544c6865b0166 0x2ce2b085450002 0x2cc24488b50fed)) (q (w 0xfa412187e71226 0x175449885f107a2 0x17943ee87ed08c6 0x1fcc2ca864d0ac2) (w 0x125c06d40b3814e 0x2cc3f2803d0fc6 0x261c4e240db814e 0xd3456284010d2e))))) (q (q (q (q (w 0x36c30d87e10fee 0x29c3f585950ac2 0x2cc3f2803d0fc6 0xd341bf40b387d2) (w 0x2bcc3f0898705fa 0xf43f180b70802 0x2cc2f840b787d2 0x2ce05385950ac2)) (q (w 0x158422184710ba9 0x2dc063850481b7 0x175406d87e7092e 0x16542b087ed0886) (w 0x95412780a70fd6 0x131414540b78166 0x6b40e6863d16b6 0x1fb450b898d02e2))) (q (q (w 0x2cc2ca85610fba 0x2dc3f1803d0fca 0x2cd428e40c7814e 0x158430286510a36) (w 0x127c48385950fc6 0x36e05b80a7018e 0x17640db82490f05 0xa241598287020e)) (q (w 0x23410187f70f46 0x55414782910526 0x36c4db82a30d72 0x1e8c24f8761120e) (w 0x93c12587eb0fda 0x95c39f818b04aa 0x1f8c01e87e50166 0x31c24480a7016e)))) (q (q (q (w 0x22d426883b4816f 0x1f9c3fb80db8316 0x1cfc0638489016e 0x1d82059c0b304ae) (w 0x125c24f87e3093a 0xbf424480db0fce 0x16543f987f70a9a 0x24c205bc0a70166)) (q (w 0xe02063c59514ee 0x1f844c381cd1876 0x26e42a283010be2 0x2dc4c6863b0c7a) (w 0x15e42b087dd015a 0xbf42f285110a5e 0x16542a581a70a9a 0x29c05987f3018e))) (q (q (w 0x135c02c8148816f 0xffc3f0837d070a 0x2cb42f887e707d2 0x1fdc05b873f04ae) (w 0x1fcc2bc854d05fa 0x16542b085e50a22 0x166059852f014e 0x29e2ca82c31439)) (q (w 0x17042e5854f0fd5 0x2de1978aac8167 0x6b42848c2103bd 0x1162063c56718de) (w 0x20c62440db8642 0xe6c2644149869e 0xcc2e441ad8722 0x327a019c6270ec6)))))) (q (q (q (q (q (w 0x1c456842438c62 0x1c419680c68493 0xf1418540c78492 0x18c418c863f0a46) (w 0x1fcc4c08b850baa 0xa4e48381548493 0x2a6210ac2150369 0x129432d42c381ea)) (q (w 0x13f41d586548603 0x10cc5f143218936 0x1ac3a8439b8c1e 0x1f7435f868d037a) (w 0x9401681e2876b 0x6fc47087ea88e3 0x4f42494485836e 0x166c32a865b12ae))) (q (q (w 0x124e24b89910f8e 0x317c32a86070479 0x1b1c3798acc847b 0x8c29886bd0d82) (w 0x8f42f481e103ba 0x121424984fd07de 0x1f8405287f5092e 0x1643f487dd0fda)) (q (w 0x2963f987f1170a 0x298211ec3fb03f1 0x18b40e044858b3a 0x70411e87f48383) (w 0x17543f487f7014a 0x1ec43f88b8500b2 0x2963f987e70fc6 0x163c3958b071509)))) (q (q (q (w 0xb720e0c8f90e02 0x122424681c1065e 0x17c42f5822d09fa 0x18c422187dd0fda) (w 0x7061fd84850fd2 0x1240388d03032d 0x12619780b705de 0x14ac0438c790525)) (q (w 0x240450c850f05fa 0xed4177801f00e2 0x127c38187610dde 0x13f40b38489091a) (w 0x1fa43f68d031652 0x1f741fd804906ba 0x18c422181c10b26 0x126c27e40498fd2))) (q (q (w 0x2402024c3fb0092 0xd5a043c32d15c6 0x1e0c3f580b789da 0x11b43058107147e) (w 0x1243f8808708ce 0xf43f287f706ba 0x51402040498fd2 0x337c1d8896f036a)) (q (w 0x1062bb87a30b5a 0x41c3c1811100f9 0x1f63f087f30cda 0xe040a2803308ad) (w 0xcb418c863106fa 0x15dc02087eb00fa 0x922019c7e10886 0xc203ec5730a1e))))) (q (q (q (q (w 0x4bc51f8145065a 0xc6431385090eba 0x17c414b81dc8063 0x119a043c40104ae) (w 0x9341968a3f0c16 0x6fc01880870e7e 0xcc3f8807d0fd6 0x18c402487e10632)) (q (w 0xf43f287f70fd2 0x1fac0db88848063 0x11b463d8b3d065a 0x13dc6914033820e) (w 0x18aa024c4ed0f46 0x1ba420a83130222 0x1243f581bf09ca 0xd74019878309da))) (q (q (w 0xf43f284430fe6 0x117a019c0590fe2 0x241c24485930f7e 0xa8c01386590cae) (w 0x1f943f98443044a 0x189431c867b007a 0x139461986e90c2a 0x19ec05284ed05aa)) (q (w 0x9e3f387e10416 0x340c16386bb1045 0x41c5bd8b3d08d2 0x18cc06380270f06) (w 0x1f8405985e30fd6 0x144402c87f10066 0x1fb401e87e50062 0x1f9c3f980a50fba)))) (q (q (q (w 0x1043fb40278fee 0x1f845c285590fd6 0x1fd401388fd0ade 0x9e05287f30c3e) (w 0x9a018c2851359 0x135c3f2403386ea 0x1fcc01987e30336 0x13ec48987f7004e)) (q (w 0xedc22c4033804e 0x19f43bf86a0807b 0x208a020c145004e 0x12145bd8471058e) (w 0x1cc4ef825703c2 0x137c3c18d03020e 0x106c3f080d10e7e 0x1f743f680410826))) (q (q (w 0x26043fa80270fca 0xfa43f980330fe2 0x32a019c0271a5e 0x66c3f1803309b6) (w 0x1fdc3f980270fca 0x9e01387f709ae 0x1eba019c3e118d5 0x136c50740418372)) (q (w 0x1664d9804989a2 0x141c37683bb17a5 0x12403ec4b71222 0x21c1c88bd6810f) (w 0x81a043c85306ba 0x2522052c9f10c82 0x18cc2e5850f0ae2 0x32e37888568167)))))))) (q (q (q (q (q (q (w 0xb5432f894d176d 0x1bc446c85cb0762 0x107c2ba85f881a3 0x12ac25d8aca8223) (w 0x65e1d6894e828b 0x70626884db1595 0x82e26784d5002d 0x260a116c0050e19)) (q (w 0x2cac18642498962 0xc320a3c175028e 0x139c51d424d85a2 0xd9c4dd85ee850b) (w 0xa5e2ca87fe8527 0xe82168c4b501b5 0x9b451a42dd822a 0x218417f884e86eb))) (q (q (w 0xeb624b844c8743 0x298a1dac92d08a1 0xa2c0838a0d0082 0x15444aa8c350b42) (w 0xf8613281ab037e 0x1056002850d1095 0x2bd2249c2a714d1 0x8bc5ee44a589c2)) (q (w 0x12ae1458289128a 0x2c3225dc4890a65 0x196c28c84c9875e 0x3a422583e70e22) (w 0x125c11089770c0e 0x283443d451584ca 0x9dc0d180dd16ea 0x20dc28a884b126a)))) (q (q (q (w 0x116228dc8a104ca 0xb86244865305c2 0x293421a86fb0b01 0x139c42e452584ca) (w 0x20641e688f90a4a 0x53a292c88f0d9a 0x14945c88af5090e 0xb8450b859f1146)) (q (w 0x27840d58041148e 0x227c132888f0a22 0x248c15682a70546 0xabc3bb818301ee) (w 0x149641b88a10a36 0xc2c090857301b1 0x4bc5cf86270bba 0x36621f86310632))) (q (q (w 0x248c06c852510f5 0x60c132883701ee 0x228428d82af0eee 0x1a4c001828a81b3) (w 0x38407486cd1046 0x15940d589e90082 0x65c187400384ca 0x1bbc1d684510c0e)) (q (w 0x77c44e82730352 0x13e444381bf187a 0x19c03d875306f2 0x20dc2078121124a) (w 0xc24b82af0eee 0x223c40c82a7055a 0x221a185c00110ba 0xa2c0db81bf11c2))))) (q (q (q (q (w 0x442e830b01fe 0xc43d8265106e 0x223c40c82a7055a 0x1b240fb88f48617) (w 0xa2c11781bd03a2 0x2bd2292c265117e 0x279445184e516b2 0x1ec1bc84f910ba)) (q (w 0x149407f840f0242 0xc2c2a487cd0a1e 0xabc3bb8183106e 0x364425800310f6) (w 0x228428d82a7055a 0xc2e44f888f1032 0xb428c804514d5 0x11441bc8433075e))) (q (q (w 0x3d447a83ad12ae 0x149624b80dd01de 0x114401685191619 0x76a298c8f512ae) (w 0x24f4145822b008e 0xc3c37586910386 0x384132888f14d6 0x13ac3cc453381d2)) (q (w 0x24f416488a30a8b 0x1c6434386910386 0x10bc32a885d0b46 0x223c299844b0c0e) (w 0x14c407480e11032 0xe9429882730006 0x212c24b85250616 0xa9c156877701b2)))) (q (q (q (w 0x223c450851b055e 0xde2001c89f1032 0x36627c834d0a86 0x21ec3168c5d0131) (w 0x24406c8887148e 0x5541e183c9077a 0x1ddc0c182bf098e 0x24644780dd01ce)) (q (w 0x328c2ac859319a9 0x228c551864315b2 0x33520e1c4c70c9a 0x5f42c985b50a92) (w 0x18643138ccb0cd6 0x18dc1a688e30c3a 0x12ac07f81c3110e 0x223c21f8133098e))) (q (q (w 0xe4420a885d0c9a 0x20443cc417d8546 0x126447181130387 0x71a185c93f085a) (w 0x99445f828b045e 0x11d431a88a2838f 0x70a1e4c93f085a 0x1ddc24c88a309d6)) (q (w 0x24447a88bb02fa 0x24620a885d04ca 0xf2409b84e11145 0xb444381c701fe) (w 0x10cc10682a50616 0x24fc47a88bb08a2 0x223c21f80e70932 0x5f620a885d1032)))))) (q (q (q (w 0x103c090807b06f1 0x21ec4de84a48387 0x105442e80dd13d2 0x138409b430b887e) (w 0xf2631a843f11ae 0xf240c1830b0385 0x1292185c41510ba 0x3fc45f82c5184a)) (q (w 0x228c55186350616 0x1934048817d0eee 0xde2048c41510ba 0x45408782690f7a) (w 0x26544ba887a82fb 0x5f455b88871792 0x15345e688ba8617 0xbf418c845510f6))) (q (q (w 0xf2606e88870c5e 0x344c1bf83db15e9 0x1ec1a7861d0792 0x5f455b830b04d2) (w 0x244425862f171a 0x227c001841510ba 0x135c4364003906e 0x67c2e740919146)) (w 0x4c42588a30dba 0x21b40c6809110ba 0xe41b889f0006 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,131948912115765),(2,139102516093015),(3,1139536064346128471),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,52),(23,262473816140654823666065055750),(24,468430991934431295),(25,126457260597391),(26,120960574365829),(27,66800826099900788803485832),(30,990909030037299348),(31,1098999269653364869),(32,57177960472612),(33,68725986549789),(36,9408979012007017218252),(43,9076843046387410083975),(44,633902378470181062233403498656),(45,113260906135695),(47,9408979023553701060770),(49,1148550411634647175),(50,64987179143083960426365063),(60,61964864567030738534408327),(62,633902378470181062233470271574),(63,923348437818286213),(67,633902378470131515487186321494),(75,918838238302544004),(76,604186074244249557507080036548),(77,1031445275242733716),(78,4442283510990026350577335271522436),(80,1335399),(81,1144001177240477729),(82,77380144817416823284498470),(83,1010196855158174859230102298690),(84,95668115996815),(85,515045321926098099812703469702),(87,17249050720),(88,29140078272532),(89,1148550411634647214),(90,3837377681477190885412),(91,77077913371533560258298015),(93,10939580516),(99,74357719596867475296821253),(101,77078356138419077612617814),(103,67),(104,5192928284428313634194192244326562),(105,66496823744056356223737996),(106,1085494519158989007),(107,1466523),(108,72544072541028086879649924),(109,990909029768396933),(126,139653010792606),(134,9335011878529454563485),(136,9408924972110761762978),(142,1139543211977121952),(145,1080987069898653840),(148,66196547657539709675143308),(150,8560329692229227577479),(151,1031441426750709908),(152,995397782834733202),(155,8043748802220925706402),(156,9445881521099398504638),(160,508960089106194461),(161,73753330465034202685972497),(162,9335065932723589333078),(163,470474342650882534234549002381),(164,64987179291709346206105745),(168,66497856833787026402918545),(169,8117414156583860076684),(175,5192923313018056930514795263197204),(176,1153060606586691772),(178,139103590490275),(184,68726725247027),(185,3099323249499784232966),(191,508960089374457885),(196,68009936450019195381588112),(200,222108194734179),(201,218259904036963),(202,224307217989731),(203,68727664648261),(204,9445872500154369015956),(205,123703179010133),(207,9445746392767196111008),(208,75566940564456010818404530),(214,1135030266232471759),(215,563012082606710829),(216,454892702778236933),(217,10773348927599370608644),(218,11544076420),(221,1148550411634647206),(224,1148541614400569430),(225,72542965488657643831722130),(226,57181517258799),(227,2150190453584585937943940529537028),(228,11678310534),(229,15436464295),(244,594282856124500891624589729940),(245,563000536124137532),(246,5192928284428276691146653620740244),(247,37480611392548597035008028),(249,8855419053362740609158),(251,14647097636781151133702),(252,68725986992208),(253,9039863975001919627396),(254,747659117976141924),(255,563000536660934676),(256,626471413245770012429454573768),(257,102266259734690),(259,9445818459157327061168),(261,123709488201863),(264,563009333223735334),(266,628946386297930151885490397316),(267,139104395993301),(269,4949474988141426546028659145416852),(270,5838979091),(271,2656412220204165152772),(272,563017030140862524),(273,9445818437715709108369),(274,1153061704957296799),(276,1139543212245262498),(278,1139536058171293783),(280,3355828239),(282,508960090381082641),(285,77380144857966262831538351),(286,563012082338537545),(289,8892393620049025999012),(290,76775645059170552631640265),(291,391859351096565788),(292,66196547783641049131622548),(294,860291443549528221),(297,3984965149812410785837),(309,1085491219550281888),(311,7748474768760792842387),(312,633902075796053850299794325710),(317,138554573168781),(319,1148557009375371469),(322,140202162618488),(329,40878446666603678975598469288791932976),(330,9335097462319832662148),(331,4612194982366663966773),(334,544759509646406076895413289100),(335,13429788191944442740780),(336,1022421581635739802),(340,68725651234845),(345,140200551743650),(348,77380587539282836839481501),(350,722987209224468274106188791845),(352,1842008532686258180),(353,720662262109577349),(358,105014904504479),(359,9445746390018014355616),(360,1013427027905249413),(366,127008023134343),(368,527407191603052186706704310325),(371,1144046260170203241),(373,80273342496881),(374,262473514794756239832910438404),(375,802216581217963559589350285382),(376,32039670540110861615415300),(377,1013431426489106595),(378,887298196832829572),(379,896305396087570564),(380,950348591616016516),(381,124804368744580),(383,138546787311701),(384,563009332217085981),(386,7674566198024459092103),(387,1031448024021835924),(388,53331616145440),(390,103915527094429),(391,11953940561512800755716),(392,11953940565911115702276),(395,116561655931021),(400,68727664812109),(402,74357535124984168784773257),(403,1026932878649892996),(404,1026937276696404100),(405,1026937276964839556),(411,436899746758778909),(413,1884323),(415,2150158273188931589491075288940550),(416,123709353918621),(417,12027736546106405347334),(418,807168341448901064183173947460),(420,1085494517682479270),(425,140200551743609),(427,77077913371533560258347208),(428,671095725086253109),(429,1035945575865442438),(432,139100905914530),(440,954878033323925636),(442,3911007009242331013124),(444,131951194325124),(445,121502545084448),(449,1035944470648791124),(451,633901773675207329297907171490),(452,9003056068993060733060),(453,102266460979345),(454,3210111786588733227012),(455,15053020595190753755202),(457,923326993851793540),(459,140202833707143),(460,932334193106534532),(461,10256777061285279285278),(462,9408947495607328972962),(463,986377388634980484),(464,138552828133500),(465,557138912068617926376648736870),(467,11953940565911451246596),(468,132503634845858),(470,563003285440184340),(472,1148550411634221218),(474,901254202544546668358113001492),(487,42374132442593672772134381995492262023),(490,1013429776953188487),(496,4612163456619516715061),(499,563000534513369133),(505,436895898267099168),(508,563003284902903825),(513,626471413061253001856599474333),(514,16980386007),(519,905311496569012357),(520,262474724200155164433950539806),(529,1098995421161267333),(532,1080987069898621072),(533,139653010866334),(536,508966138500743185),(543,1966243),(556,120960574849172),(560,1153060607929000143),(567,9335178530960543686844),(568,57179235549189),(572,5756041750219114651709),(575,604187585475324561788092661965),(576,2535563663694314068745031096877060),(577,628947897159989211547749826710),(578,563012081197588525),(584,2535563671855448907461402672087084),(585,68725651234869),(590,120960574849181),(592,3910993503941007040542),(593,9335137994714801209506),(595,631425591254555267487008948396),(597,37480611392544198384386070),(605,995364243904102453),(607,1139534415614607388),(610,1787976885251268612),(612,33853944789817235360546820),(631,131948576833616),(633,1071984270166769830),(635,9408924972109419585698),(636,127008023060627),(639,68726054076475),(646,16979255381),(649,53881573187643),(650,37783064370525570580578357),(651,16912310364),(658,594258674693095143397573328949),(659,1062977070777794724),(660,1148557008704086178),(662,9445872513900546457788),(664,2535578526833688868117143112482836),(668,56826413324834500674486412),(669,468430990793498671),(670,1144052850327527509),(672,563007134804648013),(674,1148549860804132894),(685,6912925769),(687,8412201745202163761205),(702,32988905840659),(708,7181320242),(709,68725584339004),(710,1765445692438200350),(712,65894242622850079749456006),(721,13429734148748914294828),(722,13429788193594314162220),(723,16107765865),(727,436899746289016849),(728,1153060609002799277),(731,584376917884791657619460227261),(733,1080994217999302828),(734,1002763471676183598563062243394),(735,139103590449315),(738,508963939410526255),(739,1648378493358686254),(742,1135023664799875122),(744,81920394698802),(749,74357498236005668643004591),(750,950370033166598281),(751,563003284903239712),(752,139102583947384),(753,56631627538505),(755,110620881945345169050697806),(766,4169459613798484222000),(782,138003139313814),(784,1080922741421121609),(788,9076870067985173766183),(799,1044961022397030596),(805,1148555905367113890),(814,1026930677142986857),(816,544994935452770357),(818,3099179117818564100100),(820,1153060608667254972),(825,69822882403525879189782660),(826,9408978976266580131912),(831,454917444139032629),(835,1751936540138848260),(836,8892375591354986168456),(837,66527634972710),(838,1787965337157812228),(839,414377898519330836),(840,1751958533056086060),(841,1823994134176776196),(842,3318039),(844,468429890140897318),(846,10805313564),(847,15089760920264280948740),(849,468400752075923463),(851,2597141),(852,609136020496080754006671147156),(854,3252503),(856,139104663568468),(859,70126220901799928511668391),(860,32038784983802034472189980),(863,3252517),(865,3350821),(866,1769972931565568044),(867,14352044320389790793794),(868,1783483730447679532),(869,14499618272979467206722),(870,1819512527466643500),(871,1842030525603495980),(872,33853833920188962826453008),(873,1135026966690889852),(874,3350833),(875,1035947774888738918),(877,168797668373308219157782227323025587585030),(879,563003284634443793),(880,1153025970829262897),(882,508960089911697440),(886,1153045214430617760),(887,3252549),(888,1148557009375518910),(889,3318085),(891,15503794339),(892,3252551),(894,725132322269470741),(895,9261364524271848161428),(896,14942340130748496445506),(897,14610298737421724516418),(898,139104395829405),(900,544996034964398118),(901,10804772892),(903,1148550408748392593),(904,563000534983155748),(905,66498778860209895488528420),(906,80273342496875),(907,1026900988382969956),(910,4612194982366663966756),(915,900800198816596040),(916,954843394345042004),(919,1134987379439861884),(920,139647775719556),(921,64383048450337848956264596),(922,963850593599782998),(923,1035908187637710950),(926,657604719426961424),(928,720657307595481097),(929,414377898989232148),(930,1080973871395962929),(934,68916188025306308254924816),(942,1031445275242807497),(945,1044961021792911492),(946,1008886589873487968),(954,9335137992517053128864),(959,140752589652175),(960,2535563673063931951170668437274656),(962,125908377215123),(963,711649014467035166),(971,8892371098751414640836),(976,1153060607123661005),(978,103907406004260),(980,995412629462950021),(981,309519165997544756919897989124),(982,981897982156275784),(986,1108016365720748195),(988,626464157218677831915835392145),(991,77380144857966262630260912),(992,77380661434341676591579256),(993,125908377215139),(994,307042076661112988414421516332),(995,68725181653069),(996,9445818456958840709280),(997,57181517570055),(998,131956831363177),(999,1139534415615606868),(1002,56631627382820),(1003,32038969428721474224758790),(1007,486445941139087380),(1015,9039760383413524357277),(1020,9335137994716412084412),(1021,69218862368687170989236274),(1023,486445941139210293),(1025,468429891147628597),(1027,1085494518890438791),(1028,9335151512112833798364),(1029,125357748330601),(1030,1031445275377049801),(1031,2150098844208105591415719610859524),(1033,3910984490694438273046),(1034,262463237818372264577114210310),(1035,119860593524856),(1037,77380661380311125580972207),(1039,80273342496888),(1041,32038969451238373051219972),(1042,262463237892181762718379950084),(1043,633901773675297423283573186764),(1050,57177154953221),(1060,539028040540329225041730897541738329587716),(1069,1139543212245614780),(1077,563000537063768090),(1084,57177826041861),(1090,9408924972109151125670),(1096,508966138500735047),(1098,1067415241073745991),(1100,9408979014206778736828),(1109,8449577176790673694879),(1110,56630687973455),(1111,5839167510),(1112,563009333223923780),(1113,4612194980716322824245),(1114,1148541614803255456),(1115,1139532216055480416),(1116,56630687899670),(1117,4026966036),(1118,2535563671855190644012429787316228),(1119,4161183766),(1120,47832916992031),(1121,9445881522748330311893),(1122,1144000073769394261),(1123,262469584678947763226843168772),(1124,990895282651799685),(1125,8744711522236567945300),(1126,1153060609405583580),(1127,9335097462319832735945),(1128,1148557009576755388),(1129,10805313566),(1130,62870599701049876713406600),(1132,9408979022454189777058),(1133,508967237542551600),(1134,17247993976),(1135,4169432591649823129647),(1136,1040457422434017446),(1137,1040449725517078678),(1138,9003024534998502449353),(1140,8486529217774857560160),(1141,262470492295739760873408970758),(1142,490925348289396781),(1143,116561051746388),(1144,990909029768831124),(1145,9445818456959310438560),(1146,3557064724),(1147,9445872508951536042172),(1148,262470492037476332793191841836),(1149,7933005284632488460420),(1151,1153060607593439420),(1153,29140413980717),(1154,9335151512112028041378),(1156,1044947826982305928),(1157,37480722248663321169739820),(1158,9445872513900143747292),(1159,9445872508949925167261),(1162,116559037857876),(1163,117658549485654),(1164,139652272136220),(1165,3136216737647807332357),(1166,1153045210403151953),(1167,66527836299334),(1168,563017030140600349),(1169,959379434061930644),(1170,905311496099233937),(1171,1787976885721022468),(1172,77380587570812985120686244),(1173,126459139006569),(1174,13429734148748914237484),(1177,9076843046385531273315),(1178,4026966052),(1179,37783470270965980770877486),(1180,37783101313563761207377956),(1181,1008924524165496928),(1182,4161183782),(1183,436895898602479645),(1184,454917443333685301),(1185,1153025970023956541),(1186,4094124054),(1187,62128916783121),(1189,468430992672440327),(1192,508960089106333704),(1193,4169432588350818664516),(1194,59380540940341),(1195,563009333223923732),(1196,4612172464368527114300),(1197,68725651431484),(1198,563003285440069692),(1199,4169419070955336572998),(1200,382843355278901268),(1201,900799097895395409),(1202,382851053202612229),(1203,53332018462749),(1204,25995041347459373848502278),(1205,9445881522749001547966),(1206,3557081110),(1207,9408924972660920287408),(1208,66498779238544706425299091),(1209,62870636653085369849487502),(1211,563000534983155732),(1212,1031445275242299525),(1214,9335137994714465665188),(1215,4868332964281059952614886513688712),(1218,508963937866719277),(1220,1098999269652930707),(1221,1139537157682937943),(1223,802216581217963555740656402436),(1224,563003285440143392),(1225,1148531168368648312),(1226,1098996520874180756),(1227,139104664338552),(1228,5903665250101810143293),(1229,562997787881807901),(1230,9445818464106941358256),(1231,66800826302577616448790664),(1232,69521647356559219467255944),(1233,66497856833787026402869393),(1234,631419243840446821342454792354),(1235,9335178533710396661980),(1236,77380144830927622167199917),(1237,1031448024424554697),(1239,60480119693382),(1240,1135030266232430748),(1241,9445872500153832251552),(1242,633901773527669425848631042248),(1247,4169432575156343152648),(1251,9334710100518767632471),(1252,66497856896837421320347796),(1253,126457259958377),(1254,9445872513900143747260),(1255,1135025313731870844),(1256,609139043474784634827592032327),(1257,77380661366797577248817318),(1258,139102583545977),(1259,9408974517204488781863),(1260,9445872500153832145056),(1262,8892371100950437871782),(1264,131956697145449),(1267,4058752127208035786790),(1268,6778429460),(1269,8560329696077853819015),(1270,1013431426018943123),(1271,1080989268317249641),(1272,1085493418036633764),(1273,1080980468465827889),(1274,42540427933790804778730348264128422098),(1275,123709689618636),(1276,123314344747336099095494722),(1277,140202833707128),(1279,53332018454557),(1280,131954818097257),(1281,1134993975838171159),(1282,9261364533069014925476),(1283,4464621031974131597329),(1284,125358687723606),(1285,9298185943824139460677),(1286,55529364168754),(1288,563012082606768181),(1289,851249056633888821),(1291,4612172464368527310884),(1292,4169432588350818648072),(1293,140201424052344),(1294,123314603042287727034376258),(1295,567044548113797287115417518152),(1296,1008927826794610844),(1297,53332421115933),(1298,68723033915437),(1299,633901769136772302178475384885),(1300,6912647190),(1301,5192923328738667914020240177209492),(1302,490942942623146004),(1304,15301746793),(1307,53332421550112),(1308,73753330465034204296585233),(1309,1148536116305559672),(1310,262463237855265752723526688774),(1311,57181517660230),(1313,7674777890300112208007),(1314,77380661434362020106969276),(1315,58281029312565),(1317,118211191496824),(1318,5838880775),(1319,139652608147660),(1320,9408924948467973095583),(1322,436899745483694101),(1323,62129588469840),(1324,77380661380308926490812592),(1325,6913040437),(1326,16912310332),(1327,37783101295547713162223652),(1329,3910993503941141299230),(1330,544758000333995134207485255828),(1331,8389484636),(1333,30225949719762040749342724),(1334,1148557009576886460),(1335,9445881487010175377565),(1336,2535581007852144903101537122107421),(1337,486445941138825221),(1338,37480832969660160073408558),(1339,4464607521177263185969),(1340,58830852235300),(1342,6912622614),(1343,68725651152941),(1344,5192923329947888899567644306800796),(1345,941309501624598536),(1346,4094124070),(1347,9408924948467973087389),(1349,9445579739236997152790),(1350,59380540940324),(1351,138552894521374),(1352,1139533859148005463),(1353,4058752127208774099017),(1359,1044962120633180246),(1360,3431418694817707868166),(1361,17247993968),(1362,1071983720276877513),(1363,9408924972110828986569),(1364,9003002018100078477460),(1365,68725181423645),(1367,108312969494662),(1368,37782769240639187515318308),(1369,468407899371388964),(1371,1040449725718405270),(1373,623995532539951397781544075412),(1374,4612240007916302082068),(1376,2271899778577775274351287710793772),(1379,68725651497020),(1380,77078097884011393944461478),(1381,981902380337037398),(1388,1148557009039884445),(1389,9408979014206107541666),(1390,8892371093253386739848),(1391,1085487370991116408),(1392,1085491219550249117),(1393,1148550411634647238),(1394,139652406370436),(1395,118211727753246),(1396,118210922348574),(1397,906206264896267624863181963310),(1398,4612194982366664065072),(1399,1139534415615606904),(1405,594281344819589377503037358216),(1406,1044949476249747589),(1407,7674750867053080666247),(1408,7564070402610823307400),(1409,66498484090639526938181777),(1416,463918595878494230),(1419,77078097884011393944461510),(1420,981886983952621719),(1421,62128917282889),(1422,68723033743380),(1426,68725986557981),(1427,1148557009711120574),(1428,62128917127200),(1430,4169450606599229276177),(1432,126457260597382),(1433,5839167519),(1434,64380760693730304969900069),(1435,9003074085041173471396),(1436,1108003720128938134),(1437,140204712829085),(1438,5838782486),(1440,1062977070777933987),(1441,454914145604149268),(1442,170158797759864815615706548080821821030404),(1444,981901280825409620),(1445,67076786634805),(1446,990909029500035205),(1447,86321663098964),(1448,139104060448925),(1449,563003285440184388),(1450,1085498917339742412),(1451,9076883578784056991945),(1456,18777495598732707600222072009180463110),(1457,9408924972660920205478),(1460,56631627382837),(1461,1153025970829394077),(1462,140752589652176),(1463,1139534415078768788),(1465,15089819494550180372486),(1468,1108003719927685270),(1469,5838979094),(1470,905310946343420049),(1471,1098995421161300116),(1475,1108003719927357575),(1478,1139528917520589001),(1479,139102651064477),(1483,5838782483),(1484,716158662347989127),(1485,87970057216021),(1489,563017029805056045),(1490,53331682910225),(1492,936859236700815493),(1493,8781695141207319584934),(1494,72845344589573134576918664),(1496,53331213148177),(1498,932355637073444999),(1499,1008927826928844958),(1502,3837377684775725768740),(1503,9408924972111030313161),(1504,8560329705974398500998),(1505,1153054010859290829),(1507,711654512695975969),(1509,1080973868241920017),(1511,14831853648),(1512,981897982155816976),(1514,563003285574426644),(1517,589329584920792349826102902918),(1518,37480611392548597034950684),(1519,1144000072963760149),(1520,262468980437407891996025266182),(1522,454910297112125460),(1524,963883583378350223),(1525,65894242622850078675615876),(1526,1022438075987951764),(1529,86321663099000),(1530,1144037465487163550),(1531,468427692459982865),(1533,1026938368556441637),(1534,9298059812248247607377),(1535,1008926177124515936),(1536,262470492037476332790507159556),(1539,68723436593188),(1541,55528894382100),(1542,77380661434355422500454590),(1543,8744747577974843482260),(1545,1148557009375502524),(1547,1148557008569884834),(1548,12818636853),(1549,1148557009576755357),(1550,120960574890117),(1551,8117526773515532419205),(1554,9445881522749001294014),(1555,50583239294995),(1556,9999654948),(1557,50583239565331),(1558,468429890140897288),(1559,9076870068535266394247),(1561,9445881521099197178046),(1562,6912720949),(1564,436899746758762513),(1566,66527366086664),(1567,468414496642465809),(1568,3837283095438514511909),(1569,9999712309),(1570,5839142931),(1571,66527366406229),(1574,3394583752918373408805),(1576,56631627259952),(1579,463926292661215285),(1580,57181517570121),(1583,68726725238869),(1586,4169459613796068098093),(1587,563012082741321781),(1591,55531914469381),(1592,103907406004244),(1595,5704687621),(1596,12684927108),(1598,68726724976693),(1599,508967238012370989),(1602,12684795957),(1605,56630687711263),(1612,46733271146525),(1613,1085495618804056136),(1614,9335151509363181977757),(1616,53331615809553),(1617,9445872513899338244253),(1620,508960089106333703),(1622,71636972226331059244212378),(1623,102265185853586),(1624,468414496642482183),(1625,10805813278),(1626,1013429776953188485),(1631,9003096605238333579453),(1633,124809201172684),(1637,9408979022453518598306),(1641,9445818437715709255840),(1644,544994935318159380),(1645,66498779238544706290983045),(1648,7637744768020833747080),(1649,77380661434350473154125944),(1652,1026935627428962436),(1653,32989308690452),(1654,77380661434351572666007672),(1656,1031444175731146949),(1657,887266307975118901),(1658,262469584605138265084973432836),(1660,123159665287326),(1662,6107619350),(1663,3099179116718851145732),(1665,712723),(1666,4161183791),(1667,17614238568165740544017971682778382365),(1668,1008923424519667808),(1670,6778486837),(1675,32038858784289677948207133),(1677,1026886689765105714),(1679,5839044639),(1680,454903698095996936),(1687,140202833838288),(1691,7822131103828367884341),(1692,5192923328738667914020240177209365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a009c4b511e1 0x138455d40038006 0x15d41a68afc8123 0x9a613089a882fb) (w 0x2142185c47d0a0d 0x1da21e4c8630336 0x2a7a20ac76b0336 0x16ac2bd44558aea)) (q (w 0x180a252c6010bfe 0x1a042b885a90452 0x14ce3188aa88a37 0x9741d4830d1391) (w 0x127c3b4454382ee 0x262c42b454b892e 0x153e54888528a9b 0x154642a8bfb1519))) (q (q (w 0x15342a886610459 0x8b611688548aa3 0xbae66d897105d5 0x285c3ef80dd05c1) (w 0x106c28342e18356 0x1da4286876a8af7 0x163e0d587128b03 0xf8c27944bb8976)) (q (w 0x19fc305844e89e7 0x16762ca89388b2f 0x165a098c1310295 0x131c5a445978606) (w 0x2f5417f45ad8966 0x1dc17c45c98a1a 0x36a161c1210586 0x13f206dc0110f52)))) (q (q (q (w 0x1344b445cf891a 0x17561328289050e 0x33c14483750519 0xda61968368851b) (w 0xdd625b89b50a0d 0x33c0208a4d005d 0x1202017c1ab04ca 0x9d4240c0cf055a)) (q (w 0x38407484808beb 0x256459a859c8bf3 0x5e4182459d8b2a 0x180e02b89ea860b) (w 0x186e28680071085 0x164230fccb515f9 0x1646209840707aa 0x15e1a880570701))) (q (q (w 0x7ca1a8c01117d5 0x27b425681f3802e 0x6c0f944ad897a 0x15ee0c3857a83e7) (w 0xa24146860d18dd 0x190619689d28c57 0x1d4a32ac5951659 0x5c1a8465f9796)) (q (w 0x12cc26381f286a3 0x12bc26081f28967 0x10fc2738ccb098f 0x19b620981f28cc3) (w 0x17d613285f50515 0x7ca33cc98906f1 0x15ec376867f89a2 0xab447686568d2f))))) (q (q (q (q (w 0x1ace25c89888d43 0x15ea35dc42f16a5 0x33c422b457b897a 0x12bc1ca88268d7b) (w 0x1b761dc8c1c8d83 0x9a374c3ef09f9 0xcc41eb46fb917e 0xf5e07b89228663)) (q (w 0x1c1e1458265004d 0x1bfa386c3a9150d 0x15d45d546ff8c2a 0x1cae15380268e27) (w 0x238a39fc93d004d 0x1464228475181fe 0x4a415d80948ea7 0x2561ca81770492))) (q (q (w 0x2ed2094c0dd1639 0x133c30f4249868e 0xe5618c863e868f 0x8ee2e9823b0ce1) (w 0x11fa30fc6151409 0x3e4168447f8c62 0x225c002884685a3 0x236c0b386e08c7f)) (q (w 0x25ac42585c11652 0x1ecc29486770de2 0x41c315475f8c66 0x305c102878b1086) (w 0x1ecc16282b305aa 0x182c1af89408c57 0x11a423685eb1086 0x41c2c985b5004e)))) (q (q (q (w 0x1f3c3c581f30cd2 0x17042a784df09a2 0x25ac612875f1096 0x14a4319862b0de2) (w 0x193431f84630cee 0x214400080050f66 0x16c21afc001000a 0x306401345b18d02)) (q (w 0x5ac3a382230c57 0x1d7e2868681057e 0x9743f785ad070d 0x29bc38682d509da) (w 0x1a0415f875f0f16 0xe1e28688510f66 0x2d2441480a50459 0x24f42728031005e))) (q (q (w 0x1e2c2768027037e 0x21441c3876902d2 0x143442384630d02 0xd7c47988288063) (w 0x1dd21c3c50d0d02 0x20a22d6c50d097e 0xe1c42285ad0bc6 0x160425f8b511196)) (q (w 0x143423185e50c9a 0x153c26e87ce870f 0x14022c0c50d08c6 0x34442840318062) (w 0x118c34080310a9a 0x13ec244850d0f66 0x128c3168cbe8063 0x1594414822d1196)))))) (q (q (q (q (q (w 0x1794326856f0706 0x16b628687b308c6 0x16062d680310b01 0x146c3c58c8b1089) (w 0x1034017822d0b02 0xc42a787cf097e 0x118c01382650b5a 0x23cc28687b3108e)) (q (w 0x1434231854f122a 0xfd41b740318d02 0x45455b4197832e 0x8c61188238881b) (w 0x23d408081a90901 0x8e645f893d1176 0x12fe2b5825703c5 0xf2228dc0b310ad))) (q (q (w 0x32c20a2c14509b6 0x21c1e44581849e 0xf22043c68309f6 0x2fec29045ad8382) (w 0x20fc11685630606 0x164c04380271056 0x16d40a286830cd2 0x51434186690b5a)) (q (w 0xafc64c8414810f 0x20fc01380870546 0x11c1454087831a 0x23d42fc81de828b) (w 0x21c39583a0882b 0x8e41cd844c8ac7 0x21c1d080270bf2 0x6e43668695107e)))) (q (q (q (w 0x1cfc2b1821310b2 0xa1c2fc80268ac7 0x21642b1895702e2 0x158e41f80870742) (w 0x654355839b0c21 0x336436786c50472 0x9c35082a70bf2 0x194c32888590506)) (q (w 0x20fc04383a10ac6 0x1cfc37d81b9037e 0x13fc22386588507 0xb0441181950c7a) (w 0x3845128d0d037a 0x24f461a88bb01d2 0x2164141802704ca 0x20fc04383a11002))) (q (q (w 0x65422386108507 0x6fc31e8b730cb2 0x34341458823037a 0x22ec07480e1144a) (w 0x200442c802704ca 0xe6e41f80870742 0x6a41788abd1695 0x1b244f488f50326)) (q (w 0x9c0df82ad0bf2 0x21c1d08859045e 0xa0c1cd8291107e 0xb24366439b8e0e) (w 0x1a4c357810b058e 0x137c3c640098012 0x158a2d6c1050ac7 0x158e1e4839b0202))))) (q (q (q (q (w 0x16b42b18c770011 0xe6c1408027144a 0x200442c83c90506 0x21e04383a1107e) (w 0xa06074891b04f9 0x185c0db89d10a4d 0x68c2c985ef06da 0xffc51c81e105fa)) (q (w 0x1cc4df84bf140e 0x15a41ae85e504ae 0x784314836c8507 0xc3416f881a8737) (w 0x12c426181f28a4f 0x9c621845a8ac7 0xb8c37645ad8876 0x16022f1c4fb122e))) (q (q (w 0x24dc1c782c1037a 0x196c06f863b0b36 0x21842c0c76b0cb2 0x178c24484b70972) (w 0x216418381f3079a 0x3742f280871002 0x22ec13282750052 0x218434183748bc7)) (q (w 0x21c48b88550b3a 0x13ec45d80dd0bca 0x66634181988c53 0x216424484b90b01) (w 0x218a2c0c0291002 0x21842c086ed0cfa 0x178c0f983cd0332 0x37413a8629060e)))) (q (q (q (w 0x21c48b82651176 0x9c1ae85e509f6 0x16b431886288333 0x21c0cc84a9004e) (w 0x1bb40f9419986ba 0x1e322c0c68313b2 0x19b22f1c78b0a1a 0x18c435e4407880e)) (q (w 0x362334c4390c53 0x14aa06cc34d1752 0x116431380f918f2 0x3e44bc466d88ae) (w 0x1a863428b6c8d2b 0x1aae60f84cf080d 0xe8e1d185e503e5 0xe8a357c4d71119))) (q (q (w 0xde21d1c4d5099e 0x1aac066837f00aa 0x1abc3cb8ab7069a 0xe8c20983130026) (w 0xd3c57f8b3880ab 0x3c405082f6819b 0x2841c943a3983a 0x184c0668c1d01e2)) (q (w 0x104c189801311ca 0x2682009c0550872 0xe8c17a8b39022e 0x4c297880d0416) (w 0x15405080f1183a 0x115c10582f4819b 0x3c405080cd0c26 0x4c02a8439183a))))))) (q (q (q (q (q (q (w 0x15405082f4819b 0x33410584590636 0x133c00d40558026 0x4e00984d500aa) (w 0x4c25484b513ed 0xa1c3068a3e8027 0x213427d803080ab 0xc42b5884a8063)) (q (w 0x15bc4144031909a 0x2142018c84d0062 0x20a448a89b30092 0x13ec41f803106be) (w 0xc6341884d108a 0x210a024c2af0e21 0xa8c2938a0d0b56 0x9c11180cd84ca))) (q (q (w 0x140c5d883e90e8e 0x1ecc41485010a96 0x296c01341178cf6 0x6fc05288430417) (w 0x45c27b88450706 0x29d208bc67b0f66 0x30d44aa822b051e 0x9c4218c510406)) (q (w 0x25ac4e688450ba6 0x213c32186f100be 0xe94425867b0f66 0x88c20e80cc851f) (w 0x5a43a38769004e 0x19ec3d9811702d6 0x139c4208b49051e 0x23bc26b8ae709c2)))) (q (q (q (w 0x33642886351096 0x14c208bc50d05fd 0xfe2111c957145a 0x252c004416d82da) (w 0x183c219828b050e 0x1560df8054851f 0x55217fc5670169 0x4c60fa82bb0262)) (q (w 0x7d60de81050515 0xe0e1818ab10169 0xc542d585770a45 0x1ec08a81208747) (w 0x3d4077839287f3 0xece1d985a28953 0x1d22291c5690331 0x59c0c5850507fa))) (q (q (w 0xa3e305828e8a4f 0x1564504851b10b9 0x305c430451b8ad6 0x1edc42c8bfb0472) (w 0x23d416a878d058a 0x8cc11b893c8473 0x15ac12785ef0467 0x183e1888a188a63)) (q (w 0x37407b8b1d0ed5 0x1abe44882ee8d57 0x301c63e81ab0765 0x2fec3d243b383ce) (w 0x6dc1d881bb14a2 0x1edc61a828710ae 0x15c468688548ddb 0x294456582a3133a))))) (q (q (q (q (w 0x1edc1d885cb09ca 0x129237dc4ed0cf6 0x2b2c052882b1506 0x13c4d784e50b82) (w 0x3140d28009008e 0xb7c45d8275106a 0x19ec40088590546 0x25b413286ed09da)) (q (w 0x156452d8855037e 0x217c01386fb10ae 0x139456544a582f6 0x1cc0d1882b13e2) (w 0x1d241258c3d03ba 0x2154252870f14a2 0x215c0df855914b6 0x9c42f84ed0df6))) (q (q (w 0x69400444a582f6 0x99445d8275106a 0x289403680088ddb 0x98c4308c3d0e92) (w 0xa8c1748c130496 0x296c08088550dda 0x156461a896d03ea 0x19ec4008859037e)) (q (w 0x164c65f46fb84ca 0xa8c13a865717f6 0xba443086150c72 0xec42e586f11866) (w 0x19ec3db86fb10ae 0xda4415465784ca 0x14242ba83e90a8e 0x164c28f85fb0bfe)))) (q (q (q (w 0xda60108a730056 0x110c2d8808701a1 0x21642408cff10c2 0xda2068c67b0f6e) (w 0x302c3eb80d10c66 0x2cc42a8bfb1a1a 0x4040db81b90b96 0x7d4144828710ae)) (q (w 0xb64169851b186a 0x99432b82c506a6 0x19ec4008859004e 0x34642f84a50f1a) (w 0x2cc0dc8bfb0fad 0x216416282d3050e 0x2482059c2651002 0x1bc461988610c72))) (q (q (w 0x19ec13281f50166 0x12943c680270b96 0x3440c1876b122e 0x6940d480088167) (w 0x7d416481010fae 0x9c1328c3512da 0x21640598857037e 0x1dac252878d1002)) (q (w 0x2ce42e80d10306 0xdfa068c0f7025d 0xc643c285dd07be 0x5ec5db42d38f86) (w 0x12d422981210872 0x15cc21c835b00c2 0x177418c837f070a 0x10ec16983510f86)))))) (q (q (q (q (q (w 0x14ec67a40618f0a 0x154152835b972e 0x2184445877b037e 0xd6c02a43698352) (w 0xa9c1578771037e 0x6a42c483690d56 0x374216826511ea 0xd6e06e88bb0872)) (q (w 0xd6a1b4c49f0cb5 0x26c04c849d0b6a 0xb4c1a8802700c2 0xdfc2a48573065a) (w 0x189c18c8631070a 0x1e143e185dd0876 0x127c157897680c3 0x2294437877905a7))) (q (q (w 0x114e1dc84cc86b7 0x28a2252c3d90021 0xf6c1a8451b81fe 0x1e1421d80610772) (w 0x205430685c48a77 0x21a415780b104ee 0x1626433886d0eda 0x6a430685c5101d)) (q (w 0x9f613e8277034a 0x13f232bc24f11bd 0x102c1a846fb8ca6 0x95c47c8739074a) (w 0x195c37d85f10b9e 0xa9c156876b115a 0xfa4216827d055e 0x13bc16987710eee)))) (q (q (q (w 0x341a2e7c3e90b12 0x195c15284fd091e 0x21c405888ad04fa 0x2184450888b0ef6) (w 0x15cc02285cf112e 0xbe406e85490aee 0x307404d8395093a 0x10b406783190a76)) (q (w 0x1842c883e90872 0xe563c2843b0f86 0xe043b188cf0949 0x19b4237448f8c4e) (w 0x18c41a884c70776 0x1d22237c43b0c4a 0x10c6002885d0862 0x123c2bb83db08dd))) (q (q (w 0x1842ee8319072a 0x9c3c2843b0f86 0xe56536886280c3 0x21742c9827d0546) (w 0x26c4002854d0862 0xfa41dc84ef084e 0x95c37d85f084fb 0xb4c3bb87390802)) (q (w 0x100461c442792ee 0x109c45087570ef6 0x10c62c48870884f 0xdfc1a584c7084e) (w 0x9f6022848904fa 0x12d41ea8a4303e5 0x1ec3ae83191356 0x184211878506f2))))) (q (q (q (q (w 0x102c52143d58c62 0x109e0b385008817 0x1761bf805d006d 0x109c02e83e909f9) (w 0x9f420584c70862 0x11424480dd019e 0x15cc096404580f6 0x131c23e845280bb)) (q (w 0x1ec1a7824906fe 0x4b43e68044825b 0x1ec02e812f004e 0x108c3c2837907aa) (w 0x184068875d0c62 0x131c1ad40458632 0x37401383db00bb 0x1d741ea8045025e))) (q (q (w 0x172096c06101a2 0x114096837f0696 0x1e141bc807b07aa 0x108c0688319004e) (w 0x1d7409780dd0c62 0x1ec17b404580c2 0x5a02ec38506fa 0x10243ae83b908fa)) (q (w 0x18c4211857700ba 0x18402287c30f0a 0xa54266407b8632 0x107c03d839f05f6) (w 0x1142bb805d0772 0x184068875d0846 0xc6431887c30f0a 0x10f421d8350808b)))) (q (q (q (w 0x12e02582c080bb 0x2c0a030c631166d 0x10b4227407b8986 0x23e42488ac681a3) (w 0x4be37085f0825b 0x1d0a085c0c50215 0xf2c09b427d81ce 0x13445f413786ee)) (q (w 0x18241f3404d927a 0x94e1098252852b 0x1c6a18ccc4d0169 0x32c21a5c5a503ee) (w 0x1434043435b8ade 0x63402c43778886 0x245c03e40598d06 0x1a0c27d8059000a))) (q (q (w 0x1640c6867480b3 0x1661ae84fb080a 0x1dfc08e86c1149d 0x214425b862f008a) (w 0x63443189b30a1a 0x1663418059080a 0x1f6286837710bd 0x118208ecc35004d)) (q (w 0x347c2f143778d06 0x20a4018833509ba 0x164202807d010e 0x10142f0437d86ee) (w 0x202a1bbc37706fa 0x20ac21c84cf143e 0x20aa1bec839000a 0xdf4414850d080a)))))))) (q (q (q (q (q (q (q (w 0x15bc1bec37700b2 0xf5602c85a68797 0x15244cb8aef1011 0x159c30d88548813) (w 0xf2c20283d50812 0xdf61bb805906fa 0x16da1e5c50d1099 0x188c312864519e2)) (q (w 0x1c2d487f9134e 0x217c28687cf0796 0x1e202837700b2 0xb144658c0d0791) (w 0x247c02a802f0b82 0xc44238829066a 0x1f404383870f9e 0x1a0c3268405031a))) (q (q (w 0x17941be837700b2 0x1602003c217000e 0x265c02ac6670c8a 0x85e202818d0d06) (w 0x634341862f00a9 0x8b444c885080ab 0x1544238031148e 0x1f43e78007042e)) (q (w 0x1e2a02ac377080a 0x41c428821789be 0x20fc018826514fa 0x272018c40500fa) (w 0x1741c58b6f01e2 0x1e84212809703e6 0xc41ba85070d2a 0x15415b82bf06c2)))) (q (q (q (w 0x10140c6807d0f9e 0x1a0c1bb8007087e 0x7ca003c02700b2 0x10dc58840318b6a) (w 0x16616388c080ab 0x1f60a186130505 0x12a04bc3831005 0x12e1b783670042)) (q (w 0x213204ec49712ad 0x218a0a1c8a5092e 0x12ea141c8510a1a 0x69449a43758ace) (w 0x964028835a86ef 0x1ac5fb8a19131e 0x1a1c022882b0ade 0x37c071883f0622))) (q (q (w 0x1b54379827701ce 0x1c64390871f04ce 0x1dac1bb829f1216 0x217c400864d057e) (w 0xe5400388530a22 0x20aa028c62d0b26 0xfdc1d7804706de 0x20fc02886ed008a)) (q (w 0x6fc61a828b01be 0x153413288bb1932 0xafc29482270ed6 0x164c53682a306c2) (w 0x18b43db880110b2 0x1c059856b10a6 0x7d4276878c80a3 0x37c41f86ed098e))))) (q (q (q (q (w 0x32640df8c350516 0x200442c82651176 0xa8c059856b0bca 0x14a42a682bf0ed6) (w 0x4fc27e42278f6e 0x26c41583fb0a06 0x22ea04dc76b01ba 0x26c2a8413f8546)) (q (w 0x39c41f88c30b26 0x14a43b58227027e 0x214c33b87b7057e 0x4ba04dc0b3000e) (w 0x11441583fb0a4e 0x2cc33b87b7182e 0x29b42c9800710a6 0x4be31788d10912))) (q (q (w 0x1f5c11281f50f19 0x16ec5fd82190082 0x19dc4008859025e 0x29b41e28b3b0ed6) (w 0x26c31788d104ca 0x4be059856b0bca 0x29b446883c51441 0x12643478bfb0c5a)) (q (w 0x20fc04d88530ed6 0x7ba09fc007025e 0x15342e281bf150a 0x1134612860b0c66) (w 0x18b446884890966 0x23d411c822d034a 0x193442c89e91176 0x20fc04d85e50cee)))) (q (q (q (w 0x4cc059856b025e 0x51410f413f827e 0x30f459681bf07f6 0x18cc125854d0be2) (w 0x305c0288c2505d2 0x26c42986770f6e 0x3a4059856b000e 0x1dac0c1826501c2)) (q (w 0x4bc41f813f01ce 0x25cc0b5874880a3 0xf6c1f285d50a02 0x3094162835305b2) (w 0x215452d854d0c66 0x19dc24484b300a2 0x2cc00385e510a6 0x4fc073876b0306))) (q (q (w 0x60c0f6812f107e 0x4fc06e80e70ed6 0x179404d812f107e 0x285a028c6770166) (w 0xcac124409b8b2a 0xf041dd837e825f 0x1d6436f877c827f 0x19544214145907a)) (q (w 0xde20f6c74713e6 0x197a10cc67308aa 0x45440f422792c6 0x3f4097422d821e) (w 0x48c1bf412f8906 0x76a091c47301fa 0x1aec08b42398052 0x1ca42b2800084b3)))))) (q (q (q (q (q (w 0x66c45342678e2e 0xd8637b833a85b3 0x127c32d86e914e1 0xdf62b5800086ef) (w 0x21c3c0451059 0x12f45e143958aa6 0xf564fa86628797 0x8621b4c2af06d1)) (q (w 0x65210cc46309f2 0x10262b784ff18b2 0xfb41d3846516c1 0x120429886eb12da) (w 0x6a40d58cf50d0e 0x10d421b8265149a 0x16f41b543a7854e 0x1b34038802b032e))) (q (q (w 0xe9c47a804119fe 0x10dc21a8173054e 0x29342b780cf0c0e 0x1c020cbc265144a) (w 0xcbc1fa86110c76 0xdac1b7871d032a 0x1c441a802b037e 0x1c4681868c80e3)) (q (w 0x301c36486cd0d9e 0x29342b788f50082 0x2baa038c265144a 0x1cb40e68611126e) (w 0x1b243678b970326 0x6ac0d4826519ea 0xa9c1c688ba86d7 0x7821c6c265149a)))) (q (q (q (w 0x14c40dc824f06c6 0x33c19a838d06d6 0x65c1328a250ade 0x2b8c439438d8352) (w 0x2194196833510ce 0xfd623383a78356 0x6fc53e88350989 0xf64300440b819e)) (q (w 0x2b8c2e583570762 0x1e3a1abc5710cf6 0xba454382c51182 0x21cc3dd83b10cf6) (w 0x1db40c1840b10ce 0x301c3eb82a30d92 0x33c47a8041126a 0x2894526856f10d2))) (q (q (w 0xd5c43943d984ca 0x182c1d38a3f10ce 0xf640d583f510ca 0x15bc1ae87bb08c6) (w 0x15c44ce8bfe874f 0x40454540d581aa 0x29bc076878f0d3a 0xabc348876d0d4a)) (q (w 0x6ac4348c070706 0x343415182651816 0x16c41dc85fe81db 0x139c1a98bff0b72) (w 0xec44378635164e 0x172c33d84e10f76 0x10451280ec8707 0x21bc2b78265018e))))) (q (q (q (q (w 0x21c431980270356 0xec406a88650706 0x139c5ff84f7105a 0x1eec2e5867b09c2) (w 0xb144608026818f 0x31c42982d50f1e 0x25bc1ed8bfe81ab 0x19243dd83b1133a)) (q (w 0x172c31980d50ce2 0x41c59e40d58cf6 0x21c41d3802681db 0x3542ba882d0a9e) (w 0x35643780c710a6 0x165c22383191005 0x159418cca270606 0xe9e01486648707))) (q (q (w 0x7ca1ecc6431489 0x19aa1fac4e109ce 0x15d45e0440b8c3e 0x10961c187268847) (w 0x11d430e82a30a59 0x25b42c980ff126a 0x108c36b81bf12aa 0xbec1bc83830f5a)) (q (w 0xbe417b89c70e6a 0x6ac1c9839f0732 0x9942e843838e2e 0x1ca4317845d0847) (w 0x1c5c17a82f90706 0xde422a833a8707 0x10c6231842785ea 0xb3c1b885f30485)))) (q (q (q (w 0x63431b89dd0a7e 0xbec1bc833b0d0a 0x90e17a819d155e 0x90c1b8c5710675) (w 0xde2121c2f506f2 0xca419384b50d42 0x90e218824319d2 0xefc1db8d2f0fb5)) (q (w 0x2f6c19d443185ea 0x67417d8b410be6 0x10c420f832705ea 0x107c193837106f2) (w 0x10d621882f506f2 0x10de17a837106f1 0x141c16784f305e5 0x67421b833b031a))) (q (q (w 0x10d41bc868505ea 0x15940178026833b 0xc9c570801d103e 0x1c541bc819d0e2e) (w 0x67621882430e6a 0x674394819b0fa5 0x67617a82430e6a 0x207a121c4270651)) (q (w 0x9a121c24304ce 0x1a040b082a31006 0x55423c42cf85fa 0x1cf4167818b0e5e) (w 0x302c5fb82a301ba 0x19741df83c3141a 0x99440f8727064e 0xde419d802708aa))))))) (q (q (q (q (q (q (w 0x6743b282f505fa 0x1ec39e42cf8e2e 0xa8c393832717ee 0x740c18443169e) (w 0x6743b28803055e 0x9c17e87170aca 0xb3c40f80050e5e 0x67617a83610486)) (q (w 0x1444050c0a10175 0x26520cec2f5033a 0x6ac40f89d51852 0x6742df8717004e) (w 0x90e39787b30c5e 0xcec40f84550849 0x6742df8717004e 0x90c08b83790d02))) (q (q (w 0x1a041c182438e5e 0x1cc2167c72f06f2 0x16a42958c791826 0x67417d83790c5a) (w 0xe7c40b82cf0e5e 0xb3e12183990726 0xd42179c1170c7d 0x107c20342f58036)) (q (w 0x90e00c8242864f 0x9a0e0c4d70381 0x59425143298dfa 0x1e60ba807882cb) (w 0x11fa06dc0fb01b5 0x18b410043518722 0xd862c18ac08403 0x51a0bac17505d5)))) (q (q (q (w 0x61c34b4147849a 0x93631983ce830f 0xb0a175c48d0a01 0x18bc33042c38302) (w 0x4de1b981368707 0xf5204dc55d0135 0x6a467a43738c5e 0x2606780088723)) (q (w 0x12ea1ccc525004d 0x48c21542e185c2 0xefe2f28a388247 0x9a03ec5e500f9) (w 0x70439842cf859e 0x1c1a1e7c4630726 0x1cc431a847501fe 0xf560df82f905ee))) (q (q (w 0x57416382c90f01 0x99461a896d144a 0x2b8c3984407837e 0xbdc1bc83d50e6e) (w 0x10963198b1687ab 0xbdc21285590e6d 0x1c5a213c37905f6 0x439a83d5148e)) (q (w 0x1cdc38a8027084e 0xde417d82f7084a 0x1141058716884f 0x109439b84270e52) (w 0x82e17b82fb06f2 0x743b286df0e79 0xb3c0c1818d0316 0x98c61f873c884f))))) (q (q (q (q (w 0x10ae0d583790496 0x11641fe816b06f5 0x6741a080f70eca 0x130c0468bd086f7) (w 0xd4c1bd81310962 0xabc174801d09ce 0x3741ba84590546 0x13ac33d878713d2)) (q (w 0x1cd40ce8379059e 0x4c6213842b0e62 0x18c41ea83710711 0x6741bc81310e2e) (w 0x2fd2098c73505f6 0x238c31b8b570226 0x37439b8459154e 0x4c38b8c0b14b6))) (q (q (w 0xde40988727008a 0x99421c82fb033a 0x11439340138e6a 0x4c62b2856f0e2e) (w 0x12ec16740138026 0x15c42ad873686e3 0xbec0ce86310712 0x4c1bc80450e4e)) (q (w 0xdd452d871686eb 0x90612081c886f7 0x18cc1d8854705d2 0xde43988b550cf6) (w 0xe7c1c982f705f6 0x18cc2e587b485ef 0xdec39b873105ee 0xa8c157801d0306)))) (q (q (q (w 0x4c41bc82cf06e2 0xdd438b801308c6 0x2ec1054013804e 0x15642b787270e62) (w 0x1cd405083d4803b 0x4c394801d0002 0xc0c04b401d8e2e 0xb3c19d87970e4e)) (q (w 0x1594394819d06f2 0x99c39a80270356 0x25e009801d0a22 0xf3a050c4d70e61) (w 0x14441338735012e 0x2204bc013003a 0x17d449e8047808e 0x1c4410984150bf2))) (q (q (w 0x1a3c07480e1142e 0x99c04b8765092e 0x7428885650356 0x4c39482cf0e2a) (w 0x14aa009c81f004e 0x9841c481b50bee 0x25e318852a803b 0x2ee231835f0a99)) (q (w 0x17bc4488255053d 0x2664401413187a6 0x159c0d5830305fe 0x1cc12b8d20833b) (w 0x99e1f682ee8417 0x14e06080530179 0x229a05ec0390369 0xabc29140c18cfa)))))) (q (q (q (q (q (w 0x1a14430882b10ba 0xb24463429f8d06 0x230407180df058e 0x226c3cf82af1176) (w 0x1a0c013829f1152 0xdaa14fc67d0182 0x10b41e681bf144a 0xc1c2d6845b05ea)) (q (w 0x167449a88810c62 0x22a434288a304ca 0x12e433e889b0d06 0x1c2167c02701ee) (w 0xbd423583cd071a 0x29941e1842d0876 0x25b416782a302aa 0x3dc46082c70592))) (q (q (w 0x408383410972 0x20f444d879f0efa 0xf2445188a910c6 0x9c0c680cf05ce) (w 0x30433e86850d06 0x2fb404b40c1853e 0xa7e2ca82e0812f 0x4a167c0f10025)) (q (w 0x9141ee860315fa 0x18dc55285730a1e 0x1ea45a64245869a 0xbbe2b2829e85cf) (w 0x12cc11f82b91455 0xafc4b58c2505d2 0x25b215cc2c5047f 0x6d429542f581fe)))) (q (q (q (w 0x15e40e5831503e2 0x6d40f880a88397 0xc541bf852b082e 0x4ac13740a9827e) (w 0x130c18f845883e3 0x234427388b684df 0xa8c15788710c5e 0x2194318809085ef)) (q (w 0x21b41c188711422 0x34243b682f701aa 0x2ce2048c43905ba 0xc8c4ca42f79662) (w 0x116401a81fa85f7 0x7ee07e8bf508b6 0xbfe18a85770d11 0x1a62122c4f90489))) (q (q (w 0x11dc678433b8aca 0x2e5c3c78b6109da 0xd8c0d1852b0592 0xd6c1f681dd06ca) (w 0x18c4287882d03c2 0x164c2ca8865008a 0x35443685ed0bde 0x153c4388869100a)) (q (w 0x8bc115887308c6 0x15240008841046e 0xe1c432435b90de 0x4420870913ce) (w 0x15241ad886710de 0x21921adc237045e 0xd7e433886f0e12 0x114416855713cd))))) (q (q (q (q (w 0xd7e1af886710de 0x219c1af8c471081 0xd7e11b822f10de 0x354436837d10dd) (w 0x1821b1c87306be 0x17b443281a30b26 0x21042b5833b03ba 0xd7c06a886d06c6)) (q (w 0x8ac117823706b6 0x3414013887310de 0xac47a4061804e 0x1b142c64237805a) (w 0x16540d78c7d0677 0x22f4232826686b7 0xaa420486eb0b36 0x20b434382c118fa))) (q (q (w 0x1140d48391074e 0x298c43289351176 0x184434880506b6 0x21c45128a4d0ad6) (w 0x9c13284630a9e 0x354436837d1082 0x40c083886f10e6 0xa6409d82a884cf)) (q (w 0xabc3eb83910c7a 0x65c038413b84ca 0x22ec153839080e3 0x158c0ba429991ea) (w 0x1d2c15184ed00ee 0xe9c03384bf126a 0xa6409d8b9b0eda 0x40c3c788d304ce)))) (q (q (q (w 0x1844348805020e 0x118c2a78871149a 0xdf4420802704ca 0x21bc43980d510da) (w 0x114038882c8277 0x17d4015871d10ca 0x21c443488050fae 0x15ac03084630a9e)) (q (w 0xdf44208265149a 0xcbc4c7407190de 0x1bac2cd88bd105a 0x33fc63e82a9008a) (w 0xe440e788650d0e 0x201403881ab0352 0x118c2a7887110d2 0x994526856b00c2))) (q (q (w 0x21bc4b6837d1082 0x340c14c40719a06 0x184434813b00e2 0x118c2a78871004e) (w 0x21cc06a886d10de 0x4ee1538cea80e3 0xb0451f860b0811 0x20b40d48391066a)) (q (w 0x21945318045126a 0x296c0838103144a 0x20141328c35149a 0x4420806110d2) (w 0x1c443380270ab2 0x21bc231854f10e2 0x1c443380271452 0x21cc063886680c3))))))))) (q (q (q (q (q (q (q (q (w 0x155c1c3407190da 0x214a063c86711d2 0x13845ff406180c2 0x14a4273862d07b2) (w 0x13842a741758f76 0xca411f876c84cf 0x6ac60587d701ba 0xa2416282c903ea)) (q (w 0x18d43dd8869100a 0x5d443284eb0f1e 0x9c3a882650a9e 0x99c5ff83d90c32) (w 0x1eec294854f09ce 0x1db42598a2a84cf 0xa2606e80e70652 0xc0c144815f17c9))) (q (q (w 0xe0c420415f90ca 0x1eec29484e702be 0x1b420afc54f02ea 0x208c34c81df00d2) (w 0xaac15287d701be 0x34340d58c0b0082 0x17a034c2650362 0x20d447a41758c6a)) (q (w 0x28940d8c0090352 0x41413281bf186a 0x13ac3c782898202 0x35443382ab90d2) (w 0x3544338a2908c6 0x304a194c871004e 0x54121417582ea 0x12643474243801e)))) (q (q (q (w 0x14aa1afc1ab01ce 0x2dea1b1c5ab0f7e 0x2cf21b5c2c51406 0xf7c4e98a03036e) (w 0xdac619864909e2 0xdae0ab85cb0166 0x115a1b8c439170d 0x16cc2ff83b9076e)) (q (w 0x185c1a984e71986 0x13841b8854713a6 0x172c1b5843906aa 0xd5612183b10c66) (w 0x9c11282a31a19 0xec443f83550f3a 0xd56427824300c6 0xcd605983351a3d))) (q (q (w 0x3dc229801d0bfd 0x2dfc22b85090b82 0xcb451f89af0b56 0x2de423a801719e2) (w 0x18d421c811509c2 0x18c4022883b066a 0x1564427800b10fe 0x9a00ec3551116)) (q (w 0xdae44b8335948e 0x20ec1b8c04510fd 0x13dc27086d286eb 0xcd444543798486) (w 0x114273887f06f2 0xcd642788971076 0xd74013851b05ed 0x21fa17bc6351116))))) (q (q (q (q (w 0x36c1a8877b00d2 0x9c4e784e70022 0xde62b788971042 0x1dec15180dd0e65) (w 0x21fc0348d0d1816 0x9945bc86d306a2 0x10e444b8821004e 0x15bc17b84e106f2)) (q (w 0x18d4427833506ba 0x11d41968a3e85ef 0x6fc17a850b0c6a 0x7d41a542f58872) (w 0x165c290880304a6 0x15c443f8a0b0356 0x20ec1d2899d0ade 0x188c2738aa70da6))) (q (q (w 0xec413288211866 0xe842e584e10486 0x1cc3ab43358886 0x17fc0d1841d03be) (w 0x81c2d583631076 0x185431184e70da6 0x90c1ce84e10ce2 0x59410041df8c6a)) (q (w 0xbf44be420191ee 0x2d0c22882a31102 0x20f447a81a30e86 0xafc64c877c8697) (w 0x2dac5ef43638546 0x122461a834b058a 0x8040b288f7111a 0x9c1b184430452)))) (q (q (q (w 0x2a040b0897c8403 0x1d0c34782a30346 0x39c44085a90c5a 0x8a6221835f0932) (w 0x21ec4f78319004d 0xc4461434b86ba 0xc656d84c709c2 0x4400b801b0025)) (q (w 0x5e26d867e8023 0x4200dc4e10021 0x6343e4837989a2 0x12d420c8d2e86f7) (w 0xe0e26884db0022 0x6400780150025 0x561448a28801f 0x135426787c90021))) (q (q (w 0x134c26e80108033 0x133c1e580108513 0x136c1bd438789aa 0x67c26d837886f7) (w 0x141c1e28010833f 0x20ca185c4d50616 0x112402543798c42 0x8c50c404b81c2)) (q (w 0x4041c4c2c111d6 0x22ec47a84ab020a 0xc2424c89f90096 0x9940678505146e) (w 0x170c1c7438d87f6 0x122c24a804b18fe 0x57416384fd038e 0x38414083fb019e)))))) (q (q (q (q (q (w 0x170c19841c79176 0x2dcc27e89f90503 0x71c45f804d02b6 0x71e1fd80cf1176) (w 0xcc616382c903dd 0xe26245838913f1 0x23ac1c4804b12c1 0x13f4245828113f2)) (q (w 0x22fc026815b0202 0x5a40e389850662 0x56e1fd80cf071a 0x14d20e3c3eb09f9) (w 0x27c0f94281867a 0x14e02980bf011e 0x1dba04fc4eb0f1d 0x1e4205fc77b02ea))) (q (q (w 0x7ce121879d02ea 0x2864011802111e9 0xf9c1114023846e 0xfbc281422384ca) (w 0xcf62198b4a8487 0x13941c4c4ed0021 0x125c4ad83ac8727 0x13846518010873f)) (q (w 0x10fc33b864315b6 0x13841ec80108787 0x10fc33b8adb0c5a 0x219c1ca8852878b) (w 0x29ac2e182808797 0x19642cd87ab0c0a 0x125c4ae858b0cb6 0x21e0cd80868503)))) (q (q (q (w 0x1c0c152857d0d19 0x90c0bf8a2311f2 0xd2c450417f82d2 0x5741c6434b9546) (w 0xf3e132828b127a 0xf6427084b30995 0x3c294862d1996 0x57a1eac67709ce)) (q (w 0x57e43685690cee 0x421eec15d0a01 0xf7e4ce84e109ce 0x6bc63e825111f1) (w 0xd14188859515da 0x123438186ef0df2 0x5ac27e82430bbe 0x6be2b4802307f6))) (q (q (w 0xe12128c3391951 0x58404184170af2 0x1e441e1875a8673 0x28dc19f434589d6) (w 0xd140ad815d0486 0x14dc027860b127e 0x442e083a5135e 0x1a2c16284e7164e)) (q (w 0x6fc61a8a2914b6 0x15ac06786350c9a 0xcfe286805109c2 0x5a443a83c30ee1) (w 0x15ac326838d0632 0xcfc3c988830cee 0xd16286805109d6 0x1d3c1e182bf0671))))) (q (q (q (q (w 0x27fc4a380110ee2 0x1e4c1a2883109ce 0x19dc27584e1067e 0x1dda19cc50d00a2) (w 0x315c43d83c313fe 0x221c00184eb0f32 0xce628680510672 0xcfe547823d15d1)) (q (w 0x2dcc1a2c1a511e9 0x28dc28089f911f2 0xb240ae82430dca 0x30d4514868b058e) (w 0x9940fa80cf037e 0x13840d6829c8487 0x43c00980890156 0xe64041892507f2))) (q (q (w 0x20c41f4874f0306 0x8f427e82350ee2 0x90c44584971556 0x1cea0d6c33902ae) (w 0x1d6c2008399124a 0x2aac38584eb09fa 0xcfc1ae8a8f092e 0x6b419c8a2901fe)) (q (w 0xe162758792846b 0x220d6c1ad046a 0x28a461a82510046 0x6a414742358ad6) (w 0x289406788f5075a 0x1042128c1bf04ca 0x3a40048281009e 0x319c1be823504a2)))) (q (q (q (w 0x28a461a8265144a 0x15ac24b8c2b0486 0x6b41d0885710b2 0x1512027c33906fa) (w 0x156400080b3080e 0x221c44780031142 0x13e19c804f1032 0xb243b682a317c1)) (q (w 0x27c1e183c503ea 0x994434880510e2 0xaaa04fc867186a 0x219404f88670ab2) (w 0xe541e58a2914b6 0x13e027886710da 0x13e027808709ae 0x1284531824f03b9))) (q (q (w 0xe4c25487b8813f 0x60458141ad8966 0x90e0fb880e846b 0xfb4035833306d9) (w 0x9d42248c4080d7 0x34e2128c2651176 0x20bc27389e90966 0x14a41ea86770306)) (q (w 0x29aa155c00f0ece 0x13f437281a907f6 0xd7c47a84511856 0x7d4073849902d2) (w 0x345c49e433384ca 0x18841fd88230a62 0x1e42152c2a50ad6 0x2614531433987aa))))))) (q (q (q (q (q (q (w 0xfdc0538b4486db 0x8f427e82c107de 0x31dc13280cf03ea 0x29e24b8c2b14ce) (w 0x886153863d0441 0xcec004824f0d45 0x26411893d12da 0x2bc0af82671059)) (q (w 0x1b240ca84fe815f 0x22ec1218b73088e 0x64c19e868c82bf 0x57c15386510d92) (w 0x93c164823082bf 0x64e13281b90466 0x30ac34684930d91 0x112438e4231819e))) (q (q (w 0x8c40af89e90356 0x31dc06781f50326 0x57e132856b144a 0x4c4289844506cd) (w 0xcb449941318322 0x6ac4af857f177a 0x1c6438181310a22 0x404343868d0d26)) (q (w 0x122c4c281ef128a 0xf3c27e81b704a2 0x14bc1ae862107f6 0x15ac0fa8c77019e) (w 0x4c60c9833304ca 0xeec1dc8ad90e71 0x19dc0b080d9082e 0x58600785290556)))) (q (q (q (w 0xb7417e80dd01a1 0xd34055837f07f2 0x60c0418417011e 0x5843bd87571076) (w 0x18cc19989470262 0x441d284eb009e 0x1d6a068c4e709c2 0x3742ea870b0572)) (q (w 0xce433b89e906be 0x18cc00780d1151e 0x3462758463009e 0xe644b680ff0385) (w 0x30ac41184f91966 0x8f419f875b14ce 0x289424b80a70442 0x13c068864d1556))) (q (q (w 0x13ac63b8265019e 0x1e3c0af887081a3 0x13ac0688869015e 0xd2a057c04f0a5e) (w 0x3742cb40d187aa 0x3440014161833a 0x13e057804f1142 0x8c441182c91279)) (q (w 0x8841f381f51856 0x223c40c826518ee 0x2bc436804f092e 0x13e26b80af0a8a) (w 0x22057c37d00a2 0x9940538c77144a 0xe8424b8c2b0442 0x214c42c8801015e))))) (q (q (q (q (w 0x21c2b5837d009e 0x15bc0014009809e 0x13c004885d0002 0xb243644009804e) (w 0x210a027c28d058e 0x328c2c981e906b2 0x12243b48ad9057e 0xfec59484fd02d2)) (q (w 0x212c2b586770c86 0xf1442140878012 0x37445d89e90546 0x62c0138009124a) (w 0x11cc03f8012814f 0x20a4053810f022a 0x251c3a3818b010e 0x9c275878b1082))) (q (q (w 0x1fe1fa80091096 0x21e13280410fad 0x24d41d381cf12d9 0x1704329839b1176) (w 0xfec2b588db0be2 0x23e44488950814f 0x23d409d865303ae 0x15ac1328a251176)) (q (w 0x183a057c49b091a 0x25b402781d30dde 0x29c0578cff0202 0x8c0bf85110a1e) (w 0x64c1328a2503ea 0x15ac1fd84fd0936 0x30c6178012815f 0x33fc46485c10a12)))) (q (q (q (w 0x302c15185eb0a3a 0x15fc68685950356 0x12242a580af1086 0x13f4422817f0e8e) (w 0xfec2038023035e 0x28943fe88471052 0x64c2b5826503ea 0xa5c42140af9096)) (q (w 0x211406c82fd062a 0x251c3a38417002a 0x118c42380af07ea 0x1fc42788410c6a) (w 0x24013884b0ad6 0x6fc08081b080ff 0x9940fa8c351452 0x15c2ec81c8815f))) (q (q (w 0x2a9447085730a1e 0x2b9a02bc635062a 0x1fe26b800900fe 0x24061c007109d) (w 0x105c46a81ac81a3 0x20c1c98079011e 0x3032087c17909da 0x164c2e082d5179e)) (q (w 0x251c59685ef0f16 0x15ac3a389f30802 0x19dc00488411096 0x37411f87688277) (w 0xe4431988f50fae 0x28a41628d03108a 0x41c460819300b2 0x212c3fe8847001e)))))) (q (q (q (q (q (w 0x2441f8265149a 0x2ea0bcc67700fe 0xe2c4cf40bb8ab6 0x16d418a82b71252) (w 0x18b433b841707b2 0xbc0d188430726 0x20c0878769010e 0x5e43c580bb1052)) (q (w 0x3c427813b0316 0x212c2b587fd108e 0x2441f8265149a 0x33fc45d40bb80fe) (w 0x30f41b6810300da 0x29342b58c351452 0xe9c14c406d84ca 0x6dc5cb896d03ba))) (q (q (w 0x18cc28785730a7e 0x2934423806d108a 0x1f4414853104ca 0x212c2b585ef0b82) (w 0x1b6004807f107e 0x1b403ec2af06ed 0x7b420089470a62 0x2ec2b5874713e6)) (q (w 0x243fe884b1082 0x13f4329889080db 0x1be450e89350686 0x1b243678391032e) (w 0x28a468f8d0308d2 0x64c02c804319fa 0x2894526856b020e 0x29c27e404384ca)))) (q (q (q (w 0x15ac57688430a1e 0x21141fd8265149a 0x293467f8298814f 0x73449a410f84ca) (w 0x43c10e8b9706da 0x14c44228633014e 0x15ac1fd80230ab6 0x20fc42080bb0086)) (q (w 0x211c3fe884b00fe 0x6a410f40a78012 0x6a4681810e8277 0x8744114179908e) (w 0x301c0ee88790942 0x99451288f5126a 0x64610f81e082ff 0x6a40bc81b9172e))) (q (q (w 0x15ac3fe884702fe 0x20fc1328a4d1096 0x2df20bfc00900fe 0x37453188bf01fe) (w 0x93c0bc88f5126a 0x2894053882902fe 0x1e2c03680ad04ca 0x20fc42080bb0086)) (q (w 0x211c3fe884b00fe 0x18ec600406d8012 0x196401480df0b36 0xb4c1b480490dd2) (w 0x2ec03682af093e 0x210442587fd108e 0x2441f8265149a 0x344024c02700fe))))) (q (q (q (q (w 0x29e43c829880db 0x1643668d030d26 0x2894526856b0326 0x1fc41f806d04ca) (w 0x2442387fd1096 0x2ee0048049042e 0x734068c2a31269 0x41c162896d05d2)) (q (w 0xdba0bcc24b1182 0x166c2f488290622 0x3fc63e86eb16fa 0x2e5c4b6833b0d0e) (w 0xa40e681d7127a 0x284445d893501ba 0x5e43c582250546 0x1ff44238265149a))) (q (q (w 0x1fc41f806d0ad6 0x63c12a824f0496 0x212c05d867d13e6 0x2601380490012) (w 0x28dc1f983090e01 0x21c437888668053 0x1b606583a08093 0x244e586f11075)) (q (w 0x1bc443f407f8ade 0x2ee2b280091256 0x2ec5df81751115 0x24007855900fe) (w 0x5fe19488528197 0x384411418f8002 0x2574496865a833b 0x90c36441ad892e)))) (q (q (q (w 0x33c16482c703ea 0x5d443b41af84ca 0x6c6004800f112e 0x6bc0e4c4eb03e5) (w 0x45c05981b118ee 0x1a4a0d7c0090bca 0x1b340738499184e 0x33c16481f50662)) (q (w 0x724148826518ee 0x45c05981b1035e 0x6720d7c0090bca 0x27a434c829114f2) (w 0x33c0d78d0d0356 0x179408b80b30196 0x67663b82c50012 0x2fc48789d710fd))) (q (q (w 0x242f28aa3001e 0x14040b5821e817f 0x2fc12984490606 0x4434986e70596) (w 0x38407382a3037a 0x7740f184e709c2 0x7940d288f5126a 0x33c63b819d03ce)) (q (w 0x179408b80b30196 0x2fe01382c50012 0x28946158c77008d 0x9cc11140cb84ca) (w 0x7840ed856f0a2a 0x2894411896d0196 0x31dc13282211856 0x193424b8517019e)))))))) (q (q (q (q (q (w 0x1b0c15e80408197 0x1c6439084c90d22 0x256c43c86090c7a 0x19644ae81ad0cb6) (w 0x193424b851703fe 0x112c014830e833b 0xbc43e386eb02d2 0x13f434886cd0d72)) (q (w 0x145c06782c907ba 0xa6148864d092e 0x6b624b83b50139 0x1c8436c82b114aa) (w 0x6c60d986c30d7e 0x145c01484a103ba 0x674148864d092e 0x11c443c84508053))) (q (q (w 0x1a6c1f88074833b 0x1a4409681bd09fa 0x146402081dd03c6 0x196c304863d0606) (w 0x145c067865912ba 0x150424b819d0c9a 0xb244ff86b880eb 0x1d4c04e412d8522)) (q (w 0x31414541b3892e 0x1a9c07540c584da 0x4f44b340eb8562 0x7740d980c501d6) (w 0x1d4148812d0942 0x32c32685170052 0x1a7a014c497033a 0xc3c17686f507e2)))) (q (q (q (w 0x125c28b84fd06ca 0x78c0de80758c9a 0x196c1d7820f03ba 0x125c0ce895d0b16) (w 0x13f43e3807481d7 0x1f1c27e4075892e 0x22c40de8074825b 0x84c0ee81e318be)) (q (w 0x125c0ce80eb041a 0x69c2d08a1680eb 0xa624b802900ea 0x257432d802b0991) (w 0xc3a03ac497073e 0x1bbc0b4844b1322 0xf7402786b905e2 0x193424b85170592))) (q (q (w 0x125c0d840eb8522 0x1324228413d8aca 0x5c204ec497013a 0xbc4145844b0992) (w 0x76c04e80c5008e 0x145c07584a1027a 0xa44065864d092e 0xa42b7856500ea)) (q (w 0x1c6407281ac808f 0x76a04ec6910d72 0x8e2012c02d004a 0x6e401284510042) (w 0x1d41488047013a 0x32c32684970a2e 0x9601485650ade 0x179423180cb004d))))) (q (q (q (q (w 0x29aa014c0bf0012 0x5c4016ca4d025a 0x1d425084c9172e 0x125c28b80090bca) (w 0x15942b78b330c9a 0x172412c802b0002 0x1b8c2628468808f 0x11c0f381e50596)) (q (w 0x2ccc2e482590056 0x2fc01480b3085e 0xa606780090bca 0x18d4432805f1825) (w 0x1244298027148e 0x24007811710e2 0x2efc030404990d2 0x1594433882d10ca))) (q (q (w 0x17e00485590ade 0xa4024864d031e 0x2ca014c2c50012 0x66c04ec5e509ae) (w 0x1dc2014c0090052 0xe1405fc70513fe 0xcd454740c59116 0x2a8c61a80c50de2)) (q (w 0x139c00880090bca 0x316024802709c2 0x24f41108c2b1045 0x193424b8517019e) (w 0x31dc61a80710197 0x179406280e5804e 0x902075c0290012 0x222a031c1bb00c6)))) (q (q (q (w 0x20ea05fc793017e 0x16c40b3887f02c2 0xef41dc8503178e 0x16cc2ff83e9083a) (w 0x18c3898353073a 0x30d449e81b7017e 0x17945518635001e 0x19bc00880270012)) (q (w 0x2fe27584e709c2 0xa400485e501ca 0x47403840e581d6 0x242f280e501d7) (w 0x242f280b30052 0x2fc06240e58002 0x400485e50166 0x3161328a24817f))) (q (q (w 0x39401480bf004e 0x242f280b301d6 0x22072c0010052 0x394000809d813a) (w 0x1fc5df80ba81cb 0x594445407f8012 0x24d447a82a30bf2 0x272c495893d03a2)) (w 0x2401385591106 0x5dc0e50052 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,16107044936),(2,139102516093015),(3,2072801),(4,140203840405625),(7,163),(8,14631420108),(9,9798992004),(10,37782843041131780001669151),(11,140203840512204),(12,9445818456958974992544),(13,140202162634956),(14,2854842515301749601926578051640548666429308959),(17,4169432588350818525189),(18,2535600815799467869936149969895468),(19,52),(20,9408794307239032119344),(22,170157800778038081998811989805427274694660),(23,3911178173518847582237),(24,633902378470248624474352689314),(25,126457260597391),(26,120960574365829),(27,66800826099900788803485832),(30,990909030037299348),(31,1098999269653364869),(32,57177960472612),(33,20771641885507841358019222385770012703),(34,15369674953),(35,5172539373291229371263104043180076),(36,631417127703717598792229060693),(37,8295763047532366175352370523185173),(38,4161183751),(39,14610298712129802518532),(40,9408979005953461108789),(41,4868318109604165922084120947654791),(42,463918595274096659),(43,9408879935014305374409),(44,47832715665439),(45,113260906135695),(46,117112150016204),(47,9408848400464755892320),(48,15034138720),(49,1148550411634647231),(50,64987179143083960426365063),(52,33853834127383134330069021),(53,508963937799708679),(54,631422265712337052736947011670),(56,1008924521548005472),(58,309518863434079988981514600492),(60,7564070381167729320071),(61,64382863906313925882445969),(62,37783101264003271364034589),(63,631419243434681504311429505129),(67,32040371439821719597195270),(72,631419243766736421083614543925),(74,66196547653035009932132484),(75,71335072956957909446852756),(76,604186074244249557507080036548),(77,4612231016111485452324),(78,1148541614265671766),(79,279806489249922257446500597790),(80,1013428123457339524),(81,1144001177240477729),(82,77380144817416823284498470),(83,2535563675180068585778040646287365),(84,40546099102850032977823250487178231940),(85,515045321926098099812703469702),(87,32040371606473048892735519),(88,29140078272532),(89,140202094755926),(90,3837377681477190885412),(91,77077913371533560258298015),(93,9408875422062519951408),(94,11544076429),(95,5172569110146419585568066140545086),(96,1157548813655277726),(97,123709286219860),(98,8389042221),(99,8486511197329034125408),(101,37782510914147518106664964),(102,7933054809382230818900),(103,67),(104,12684009508),(105,66496823744056356223737996),(106,1148550411634606176),(107,1466523),(108,8855477605105967636676),(109,981901830580838533),(114,9408794307240307367984),(118,5838782495),(126,139653010792606),(133,10256777031044682653702),(134,9335011878529454563485),(135,2535563670042023171950323676889092),(136,9408924972110761762978),(139,8322211925),(145,5152326318253643642543816947400840),(148,81922005311517),(151,2832529515949981014422701910809530955285454980),(152,2743318368875484444029762064906219141567258655),(155,4787225613019065034864830427971724),(156,9445881521099398504638),(157,21762620274578221248356358),(159,1067465825119158408),(160,508960089106194461),(161,1135023662383767645),(162,9371846795141497987169),(163,57127722438029772881797261),(164,64987179291709346206105745),(168,66497856833787026402918545),(169,8117414156583860076684),(173,20605326109426132869043689193063489567),(175,309521583996830009556973559839),(178,1139543212245459132),(182,563003284902879249),(185,3099323249499784232966),(186,9408979020804116897954),(188,9445453589511982686239),(190,8892371093253386739845),(191,77078319244936421980242006),(195,77380661375801479444799633),(196,68009936450019195381588112),(200,257513290607170738262798024708),(201,62125964124191),(202,224307217989731),(203,20771641885507840989070829563410817052),(204,557137699674391536141433643068),(205,123703179010133),(207,9445881507353623863456),(208,75566940564456010818404530),(215,42373442543525871041542088210464022572),(218,11544076420),(221,1148550411634647206),(224,140202833707094),(225,72542965488657643831722130),(226,57181517258799),(227,53332488609865),(229,40546322234122937482680104716283994244),(239,348491517981170609938636751221962467770406),(244,594282856124500891624589729940),(245,563000536124137532),(247,37480611392548597035008028),(248,7748474770410060284051),(250,3355697159),(251,14647097636781151133702),(252,68725986992208),(253,5152286700848172592887203204595849),(254,747659117976141924),(256,77380624540868923878555733),(257,102266259734690),(259,9445818459157327061168),(261,508962288129450001),(264,563009333223735334),(266,628946386297930151885490397316),(268,8523364146483743998084),(269,4949474988141426546028659145416852),(270,5838979091),(272,563003285439995957),(274,1153061704957296799),(275,1080973871396167761),(276,42540448223627141381087668933298135069),(278,118207634505848),(282,8117490733720443977873),(283,4630945797),(285,633902378359595188228338614447),(286,563012082338537545),(287,42540468506038256780481579652215971988),(290,9372026980363983839433),(291,391859351096565788),(292,968387732828618887),(294,5172618635912188359347474317852807),(300,53332153114692),(308,9445818460806594502829),(309,1085491219550281888),(311,1031441426414805140),(312,633902075796053850299794325710),(317,138554573168781),(318,414377898989232157),(319,1148557009375371469),(320,170159960915535338322983123979337711370244),(321,139654957023444),(322,140202162618488),(324,15101165727),(327,17614380569790558223929912805856428036),(329,40878446666603678975598469288791932976),(330,563017579560869933),(331,4612194982366663966773),(332,37782842964543095861051410),(334,544759509646406076895413289100),(335,7858875987483077419061),(336,1022421581635739802),(338,21923873908871803094247740581935935054697610756100),(340,68725651234845),(345,140200551743650),(352,1842008532686258180),(353,63776814436899185663033489),(358,105014904504479),(359,117107988676740),(360,123709353992325),(361,563003283292266516),(364,139653076934741),(366,127008023134343),(368,7858875984734298349621),(371,959379983817744517),(373,68725987041312),(375,7858875991881727909941),(376,32039670540110861615415300),(377,68177841971287),(378,77076954059708207142314037),(379,5172638443556689125048729029443668),(380,950348591616016516),(381,9003042550496724418693),(383,1085493418036633736),(384,563009332217085981),(386,936836143399403655),(387,1031448024021835924),(388,53331616145440),(389,9445800442560465469600),(390,103915527094429),(392,11953940565911115702276),(395,116561655931021),(396,633901769136785821773651845173),(400,68727664812109),(402,74357535124984168784773257),(403,123709689569481),(404,77078319244936429429391456),(405,1026937276964839556),(408,37480611401557445422866460),(409,4169401056555014807581),(410,2854842515301749619274361331655573665162371103),(411,436899746758778909),(413,3910993502291873857566),(416,123709353918621),(418,3557138452),(419,8560302678328380801157),(420,1085494517682479270),(424,8892371100950639321293),(426,348491517981170607822831739131370041901140),(427,77077913371533560258298018),(429,309519165886913823825929289758),(431,454916894383054877),(432,277331515718263861816842534956),(433,1144053406257291317),(436,563009333559205917),(437,138546787442789),(438,279806489249998819740818456606),(440,1135024217575620708),(441,633901773896658352168087757010),(442,1135024212408041544),(444,1080973868913197153),(445,1153061708514468053),(449,140203907621077),(450,1148544363245912094),(451,1153054010859249821),(452,140202363945119),(453,102266460979345),(455,15053020595190753755202),(456,32039744214494417124630546),(457,17114431647),(459,140202833707143),(460,72541342125621965746774088),(461,4990062091780815244786373967085576),(464,138552828133500),(465,9003096601389707141321),(467,3099219652964123844614),(468,132503634845858),(472,1148550411634221218),(473,13429792697192867651637),(479,9003042494414315921425),(481,9408979020254361084061),(482,9408979020254361084092),(484,1144038014773264505),(490,631425893449112178297476407508),(491,117111747322013),(492,9445881522748867059900),(494,436899745617928215),(495,77380661380312226703532208),(496,4612163456619516715061),(499,563000534513369133),(506,140203840430284),(508,968384431541878919),(513,626471413061253001856599474333),(514,16980386007),(515,309517050156031024882537373727),(517,626471413061293559543624073380),(518,1040449725718405255),(519,905311496569012357),(529,10000048181),(530,9408924972110828871878),(532,1080987069898621072),(553,9298167940976811319452),(556,120960574849172),(577,628947897159989211547749826710),(578,563012081197588525),(585,68725651234869),(595,631425591254555267487008948396),(598,1080987620459790493),(601,1139542661952815261),(605,7858875982535073431605),(607,544997679734857736),(610,1787976885251268612),(611,1139542661952872654),(612,33853944789817235360546820),(635,9408924972109419585698),(636,127008023060627),(649,53881573187643),(651,16912310364),(653,10134282293),(660,1148557008704086178),(664,544997682687942703),(665,8449599695888791928980),(668,56826413324834500674486412),(670,1144052850327527509),(673,72845897996400045136781460),(678,1139537163924217958),(679,1139533865389334624),(685,6912925769),(687,8412201745202163761205),(689,1080985420899664029),(701,1153045213423575185),(711,8117526716334215757877),(715,454910296507981844),(721,13429734148748914294828),(727,436899746289016849),(728,139104395952301),(739,1648378493358686254),(740,53332153114644),(742,1135023664799875122),(746,3173222820734786846741),(749,74357498236005668643004591),(750,950370033166598281),(751,563003284903239712),(752,139102583947384),(755,110620881945345169050697806),(762,37782842811411361070989316),(764,37782842955540295122739221),(766,4169459613798484222000),(782,138003139313814),(788,8449599697538059485390),(789,1564775),(800,77380661366797576711749703),(805,1148555905367113890),(820,8449599697538193727694),(828,73753330424556786788909188),(835,1751936540138848260),(838,1787965337157812228),(841,1823994134176776196),(852,609136020496080754006671147156),(853,7896165812190323589173),(854,3252503),(855,53836026009000789738041372813879246921),(856,139104663568468),(857,1099002018432000147),(859,70126220901799928511668391),(862,73752924596189917716562126),(867,14352044320389790793794),(868,1783483730447679532),(869,14499618272979467206722),(870,1819512527466643500),(872,33853833920188962826453008),(877,168797668373308219157782227323025587585030),(878,959381633353982085),(887,3252549),(888,1148557009375518910),(895,1130524467044843668),(898,139104395829405),(901,10804772892),(902,77077913177855133291372701),(910,4612194982366663966756),(927,507942),(928,720657307595481097),(930,1080973871395962929),(934,68916188025306308254924816),(960,2535563673063931951170668437274656),(992,77380661434341676591579256),(994,307042076661112988414421516332),(996,9445818456958840709280),(997,57181517570055),(1002,56631627382820),(1003,32038969428721474224758790),(1015,9039760383413524357277),(1021,69218862368687170989236274),(1023,486445941139210293),(1027,1085494518890438791),(1029,125357748330601),(1033,3910984490694438273046),(1035,119860593524856),(1039,80273342496888),(1041,32038969451238373051219972),(1042,262463237892181762718379950084),(1060,539028040540329225041730897541738329587716),(1069,1139543212245614780),(1077,563000537063768090),(1084,57177826041861),(1090,9408924972109151125670),(1098,1067415241073745991),(1109,8449577176790673694879),(1111,5839167510),(1113,4612194980716322824245),(1114,1148541614803255456),(1116,56630687899670),(1117,4026966036),(1119,4161183766),(1120,47832916992031),(1122,1144000073769394261),(1124,990895282651799685),(1126,1153060609405583580),(1127,9335097462319832735945),(1128,1148557009576755388),(1132,9408979022454189777058),(1133,508967237542551600),(1134,17247993976),(1137,1040449725517078678),(1146,3557064724),(1147,9445872508951536042172),(1148,262470492037476332793191841836),(1149,7933005284632488460420),(1151,1153060607593439420),(1153,29140413980717),(1154,9335151512112028041378),(1156,1044947826982305928),(1158,9445872513900143747292),(1162,116559037857876),(1164,139652272136220),(1166,1153045210403151953),(1171,1787976885721022468),(1173,126459139006569),(1178,4026966052),(1181,1008924524165496928),(1182,4161183782),(1185,1153025970023956541),(1186,4094124054),(1187,62128916783121),(1192,508960089106333704),(1193,4169432588350818664516),(1194,59380540940341),(1197,68725651431484),(1202,382851053202612229),(1206,3557081110),(1208,66498779238544706425299091),(1211,563000534983155732),(1215,4868332964281059952614886513688712),(1218,508963937866719277),(1223,802216581217963555740656402436),(1225,1148531168368648312),(1226,1098996520874180756),(1229,562997787881807901),(1230,9445818464106941358256),(1233,66497856833787026402869393),(1234,631419243840446821342454792354),(1253,126457259958377),(1259,9408974517204488781863),(1264,131956697145449),(1268,6778429460),(1272,1085493418036633764),(1276,123314344747336099095494722),(1277,140202833707128),(1280,131954818097257),(1288,563012082606768181),(1289,851249056633888821),(1292,4169432588350818648072),(1293,140201424052344),(1300,6912647190),(1301,5192923328738667914020240177209492),(1304,15301746793),(1309,1148536116305559672),(1310,262463237855265752723526688774),(1315,58281029312565),(1317,118211191496824),(1318,5838880775),(1320,9408924948467973095583),(1323,62129588469840),(1324,77380661380308926490812592),(1325,6913040437),(1326,16912310332),(1327,37783101295547713162223652),(1329,3910993503941141299230),(1330,544758000333995134207485255828),(1331,8389484636),(1333,30225949719762040749342724),(1334,1148557009576886460),(1336,2535581007852144903101537122107421),(1339,4464607521177263185969),(1342,6912622614),(1343,68725651152941),(1346,4094124070),(1349,9445579739236997152790),(1351,138552894521374),(1353,4058752127208774099017),(1360,3431418694817707868166),(1361,17247993968),(1362,1071983720276877513),(1365,68725181423645),(1369,468407899371388964),(1371,1040449725718405270),(1373,623995532539951397781544075412),(1380,77078097884011393944461478),(1390,8892371093253386739848),(1391,1085487370991116408),(1392,1085491219550249117),(1394,139652406370436),(1395,118211727753246),(1396,118210922348574),(1398,4612194982366664065072),(1405,594281344819589377503037358216),(1408,7564070402610823307400),(1420,981886983952621719),(1421,62128917282889),(1422,68723033743380),(1426,68725986557981),(1428,62128917127200),(1433,5839167519),(1437,140204712829085),(1457,9408924972660920205478),(1460,56631627382837),(1468,1108003719927685270),(1470,905310946343420049),(1471,1098995421161300116),(1478,1139528917520589001),(1479,139102651064477),(1483,5838782483),(1484,716158662347989127),(1489,563017029805056045),(1490,53331682910225),(1494,72845344589573134576918664),(1496,53331213148177),(1499,1008927826928844958),(1507,711654512695975969),(1518,37480611392548597034950684),(1519,1144000072963760149),(1524,963883583378350223),(1529,86321663099000),(1530,1144037465487163550),(1534,9298059812248247607377),(1539,68723436593188),(1541,55528894382100),(1543,8744747577974843482260),(1545,1148557009375502524),(1548,12818636853),(1549,1148557009576755357),(1550,120960574890117),(1557,50583239565331),(1558,468429890140897288),(1561,9445881521099197178046),(1562,6912720949),(1566,66527366086664),(1569,9999712309),(1570,5839142931),(1586,4169459613796068098093),(1587,563012082741321781),(1592,103907406004244),(1595,5704687621),(1598,68726724976693),(1602,12684795957),(1612,46733271146525),(1613,1085495618804056136),(1614,9335151509363181977757),(1616,53331615809553),(1622,71636972226331059244212378),(1623,102265185853586),(1641,9445818437715709255840),(1645,66498779238544706290983045),(1648,7637744768020833747080),(1649,77380661434350473154125944),(1654,77380661434351572666007672),(1656,1031444175731146949),(1657,887266307975118901),(1660,123159665287326),(1662,6107619350),(1663,3099179116718851145732),(1665,712723),(1668,1008923424519667808),(1670,6778486837),(1677,1026886689765105714),(1687,140202833838288),(1691,7822131103828367884341),(1692,5192923328738667914020240177209365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185c2fc88d90741 0x24d447a880b069a 0x6ec0fe8b630a7e 0x3c49e81b703a2) (w 0x15642a480290bca 0x172c31980e50aca 0xa601380090176 0x220a031c06310a9)) (q (w 0x160c2c2887714ee 0xa448181ae8177 0x14dc306802701cb 0x222c4eb81df0b82) (w 0x2cc007851102ea 0x242f28aa30002 0xcc2075c0bf058a 0x34341af83850412))) (q (q (w 0xa413280e5148e 0x2fc07580bb004e 0x242f280b30052 0x18ac02440bb8002) (w 0xcea024c0bb10ce 0x208c115896d07ba 0x31dc1108c2b0196 0x29fc3268517019e)) (q (w 0xa401380bb892e 0x124326817f01cb 0x9a024c0090002 0x3464458c1301a2) (w 0x19ec52c82070035 0x1524014824b1256 0x84200dc9cb0012 0x964023802b0992)))) (q (q (q (w 0x29fc00d80b30b92 0x24ac02f80d1092e 0x15bc2b281d503b2 0x242f280490ab2) (w 0xcd4013401b8052 0x2cc16286f1151e 0x6c2f28aa3017e 0x2406a80010012)) (q (w 0x214a015c0e50036 0x1794000802b00e2 0xae004801b0a5e 0x11e297806300d9) (w 0x11c03f82c50e7d 0x159400d8009022e 0x11e014802b03aa 0x25b411583dd14c5))) (q (q (w 0x29fc03a8027127a 0x11c32684970a2e 0x15942b780090bca 0x354014802b03aa) (w 0x27200dc0090036 0x52a00dc01b0336 0x2bc573402982c6 0x118c2ac8847004e)) (q (w 0x179400d80cd040a 0xe4c3c5402b8012 0x28a44218107014a 0x19ec4238027148e) (w 0x6fc2ac801b0012 0xac41f855b1052 0x1d1a015c01b108a 0x20a42ff8bb1083a))))) (q (q (q (q (w 0x139c00884f70b66 0x138400783b115ce 0x1794066867b0b96 0x6c004802b1082) (w 0xb1416a8d36808f 0x8bc1e688f88093 0x16407684f119fa 0x17e0ab81071182)) (q (w 0x13dc68683571085 0x13b411280110546 0x9c00783b10cf6 0x18c02f878a80c7) (w 0x18e432480c50642 0x1243788c33109e 0x19ec3fe8847004e 0x2401585cb1082))) (q (q (w 0x11e00d8047107e 0x9c02489431a19 0x20fc27d867b122a 0xec426b83571086) (w 0x11c004802b0222 0xfd2004c01b001e 0x12bc008401b971a 0x11e31882fa8057)) (q (w 0x37c366806b0d25 0xb4c1b482a914e2 0xdca024c2af093e 0x3dc11a405f8062) (w 0x130433b805e80c7 0x3c21c864304fe 0x1ae07c801280bf 0x2eb2036ccf10a65)))) (q (q (q (w 0x17c45040718302 0x138400880091652 0x33cc43f407589ce 0x18c03684590546) (w 0x1d5c3bd856301ee 0x17c5478bb102d2 0x1d427384e10022 0x21ea03ac56f0012)) (q (w 0x1b422c82a319e6 0x12243bb80f700c6 0x140c2808b25044e 0x138400880091652) (w 0x1d42b7835d09ce 0x1d0450c887a80ff 0xbf449a858f04ca 0x299403684590546))) (q (q (w 0x139c21c856301ee 0x59c2b7835d09c2 0x18a2036c00900fe 0xa7c27e876f0912) (w 0x1e6204ec77707f6 0x2960b4849f1636 0x2421c806d0139 0x1fc05284e109ce)) (q (w 0x9c275856f00ea 0x741b5888a80db 0x110c55182f706aa 0x9fc54785e509ae) (w 0x2427384e10022 0x8ec186401d80da 0x2dfc53283c10c2a 0x19ec07b818308b2)))))) (q (q (q (q (q (w 0xb243ad4075801e 0x3143c081b9127a 0x1dcc36387190766 0x2421c863500ea) (w 0x138400883a509d6 0x2c942f2835d09ce 0x122428183eb07d2 0x33c0368501091a)) (q (w 0xf403a407f803a 0xb8201ec4c301ee 0xd442ff876f0b26 0x1dcc20387710b96) (w 0x1d62b7800902d2 0x256c43583eb06c1 0x4d4062806909fa 0xabc24f82d306d2))) (q (q (w 0x98c03a875b0f2a 0x18d401e8bc7083a 0xe9427580090872 0xd7427384e10022) (w 0x1b433d856f0bca 0x9c067801d00fe 0xdc0198474803b 0x62c49d809100ee)) (q (w 0x3e407b8d0908a6 0xefc5bf84570e96 0xa7c432863119e2 0x17c438832910da) (w 0x9c1ae84390c6a 0x2427384e10022 0x7626b801d0ade 0xce4e583511015)))) (q (q (q (w 0x13e406c86dd0025 0xde189843905ba 0x225c01b8a471115 0x7441d804510fe) (w 0x139c270801100be 0xbd444540378012 0x11443f803709ee 0x4402f801d1076)) (q (w 0x3c00484e709c2 0x3dc1698766806f 0x20bc3188b7f01ba 0x1384008843905de) (w 0x74001800909ce 0x2844592876e80db 0x139c270801107ae 0x1dba03ac009008a))) (q (q (w 0xf5c03a82af05de 0x74001806d008a 0x2427384e10022 0xf4592876680eb) (w 0x138400884390c6a 0x1d4004801d09ce 0x1e4400a887480ff 0x1dc2048c4bb14ba)) (q (w 0x244157876f14b6 0x1fc02283d709ee 0x13ac231803700ea 0x139c270801100be) (w 0x24aa01bc00f0012 0xc019804509ee 0x4400480370ad6 0x3c00e84e709c2))))) (q (q (q (q (w 0x1d9c01e806c8067 0x18d4574883b02d2 0x4402f801d0872 0xde00484e709c2) (w 0x2ac090808b059d 0x105c1bf834f08e6 0xc4c1eb8bc70106 0x442758009006e)) (q (w 0xcc0b384e709c2 0xca44364033804e 0x21c40228865053e 0x2400e882d171a) (w 0xcc27384e10022 0xd44436401d89ae 0x15942b580c710ca 0x4426b8009003a))) (q (q (w 0x9c01984e709c2 0x22340ad879e803b 0x2314428403390a2 0x23d45ee88ba806f) (w 0x86c05e840a80bf 0x19ac0aa8623062e 0x6ac05a406d8c5a 0x22a4551822880eb)) (q (w 0x179427d877d1556 0xcc31b813080ff 0x74451837902ae 0x17c41e987c48067) (w 0x73c0e6895111b6 0x23d402f8985150a 0x17e1fd85311176 0x1b44a9889513f1)))) (q (q (q (w 0x17c06e84490096 0x122409980cf1102 0xd8c1fd84950916 0x27a025c4971152) (w 0x1ffc68685d50b32 0x17e0d5830313d2 0x1e7c02f81770095 0x7423188a30066)) (q (w 0xce1bc8495092e 0xc641b188f71101 0xcc2f288a91546 0xce00e8489092e) (w 0x12e00e8b1b1145 0x17944548aa30401 0x94065405f801e 0x179402f80c50176))) (q (q (w 0x7423188810096 0x20f4019807518ee 0x7401b4025803a 0xccc1524033804a) (w 0x1fc0588c991146 0x30ac63b877d17be 0x94067801d0066 0x19aa012c01d107a)) (q (w 0x9fc14240338c32 0x17e27488aa8097 0x2142036c9e910f9 0x1c14142407f8a7a) (w 0x25c40a3814c8117 0x3c0bb80f3024a 0xaec0c281508123 0xad4657814c813b))))))) (q (q (q (q (q (q (w 0x340c28cdb0112 0xf94670400d81f6 0x133c26a86688113 0x2ae508887c814b) (w 0x21f445388dd0061 0x116c06e82651816 0x122442686b10872 0x229a018c00f114a)) (q (w 0x2294244862d1836 0x21bc01884990ef2 0x27a422487d48163 0x176c00840b58356) (w 0x19ac64e84030c46 0x8d205dc00f0c6e 0x82c2cb875501ba 0x4fc30e8032817b))) (q (q (w 0x13e41a688e30bba 0x44c52580bd1072 0x1de415f889f0912 0x2de2019c00f0932) (w 0x121c27a80bb0c32 0x7a4116808d0cee 0x23240a781551456 0x15fc2cb875501ba)) (q (w 0x12241ae820b017a 0x1de431b8183057e 0x2d444480330932 0x236437887d113e) (w 0x3d45f98119025d 0x2c6205dc34d0c6e 0x70c3358c9d0c8e 0x306c05d814f03d2)))) (q (q (q (w 0x2ee27c8183057e 0x28ac01d86770245 0x2fcc464808102aa 0x186423a82dd045a) (w 0x23441c834d0176 0x2d444486370066 0xafc0c180b110fa 0xc422184990ef2)) (q (w 0xc6452886f0912 0x115c678822d16f1 0x1de424c884d007e 0xafc46686250c8a) (w 0x18b442d85a9121a 0x116a019c6810912 0x213435884390846 0x22c453403b8912))) (q (q (w 0x21f401d84990ef2 0x21bc45280310066 0x21f4518829e8063 0x30741168ab68067) (w 0x159c151858e8077 0x222401d883914ca 0x18c417e887d16d2 0x3dc0c1845b08b2)) (q (w 0x127c42687790872 0x12244378031092e 0xee1328d1a8063 0x229a01fc685070d) (w 0xc6018808b89ae 0x23626184b10021 0x2c615382ad0d91 0x21f205ac4e30021))))) (q (q (q (q (w 0x3c15940bb9426 0x2fe0078202817b 0x192a063c00f0599 0x3c18640cb801e) (w 0x346007838a819b 0x13da06ac00f05f1 0x3c1d440e5801e 0x3ce00783b081d7)) (q (w 0x236207ac00f1349 0x3c29440fb801e 0x47600789048223 0x622086c00f0219) (w 0x3c2ee4123801e 0x4b60078148824b 0xb0a097c00f0a85 0x3c3864131801e))) (q (q (w 0x4d600781368267 0xd5a09bc00f11f5 0x3c11f413d801e 0x51e1a68346801f) (w 0x13a427184c70d79 0xcdc3cd41498872 0xc445384eb0297 0x227c41c83fb0ef2)) (q (w 0x2aac426414d90de 0x3e607c804682a3 0x6e426801b114d 0x27a443e8c710789) (w 0x6c45380e704ca 0x54200dc779029a 0xabc508887d008a 0x6c452889f0ef2)))) (q (q (q (w 0x2aea00dc08b029a 0x138421c86311886 0x6c02588a5055e 0x2294157803b0ef2) (w 0x229c00d87790096 0xabc60988a48097 0x27a443e827d0546 0x229c025884d01ce)) (q (w 0x12e00d87790062 0x1de2073c2af1a19 0x1a1400c884d1556 0x1014452818d0036) (w 0x20410a40198096 0x6e2bb82ff13e2 0x13843138adf0d6d 0xd344538425110a))) (q (q (w 0x3064007404b8aea 0x18d444488a511ba 0x1b2007c0190306 0x229400783c301ba) (w 0x1b6426823d001f 0x319c116804710f9 0x3dc21c88a50d52 0x60c31a88891676)) (q (w 0x21bc00c806d0032 0x11e4538839113e 0x1b635484410261 0x47c038c0710509) (w 0x1b408d80708263 0x16bc3aa82630262 0x229c31a84eb0f36 0x20e400c80310306)))))) (q (q (q (q (q (w 0x62023c86f008e 0x72c032400f801e 0x11d430c86270152 0x47c09b8afb027e) (w 0x13ac31a80ef17e6 0x205c00c8183081e 0x11c45384e709c2 0x48403381e080cb)) (q (w 0x1554056825700ca 0x640df8183113e 0x4b458040659112 0xc5403287550106) (w 0x6427384e1102e 0x21f428d8047114e 0x229c007889f18ce 0xbfc43e400f9112))) (q (q (w 0x19606e811f13d2 0x267413485d3017d 0x11040f8832501d6 0x1941fc8121103e) (w 0x139c270840f102e 0x229c33d86350306 0x146c00780470032 0x404346400f9112)) (q (w 0x22c0074047820a 0x19603a887c801f 0x21f42598d390b2d 0x44433b83d509ce) (w 0x213400c8183001e 0x10cc411828680db 0xf9c13c844d0352 0x2092038c49304ca)))) (q (q (q (w 0x124c03880e901c2 0x2074018826507ce 0x1c6452884d1126 0x9e40d4804705e1) (w 0x11e3648265089a 0x1b2402381f503ed 0xb1c164826507ce 0x224c40e803100e2)) (q (w 0x2ea023c8a5109a 0x158c22d8a650c62 0x10e445288a709ce 0x60c44f8b8f01ee) (w 0x13ac45340718032 0x11c03688a680eb 0x20e403880750f36 0x1b62e0839a808f))) (q (q (w 0x18dc273803d1475 0x6400788a70872 0x172c1ef403d808e 0x192038c0f30cf6) (w 0x229c03885490ae2 0xf4426800f0062 0xc60458839008e 0x28ac47f82dd17e5)) (q (w 0x139c1e286770966 0x60c00782bf114e 0x6ac52f403d8032 0xf5c43e8a31109a) (w 0x139c270881700ae 0x6401e88a5114e 0x21bc44f800f0062 0x3c018804b0116))))) (q (q (q (q (w 0x29425a8010801f 0x2ca441c401989aa 0xb546764031913e 0x29f444488a711ba) (w 0x3c45285e104ca 0x1de459d88a6807b 0xc401e879b02d2 0xc600788a50bc2)) (q (w 0xc401ec0450075 0xc600788a50bc2 0x3ec023ca291111 0x45c3588031114e) (w 0xc6007885f114a 0x35402e83db00a5 0x2c6a025c43b087a 0x20e43bc8053893e))) (q (q (w 0x10b42344057913e 0x18c450d831f08be 0x217c244814301ee 0x21f43268b1b001e) (w 0x227c41c88a71422 0xa6c07a405780ae 0x2fa40d0809d029e 0x25fc324848700b6)) (q (w 0x143c025808909e2 0x12e0068cf90c66 0x35c095824d103d 0xb94065814f0ce2) (w 0x96c12f80d105be 0x3c67c800d0096 0x21f431886330a1e 0x3dc0c1889f1422)))) (q (q (q (w 0x2f416b89a2801b 0xd403b86788097 0x251c3aa804b001a 0x18c43bc818301ee) (w 0x2c6c2448143093e 0x222445380570f36 0x284443e826514fa 0x227c41c84fb0c9a)) (q (w 0x114055400d8062 0x3c42f88af109a 0x22bc4264035913e 0xc401a800c8097) (w 0x229c09e8d1a801b 0x3c1328a7d1112 0x15e0728a1a806b 0x16e01a8047114e))) (q (q (w 0x2edc2438cad0ef1 0xda405e82d705b6 0x205c2c986490272 0x3cc0728a590bf6) (w 0x326c453867b0b96 0xd7427d800f008e 0xc4006805b006a 0xc633b8ce2801b)) (q (w 0x1de4018802f10f9 0x227c2b688a71676 0x34083879b1126 0x3c42f88a50bc2) (w 0x156c44440319072 0x229c13f8a1a806b 0x34083879b0062 0x3c42f88a50bc2)))))))) (q (q (q (q (q (q (q (w 0x3c45285e1007a 0x3342ec8c328063 0x1bfc13d815305c6 0xb5450d831f0132) (w 0xf628780f70c62 0x1de407b826f0725 0x284443e883900a6 0x217c083879b113e)) (q (w 0x8f44264047801e 0x3444f88a7008e 0xea023c8390062 0x229c01a800f027a) (w 0x11c007885f1072 0x9640f58a6a8077 0x213424b897701d2 0x227c508887d008a))) (q (q (w 0x217c00681090206 0xec1ae8031001e 0x1de41eb8992808f 0x14e24b849f109a) (w 0xb7c0da80390a71 0x81c4f8826901d6 0x25dc27280dd102e 0x19340bd82650b9a)) (q (w 0x1142bb84ed0cf6 0x13b40298d0d10fa 0x217c083879b114e 0xc401d8047001e) (w 0x26140f7400d801a 0x4740638cd28063 0x286c0a540398b62 0x1ac4468848907b2)))) (q (q (q (w 0x2cec3bc885f022e 0x178400682a311ba 0xfec45388a5001e 0x28a201dc839113e) (w 0x3ec3cd8889020e 0x1ac43e0803b09da 0x229408b88dd0bc2 0x34151800f10be)) (q (w 0xf443e403b914e 0x18c3aa84290416 0x13ec24481431436 0x193445388390546) (w 0x3401d82af0ef2 0x3c42f8035113e 0x6e41c8403d9072 0x1cc12b81e303c2))) (q (q (w 0xf458d40478ada 0x227a01ec89f1072 0x14e01e879b128e 0xf3436587230bcd) (w 0x18c0a78487102e 0x126c329814301ee 0x224c40e8489091a 0x2c6c0c1864d0546)) (q (w 0x41c45c80530eaa 0xabc3bc803d0f36 0x3c42f800d0076 0x227c41c856d07f6) (w 0x11e6818046807b 0xd652880f30069 0x28a444480f31515 0x99401a879b020e))))) (q (q (q (q (w 0x1de40c1803d0cf6 0x20e4453803b055e 0x34151800f10be 0x21f45188aec806b) (w 0xee2008257008a 0x227c2b08893005d 0x1de442f804510fa 0x22942f08035021a)) (q (w 0x7e4426403d801e 0x100401e80350076 0x2fcc014403b913e 0x23c20b80790172) (w 0xec3aa80831436 0xf41578779114e 0xd400682a302f6 0x1de4518802e8053))) (q (q (w 0x11443e88a71676 0xd444988a50bc2 0xee007885f113e 0x227c01a80450065) (w 0x217c083804b0076 0xa6014879b001e 0x3ec2c989551111 0x59443e88a714da)) (q (w 0x217c45281170d62 0xd400682a3001e 0x23409740338052 0x303a01dca5109da) (w 0x129c2fd8a59011a 0x222464d85cb01e6 0x11407b887d14b6 0xf60c1867b06ba)))) (q (q (q (w 0xf8450d83a310f9 0x49c3f782a11112 0x224c09982d500ae 0x1e6a025c00f10be) (w 0x213402580539666 0xabc3bc88a7007a 0xd401480330c9a 0x3c42f800d0546)) (q (w 0xa6078806a801b 0x27ea019c67d033d 0x34ba01ac507076e 0x2c74452403d8836) (w 0x12e006886f000e 0x2b404282d113f5 0xf202bc00d10de 0x16e4fd803d896a))) (q (q (w 0x30b443e8307072d 0x16c3aa825700ae 0x12c06e812100ce 0x63441c889f0ada) (w 0x15e006886f114e 0x1de425c80350681 0x63433e8057006b 0x15e006886f114e)) (q (w 0x27ea029c4df00a5 0x175c1cd405d8af6 0x14c45340638c66 0x15c426800d10de) (w 0x27ea029c00f10be 0x95c616887d060e 0x3742b6875500e6 0x227c006886f0096)))))) (q (q (q (q (q (w 0x63402d80351072 0xd6006886f0cfa 0xa72025c11900a5 0x22d44fd83bd01a6) (w 0x12b426f818d09a2 0x95c1ff804b00c6 0x143c2b6875500e6 0x22cc43e8a7d1112)) (q (w 0x217c132899b0ef2 0x3fc01a884d001e 0x227c4538007114a 0x3443780531072) (w 0x21344cd877900ba 0x2294453867d006a 0x21bc007885f000e 0x9ac4fd4035801a))) (q (q (w 0x229c006886f031a 0xb64437404b806a 0x217c025884d001a 0x3842fa4053801e) (w 0x4f443e81ab0b2e 0xd44498a7d1112 0x99441c8965022e 0x217c025884d085e)) (q (w 0x1e6a01ac053001e 0x217c01a810709be 0x14c006886f001e 0x22940cf8150801f) (w 0x21bc0c680070cfa 0x1de4453800f001a 0x104c25e8d2e806b 0x21bc007803513f6)))) (q (q (q (w 0x9e2006c8a7001a 0x1cea007c275147a 0x1f241444035830e 0x20f402288808097) (w 0x15e1048c6480a7 0x16e006802510a1 0x1daa02ec54d1115 0x3112031c77b000a)) (q (w 0x14c4024810f032e 0xfec24280cf0046 0x1c4304065801a 0xf2400288a880cf) (w 0x2cc431406b88c6 0x21cc012886280e3 0x96006800910a2 0x1d6446801d10ad))) (q (q (w 0x1de454801d10c1 0x1e62c185870abd 0x20e3c6801d0f3d 0x214c044c01d10e5) (w 0x30f40e2833a8117 0xaa047c00d186a 0x19c429402b8982 0x74003887280cf)) (q (w 0x2152003c07700ce 0x216204cc881003a 0x14061409d85e6 0x2962a780670336) (w 0x1daa054c01d1079 0x2e8a055c77d003a 0x164c04b40ad852a 0x301c63e84890346))))) (q (q (q (q (w 0x1a1402540978926 0xe9c13b404b831a 0x99408480b384ea 0xff4037836e8173) (w 0x2d627480b480df 0x1f2c05c805502e5 0x2fd202ac00d0aae 0xc6c60e837f07b6)) (q (w 0x13e400940bb869a 0x51c10c40818102 0x2e943ac40bd8102 0x2fe00e84630106) (w 0x6fc0d28ab31269 0x118c44d8083015e 0x74446800d003a 0x2a9419540c3801a))) (q (q (w 0x120c07e83e30492 0x18dc0058115081a 0x108405f400b869a 0x171a05fcadd07d2) (w 0x13c018805707a2 0x103c39280ff128a 0x34344f4818303ee 0xccc0af80990156)) (q (w 0x2fc00182450326 0x21cc041826503ea 0x7c05d88511136 0x13e400580810026) (w 0x118c06780c30a5e 0x15e006801d06ba 0x226c04180151119 0x3400e84631152)))) (q (q (q (w 0x28200ac057080a 0xc9c27c880702fa 0xbf414b40a1899e 0xc12280d90132) (w 0x133c19380070142 0x118c02b84fb002a 0x561ae800d003a 0x542ac801d1119)) (q (w 0xc7404c4057801a 0x2c00980810702 0x118c02b84f9069a 0x542b28549003a) (w 0x201c05e400b801a 0x107c26a830b04e2 0xc005818d0d0a 0x7400a85490ad6))) (q (q (w 0x252005c35d001a 0xb9c07b801116fa 0x296c43f401587ae 0x6c05a40579116) (w 0x6e005800d003a 0x6d446780930269 0x19ac20586230c3a 0x12cc00885b5062a)) (q (w 0x44c15f840f09c6 0x18b400584e902f6 0xd14147844c8103 0x118c0678bdf006e) (w 0x214463b81bf1136 0x27a01bc00d003a 0xa041cc808f0e82 0x1dc61580ad0926))))))) (q (q (q (q (q (q (w 0x31dc01b808100fe 0x11400d88510006 0x30d452d82650132 0x118c44d8873111a) (w 0x2c0bd815706ba 0x26201bc00d003a 0x374006846313d2 0x24242b9817b0242)) (q (w 0x13e408988e3024a 0xdc00580b5069a 0x24aa01bc00b09b2 0x342b580030036) (w 0x494484401b86ba 0x13e41a688e3016a 0x2c08985490036 0xc145fe400b806e))) (q (q (w 0xf1c1dc802909fa 0x4422b89950912 0x13a4271805f10e2 0x2c02b863109b2) (w 0x321401c401b8872 0x18bc340817b08b6 0xdc274802a806f 0x1f5a00dc4390036)) (q (w 0x7d405782c9034a 0x2e3c055801b0106 0x223403b805b186a 0x118c067889b000e) (w 0x994006801d0016 0x265415789188037 0x9467886310ff6 0x118c26c84e909c6)))) (q (q (q (w 0x96005800d003a 0x2bc52d80830132 0x6c062889b111a 0x994006801d08c6) (w 0x31459480068037 0x226c23180af02ba 0x2c006801d107a 0x18b40a44037986a)) (q (w 0x118c003807700b6 0x94005800d003a 0x296c04c80370106 0x6c44688a31452) (w 0x3400e846304ca 0x2de40fd81208037 0x10e416e80290c6e 0x13a40518500804b))) (q (q (w 0x18bc22d84890056 0x742318077171e 0x10e416e8029001a 0x62c0a2402b8036) (w 0x2c006801d0306 0x11ec0e388f8806f 0x32432786530b3e 0x34344f482e102b2)) (q (w 0xb1c41180990f02 0x25b400f80f90592 0x9407f8ae5117e 0x226c41e8083006e) (w 0x6c0058463019e 0x7401580c509f6 0x244042401f801a 0x9606d808d0026))))) (q (q (q (q (w 0x9405580e70131 0x4840088b7f0c62 0x44c0bd84e316f2 0x2c231802b003e) (w 0xb740148637001a 0x1a00fc01b0872 0x7c003c00d08c6 0x9ac17788a2804b)) (q (w 0x133c00c80110132 0x634006801d08c6 0x118c012808b09aa 0x16a008c01f001a) (w 0x44006801d0016 0x2142003c0070033 0x2aa00fc00d003a 0x7c55588a3007e))) (q (q (w 0x64003887308c6 0x7e006801d0022 0x3400e801110a1 0x226c0af80828023) (w 0x74231801f0022 0x1c00d852f001a 0x64044800c800f 0x2a2003c00709b2)) (q (w 0x34003856f0016 0x1e34002879c800f 0x2da005c007001a 0x3c36d4011800e) (w 0x340c1c8893511ea 0x33c46080590592 0x9940068007013a 0x660288862801f)))) (q (q (q (w 0x1c0fa800f10c2 0x3e1328443001a 0x228401d82a3048d 0x3c005817b0886) (w 0x18c07b88611152 0xe2200dc00d000e 0x254200ec4e507ae 0x6540e7851308ca)) (q (w 0x33fc16088f513d2 0x30d449e88bf043a 0x274067836d0062 0x8c1328a4d000e) (w 0x7e00683fb0a62 0x143c2fe863300d9 0x21fc0e681cf00ba 0x343449a805512da))) (q (q (w 0x20ec1fd801f0172 0x110c031801b003a 0x22a4006800710c2 0x17200dc00f0016) (w 0x34450855b0022 0x504454800710c2 0xbc1b8887f06ea 0x2c04e88610036)) (q (w 0x3e003800d001e 0x1c00780050031 0x11c3ab4005801a 0xe0c00b88a1007a) (w 0x20ec003809d00b2 0x3e006818d0066 0x1ac00784df0015 0x140308067014a)))))) (q (q (q (q (q (w 0x1aba002c00d000e 0x2c432988f90dde 0xa4a005c0cf054e 0x6dc0e686ef0622) (w 0x24d4059896d009e 0x13f424d848d0016 0x20ac0c983fb0046 0x110c42a80450a1e)) (q (w 0x1d4319826503ea 0x218c42c80c5015e 0x32005c007001a 0x2c6c415400f85de) (w 0x21540058045093e 0x2e0038071001e 0x1c022829f10a9 0xa8c03d8392801f))) (q (q (w 0x22fc02680b28023 0xc7c1c9401984ca 0x4400c833b012e 0x110c31883bf0e92) (w 0x1e343558859018a 0x1c4007882b10c6 0x6600680ab000e 0x204c02686ad0215)) (q (w 0x34344f4835b0162 0x14c4024801910aa 0x3c41583fb0046 0x2c3c6817b00e2) (w 0x99400380cf10b2 0x3282005c00d018a 0xc8436888f902d6 0x208c303829910f2)))) (q (q (q (w 0x25b467e84691a06 0x41c02c80430592 0x3406280cf1182 0x28a415180b88033) (w 0x1d9c41880f70076 0x1c022813d0f12 0x20ba00dc70b0886 0x6c3c8876f003a)) (q (w 0x18cc564401b80a6 0x763cf87890f26 0x1df444683490029 0x142400e8a51107a) (w 0x21e40db851f0496 0x3fc262893d046e 0xa8c058881314c6 0x296c68689e90082))) (q (q (w 0x33c385801b0356 0x2c00c80c504ca 0x5b40c840158886 0x1c8449e85a30456) (w 0x124c1c882c11046 0xda404380df01c6 0x540178b1d093e 0x293406280cf0006)) (q (w 0x1b4200ac2650016 0xa6411b887900de 0x2c44098103098a 0x31413280cf054e) (w 0x7600c82470037 0x177c18482eb071d 0x1ad40f0807302de 0x6a416086870456))))) (q (q (q (q (w 0x6e40208b97127a 0x99452680cf003a 0x10400d401d8032 0x6e13281ab1a1a) (w 0x1c842d183ab09f9 0xda406f80e30582 0x6c00e8b1d093e 0x293406280cf002a)) (q (w 0x110c005801904ca 0x1e240228790802b 0x76022874c8037 0x1d9c41e80110e89) (w 0x8443c84bf003a 0x40c0d4829901ba 0x2c440984c501fe 0x17940628265019e))) (q (q (w 0x3400a80650036 0x110c00580190e16 0x46221800b048e 0x7842008b970275) (w 0x93c29881b90082 0x760068265149a 0x2a8200fc0cf00f9 0x1c7404d835b043a)) (q (w 0x7c00881ab13d2 0x6400a8065003a 0x2c0068265149a 0x4f444140118886) (w 0x11441983791526 0x16142c3889b00f2 0x2e003800b0022 0x21740348ae10ed5)))) (q (q (q (w 0x33c022800f10aa 0x1c42c800b00c2 0x2ac13781c0801f 0x66414f82af10aa) (w 0x3c415886300e2 0x2c030800d0d56 0xdec029400f800e 0x249a008c0030d0a)) (q (w 0x1b240838d03014e 0x31446082c900b2 0x561ae80c102f2 0x55c0058061031a) (w 0x660038005001e 0x48c3b380330ef9 0xba4131826104ba 0x1a1468680690546))) (q (q (w 0xb1400c80030022 0x1840c680cf1182 0x1c002800f0016 0x12c1bd879e8007) (w 0x137c45140118d0a 0x223a008c0110f32 0x44001889b0706 0x1c002800b00c2)) (q (w 0x4607b826e8007 0x4418381290ecd 0x14c019882f002e 0x6340ab8015031a) (w 0xc14f85e5001e 0x14003800b00c2 0x6c26f80528023 0xc8c5cc8012802b))))))))) (q (q (q (q (w 0xefc1a086b30eb2 0x1df448c879f0c62 0x12e401a40139102 0x1e443ad8631077e) (w 0x4c33e84df0bca 0x1a344244013802a 0x166c1804017819e 0x1bd44c7832f002e)) (q (w 0x37c07187410582 0x2c74157808701ba 0x33c00880150026 0x3c526818d0886) (w 0x184001829f04ca 0x3e00280070016 0x299c52b867d1239 0x634001800f1136))) (q (q (w 0x14003800b00c2 0x2414183a08007 0x2e0048862800b 0x3e00680070006) (w 0x24007800110a1 0x2152000c00d0006 0x15bc003882b008a 0xe00680010aca)) (q (w 0x28044e5813d00a5 0x15942b78007008a 0x1902007c00d0002 0x11b416281b70cf6) (w 0xc08388c101da 0x15bc2b280530b96 0x400789e11256 0x3941c94003801a)))) (q (q (w 0x202c4f080030036 0x24ac2b7856500a6 0xe000800d001e 0x160068007000a) (w 0x1c00680030015 0x30ac132802c8017 0x214403f8c7704b2 0x42b2856f0016)) (q (w 0x193400680030012 0xf240304001800a 0xc00480070002 0x27001a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u47 := (R u111 Z2382 111)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4083,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1073 85),Z2031,Z2910⟩,⟨⟨(R u76 Z182 76),(R Z4147 u63 63),(R u76 Z182 76),(R u76 Z182 76)⟩,(R u27 Z1353 27),(R u101 Z2311 101),(R u96 Z3305 96)⟩,⟨(R u27 Z524 27),Z1724,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3663⟩,⟨(R u76 Z814 76),(R Z1868 u108 108),Z2700,Z3962⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4099,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1110 85),Z2056,(R u121 Z2937 121)⟩,⟨⟨Z334,Z4163,Z334,Z334⟩,Z1496,Z2346,Z3375⟩,⟨(R (R u76 Z613 76) u108 108),Z1756,(R (R Z2567 u58 58) u178 178),Z3817⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1901 101),Z2771,(R Z3983 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4115,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1166 85),(R u121 Z2106 121),(R Z3129 u63 63)⟩,⟨Z405,Z1546,Z2372,Z3495⟩,⟨Z687,Z1787,Z2643,Z3904⟩,⟨(R u20 Z946 20),(R u101 Z1937 101),Z2806,Z4003⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4131,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1223 96),(R Z2169 u108 108),Z3204⟩,⟨Z469,(R u96 (R u92 Z1644 92) 96),(R u111 Z2420 111),Z3608⟩,⟨(R u111 Z754 111),Z1822,(R u20 Z2660 20),(R Z3944 u90 90)⟩,⟨(R (R (R u20 Z1014 20) u28 28) u148 148),(R u101 Z1997 101),Z2856,(R Z4038 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4087,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),Z2043,(R u57 Z2925 57)⟩,⟨⟨Z284,(R Z4151 u124 124),Z284,Z284⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2329,Z3318⟩,⟨(R u27 Z532 27),Z1729,Z2488,Z3670⟩,⟨(R u96 Z819 96),(R u37 Z1878 37),(R u37 (R u21 Z2720 21) 37),Z3969⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4103,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),Z2062,(R u121 Z2943 121)⟩,⟨⟨(R Z350 u69 69),(R Z4167 u63 63),(R Z350 u69 69),(R Z350 u69 69)⟩,Z1510,Z2356,Z3417⟩,⟨Z648,Z1762,Z2591,Z3823⟩,⟨(R u20 Z897 20),(R u37 Z1907 37),Z2790,Z3991⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4119,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1180,Z2135,(R u121 Z3143 121)⟩,⟨(R u1 Z415 1),(R u27 Z1570 27),Z2376,Z3521⟩,⟨Z715,Z1797,Z2647,Z3908⟩,⟨(R (R Z983 u84 84) u91 91),(R u101 Z1941 101),(R Z2832 u63 63),Z4007⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4135,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u57 Z1245 57),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3208⟩,⟨Z479,(R u96 Z1656 96),(R u111 Z2426 111),Z3613⟩,⟨Z781,(R Z1841 u164 164),Z2664,Z3950⟩,⟨(R u21 Z1049 21),Z2011,Z2875,(R Z4042 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4091,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1084 21),Z2047,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z291,Z4155,Z291,Z291⟩,(R u21 Z1449 21),Z2335,Z3323⟩,⟨(R u76 Z543 76),Z1737,Z2541,Z3767⟩,⟨Z830,(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),Z3973⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4107,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1141 21),(R u57 Z2070 57),(R u121 Z2980 121)⟩,⟨(R Z376 u136 136),(R Z1521 u32 32),Z2362,Z3428⟩,⟨(R Z670 u69 69),Z1771,Z2606,Z3866⟩,⟨Z903,(R u37 Z1912 37),Z2794,Z3995⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4123 u63 63),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1192,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3168⟩,⟨(R u65 Z440 65),(R u96 Z1587 96),(R u111 Z2411 111),Z3545⟩,⟨Z721,Z1801,(R u20 Z2651 20),Z3913⟩,⟨(R u20 Z993 20),(R u37 Z1961 37),Z2840,(R Z4011 u124 124)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4139,(R u20 Z157 20),(R u20 Z157 20)⟩,(R (R Z1282 u90 90) u91 91),Z2211,Z3259⟩,⟨(R u76 Z489 76),(R u37 (R u1 Z1677 1) 37),(R u111 Z2430 111),Z3637⟩,⟨(R (R Z800 u12 12) u32 32),Z1845,Z2674,Z3954⟩,⟨(R u85 Z1060 85),Z2020,(R (R Z2885 u64 64) u184 184),(R Z4046 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4095,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),Z2051,(R u121 Z2933 121)⟩,⟨⟨(R Z326 u5 5),Z4159,(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z1470 u157 157),Z2342,Z3328⟩,⟨(R u92 (R u76 Z594 76) 92),Z1752,Z2560,Z3810⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1894 101),Z2766,Z3977⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4111 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1154 u151 151),(R u121 Z2093 121),Z3105⟩,⟨Z401,Z1536,Z2368,Z3471⟩,⟨Z677,Z1775,(R (R Z2618 u59 59) u179 179),Z3896⟩,⟨(R u27 (R u20 Z941 20) 27),(R u101 Z1933 101),Z2799,Z3999⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4127,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1206 u32 32),(R Z2165 u108 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z450 65),(R u96 (R u92 Z1637 92) 96),(R u111 Z2415 111),Z3601⟩,⟨Z727,Z1814,(R u20 Z2656 20),(R Z3917 u63 63)⟩,⟨(R u20 Z1002 20),(R u101 Z1985 101),Z2850,(R Z4015 u63 63)⟩⟩,⟨⟨⟨Z174,Z4143,Z174,Z174⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3298⟩,⟨(R u76 Z500 76),(R u101 (R u65 Z1703 65) 101),(R u111 Z2434 111),Z3645⟩,⟨(R u76 Z808 76),Z1854,(R (R Z2695 u84 84) u124 124),(R Z3958 u124 124)⟩,⟨(R u85 Z1065 85),Z2026,Z2906,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4084,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2032,Z2911⟩,⟨⟨(R u76 Z185 76),Z4148,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u27 Z1355 27),(R u111 (R u101 Z2313 101) 111),(R u96 Z3306 96)⟩,⟨(R u27 Z528 27),Z1726,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3665⟩,⟨(R u96 (R u76 Z815 76) 96),(R Z1869 u108 108),(R u37 (R u21 Z2710 21) 37),(R Z3964 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4100,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),Z2058,(R u121 Z2939 121)⟩,⟨⟨Z335,(R Z4164 u63 63),Z335,Z335⟩,Z1500,Z2348,Z3385⟩,⟨(R Z644 u5 5),Z1758,Z2588,Z3820⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),Z2776,(R Z3984 u90 90)⟩⟩,⟨⟨⟨Z87,Z4116,Z87,Z87⟩,(R u85 Z1167 85),Z2117,(R u121 Z3132 121)⟩,⟨Z406,(R Z1551 u90 90),Z2373,Z3496⟩,⟨Z690,Z1788,Z2644,Z3905⟩,⟨(R u27 Z953 27),(R u101 Z1938 101),Z2812,Z4004⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4132 u63 63),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1228 96),Z2170,Z3205⟩,⟨Z476,(R u96 (R u92 Z1645 92) 96),(R u111 Z2421 111),Z3609⟩,⟨(R u111 Z765 111),Z1825,Z2661,Z3947⟩,⟨(R (R (R u20 Z1015 20) u28 28) u148 148),(R u111 (R u101 Z1998 101) 111),Z2858,(R Z4039 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4088,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),Z2044,(R u57 Z2926 57)⟩,⟨⟨Z286,Z4152,Z286,Z286⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2330,Z3319⟩,⟨(R Z534 u12 12),Z1732,(R u57 Z2490 57),Z3696⟩,⟨(R u96 (R u76 Z820 76) 96),(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101),Z3970⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4104,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1131 21),Z2063,(R u121 Z2945 121)⟩,⟨(R Z352 u69 69),Z1517,Z2358,Z3424⟩,⟨Z650,Z1763,Z2592,Z3824⟩,⟨(R u20 Z898 20),(R u37 Z1908 37),Z2791,Z3992⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4120,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨(R u1 Z420 1),(R (R Z1577 u32 32) u63 63),Z2377,Z3522⟩,⟨Z718,Z1798,Z2648,Z3909⟩,⟨(R (R Z984 u84 84) u91 91),Z1957,Z2837,Z4008⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4136,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u57 (R u27 Z1248 27) 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3209⟩,⟨(R Z480 u12 12),Z1659,(R u111 Z2427 111),Z3632⟩,⟨Z786,(R (R Z1842 u44 44) u164 164),(R u20 Z2665 20),Z3951⟩,⟨(R u21 Z1050 21),Z2016,(R (R Z2880 u64 64) u184 184),(R Z4043 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4092,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1085 21),Z2048,(R u121 Z2930 121)⟩,⟨⟨Z293,(R Z4156 u124 124),Z293,Z293⟩,(R u21 Z1452 21),Z2339,Z3325⟩,⟨(R u76 Z545 76),Z1749,Z2547,Z3769⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),Z2753,Z3974⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4108,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),(R u57 Z2074 57),(R u121 Z3036 121)⟩,⟨(R Z377 u136 136),(R Z1524 u32 32),Z2365,Z3449⟩,⟨Z671,Z1772,Z2613,Z3868⟩,⟨Z908,(R u37 Z1913 37),Z2795,Z3996⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4124,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u20 Z1194 20),Z2150,Z3178⟩,⟨(R u65 Z443 65),(R u96 Z1588 96),(R u111 Z2412 111),Z3547⟩,⟨Z722,Z1808,Z2652,Z3914⟩,⟨(R u20 Z995 20),(R u37 Z1970 37),Z2841,(R Z4012 u124 124)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4140 u63 63),(R u20 Z160 20),(R u20 Z160 20)⟩,Z1305,(R u111 Z2214 111),Z3292⟩,⟨Z492,(R u37 (R u1 Z1678 1) 37),(R u111 Z2431 111),Z3639⟩,⟨(R u76 Z804 76),Z1847,Z2676,Z3955⟩,⟨(R u85 Z1061 85),Z2022,Z2888,(R (R Z4047 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4096,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),Z2052,(R u121 Z2934 121)⟩,⟨⟨Z331,(R Z4160 u63 63),Z331,Z331⟩,(R u85 Z1478 85),Z2343,Z3351⟩,⟨(R u92 (R u76 Z599 76) 92),Z1753,(R (R Z2562 u58 58) u178 178),Z3813⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1895 101),Z2767,(R Z3978 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4112,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1157 85),(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨Z402,(R u96 Z1540 96),Z2369,Z3472⟩,⟨Z678,Z1782,(R (R Z2619 u59 59) u179 179),Z3897⟩,⟨(R u20 Z943 20),(R u101 Z1934 101),Z2802,Z4000⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4128,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1216 96),(R Z2166 u108 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z455,(R u96 (R u92 Z1638 92) 96),(R u111 Z2416 111),Z3602⟩,⟨Z729,Z1817,(R u20 Z2657 20),Z3940⟩,⟨(R (R (R u20 Z1010 20) u28 28) u148 148),(R u111 (R u101 Z1986 101) 111),Z2851,(R Z4016 u63 63)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4144,(R u76 Z176 76),(R u76 Z176 76)⟩,(R (R Z1313 u58 58) u154 154),(R (R Z2299 u47 47) u173 173),(R u96 Z3299 96)⟩,⟨Z503,(R u101 (R u65 Z1704 65) 101),Z2435,Z3649⟩,⟨(R u96 (R u76 Z809 76) 96),Z1857,(R (R Z2697 u84 84) u124 124),Z3959⟩,⟨(R u85 Z1066 85),Z2028,Z2907,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4085,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1076,Z2033,(R u57 Z2923 57)⟩,⟨⟨(R Z190 u84 84),Z4149,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u27 Z1358 27),(R u111 (R u101 Z2316 101) 111),(R u96 Z3310 96)⟩,⟨(R u27 Z529 27),Z1727,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3666⟩,⟨(R u96 Z817 96),(R Z1870 u108 108),(R u37 (R u21 Z2716 21) 37),Z3967⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4101 u63 63),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),Z2060,(R u121 Z2940 121)⟩,⟨⟨Z336,(R Z4165 u124 124),Z336,Z336⟩,Z1506,Z2349,Z3412⟩,⟨Z645,Z1760,Z2589,Z3821⟩,⟨(R u20 Z894 20),Z1905,Z2777,Z3989⟩⟩,⟨⟨⟨Z88,Z4117,Z88,Z88⟩,(R u85 Z1168 85),Z2122,(R u121 Z3137 121)⟩,⟨(R u1 Z408 1),Z1553,Z2374,Z3517⟩,⟨(R Z696 u142 142),Z1791,Z2645,Z3906⟩,⟨(R u27 Z954 27),(R u101 Z1939 101),Z2813,Z4005⟩⟩,⟨⟨⟨Z139,Z4133,Z139,Z139⟩,(R u57 (R u27 Z1239 27) 57),Z2185,Z3206⟩,⟨Z477,(R u96 (R u92 Z1650 92) 96),(R u111 Z2424 111),Z3610⟩,⟨Z771,Z1831,(R u20 Z2662 20),Z3948⟩,⟨(R u21 Z1044 21),(R u111 (R u101 Z1999 101) 111),Z2859,(R Z4040 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4089,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),Z2045,(R u57 Z2927 57)⟩,⟨⟨Z287,(R Z4153 u63 63),Z287,Z287⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2332,Z3321⟩,⟨(R u76 Z539 76),Z1734,Z2511,Z3749⟩,⟨(R u96 (R u76 Z822 76) 96),(R u37 Z1885 37),(R u101 (R u85 Z2742 85) 101),Z3971⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4105,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),Z2064,(R u121 Z2977 121)⟩,⟨Z353,Z1518,Z2359,Z3425⟩,⟨(R Z666 u69 69),Z1765,Z2593,Z3825⟩,⟨(R u20 Z899 20),(R u37 Z1910 37),Z2792,Z3993⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4121 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u20 Z1188 20),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3158⟩,⟨(R u65 Z434 65),(R u96 Z1582 96),Z2379,Z3524⟩,⟨Z719,Z1799,Z2649,Z3910⟩,⟨(R u20 Z990 20),Z1958,Z2838,Z4009⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4137,(R u20 Z153 20),(R u20 Z153 20)⟩,(R u57 (R u27 Z1251 27) 57),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3210⟩,⟨(R Z481 u12 12),(R u37 (R u1 Z1666 1) 37),(R u111 Z2428 111),Z3633⟩,⟨Z792,(R (R Z1843 u44 44) u164 164),(R u20 Z2666 20),Z3952⟩,⟨(R u21 Z1053 21),Z2017,(R (R Z2881 u64 64) u184 184),(R Z4044 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4093,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1103 85),Z2049,(R u121 Z2931 121)⟩,⟨⟨(R Z296 u69 69),(R Z4157 u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1456 21),Z2340,Z3326⟩,⟨(R u76 Z547 76),Z1750,Z2548,Z3773⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1891 101),Z2764,Z3975⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4109,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1143 21),(R u57 Z2076 57),(R u121 Z3037 121)⟩,⟨Z380,(R u96 Z1529 96),Z2366,Z3469⟩,⟨Z672,Z1773,(R (R Z2615 u59 59) u179 179),Z3871⟩,⟨(R (R Z930 u84 84) u90 90),(R u37 Z1914 37),Z2796,Z3997⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4125,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u20 Z1195 20),Z2161,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z446 65),(R u96 Z1589 96),(R u111 Z2413 111),Z3551⟩,⟨Z723,Z1811,(R u20 Z2654 20),(R Z3915 u124 124)⟩,⟨(R u20 Z996 20),(R u37 Z1971 37),Z2842,Z4013⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4141,(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2220 u108 108),Z3293⟩,⟨(R u76 Z496 76),(R u101 (R u65 Z1692 65) 101),(R u111 Z2432 111),Z3641⟩,⟨Z805,Z1848,Z2679,Z3956⟩,⟨(R u85 Z1062 85),Z2023,Z2889,(R Z4048 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4097 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),Z2053,(R u121 Z2935 121)⟩,⟨⟨Z332,(R Z4161 u63 63),Z332,Z332⟩,(R u85 Z1481 85),Z2344,Z3352⟩,⟨(R u92 (R u76 Z603 76) 92),Z1754,(R (R Z2563 u58 58) u178 178),Z3814⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1896 101),Z2768,Z3979⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4113 u63 63),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1158 85),(R u121 Z2100 121),(R u57 Z3112 57)⟩,⟨Z403,(R u96 Z1541 96),Z2370,Z3488⟩,⟨Z683,Z1784,Z2641,Z3899⟩,⟨(R u27 (R u20 Z944 20) 27),(R u101 Z1935 101),Z2803,Z4001⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4129,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1217 96),(R Z2167 u108 108),Z3198⟩,⟨Z459,(R u96 (R u92 Z1639 92) 96),(R u111 Z2417 111),Z3604⟩,⟨Z730,Z1818,Z2658,Z3941⟩,⟨(R (R (R u20 Z1011 20) u28 28) u148 148),(R u101 Z1987 101),Z2853,(R Z4036 u90 90)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4145 u124 124),(R u76 Z178 76),(R u76 Z178 76)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u111 (R u101 Z2304 101) 111),(R u96 Z3300 96)⟩,⟨(R Z510 u90 90),Z1712,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3651⟩,⟨(R u76 Z810 76),(R Z1865 u108 108),(R (R Z2698 u84 84) u124 124),(R Z3960 u63 63)⟩,⟨(R u85 Z1068 85),Z2029,Z2908,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4086,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1077 21),Z2042,(R u57 Z2924 57)⟩,⟨⟨(R Z272 u5 5),Z4150,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u111 (R u101 Z2317 101) 111),Z3317⟩,⟨(R u27 Z531 27),Z1728,(R Z2487 u108 108),Z3668⟩,⟨Z818,(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37),Z3968⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4102 u63 63),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1129,Z2061,(R u121 Z2942 121)⟩,⟨⟨(R Z349 u69 69),(R (R Z4166 u63 63) u124 124),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1507,Z2353,Z3415⟩,⟨Z647,Z1761,Z2590,Z3822⟩,⟨(R u20 Z896 20),(R u37 Z1906 37),Z2778,Z3990⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4118,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1171 85),Z2124,(R u121 Z3138 121)⟩,⟨(R u1 Z414 1),(R u27 Z1565 27),Z2375,Z3519⟩,⟨Z705,Z1796,Z2646,Z3907⟩,⟨(R u27 Z956 27),(R u101 Z1940 101),(R Z2830 u63 63),Z4006⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,(R u57 Z1242 57),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3207⟩,⟨Z478,(R u96 (R u92 Z1651 92) 96),(R u111 Z2425 111),Z3611⟩,⟨Z777,(R (R Z1839 u44 44) u164 164),(R u20 Z2663 20),Z3949⟩,⟨(R u21 Z1046 21),(R u101 Z2000 101),Z2863,(R Z4041 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4090,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1083 21),Z2046,(R u57 Z2928 57)⟩,⟨⟨Z288,Z4154,Z288,Z288⟩,Z1447,Z2333,Z3322⟩,⟨(R u76 Z542 76),Z1735,(R u121 Z2516 121),Z3756⟩,⟨(R u96 Z823 96),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101),Z3972⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4106,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1140 21),(R u57 Z2067 57),(R u121 Z2978 121)⟩,⟨(R Z375 u136 136),Z1519,Z2361,Z3427⟩,⟨(R Z668 u69 69),Z1770,Z2594,Z3854⟩,⟨Z901,(R u37 Z1911 37),Z2793,Z3994⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4122,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u20 Z1189 20),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3167⟩,⟨(R u65 Z437 65),(R u96 Z1583 96),(R u111 Z2409 111),Z3525⟩,⟨Z720,Z1800,Z2650,Z3911⟩,⟨(R u20 Z992 20),(R u37 Z1959 37),Z2839,Z4010⟩⟩,⟨⟨⟨Z154,(R Z4138 u124 124),Z154,Z154⟩,(R u121 Z1280 121),(R u111 Z2209 111),(R u111 Z3257 111)⟩,⟨(R u76 Z486 76),(R u37 (R u1 Z1672 1) 37),(R u111 Z2429 111),Z3635⟩,⟨(R (R Z798 u12 12) u32 32),(R (R Z1844 u44 44) u164 164),(R u20 Z2667 20),Z3953⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2019,(R (R Z2884 u64 64) u184 184),(R Z4045 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4094,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1105 85),Z2050,(R u121 Z2932 121)⟩,⟨⟨(R Z298 u69 69),Z4158,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1462 21),Z2341,Z3327⟩,⟨(R u76 Z593 76),Z1751,Z2551,Z3774⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1892 101),Z2765,Z3976⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4110,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1144 21),(R u57 Z2080 57),(R u121 Z3039 121)⟩,⟨Z400,(R u96 Z1530 96),Z2367,Z3470⟩,⟨Z674,Z1774,(R (R Z2616 u59 59) u179 179),Z3872⟩,⟨Z936,(R u101 Z1932 101),Z2797,Z3998⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4126,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u20 Z1201 20),(R Z2164 u108 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z449 65),(R u96 (R u92 Z1633 92) 96),(R u111 Z2414 111),Z3598⟩,⟨Z724,Z1813,Z2655,Z3916⟩,⟨(R u20 Z1001 20),(R (R Z1983 u47 47) u167 167),Z2849,Z4014⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4142,(R u76 Z172 76),(R u76 Z172 76)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2276,(R u96 Z3294 96)⟩,⟨(R u76 Z498 76),(R u101 (R u65 Z1698 65) 101),(R u111 Z2433 111),Z3644⟩,⟨(R u96 Z806 96),Z1850,Z2685,Z3957⟩,⟨(R u85 Z1064 85),Z2025,Z2898,(R (R Z4049 u63 63) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4098 u124 124),Z35,Z35⟩,(R u85 Z1109 85),Z2054,(R u121 Z2936 121)⟩,⟨⟨Z333,(R Z4162 u124 124),Z333,Z333⟩,(R u85 Z1490 85),Z2345,Z3359⟩,⟨(R u92 (R u76 Z605 76) 92),Z1755,(R (R Z2565 u58 58) u178 178),Z3816⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1898 101),Z2770,(R Z3980 u63 63)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4114,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1159 85),(R u121 Z2102 121),(R u57 Z3124 57)⟩,⟨Z404,(R u96 Z1542 96),Z2371,Z3491⟩,⟨Z684,Z1785,Z2642,(R Z3901 u90 90)⟩,⟨(R u27 (R u20 Z945 20) 27),(R u101 Z1936 101),Z2804,Z4002⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4130 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1222 96),Z2168,Z3201⟩,⟨Z465,(R u96 (R u92 Z1643 92) 96),(R u111 Z2418 111),Z3606⟩,⟨Z736,Z1819,Z2659,Z3942⟩,⟨(R (R (R u20 Z1013 20) u28 28) u148 148),(R u111 (R u101 Z1995 101) 111),Z2855,(R Z4037 u90 90)⟩⟩,⟨⟨⟨Z180,Z4146,Z180,Z180⟩,(R u27 Z1352 27),(R u101 Z2310 101),Z3304⟩,⟨Z512,Z1723,(R (R (R Z2457 u44 44) u47 47) u176 176),Z3661⟩,⟨(R u96 Z811 96),(R Z1866 u108 108),(R (R Z2699 u84 84) u124 124),Z3961⟩,⟨(R u85 Z1069 85),Z2030,Z2909,Z4082⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
