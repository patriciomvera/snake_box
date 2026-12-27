import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2612830 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 127008023044231) (lf 3318163) (lf 9518817198302440767492)) (node (lf 47832447000599) (lf 999917878962176198) (lf 138552827412566) (lf 47832447000599)) (node (lf 10920940892388331929608) (lf 1044962122311188646) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 16845873339) (lf 16443416757) (lf 16845873339) (lf 16845873339))) (node (node (lf 10134560903) (lf 12175328519692063703106) (lf 117658213859356) (lf 10134560903)) (node (lf 153933305790472) (lf 119311307448473) (lf 153933305790472) (lf 153933305790472)) (node (lf 11611185293) (lf 15638012073) (lf 11611185293) (lf 11611185293)) (node (lf 139101174472861) (lf 2056411) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 110511187370117) (lf 14966972615) (lf 138549740404776) (lf 110511187370117)) (node (lf 1302673) (lf 14832738461) (lf 1302673) (lf 1302673)) (node (lf 11879702673) (lf 1958119) (lf 11879702673) (lf 11879702673)) (node (lf 12819292335) (lf 3293443) (lf 12819292335) (lf 12819292335))) (node (node (lf 46732801155093) (lf 14698586323) (lf 15772155968) (lf 46732801155093)) (node (lf 12148056197) (lf 122609976598687) (lf 12148056197) (lf 12148056197)) (node (lf 846776247694688404) (lf 2056419) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 13490495621) (lf 3473719) (lf 13490495621) (lf 13490495621)))) (node (node (node (lf 1597575) (lf 1646665) (lf 3449251) (lf 1597575)) (node (lf 118207768879239) (lf 999917328870719638) (lf 16644923512) (lf 118207768879239)) (node (lf 1044931881915941000) (lf 16712016103) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 35738221977629) (lf 843863) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 11208417415) (lf 1925325) (lf 12214255651) (lf 11208417415)) (node (lf 17044376608787) (lf 16846135515) (lf 17044376608787) (lf 17044376608787)) (node (lf 11879702695) (lf 1925347) (lf 11879702695) (lf 11879702695)) (node (lf 9298023808194401632412) (lf 8389369917) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 774704907479523460) (lf 1712209) (lf 117659824472116) (lf 774704907479523460)) (node (lf 1581213) (lf 1826911) (lf 1581213) (lf 1581213)) (node (lf 11879686289) (lf 1958063) (lf 11879686289) (lf 11879686289)) (node (lf 1441187619047702576) (lf 3408153) (lf 1441187619047702576) (lf 1441187619047702576))) (node (node (lf 117108525670547) (lf 8043744303020015894674) (lf 15436636262) (lf 117108525670547)) (node (lf 56628540153895) (lf 1810649) (lf 56628540153895) (lf 56628540153895)) (node (lf 9002857884217955877012) (lf 1859763) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295801989) (lf 3408193) (lf 14295801989) (lf 14295801989)))) (node (node (node (lf 10000343173) (lf 119310502125765) (lf 3383707) (lf 10000343173)) (node (lf 118208171532423) (lf 119311441764505) (lf 118208171532423) (lf 118208171532423)) (node (lf 1925293) (lf 15638257865) (lf 1925293) (lf 1925293)) (node (lf 106115557187765) (lf 136905574121688) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 22541666230281) (lf 15906513101) (lf 16643981347) (lf 22541666230281)) (node (lf 981886983952629915) (lf 68725718556701) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16040452263) (lf 1941709) (lf 16040452263) (lf 16040452263)) (node (lf 35738356211743) (lf 1139548161054572732) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 10403094675) (lf 1712335) (lf 12214362166) (lf 10403094675)) (node (lf 864778000343957648) (lf 1827031) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 12282405043) (lf 130857723297968) (lf 12282405043) (lf 12282405043)) (node (lf 1630403) (lf 3424553) (lf 1630403) (lf 1630403))) (node (node (lf 117108257235077) (lf 8117540287063797563540) (lf 117661166649416) (lf 117108257235077)) (node (lf 100616656707719) (lf 1099008067021586596) (lf 100616656707719) (lf 100616656707719)) (node (lf 105015642742935) (lf 2040053) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211393167559) (lf 3547567) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 13221601413) (lf 8560226109437932765320) (lf 117657945423896) (lf 13221601413)) (node (lf 7895918115861830975622) (lf 119311441666201) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879686309) (lf 1908905) (lf 11879686309) (lf 11879686309)) (node (lf 106115557138605) (lf 16712007896) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 92919001325703) (lf 8707854109071898083468) (lf 13087604776) (lf 92919001325703)) (node (lf 1302559) (lf 14832804045) (lf 1302559) (lf 1302559)) (node (lf 35737416572945) (lf 15906480301) (lf 35737416572945) (lf 35737416572945)) (node (lf 12953575607) (lf 16779165886) (lf 12953575607) (lf 12953575607))) (node (node (lf 7748434236364146507923) (lf 1712329) (lf 136351656640566) (lf 7748434236364146507923)) (node (lf 12148088997) (lf 14967070935) (lf 12148088997) (lf 12148088997)) (node (lf 12282388627) (lf 2056437) (lf 12282388627) (lf 12282388627)) (node (lf 13758963909) (lf 3391797) (lf 13758963909) (lf 13758963909))) (node (node (lf 6641530511650192507012) (lf 9003002018649834291348) (lf 136353669906516) (lf 6641530511650192507012)) (node (lf 819750800968704134) (lf 1099008067021340836) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 104465886920854) (lf 16980549845) (lf 104465886920854) (lf 104465886920854)) (node (lf 118210990497927) (lf 3391829) (lf 118210990497927) (lf 118210990497927))))) (node (node (node (node (lf 1106053) (lf 7896134315035445444742) (lf 3514795) (lf 1106053)) (node (lf 100615582834835) (lf 999917878962176150) (lf 136354877866086) (lf 100615582834835)) (node (lf 1044931881915957412) (lf 1071983720075411622) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16845889723) (lf 991335) (lf 16845889723) (lf 16845889723))) (node (node (lf 11208302727) (lf 1695949) (lf 136349911810076) (lf 11208302727)) (node (lf 153933305774088) (lf 136903762026649) (lf 153933305774088) (lf 153933305774088)) (node (lf 15906218149) (lf 893035) (lf 15906218149) (lf 15906218149)) (node (lf 103915996946589) (lf 2056379) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 110512261111941) (lf 16040714439) (lf 100067638165556) (lf 110512261111941)) (node (lf 1581215) (lf 139103053717661) (lf 1581215) (lf 1581215)) (node (lf 106114751766697) (lf 16040911055) (lf 106114751766697) (lf 106114751766697)) (node (lf 12819292319) (lf 3416479) (lf 12819292319) (lf 12819292319))) (node (node (lf 46732801187861) (lf 14295916691) (lf 136352327729216) (lf 46732801187861)) (node (lf 810742502202318980) (lf 14967038111) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1098981675319574692) (lf 2056403) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14295867589) (lf 3506487) (lf 14295867589) (lf 14295867589)))) (node (node (node (lf 1597587) (lf 12101424440460528091144) (lf 3187075) (lf 1597587)) (node (lf 118209782161559) (lf 14564384981) (lf 138555109113976) (lf 118209782161559)) (node (lf 10994736881380318609442) (lf 15638257865) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 68723839311925) (lf 843831) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 13355901063) (lf 1794255) (lf 12885426211) (lf 13355901063)) (node (lf 32437673631771) (lf 14832853147) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819243183) (lf 2056427) (lf 12819243183) (lf 12819243183)) (node (lf 9298010295745849426076) (lf 1711436585126035516) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 783713206245908614) (lf 44535388905489) (lf 126455917625396) (lf 783713206245908614)) (node (lf 1253521) (lf 14967070935) (lf 1253521) (lf 1253521)) (node (lf 12953460905) (lf 16040911055) (lf 12953460905) (lf 12953460905)) (node (lf 12953575613) (lf 3473689) (lf 12953575613) (lf 12953575613))) (node (node (lf 117110136283283) (lf 186923151433748) (lf 16643981379) (lf 117110136283283)) (node (lf 100617059377319) (lf 122060556402896) (lf 100617059377319) (lf 100617059377319)) (node (lf 1098981675319459988) (lf 1728691) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 7822338331541218279556) (lf 3440961) (lf 7822338331541218279556) (lf 7822338331541218279556)))) (node (node (node (lf 11074084997) (lf 119311039013061) (lf 109960827043856) (lf 11074084997)) (node (lf 118209782210711) (lf 14564384969) (lf 118209782210711) (lf 118209782210711)) (node (lf 1532079) (lf 15638257833) (lf 1532079) (lf 1532079)) (node (lf 139101174472891) (lf 16712106216) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 40133852274697) (lf 14832738501) (lf 16912449571) (lf 40133852274697)) (node (lf 10478164998020038606868) (lf 14832853205) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16040583343) (lf 1941677) (lf 16040583343) (lf 16040583343)) (node (lf 106115691405495) (lf 1139548160517701820) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 14161191059) (lf 14027432137) (lf 13087719478) (lf 14161191059)) (node (lf 1351717) (lf 14967038111) (lf 1351717) (lf 1351717)) (node (lf 12550840499) (lf 130857723101360) (lf 12550840499) (lf 12550840499)) (node (lf 1728707) (lf 3457321) (lf 1728707) (lf 1728707))) (node (node (lf 117110136316053) (lf 9003002018649834406036) (lf 126457259802696) (lf 117110136316053)) (node (lf 127005875314855) (lf 1062977070576468132) (lf 127005875314855) (lf 127005875314855)) (node (lf 104465887019174) (lf 16712114389) (lf 104465887019174) (lf 104465887019174)) (node (lf 127007486189767) (lf 3424585) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 11074183301) (lf 8560262138234951729288) (lf 126454038577176) (lf 11074183301)) (node (lf 1253401) (lf 14564368585) (lf 1253401) (lf 1253401)) (node (lf 12685025453) (lf 16712016041) (lf 12685025453) (lf 12685025453)) (node (lf 106115557138589) (lf 2072827) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 110511187370119) (lf 1695823) (lf 117659019165736) (lf 110511187370119)) (node (lf 10671579287) (lf 16980353237) (lf 10671579287) (lf 10671579287)) (node (lf 106114751783081) (lf 16980484301) (lf 106114751783081) (lf 106114751783081)) (node (lf 12953575599) (lf 16779034814) (lf 12953575599) (lf 12953575599))) (node (node (lf 1220629) (lf 14027399313) (lf 13087801408) (lf 1220629)) (node (lf 11342749829) (lf 122610245099679) (lf 11342749829) (lf 11342749829)) (node (lf 1482805) (lf 2007267) (lf 1482805) (lf 1482805)) (node (lf 112713432342661) (lf 3506485) (lf 112713432342661) (lf 112713432342661))) (node (node (lf 1237015) (lf 1761367) (lf 126458199326806) (lf 1237015)) (node (lf 1035923583082487942) (lf 1892455) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 855784546461073558) (lf 16980549813) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 127007083520135) (lf 3490133) (lf 127007083520135) (lf 127007083520135))))) (node (node (node (node (lf 1597573) (lf 8486430125394151096454) (lf 3178861) (lf 1597573)) (node (lf 118207768879251) (lf 972895731106496662) (lf 138553901154406) (lf 118207768879251)) (node (lf 1044928033423917192) (lf 57731273269289) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 9224227824150620029082) (lf 991319) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 13355786375) (lf 1679555) (lf 13087522846) (lf 13355786375)) (node (lf 10268893321) (lf 14564270233) (lf 10268893321) (lf 10268893321)) (node (lf 15906349229) (lf 1941739) (lf 15906349229) (lf 15906349229)) (node (lf 139100905971885) (lf 16846119099) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 6198790635083801870468) (lf 16040845519) (lf 105565196386356) (lf 6198790635083801870468)) (node (lf 1286297) (lf 139103053652125) (lf 1286297) (lf 1286297)) (node (lf 11879686313) (lf 16040911023) (lf 11879686313) (lf 11879686313)) (node (lf 12819226783) (lf 3383707) (lf 12819226783) (lf 12819226783))) (node (node (lf 99516071190675) (lf 14698602707) (lf 14362001475) (lf 99516071190675)) (node (lf 1368103) (lf 14966972575) (lf 1368103) (lf 1368103)) (node (lf 1098981675319574676) (lf 2056371) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 117111747289221) (lf 3391803) (lf 117111747289221) (lf 117111747289221)))) (node (node (node (lf 106662426886276) (lf 99135754491495030974873608) (lf 3391869) (lf 106662426886276)) (node (lf 118208171532435) (lf 119311441764553) (lf 118208171532435) (lf 118208171532435)) (node (lf 1433773) (lf 15638257833) (lf 1433773) (lf 1433773)) (node (lf 68723839311901) (lf 712759) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 13356032135) (lf 1053962173398220994) (lf 14362001443) (lf 13356032135)) (node (lf 50029859676187) (lf 9224371956933029675162) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819226791) (lf 1639370194860736556) (lf 12819226791) (lf 12819226791)) (node (lf 9298023808193998979228) (lf 1139548161054703836) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 11879456905) (lf 14027448521) (lf 136351522422836) (lf 11879456905)) (node (lf 1581209) (lf 1827035) (lf 1581209) (lf 1581209)) (node (lf 11879653521) (lf 16040911023) (lf 11879653521) (lf 11879653521)) (node (lf 106115624304816) (lf 3490073) (lf 106115624304816) (lf 106115624304816))) (node (node (lf 99516339658901) (lf 1531274456545656852) (lf 16644595832) (lf 99516339658901)) (node (lf 96218610196615) (lf 1892579) (lf 96218610196615) (lf 96218610196615)) (node (lf 1499191) (lf 1126034062429536434) (lf 1499191) (lf 1499191)) (node (lf 1630279) (lf 3506497) (lf 1630279) (lf 1630279)))) (node (node (node (lf 13221568645) (lf 8560262142083443769540) (lf 117657408552976) (lf 13221568645)) (node (lf 118209782145159) (lf 16711885015) (lf 118209782145159) (lf 118209782145159)) (node (lf 128655344124076) (lf 2040041) (lf 128655344124076) (lf 128655344124076)) (node (lf 103916399665309) (lf 16712106200) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 40134926016521) (lf 15906480325) (lf 100066832859176) (lf 40134926016521)) (node (lf 10478164998020038557708) (lf 16980353243) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 35737416622121) (lf 16980484301) (lf 35737416622121) (lf 35737416622121)) (node (lf 12953575611) (lf 1139544861982818492) (lf 12953575611) (lf 12953575611))) (node (node (lf 10403111059) (lf 14027432137) (lf 117659958689846) (lf 10403111059)) (node (lf 99517413531813) (lf 1827023) (lf 99517413531813) (lf 99517413531813)) (node (lf 12148170899) (lf 130857454665904) (lf 12148170899) (lf 12148170899)) (node (lf 1859779) (lf 3162411) (lf 1859779) (lf 1859779))) (node (node (lf 117108525670533) (lf 9002984002601856041108) (lf 136352864600136) (lf 117108525670533)) (node (lf 127005875364007) (lf 1099005867595432100) (lf 127005875364007) (lf 127005875364007)) (node (lf 104465887019158) (lf 16712114357) (lf 104465887019158) (lf 104465887019158)) (node (lf 113812943986823) (lf 3457353) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 13221666949) (lf 8560262142083443769480) (lf 136349643374616) (lf 13221666949)) (node (lf 1261021641035644936) (lf 16711885013) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 15906250925) (lf 15638012073) (lf 15906250925) (lf 15906250925)) (node (lf 139101174472885) (lf 16980599003) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 110512261111943) (lf 14027448519) (lf 126455112319016) (lf 110512261111943)) (node (lf 1302685) (lf 14832803997) (lf 1302685) (lf 1302685)) (node (lf 11879702697) (lf 16980484269) (lf 11879702697) (lf 11879702697)) (node (lf 12819325111) (lf 15973728446) (lf 12819325111) (lf 12819325111))) (node (node (lf 29139004497941) (lf 1712273) (lf 117660629778496) (lf 29139004497941)) (node (lf 12148121765) (lf 14967070879) (lf 12148121765) (lf 12148121765)) (node (lf 169328817643540) (lf 2007251) (lf 169328817643540) (lf 169328817643540)) (node (lf 14295834821) (lf 3359031) (lf 14295834821) (lf 14295834821))) (node (node (lf 30238650343447) (lf 1540282755446259734) (lf 15772336214) (lf 30238650343447)) (node (lf 1384489) (lf 1071984270166999238) (lf 1384489) (lf 1384489)) (node (lf 1414164371881811994) (lf 2007253) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 127008023109831) (lf 3539285) (lf 127008023109831) (lf 127008023109831))))) (node (node (node (node (lf 1204359) (lf 8486466157489704943750) (lf 3482023) (lf 1204359)) (node (lf 118208171548823) (lf 999917878962077846) (lf 16643981419) (lf 118208171548823)) (node (lf 1044931881915957384) (lf 1908967) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1548349) (lf 991287) (lf 1548349) (lf 1548349))) (node (node (lf 11208351879) (lf 1794253) (lf 136350046027806) (lf 11208351879)) (node (lf 10268876937) (lf 16711884953) (lf 10268876937) (lf 10268876937)) (node (lf 8707709976289488437388) (lf 1958123) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9298023808194401697948) (lf 2072701) (lf 9298023808194401697948) (lf 9298023808194401697948))) (node (node (lf 7379382255801213173892) (lf 8781650092566125265038) (lf 13087703092) (lf 7379382255801213173892)) (node (lf 1286289) (lf 9298154428528259072156) (lf 1286289) (lf 1286289)) (node (lf 12953460909) (lf 1958095) (lf 12953460909) (lf 12953460909)) (node (lf 1581121) (lf 3375385) (lf 1581121) (lf 1581121))) (node (node (lf 117108257235091) (lf 14430134419) (lf 14362894422) (lf 117108257235091)) (node (lf 56628003282983) (lf 1827033) (lf 56628003282983) (lf 56628003282983)) (node (lf 1098977826827436180) (lf 1859795) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 13758931077) (lf 3375425) (lf 13758931077) (lf 13758931077)))) (node (node (node (lf 872488965) (lf 12101532526851584983048) (lf 3416479) (lf 872488965)) (node (lf 118209782145171) (lf 136903762043093) (lf 118209782145171) (lf 118209782145171)) (node (lf 1532077) (lf 16712016103) (lf 1532077) (lf 1532077)) (node (lf 68723570810909) (lf 2039929) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 22541666164743) (lf 14832771277) (lf 15435874339) (lf 22541666164743)) (node (lf 837756402579759250) (lf 1810525) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11745419407) (lf 2072813) (lf 11745419407) (lf 11745419407)) (node (lf 1564735) (lf 1139548161054703804) (lf 1564735) (lf 1564735))) (node (node (lf 10134659219) (lf 14027448521) (lf 138550545711156) (lf 10134659219)) (node (lf 1581201) (lf 14967038159) (lf 1581201) (lf 1581201)) (node (lf 12953460881) (lf 130857723298000) (lf 12953460881) (lf 12953460881)) (node (lf 1614019) (lf 3391773) (lf 1614019) (lf 1614019))) (node (node (lf 99516071190661) (lf 9003002018649834406084) (lf 16913031292) (lf 99516071190661)) (node (lf 127005338443943) (lf 1099008067021586628) (lf 127005338443943) (lf 127005338443943)) (node (lf 1396149973036613654) (lf 16980582645) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 56630687899719) (lf 3522881) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 11074117765) (lf 7969930299079227113608) (lf 136349106503696) (lf 11074117765)) (node (lf 6715326495144419672198) (lf 14564384921) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1417261) (lf 1908937) (lf 1417261) (lf 1417261)) (node (lf 139100906021045) (lf 136905574121688) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 40134926082057) (lf 13758931085) (lf 105564391079976) (lf 40134926082057)) (node (lf 10537361557) (lf 14832853149) (lf 10537361557) (lf 10537361557)) (node (lf 35737416605737) (lf 16980484269) (lf 35737416605737) (lf 35737416605737)) (node (lf 106115691372719) (lf 16779165918) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 14161207443) (lf 1712333) (lf 126456051843126) (lf 14161207443)) (node (lf 11611218085) (lf 1826975) (lf 11611218085) (lf 11611218085)) (node (lf 12550856883) (lf 129757943038128) (lf 12550856883) (lf 12550856883)) (node (lf 1613893) (lf 3309867) (lf 1613893) (lf 1613893))) (node (node (lf 117110136283269) (lf 9003002017000365523092) (lf 117661971955796) (lf 117110136283269)) (node (lf 127005875298439) (lf 1099008066618687652) (lf 127005875298439) (lf 127005875298439)) (node (lf 100617260679318) (lf 2072821) (lf 100617260679318) (lf 100617260679318)) (node (lf 127008023060679) (lf 3293515) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 13221798021) (lf 8560262142083443753096) (lf 98966515908636) (lf 13221798021)) (node (lf 153933305790484) (lf 14564368537) (lf 153933305790484) (lf 153933305790484)) (node (lf 12684992677) (lf 16712016073) (lf 12684992677) (lf 12684992677)) (node (lf 139101174472877) (lf 16980598971) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 92919001325701) (lf 16040730831) (lf 136350717116456) (lf 92919001325701)) (node (lf 1302681) (lf 16980353229) (lf 1302681) (lf 1302681)) (node (lf 12953460911) (lf 15906480301) (lf 12953460911) (lf 12953460911)) (node (lf 12819325087) (lf 8389599297) (lf 12819325087) (lf 12819325087))) (node (node (lf 46731190542357) (lf 14430150867) (lf 126456722931776) (lf 46731190542357)) (node (lf 11611185285) (lf 14967038159) (lf 11611185285) (lf 11611185285)) (node (lf 1387141674136010772) (lf 2007219) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 117111478853765) (lf 3408183) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 47830836387863) (lf 119311441649815) (lf 136353804124246) (lf 47830836387863)) (node (lf 10920940888539839889416) (lf 1071984270166999206) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12819341499) (lf 2007221) (lf 12819341499) (lf 12819341499)) (node (lf 118211393151111) (lf 3359063) (lf 118211393151111) (lf 118211393151111))))))
set_option maxRecDepth 65536 in
private def p2612830 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5860b0835f02d5 0x4520b5c15102e9 0x9f20dac1b50376 0x2841e383c507fe) (w 0xed41ac83b284fb 0xece16f828086bf 0xf1c1dac41107b9 0xf1e207840c878b)) (q (w 0xbce179835b05f1 0xeda17cc36905fd 0xcbc1d643dd86c6 0x2dc02880ae87ff) (w 0x9e41ae827080a3 0xb3c0f88286815f 0x1dc0ef8274816f 0x9e602e815c84e3))) (q (q (w 0xec21e7c40f079d 0x30c231440d8736 0x123605f84268823 0xbba247c40f07f1) (w 0xe6c1d74491863a 0x12560fc82868927 0x125e1ba836f089d 0xfda24cc32f06bd)) (q (w 0x42c11083d70802 0xfde1cf81148443 0xb0e161837904e5 0x3224dc40f07b1) (w 0x100c1ed446d88da 0x5e21fdc3fb07b7 0x6f408a449d81d6 0x12561658494893f)))) (q (q (q (w 0x5da250c2d3050d 0xafc175436b86d6 0xf5e1eb810a8947 0x9d2212c4250019) (w 0xdc41cb44a583ba 0xf4420483ea872f 0x12a60ee82f4894f 0xfca1d2c3a506d9)) (q (w 0xe6c1db43f38812 0x6960d281148957 0x6921e8c40907a1 0x3740b14197832e) (w 0x10260ab8114834b 0x8b2256c36f0725 0xd541a8823d0672 0x4741a7435183a2))) (q (q (w 0xdc41c944af86aa 0x12ce1d181148963 0xe4a20fc05f083d 0xdc4177437586ea) (w 0x4b409481cc896b 0xe9613283a4896f 0x4520b1c15102c5 0x3740b144b981de)) (q (w 0x83e01b820e8977 0x4520c8c1910229 0xbc225ec1a3032a 0x103c1e444bf865e) (w 0x47c0b243d987b2 0xfd620383f4823f 0xf2220fc061083d 0xfe413544c1891e))))) (q (q (q (q (w 0x101c1e943c38786 0xfe619584b287a7 0xee2203c4c1013d 0x75c10544b38736) (w 0x13060f482f48417 0xf6e1e683db02b9 0x87a261c1e9015d 0x77413744c583ba)) (q (w 0x132612f8282898f 0x59a0c8c1990321 0x43c0d644cb81c2 0x97c13a41a7834e) (w 0x133601b8100835b 0xdc4267c3150725 0x134e158826a89a3 0x88226ac2950729))) (q (q (w 0xe52056c0ab015a 0xe4a110c373053a 0xbb4180430f861e 0x994165828086e7) (w 0x1366047846c89af 0x136e0dc82d10775 0xa1614482e70509 0xb9e01b80310825)) (q (w 0x5da209c2d70775 0x11b226ec02b005a 0x5940b1804f0036 0x96410f44df82a2) (w 0x138e1b8839489c3 0x138a272c2ed05fd 0xdc418742a7854e 0x96418b8354861f)))) (q (q (q (w 0x139e0dc817289c7 0x5aa264c28b0991 0xa407c44e9809e 0xeba0b8c12d02e2) (w 0x1cc13a44eb865e 0xd6c1b4816689db 0xe0412f84ec86b7 0x13b608e82f686d3)) (q (w 0x127a265c37f0995 0x4c40b941c18382 0x47e08f81668263 0xdb224fc2d10505) (w 0x1bc26544ef8302 0xfbe1f883ee89e3 0xee21f8c1b902d5 0x64c08a44f387f2))) (q (q (w 0x18c2694193833e 0x43408981aa89eb 0x6ae17682fc8227 0xfe226ac37109a9) (w 0x13de1de83bb0692 0xeea27cc36105ed 0x13ee1fc8115037e 0x812103c1d1040d)) (q (w 0x744101420583a2 0x9a60e982688407 0x2da0f5c1cf03d5 0xa441b440b78526) (w 0xcb6191832c86d3 0x1302254c37d0951 0x4441a844c186fa 0x61e080008223)))))) (q (q (q (q (q (w 0x5f2085c3d50215 0xf320bec40f07ca 0x102c08543518806 0x620080008217) (w 0x320e9c1d30019 0x74400641cf839e 0x7560ea800c83a3 0x32112c2250019)) (q (w 0x116c00643c18872 0xf56237800c879b 0x321f2c4670019 0x11a4006440188a6) (w 0x36223800c8807 0x8b2005c00b0459 0x241164005800a 0x8b618b84c48013))) (q (q (w 0x2c236440b84b2 0x103e24480050012 0xc5c12c81e1043d 0xcc412b834e8873) (w 0x114e0e08174888f 0xb5422dc25105d5 0x11a624d815c88cf 0xd7c1d8811d07ed)) (q (w 0x11be1cd83ba87ef 0x103a262c2d9081d 0xf3216dc2e105b6 0xb8600280090016) (w 0x11b2138c38104e1 0x1362046c08d0122 0x5440b24091812a 0x7340cc84f689b3)))) (q (q (q (w 0x67426c44fd8372 0xd041aa44ff86f6 0xdec0ce81628a03 0xec61b283b08a07) (w 0x28a282c3410779 0x11841704507806e 0x11861a384aa85c3 0xf5a284c00b03a1)) (q (w 0xbfa09ac135026e 0x13da09bc34501ea 0xf5e0dc84fd028e 0x2c002800907c9) (w 0x24414143e588fa 0x142e0da84f689fb 0x51c09f81b509e5 0x3fe07480fe89e7))) (q (q (w 0x13da1cfc39f075d 0xf140b7450d838a 0x129c0e443c58142 0x1f41e244a78202) (w 0x4fc08a43c58362 0xcac1db413f828e 0x7e4284432b864e 0x1ac0e8450983e2)) (q (w 0x87400a82148a1f 0x8760358274802b 0x14460fc8095050d 0xee2289c26703a5) (w 0x90410345158692 0xffe1bb83fe8a2f 0xd04279439d873a 0x1466198835689e7))))) (q (q (q (q (w 0xd7a28dc08b0505 0xec0e9451d867a 0x133e1b784ce8a3f 0x148619980dd05e1) (w 0x4c2291c2ed05e1 0x77405741318266 0x149e01480fa8a4b 0x692294c25f04dd)) (q (w 0xa6c26341998332 0x131e12c8356834b 0x14ae137801d04e5 0xef2296c3fb02b9) (w 0xa4c175452f8692 0x7cc17e453184b2 0xd041db41f38696 0x14d61cd83fe8a67))) (q (q (w 0xd1c29bc2d50779 0x13ae1bb84ea8a73 0x38a0aec06302b9 0xb941de453b8246) (w 0x67c1d7453d868e 0xcf619e83770736 0x9d21c8c3150721 0x87a119c2730466)) (q (w 0xae405743af84aa 0x11961c684648a7f 0x1506140802b0505 0x11920ffc1ff050d) (w 0x1292232c45109aa 0x93c10f44a586fa 0x94c0ec82168a87 0x94e1c38450842f)))) (q (q (q (w 0x22228c0730a49 0xbaa24ac0b7092a 0x98c139452585a2 0xe7e197839e8a8b) (w 0x7fa2a3c12b06a5 0x10421c41ff8112 0x7e410b84948873 0x12920fcc03b0112)) (q (w 0xe6c275421784c6 0xb341d082ac892b 0x15262a081d0855b 0xeb22a5c1dd0429) (w 0x15022a6c26f06c6 0xc6c1cb454f84ca 0x94c232846a872f 0xc7e18f84ac84a7))) (q (q (w 0x7c412783170a95 0x12b6102828088cb 0x14a2228c2a108a1 0x994141452983ba) (w 0x154615c826e8a97 0xf722a9c39b09b5 0x14ec17745558682 0x14ee1ae836705ea)) (q (w 0x9ba033c067042d 0x59a10bc2bb06f2 0x59a2abc0730702 0x11822acc15106fe) (w 0x804289446185aa 0x81a289c2870506 0x85410f8243004a 0x14a61be85288487))))))) (q (q (q (q (q (q (w 0xb440458297050d 0x15761df84308ab7 0x2622afc0d90a05 0x139202ac0f100aa) (w 0xe0c217409981ea 0x15861a084e289cb 0x10a2249c3350925 0xa342524429870e)) (q (w 0x8d40f5456384be 0xc241c4842e846b 0xa640fc43098726 0x36e06d810883f3) (w 0xc241c283710861 0x9aa14cc3850862 0x7c0f5430987f6 0xcd412b8356803f))) (q (q (w 0x10be1a084e487f7 0x134421882d1076e 0x10cc1cd8299085a 0x10cc268855c8867) (w 0x10c40dc84288867 0x10bc1de442989a2 0x10c414c842d05a2 0x10cc215842909a2)) (q (w 0x10a614685288533 0x102a033c2a100cd 0xdf40d2440b8536 0xe7e1bb839e834b) (w 0x1192215c2a50871 0x5241ab428d851a 0x10be1c48482885b 0x1dc2874431870a)))) (q (q (q (w 0xe141c384548867 0x11641c6847e8873 0x85a232c43908ab 0x7dc26b44e58516) (w 0x28603f80a08a1f 0x2056c2990159 0xa6408540018532 0x4d614c81348217)) (q (w 0xa6620e829108fd 0xa6414782a30831 0xa8e17c81768533 0x14a6133808f0505) (w 0xa1a2aec32f06ad 0xbca143c513040a 0x3ac204451381be 0x572075c17908a6))) (q (q (w 0x7c178415d8312 0xca4192822905de 0x102618382fe8453 0x1596074807d02dd) (w 0x12d4109829d0451 0xdc418a834f0732 0x84e1948325064e 0x8a60b9852702e9)) (q (w 0x14aa192c25f09c9 0xc9e15d837904be 0xcaa194c36b0505 0x70c209432b85a2) (w 0xcac1c2847c86d7 0xe6601682048657 0x1222209c06108d1 0x1012109c2130656))))) (q (q (q (q (w 0x409a410b8216 0x1d603a84c28003 0xd0416b81c30779 0xb5e18b855c826b) (w 0x14004800b0019 0xcae12c8214801b 0x14d422744058622 0xc0607b830088d3)) (q (w 0x5d40d981b70229 0x5440bb41758426 0x12261a081aa88fb 0x84c0e044c3860e) (w 0xbb41a084088383 0x13960dc83ba8813 0xad415f84610019 0xbba006c21308d2))) (q (q (w 0x6d2234c2ed060e 0x84c08a41b58426 0x12f610984bc822b 0x64a0c8c2130321) (w 0x84c0cb41938426 0x13ee10984fa832f 0x12229c21308a5 0x84c1fb40058426)) (q (w 0x26109800887ef 0x142a005c2130015 0x84c09f450b8426 0x13ce10984f2827f) (w 0x7e2284c2130a11 0x84c25c41f98426 0x3ae10980ea8973 0x100a109c00b07a9)))) (q (q (q (w 0xf56002800b0012 0xbca293c34909c5 0x70427b455d8666 0x1400583c089ef) (w 0x14be0e2852e8783 0x6140b980bb00a9 0x156075811502ae 0x2ee00280090425)) (q (w 0x714075c1bf0229 0x6fe1c4843c830b 0x4520b1c0d902c5 0x58a0e2c13d028a) (w 0x50c02a416386fe 0x1560dc81cd0276 0xf02006c00d089d 0x6cc08a413b8012))) (q (q (w 0x17c20e4143836e 0xd1417f41b38846 0xd1625783f88427 0x5821e0c40709a5) (w 0x8d2203c06d097a 0x8d617a82f1003a 0xbca227c50d09f5 0x103a25ec33103b2)) (q (w 0x74227dc2cd05aa 0x42c19644dd89ba 0xd1c19983528217 0x14361ed809e865b) (w 0x32421145678316 0x108a2b5c2b10ad3 0x9541ab43c18782 0x15be0d781c88adb)))))) (q (q (q (q (q (w 0x15c615a82bf081d 0x5722b9c2130229 0x1520aec3c90936 0x1fc04f40558736) (w 0xcf619e81b4813f 0xe6c1dc824508dd 0x33e06782e6848b 0x11b209dc2b50275)) (q (w 0x38417a42e78076 0xe7c09f449b83c2 0xe7e1bb84be827f 0xcf40c9834d0965) (w 0x57e1ec815e869b 0x3740a1813f0399 0x84a09fc503033a 0xb9a1ecc1150972))) (q (q (w 0x11842b842e78082 0x4dc08a44b38a6a 0x12fe18385228973 0xb1619d82c50759) (w 0x15ba04fc3db013d 0xa4c28743ef87de 0x13c60a884f08a07 0x12f2193c28b064d)) (q (w 0xdfc24d44bd862e 0x7ce18881f28937 0x28a162c3770589 0x90c1a7450f8066) (w 0x12ce26784b2869f 0x12ca267c0cb082d 0x4441ec44b3870a 0x98c16143d9838a)))) (q (q (q (w 0xd3420642c380d2 0x130400d80ae869b 0xc2c254401b83d2 0x4ac08a430b85da) (w 0x2400581ce8257 0x912206c1e903c6 0x9041014245867a 0x105c01984748483)) (q (w 0x74c03c82768067 0x103400580050012 0x28a13bc3790676 0x57e0c4805d02be) (w 0x28219dc2cd0a65 0xb94297433d806e 0x148e027807885cb 0xde420682770a99))) (q (q (w 0x240e942778576 0xb0c03a8363058a 0xaec2068277042e 0x70625781c0842f) (w 0x3ae29e82e501d5 0x74a0a0c1410229 0x7bc1074277800a 0xb0e038853a841f)) (q (w 0x9610f80250429 0xb1616882930501 0x4dc17e81110229 0xee41b083a10746) (w 0xc1c0dc834109e6 0x97c1458280826f 0x6ae1a181aa85cb 0x9ba1a1c40d04dd))))) (q (q (q (q (w 0x13d2161c0af0586 0xe721bcc0630a5a 0xb40bd439d856a 0xcdc0cf835e89eb) (w 0xcde1ed809c833f 0xa021afc2cd09c9 0xd3423d44e583e2 0x154c23b452d8706)) (q (w 0xb3c10b44778966 0x97c145832709fa 0x14a42a444fd88fe 0xc9c10b82cf05ca) (w 0x14b210bc25f0516 0x88427e82bb06ee 0x4fc23b839d042e 0xba428e413f8966))) (q (q (w 0x72c24e8192842f 0x1562a980548327 0x61c0c9807b0a19 0x17c2af844900aa) (w 0x154c20c80c90842 0x28a02ac13f0966 0x674224841f07b6 0x17e25981870342)) (q (w 0x12dc0b982e90761 0xba41fb4187836e 0x50a0c3c187039a 0x33c02f8187042e) (w 0x15420c843b063e 0x4fc259836f072a 0x18427f844880bf 0xd32067c4b300b6)))) (q (q (q (w 0x9ac23d82af06ee 0xf2424784b30706 0x96c0a782d6830f 0xc420a803708e2) (w 0x17c23f81870146 0x15421d8419019e 0x1392018c13f0966 0x74a02ac2cf0526)) (q (w 0x1542888529002a 0xb3c149824d03e2 0xc62a9803080ab 0xf540e785090809) (w 0xa4c004800b000a 0xc6066803080bf 0x33e14083670605 0x4fe1a581fd05f9))) (q (q (w 0x53e04a808f039d 0x10220c3c18f04f1 0x1542016c4c3005a 0xe1422e4193881a) (w 0x6861028288833b 0x13220e5c23d0409 0x21c25041cd85a2 0xa2c1374087852e)) (q (w 0x46608c84ec842f 0xbf2126c2cb0a81 0xd841d083a307b2 0x96e29983410626) (w 0x9d213cc4b30915 0xa4273427580e2 0xde216bc15107e2 0x7f40d542e9831e)))))))) (q (q (q (q (q (q (q (w 0x12940ee853a8357 0x5d40ab81148627 0x3fe01b80fe82af 0x87218fc1fd0765) (w 0x152a10ec2630702 0x7dc20243278596 0x77e0ef8274869b 0x1213ac3390ad9)) (q (w 0x158a0f8c50903e2 0x78c29f436f809e 0x4ce099811486f3 0xe421cac00300f1) (w 0x4940994391892e 0x4ce0bf835706aa 0xe141d8c4d10899 0xc5c12a851887b3))) (q (q (w 0xf64168844887b7 0xec41c1844a87b3 0x6e41c3844287e3 0xfc41a083d9077a) (w 0xcc423443d98762 0x153c10243f1881a 0x24c144420589ae 0x130c016820287ef)) (q (w 0xece1ee83b2880b 0x147a11fc23f047a 0xb7c25540418082 0xc1c0d54415868e) (w 0xe5600383948357 0x6600c823703d5 0xd541db83a30389 0x5fc08d812a838b)))) (q (q (q (w 0x4ae0fd83008237 0x5960a8817f02c9 0x14c0b2805702d5 0x13a426c405386fe) (w 0x14c1b681810306 0x14e1bf815105da 0xbb407a85210229 0x5da02bc05306fe)) (q (w 0x13e02b8151009e 0x374178812502d1 0x13c2b980f586fe 0x544176805300ae) (w 0x45413484ee809f 0x8d4199822b02d2 0x38424d82f10406 0x3dc0e8837f0006))) (q (q (w 0xbb417f82fd0132 0x14e1a0804f02a2 0x7411a812b039d 0xbb406e80f505ea) (w 0x15e027837f02a2 0x73a04cc37f0a41 0x38407ac2f50982 0xbfc17e80f703a2)) (q (w 0x14c027837f05da 0xd0417e40538682 0x13c07a80e103a2 0xc0207ac37f05da) (w 0xe9425c40f78402 0x38417a81e7000a 0xdfc0a8805703a2 0xbb407b80f5009e))))) (q (q (q (q (w 0xc1c029848903fa 0x50c0c884ba809f 0x47c229405386fe 0x12cc23f405782a2) (w 0xacc15c840e81eb 0x47e1d0835e81ef 0xd32092c2650499 0xb7c11f412b8526)) (q (w 0x14e0db805282cb 0x4ca0bfc305041d 0xb7c1d941338236 0x3fe18280fe8307) (w 0x131a0c8c37d0585 0x74426141b78666 0x7ee1d0833a83d7 0x1402100c331069d))) (q (q (w 0x4a417f420f89e6 0x91a094c36107f2 0x76402f423584a2 0xbec09581ab0a06) (w 0x1c04781a080bf 0x4ae0ce8462800f 0x15120cec2d10a81 0xb3c22d406980d2)) (q (w 0x98415981a48343 0x13441c2848a834b 0x44e08984b6846f 0x8fe1d082dd0775) (w 0x544037806509b9 0x214133849e80df 0xe3c1d84247852e 0x7960f280ae849b)))) (q (q (q (w 0x5fa098c1310451 0x5240a0417f83ae 0x5261ac83b68283 0xd9c29d80130951) (w 0x996199842c8453 0x32134c37d097d 0x36126844d077e 0x36a00cc019024d)) (q (w 0xf6422240db8086 0x46c1a9400d801a 0xb541a38251077a 0x13ac15a82bf07ca) (w 0x49e1cd83ff065e 0xb428284e30481 0x11ec1a084f30986 0x964188820e8483))) (q (q (w 0x9360dc8438841f 0x90612683830481 0x11741df81270901 0xb541f241278482) (w 0xc1c04c4241859a 0xd7402b424d85da 0xb0e16f84c480af 0x792027c04f0019)) (q (w 0x8dc24041e58572 0x7d60fa821485bb 0x36e0a5832101b5 0x55a0a5c2d109ed) (w 0x50c0b581790226 0xc440fb80148227 0xef41b28130802b 0x4c60dc82d109b6)))))) (q (q (q (q (q (w 0x964149801501b6 0xe141c1847a802b 0x50e0a3827481b7 0x96410c820f040d) (w 0x76c00180130446 0x5600a8317097a 0x6e408f85390009 0xe141f24015802a)) (q (w 0x55e0dc811f0a72 0x86011802102f1 0x23c0a781d10429 0x73c10a414f812a) (w 0xc9c0f880090016 0xc5c1498055029e 0x15600a815704b2 0x3240a1814f0225))) (q (q (w 0xa4c12c80310642 0x9d418881308287 0xc40648113028e 0x23c11241138286) (w 0x11ea089c113012a 0x32098c20f070a 0xe0c098414387ae 0x5600a80550226)) (q (w 0xb44282838308e5 0x541c284710372 0xb0415b8004802b 0x554035816880ab) (w 0x4c61a585368227 0xb1a0a7c00904ed 0x8ac11182eb018a 0x12cc269823682af)))) (q (q (q (w 0x6fe18781be82f3 0x3208ec11d0a25 0x7a40d6419b8336 0x76e199850a835b) (w 0x6e428283830879 0x10ec1688387086a 0x7de268843f070a 0x64615081dd0321)) (q (w 0x6fe26a81bf0875 0x4ea103c2570945 0x4ee20a8535057e 0x7de1df81f7086d) (w 0x1104259813b0875 0x4ee0df843f03ee 0x6fe1a485470771 0x320fbc2e3089d))) (q (q (w 0xb64102406d80da 0x55400642058456 0x83e1ac84f882ab 0x79210cc37d07e1) (w 0x32038c29f00e2 0x35400641a38346 0x59e0b3800c81ab 0x320b5c16b0019)) (q (w 0x5a4006407380e6 0x5860b0800c82d3 0x3203cc15b00f1 0x19400641e586fe) (w 0x1ae035800c80cb 0x3203bc0770019 0xe04006422b86f6 0x5460a8800c84eb))))) (q (q (q (q (w 0x320a9c1530019 0x3640064195832a 0x37606e800c81b3 0x38a070c0e10019) (w 0x56c0d340e382b6 0x9de1b4800c834f 0x320cbc1970019 0x132c00642df89be)) (q (w 0xbc61ad800c85c7 0x32138c2710019 0x155c00642ff88a2 0xc860ad853a8603) (w 0x32193c5590019 0xdd4006433b8866 0xd36278800c8697 0x321a7c47d0019))) (q (q (w 0x101c006416382c6 0xd7624d800c86b7 0x321afc15b0a45 0xb5c006421d843a) (w 0x14e029800c85af 0xe5204cc0990019 0x56c114436982b6 0x1be037800c8453)) (q (w 0x3202bc0570019 0x56c18941138226 0x936126800c8627 0x642006c1990019) (w 0x49c23f415b82b6 0x54c0ca81688323 0x2c615580b0832b 0xa2c12f837d0685)))) (q (q (q (w 0xaae28384748333 0xacc005836f016d 0xb1205bc4290572 0xa34004800503a2) (w 0x10a415982b9016e 0xb641db40b784be 0x12cc11b428d8742 0x50402a80d0846f)) (q (w 0xce412b835305d6 0xc0c13f81fd05c2 0xef40b8810f06c2 0x7ec12d814b0a66) (w 0xf3404982d10682 0x15a02ac08f012a 0xbba02bc51b0116 0x24e0ec8331062e))) (q (q (w 0x11fa0a0c2a708fd 0x49c0a0417189a2 0x104150822c84b7 0xc5c0ad422d80ce) (w 0x8bc127814e82b7 0x8b4033826104ff 0x8f40a7415b82b6 0xc74248821b0462)) (q (w 0xd9c15081dd06fa 0x8b4033804104c2 0x9fc17f404182b6 0x19c130822d0082) (w 0x85401d81d08083 0x77c18b8259043e 0xdf403382a10082 0x774195404183ba))))))) (q (q (q (q (q (q (w 0x2c0e84067862e 0xbb418581f30026 0x56e12c81c48027 0x56c022804d06a9) (w 0x96412185170082 0xae400981dd062e 0x4e033840b034a 0x10c00882290949)) (q (w 0xc5c205801303ba 0xf42054013816e 0x4c00183690626 0x1e2001c3170082) (w 0x2bc1b382630036 0x7741be800304de 0x22001c3170082 0x74c049803d0a86))) (q (q (w 0x1a41b382610642 0x7741be826f00ea 0x7d2009c003062e 0x4a00dc009049e) (w 0xcaa001c003057a 0xc10e831703a2 0x954012401383ba 0xd9c138401b8036)) (q (w 0x6c009402586ba 0xc5c001802503ba 0x9840a74003834a 0x204286401384c6) (w 0x9601584f48037 0x59a001c29b0005 0x1024241402b80d6 0x5a201ec0e501d2)))) (q (q (q (w 0x184287404381ba 0x7c41a38182808b 0x103c18783d4809b 0x1a61c6817080cf) (w 0x67c16881b508dd 0x135403482450ae2 0x4ea034c38700d2 0x36409d406b82c6)) (q (w 0x1e6084813a80eb 0x196032815502cd 0x206042808908d9 0x11e2042c3970275) (w 0xe409d40898006 0x2be0c980668073 0x4ea06cc31b0275 0xc3c23d4105820a))) (q (q (w 0x4260b6838b08ca 0x4220a7c3830805 0x9d40894109871a 0x56e16882408227) (w 0x320b1c2230431 0x6ec28a400d83ca 0x1e133800682cf 0x2ba085c3230215)) (q (w 0x51409d40af86fa 0x35606a813a828b 0x4ea0b4c3190275 0x53409d4171861a) (w 0x4f609e813a829b 0x4ea01fc03f0275 0x3bc09d40ed81da 0x3ce079813a81df))))) (q (q (q (q (w 0x4ea06bc0d70275 0x40c09d40f181e2 0x41e083813a8207 0x3ea07cc0fd01f1) (w 0x3f407140fb81fa 0x3f6029816a81c7 0xc5409dc14f08d9 0x7ac0a7416b860e)) (q (w 0x79403a82f4829f 0xfdc1c384008307 0x10940e981d105a6 0x67e26184028327) (w 0x5ac0c984b108d9 0xa0414b80968327 0x9ec0a5815b050a 0x6961c1846c82b7))) (q (q (w 0x744261834b0275 0x48c071413b82d6 0x6941b884b505ea 0x5ac09d81d5039e) (w 0x1572091c1d1033e 0x7440e7815b01ae 0x2e40b5822503a6 0x3e205cc1230326)) (q (w 0x5a40c14123825a 0x53c268846c8277 0xc0c07c8170829f 0x14cc1a0836105fa) (w 0xa24108828281f3 0x23417981d905b6 0x4520adc2f303c2 0xbca0b5c145027a)))) (q (q (q (w 0x85a0c1c33103c6 0x89c0b1419384be 0x105c0a6835682c7 0x67e218847e829b) (w 0xae40f1837d0326 0x38a0b1c163053a 0xbdc11c8121002e 0x9da00bc2570662)) (q (w 0x14ac1af40e383d2 0x76418b83ae8243 0x36606c83928327 0xc9a0d2c14500f1) (w 0x5c408341c580ea 0x8bc0df410781e6 0xcd424983ad032e 0x1e20dfc22b0736))) (q (q (w 0x3b4011811501aa 0xd1c0b283548047 0x5c4077821281db 0x2400580b881df) (w 0x14d415f82b5000a 0x12cc09380b9882a 0xe7c1fd801e824f 0x6041b0816b05de)) (q (w 0xddc197849907fe 0x1bc02b401f82d2 0x33c097804a80af 0xa5c06581ff010e) (w 0x12e16781fd046a 0xc9415d81a10819 0xd5a037c28b073a 0x21e0b48333028a)))))) (q (q (q (q (q (w 0x49c1df83830909 0x33c1c1845e819f 0x4be1288156819f 0x55e168819d0959) (w 0x91c21581f9029d 0x12400b808682cb 0x9bc11c807306ce 0xdf420683790662)) (q (w 0x31412b80710196 0x111c05d4049853e 0xd12038c3070356 0x1c4101823d025a) (w 0xc1c01684c30812 0xd041de853303f6 0x1c61df80cf024e 0x1c416882d50809))) (q (q (w 0xb4416e4071819e 0x15842578129076e 0xefc03882590622 0x1c609380cf0682) (w 0xb8405dc307088d 0x33c038834103f6 0x9c02a80f8824f 0xc0c11a8289025a)) (q (w 0xd8409381fd0096 0xb4429983dd077a 0x33c1c783410256 0x12bc094402780e2) (w 0xc1c025c3410a02 0x46008804680ab 0xcfc06f81e7041d 0x2c004814e808f)))) (q (q (q (w 0xe0c22b4005800a 0x9441964009870e 0x1c602e850c8017 0x1012011c0230205) (w 0x24282813105a2 0xc0c0148284819f 0xd841a083dd01f2 0xd4a014c2d10a66)) (q (w 0x7f400282570672 0x6ec0a384390052 0x7ec01380cf036a 0xa12004c0090682) (w 0x11c0a78095004a 0x1c1b183650296 0x14e400282d109b6 0x36c003c11f0372))) (q (q (w 0x5a012c0270012 0xd841ac82b903c6 0x941a080ba802f 0x6e408f8539000a) (w 0x9a2004c0270012 0xc5c0db40258666 0xb4428581470053 0x5421c80270012)) (q (w 0x2601380090412 0xe400ac03f029d 0x3c404a834e804f 0x8c00a80788073) (w 0x1b41ad8195027a 0x1d40f2806502d2 0x8e1038004802b 0x1201fc257010d))))) (q (q (q (q (w 0x1e629c806d847e 0x156a067c0d50349 0x1202bc2d100ae 0xa4c16082b7009a) (w 0xca2026c2d10a62 0x41a06ac2970116 0x20c0de802702d6 0x3cc17c82a302e6)) (q (w 0x12013c34102e2 0xd84025813f04ae 0x20e0fd82d10a66 0x10540df828d0009) (w 0x35616880d481b7 0xd8c1d0831f0009 0x7940d1804281bf 0x3e60a983a48087))) (q (q (w 0x48a02bc29700ad 0x8a016c409005a 0x8e1688461073a 0x14e41dd83a10009) (w 0xd240cb410785a2 0x1206dc49501b6 0x2ee1a081fb0176 0xe8c0b5816901d9)) (q (w 0x97c0ab8347076e 0x20a076c28b016e 0x3b6076811f82e2 0x8ca091c37d0359) (w 0x9d412f829100e6 0x3661b880d8824f 0xccc06b801905e5 0x37c2994019828a)))) (q (q (q (w 0x119c292815704ae 0x97c15782d101bf 0x135423c828b016e 0x122c0c584128253) (w 0x105c02283c90a6a 0x10740268475018e 0x31426a82af0252 0x11e40ae82aa8253)) (q (w 0x107402e828b0526 0x4b626a81290846 0x81c1ce81a10009 0x97c05b80de827b) (w 0x4f424582b108f2 0x4a41688423025a 0x11e206fc2af09aa 0x4f424582b101da))) (q (q (w 0x135409482d10846 0x122a096c0df055e 0xa4c23c82b1003e 0x108c06f812d0516) (w 0x37e15784d50252 0x812090c12104e5 0x96412b800503f6 0xa5c002c52508ce)) (q (w 0x116206fc2af01be 0x662018c0690062 0xa1a034c2cb059e 0x14ac139812106d2) (w 0x15ac23c412184be 0x2de018848b016e 0x1a4145837d0241 0xac423c828b0342))))))))) (q (q (q (q (q (q (q (w 0xc424582af0846 0x32406f8463016e 0x1a626a80df08c6 0xa9c06f8463019a) (w 0xb0c0ed406980d2 0x2de18b83db06ae 0x37e0c7805d066d 0xc2423c412180fa)) (q (w 0x1740c382d101da 0x118c018848b00d2 0x4a62318569083a 0x109c06481210845) (w 0xc4245841d0186 0x4a401b845908c6 0x4dc00340c9883a 0x1e23a80c908c6))) (q (q (w 0x3261e183c90555 0x11640a58147016d 0x96402f84830716 0x532003c463000e) (w 0x15c41e48251008a 0x1bc23c801f0826 0x5a423a841d065e 0x2de16880ec803f)) (q (w 0x52c241838b08b1 0x69c05b8019023e 0x6240e38169003e 0x12003c0070846) (w 0x105a002c28b057a 0xf0c1e48045018e 0x1a4002847900c2 0x1e0038475083a)))) (q (q (q (w 0x37a00cc0c908f1 0x1bc24581cd00f6 0x1a4211805d0032 0x107423a8007006e) (w 0x11e40308018803f 0x1a4003801f000a 0xe2c2414005883a 0x66002805f000f)) (q (w 0xa40a781e10239 0x11640a585110a52 0x1414983170032 0xa5c011400585a2) (w 0x22c0e64019800a 0x4bc1cc401f800a 0x7c168855b01aa 0xa5c00384590032))) (q (q (w 0xc1c0414019800a 0x59400240198032 0x103a002c4d50032 0x11fa00cc0af02c6) (w 0x8e002801f84f2 0x1423f807f0acd 0x1160c780708053 0x1044213807f0ad2)) (q (w 0x118c018848b083a 0x112018c00508fe 0xfc03c404580fe 0x116416484f70386) (w 0x11fc211805d0036 0x8c0c5841d000a 0xa4213403f8062 0x108c02e803f0053))))) (q (q (q (q (w 0xfe0188023083a 0x9241054069817a 0x21c19980d705e6 0xdca038c1ef02d2) (w 0x3cc1a081fb0222 0x514038848302e2 0xfd41c6845909ee 0x107423a80a10796)) (q (w 0xca038c00508fe 0x1a42138071018e 0xfe164841d007e 0xccc241817f041d) (w 0x13dc09a836b07ea 0x28c06984590796 0x108c02e815f0036 0x8c0c5800508fe))) (q (q (w 0xfc01b82c90062 0x1a605e841d08ea 0x34c241802508f1 0x1740af838902f2) (w 0x116427b848f006e 0xfc19e83c9071a 0x107421382c908ea 0x1423f803100d2)) (q (w 0x1a4014841c804b 0x103a014c0230062 0x14e41dd80170742 0x105c09c81c9035e) (w 0xa40308479018e 0xd441f680250846 0xfc0348427067a 0x1423a847f0592)))) (q (q (q (w 0xc4011818b083a 0xe2409a8482802f 0x11400d842708b2 0x1423f842300ba) (w 0xc4011818b083a 0x120a012c0bd0037 0x9f40f681ef0986 0x11fc012842700fe)) (q (w 0x5c20e800508ea 0x1140608426802f 0x8c002847f0846 0x31c20e80170066) (w 0x5e20e80170066 0x11fc05e809f084d 0x62c00d841d000a 0x22200dc0310046))) (q (q (w 0x5c20e801b00c2 0x115200dc0cd002f 0x9c2174023800a 0x1423f80170046) (w 0x9e1748478804b 0xa62118017053e 0xc627d82cd0091 0x4c156805104e5)) (q (w 0x13dc12b810f081e 0x2fc1be803105d6 0x9c2338023002e 0x11fc259848b0052) (w 0x5f2009c423000a 0x92c073810b015a 0xf441d5820d0202 0xfac0eb83c707e6)))))) (q (q (q (q (q (w 0x7241b0811907d2 0xedc0a481170016 0x14e41a384f7035e 0x3dc213823b05aa) (w 0x5c243846b017e 0x11fc0f781890046 0x4e423a8035060a 0x108c00d8463004a)) (q (w 0x4c07a848b055e 0x122c01380050906 0x133c211800501ea 0x154299400b802e) (w 0x2ec00582d504a2 0x2e00b80c50016 0x9b41dd83ef07f9 0xb1c03181d70552))) (q (q (w 0xc5c0c9847909c2 0xabc21181890006 0x2c152825905d6 0x118c09c80f5002e) (w 0x5c0028025019a 0x1642aa80fa8027 0x294053815902ee 0x2c4009803b05ce)) (q (w 0x13dc175810d021e 0x940118259054a 0x4e00b800b017e 0xc5c0ec80bb0401) (w 0x1400984fb05aa 0x2c12c8017054a 0x5c0628017099e 0x2e0a08418800b)))) (q (q (q (w 0x702002c4d10009 0x12009c539068e 0x5640ba40058012 0x4c0164017811e) (w 0x101418382510262 0xb5402585328027 0x3e200dc0bb04a2 0x103408a8023800a)) (q (w 0x9340d580ef0276 0x9600281e505da 0x24245828f0721 0x1dc0914027800a) (w 0x9e03780268053 0x13440138009003d 0x9e12d8418803f 0x5a400a80990351))) (q (q (w 0x2420e4015800a 0xc60048462805b 0x52019c0cd0059 0xe9c066830102a6) (w 0x1d41788161003e 0xa0a00ac00500e6 0x49c07182c30102 0x14005829904be)) (q (w 0x3a418284a68017 0x120c0c680350272 0x32c0098423082e 0x11d400f81b1018a) (w 0x9ec06684630082 0x54004800b091a 0x554015400b805a 0x5600280288027))))) (q (q (q (q (w 0x11b40e581330225 0xb0c083819d05ca 0x1d40b48183004a 0xa2c00a825f0006) (w 0x7e002800908fe 0x7a009c0050025 0x34c009401f871a 0x5bc1f083d301fe)) (q (w 0x25c0748539035e 0x6740ab807b011a 0x5b40f282fb039a 0x11d400f800b0136) (w 0xa2c00a825f0006 0xe002800908fe 0x9cc092833b09ad 0x120c18f80f70032))) (q (q (w 0x11fc12f828b0006 0xe34002800903ca 0x41408d80208007 0x53a005c0f10206) (w 0x73400a808f012a 0x5a400540138516 0x1164009847e8017 0x120c1c480090006)) (q (w 0x240018459009e 0x56a001c221000a 0x36c23f401386ce 0x5600282370916) (w 0x2640c280eb00d9 0x6600281e50126 0x79200fc00908f1 0x140a84021800a)))) (q (q (q (w 0xa600280dc804b 0xb7a015c00501c1 0x141714035800a 0xfe00281428077) (w 0xb5a020c0050699 0x140294045800a 0x12e002804e8093 0x32027c0050499)) (q (w 0x140cd400d800a 0x14e002807480a3 0x19202ac00501f9 0x140354059800a) (w 0x18600281c480bb 0xe2031c005019d 0x140214039800a 0x1600280568087))) (q (q (w 0xe2c24183070035 0xb200dc009054e 0xe2c00d841b061e 0xcc401180668037) (w 0x6ac07784bf022a 0x8424182ed009e 0x13541c5800900a6 0x135400480148047)) (q (w 0xa41998012802b 0x4e18b81f70032 0x2ac054802f0001 0x2cc04e81c9001e) (w 0xf3c1a883e7016a 0x15941ef83e3076a 0x4c213807d0362 0x108c0d982af031a))))))) (q (q (q (q (q (w 0x17c02685310906 0x121c00184790136 0x109a000c2d109aa 0xac4064400f878a) (w 0x2f400cc4230366 0x423a8037001e 0x540048479007a 0x94c00184d50046)) (q (w 0x452000c01b0136 0x964043816b0a4e 0x60008108801f 0xb44285804f000d) (w 0x426a800908c6 0xa5404240018212 0x242688458800f 0x1640a740018002))) (q (q (w 0x402980210082 0x401c802d002b 0xe140134007800e 0x107400580148037) (w 0x364000805d00a6 0x42003c0070036 0x21c031800f04ba 0xe40b4814b021e)) (q (w 0x1c04d800100c2 0x4025819e800f 0x1e06c8009000e 0x2e26a8003003d) (w 0x3e00480b90915 0xc5c12c826501a1 0x40a58005009a 0x105c06380188023)))) (q (q (q (w 0x1074005800f0272 0x1c0008009000a 0x16c02181b2802b 0x9aa00cc001004a) (w 0x123c1f681c90752 0x5415583c906a2 0x6420e8007001e 0x2400080050296)) (q (w 0x4c008400f8016 0x394048817a8023 0x41c1dd84cd008e 0xc141e581af07a6) (w 0x11d400a82ab001e 0x52c20e80190022 0x1c012800505a2 0x12c241800b038e))) (q (q (w 0x1626a80090002 0x402584310321 0xc2002c4d1000a 0x83a005c0050066) (w 0xfc0b382c30662 0x5cc003804b01f6 0xec00e802b0092 0x5c02a8095029e)) (q (w 0x240008025001a 0x1e00281910062 0xd402881b30781 0x109c02a804500fe) (w 0x1c11b800908c6 0x40018021003e 0x6005809b000a 0x1c13d80050255))))) (w 0xc06180008007 0x9a2 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2612830 : (runProg 5 (evenMask 217) (s2612830,get4 s2612830 0) p2612830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h59 h64 h80 h81 h92 h112 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612830 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1811,Z3756,(R (R u1 Z18 1) u5 5)⟩,⟨Z522,(R Z2217 u123 123),Z4131,Z522⟩,⟨(R Z1014 u28 28),(R Z2644 u123 123),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u85 Z1482 85),(R u121 Z2982 121),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u37 (R Z1888 u5 5) 37),Z3951,(R u65 Z116 65)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z2264,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1108 85),(R u120 Z2692 120),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1542,(R u127 (R u121 Z3143 121) 127),Z1542,Z1542⟩⟩,⟨⟨Z182,(R u101 Z1995 101),Z4032,Z182⟩,⟨(R u112 (R u80 Z812 80) 112),(R u112 Z2370 112),(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,⟨(R u120 Z1218 120),(R u127 (R u120 Z2837 120) 127),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u127 Z1597 127),Z3325,(R u127 Z1597 127),(R u127 Z1597 127)⟩⟩,⟨⟨Z475,(R u121 Z2096 121),Z4074,Z475⟩,⟨(R u114 Z929 114),Z2426,(R u114 Z929 114),(R u114 Z929 114)⟩,⟨(R Z1335 u92 92),(R u121 Z2939 121),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R u114 Z1754 114),Z3577,(R u114 Z1754 114),(R u114 Z1754 114)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1818,Z3861,(R u65 Z27 65)⟩,⟨Z547,(R Z2222 u123 123),Z4157,Z547⟩,⟨(R Z1041 u92 92),(R u114 Z2675 114),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1512,(R u59 (R u57 Z3013 57) 59),Z1512,Z1512⟩⟩,⟨⟨(R u65 Z128 65),(R u101 Z1892 101),Z3985,(R u65 Z128 65)⟩,⟨Z619,(R u101 Z2310 101),Z619,Z619⟩,⟨(R u85 Z1156 85),(R u101 (R u85 Z2745 85) 101),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1550,(R u64 Z3174 64),Z1550,Z1550⟩⟩,⟨⟨(R Z294 u69 69),Z2011,Z4040,(R Z294 u69 69)⟩,⟨(R u112 (R u80 Z819 80) 112),Z2382,(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R u120 Z1224 120),(R u127 (R u120 Z2841 120) 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z1627 u16 16) u28 28),Z3433,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩⟩,⟨⟨Z492,Z2112,Z4090,Z492⟩,⟨Z945,(R u112 (R u80 Z2474 80) 112),Z945,Z945⟩,⟨Z1339,(R u121 Z2943 121),Z1339,Z1339⟩,⟨(R u114 Z1758 114),Z3615,(R u114 Z1758 114),(R u114 Z1758 114)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1846,Z3881,(R u65 Z63 65)⟩,⟨Z556,Z2253,Z556,Z556⟩,⟨(R u85 Z1064 85),(R u120 Z2679 120),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1527,(R (R Z3099 u123 123) u128 128),Z1527,Z1527⟩⟩,⟨⟨Z158,(R u101 Z1934 101),Z4011,Z158⟩,⟨(R Z668 u69 69),Z2348,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1168 85),(R u120 (R u114 Z2791 114) 120),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1559,(R Z3207 u128 128),Z1559,Z1559⟩⟩,⟨⟨(R u65 Z437 65),(R u120 (R u112 Z2045 112) 120),Z4051,(R u65 Z437 65)⟩,⟨(R u80 Z824 80),(R u127 (R u112 Z2414 112) 127),(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u121 Z1265 121),(R (R u120 Z2907 120) u128 128),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3510,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z500,Z2165,Z4104,Z500⟩,⟨Z970,(R u114 Z2589 114),Z970,Z970⟩,⟨Z1384,(R u121 (R u114 Z2974 114) 121),Z1384,Z1384⟩,⟨Z1796,Z3620,Z1796,Z1796⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1867,Z3930,(R u65 Z68 65)⟩,⟨Z560,Z2258,Z560,Z560⟩,⟨(R u85 Z1103 85),(R u120 (R u114 Z2686 114) 120),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1537,(R (R (R Z3103 u92 92) u123 123) u128 128),Z1537,Z1537⟩⟩,⟨⟨Z175,Z1957,Z4021,Z175⟩,⟨Z724,(R u112 Z2366 112),Z724,Z724⟩,⟨Z1199,(R u120 Z2795 120),Z1199,Z1199⟩,⟨(R u127 Z1586 127),(R (R u127 (R Z3259 u123 123) 127) u128 128),(R u127 Z1586 127),(R u127 Z1586 127)⟩⟩,⟨⟨Z455,(R u120 (R u112 Z2054 112) 120),Z4062,Z455⟩,⟨(R u114 Z924 114),(R u127 Z2420 127),(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u121 Z1277 121),(R u121 Z2931 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u114 Z1750 114),Z3564,(R u114 Z1750 114),(R u114 Z1750 114)⟩⟩,⟨⟨Z506,Z2169,Z4121,Z506⟩,⟨(R Z983 u81 81),(R u114 Z2593 114),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1392 u92 92) u123 123),(R u121 Z2978 121),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z1800,Z3708,Z1800,Z1800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1813,Z3763,(R u65 Z19 65)⟩,⟨Z541,(R Z2219 u123 123),Z4151,Z541⟩,⟨(R Z1037 u92 92),(R Z2646 u123 123),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u85 Z1488 85),(R u59 (R u57 Z3001 57) 59),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1889 101),Z3958,(R u65 Z117 65)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z2265,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1109 85),(R u37 (R u21 Z2710 21) 37),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1543,(R u127 (R u121 Z3144 121) 127),Z1543,Z1543⟩⟩,⟨⟨Z183,(R u101 Z1996 101),Z4034,Z183⟩,⟨(R u112 (R u80 Z813 80) 112),Z2374,(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨Z1219,(R u120 Z2838 120),Z1219,Z1219⟩,⟨(R u127 Z1598 127),Z3331,(R u127 Z1598 127),(R u127 Z1598 127)⟩⟩,⟨⟨Z478,(R u121 Z2100 121),Z4076,Z478⟩,⟨(R Z930 u81 81),(R u127 Z2427 127),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1336 u92 92),(R u121 Z2940 121),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u114 Z1755 114),Z3578,(R u114 Z1755 114),(R u114 Z1755 114)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1840 u44 44),Z3866,(R u65 Z32 65)⟩,⟨Z548,(R u112 Z2250 112),Z4165,Z548⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u114 Z2676 114),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1513,(R u59 (R u57 Z3014 57) 59),Z1513,Z1513⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1895 101),Z3987,(R u65 Z129 65)⟩,⟨Z621,(R u101 Z2311 101),Z621,Z621⟩,⟨(R u85 Z1157 85),(R u101 (R u85 Z2746 85) 101),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1551,(R (R Z3183 u58 58) u61 61),Z1551,Z1551⟩⟩,⟨⟨(R Z347 u69 69),Z2024,Z4043,(R Z347 u69 69)⟩,⟨(R u112 (R u80 Z821 80) 112),(R u112 Z2409 112),(R u112 (R u80 Z821 80) 112),(R u112 (R u80 Z821 80) 112)⟩,⟨(R u120 Z1226 120),(R u127 Z2849 127),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u80 Z1635 80),Z3436,(R u80 Z1635 80),(R u80 Z1635 80)⟩⟩,⟨⟨Z495,(R (R (R Z2140 u41 41) u44 44) u58 58),Z4097,Z495⟩,⟨Z967,(R (R u112 Z2482 112) u128 128),Z967,Z967⟩,⟨(R Z1340 u92 92),(R u121 Z2944 121),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z1760,Z3616,Z1760,Z1760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1855,Z3906,(R u65 Z64 65)⟩,⟨Z557,(R u112 Z2254 112),Z557,Z557⟩,⟨(R u85 Z1066 85),(R u120 Z2680 120),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1530,(R (R (R Z3100 u92 92) u123 123) u128 128),Z1530,Z1530⟩⟩,⟨⟨Z159,(R u101 Z1936 101),Z4013,Z159⟩,⟨(R Z694 u16 16),(R u112 Z2356 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u85 Z1170 85),(R u120 (R u114 Z2792 114) 120),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1580,(R Z3208 u128 128),Z1580,Z1580⟩⟩,⟨⟨(R u65 Z441 65),(R u112 Z2048 112),Z4052,(R u65 Z441 65)⟩,⟨Z883,(R u112 Z2415 112),Z883,Z883⟩,⟨(R u121 Z1268 121),(R (R u120 Z2909 120) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3512,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z501,Z2166,Z4107,Z501⟩,⟨Z971,(R u114 Z2590 114),Z971,Z971⟩,⟨(R (R Z1389 u92 92) u123 123),(R u121 Z2975 121),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨Z1797,Z3654,Z1797,Z1797⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1868,Z3933,(R u65 Z69 65)⟩,⟨Z565,(R u112 Z2260 112),Z565,Z565⟩,⟨(R u85 Z1104 85),(R u114 Z2688 114),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1538,(R u127 (R u121 Z3132 121) 127),Z1538,Z1538⟩⟩,⟨⟨Z176,Z1958,Z4024,Z176⟩,⟨(R u80 Z751 80),(R u112 Z2367 112),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1213,(R u114 Z2796 114),Z1213,Z1213⟩,⟨(R u127 Z1588 127),(R (R u127 (R Z3260 u123 123) 127) u128 128),(R u127 Z1588 127),(R u127 Z1588 127)⟩⟩,⟨⟨Z459,(R u112 Z2055 112),Z4066,Z459⟩,⟨(R u114 Z925 114),Z2421,(R u114 Z925 114),(R u114 Z925 114)⟩,⟨Z1288,(R u121 Z2932 121),Z1288,Z1288⟩,⟨Z1751,Z3569,Z1751,Z1751⟩⟩,⟨⟨Z512,Z2170,Z4126,Z512⟩,⟨(R Z985 u81 81),Z2594,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1393 u123 123),(R u121 Z2979 121),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z1801,Z3713,Z1801,Z1801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1814,Z3810,(R u65 Z23 65)⟩,⟨Z542,(R Z2220 u123 123),Z4152,Z542⟩,⟨(R Z1039 u92 92),Z2657,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1496,(R u59 (R u57 Z3002 57) 59),Z1496,Z1496⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1890 101),Z3968,(R u65 Z118 65)⟩,⟨(R u80 Z596 80),(R u112 Z2267 112),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u85 Z1111 85),(R u101 (R u85 Z2736 85) 101),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1544,(R u121 Z3150 121),Z1544,Z1544⟩⟩,⟨⟨Z188,(R u101 Z1998 101),Z4035,Z188⟩,⟨(R u112 (R u80 Z816 80) 112),Z2375,(R u112 (R u80 Z816 80) 112),(R u112 (R u80 Z816 80) 112)⟩,⟨(R u120 Z1221 120),(R u120 Z2839 120),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u127 Z1599 127),Z3341,(R u127 Z1599 127),(R u127 Z1599 127)⟩⟩,⟨⟨Z488,(R u121 Z2102 121),Z4083,Z488⟩,⟨Z936,(R u127 Z2428 127),Z936,Z936⟩,⟨(R Z1337 u92 92),(R u121 Z2941 121),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z1756,Z3591,Z1756,Z1756⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1841,Z3874,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z551,Z2251,Z551,Z551⟩,⟨(R u85 Z1060 85),(R u114 Z2677 114),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1516,(R u59 (R u57 Z3015 57) 59),Z1516,Z1516⟩⟩,⟨⟨(R u65 Z130 65),(R u101 (R Z1904 u69 69) 101),Z3997,(R u65 Z130 65)⟩,⟨Z622,Z2325,Z622,Z622⟩,⟨(R u85 Z1166 85),(R (R Z2776 u50 50) u56 56),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1552,(R Z3205 u128 128),Z1552,Z1552⟩⟩,⟨⟨(R u80 Z396 80),(R u112 Z2042 112),Z4047,(R u80 Z396 80)⟩,⟨(R u112 (R u80 Z822 80) 112),(R u127 (R u112 Z2411 112) 127),(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,⟨(R u120 Z1227 120),(R u127 Z2850 127),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R (R Z1654 u92 92) u128 128),Z3437,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩⟩,⟨⟨Z497,(R (R Z2142 u41 41) u58 58),Z4098,Z497⟩,⟨Z968,(R u121 (R u114 Z2516 114) 121),Z968,Z968⟩,⟨Z1341,(R (R u121 Z2945 121) u123 123),Z1341,Z1341⟩,⟨Z1765,Z3618,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1865,Z3908,(R u65 Z65 65)⟩,⟨Z558,(R u112 Z2255 112),Z558,Z558⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u120 (R u114 Z2684 114) 120),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1532,(R (R (R Z3101 u92 92) u123 123) u128 128),Z1532,Z1532⟩⟩,⟨⟨Z160,(R u101 Z1937 101),Z4018,Z160⟩,⟨(R Z697 u16 16),(R u112 Z2358 112),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1187,(R u120 Z2793 120),Z1187,Z1187⟩,⟨(R u127 Z1583 127),(R Z3210 u128 128),(R u127 Z1583 127),(R u127 Z1583 127)⟩⟩,⟨⟨(R u65 Z443 65),(R u120 Z2049 120),Z4055,(R u65 Z443 65)⟩,⟨Z920,(R u127 (R u112 Z2416 112) 127),Z920,Z920⟩,⟨(R u121 Z1271 121),(R (R u120 Z2910 120) u128 128),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3517,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z503,Z2167,Z4111,Z503⟩,⟨Z980,(R u114 Z2591 114),Z980,Z980⟩,⟨(R (R Z1390 u92 92) u123 123),(R u121 Z2976 121),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z1798,Z3656,Z1798,Z1798⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1869,Z3937,(R u65 Z70 65)⟩,⟨(R (R Z586 u16 16) u28 28),(R u112 Z2261 112),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u85 Z1106 85),(R u114 Z2689 114),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1539,(R u121 Z3137 121),Z1539,Z1539⟩⟩,⟨⟨Z177,(R u101 Z1985 101),Z4027,Z177⟩,⟨(R u112 (R u80 Z807 80) 112),(R u112 Z2368 112),(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,⟨(R u120 Z1215 120),(R u114 Z2797 114),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u127 Z1592 127),(R (R u127 (R Z3262 u123 123) 127) u128 128),(R u127 Z1592 127),(R u127 Z1592 127)⟩⟩,⟨⟨Z471,(R u120 (R u112 Z2057 112) 120),Z4069,Z471⟩,⟨(R u114 Z927 114),(R u127 Z2424 127),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R u121 Z2933 121),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨(R u114 Z1752 114),Z3572,(R u114 Z1752 114),(R u114 Z1752 114)⟩⟩,⟨⟨Z518,(R (R Z2192 u41 41) u44 44),Z4128,Z518⟩,⟨Z989,(R Z2641 u123 123),Z989,Z989⟩,⟨(R (R Z1470 u25 25) u61 61),(R u121 (R u114 Z2980 114) 121),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨Z1808,Z3715,Z1808,Z1808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1817,Z3830,(R u65 Z25 65)⟩,⟨Z545,(R Z2221 u123 123),Z4156,Z545⟩,⟨(R Z1040 u92 92),(R u120 (R u114 Z2674 114) 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1500,(R u59 (R u57 Z3003 57) 59),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z126 65),(R u101 Z1891 101),Z3978,(R u65 Z126 65)⟩,⟨(R u80 Z602 80),(R u112 Z2268 112),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1128,(R u101 (R u85 Z2742 85) 101),Z1128,Z1128⟩,⟨Z1549,Z3158,Z1549,Z1549⟩⟩,⟨⟨Z189,Z2009,Z4037,Z189⟩,⟨(R u112 (R u80 Z818 80) 112),Z2380,(R u112 (R u80 Z818 80) 112),(R u112 (R u80 Z818 80) 112)⟩,⟨(R u120 Z1223 120),(R u127 (R u120 Z2840 120) 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1606,Z3432,Z1606,Z1606⟩⟩,⟨⟨Z489,(R u121 Z2106 121),Z4084,Z489⟩,⟨Z943,(R u112 (R u80 Z2468 80) 112),Z943,Z943⟩,⟨(R Z1338 u92 92),(R u121 Z2942 121),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u114 Z1757 114),Z3614,(R u114 Z1757 114),(R u114 Z1757 114)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1842 u44 44),Z3875,(R u1 Z36 1)⟩,⟨Z554,Z2252,Z554,Z554⟩,⟨(R u85 Z1062 85),(R u120 Z2678 120),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1519,Z3052,Z1519,Z1519⟩⟩,⟨⟨Z149,(R u101 Z1933 101),Z4003,Z149⟩,⟨(R Z665 u69 69),Z2329,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1167 85),(R u120 (R u114 Z2790 114) 120),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1553,(R Z3206 u128 128),Z1553,Z1553⟩⟩,⟨⟨(R u65 Z434 65),(R u120 Z2043 120),Z4048,(R u65 Z434 65)⟩,⟨(R u112 (R u80 Z823 80) 112),(R u112 Z2413 112),(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,⟨(R u120 Z1228 120),(R (R u120 Z2906 120) u128 128),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3452,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z499,Z2164,Z4100,Z499⟩,⟨Z969,(R u114 Z2588 114),Z969,Z969⟩,⟨(R (R Z1362 u25 25) u28 28),(R u121 Z2973 121),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z1773,Z3619,Z1773,Z1773⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1866,Z3915,(R u65 Z67 65)⟩,⟨Z559,(R u112 Z2256 112),Z559,Z559⟩,⟨Z1076,(R u120 (R u114 Z2685 114) 120),Z1076,Z1076⟩,⟨Z1533,(R (R Z3102 u92 92) u123 123),Z1533,Z1533⟩⟩,⟨⟨Z161,(R u101 Z1938 101),Z4019,Z161⟩,⟨(R u80 Z698 80),(R u112 Z2359 112),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1193,(R u120 Z2794 120),Z1193,Z1193⟩,⟨Z1584,(R (R u127 (R Z3258 u123 123) 127) u128 128),Z1584,Z1584⟩⟩,⟨⟨(R u65 Z447 65),(R u120 (R u112 Z2051 112) 120),Z4058,(R u65 Z447 65)⟩,⟨(R u114 Z922 114),(R u127 (R u112 Z2418 112) 127),(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u121 Z1274 121),(R (R u120 Z2911 120) u128 128),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1712,Z3524,Z1712,Z1712⟩⟩,⟨⟨Z505,Z2168,Z4114,Z505⟩,⟨Z982,(R u114 Z2592 114),Z982,Z982⟩,⟨(R (R Z1391 u92 92) u123 123),(R u121 (R u114 Z2977 114) 121),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z1799,Z3668,Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1870,Z3944,(R u65 Z71 65)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u112 Z2262 112),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1107 85),(R u120 Z2690 120),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1541,(R u121 Z3138 121),Z1541,Z1541⟩⟩,⟨⟨Z181,(R u101 Z1987 101),Z4031,Z181⟩,⟨(R u112 (R u80 Z810 80) 112),(R u112 Z2369 112),(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,⟨(R u120 Z1217 120),(R u114 Z2798 114),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u127 Z1595 127),(R u64 Z3277 64),(R u127 Z1595 127),(R u127 Z1595 127)⟩⟩,⟨⟨Z472,(R u121 Z2093 121),Z4072,Z472⟩,⟨(R u114 Z928 114),(R u127 Z2425 127),(R u114 Z928 114),(R u114 Z928 114)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u121 Z2934 121),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1753,Z3574,Z1753,Z1753⟩⟩,⟨⟨Z519,Z2205,Z4130,Z519⟩,⟨(R Z1013 u28 28),(R Z2642 u123 123),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u85 Z1475 85),(R u121 (R u114 Z2981 114) 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z1809,Z3716,Z1809,Z1809⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2612830 ok2612830)
