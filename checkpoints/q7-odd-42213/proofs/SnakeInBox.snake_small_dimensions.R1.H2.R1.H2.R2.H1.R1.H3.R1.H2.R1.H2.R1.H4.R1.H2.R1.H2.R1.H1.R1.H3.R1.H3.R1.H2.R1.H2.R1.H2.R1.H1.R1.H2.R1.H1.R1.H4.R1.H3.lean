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
private def s2608772 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 127008023109831) (lf 3342661) (lf 9518817198302440767492)) (node (lf 117110136283269) (lf 188022797295638) (lf 138550545711156) (lf 117110136283269)) (node (lf 10920940888539839889416) (lf 131407277777095) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16845889723) (lf 1024121) (lf 16845889723) (lf 16845889723))) (node (node (lf 13221798021) (lf 12175328519692063703106) (lf 3482023) (lf 13221798021)) (node (lf 118209782145159) (lf 16711885013) (lf 16912449603) (lf 118209782145159)) (node (lf 12684992653) (lf 16712016103) (lf 12684992653) (lf 12684992653)) (node (lf 7084401006900703232156) (lf 2039929) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 110511187370119) (lf 6376005711) (lf 136349643374616) (lf 110511187370119)) (node (lf 1302681) (lf 14832803997) (lf 136354877866086) (lf 1302681)) (node (lf 12953460909) (lf 2072813) (lf 12953460909) (lf 12953460909)) (node (lf 12819292319) (lf 139104060407996) (lf 12819292319) (lf 12819292319))) (node (node (lf 14161207443) (lf 14430150867) (lf 12885426211) (lf 14161207443)) (node (lf 12148121765) (lf 14966972575) (lf 12148121765) (lf 12148121765)) (node (lf 103366241058964) (lf 16040911023) (lf 103366241058964) (lf 103366241058964)) (node (lf 117111478853765) (lf 3473689) (lf 117111478853765) (lf 117111478853765)))) (node (node (node (lf 1204359) (lf 8486466154191170060422) (lf 3244363) (lf 1204359)) (node (lf 30238650343447) (lf 8191327264458147414166) (lf 109964048269376) (lf 30238650343447)) (node (lf 1044931881915957412) (lf 9076843046387410583718) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 106115557187765) (lf 1024053) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 13355786375) (lf 1794255) (lf 3416479) (lf 13355786375)) (node (lf 1261021641035644936) (lf 16711885001) (lf 126457259802696) (lf 1261021641035644936)) (node (lf 12819243183) (lf 1908905) (lf 12819243183) (lf 12819243183)) (node (lf 106115691405495) (lf 16712007896) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 110512261111941) (lf 16040714439) (lf 92369446043676) (lf 110512261111941)) (node (lf 1286297) (lf 1826911) (lf 16913358972) (lf 1286297)) (node (lf 7084346957107568115856) (lf 16980484269) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12953575613) (lf 137454927200446) (lf 12953575613) (lf 12953575613))) (node (node (lf 29139004497941) (lf 14430134419) (lf 15435874339) (lf 29139004497941)) (node (lf 56628540153895) (lf 15906709701) (lf 56628540153895) (lf 56628540153895)) (node (lf 170427993604118) (lf 129757943038128) (lf 170427993604118) (lf 170427993604118)) (node (lf 13758931077) (lf 3375401) (lf 13758931077) (lf 13758931077)))) (node (node (node (lf 4630585349) (lf 12101532526851584983048) (lf 3473751) (lf 4630585349)) (node (lf 47832447049751) (lf 14564384981) (lf 15772155968) (lf 47832447049751)) (node (lf 1532077) (lf 66527500755017) (lf 1532077) (lf 1532077)) (node (lf 106115557138605) (lf 16712130775) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 1122313) (lf 14027432133) (lf 86871619387416) (lf 1122313)) (node (lf 153933305774088) (lf 9224371956933029675162) (lf 126458065109076) (lf 153933305774088)) (node (lf 16040583343) (lf 16712016073) (lf 16040583343) (lf 16040583343)) (node (lf 12953575607) (lf 2056411) (lf 12953575607) (lf 12953575607))) (node (node (lf 112710479126669) (lf 14027448521) (lf 136349911810076) (lf 112710479126669)) (node (lf 1581201) (lf 1827031) (lf 1581201) (lf 1581201)) (node (lf 12550856883) (lf 1957999) (lf 12550856883) (lf 12550856883)) (node (lf 1614019) (lf 3252619) (lf 1614019) (lf 1614019))) (node (node (lf 117108525670547) (lf 990910679573217476) (lf 13087604776) (lf 117108525670547)) (node (lf 100616656707719) (lf 129757943185572) (lf 100616656707719) (lf 100616656707719)) (node (lf 1107989974220161190) (lf 2023603) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 56630687899719) (lf 3506485) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 10000375941) (lf 8560262142083443769540) (lf 3359079) (lf 10000375941)) (node (lf 118207768879239) (lf 14564384969) (lf 14362894422) (lf 118207768879239)) (node (lf 15906250925) (lf 1908967) (lf 15906250925) (lf 15906250925)) (node (lf 139101174472861) (lf 2023607) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 40133852274697) (lf 15906480325) (lf 109961363914776) (lf 40133852274697)) (node (lf 10478164998020038557708) (lf 16980353243) (lf 126458199326806) (lf 10478164998020038557708)) (node (lf 12953460911) (lf 1941739) (lf 12953460911) (lf 12953460911)) (node (lf 12819325111) (lf 139105067180221) (lf 12819325111) (lf 12819325111))) (node (node (lf 1187857) (lf 1712333) (lf 138549069316126) (lf 1187857)) (node (lf 1351717) (lf 122610245099679) (lf 1351717) (lf 1351717)) (node (lf 103366241173668) (lf 16040911023) (lf 103366241173668) (lf 103366241173668)) (node (lf 1613893) (lf 3547567) (lf 1613893) (lf 1613893))) (node (node (lf 117108257235077) (lf 990910679573102740) (lf 138549740404776) (lf 117108257235077)) (node (lf 127005875298439) (lf 1892455) (lf 127005875298439) (lf 127005875298439)) (node (lf 9076653868811560468630) (lf 1859795) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 113812943986823) (lf 3506487) (lf 113812943986823) (lf 113812943986823))))) (node (node (node (node (lf 1106053) (lf 127008023044231) (lf 3457353) (lf 1106053)) (node (lf 6641530511650192507012) (lf 188022327394326) (lf 116560447045686) (lf 6641530511650192507012)) (node (lf 10920940892388331929608) (lf 128108608413863) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1548349) (lf 991317) (lf 1548349) (lf 1548349))) (node (node (lf 1105927) (lf 1695949) (lf 3252619) (lf 1105927)) (node (lf 6715326495144419672198) (lf 14564368537) (lf 16913031292) (lf 6715326495144419672198)) (node (lf 15906349229) (lf 15638257865) (lf 15906349229) (lf 15906349229)) (node (lf 9298023808194401632412) (lf 136905708339416) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 110512261111943) (lf 7449747535) (lf 138548666662936) (lf 110512261111943)) (node (lf 12953313425) (lf 16980353229) (lf 138553901154406) (lf 12953313425)) (node (lf 11879686289) (lf 1941709) (lf 11879686289) (lf 11879686289)) (node (lf 12819226783) (lf 137455464202462) (lf 12819226783) (lf 12819226783))) (node (node (lf 1220629) (lf 14698586323) (lf 13422362659) (lf 1220629)) (node (lf 12148056197) (lf 1810649) (lf 12148056197) (lf 12148056197)) (node (lf 1499191) (lf 130857723298000) (lf 1499191) (lf 1499191)) (node (lf 13490495621) (lf 3490073) (lf 13490495621) (lf 13490495621)))) (node (node (node (lf 1597575) (lf 8486466157489704943750) (lf 3178833) (lf 1597575)) (node (lf 47830836387863) (lf 9076798002144061571222) (lf 116561118134336) (lf 47830836387863)) (node (lf 1044928033423917192) (lf 9076870068535266164902) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 139101174472891) (lf 696373) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 11208417415) (lf 1053962173398220994) (lf 3383707) (lf 11208417415)) (node (lf 153933305790484) (lf 14564270233) (lf 136352864600136) (lf 153933305790484)) (node (lf 16040468655) (lf 16712016073) (lf 16040468655) (lf 16040468655)) (node (lf 106115691405471) (lf 2072827) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 6198790635083801870468) (lf 16040845519) (lf 100066027552796) (lf 6198790635083801870468)) (node (lf 1581213) (lf 14967070935) (lf 138555109113976) (lf 1581213)) (node (lf 12282405043) (lf 15906480301) (lf 12282405043) (lf 12282405043)) (node (lf 12953575601) (lf 135255903944894) (lf 12953575601) (lf 12953575601))) (node (node (lf 46731190542357) (lf 8043744303020015894674) (lf 1925155) (lf 46731190542357)) (node (lf 100617059377319) (lf 15637979301) (lf 100617059377319) (lf 100617059377319)) (node (lf 1396149973036613654) (lf 2056439) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 14295801989) (lf 3424553) (lf 14295801989) (lf 14295801989)))) (node (node (node (lf 10000343173) (lf 12101532530700077023240) (lf 3490135) (lf 10000343173)) (node (lf 100615582834835) (lf 119311441764553) (lf 136352327729216) (lf 100615582834835)) (node (lf 128655344124076) (lf 66527500754985) (lf 128655344124076) (lf 128655344124076)) (node (lf 106115557138589) (lf 16712130743) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 22541666164743) (lf 14832771277) (lf 10200834072) (lf 22541666164743)) (node (lf 10268893333) (lf 1810525) (lf 15772319828) (lf 10268893333)) (node (lf 35737416572945) (lf 15638012073) (lf 35737416572945) (lf 35737416572945)) (node (lf 106115691307167) (lf 2056379) (lf 106115691307167) (lf 106115691307167))) (node (node (lf 112711552868493) (lf 1712335) (lf 138548935098396) (lf 112711552868493)) (node (lf 864778000343957648) (lf 1827023) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 1482805) (lf 1648378493627121710) (lf 1482805) (lf 1482805)) (node (lf 1630403) (lf 3326211) (lf 1630403) (lf 1630403))) (node (node (lf 117110136283283) (lf 990910679573217428) (lf 116559507521576) (lf 117110136283283)) (node (lf 127004935774343) (lf 127558517031076) (lf 127004935774343) (lf 127004935774343)) (node (lf 1107989974220161174) (lf 2056419) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 56630687948871) (lf 3359031) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 11074117765) (lf 8560226109437932765320) (lf 3457383) (lf 11074117765)) (node (lf 118208171532435) (lf 16711885015) (lf 15436636262) (lf 118208171532435)) (node (lf 12684992677) (lf 16712016103) (lf 12684992677) (lf 12684992677)) (node (lf 103915996946589) (lf 16577781975) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 40134926016521) (lf 15906611405) (lf 116558433779736) (lf 40134926016521)) (node (lf 14832345237) (lf 139103053766869) (lf 15772336214) (lf 14832345237)) (node (lf 11879702673) (lf 1958123) (lf 11879702673) (lf 11879702673)) (node (lf 12819325087) (lf 139105000063196) (lf 12819325087) (lf 12819325087))) (node (node (lf 11879456905) (lf 14027432081) (lf 11274616867) (lf 11879456905)) (node (lf 99517413531813) (lf 14967070879) (lf 99517413531813) (lf 99517413531813)) (node (lf 103366241173652) (lf 1958095) (lf 103366241173652) (lf 103366241173652)) (node (lf 11953868503918561476612) (lf 3383707) (lf 11953868503918561476612) (lf 11953868503918561476612))) (node (node (lf 117110136316053) (lf 1761367) (lf 116560312827956) (lf 117110136316053)) (node (lf 819750800968704134) (lf 1612349146718330950) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12819341499) (lf 1859763) (lf 12819341499) (lf 12819341499)) (node (lf 127008023060679) (lf 3522871) (lf 127008023060679) (lf 127008023060679))))) (node (node (node (node (lf 1204357) (lf 7896134315035445444742) (lf 3539273) (lf 1204357)) (node (lf 7822122132367603810436) (lf 1540282755446259734) (lf 136351656640566) (lf 7822122132367603810436)) (node (lf 10920940892388331913224) (lf 9076870068535266394310) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 68723839311925) (lf 991285) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 10134560903) (lf 1794253) (lf 3449251) (lf 10134560903)) (node (lf 7895918115861830975622) (lf 119311307448473) (lf 116561655005256) (lf 7895918115861830975622)) (node (lf 1433647) (lf 2040041) (lf 1433647) (lf 1433647)) (node (lf 1564735) (lf 16712122600) (lf 1564735) (lf 1564735))) (node (node (lf 92919001325701) (lf 14027448519) (lf 86871887822876) (lf 92919001325701)) (node (lf 1302673) (lf 16980353181) (lf 16643981419) (lf 1302673)) (node (lf 12953460905) (lf 1941677) (lf 12953460905) (lf 12953460905)) (node (lf 7084410014100092207262) (lf 137455464202430) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 15944596496403) (lf 14295916691) (lf 14227767331) (lf 15944596496403)) (node (lf 810742502202318980) (lf 122060556402896) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 170428463505446) (lf 130857723101360) (lf 170428463505446) (lf 170428463505446)) (node (lf 14295867589) (lf 3522841) (lf 14295867589) (lf 14295867589)))) (node (node (node (lf 1597587) (lf 1646665) (lf 3391829) (lf 1597587)) (node (lf 47830433718279) (lf 9076770979996205891734) (lf 117660629778496) (lf 47830433718279)) (node (lf 1044931881915941000) (lf 9076870067985174806694) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 103916399665309) (lf 2040055) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 13355901063) (lf 1679437) (lf 136349106503696) (lf 13355901063)) (node (lf 1261021641035644936) (lf 16711884953) (lf 138551887888456) (lf 1261021641035644936)) (node (lf 12819226791) (lf 16712016041) (lf 12819226791) (lf 12819226791)) (node (lf 12953575611) (lf 16980599003) (lf 12953575611) (lf 12953575611))) (node (node (lf 1155085) (lf 1513254010252525584) (lf 109961632350236) (lf 1155085)) (node (lf 1253521) (lf 1827035) (lf 1253521) (lf 1253521)) (node (lf 12550840499) (lf 16980484269) (lf 12550840499) (lf 12550840499)) (node (lf 106115624304816) (lf 8389599297) (lf 106115624304816) (lf 106115624304816))) (node (node (lf 99516071190675) (lf 1744981) (lf 16643981347) (lf 99516071190675)) (node (lf 96218610196615) (lf 15906414757) (lf 96218610196615) (lf 96218610196615)) (node (lf 1396149973036613654) (lf 2023651) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 7822338331541218279556) (lf 3457321) (lf 7822338331541218279556) (lf 7822338331541218279556)))) (node (node (node (lf 11074084997) (lf 128106595147913) (lf 3539287) (lf 11074084997)) (node (lf 118207768879251) (lf 136903762043093) (lf 138551351017536) (lf 118207768879251)) (node (lf 11879686309) (lf 57731273269289) (lf 11879686309) (lf 11879686309)) (node (lf 139101174472885) (lf 2023655) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 22541666164741) (lf 15906513101) (lf 92369177608216) (lf 22541666164741)) (node (lf 972861642219094152) (lf 68725718605853) (lf 136353669906516) (lf 972861642219094152)) (node (lf 106114751783081) (lf 136904835670185) (lf 106114751783081) (lf 106114751783081)) (node (lf 12953575599) (lf 16846119099) (lf 12953575599) (lf 12953575599))) (node (node (lf 112711552966797) (lf 14027432137) (lf 10603487262) (lf 112711552966797)) (node (lf 303139) (lf 1826975) (lf 303139) (lf 303139)) (node (lf 1387141674136010772) (lf 1958119) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 1728707) (lf 3350935) (lf 1728707) (lf 1728707))) (node (node (lf 99516339658901) (lf 972894631594852500) (lf 117659019165736) (lf 99516339658901)) (node (lf 100617059360903) (lf 129757540286628) (lf 100617059360903) (lf 100617059360903)) (node (lf 1107986125593821334) (lf 2056403) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 118211393167559) (lf 3408183) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 11074183301) (lf 8560262138234951729288) (lf 3539303) (lf 11074183301)) (node (lf 118209782145171) (lf 14564384921) (lf 16643981379) (lf 118209782145171)) (node (lf 11611185293) (lf 15638257865) (lf 11611185293) (lf 11611185293)) (node (lf 139100905971885) (lf 16577781943) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 40134926082057) (lf 8707854109071898083468) (lf 117657945423896) (lf 40134926082057)) (node (lf 1302559) (lf 14832804045) (lf 136353804124246) (lf 1302559)) (node (lf 106114751766697) (lf 1925347) (lf 106114751766697) (lf 106114751766697)) (node (lf 105015642808479) (lf 139105000063164) (lf 105015642808479) (lf 105015642808479))) (node (node (lf 10134659219) (lf 1712329) (lf 12080021539) (lf 10134659219)) (node (lf 12148088997) (lf 14967038159) (lf 12148088997) (lf 12148088997)) (node (lf 99517749035156) (lf 1958063) (lf 99517749035156) (lf 99517749035156)) (node (lf 13758963909) (lf 3375385) (lf 13758963909) (lf 13758963909))) (node (node (lf 117108525670533) (lf 52232641372183) (lf 15772057652) (lf 117108525670533)) (node (lf 1035923583082487942) (lf 1612349146718330918) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12685107355) (lf 1728691) (lf 12685107355) (lf 12685107355)) (node (lf 118210990497927) (lf 3440961) (lf 118210990497927) (lf 118210990497927))))) (node (node (node (node (lf 1597573) (lf 8486430125394151096454) (lf 3162443) (lf 1597573)) (node (lf 1237015) (lf 9076798002144061571270) (lf 138550679928886) (lf 1237015)) (node (lf 97318121808009) (lf 9076870068535266394278) (lf 97318121808009) (lf 97318121808009)) (node (lf 68723839311901) (lf 1024085) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 11208302727) (lf 1925325) (lf 3187075) (lf 11208302727)) (node (lf 1253401) (lf 136903762026649) (lf 117661166649416) (lf 1253401)) (node (lf 11879702695) (lf 1908937) (lf 11879702695) (lf 11879702695)) (node (lf 35738356211743) (lf 16712122584) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 110511187370117) (lf 14966972615) (lf 10469269532) (lf 110511187370117)) (node (lf 1581215) (lf 139103053717709) (lf 16644923512) (lf 1581215)) (node (lf 11879653521) (lf 16980484301) (lf 11879653521) (lf 11879653521)) (node (lf 1441187619047702576) (lf 137455464071358) (lf 1441187619047702576) (lf 1441187619047702576))) (node (node (lf 15944596496389) (lf 14698602707) (lf 14362001443) (lf 15944596496389)) (node (lf 1368103) (lf 1892579) (lf 1368103) (lf 1368103)) (node (lf 170428463505430) (lf 130857454665904) (lf 170428463505430) (lf 170428463505430)) (node (lf 117111747289221) (lf 3391773) (lf 117111747289221) (lf 117111747289221)))) (node (node (node (lf 106662426886276) (lf 12101532530700077023300) (lf 3359063) (lf 106662426886276)) (node (lf 47832447000599) (lf 9076798002144061472918) (lf 126456722931776) (lf 47832447000599)) (node (lf 1433773) (lf 1908841) (lf 1433773) (lf 1433773)) (node (lf 139100906021045) (lf 16712130791) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 13356032135) (lf 5436448837) (lf 138548129792016) (lf 13356032135)) (node (lf 153933305790472) (lf 14967087323) (lf 117661971955796) (lf 153933305790472)) (node (lf 16040452263) (lf 15638012073) (lf 16040452263) (lf 16040452263)) (node (lf 106115691372719) (lf 16980598971) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 112709673787525) (lf 14027448521) (lf 126454307012636) (lf 112709673787525)) (node (lf 1581209) (lf 14967038159) (lf 1581209) (lf 1581209)) (node (lf 12148170899) (lf 15906480301) (lf 12148170899) (lf 12148170899)) (node (lf 565315) (lf 3227907) (lf 565315) (lf 565315))) (node (node (lf 117108257235091) (lf 1531274456545656852) (lf 16912449571) (lf 117108257235091)) (node (lf 127005338443943) (lf 129757943185604) (lf 127005338443943) (lf 127005338443943)) (node (lf 855784546461073558) (lf 2023635) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1630279) (lf 3522857) (lf 1630279) (lf 1630279)))) (node (node (node (lf 13221568645) (lf 119311039013061) (lf 3514795) (lf 13221568645)) (node (lf 100615582834823) (lf 119311441764505) (lf 14228676692) (lf 100615582834823)) (node (lf 12685025453) (lf 66527500509225) (lf 12685025453) (lf 12685025453)) (node (lf 139101174472877) (lf 2023639) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 22541666230281) (lf 14832738501) (lf 100065759117336) (lf 22541666230281)) (node (lf 120409073901723) (lf 14832853205) (lf 138552693194836) (lf 120409073901723)) (node (lf 11879702697) (lf 909419) (lf 11879702697) (lf 11879702697)) (node (lf 105015911309471) (lf 2072701) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 774704907479523460) (lf 14027432137) (lf 136350046027806) (lf 774704907479523460)) (node (lf 319523) (lf 14967070935) (lf 319523) (lf 319523)) (node (lf 103915996881045) (lf 16040911055) (lf 103915996881045) (lf 103915996881045)) (node (lf 1859779) (lf 3482023) (lf 1859779) (lf 1859779))) (node (node (lf 99516071190661) (lf 990909030104334484) (lf 136350717116456) (lf 99516071190661)) (node (lf 127005875364007) (lf 129757942939812) (lf 127005875364007) (lf 127005875364007)) (node (lf 1107989974220062870) (lf 2056371) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 127007486189767) (lf 3473719) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 13221666949) (lf 8560262142083443753096) (lf 3244399) (lf 13221666949)) (node (lf 118208171532423) (lf 14564368585) (lf 16644595832) (lf 118208171532423)) (node (lf 15906218149) (lf 15638257833) (lf 15906218149) (lf 15906218149)) (node (lf 139100905971869) (lf 16577650871) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 92919001325703) (lf 5436465223) (lf 126454038577176) (lf 92919001325703)) (node (lf 12819095703) (lf 16980353237) (lf 138552827412566) (lf 12819095703)) (node (lf 11879686313) (lf 2056427) (lf 11879686313) (lf 11879686313)) (node (lf 12819292335) (lf 139104999932092) (lf 12819292335) (lf 12819292335))) (node (node (lf 14161191059) (lf 1712273) (lf 12214255651) (lf 14161191059)) (node (lf 11342749829) (lf 14967038111) (lf 11342749829) (lf 11342749829)) (node (lf 846776247694688404) (lf 16040911055) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14295834821) (lf 3408153) (lf 14295834821) (lf 14295834821))) (node (node (lf 117110136348821) (lf 188022797295686) (lf 136351522422836) (lf 117110136348821)) (node (lf 1384489) (lf 1612345848116068390) (lf 1384489) (lf 1384489)) (node (lf 16845873339) (lf 1126035161941164210) (lf 16845873339) (lf 16845873339)) (node (lf 127007083520135) (lf 3227973) (lf 127007083520135) (lf 127007083520135))))))
set_option maxRecDepth 65536 in
private def p2608772 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5be0b7837102ed 0x44a0bbc14b02e5 0xa120d6c1ad036a 0x6d61ee83db081e) (w 0xb7414344cd815e 0x103a268c397099f 0x106c17f440f8856 0xa141ebc41107ae)) (q (w 0xa160f8831501d2 0xf74269c42b07e5 0x135e05584d582ce 0xf0a26cc08f0155) (w 0xeea26dc36f06ea 0x103c1ee44dd8682 0xeec1ba827289bf 0x138e048816689c3))) (q (q (w 0xa2a272c3ab0775 0x24414144e7872e 0xa241b7828e89d3 0x9d2144c2cf03ea) (w 0x1202147c08103c2 0xd0425b44eb8682 0x13be0ca83bc89db 0x1162278c36b0775)) (q (w 0x6cc08940c7818e 0xaac25541ab8356 0xaa421c44f3855a 0xf9a279c4f30882) (w 0xeac1df43e78852 0x13de03d827289eb 0xea227cc19509e9 0x30422b4335866a)))) (q (q (q (w 0x1036214840c89f7 0xef2214c32f05dd 0xcc41d444fd8756 0x4f609e81128663) (w 0xe9a27fc38d0749 0x53c0ad45018722 0x5140e6450380e6 0x141e1cc81728a0b)) (q (w 0x3a0cfc19f077d 0xd1c1e0449f893e 0x6e60dc81128a13 0xe9a20cc42b0831) (w 0xb140cf442b871a 0x142e0ef8274833f 0xfae1f5842507f9 0xdfa1fec1df05e5))) (q (q (w 0xeac1e14425876a 0x63c0ce81128a1b 0x144607081588a1f 0x104a1e9c3d507a5) (w 0x104e1fc83d5882e 0xc0e181838f0749 0x4661b3811906c5 0x5a2289c3b30225)) (q (w 0xf641f245158826 0xf441e7800087cb 0xf461338424879f 0xfba212c14b02b1) (w 0xf641fd43ef87b2 0xfee070842487b3 0x44a204c4090441 0x63408945178312))))) (q (q (q (q (w 0x1ac226419b8336 0x146608d815a889b 0xbc2201c4210805 0x10841f6451b869a) (w 0xa0a28ec3e107db 0xcfc28945158a2a 0x147e03180aa8a27 0xf12290c1a702d5)) (q (w 0x7ac17945238756 0x48c0bf81a28a4b 0xf6c1f981688a4f 0xfce0f5827887b7) (w 0x9c2294c1df043d 0x984145452b83be 0x5b420982828a5b 0x145e0c8851682db))) (q (q (w 0x572297c11b0345 0x98413a453181c6 0x147628e80b08a67 0xe92198c2a90661) (w 0x14de1c98535864a 0x212225c06b0895 0xa6c280453980ba 0x2a626f80a88537)) (q (w 0xe9229dc2a1074d 0x292190c38f0642 0x44a002c0050006 0xb2c14340a586c2) (w 0xb541e3438f84ce 0x17400e849e8a7b 0x14fe0a5815b084a 0xc1a1d3c2a9074d)))) (q (q (q (w 0xab4215454185ce 0x106e210841a8a87 0x14ba175c2eb04e9 0x10860ae815b02f6) (w 0xd9a297c0f702e1 0x5c22a2c25d064e 0x14b22a3c3990362 0x1740bb452d8522)) (q (w 0xc4c2544549873a 0xe0c25b44a9862e 0xd041de454b8702 0x153e03d82748a9b) (w 0x5722a8c37b02b1 0x9842a7455386f6 0x61e980008a9f 0x3f21e9c1f102d9))) (q (q (w 0xf140b8835d06aa 0x6fc0dc45558732 0x4be09781708373 0xe641d581bf078a) (w 0x5dc0968174837f 0xdac1d781130296 0x14be1ce852e8aaf 0x5722acc39d02ed)) (q (w 0xb4427345198a32 0x15760bf837e8ab7 0x5da03bc0770a61 0x5da2afc3990372) (w 0x143a0d8c1b10732 0x44a2b0c14b037e 0xc122b1c1970316 0x7c413f456585ce)))))) (q (q (q (q (q (w 0xf1c1ae851284ff 0xbb40ae45678796 0x13dc13c84e106fa 0xbb603d82a3057e) (w 0xf1a270c37305e9 0x15a628981130376 0xf261e4836b0795 0x81a105c1d30415)) (q (w 0x74c102420783a6 0x9ae0ea826a840b 0xa220f6c1d103d9 0x74c10442898532) (w 0xf2e1c983a48413 0x153a1dcc3b90a4d 0x73c0ed4527852e 0x76e19b8352839f))) (q (q (w 0x88219bc0910a41 0x105c1f14221880e 0x886213822086a7 0x3a1f1c42307fd) (w 0x74400741d583aa 0x74e0e9800e83a3 0x3a0ebc1d7001d 0x125c00743ff88e2)) (q (w 0x105e251800e880f 0x3a211c499001d 0x34115400f8936 0x1e003822a801b) (w 0x14a2005c00b0455 0x109e12e822b864e 0x1c005800d093d 0x24c24f4471898e)))) (q (q (q (w 0x69c2714093812e 0x5341a281a2892f 0x154c0b0815d05e2 0xd8a24cc32901ba) (w 0x56a24dc34304b2 0xddc1d985190346 0x3740a7815c8947 0x141e0dc850689c7)) (q (w 0xb4c290c25305c9 0x153e00e81588a53 0x2c22b5c3ab078d 0xe5c2b5456d80ce) (w 0x15c616b84708adf 0x127a2b9c08902cd 0x13f204dc09b013e 0x884205409f8692))) (q (q (w 0x102e0a5815a8443 0x15d6050809d082d 0x11622bbc1950815 0x65421242df85be) (w 0x15ee1aa83c88af3 0x5da2bec02103a1 0x20420b4177873e 0x160604481688aff)) (q (w 0x74a0cec19d013d 0x3dc1834583801a 0x2c211458586b2 0x12ee25d800d000e) (w 0x102a2c3c1ad0acd 0x40203fc19300fe 0xebc1de419381d2 0x14340988568875f))))) (q (q (q (q (w 0xef22b7c19d0ade 0x1626089850f0692 0x71a2c5c00b0af9 0x40e08181c787d6) (w 0x4e60a081390225 0x2121f5c19d0359 0x7f42c140bb8176 0x1cc0e941fd83ea)) (q (w 0x163603982748b07 0x10722a7c54f02b5 0x70c1e2441d87ca 0x8fc17d458f86ba) (w 0xc0c183423f8486 0x82a121c38d060a 0xe642914303848e 0x164e1d684dc8b23))) (q (q (w 0x2d60ba80270169 0xbca2cac04103a9 0xdb417945978aa6 0x166e07081608b33) (w 0x16761a280e105e1 0x4ba2cfc2e705e1 0x204298412f8262 0x16860ef82788a63)) (q (w 0x14d207ec02b01f9 0x9c2278c34109e2 0x4bc28945a384c2 0x4be0dc83c9078e) (w 0x1682295c29f0a55 0x103c14145a5853e 0x16a6150842a8b4f 0xf2a2d5c25d06d1)))) (q (q (q (w 0x35c0b243cb8636 0x16b6047828282cb 0xf222d7c2e706fd 0xa8c27b45b186ba) (w 0xd7c0fb830489ef 0xe541aa83c28b67 0x16de1d584dc8b6b 0xd6c2dcc2d30791)) (q (w 0x16f608f80e48b77 0xf220ccc1990781 0xef22dfc35b05c2 0xd361a683ab032e) (w 0x13722e0c3ab033d 0x91c14645c3857e 0xb0c28442478516 0x9cc11b8274851b))) (q (q (w 0x17161c685348a13 0xa2a2e3c2bd04f1 0xe92016c287005a 0xe405743918722) (w 0x172e128821e8b93 0x16822e1c3ab0b85 0x99413945a180f6 0xebe1a083ae8b9b)) (q (w 0x142a2e7c12906c9 0xeac2a645d184ca 0xb341d882b08ba7 0x17560fb82188563) (w 0x94419381df0431 0xd6c1b141f583ea 0x17661ad83668baf 0x16822edc207050d))))))) (q (q (q (q (q (q (w 0x77c2d145a1854a 0xa2e133828a8b47 0xbba2eec2bd04e1 0x16f61bc82f30b7a) (w 0x2d2037c06f0ba1 0xafc13840b5812e 0x178615f84e48bbf 0x5722f1c07b02b9)) (q (w 0x1b40ae45e58296 0x3420345e781ba 0x17a6259800b000e 0x17ae06e814d02b1) (w 0x82a09ec1350279 0x86410f82490052 0x17b61ca83048417 0x392185c3950615))) (q (q (w 0x95400545ef8042 0x6e42c845f1849e 0x48c0bd81128b23 0xbd22f9c3bf0776) (w 0xcb422d434f869e 0xcae195846288b7 0x17d606b81f105fd 0x118623783cd08c1)) (q (w 0x11ba2a0c0f70a81 0x11b40a58381037e 0xe0c23245f78a6e 0xe041a0846e8bf3) (w 0x145c28784608bf7 0x17dc29b846d08d6 0x56c03d85f888c3 0x14dc23684610296)))) (q (q (q (w 0xafc29c855e8bef 0xeac27a811f033e 0x5640ad846b09fa 0x11860a584610a9e) (w 0x1184237c38108dd 0x118629b846d0bee 0x6941cb82d10ad5 0x17d4195416582ca)) (q (w 0xbb42fc432b861e 0x11b2176c42b08da 0xa8c23282ad0706 0x23c23342ad85da) (w 0x35c0b282ed82d2 0xe5c168856e82cb 0x1364044846708aa 0x67c223806b0156))) (q (q (w 0xfe41a9846b0756 0x117c156843302ca 0xafc2d1442b88c2 0xb241404447853e) (w 0x23c12e82bf05ca 0xf5414f844708ce 0xab4219816507f2 0x10ac232846108be)) (q (w 0xafc2fd84e482cb 0x13fa1eac42b08ca 0x10ae1ea846d061e 0x111e1ea84ff08d9) (w 0xbb222ac08f02d1 0x4041f484d30536 0x35c0b28463007a 0x10cc230845f01aa))))) (q (q (q (q (w 0x10ac1ea846d055a 0xf54236844708b6 0x596070851a81ab 0xab613082930a15) (w 0xd54176c3950a45 0x10ae11c81ec87ab 0x35c2a184550865 0xa6c233846108be)) (q (w 0xc6c195846881af 0x35c1fb841b09fe 0x11ba06bc29b08ce 0x35606b846d01aa) (w 0xea206bc1890bd5 0x37c086432b8542 0x10ce19684fe81bf 0x111e06a838b08b9))) (q (q (w 0xcae223832b08c9 0xcaa1bac37504ed 0xe14236432b864a 0x35606a845d0656) (w 0x7b2195c39d0a81 0xa4c2d144478042 0x1be152806e88ab 0x7d2213c29f084d)) (q (w 0xeac25141f58526 0x4be1cc812e8527 0x127a22dc14f0bcd 0x2ea22ec4770086) (w 0x162a05dc0030012 0x8e41e0445f801a 0xbc411b84468473 0xf061a084f105de)))) (q (q (q (w 0x118605584df0501 0xa0a056c08f0159 0x2042c1446383e2 0xc3419d80a488cb) (w 0xa442ef40a5872a 0xe6c0fd838e861b 0x11a61bc827688cf 0x2235c08b015d)) (q (w 0x3541e7400181aa 0x110414b84bc81ab 0xa54153843c879f 0x95c1b142a7879e) (w 0xd041b443cf868e 0x8de11b823888db 0x9da11cc08b08c1 0x111c17844618102))) (q (q (w 0xcf419c822705de 0x11be18c8306844f 0x131a0b6c09102d9 0xa8411344a3864a) (w 0xd8c1d482ef042e 0xcf419c833b064a 0x1324277847c842f 0xce419f8381070a)) (q (w 0x5ca10bc217098e 0xbba07ec17101fa 0xeea0b8c2f10bde 0xc320b9c339067e) (w 0xe0c259430d84c2 0xf342648173057e 0x89a0b9c2170922 0x5cc26382a10552)))))) (q (q (q (q (q (w 0x85e0b984c70752 0x89e1cc81c10a79 0x5ce10b81730945 0x66210bc2210499) (w 0x1f41f94199858a 0x113c2e084c280fb 0x15e400e80848443 0xc9c23640858aee)) (q (w 0xce60b9855e849b 0xc8c19dc25d0431 0xcfe0208416867b 0x155a1f9c1b1090d) (w 0x3e4184444f82e6 0x384227854c88db 0xc9c10c444f884a 0xaae155825d08fb))) (q (q (w 0xc641aa82e70bd9 0x128e0b985908923 0x11ba0dcc1730371 0x11be1ca82e706aa) (w 0x130a259c31905dd 0x131e07380e908de 0x6b2259c2e70965 0x5cc08941ad82e6)) (q (w 0x6ae0b981aa8227 0x145a0cdc1730335 0x5cc2b144c982e6 0x13960b9850e89bf) (w 0x1582277c1730ad1 0x5cc283450f82e6 0x1e0b980068a0f 0x32005c1730015)))) (q (q (q (w 0x5cc2c4400d82e6 0x14e60b985868a2f 0xfaa09cc1730271 0x5cc0fe43eb82e6) (w 0x4be0b9812e83fb 0x4f229ec1730be5 0x5cc2f8413d82e6 0x5ce0b9845e8a83)) (q (w 0x1c22fc00d082d 0x93e12a824f0a82 0x1c006800b001d 0xe640dc8566801f) (w 0x6541f5850484ab 0x1c00683fe87d7 0x14162c784ee87ff 0x13942a0c1c30b61))) (q (q (w 0x14141b8815b0aaf 0x165a2afc3ab033a 0x2c22f4561865e 0xd74272445f800e) (w 0xca41a082f68ac7 0x15a6076810a8acf 0x44a2b7c0dd0849 0x44a2bcc137027e)) (q (w 0x12020dbc1bd036e 0x4ac27241bd87e6 0x95c1e783bd06d2 0xd741b243cf868e) (w 0x8cc0c784e50af2 0xeac1a383bb077a 0x10de2258436877b 0xffa225c0dd0ac1))))) (q (q (q (q (w 0x6a408943ff8016 0xcbc09e810c8353 0x6a206bc0dd01ae 0x1ac220413d835e) (w 0xaa419a41a988a2 0x24e04983388553 0xcd6222806b0861 0x144a19cc359060d)) (q (w 0xf5c2d644318232 0x144e0608440888b 0x127a2b0c2db08e1 0xca41784583804e) (w 0x146c08945878682 0x49c27285eb0aa2 0x15a2093c10b021a 0x7c0e8811308ba))) (q (q (w 0x564179851b029e 0x3fc2f581610aa2 0x58222ec32f01ba 0x49a0cdc0750336) (w 0x7c215412781ba 0x574215c2f305e2 0x44a28dc36d06e2 0x56c0b0814d01b6)) (q (w 0x112c27181d08aa3 0x37428d83a48897 0x75a154c2a9065a 0x49c2c38045007e) (w 0xfe06e845b0652 0x7b41b982c309b9 0x49c2b38587002e 0x132c13680dd0652)))) (q (q (q (w 0x15e42d540178706 0xccc22e8341031e 0xe1c1c184cb002e 0xd7409b8544802f) (w 0xb341698470824f 0x49c272854c831f 0xb842b041278756 0x5c13682a885c3)) (q (w 0xe0c219847e802f 0x39c0b44017802e 0x5e1c580168553 0x1102199c34506c9) (w 0x104c24b445b819e 0xb0c238441389d2 0x70c291445d8572 0x44a271c39506c2))) (q (q (w 0x92c2b544e98672 0x118a125c3ab078a 0x27c27740a98152 0x70e2b581c309ca) (w 0x11c2185c3570615 0x13d411d82af855e 0x92c1b084df09fa 0xd340d6856b05da)) (q (w 0x7b40cb82368477 0xbbc17880210bde 0x8617383410632 0x116a0cbc3950475) (w 0x38c179423b8b8a 0x8dc0f641e383c6 0xd0417882ef01c6 0x92e106830f05ce)))))))) (q (q (q (q (q (q (q (w 0x7740b9825106d1 0xbc417783ad0272 0xd042a683af06e6 0x171425583270956) (w 0xbb6289845682e7 0x115a11dc3830475 0x17040d4434d8116 0x4e412e824c8353)) (q (w 0x171425581730316 0x92c26041398706 0xe2c23f4173862a 0x13040d480a88317) (w 0xf4053808f032e 0x2ec29f40a98316 0x13e40ca85770362 0x2a41f584768177))) (q (q (w 0x9b40c580bb090a 0x4e411d80a70b8a 0x7dc18540a98706 0x17141c184928177) (w 0xabc1e340a98152 0xd1c25181b906b6 0xeac27e83bf0692 0x46c17841398732)) (q (w 0xdac1b6854d02e2 0x14d408dc3250682 0x161408941718316 0xbc411b84468317) (w 0xd042a6837305de 0xc642cf4197864a 0xce01980ae8353 0x119a0d0c17b0341)))) (q (q (q (w 0x52c03b423b8532 0x2ee19180ba80ef 0x16ca125c39d0b09 0xc941e0424d8646) (w 0x9c417483a8855f 0xafc1dd82a106de 0x1392185c53b06d6 0xf4056432389c6)) (q (w 0x143c04f81b886d7 0x52c1c981bf01fa 0x14d41b682ae813f 0x6ee0dd851681fb) (w 0x5b20dfc2d50385 0x3742c3416d834e 0xe405841c386da 0x9b419880fc855f))) (q (q (w 0xe4e00b817081fb 0x8dc1b1835909c9 0xbbc07181ed04b2 0xd0418c82e70352) (w 0xfe01f84408353 0x67409c85630945 0xbc40ab855e8273 0x14141b683410a9a)) (q (w 0xc9c1e7819d05c2 0x8de22b81ed8756 0xbb6048808f05d9 0x10541ec8497046d) (w 0x121405482ed0502 0x3f425583930272 0x7b60f684aa846f 0xacc13781d90555))))) (q (q (q (q (w 0x136422084f305ca 0xfe40f7840d06a6 0x115c19b816d07ea 0x1304074825d03da) (w 0x12ac11b82c90b6a 0x4e424283ab0152 0x13020ecc0fd0726 0x5ce18a81730646)) (q (w 0xeac27181bb07a9 0x3a41eb827e8377 0x5cc0dd84c103e2 0xe4c09c848504da) (w 0x6a4260417381fa 0x5cc22b8091050a 0xe4c09c848504da 0x15320b9c20d01fa))) (q (q (w 0x3a40b684570aae 0xb242da84c103e2 0xeac05481d902e6 0x3f41c98139090a) (w 0xe4c09384aa82db 0x49e07e816d08ee 0xeac17081c30a09 0xfa0b9c3bd033a)) (q (w 0x11dc0b984570472 0xfe07e839302da 0x16d426081f10825 0x5cc22b803f0592) (w 0x12140b68477024e 0xe4c05480fd0272 0x1464049403f8756 0x27a03bc14b00ee)))) (q (q (q (w 0xd7c12140938796 0x10e204fc2e70636 0x1ac22440fd889a 0x3a41e94127886a) (w 0xdfc006826a8273 0x13d4146814d0572 0x5941b084e50226 0xb9c18d809f0486)) (q (w 0x10fa04fc38d0756 0x4e404f822100d6 0x6fc19a81a70122 0x9ec093843701fa) (w 0x67c054826d076e 0x150c1c683a70756 0xfe01f81710126 0xd6c1b281290791))) (q (q (w 0x117427282d304a6 0xfc1a085b709fa 0x5e1c1801702e2 0x2aa01fc1b702f1) (w 0xb1c1ff406b836a 0x7413c40918576 0x17a2049c1eb0a4a 0xff204fc2b90586)) (q (w 0x44a054c2e7063a 0x340e840fd8252 0x49e0f581e50016 0xd92019c08d0065) (w 0x712046c349022e 0xc22088c10f0222 0xb342da41398552 0x5b601e846a82cb)))))) (q (q (q (q (q (w 0x3a422241718956 0x3a40f8844482e7 0x33c21d4179862a 0x129418b81f102e6) (w 0x5ce2e1801708e6 0x113a010c1a90041 0x6542bb808500ba 0x120c067838508f6)) (q (w 0x66401084b102e6 0x5c2e184b50682 0x4a428b81a08043 0xf241b2808d02f6) (w 0x27c12982d306b6 0xeac2db84fd058a 0x170c1db802109da 0xb8c1d14021802e))) (q (q (w 0xd8c09584e50236 0x65c04f825306d2 0x841a0832509e2 0x175a010c5c3002e) (w 0x16dc194809f04a6 0x170c00b83b709da 0x4640dc40218042 0xd8c1ad809e810b)) (q (w 0x13b42db825d064e 0x842e18017076e 0x23609d81128043 0x73a01ac0350ad9) (w 0x46109820f0022 0x4660f7827d0271 0x16f208dc00703a9 0xa410c412b80f2)))) (q (q (q (w 0xa641434139843e 0xa44143413b85a2 0xd5c2b2417384c2 0x9e40958270832b) (w 0x65e15c85928257 0x2ba0ccc24906c9 0x7f419e419d806e 0x34003800f03a2)) (q (w 0x14320cfc2990016 0xe5c09d41a1872e 0xe0c1c2847a8277 0x1244017846e8353) (w 0x6d609385dc805f 0x6de07185530a49 0x4cc01d81c70209 0x45608a81cc820b))) (q (q (w 0x81a0dcc4c90aa1 0xb4429641bb848a 0x70e1488270837f 0x132a0e2c2cb0059) (w 0x1e413a41c78042 0x6c4015854680f3 0x1ec0ad402b8296 0x65610081948363)) (q (w 0x73628581df0b79 0x64a0ecc2d90515 0x8042674193807a 0x9942c641ed8736) (w 0x99414f858c83fb 0x8bc0e7420783be 0x8360a28108839f 0x1e20fdc1fb0679))))) (q (q (q (q (w 0x1cc139407983c2 0x17415641e184ca 0x8860f285c6841f 0x20a117c1310225) (w 0x48c11742378006 0x8be0bd836906ce 0x65211cc5c508fd 0xd0c25941958736)) (q (w 0x812137c1270487 0x12ca13ec491005e 0x11c2ca4285868a 0xd6c16e81a0850f) (w 0x65618c81948343 0x8da145c3970a71 0x73c10842378012 0x4c428641cf8426))) (q (q (w 0x4c61d583c70a7a 0x12bc0d0809f0b6d 0x27e1e684b70042 0xd9c1e183b30af1) (w 0x5ec08b80fc8423 0x79c027823c81fb 0xe740ff846c809f 0x52c0bd815a822f)) (q (w 0x5ec030855882f7 0x1524205405f80be 0x17c1bf817f0302 0x17e0a582e7073a) (w 0xb9c07b859d0225 0x1740ba406180be 0x1761ce80610296 0x384178812302bd)))) (q (q (q (w 0x18402e84e901ef 0x52c173839d00be 0x44c135855c80bb 0x10ac1a2822902be) (w 0x38c0f182f1040a 0xcac07c81d30006 0xb9c1ce8307060a 0x17e1aa805d0296)) (q (w 0x7c215811703a1 0xb9c07080f705e6 0x74200fc05d0296 0x38c030c2f30a4a) (w 0xc1c18280f903a6 0xe7402f805d05ce 0xd54182405f86aa 0x18407181d301ef))) (q (q (w 0x1861ce82e700ba 0x3e61ce820308d9 0x3de173839d01ed 0x7a400383d10315) (w 0x7c0e980e305e6 0x18402e814b073a 0x3dc10082e701f2 0x29200fc31900be)) (q (w 0x3841a7405d8766 0x4f426483fa80bf 0x52c28c850680c3 0x3e609382ee81ef) (w 0x45e25a80170979 0x2c2091c1df0509 0xcc06a413d80d2 0xe5c0df4033806a))))))) (q (q (q (q (q (q (w 0xadc15e8470806b 0x5d604081b681ab 0x7ea0bdc2670389 0x6bc030417f8532) (w 0x60607e822e80c3 0x64a02ec37300b9 0xc44261418b862a 0x7741214193895a)) (q (w 0x5961d88164836f 0x12220e2c0dd0419 0xc5c23c41e7879a 0x7740cf41e9895a) (w 0xbe40bf81950476 0x67e1c1848a82ff 0xb61cb82d10059 0x562038c0710b99))) (q (q (w 0xddc02e84c9022a 0xf241e3830106c2 0x45601084b880bb 0x11e20fdc2cf0a41) (w 0x10cc23c42018042 0x83619884ac8407 0x110c0bc829b097d 0x80e10682030a86)) (q (w 0x80e10183210985 0x80e1018537090d 0x8361c182ad096d 0x2600485d10411) (w 0x105c240832703c5 0x117c22981f900d2 0x142c15b82c106f2 0x18c2d282210012)))) (q (q (q (w 0x132c1c184b7053e 0xadc29540098406 0x109c25b406984c6 0x82610184cb0706) (w 0x134c0b381a50791 0x2b4105830307ba 0x82401882150052 0x77c0048069049e)) (q (w 0x12dc14f808f05f2 0x12fc10184cb0706 0x1a4127847c8013 0x12dc14f800903be) (w 0x2610184cb0706 0xa61c280dd0901 0xe1424083290389 0x59e2698166815b))) (q (q (w 0x71610183830995 0x6f6043808f0379 0xf1a023c047067d 0x1262104c3b105b6) (w 0x71425b4215819e 0x98c00e850a8453 0x9440ff845f082e 0x1bc023821f043a)) (q (w 0x6dc0ef80a9054a 0x11e12e81e8803b 0x5441da82630b5d 0x92c126811308be) (w 0x6dc09182e7073a 0xa7c2ea845e8247 0x77c0db804700d2 0x7a418781c5096e))))) (q (q (q (q (w 0x11e23c83130986 0x402091c1230451 0xc40a8c3db07d2 0x2ec12880e70436) (w 0x2ee034845e8063 0x364221808f0062 0x2a40ef801d036e 0x5fc25f81c5096e)) (q (w 0x11c23c8123090e 0x12dc0db80ba803b 0x7600e81f7038a 0xc613182b709ed) (w 0x2ee151807b0441 0x116421781a70209 0x30425680cd090e 0x77c23c8047016a))) (q (q (w 0x125406c857d0306 0x33c2f181b1042a 0x78410184cb0192 0xdbc151807b04f2) (w 0x52205ac4f706fa 0xba41b341058252 0x44413a810506ca 0xd6c06683c909b6)) (q (w 0x58c12982a305a6 0xc405d845f00f6 0x10842aa4031817a 0x121c07b814b012e) (w 0xb0403d82930062 0x30422c80cf016a 0x1ec05a82c1042a 0x9a42ad40318452)))) (q (q (q (w 0x17a04bc29d012a 0xff425b405f83ca 0x8e2014c3830052 0x50c04640b58742) (w 0x16f400a83fc811b 0xf8c00840bb86f2 0x2f602480de8023 0x6a424084eb0bc1)) (q (w 0x2d605a847f0702 0x94c1e480fd06c9 0xb0c25d82d306b6 0x13741a0854d0572) (w 0x13e405a40c18756 0xe0c25782bf070a 0xf74269857281bf 0x12fa055c0890156))) (q (q (w 0x12fa06fc0df0702 0x12341e680c18182 0x140c2bf40df81be 0x2b207bc4c90372) (w 0x3bc07b40ad8042 0x14540f884c301e6 0x110c04780ad01ce 0x75a079c0210062)) (q (w 0xa405e844b00e6 0x3b407984ad065e 0xa60568021026a 0x9c07980d70959) (w 0x2b4010802901ee 0x3ac07880f68053 0x840568029090e 0x153c01584168053)))))) (q (q (q (q (q (w 0x121c0a584c90a06 0x121c0a585468057 0x107c0f981da815b 0x106c01982ff05fa) (w 0xa0420a841107ca 0x54c0de812f0592 0x19405680e70942 0x1fc22980310886)) (q (w 0x130c09284870296 0x121c0d7814b0a5e 0xac23c8047021e 0x39c28e81008067) (w 0xdc061842e817b 0x110c23c80d9017a 0x15fa01bc0470062 0xdc0ae40c380e6))) (q (q (w 0xde0a580f50186 0xfcc0028207082d 0x2f401e84ad006e 0xcc061815d01b2) (w 0x11c01580ad01ea 0x52c018844308f2 0x132a002c27b090e 0x1624380050a6e)) (q (w 0x12fc0a585310ae9 0xac03081768057 0x162438005097e 0xa7c25684d506d5) (w 0x110c14884bf011e 0x1442015c0630062 0xce0d981ab0992 0x69401980ab08b1)))) (q (q (q (w 0xce03180310886 0x1401981c902b5 0x76402f800a8067 0x22412384590356) (w 0x18c01584d7010e 0xae0d280310886 0x6cc0d584c90b35 0xf410684ac806f)) (q (w 0x17e04484d5015e 0xac02f803708b1 0xae0d280310886 0x110c0ce80d1085d) (w 0x12fc04784d50062 0x69401884430056 0x38c0e481608057 0x53c01580c3082e))) (q (q (w 0xcc1b8837b06fa 0x1182015c00508f2 0x105c0f5827505c6 0xce061837d029e) (w 0xc7400e40378a62 0xd4416f83c8803b 0x134c20c858105fa 0x62c0bc83e9097e)) (q (w 0xb7c145405f81d2 0x134c01884430b02 0x1464263810107d2 0x12b401e815d01b2) (w 0x292030c0310886 0xf7420785ad03de 0x23c0a880e7015e 0x130c1738061097e))))) (q (q (q (q (w 0x81c256803d00be 0xc42218037082e 0x57406c81890a32 0x11c015803302b6) (w 0xce0618479000a 0x98401982910059 0x2400e84c28067 0x1401980310886)) (q (w 0xe5402e81188013 0x16b414080e70592 0xf74269840f02d2 0x130c17380c708d6) (w 0x24256803d02f2 0x12fc047802b08f2 0xc422180050066 0xb9c18c859c800b))) (q (q (w 0x7616e85708013 0x86200fc01f0169 0x940b7402b83f2 0x1fc05a4025804e) (w 0x8a401480048067 0xc42214005897e 0xde2a1843a8053 0x11e0a7807302bd)) (q (w 0x57a02ec35f0b71 0xf0c26d837705d6 0x186005811a80bf 0xb7426882490a19) (w 0xb5c093407f872e 0x1fc048813104e2 0x8423a839704c2 0x2260f5853280ff)))) (q (q (q (w 0xa4423a83810401 0x11e2048c5c508ee 0x11dc048807f0702 0xe0c239407f8b8a) (w 0x1fe03f85c508ee 0x24615281df0255 0x2961ae85cf0789 0x2d203ac0750169)) (q (w 0x70410440ab829e 0x2f606d80b4815b 0x2d2061c1590169 0x64405a40c782ba) (w 0x1ee03d80b481af 0x2d206dc15f0169 0x54c04140e382c2 0x1b603680b48107))) (q (q (w 0x2d2039c0730169 0x52c05a40818102 0x3ce0a680b481d7 0x2d207ac18d0169) (w 0x38405a40dd81ba 0x3960a980e481c3 0x2d207bc1570169 0x149c05a4105884a)) (q (w 0x44627280b4821f 0x2d208cc5530169 0x168405a411b851e 0x4962f180b48247) (w 0x2d2094c1530b79 0x119405a412b8bca 0x4c62b780b4825f 0x2d209ac19b0169))))))))) (q (q (q (q (q (q (q (w 0x1dc05a41438a36 0x5260f180b480ef 0x2d20a5c1750169 0x167405a414d83fa) (w 0x5460a98236829f 0x2d20abc5310169 0x54c05d40318062 0xa601480b48177)) (q (w 0x2d2002c0050169 0x54c0e64047808e 0x2600480b482b3 0x24202fc05f0169) (w 0xc84258409182a6 0xe409e40b5896a 0xda411882f6827b 0x3d406d41538686))) (q (q (w 0x83c14440f581e6 0x115415e82b7001a 0x1c0e9813a82b7 0xaf40ad81f50016) (w 0x4ee1308455056e 0xe5c1d882d70785 0x5e00b81c482b7 0x7741a1832705dd)) (q (w 0x57e2a184bc82bb 0x1bc14382a50455 0x246193809082c3 0x5a6119825100c1) (w 0x2440b0806f04c6 0x8d412280608123 0x77c1978429043a 0xa1c1318379054a)))) (q (q (q (w 0x246048816100de 0x58404881690245 0x74a048c06f04c6 0x97410f82190082) (w 0xa940488079064e 0xcea020c1df00de 0xd9a037c32703be 0x39400681070492)) (q (w 0x142c00a811f0106 0xdb41b7859905de 0x974193804103be 0x1e621382bd00d2) (w 0x93400a800d03a5 0x84200ac2e70152 0x16c1b3409184ba 0xc0c02080910096))) (q (q (w 0x77c193825d0416 0x1a415e8079002a 0x142a00ac06f084e 0x77c02480130176) (w 0x4ec1938427002a 0x56402184268027 0x104009800302a2 0x24c0414003864e)) (q (w 0x9c413c837904ca 0xc9c02081df0006 0x10c2e5800a8007 0x98c09481d502ba) (w 0x9c403e807106f2 0x4e001832703be 0x5600582510055 0xe00182c10025))))) (q (q (q (q (w 0x53419381d30675 0x4e2009c1df0006 0x46a00ac01504ae 0x4a015c14906f2) (w 0xc01581df002a 0x182001c069064e 0xa009c26504c6 0x1cc0634003853e)) (q (w 0xae0bc84a4802b 0x3a021c5c5022d 0x42007c4710642 0x1fa008c409042e) (w 0x37403f40498262 0x16e086807e8097 0x18603680ab018d 0x1a604a8099093d))) (q (q (w 0x1fa007c1b5001d 0x42c03f406d865a 0x1c6010841680df 0x108c20b81d10619) (w 0xe64056407180e2 0x1e6111826e80e7 0x1fa03ec13f00fd 0x51403f4083817a)) (q (w 0x24e194807e8123 0x1fa04ac31f00fd 0x4dc03f4099828e 0x116022807e8153) (w 0x1fa056c0ed00fd 0x3c403f40bb81de 0x1fe084807e817b 0x392063c0ff01f5)))) (q (q (q (w 0xe0c20340dd81fe 0xbbc192849f00e2 0x105c0eb81d10682 0x127c072c38100e3) (w 0x12c17940ed864a 0x3941c8849e81df 0xe0424f40e581da 0x1c6076807109fe)) (q (w 0x3ba063c12d018d 0x79417b40ed8126 0x9840e140ef8686 0xda404881e681e3) (w 0x96403c83430952 0x8942538021095a 0xa7c15e81e501e2 0x2441b440fb861e))) (q (q (w 0x64c1e6848f01ff 0x96403c8343022a 0xaf40f280f1044a 0xc5c188830f053e) (w 0x89403c40fb81f6 0x10b404c836880f3 0x5541f88353055e 0x9642208493030a)) (q (w 0x132c07f810780c6 0x3e41b984690776 0x3bc1a180d90096 0x1e4260831504b2) (w 0x88c18780fb0956 0xa8c15e81e5044a 0xda207dc2a1053e 0x9641a180910126)))))) (q (q (q (q (q (w 0x374019805681ff 0x32c02b401b8036 0x6c17a84690032 0x4f420e82fa8033) (w 0xd94228810506a2 0x50402a811d0242 0x10b412c823d0032 0x5e424281f101f6)) (q (w 0x12ac151844101fe 0x3c425e84c1053e 0xd0c15082bd03ca 0x8fc008401981a2) (w 0x61c05c8213056a 0x132c1f384190806 0xa341ef83dd07c2 0x8b403180f70162))) (q (q (w 0xf40f8849d098a 0xad412080108037 0x100c05c827f0426 0xf741f083e7081e) (w 0x460f880b107be 0x115c04380e7007d 0xfbc0b880af0202 0x10040e7840507ca)) (q (w 0x4403380650002 0x7542658023030e 0x9dc1dd836f04ca 0x374075801b06ea) (w 0x3ec136822d01b2 0x124c0f8849d098a 0x5e4242803d0032 0xa7c25582a30882)))) (q (q (q (w 0x79407884bd0982 0x42000c2a1057a 0xeec03184cb030e 0x417a84e108d2) (w 0x134028805308a2 0x9b4116804f047a 0x130424e84c501f6 0xaf40f280f1097a)) (q (w 0x12ac01e80190926 0xa841518441053e 0x61a1825b00b2 0xb2416a834d0999) (w 0x34c27082268023 0x4412a8055023a 0x412c8343047a 0x110401e8179090a))) (q (q (w 0x12f426081f10546 0x12ac15e81e501e2 0x61508019053e 0x12c1dd81070995) (w 0xbdc1b9846901b2 0x88c1a1809301f2 0xaf40f282a3044a 0x64150829f0956)) (q (w 0x110a000c0790002 0x7ac08740198042 0x8e03683a48037 0x662019c04b0255) (w 0x8cc052403f848a 0xd1c14683bb0222 0x20c02d404d8756 0x9e05680270226))))) (q (q (q (q (w 0x13e04a80bb0671 0x1c005800d01c9 0x6842db82c30572 0x8601080df00a3) (w 0xc3415f81fb024d 0xda2029c291032e 0x156049834500fa 0x15e0cf8383013d)) (q (w 0x841e683850061 0xb4401685da8063 0x2240384059872e 0x98401680970166) (w 0x17a032c291006a 0xd9c01f812f0772 0x194069808d070a 0xf0c05f82c10766))) (q (q (w 0x91412485bb0a52 0xd40b9802d00b2 0xe5c13082910276 0x125201fc05705a2) (w 0x196010805f8702 0x31421740318062 0xf9424b85c908b2 0x23c141841507b2)) (q (w 0x130c01f80df03e2 0xf72033c021079a 0x11ac045806d8b4e 0x13842df812680f3) (w 0x1ce03981c1044e 0xe402a825f085d 0x1cc22c8079007a 0x15c12a80e1068a)))) (q (q (q (w 0x130c01f80df03e2 0x121c1c28021079a 0xe61e6802100ce 0xf403183850065) (w 0x1164045807900d6 0x121c01c82c905aa 0x12b400c81f100ce 0xc401083cd0986)) (q (w 0x8402f803f01be 0x117a00cc0570006 0xc618c81950936 0x814122812d0861) (w 0xbc248846f0062 0xf242da81650632 0xf3400c802106aa 0xb44169827c8063))) (q (q (w 0x8a200cc0190062 0x841e680190006 0x92402c401980ca 0x98414881730792) (w 0x842a5403185a2 0xd6c0e583328067 0xb402c81ad0376 0x98414881730062)) (q (w 0xcc00c82d1072e 0xe141c080048063 0x1600c80210062 0x1c2010c02700fd) (w 0x1e006800b000e 0x15ec02e82d104f9 0xd2c1b2400b800a 0x30a006c00704b2))))))) (q (q (q (q (q (q (w 0xd942da811f06ee 0x5041aa825305a6 0x6b40a0800d01ae 0x59400c83850016) (w 0xca002c00506aa 0x1c2002c0050006 0x2a4010805b008a 0x24c03a813501ea)) (q (w 0x1a005c04b00c2 0x1762006c5bb0412 0x12c0a9800704a6 0x56c00340198126) (w 0xf42010c1a1009a 0xbc063402781e6 0xec4003402f88de 0xb441cb85bb078e))) (q (q (w 0x841ae8110800f 0x1422010c3970ba6 0xc6130829700f6 0x132a019c38b0969) (w 0xa6c01980530712 0x3c00084708067 0x3e0e384bc8003 0x10f2019c3890066)) (q (w 0x1714019403982be 0x16ec1ad80848067 0x1161858202807f 0xba019c0050065) (w 0xc64129805d007e 0xcc013402f84fa 0x13c07681270226 0xe6c1738009032a)))) (q (q (q (w 0xa5428040098066 0x222013c0050996 0x14c013403f8102 0x9c002800e804f) (w 0x53c0d1400f808a 0x2e01980930016 0x2a013c0050881 0xedc067812501e6)) (q (w 0x12c08c80e3001e 0x139a005c03300f6 0xc400d801d00d2 0xcc01c82a704c2) (w 0x3a418a81028037 0x13040c3803b0266 0x3340178451085a 0x12ac00781a70192))) (q (q (w 0x9ec06784930082 0x2c002801b09f6 0x2ac00a400b804e 0x56019803e801f) (w 0x127c0dd8181008d 0x1c1cb802d02e6 0x24c0778009003a 0x5413080030096)) (q (w 0xcc00284bd0522 0x26019800e800f 0x52c02d858300fd 0x12c00480930122) (w 0x44a007c4930066 0xdb415880b7029e 0x150406a801308e2 0x115c0c785bb001a))))) (q (q (q (q (w 0x6e01981a5034e 0x3cc0be851f01b5 0x44c06a80130562 0xd9c1ae835b0032) (w 0x10b404c825f00aa 0x12ac0b383dd0b92 0x2c0018007011e 0x24c02580ef0036)) (q (w 0x140078033000a 0x62c06c8008800f 0x6940b583f707da 0x26c05180e90b76) (w 0xd40168059010e 0x2c053816305f2 0x98400184ab000e 0x1425e8291002a))) (q (q (w 0x5ec097838e801f 0x7b406a800104e6 0xa4400784c10736 0xcc00284bd04c2) (w 0x130413d802e8003 0x1c005800102f2 0x600280030956 0x1fc03780fd0049)) (q (w 0x2840384007817a 0xa440df8015013a 0x1ec03b400b873e 0x1400084850882) (w 0x24c003400f8066 0x1240048157093e 0x424280eb0096 0x12f2003c033000a)))) (q (q (q (w 0x1400084850016 0x22c036816c8013 0x794006400b83e2 0x115c11381c109c2) (w 0x95407083450016 0x1c01e83990022 0x12ac00481f1001e 0x121400f84c10006)) (q (w 0x16a401980050002 0x132c01084bc8003 0xcc00084b5002e 0x1e00080368007) (w 0x1c004c0050969 0xcc0a140078002 0x3601980288017 0x302007c0330095))) (q (q (w 0x1c006801700a2 0x12d2003c007070e 0x46002800d870e 0x4414d80050005) (w 0x8a2001c0010536 0x4e00080118086 0x3c000800b0045 0xac257400b8126)) (q (w 0x4198800c801f 0x2c00640158026 0x2e0098001002a 0x360008387001d) (w 0x5400683870169 0xc00280130016 0x1212003c0070002 0x1e00380050b8a)))))) (w 0x241c380050021 0x1c29b80030002 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2608772 : (runProg 5 (evenMask 217) (s2608772,get4 s2608772 0) p2608772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h64 h80 h81 h92 h112 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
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
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2608772 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1808,Z3641,(R (R u1 Z18 1) u5 5)⟩,⟨Z505,(R (R (R Z2193 u41 41) u44 44) u59 59),Z4048,Z505⟩,⟨(R Z1013 u28 28),Z2626,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u85 Z1488 85),(R u58 (R u57 Z2947 57) 58),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u37 (R Z1888 u5 5) 37),Z3830,(R u65 Z71 65)⟩,⟨Z558,(R u112 Z2261 112),Z4099,Z558⟩,⟨(R u85 Z1110 85),(R u120 Z2678 120),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1547,Z3052,Z1547,Z1547⟩⟩,⟨⟨Z176,(R u37 Z1960 37),Z3937,Z176⟩,⟨(R u112 (R u80 Z810 80) 112),(R u112 Z2368 112),Z4151,(R u112 (R u80 Z810 80) 112)⟩,⟨(R u120 Z1223 120),(R u120 (R u114 Z2790 114) 120),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u127 Z1598 127),(R (R Z3210 u122 122) u128 128),(R u127 Z1598 127),(R u127 Z1598 127)⟩⟩,⟨⟨(R u65 Z447 65),(R u121 Z2093 121),Z3987,(R u65 Z447 65)⟩,⟨(R u114 Z927 114),(R u127 Z2428 127),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u127 Z2850 127),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z1753,Z3436,Z1753,Z1753⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1815,Z3665,(R u65 Z25 65)⟩,⟨Z518,Z2218,Z4067,Z518⟩,⟨(R Z1037 u92 92),Z2644,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1527,(R u58 (R u57 Z2953 57) 58),Z1527,Z1527⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1895 101),Z3875,(R u65 Z118 65)⟩,⟨(R (R Z587 u16 16) u44 44),(R u112 Z2266 112),Z4107,(R (R Z587 u16 16) u44 44)⟩,⟨(R u85 Z1157 85),(R u120 (R u114 Z2686 114) 120),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1580,(R (R (R Z3104 u92 92) u122 122) u128 128),Z1580,Z1580⟩⟩,⟨⟨Z183,(R u101 Z1996 101),Z3943,Z183⟩,⟨(R u112 (R u80 Z816 80) 112),Z2382,Z4159,(R u112 (R u80 Z816 80) 112)⟩,⟨Z1229,(R u120 Z2794 120),Z1229,Z1229⟩,⟨(R u80 Z1635 80),(R (R u127 Z3261 127) u128 128),(R u80 Z1635 80),(R u80 Z1635 80)⟩⟩,⟨⟨Z471,(R u121 Z2106 121),Z4003,Z471⟩,⟨Z945,(R u114 Z2579 114),Z945,Z945⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R u120 Z2911 120) u128 128),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R u114 Z1757 114),Z3508,(R u114 Z1757 114),(R u114 Z1757 114)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1842 u44 44),Z3721,(R u1 Z39 1)⟩,⟨Z531,(R u112 Z2250 112),Z4074,Z531⟩,⟨(R u85 Z1062 85),Z2655,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1537,(R u121 Z3028 121),Z1537,Z1537⟩⟩,⟨⟨Z141,(R u101 Z1932 101),Z3919,Z141⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z2325,Z4117,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1170 85),(R u120 Z2690 120),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u127 Z1586 127),(R u127 (R u121 Z3143 121) 127),(R u127 Z1586 127),(R u127 Z1586 127)⟩⟩,⟨⟨Z288,(R u120 Z2043 120),Z3958,Z288⟩,⟨(R u112 (R u80 Z823 80) 112),(R u127 (R u112 Z2414 112) 127),(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,⟨(R u121 Z1274 121),Z2806,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3322,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z492,(R Z2164 u122 122),Z4021,Z492⟩,⟨Z970,(R (R u114 Z2589 114) u122 122),Z970,Z970⟩,⟨(R Z1389 u92 92),(R u121 Z2938 121),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z1773,Z3569,Z1773,Z1773⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1865,Z3784,(R u65 Z66 65)⟩,⟨Z547,(R u112 Z2254 112),Z4084,Z547⟩,⟨(R u85 Z1106 85),(R u120 (R u114 Z2674 114) 120),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1542,(R u127 (R u121 Z3038 121) 127),Z1542,Z1542⟩⟩,⟨⟨Z159,(R u101 Z1937 101),Z3928,Z159⟩,⟨(R Z697 u16 16),(R u112 Z2358 112),Z4126,(R Z697 u16 16)⟩,⟨(R u120 Z1217 120),(R u101 (R u85 Z2736 85) 101),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u127 Z1592 127),Z3193,(R u127 Z1592 127),(R u127 Z1592 127)⟩⟩,⟨⟨Z353,(R u120 (R u112 Z2051 112) 120),Z3979,Z353⟩,⟨Z883,Z2421,Z883,Z883⟩,⟨(R (R Z1336 u92 92) u122 122),(R u120 Z2839 120),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z1712,Z3339,Z1712,Z1712⟩⟩,⟨⟨Z500,(R Z2169 u122 122),Z4032,Z500⟩,⟨Z982,Z2594,Z982,Z982⟩,⟨Z1393,(R u121 Z2942 121),Z1393,Z1393⟩,⟨Z1798,Z3578,Z1798,Z1798⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1811,Z3656,(R u65 Z19 65)⟩,⟨Z506,(R (R (R Z2194 u41 41) u44 44) u59 59),Z4054,Z506⟩,⟨(R Z1014 u28 28),Z2630,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1500,(R u58 (R u57 Z2949 57) 58),Z1500,Z1500⟩⟩,⟨⟨Z88,(R u101 Z1889 101),Z3854,Z88⟩,⟨Z559,(R u112 Z2262 112),Z4100,Z559⟩,⟨(R u85 Z1111 85),(R u120 Z2679 120),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1550,(R (R Z3099 u122 122) u128 128),Z1550,Z1550⟩⟩,⟨⟨Z177,(R u37 Z1961 37),Z3938,Z177⟩,⟨(R u80 Z811 80),(R u112 Z2369 112),Z4152,(R u80 Z811 80)⟩,⟨(R u120 Z1224 120),(R u120 (R u114 Z2791 114) 120),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u127 Z1599 127),(R (R u127 Z3258 127) u128 128),(R u127 Z1599 127),(R u127 Z1599 127)⟩⟩,⟨⟨Z459,(R u121 Z2096 121),Z3993,Z459⟩,⟨(R u114 Z929 114),(R u112 (R u80 Z2474 80) 112),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨Z1341,(R (R u120 Z2906 120) u128 128),Z1341,Z1341⟩,⟨(R u114 Z1754 114),Z3437,(R u114 Z1754 114),(R u114 Z1754 114)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1817,Z3689,(R u65 Z27 65)⟩,⟨Z519,Z2219,Z4068,Z519⟩,⟨(R Z1039 u92 92),Z2645,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1530,(R u58 (R u57 Z2956 57) 58),Z1530,Z1530⟩⟩,⟨⟨(R u65 Z128 65),(R u101 (R Z1904 u69 69) 101),Z3881,(R u65 Z128 65)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u112 Z2267 112),Z4111,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1159 85),(R u114 Z2687 114),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1582,(R u127 (R u121 Z3132 121) 127),Z1582,Z1582⟩⟩,⟨⟨Z188,(R u101 Z1998 101),Z3945,Z188⟩,⟨(R u112 (R u80 Z819 80) 112),(R u112 Z2409 112),Z4165,(R u112 (R u80 Z819 80) 112)⟩,⟨(R u121 Z1265 121),(R u120 Z2795 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u80 Z1640 80),(R (R u127 Z3262 127) u128 128),(R u80 Z1640 80),(R u80 Z1640 80)⟩⟩,⟨⟨Z472,Z2112,Z4006,Z472⟩,⟨Z967,(R u114 Z2583 114),Z967,Z967⟩,⟨(R (R Z1366 u28 28) u59 59),(R u121 Z2935 121),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R u114 Z1758 114),Z3510,(R u114 Z1758 114),(R u114 Z1758 114)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1843 u44 44),Z3722,(R u65 Z63 65)⟩,⟨Z541,Z2251,Z4076,Z541⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2656,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1538,(R u121 Z3029 121),Z1538,Z1538⟩⟩,⟨⟨Z149,(R u101 Z1933 101),Z3920,Z149⟩,⟨(R u80 Z592 80),Z2329,Z4119,(R u80 Z592 80)⟩,⟨Z1199,(R u120 Z2692 120),Z1199,Z1199⟩,⟨Z1587,(R u127 (R u121 Z3144 121) 127),Z1587,Z1587⟩⟩,⟨⟨Z289,(R u120 (R u112 Z2045 112) 120),Z3959,Z289⟩,⟨(R u80 Z824 80),(R u127 (R u112 Z2416 112) 127),(R u80 Z824 80),(R u80 Z824 80)⟩,⟨Z1288,(R (R Z2830 u56 56) u63 63),Z1288,Z1288⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3327,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z495,(R Z2166 u122 122),Z4023,Z495⟩,⟨Z972,(R (R u114 Z2591 114) u122 122),Z972,Z972⟩,⟨(R Z1390 u92 92),(R u121 Z2939 121),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z1782,Z3572,Z1782,Z1782⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1867,Z3789,(R u65 Z67 65)⟩,⟨Z551,(R u112 Z2255 112),Z4090,Z551⟩,⟨(R u85 Z1107 85),(R u114 Z2675 114),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1543,(R u121 Z3039 121),Z1543,Z1543⟩⟩,⟨⟨Z160,(R u101 Z1939 101),Z3929,Z160⟩,⟨(R u80 Z710 80),Z2361,Z4128,(R u80 Z710 80)⟩,⟨(R u120 Z1218 120),(R u101 (R u85 Z2742 85) 101),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u127 Z1595 127),(R (R Z3205 u122 122) u128 128),(R u127 Z1595 127),(R u127 Z1595 127)⟩⟩,⟨⟨(R u80 Z396 80),(R u112 Z2052 112),Z3981,(R u80 Z396 80)⟩,⟨Z920,(R u127 Z2424 127),Z920,Z920⟩,⟨(R (R Z1337 u92 92) u122 122),(R u127 (R u120 Z2840 120) 127),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R Z1737 u50 50),Z3341,(R Z1737 u50 50),(R Z1737 u50 50)⟩⟩,⟨⟨Z501,Z2170,Z4039,Z501⟩,⟨(R Z983 u81 81),(R (R Z2615 u49 49) u59 59),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u85 Z1475 85),(R u121 Z2943 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z1799,Z3579,Z1799,Z1799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1813,Z3660,(R u65 Z21 65)⟩,⟨Z507,(R (R Z2195 u44 44) u59 59),Z4062,Z507⟩,⟨(R Z1015 u28 28),Z2641,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1513,(R u58 (R u57 Z2950 57) 58),Z1513,Z1513⟩⟩,⟨⟨(R u65 Z116 65),(R u101 Z1891 101),Z3861,(R u65 Z116 65)⟩,⟨Z560,Z2264,Z4103,Z560⟩,⟨Z1129,(R u120 (R u114 Z2684 114) 120),Z1129,Z1129⟩,⟨Z1553,(R (R (R Z3100 u92 92) u122 122) u128 128),Z1553,Z1553⟩⟩,⟨⟨Z181,(R u101 Z1985 101),Z3940,Z181⟩,⟨(R u112 (R u80 Z812 80) 112),(R u112 Z2371 112),Z4156,(R u112 (R u80 Z812 80) 112)⟩,⟨(R u120 Z1226 120),(R u120 (R u114 Z2792 114) 120),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1600,(R (R u127 Z3259 127) u128 128),Z1600,Z1600⟩⟩,⟨⟨Z460,(R u121 Z2100 121),Z3995,Z460⟩,⟨(R Z930 u81 81),(R (R u112 Z2482 112) u128 128),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R u120 Z2909 120) u128 128),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u114 Z1755 114),Z3439,(R u114 Z1755 114),(R u114 Z1755 114)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1818,Z3708,(R u65 Z32 65)⟩,⟨Z521,Z2220,Z4069,Z521⟩,⟨(R Z1041 u92 92),Z2646,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1532,(R u127 (R u121 Z3026 121) 127),Z1532,Z1532⟩⟩,⟨⟨(R u65 Z129 65),Z1905,Z3915,(R u65 Z129 65)⟩,⟨(R (R Z589 u28 28) u44 44),(R u112 Z2268 112),Z4112,(R (R Z589 u28 28) u44 44)⟩,⟨(R u85 Z1166 85),(R u114 Z2688 114),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u127 Z1583 127),(R u121 Z3137 121),(R u127 Z1583 127),(R u127 Z1583 127)⟩⟩,⟨⟨Z247,(R (R Z2035 u48 48) u56 56),Z3949,Z247⟩,⟨(R u112 (R u80 Z821 80) 112),(R u127 (R u112 Z2411 112) 127),(R u112 (R u80 Z821 80) 112),(R u112 (R u80 Z821 80) 112)⟩,⟨(R u121 Z1268 121),(R u114 Z2797 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z1654 u92 92) u128 128),(R u64 Z3277 64),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩⟩,⟨⟨Z488,Z2117,Z4011,Z488⟩,⟨Z968,(R u114 Z2586 114),Z968,Z968⟩,⟨(R (R Z1367 u25 25) u59 59),(R u121 Z2936 121),(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨Z1760,Z3512,Z1760,Z1760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1854,Z3724,(R u65 Z64 65)⟩,⟨Z542,Z2252,Z4077,Z542⟩,⟨(R u85 Z1103 85),Z2657,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1539,(R u127 (R u121 Z3036 121) 127),Z1539,Z1539⟩⟩,⟨⟨Z155,(R u101 Z1934 101),Z3922,Z155⟩,⟨(R Z615 u92 92),Z2339,Z4121,(R Z615 u92 92)⟩,⟨Z1213,Z2693,Z1213,Z1213⟩,⟨(R u127 Z1588 127),(R u121 Z3150 121),(R u127 Z1588 127),(R u127 Z1588 127)⟩⟩,⟨⟨Z293,(R u112 Z2048 112),Z3961,Z293⟩,⟨(R u21 (R u1 Z836 1) 21),(R u127 (R u112 Z2418 112) 127),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1309 u25 25) u28 28),(R u127 (R u120 Z2837 120) 127),(R (R Z1309 u25 25) u28 28),(R (R Z1309 u25 25) u28 28)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3328,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z497,(R Z2167 u122 122),Z4024,Z497⟩,⟨Z979,(R (R u114 Z2592 114) u122 122),Z979,Z979⟩,⟨(R Z1391 u92 92),(R u121 Z2940 121),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z1796,Z3574,Z1796,Z1796⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1868,Z3792,(R u65 Z69 65)⟩,⟨Z554,(R u112 Z2256 112),Z4097,Z554⟩,⟨(R u85 Z1108 85),(R u114 Z2676 114),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1544,(R u121 Z3040 121),Z1544,Z1544⟩⟩,⟨⟨Z161,Z1957,Z3930,Z161⟩,⟨Z724,(R u112 Z2366 112),Z4130,Z724⟩,⟨Z1219,(R u101 (R u85 Z2745 85) 101),Z1219,Z1219⟩,⟨Z1596,(R (R Z3206 u122 122) u128 128),Z1596,Z1596⟩⟩,⟨⟨(R u65 Z434 65),(R u120 (R u112 Z2054 112) 120),Z3983,(R u65 Z434 65)⟩,⟨(R u114 Z924 114),(R u127 Z2425 127),(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u127 (R u120 Z2841 120) 127),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u114 Z1750 114),Z3432,(R u114 Z1750 114),(R u114 Z1750 114)⟩⟩,⟨⟨Z503,Z2188,Z4045,Z503⟩,⟨(R Z985 u81 81),(R (R Z2616 u49 49) u59 59),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u85 Z1481 85),(R u121 Z2944 121),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z1800,Z3616,Z1800,Z1800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1814,Z3661,(R u65 Z23 65)⟩,⟨Z512,Z2217,Z4063,Z512⟩,⟨Z1027,Z2642,Z1027,Z1027⟩,⟨Z1516,(R u58 (R u57 Z2952 57) 58),Z1516,Z1516⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1892 101),Z3866,(R u65 Z117 65)⟩,⟨Z565,Z2265,Z4104,Z565⟩,⟨(R u85 Z1156 85),(R u120 (R u114 Z2685 114) 120),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1559,(R (R (R Z3101 u92 92) u122 122) u128 128),Z1559,Z1559⟩⟩,⟨⟨Z182,(R u101 Z1995 101),Z3941,Z182⟩,⟨(R u112 (R u80 Z813 80) 112),Z2372,Z4157,(R u112 (R u80 Z813 80) 112)⟩,⟨(R u120 Z1227 120),(R u120 Z2793 120),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R u127 Z3260 127) u128 128),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩⟩,⟨⟨Z470,(R u121 Z2102 121),Z3997,Z470⟩,⟨Z936,(R u121 (R u114 Z2516 114) 121),Z936,Z936⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R u120 Z2910 120) u128 128),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z1756,Z3452,Z1756,Z1756⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z1839 u44 44),Z3716,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z522,Z2221,Z4072,Z522⟩,⟨(R u85 Z1060 85),Z2647,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1533,(R u121 Z3027 121),Z1533,Z1533⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1906 37),Z3916,(R u65 Z130 65)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 Z2304 101),Z4114,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1168 85),(R u114 Z2689 114),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1584,(R u121 Z3138 121),Z1584,Z1584⟩⟩,⟨⟨Z286,(R u112 Z2042 112),Z3954,Z286⟩,⟨(R u112 (R u80 Z822 80) 112),(R u112 Z2413 112),(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,⟨(R u121 Z1271 121),(R u114 Z2798 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3321,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z489,(R (R Z2139 u41 41) u44 44),Z4013,Z489⟩,⟨Z969,(R (R u114 Z2588 114) u122 122),Z969,Z969⟩,⟨(R Z1388 u92 92),(R u121 Z2937 121),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z1765,Z3515,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1855,Z3763,(R u65 Z65 65)⟩,⟨Z546,Z2253,Z4082,Z546⟩,⟨(R u85 Z1104 85),Z2667,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1541,(R u127 (R u121 Z3037 121) 127),Z1541,Z1541⟩⟩,⟨⟨Z158,(R u101 Z1936 101),Z3924,Z158⟩,⟨Z660,(R u112 Z2356 112),Z4122,Z660⟩,⟨(R u120 Z1215 120),(R u37 (R u21 Z2716 21) 37),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1591,Z3158,Z1591,Z1591⟩⟩,⟨⟨(R Z294 u69 69),(R u120 Z2049 120),Z3978,(R Z294 u69 69)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u127 Z2420 127),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1331,(R u120 Z2838 120),Z1331,Z1331⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3335,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨Z499,(R Z2168 u122 122),Z4031,Z499⟩,⟨Z980,(R (R u114 Z2593 114) u122 122),Z980,Z980⟩,⟨(R Z1392 u92 92),(R u121 Z2941 121),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z1797,Z3577,Z1797,Z1797⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1870,Z3821,(R u65 Z70 65)⟩,⟨Z556,(R u112 Z2260 112),Z4098,Z556⟩,⟨(R u85 Z1109 85),(R u114 Z2677 114),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1545,(R u121 Z3041 121),Z1545,Z1545⟩⟩,⟨⟨Z175,(R u37 Z1959 37),Z3933,Z175⟩,⟨(R u80 Z756 80),(R u112 Z2367 112),Z4131,(R u80 Z756 80)⟩,⟨(R u120 Z1221 120),(R u101 (R u85 Z2746 85) 101),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u127 Z1597 127),(R (R Z3207 u122 122) u128 128),(R u127 Z1597 127),(R u127 Z1597 127)⟩⟩,⟨⟨(R u65 Z441 65),(R u120 (R u112 Z2057 112) 120),Z3985,(R u65 Z441 65)⟩,⟨(R u114 Z925 114),(R u127 Z2427 127),(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R Z1339 u122 122),(R u127 Z2849 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u114 Z1752 114),Z3433,(R u114 Z1752 114),(R u114 Z1752 114)⟩⟩,⟨⟨Z504,(R (R (R Z2191 u41 41) u44 44) u59 59),Z4047,Z504⟩,⟨Z989,(R (R Z2618 u49 49) u59 59),Z989,Z989⟩,⟨(R u85 Z1482 85),(R (R u121 Z2945 121) u122 122),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z1801,Z3635,Z1801,Z1801⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2608772 ok2608772)
