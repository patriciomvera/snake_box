import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2743026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 57349) (lf 57349)) (node (lf 999886538786652302) (lf 125356405981236) (lf 999886538786652302) (lf 999886538786652302)) (lf 581699) (lf 6510338081)) (node (node (lf 92918464454791) (lf 3309887) (lf 92918464454791) (lf 92918464454791)) (node (lf 96218610196615) (lf 136354743648356) (lf 96218610196615) (lf 96218610196615)) (lf 647245) (lf 62129454227497)) (node (node (lf 15944596496403) (lf 3244397) (lf 15944596496403) (lf 15944596496403)) (lf 8707709976289488437388) (lf 62128917192777) (lf 13503521126143666798638)) (node (node (lf 88520954912905) (lf 10201423896) (lf 88520954912905) (lf 88520954912905)) (lf 103366241058964) (lf 16711753881) (lf 7986798647))) (node (node (node (lf 2483200005) (lf 3522841) (lf 2483200005) (lf 2483200005)) (node (lf 10805813401) (lf 136351656640566) (lf 10805813401) (lf 10805813401)) (lf 13490495621) (lf 107598678076773038304280644)) (node (node (lf 9887797121270329483268) (lf 3490121) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26940786663433) (lf 1794243) (lf 136904835915945)) (node (node (lf 99516339626117) (lf 3375481) (lf 99516339626117) (lf 99516339626117)) (lf 1450033) (lf 132506252353681) (lf 7583965233)) (node (node (lf 120407060603027) (lf 131951865233436) (lf 120407060603027) (lf 120407060603027)) (lf 4094124083) (lf 68725987057755) (lf 8389501021))) (node (node (node (lf 2617319431) (lf 3408169) (lf 2617319431) (lf 2617319431)) (node (lf 55528894308389) (lf 16643981379) (lf 55528894308389) (lf 55528894308389)) (lf 98530627489893313900199942) (lf 1062977070777794724)) (node (node (lf 9961593105863934074886) (lf 3359067) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1044931881915957384) (lf 13758931085) (lf 893035)) (node (node (lf 47832446984211) (lf 3309953) (lf 47832446984211) (lf 47832446984211)) (lf 132503030833321) (lf 1810581) (lf 974965)) (node (node (lf 103914386186389) (lf 11274616867) (lf 103914386186389) (lf 103914386186389)) (lf 11658900734477227950124) (lf 123709890863261) (lf 8389599345))) (node (node (node (lf 13356032135) (lf 3391797) (lf 13356032135) (lf 13356032135)) (node (lf 810742502202318980) (lf 14362173526) (lf 810742502202318980) (lf 810742502202318980)) (lf 44535120453701) (lf 1044962122311188646)) (node (node (lf 7674638247921714299016) (lf 3490145) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094042157) (lf 16040730831) (lf 139104396091621)) (node (node (lf 6715326495144419672198) (lf 131951059927056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550856883) (lf 1843415) (lf 2056403)) (node (node (lf 52231030431771) (lf 13087604776) (lf 52231030431771) (lf 52231030431771)) (lf 9298010295745849426076) (lf 12913148743045081579550) (lf 3391749)))) (node (node (node (node (lf 1204357) (lf 3522835) (lf 1204357) (lf 1204357)) (node (lf 18144022437905) (lf 136351522422836) (lf 18144022437905) (lf 18144022437905)) (lf 1630403) (lf 12986944728738600452128)) (node (node (lf 92918464454789) (lf 3195205) (lf 92918464454789) (lf 92918464454789)) (node (lf 127004935774343) (lf 136354877866086) (lf 127004935774343) (lf 127004935774343)) (lf 745551) (lf 66528037642313)) (node (node (lf 29139004497941) (lf 3211631) (lf 29139004497941) (lf 29139004497941)) (lf 3288719375) (lf 101553901283135817486237712) (lf 16175194319)) (node (node (lf 1269787) (lf 138548666662936) (lf 1269787) (lf 1269787)) (lf 11437260579116744491030) (lf 6241869851) (lf 2040040))) (node (node (node (lf 9463472261) (lf 3391773) (lf 9463472261) (lf 9463472261)) (node (lf 10805780625) (lf 14362001475) (lf 10805780625) (lf 10805780625)) (lf 125907840311429) (lf 128108474425509)) (node (node (lf 95118293082253) (lf 3244363) (lf 95118293082253) (lf 95118293082253)) (lf 10920940888539839889416) (lf 7315529805) (lf 132506789388457)) (node (node (lf 6641530511650192507012) (lf 3473785) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62125695672361) (lf 1728595) (lf 132507192107185)) (node (node (lf 837756402579759250) (lf 92369580261406) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685107379) (lf 53332555702301) (lf 139104127525053))) (node (node (node (lf 4764917767) (lf 3162411) (lf 4764917767) (lf 4764917767)) (node (lf 88253503491431971867082756) (lf 117661166649416) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 113812943986823) (lf 108203214782563847118798918)) (node (node (lf 96217938927759) (lf 3244381) (lf 96217938927759) (lf 96217938927759)) (lf 876589) (lf 8707854109071898083468) (lf 1941739)) (node (node (lf 84023517546408279781031942) (lf 9663963152) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16174686377) (lf 65427317907527) (lf 1007735)) (node (node (lf 103914654638229) (lf 13422362659) (lf 103914654638229) (lf 103914654638229)) (lf 16980091067) (lf 16980353181) (lf 211114555015280))) (node (node (node (lf 22541666164743) (lf 3359031) (lf 22541666164743) (lf 22541666164743)) (node (lf 1368103) (lf 138552827412566) (lf 1368103) (lf 1368103)) (lf 12101424440460528091144) (lf 62129454243941)) (node (node (lf 1204243) (lf 3391845) (lf 1204243) (lf 1204243)) (lf 7315234853) (lf 16040845519) (lf 139104396091565)) (node (node (lf 1253401) (lf 86871619387416) (lf 1253401) (lf 1253401)) (lf 33538661720085) (lf 15101255881) (lf 1728691)) (node (node (lf 86441664369572614550798358) (lf 125355600674856) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1432179320012849182) (lf 15101321375) (lf 3358983)))) (node (node (node (node (lf 1597587) (lf 3211543) (lf 1597587) (lf 1597587)) (node (lf 53328528777233) (lf 109963377180726) (lf 53328528777233) (lf 53328528777233)) (lf 55530505183301) (lf 15101304993)) (node (node (lf 92919001391241) (lf 3342661) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875298439) (lf 16643981419) (lf 127005875298439) (lf 127005875298439)) (lf 12175328519692063703106) (lf 132506789404901)) (node (node (lf 10182836931262867980292) (lf 3309935) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 7449600047) (lf 123709085573265) (lf 16040911023)) (node (node (lf 50029859659795) (lf 98966515908636) (lf 50029859659795) (lf 50029859659795)) (lf 11437512784544503480342) (lf 104576584825608357357961242) (lf 13946297033705294348346))) (node (node (node (lf 10000375941) (lf 3522847) (lf 10000375941) (lf 10000375941)) (node (lf 303139) (lf 15301640259) (lf 303139) (lf 303139)) (lf 47834058006599) (lf 130307766132933)) (node (node (lf 112710479093893) (lf 3178833) (lf 112710479093893) (lf 112710479093893)) (lf 128104447402149) (lf 7315628109) (lf 136905372803273)) (node (node (lf 47830433718291) (lf 3195259) (lf 47830433718291) (lf 47830433718291)) (lf 11879702697) (lf 1761491) (lf 132507057856721)) (node (node (lf 1286173) (lf 109961766567966) (lf 1286173) (lf 1286173)) (lf 16845856923) (lf 15101305051) (lf 1139548160517701820))) (node (node (node (lf 10134560903) (lf 3309867) (lf 10134560903) (lf 10134560903)) (node (lf 125905692598437) (lf 13422649416) (lf 125905692598437) (lf 125905692598437)) (lf 127007486173319) (lf 108203214782563847118569510)) (node (node (lf 927837190414786694) (lf 3244383) (lf 927837190414786694) (lf 927837190414786694)) (lf 10994736881380318609442) (lf 7449747535) (lf 1941613)) (node (node (lf 118209782161559) (lf 9664225296) (lf 118209782161559) (lf 118209782161559)) (lf 3691421747) (lf 12618104422856248672278) (lf 1007715)) (node (node (lf 8117414157133615939732) (lf 15435874339) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12685058205) (lf 53332690034775) (lf 3195139))) (node (node (node (lf 22541666164741) (lf 3522871) (lf 22541666164741) (lf 22541666164741)) (node (lf 56628540153895) (lf 15772418144) (lf 56628540153895) (lf 56628540153895)) (lf 110514274869385) (lf 66528037642343)) (node (node (lf 82814444134824463330082835) (lf 3539301) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12685025453) (lf 53331750412361) (lf 130307497500845)) (node (node (lf 10330320810210796666888) (lf 100065759117336) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363716796102272647188) (lf 16711868569) (lf 8121131061)) (node (node (lf 122606352326807) (lf 136350717116456) (lf 122606352326807) (lf 122606352326807)) (lf 12617908384) (lf 14967038159) (lf 3244301)))) (node (node (node (node (lf 1409359877) (lf 3408153) (lf 1409359877) (lf 1409359877)) (node (lf 10805829785) (lf 126456051843126) (lf 10805829785) (lf 10805829785)) (lf 11953940561512599404548) (lf 15504023779)) (node (node (lf 7379454317793297612932) (lf 3342663) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1035927981531652230) (lf 136355548954736) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1925325) (lf 136905372803303)) (node (node (lf 12147925139) (lf 3539313) (lf 12147925139) (lf 12147925139)) (lf 11745419407) (lf 123709085556881) (lf 7584211053)) (node (node (lf 10404369013426501148690) (lf 117658213859356) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12282282134) (lf 14967070875) (lf 2056411))) (node (node (node (lf 13221798021) (lf 3211559) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 876611) (lf 1351717) (lf 1351717)) (lf 47833655336967) (lf 1062977070778040516)) (node (node (lf 918828892453732493) (lf 3408215) (lf 918828892453732493) (lf 918828892453732493)) (lf 792726454291169416) (lf 14832771277) (lf 9150666052579048063176)) (node (node (lf 30238247673863) (lf 3441021) (lf 30238247673863) (lf 30238247673863)) (lf 16174686383) (lf 14430134419) (lf 1085498367919587504)) (node (node (lf 85837127663781805736230924) (lf 126454441230366) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570860085) (lf 14832853149) (lf 2048238))) (node (node (node (lf 11208351879) (lf 3244337) (lf 11208351879) (lf 11208351879)) (node (lf 99517413499013) (lf 138551887888456) (lf 99517413499013) (lf 99517413499013)) (lf 8486430125394151096454) (lf 128108608413863)) (node (node (lf 82209907356971112272592904) (lf 3375457) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1532079) (lf 5302181903) (lf 68726792429645)) (node (node (lf 100615985488007) (lf 123154966773776) (lf 100615985488007) (lf 100615985488007)) (lf 3691405331) (lf 14967038103) (lf 811059)) (node (node (lf 1302559) (lf 16912449571) (lf 1302559) (lf 1302559)) (lf 16980091037) (lf 53332689936415) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 3162431) (lf 40133852274697) (lf 40133852274697)) (node (lf 88858040197222780681601030) (lf 126459138850916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13490495625) (lf 66527500754985)) (node (node (lf 10403111059) (lf 3506535) (lf 10403111059) (lf 10403111059)) (lf 15906218149) (lf 53331750395977) (lf 9298226494919463764140)) (node (node (lf 1261025489527685128) (lf 117657945423896) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103366241173668) (lf 2040009) (lf 8121147495)) (node (node (lf 8191075032088930599054) (lf 13087703092) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1441952) (lf 8265145767599913156766) (lf 3260687))))) (node (node (node (node (node (lf 155655) (lf 3358995) (lf 155655) (lf 155655)) (node (lf 1318945) (lf 126455917625396) (lf 1318945) (lf 1318945)) (lf 680003) (lf 6510321745)) (node (node (lf 110510650499207) (lf 3350935) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005338443943) (lf 138553766936676) (lf 127005338443943) (lf 127005338443943)) (lf 630851) (lf 66527500738633)) (node (node (lf 29138736029715) (lf 3309933) (lf 29138736029715) (lf 29138736029715)) (lf 1433647) (lf 53331750363153) (lf 16175194343)) (node (node (lf 10805780629) (lf 15771828248) (lf 10805780629) (lf 10805780629)) (lf 1499191) (lf 1117015867253129368) (lf 7986667575))) (node (node (node (lf 4630683653) (lf 3244315) (lf 4630683653) (lf 4630683653)) (node (lf 10805813393) (lf 138550679928886) (lf 10805813393) (lf 10805813393)) (lf 125907571875973) (lf 107598678076773038304280612)) (node (node (lf 9887797121271134789636) (lf 3539273) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 26940786647049) (lf 1053962173398220994) (lf 128108608430249)) (node (node (lf 10537312389) (lf 3408249) (lf 10537312389) (lf 10537312389)) (lf 26941189333009) (lf 8855446076609906966728) (lf 111225344864161882050265136)) (node (node (lf 120409073885339) (lf 136349911810076) (lf 120409073885339) (lf 120409073885339)) (lf 4228341787) (lf 53332555816989) (lf 8389500989))) (node (node (node (lf 4764803079) (lf 3457321) (lf 4764803079) (lf 4764803079)) (node (lf 55528088969221) (lf 16644595832) (lf 55528088969221) (lf 55528088969221)) (lf 98531217785703672605851654) (lf 1892455)) (node (node (lf 9961593105864873598982) (lf 3391835) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1044931881915941000) (lf 15906611405) (lf 909419)) (node (node (lf 47830836371463) (lf 83572547584016) (lf 47830836371463) (lf 47830836371463)) (lf 11879686289) (lf 120960373522580) (lf 958563)) (node (node (lf 103914386186381) (lf 12080021539) (lf 103914386186381) (lf 103914386186381)) (lf 11658900734476825231388) (lf 139103322218653) (lf 8389599329))) (node (node (node (lf 7305658333200028598407) (lf 3473717) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1026915284316102788) (lf 15772336214) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 40136939708425) (lf 1071984270166769830)) (node (node (lf 7674638256168252850316) (lf 3514795) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288702989) (lf 14966972615) (lf 132507057823949)) (node (node (lf 7895918115861830975622) (lf 136349106503696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282388627) (lf 1761481) (lf 2056371)) (node (node (lf 52228882882575) (lf 109962437656616) (lf 52228882882575) (lf 52228882882575)) (lf 34638576148511) (lf 15101321435) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 1597573) (lf 1597573)) (node (lf 53328528793625) (lf 138550545711156) (lf 53328528793625) (lf 53328528793625)) (lf 1728707) (lf 15101321437)) (node (node (lf 110510650499205) (lf 3227973) (lf 110510650499205) (lf 110510650499205)) (node (lf 100617059360903) (lf 138553901154406) (lf 100617059360903) (lf 100617059360903)) (lf 876623) (lf 66528037642281)) (node (node (lf 29138736029701) (lf 3244399) (lf 29138736029701) (lf 29138736029701)) (lf 7449485359) (lf 101553901350691461298487312) (lf 16175194287)) (node (node (lf 17044376608787) (lf 86871887822876) (lf 17044376608787) (lf 17044376608787)) (lf 11437512784544503578662) (lf 6376087635) (lf 2056315))) (node (node (node (lf 10000343173) (lf 3490077) (lf 10000343173) (lf 10000343173)) (node (lf 15100813465) (lf 14362894422) (lf 15100813465) (lf 15100813465)) (lf 15369543813) (lf 130307497681093)) (node (node (lf 112710479126669) (lf 3293515) (lf 112710479126669) (lf 112710479126669)) (lf 10920940892388331929608) (lf 5436448781) (lf 136904835899593)) (node (node (lf 1237015) (lf 3506553) (lf 1237015) (lf 1237015)) (lf 62125695639569) (lf 6107619411) (lf 132507192074449)) (node (node (lf 981886983952629915) (lf 98966650126366) (lf 981886983952629915) (lf 981886983952629915)) (lf 12685107355) (lf 68725987057693) (lf 139105000063196))) (node (node (node (lf 4765048839) (lf 3195179) (lf 4765048839) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 123158724870216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 127008023060679) (lf 108203214782563847118798886)) (node (node (lf 113810124972175) (lf 3277149) (lf 113810124972175) (lf 113810124972175)) (lf 385059) (lf 1695823) (lf 1958123)) (node (node (lf 100615582834835) (lf 92368640737296) (lf 100615582834835) (lf 100615582834835)) (lf 16174686353) (lf 52232641372183) (lf 974947)) (node (node (lf 103914386137229) (lf 14362001443) (lf 103914386137229) (lf 103914386137229)) (lf 139100906021045) (lf 139103053652125) (lf 211114555015264))) (node (node (node (lf 40133852209159) (lf 3408183) (lf 40133852209159) (lf 40133852209159)) (node (lf 30239724216359) (lf 125359358771296) (lf 30239724216359) (lf 30239724216359)) (lf 12101532526851584983048) (lf 66527500755045)) (node (node (lf 1543675923) (lf 3424613) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 14966972559) (lf 132507057627309)) (node (node (lf 18143619768341) (lf 10200834072) (lf 18143619768341) (lf 18143619768341)) (lf 11363464594523139899412) (lf 16711950551) (lf 137454121795762)) (node (node (lf 86441664369572614550798350) (lf 126455112319016) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1432179320012783646) (lf 14967070935) (lf 3383707)))) (node (node (node (node (lf 106662426886276) (lf 3227927) (lf 106662426886276) (lf 106662426886276)) (node (lf 53328528744465) (lf 117659958689846) (lf 53328528744465) (lf 53328528744465)) (lf 55530236715013) (lf 1013431976714698912)) (node (node (lf 110512261177481) (lf 3211591) (lf 110512261177481) (lf 110512261177481)) (node (lf 819750800968704134) (lf 16644923512) (lf 819750800968704134) (lf 819750800968704134)) (lf 1695949) (lf 136904835916005)) (node (node (lf 99516071190675) (lf 3342703) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 132505178595473) (lf 16040714415)) (node (node (lf 50031738740763) (lf 100066027552796) (lf 50031738740763) (lf 50031738740763)) (lf 12282380454) (lf 14967087323) (lf 2072827))) (node (node (node (lf 11074117765) (lf 3227941) (lf 11074117765) (lf 11074117765)) (node (lf 319523) (lf 15302418532) (lf 319523) (lf 319523)) (lf 56630151028807) (lf 130307766132901)) (node (node (lf 112711552966797) (lf 3211601) (lf 112711552966797) (lf 112711552966797)) (lf 128104984289447) (lf 7315496973) (lf 136905372803241)) (node (node (lf 17044108140551) (lf 3219847) (lf 17044108140551) (lf 17044108140551)) (lf 97318524493969) (lf 1794259) (lf 132507057856689)) (node (node (lf 85837127537679366701088780) (lf 117658348077086) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1126003273486450842) (lf 139103322218715) (lf 139104060407996))) (node (node (node (lf 11208302727) (lf 3326251) (lf 11208302727) (lf 11208302727)) (node (lf 99517145063557) (lf 15772221512) (lf 99517145063557) (lf 99517145063557)) (lf 127008023044231) (lf 108203214782563297027211302)) (node (node (lf 927837191354310790) (lf 3277151) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433773) (lf 5436465167) (lf 68727060930661)) (node (node (lf 100615985488019) (lf 13087408144) (lf 100615985488019) (lf 100615985488019)) (lf 3959857203) (lf 12618104419007622332438) (lf 1007699)) (node (node (lf 8117414157133615939724) (lf 1925155) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 16980091061) (lf 53332690034719) (lf 3227907))) (node (node (node (lf 40133852209157) (lf 3506491) (lf 40133852209157) (lf 40133852209157)) (node (lf 56627600613383) (lf 131956428636256) (lf 56627600613383) (lf 56627600613383)) (lf 14027399367) (lf 62129454243913)) (node (node (lf 10134659219) (lf 3359079) (lf 10134659219) (lf 10134659219)) (lf 15906250925) (lf 62127843434569) (lf 9298240007368016167116)) (node (node (lf 10330320810210796666888) (lf 10201096216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363716799950764670996) (lf 1843401) (lf 8389566565)) (node (node (lf 122606352326799) (lf 138549740404776) (lf 122606352326799) (lf 122606352326799)) (lf 1540272) (lf 122609976598687) (lf 3326221)))) (node (node (node (node (lf 2483101701) (lf 3424537) (lf 2483101701) (lf 2483101701)) (node (lf 10805829777) (lf 12214689846) (lf 10805829777) (lf 10805829777)) (lf 13758963909) (lf 1053968771944571074)) (node (node (lf 1155085) (lf 3375433) (lf 1155085) (lf 1155085)) (node (lf 1384489) (lf 138554572243056) (lf 1384489) (lf 1384489)) (lf 1695939) (lf 132506789404873)) (node (node (lf 99516071190661) (lf 3391859) (lf 99516071190661) (lf 99516071190661)) (lf 16040452263) (lf 132505178579089) (lf 7584211025)) (node (node (lf 87421711769747) (lf 123155772080156) (lf 87421711769747) (lf 87421711769747)) (lf 100617260679318) (lf 16846119067) (lf 2056379))) (node (node (node (lf 7231862348606289805445) (lf 3227943) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 1925187) (lf 29140078370853) (lf 29140078370853)) (lf 56629748359175) (lf 1062977070778040484)) (node (node (lf 918828892453707908) (lf 3473751) (lf 918828892453707908) (lf 918828892453707908)) (lf 1044931881915957412) (lf 15906513101) (lf 8855486620552901755048)) (node (node (lf 47830433718279) (lf 3539325) (lf 47830433718279) (lf 47830433718279)) (lf 132503030849681) (lf 14698569875) (lf 1085498367919390896)) (node (node (lf 88521223397525) (lf 131951999451166) (lf 88521223397525) (lf 88521223397525)) (lf 33538661785629) (lf 15101305037) (lf 2048222))) (node (node (node (lf 13355835527) (lf 3260721) (lf 13355835527) (lf 13355835527)) (node (lf 125906229502117) (lf 123159664394326) (lf 125906229502117) (lf 125906229502117)) (lf 8486466154191170060422) (lf 131407143297191)) (node (node (lf 82209907429036952849072136) (lf 3408225) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 128655344124076) (lf 7449862223) (lf 68726792429613)) (node (node (lf 118208171532423) (lf 125353990062096) (lf 118208171532423) (lf 118208171532423)) (lf 12282405043) (lf 14430036119) (lf 679987)) (node (node (lf 52229017165851) (lf 98967321215016) (lf 52229017165851) (lf 52229017165851)) (lf 139100905971885) (lf 52232909938719) (lf 3293443))) (node (node (node (lf 40134926016521) (lf 3211583) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811084653856798556166) (lf 15301697636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15638077641) (lf 57731273269289)) (node (node (lf 12013756563) (lf 3539303) (lf 12013756563) (lf 12013756563)) (lf 12684992653) (lf 62127843418185) (lf 1957999)) (node (node (lf 1261025489527668744) (lf 123155503644696) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103366241173652) (lf 1646745) (lf 8121147479)) (node (node (lf 999887088878043286) (lf 109963242962996) (lf 999887088878043286) (lf 999887088878043286)) (lf 12617908384) (lf 1843297) (lf 3326223))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391763) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 18144022470681) (lf 12080472116) (lf 18144022470681) (lf 18144022470681)) (lf 811075) (lf 6510321697)) (node (node (lf 92919001325703) (lf 3547567) (lf 92919001325703) (lf 92919001325703)) (node (lf 100616656707719) (lf 15435915366) (lf 100616656707719) (lf 100616656707719)) (lf 745549) (lf 66527500738601)) (node (node (lf 29139004465171) (lf 3342701) (lf 29139004465171) (lf 29139004465171)) (lf 3288719399) (lf 62127843385361) (lf 132507192058063)) (node (node (lf 10805780617) (lf 131951596797976) (lf 10805780617) (lf 10805780617)) (lf 34638307680295) (lf 1794139) (lf 2039929))) (node (node (node (lf 4630814725) (lf 3277083) (lf 4630814725) (lf 4630814725)) (node (lf 123705863938193) (lf 13422362691) (lf 123705863938193) (lf 123705863938193)) (lf 15369609413) (lf 107598678058756990325784612)) (node (node (lf 86321394720901) (lf 3162443) (lf 86321394720901) (lf 86321394720901)) (lf 10920688686960707141640) (lf 1679437) (lf 136905372803301)) (node (node (lf 12147990677) (lf 3424633) (lf 12147990677) (lf 12147990677)) (lf 62125695688745) (lf 8265082710607389065360) (lf 132507192107241)) (node (node (lf 120407194820755) (lf 138548935098396) (lf 120407194820755) (lf 120407194820755)) (lf 8254873627) (lf 68725718605853) (lf 8389369917))) (node (node (node (lf 4764852231) (lf 3506473) (lf 4764852231) (lf 4764852231)) (node (lf 55528894341157) (lf 16912449603) (lf 55528894341157) (lf 55528894341157)) (lf 98531217821735768159698950) (lf 57731273252903)) (node (node (lf 87420906365063) (lf 3539291) (lf 87420906365063) (lf 87420906365063)) (lf 385069) (lf 14832738445) (lf 876643)) (node (node (lf 47832447049751) (lf 85771570872336) (lf 47832447049751) (lf 47832447049751)) (lf 16174686381) (lf 1761367) (lf 958547)) (node (node (lf 121506572230797) (lf 12214255651) (lf 121506572230797) (lf 121506572230797)) (lf 12685107381) (lf 16980353229) (lf 8389533793))) (node (node (node (lf 1122313) (lf 3506485) (lf 1122313) (lf 1122313)) (node (lf 1026919682362613892) (lf 131955757547606) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 44535120437257) (lf 1071983720075411622)) (node (node (lf 7674638256168252850312) (lf 3539297) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315267629) (lf 16040714439) (lf 132507057823917)) (node (node (lf 7896026205551489900690) (lf 138548129792016) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 837769598330101906) (lf 2040023) (lf 1859795)) (node (node (lf 52231030431759) (lf 117659019165736) (lf 52231030431759) (lf 52231030431759)) (lf 34638307647519) (lf 15101321431) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3227925) (lf 1204359) (lf 1204359)) (node (lf 18143888220177) (lf 12214362166) (lf 18143888220177) (lf 18143888220177)) (lf 1859779) (lf 15101321425)) (node (node (lf 92919001325701) (lf 3260741) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875364007) (lf 16107044971) (lf 127005875364007) (lf 127005875364007)) (lf 745539) (lf 62129453998121)) (node (node (lf 29139004465157) (lf 3260783) (lf 29139004465157) (lf 29139004465157)) (lf 4228243495) (lf 132505178595529) (lf 132507191861423)) (node (node (lf 50029859676187) (lf 10469269532) (lf 50029859676187) (lf 50029859676187)) (lf 11437512784544503578646) (lf 6376087579) (lf 8389615707))) (node (node (node (lf 11074084997) (lf 3522845) (lf 11074084997) (lf 11074084997)) (node (lf 15100813457) (lf 15033172035) (lf 15100813457) (lf 15100813457)) (lf 8412634141899923931268) (lf 130307497681061)) (node (node (lf 112711552868493) (lf 3342667) (lf 112711552868493) (lf 112711552868493)) (lf 10920940892388331913224) (lf 6241755205) (lf 136904835899561)) (node (node (lf 17044108140563) (lf 3539321) (lf 17044108140563) (lf 17044108140563)) (lf 11216124826914795126824) (lf 5839151123) (lf 132507192074417)) (node (node (lf 981886983818403986) (lf 100066161770526) (lf 981886983818403986) (lf 981886983818403986)) (lf 16845873339) (lf 68725718491165) (lf 139105000063164))) (node (node (node (lf 79187223900077411688054791) (lf 3244331) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 99517413531813) (lf 125357748158536) (lf 99517413531813) (lf 99517413531813)) (lf 127007083520135) (lf 108202919607636519910162470)) (node (node (lf 113811198713999) (lf 3162463) (lf 113811198713999) (lf 113811198713999)) (lf 483375) (lf 5436465223) (lf 1925347)) (node (node (lf 100615985504407) (lf 98965710602256) (lf 100615985504407) (lf 100615985504407)) (lf 8855234388183685070992) (lf 12618104422856248672326) (lf 974931)) (node (node (lf 6936696433977169445004) (lf 15033172003) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100906021021) (lf 9298167940976811278492) (lf 3162371))) (node (node (node (lf 40134925950983) (lf 3473719) (lf 40134925950983) (lf 40134925950983)) (node (lf 56628003282983) (lf 126458870415456) (lf 56628003282983) (lf 56628003282983)) (lf 12101532530700077023240) (lf 57731273498697)) (node (node (lf 1812111379) (lf 3457381) (lf 1812111379) (lf 1812111379)) (lf 7315234829) (lf 16040714383) (lf 139104127590605)) (node (node (lf 13745439023113) (lf 92369177608216) (lf 13745439023113) (lf 13745439023113)) (lf 11363716799950764785700) (lf 16711868617) (lf 8389599349)) (node (node (lf 86441664369572614550765582) (lf 11275165736) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1432179319744348190) (lf 122610245099679) (lf 3178761)))) (node (node (node (node (lf 1089541) (lf 3277079) (lf 1089541) (lf 1089541)) (node (lf 88521357631633) (lf 123157516910646) (lf 88521357631633) (lf 88521357631633)) (lf 55530505150469) (lf 1859683)) (node (node (lf 110512261243017) (lf 3227975) (lf 110512261243017) (lf 110512261243017)) (node (lf 1035923583082487942) (lf 16912449643) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1679555) (lf 128108608659657)) (node (node (lf 99516339626131) (lf 3457393) (lf 99516339626131) (lf 99516339626131)) (lf 11879702671) (lf 132505178579145) (lf 8855513644349823500462)) (node (node (lf 10404369013426501156891) (lf 13087506460) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12282380438) (lf 16846135515) (lf 16980599003))) (node (node (node (lf 13221601413) (lf 3309861) (lf 13221601413) (lf 13221601413)) (node (lf 417827) (lf 15435874371) (lf 417827) (lf 417827)) (lf 43435608825863) (lf 128108474179749)) (node (node (lf 774704907479523460) (lf 3244369) (lf 774704907479523460) (lf 774704907479523460)) (lf 128104984289445) (lf 100344827939109294114897932) (lf 132506789159081)) (node (node (lf 30238650343447) (lf 3391869) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849705) (lf 1728659) (lf 132507057660081)) (node (node (lf 85837127663781805736280084) (lf 123155906297886) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1548349) (lf 123709890977949) (lf 16846282975))) (node (node (node (lf 13355786375) (lf 3178801) (lf 13355786375) (lf 13355786375)) (node (lf 125906229469349) (lf 131954818023496) (lf 125906229469349) (lf 125906229469349)) (lf 8486466157489772093634) (lf 131407277777095)) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (lf 1532077) (lf 6375989319) (lf 62129722662989)) (node (node (lf 118208171532435) (lf 109960827043856) (lf 118208171532435) (lf 118208171532435)) (lf 3557187603) (lf 12618104422856248573974) (lf 1007667)) (node (node (lf 8117414155484147122316) (lf 16107044899) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12684992669) (lf 53332690001999) (lf 3252619))) (node (node (node (lf 40134925950981) (lf 3244349) (lf 40134925950981) (lf 40134925950981)) (node (lf 56628540203047) (lf 136354475212896) (lf 56628540203047) (lf 56628540203047)) (lf 13490512009) (lf 62129454243881)) (node (node (lf 10403094675) (lf 3408231) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 44535523123217) (lf 8855504637150434525356)) (node (node (lf 1261025489527685140) (lf 13087473688) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 103915996995749) (lf 2040033) (lf 8389566517)) (node (node (lf 122606218043535) (lf 100067638165556) (lf 122606218043535) (lf 122606218043535)) (lf 1540256) (lf 14967038111) (lf 3162383)))) (node (node (node (node (lf 4630585349) (lf 3473689) (lf 4630585349) (lf 4630585349)) (node (lf 123705863954577) (lf 15772074038) (lf 123705863954577) (lf 123705863954577)) (lf 125907840344261) (lf 1876069)) (node (node (lf 15944059559941) (lf 3408201) (lf 15944059559941) (lf 15944059559941)) (node (lf 26940786663461) (lf 138555109113976) (lf 26940786663461) (lf 26940786663461)) (lf 1794255) (lf 132506789404841)) (node (node (lf 10268876933) (lf 3539315) (lf 10268876933) (lf 10268876933)) (lf 16040452239) (lf 132506252353737) (lf 7584210993)) (node (node (lf 102815008792731) (lf 125354795368476) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 9224371956933029675162) (lf 16846119099))) (node (node (node (lf 1105927) (lf 3309863) (lf 1105927) (lf 1105927)) (node (lf 55528357437477) (lf 16107044931) (lf 55528357437477) (lf 55528357437477)) (lf 56630687948871) (lf 1044961022799544484)) (node (node (lf 17043571204103) (lf 3490135) (lf 17043571204103) (lf 17043571204103)) (lf 8560081976655523119240) (lf 14027432077) (lf 9150634525732254580904)) (node (node (lf 47832447000599) (lf 3383707) (lf 47832447000599) (lf 47832447000599)) (lf 11879686313) (lf 1728661) (lf 1085498367650955440)) (node (node (lf 103914654638235) (lf 136350046027806) (lf 103914654638235) (lf 103914654638235)) (lf 68723570810925) (lf 16980386013) (lf 1949918))) (node (node (node (lf 11208417415) (lf 3326257) (lf 11208417415) (lf 11208417415)) (node (lf 125905692565637) (lf 125358687682646) (lf 125905692565637) (lf 125905692565637)) (lf 8486466157489704943750) (lf 1071984270166999238)) (node (node (lf 6493974569610265067656) (lf 3440993) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1417261) (lf 14027448519) (lf 110016382146554406048989228)) (node (node (lf 118209782210711) (lf 126453501706256) (lf 118209782210711) (lf 118209782210711)) (lf 12550840499) (lf 122609976533143) (lf 111830139851395718072385586)) (node (node (lf 52231030448159) (lf 100066832859176) (lf 52231030448159) (lf 52231030448159)) (lf 139100905971869) (lf 52232641437727) (lf 3326211))) (node (node (node (lf 40134926082057) (lf 3244351) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952352403462) (lf 15772450916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14027399305) (lf 66528037642341)) (node (node (lf 7748434236364146507923) (lf 3178861) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906349229) (lf 44535388905489) (lf 62129856897103)) (node (node (lf 88520954929289) (lf 125354526933016) (lf 88520954929289) (lf 88520954929289)) (lf 99517749035156) (lf 2039961) (lf 8121147447)) (node (node (lf 999887088878043278) (lf 117659824472116) (lf 999887088878043278) (lf 999887088878043278)) (lf 1597507) (lf 6510338141) (lf 3457297))))) (node (node (node (node (node (lf 1106053) (lf 3490067) (lf 1106053) (lf 1106053)) (node (lf 53328528793629) (lf 131953475846196) (lf 53328528793629) (lf 53328528793629)) (lf 1614019) (lf 6510223393)) (node (node (lf 110512261111943) (lf 3178821) (lf 110512261111943) (lf 110512261111943)) (node (lf 127005875314855) (lf 131956831289446) (lf 127005875314855) (lf 127005875314855)) (lf 647235) (lf 57731139051561)) (node (node (lf 15944596496389) (lf 3162479) (lf 15944596496389) (lf 15944596496389)) (lf 4228259887) (lf 62128917192721) (lf 132507192058031)) (node (node (lf 720660063086346376) (lf 136349643374616) (lf 720660063086346376) (lf 720660063086346376)) (lf 34638307581975) (lf 6376104027) (lf 1693419988264583272))) (node (node (node (lf 78582687194285503361908741) (lf 3293467) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 15100813469) (lf 13423370312) (lf 15100813469) (lf 15100813469)) (lf 13758931077) (lf 107598678076773038304034852)) (node (node (lf 112709673787525) (lf 3195211) (lf 112709673787525) (lf 112709673787525)) (lf 10920940892388331929636) (lf 5436448837) (lf 132506789388489)) (node (node (lf 12147925125) (lf 3449251) (lf 12147925125) (lf 12147925125)) (lf 26941055115281) (lf 8855378520966094717072) (lf 132507192107217)) (node (node (lf 120409073901723) (lf 10603487262) (lf 120409073901723) (lf 120409073901723)) (lf 94905178124558541550665754) (lf 68725987057741) (lf 114852565098911132447113276))) (node (node (node (lf 2617434119) (lf 3522857) (lf 2617434119) (lf 2617434119)) (node (lf 55528894275589) (lf 16913031292) (lf 55528894275589) (lf 55528894275589)) (lf 127007486189767) (lf 56631493189671)) (node (node (lf 96216999387271) (lf 3178845) (lf 96216999387271) (lf 96216999387271)) (lf 483373) (lf 15906480269) (lf 1007723)) (node (node (lf 47832446984199) (lf 86871082516496) (lf 47832446984199) (lf 47832446984199)) (lf 11879653521) (lf 52232641470535) (lf 958515)) (node (node (lf 88521223348365) (lf 1597475) (lf 88521223348365) (lf 88521223348365)) (lf 12685107357) (lf 14832738461) (lf 8121098337))) (node (node (node (lf 40133315338247) (lf 3522869) (lf 40133315338247) (lf 40133315338247)) (node (lf 1026919682631049348) (lf 136353804124246) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 12101532530700077023300) (lf 1908841)) (node (node (lf 7674638256168252833928) (lf 3375461) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094009381) (lf 13893165199) (lf 139104396091597)) (node (node (lf 7896026202252887867526) (lf 85772107743256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1482805) (lf 1761433) (lf 1859763)) (node (node (lf 86441664234464075638292494) (lf 123156577386536) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 1432179320012849198) (lf 15101321423) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 1597575) (lf 1597575)) (node (lf 53328528777241) (lf 13087719478) (lf 53328528777241) (lf 53328528777241)) (lf 1613893) (lf 15101321377)) (node (node (lf 110512261111941) (lf 3293509) (lf 110512261111941) (lf 110512261111941)) (node (lf 127005338427527) (lf 16108052592) (lf 127005338427527) (lf 127005338427527)) (lf 876635) (lf 66527500509225)) (node (node (lf 10182728842672787832836) (lf 3285391) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7449468967) (lf 132506252353743) (lf 16040911055)) (node (node (lf 32437673615379) (lf 92369446043676) (lf 32437673615379) (lf 32437673615379)) (lf 11437512780695877238806) (lf 8255135771) (lf 8255135803))) (node (node (node (lf 13221568645) (lf 3359007) (lf 13221568645) (lf 13221568645)) (node (lf 8264866511433774596240) (lf 15033983072) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1630279) (lf 125909316706469)) (node (node (lf 95118293049477) (lf 3391821) (lf 95118293049477) (lf 95118293049477)) (lf 97318121824421) (lf 7315497029) (lf 128108474212521)) (node (node (lf 30238247673875) (lf 3187075) (lf 30238247673875) (lf 30238247673875)) (lf 11216124826914795126800) (lf 6107586579) (lf 132507191877809)) (node (node (lf 981886983952621714) (lf 13087522846) (lf 981886983952621714) (lf 981886983952621714)) (lf 12550824091) (lf 12839366271999406604316) (lf 139104999932092))) (node (node (node (lf 9597689991) (lf 3260715) (lf 9597689991) (lf 9597689991)) (node (lf 95119098552453) (lf 126457259802696) (lf 95119098552453) (lf 95119098552453)) (lf 127008023109831) (lf 108203214755541699262988326)) (node (node (lf 113811198697607) (lf 3211615) (lf 113811198697607) (lf 113811198697607)) (lf 876591) (lf 6376005711) (lf 2056427)) (node (node (lf 100615582834823) (lf 100065222246416) (lf 100615582834823) (lf 100615582834823)) (lf 1466419) (lf 12617996332616565440534) (lf 974899)) (node (node (lf 8117288054694580748428) (lf 15301640227) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12685058221) (lf 1826911) (lf 3187075))) (node (node (node (lf 40133315338245) (lf 3506487) (lf 40133315338245) (lf 40133315338245)) (node (lf 30239321546759) (lf 15033262176) (lf 30239321546759) (lf 30239321546759)) (lf 12101532530700077006856) (lf 57731273498665)) (node (node (lf 5570207763) (lf 3506533) (lf 5570207763) (lf 5570207763)) (lf 11879686309) (lf 1712209) (lf 139104127590573)) (node (node (lf 18143619751945) (lf 98966247473176) (lf 18143619751945) (lf 18143619751945)) (lf 11363716799950764785684) (lf 14430052505) (lf 8121131109)) (node (node (lf 88521357615255) (lf 131952670539816) (lf 88521357615255) (lf 88521357615255)) (lf 12685025441) (lf 14967070879) (lf 3178765)))) (node (node (node (node (lf 872488965) (lf 3375385) (lf 872488965) (lf 872488965)) (node (lf 10805829789) (lf 125356540198966) (lf 10805829789) (lf 10805829789)) (lf 11953832472922519257092) (lf 6913040483)) (node (node (lf 7379382255801213173892) (lf 3260743) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035927981128999046) (lf 16913358972) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1794253) (lf 128108608659625)) (node (node (lf 10537312403) (lf 3482023) (lf 10537312403) (lf 10537312403)) (lf 16040468655) (lf 132506252353741) (lf 1974385)) (node (node (lf 10404369013426366930962) (lf 109961632350236) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 100617260679318) (lf 14832853147) (lf 16980598971))) (node (node (node (lf 11074183301) (lf 3162407) (lf 11074183301) (lf 11074183301)) (node (lf 811043) (lf 15436636262) (lf 811043) (lf 811043)) (lf 56630687899719) (lf 130307497435301)) (node (node (lf 918828891648401540) (lf 3359063) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104447385737) (lf 14027432133) (lf 136904835670185)) (node (node (lf 47830836387863) (lf 3416479) (lf 47830836387863) (lf 47830836387863)) (lf 11879702673) (lf 14698602707) (lf 1085498367919587536)) (node (node (lf 85837127663781805736280076) (lf 125354929586206) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 33539064504349) (lf 16980353243) (lf 16779165918))) (node (node (node (lf 10134610055) (lf 3211569) (lf 10134610055) (lf 10134610055)) (node (lf 125905424130181) (lf 136352864600136) (lf 125905424130181) (lf 125905424130181)) (lf 7896134315035445444742) (lf 131407277777063)) (node (node (lf 44533509398543) (lf 3342687) (lf 44533509398543) (lf 44533509398543)) (lf 1925293) (lf 7449731143) (lf 62129722662957)) (node (node (lf 118209782145171) (lf 117657408552976) (lf 118209782145171) (lf 118209782145171)) (lf 3959873587) (lf 14967038151) (lf 811091)) (node (node (lf 8117414157133615890572) (lf 16643981347) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 16980091053) (lf 53332690001951) (lf 3260675))) (node (node (node (lf 22541666230281) (lf 3326269) (lf 22541666230281) (lf 22541666230281)) (node (lf 56628540137479) (lf 138553498501216) (lf 56628540137479) (lf 56628540137479)) (lf 128106595147913) (lf 66527500755017)) (node (node (lf 12013707411) (lf 3457383) (lf 12013707411) (lf 12013707411)) (lf 11611185293) (lf 53331750412305) (lf 9298240007368015970476)) (node (node (lf 1261021641035644936) (lf 109961363914776) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103915996881045) (lf 1843353) (lf 7852564533)) (node (node (lf 720663361889681550) (lf 12080144436) (lf 720663361889681550) (lf 720663361889681550)) (lf 12617908384) (lf 14966972575) (lf 3244303)))) (node (node (node (node (lf 1409392645) (lf 3490073) (lf 1409392645) (lf 1409392645)) (node (lf 15100813471) (lf 131953610063926) (lf 15100813471) (lf 15100813471)) (lf 15369576645) (lf 59930162274341)) (node (node (lf 42333143965709) (lf 3457353) (lf 42333143965709) (lf 42333143965709)) (lf 22542605918217) (lf 1925327) (lf 136904835915977)) (node (node (lf 12147957909) (lf 3252619) (lf 12147957909) (lf 12147957909)) (lf 1071953480082833550) (lf 132505178546321) (lf 7584194609)) (node (node (lf 120407194837147) (lf 126454307012636) (lf 120407194837147) (lf 120407194837147)) (lf 4228358203) (lf 1810525) (lf 2072701))) (node (node (node (lf 1543577607) (lf 3375401) (lf 1543577607) (lf 1543577607)) (node (lf 29139809902597) (lf 16107724912) (lf 29139809902597) (lf 29139809902597)) (lf 56630687883271) (lf 1062975421309026468)) (node (node (lf 43432789811215) (lf 3539287) (lf 43432789811215) (lf 43432789811215)) (lf 1044928033423917192) (lf 15906480325) (lf 9150666052579047833768)) (node (node (lf 47830836371475) (lf 3211649) (lf 47830836371475) (lf 47830836371475)) (lf 97318390276241) (lf 1810629) (lf 1085497268139327664)) (node (node (lf 86322065875085) (lf 138549069316126) (lf 86322065875085) (lf 86322065875085)) (lf 68723570810909) (lf 15101304989) (lf 16779165918))) (node (node (node (lf 13355901063) (lf 3375413) (lf 13355901063) (lf 13355901063)) (node (lf 125906229436549) (lf 126458199326806) (lf 125906229436549) (lf 125906229436549)) (lf 1646665) (lf 1071984270166999206)) (node (node (lf 7674566190327676371080) (lf 3473761) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288703013) (lf 14966989007) (lf 110016824881924623630434348)) (node (node (lf 118209782145159) (lf 15771762704) (lf 118209782145159) (lf 118209782145159)) (lf 12148170899) (lf 999917328870719638) (lf 2056419)) (node (node (lf 34636696870935) (lf 11274838056) (lf 34636696870935) (lf 34636696870935)) (lf 139100905906333) (lf 12913153249393756454942) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 3277119) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 131956697071716) (lf 100617059377319) (lf 100617059377319)) (lf 8560226109437932765320) (lf 62129454227529)) (node (node (lf 1220629) (lf 3195245) (lf 1220629) (lf 1220629)) (lf 15906218125) (lf 53331750395921) (lf 62129856897071)) (node (node (lf 10805780631) (lf 126454038577176) (lf 10805780631) (lf 10805780631)) (lf 846776247694688404) (lf 16711950489) (lf 7986798679)) (node (node (lf 999887088878010510) (lf 123157382692916) (lf 999887088878010510) (lf 999887088878010510)) (lf 565315) (lf 6510338129) (lf 3490065))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1532363c6c70f21 0xd6c1ca4791886e 0x4841298380953f 0x23a649b88e89543) (w 0x153e2aa874d0a9d 0x155640b87eb116e 0x2a962eb8aa382f2 0x22da553c5d70a9d)) (q (w 0x2aa644d88b7927a 0x1d641c74aab8a9e 0x23dc4378aad8c9e 0x22ec45e87e30fca) (w 0x10dc33d82710a9e 0x24f443447e38f06 0xe34558c817155f 0x24d2559c35102ea))) (q (q (w 0x1d9c32f4935926e 0x75c1d581ae956b 0x22dc40b4ab7839e 0x2ae603c81790aa2) (w 0x2aee3a7875b0aa1 0x51455ec3510719 0x2b063c987aa957f 0x2a9a561c10906dd)) (q (w 0x2b045054aa7826e 0x282c3708a00958b 0x87c4df4ac7940e 0x185c3244ac994ee) (w 0x28242bc89fa9597 0x15f42bd8a56959b 0x2b462bc8976959f 0x20a2569cacf130e)))) (q (q (q (w 0x1e4c3d74829926e 0x29d410f89bc95ab 0xb6c385831e95af 0x2b6e3708ac095b3) (w 0x26d256ec933114d 0x279a56fc22b0432 0xf4c56a4ae18aee 0x2b962bd8a4a95c7)) (q (w 0x17d43dd4ae78aee 0x23dc48b88ba95d3 0x2bb638187b895d7 0x26fc4dd8aef8f26) (w 0x238c4704af19372 0x163c1d2819891c3 0x163e3c987ac874b 0x29aa3ecc7d90ff1))) (q (q (w 0x162430447f98cd6 0xcf416d4af38b1a 0x2bde434838a95eb 0xdaa57cc35106e1) (w 0x1eca1b5c3730e8e 0x1f9441543738dc2 0x2b141e987b28fcb 0x214446a88aa9057)) (q (w 0xb6a562c2d10922 0xf5c57dc6cb0e16 0xd7c1bd4afd8792 0x4640094aff8232) (w 0x2c0e1a483f29603 0x1eba582c24d0701 0x8641fc4b0787a6 0xb443ef88529613))))) (q (q (q (q (w 0x218449b892290a7 0x2c363ac86249617 0x204a1eec3dd0f5d 0x24dc4304813923e) (w 0x290e5218012961f 0x172e2e586e70f65 0xe62588c8e310c9 0x8ac4ff4b1384fe)) (q (w 0x2c5e1158a5a962b 0x249258cc6d10f65 0x24f44794925924e 0x193c58ec8e71637) (w 0x2c8610c8186963f 0x2b52428c85105a1 0xa241604b238b7a 0x6842ce4b258d46))) (q (q (w 0x93416141a18a76 0x17a40ff453b867a 0x26bc0094b27843e 0x2ca62d581b8935f) (w 0xb02595c2f90e71 0x2c02596c6b50692 0x24dc4204b01824e 0x107c31e4b2f90c2)) (q (w 0x2cce3ce876a9663 0x25a259ac7930f6d 0x1ec4a14b37828a 0x2cee48f87d29673) (w 0x1bda59ec005109a 0x2cfe31c863d05f2 0x1bdc17982f90585 0x2d0e1ed82da9683)))) (q (q (q (w 0x2d0a5a2c59f0a85 0x2cec45443cb8796 0xdb259dc491000a 0xd6c1be4b4386a2) (w 0x115c27187bc968f 0x18420485790aca 0x1bb431c4b498cb6 0x2d361a8838a9697)) (q (w 0xf361e683df05b5 0x3f21efc7df0fb9 0xd843b547dd86be 0x22f647188bc8fbf) (w 0x9041534b4f90de 0x2d4e1b082da96a3 0x128a5aac3b507ed 0x1cf439c84dd0dd6))) (q (q (w 0xbcc39b4b578812 0x1e0c55f4b598e7a 0x2d6e3cc85f8957f 0x2d6639b8b590df1) (w 0xe3a5aec79b05b5 0xd442a78b4f969e 0x4dc5524b5f827a 0x2d8647188a0954b)) (q (w 0x1ce2410c7e71041 0x85c1fc4b638da2 0x1f543e9800496cb 0x1f563f58af68fa7) (w 0xfca57bc81902f5 0x12ec37c4b678626 0x11aa5b4c7390e7a 0x1dc0bc4b6b8d0e)))))) (q (q (q (q (q (w 0x2cce29b8b3296db 0x244a5b5c07d16d5 0x2d4c1ca4b6f90a6 0xd6c1bc4b71851a) (w 0x2dd6281894c96e7 0x21c2423c7e7108d 0xa0c16d48718fce 0x1404346846c96ef)) (q (w 0x6740e94b7980fa 0x1f9e3f3886696f7 0x119a59ecb3d05a1 0x21341684b7d8a02) (w 0x2dfe3ac838a909b 0x29fa5c0c07d08d5 0x80c0bd4b838d0e 0x22a64548490970b))) (q (q (w 0x24525c3c3c505b5 0x67c2ce4915922e 0x20620cfc7990bde 0x5ec430c861126e) (w 0x2e2e474889c9713 0xdea5c6c8e91081 0xbd41bd4b8f806e 0x227e48b889e9723)) (q (w 0x3ec1b24b93903a 0x14042838954972b 0x2e661a7837e972f 0x2e6e03e80791295) (w 0x5e25cec6ef0c75 0x1f340024b9f9562 0x245c42147cd8f9e 0x154a421c81d0f9f)))) (q (q (q (w 0x4ac2a74ba1969e 0x2d763678b5c9747 0x5e25d2c07712ad 0x86c1f84ba78272) (w 0x2a961058aa49753 0xeca40dc9271035 0x1e4c3dc4bab86c2 0xe443a78388975b)) (q (w 0xe4609b89ac8713 0xe3a5d7c86106e1 0x103c2344bb186a2 0x1e0c5af4bb38a86) (w 0x154c3ad838e96bf 0x2ede215863c976b 0x5ea5dcc75b0aa5 0x1a1c1544bbb8216))) (q (q (w 0x21a41c74bbd8482 0x21a609a87eb8fd6 0xdba5dfc06501c9 0x1d04588c81f1622) (w 0x2f065c981788e83 0x150a5e1c34f0729 0x2f1e1b78bc581fe 0x1daa5e4c07d1779)) (q (w 0x3f25e5c53506c6 0x20fa5e6c1170336 0x1e0c5d04bcf927a 0xec41d7876a9743) (w 0x124456e88ce97a3 0xc640684add8bc2 0x2f4e44d846681a3 0xdec5c3c3cf170d))))) (q (q (q (q (w 0x29ca5ebc28d17ab 0x15d453b4bd98aea 0x2f7642382a697b7 0xdc45efc7590c45) (w 0x249c43388eb17c3 0x219e49d8939110a 0x2f8e39e84bb0e71 0x5ea5f2c31901a5)) (q (w 0x1f434682ab1086 0x1a3403e82aa97cf 0x154c3ab864897d3 0xfd419b8b8697d7) (w 0xbbc1bc4bed87f2 0x2fbe17987ad0ec6 0x3925f8c50508d9 0x15cc52b4bf38192))) (q (q (w 0x2fde34c878897eb 0x2fe634986190cc1 0x2fee004800702c5 0xdec1af835b02c9) (w 0x2fec132826305ea 0x2ff638882da82cb 0xfd418b82f10699 0x2e3c5b94bff87f2)) (q (w 0x55c5214b8f86b6 0x300e2f287ba9803 0x2552602c56114cd 0x2e1a603c07d00ee) (w 0xb6a604c3d3152e 0x1eea605c3c707aa 0x24cc4444c0d8bd2 0x194457585529113)))) (q (q (q (w 0xd741318378981f 0x2e4c0b94c1185aa 0xdc5214b9388da 0xd6c1bd8b7301e6) (w 0x305617b81d69827 0x2c0260bc7570c9d 0x2aa42354b018812 0x306e30c865e9833)) (q (w 0xfe419c8c0b07e9 0x307e38c87a6983b 0x23ba475c92711d5 0x245c47b48ef91c6) (w 0x23ce5e788f291ef 0xe54189814f0529 0x195c1c949278726 0x245c4764bcf8f72))) (q (q (w 0x308608f837a91db 0xe52611c31307f1 0x8b45f64c258256 0x9a42178660984f) (w 0x30ae14683929853 0x154a616c60f07f1 0x22dc4904c2f982e 0x6741d94c318a9e)) (q (w 0x30d62de87b29867 0x30de015802d0701 0x30e63478679149d 0x295261dc6e10f59) (w 0x198261eca65086e 0x22842364c3f80aa 0xbc31e48a191c6 0x310e3af87b89883))))))) (q (q (q (q (q (q (w 0x1d9c1bc4c458cca 0x3126207846e988f 0xdf2625c50508dd 0xc5c3dc4c4d8ece) (w 0x31461af837c989f 0x314e353851d0e79 0x1262ac4c70175 0x9c454443df87be)) (q (w 0x3166179863e98af 0x2e1a62dc07b08dd 0x308c1c94c5d8672 0x1a2c3428a7e98bf) (w 0x287c0a289ba98c3 0x319621b865098c7 0xa52633c0c501c9 0x1ee41c9870b0e06))) (q (q (w 0x31ae12f837c98d3 0xe4a636c6fb0f71 0x1e4c3dc8c6f8636 0x31ce30b864a98e3) (w 0xe625c8cb9106f9 0xcc0eb4c758626 0x31e630b864e98ef 0xf2a63dc77f086e)) (q (w 0x1ee263ec35b18e2 0x15d44c34c7f96ba 0x25941958a9a9903 0x2a1c195895c9907) (w 0x23be477881e990b 0xe4a643c21f07f1 0xc5c5ae4c8980ba 0xf5c1e482da9917)))) (q (q (q (w 0xb4c16c83e0991b 0x323418b8bac991f 0x324e3b187b89923 0xfe264ac6190cb9) (w 0x2aa42364c7598ea 0x20c64428830992f 0x1ef43dd870b16b9 0x1a3c3458a549933)) (q (w 0xd6c0a683949937 0x26fc0a28a22993b 0xfe462e83f4993f 0x32863af863e98bb) (w 0x98a651cb5d0f75 0x2f92652c03305ee 0x1640684be580b2 0x1176204845c81a3))) (q (q (w 0x115238ac6cb0e29 0x102422c44558812 0x186e206861a88b3 0x10b222bc40908ad) (w 0x102422d442d880e 0x1bce36486f288b7 0x1bda37ac6c90de9 0x1b2437c46f78d92)) (q (w 0xebe1d78b948df3 0x1b7236fc6c10dbd 0x8cc13c46dd8d82 0x9f6119827c84f3) (w 0x106213dc23304f5 0x1004220441987fe 0x111620084448883 0x922221c4010885))))) (q (q (q (q (w 0x1b0c38042498462 0x105e1ff84168e03 0x2be2125c2310495 0x21c5924af98ee2) (w 0x2e563368c7a964b 0x2fba3c8c77f0f21 0xb5c5ab4bef87b6 0x2d063648b4085af)) (q (w 0xfd2433c77710cd 0x1e7c4154b578436 0x303e3bf8c0e9057 0x123edc7db0009) (w 0x1f5c00247d18fa2 0x9e3f08026800b 0x3c2026c7e90099 0x201407847d79006))) (q (q (w 0x1fa640380f08fc3 0xb42078c80901e1 0x212c16848039092 0xb4642782d0900b) (w 0x12421d3c873074d 0x229c2484807914a 0x212645584909013 0x12d2248c8ad0921)) (q (w 0x23042c844b5915e 0x213e46185909097 0x1d722c8c8c50b21 0x24743ae48739236) (w 0x1b1e49886c68ebb 0x132417c93d105d 0x24f43eb404d927a 0x212e49e884a8faf)))) (q (q (q (w 0x1f82013c937004d 0x24dc25a47e1926e 0x213e49b884e896b 0x1ff2439c93710e5) (w 0x238c3ff47fd922e 0x207e471881e8fff 0x20b23f4c8e30fd1 0x2214400482d910a)) (q (w 0x3c644280f09003 0x1fd243cc92f10f1 0x24bc41b47f5925e 0x221649788cc906f) (w 0x200a452c92f120d 0x24bc4034803925e 0x229e49988fe900f 0x20123e8c9330fa1))) (q (q (w 0x24cc40448059266 0x1b1e49986c69013 0x20ca406c91f1019 0x247c41d4833923e) (w 0x222e48f888a9077 0x243244ac91f1129 0x243c44648ab921e 0x216e487885a911b)) (q (w 0x1244bc90f112d 0x243c1684005921e 0x209e46a882685a3 0x1f6a447c8d5111d) (w 0x235442447db91aa 0x1fee44187fa9093 0x1fca43bc88310ed 0x220c42e47f39106)))))) (q (q (q (q (q (w 0x126e24d801290bb 0x4a205c40b0025 0x271c0094407880e 0xff61fe80129107) (w 0x4a204c4090025 0x1254009440d881a 0x12862508012892b 0x4a456c9e10025)) (q (w 0x289c00948af9466 0x230e52380129183 0x4a462ca3f0025 0x283c00948cd9456) (w 0x238e51b801291ab 0x4a47fc9750025 0x27e40094907945e 0x243e4a98012921b))) (q (q (w 0x128a009c9950025 0x2c25140118022 0x3e00784a28017 0x2f82251cb710731) (w 0x90431349178482 0x904586836c9237 0x1a3c3428a4c923b 0xd541a98b3c923f)) (q (w 0x24be1b5836f047e 0xdf45c8802d04c5 0x2c3c474891c9263 0x44521491d8eee) (w 0x24ce549800b001e 0x1cda49bc2870cc1 0x3a49ec6e30a2e 0x1eba4a9c5e30bce)))) (q (q (q (w 0x265637a897585fa 0x2c9415f82ef04cd 0xdba4e3c2890d46 0x95462849e19616) (w 0xb942578ac493f3 0x283e31186250d82 0x289e4fd84371405 0x28ae34e87030e71)) (q (w 0x1f4a517c7930f75 0x15442a7852d0872 0x27c27e84b49467 0x12d636c85ad0822) (w 0x293227ec25306f9 0x2a6a2d6c67d0d12 0x2a1a51bca830cfa 0x1eaa51fc66b0cfa))) (q (q (w 0x1dbc5414995932a 0x1dc45004a478eda 0x1a0c5004b718ede 0x1a0c52c4be193f6) (w 0x62c3eb4c519506 0x31ee1788c8a8317 0xfe2645cc9107f1 0x32461fa8c8d066e)) (q (w 0xfd2653c40f0a85 0xdc1bc4c8b9916 0x3046608835d1953 0x32ae1c08ca503ad) (w 0x1bd2656c50108dd 0x2cf2657c4c305f2 0x98a658c26d04e6 0xde41bd803705f2))))) (q (q (q (q (w 0x32ce3d987af0ec6 0xe4c11c8269054d 0xdea65ac35b16e6 0xb6a608c35d1822) (w 0x39a65bc343066e 0x8e465282ad00ca 0x4bc3e94cb98536 0x32f6083817a9977)) (q (w 0x1eda65fc27118e5 0xa9a660c6fb0b9e 0x2462661c2330462 0x55407e49199042) (w 0x4540cd835f0a72 0x2a4c65b896282ab 0x52400288148337 0x33161ac838c8a73))) (q (q (w 0x5741ca4cc7825e 0x24a2665c35b1993 0x1a045404ccd8f9e 0x17d45174ccf8d16) (w 0x334e368858e99a3 0xffc2028a310c42 0xfa416683ec99ab 0xfb62f5893287d3)) (q (w 0x335e5d68a2f09d2 0x1eba66cc75b0719 0x144074cdb8f2e 0x337e26080ba99bb) (w 0x18843118243082d 0x4040ba4ce18ede 0x9c43274ce3825e 0x339e26187ae99cb)))) (q (q (q (w 0x33a63c9858f19ae 0x1ebc26185b71265 0x1f6a675c7930b1e 0x24643914ced8202) (w 0x1f1c6748a669233 0x9bc1c74cef87a6 0x29404580e699e3 0x319e0418c6699e7)) (q (w 0x33d61078ccb1325 0x33de034813302f1 0x8c411b8623139d 0x32ee09c8cba99f3) (w 0xe3267dc07d02f1 0x1b4c3104cfd826a 0x10145188a4519ff 0x33d44c54d0187fe))) (q (q (w 0x21fa67ac20f0416 0x340e1cf83eb05a2 0x10b2682c61704f9 0x75c2a184c1006a) (w 0x319c52144c1824a 0x16e44994c6799e6 0x34262b18a669a0f 0x2a72600c15f1801)) (q (w 0x33bc3e38d0b8f8a 0x3436374858e99df 0xb2616482cf065d 0x5ea167c1331675) (w 0x11c1544b3b81fe 0x211c410806902f2 0x344666589be9a1f 0x215a689c21707ed)))))))) (q (q (q (q (q (q (q (w 0x345619786df114e 0x1b7a68bc2e50952 0x12a468cc80711fa 0xaa268dc6c105ca) (w 0x105c1828d1d80e2 0x240c42e888f065e 0x187c25786df120a 0x1b0468c4d1f85ca)) (q (w 0x2152690c2e51a33 0x189a691c32f1006 0x201c4584d258046 0x3382694c5091a4f) (w 0x22cc4448809080a 0xa741c54d2b8a12 0x21c431086270eb2 0x34b649188e9125a))) (q (q (w 0x2242697c2e50dbd 0x8c698c41707be 0xd6c1bd4d3387fe 0x34ac3628ce09a6b) (w 0x22cc44488a71a5e 0x1c0c59a4d378a12 0xe3a69cca1f1432 0x208443881790542)) (q (w 0x34f6011817a9a77 0x1f4412180710c4e 0x34ec69fc12f0272 0x34bc67c8ce10eb2) (w 0x22cc2468889114e 0x20843b785091a6e 0x1df449188e9125a 0x10041ff8b6a9a6f)))) (q (q (q (w 0x234c42d82c89a83 0x2e62164c5e115ba 0x1b143114d438472 0xfcc1e78c989a8b) (w 0x35263ac864e9a8f 0x230a6a5c3211a8d 0x2b726a6c15f02ae 0xf441fb42cf859e)) (q (w 0xc1c182838895bb 0x3546183838a9a9f 0x354e11982310551 0x4b409982430fa5) (w 0x142403e81790552 0x22c640388a91162 0x28d436887030e75 0x101451e864d0c42))) (q (q (w 0x248c474840107fe 0x442326c9211636 0x34143124cdd99ba 0x34e45114d058552) (w 0x35566658af09a73 0x34e2024c0490c9d 0xc146394d579aaa 0x4e469d4d598616)) (q (w 0x348c42b83570fa2 0x1c0c5454d5b865e 0x357651787bd1536 0x1e1c31188ed1251) (w 0x357e3b787790c2e 0xe026b0cd471519 0x28bc4ec4d639812 0x34bc14e8d5e9acb))))) (q (q (q (q (w 0x1784380848518e6 0x1e1c4908b1b1ab2 0x19226b3c7790ede 0x359c26a8d6989b6) (w 0x229c44288a51ad7 0x3564197885710aa 0x185c3c389211636 0x1892442c76f0ef2)) (q (w 0xb243e98243082a 0x34b2164c5e111a2 0xffc24188a59a5e 0xe2c09c87590592) (w 0xc1c1828cc70712 0x234c453885b065e 0x24b443885e1119e 0x34fa164c92311d2))) (q (q (w 0xd5c4538d3b1a5e 0x20841978d2310ae 0x338242dc485091a 0x24142228d2f08da) (w 0x90c1ef88911132 0x1f468f4d3f8546 0x35b631186250552 0xe2c09c87591a7e)) (q (w 0xc1c1828cc70712 0x23a4496884710e2 0x1e1c4958b611246 0x216a6b7c76f0efa) (w 0x12342428d6f091e 0x23a449688850592 0x1dbc3be87871246 0x5ec2368d328593)))) (q (q (q (w 0x1f4412180710c4e 0x34ec6978139025e 0x348c42b8357114e 0x2292247c821065e) (w 0x11b41ef8d33120a 0x2084151824302f6 0x21c4663892b16c2 0x4e43ac8d6d125a)) (q (w 0xc1c18283890716 0x121c24584d5091e 0x23a45b082c90902 0x248c4958871108e) (w 0x355c3be8787125a 0x173c6b2876f110a 0x122e03e84168593 0xf7c66e889102f6))) (q (q (w 0x216e0388d3c891f 0x12142c681b7091d 0x1204247488590b6 0x22140cc85e1036e) (w 0xf7c3e988d71046 0x101469d812f10b6 0x23a431186270eb2 0x248c410882d1a1e)) (q (w 0x355c3be8787125a 0xb8c16f82e11abe 0xd9c16482c705ca 0xb262e78d650ede) (w 0x5ec0bc80eb07bd 0x122a247c2a30486 0x123c31382a910b6 0x222c42e832f060a)))))) (q (q (q (q (q (w 0x217668c88a90922 0x216419783031ac5 0x5e407f80eb0fa6 0x8e4151824302f6) (w 0xf4c1e889a4910b 0x1f4408083f3114b 0x3594190832f10ae 0x331e1e98d3491af)) (q (w 0x331c68ccd471535 0x1c446b8d591a72 0xc840ba817901fe 0x105468248d799ee) (w 0x21543e8883700e2 0x34e220ac32f10ae 0x4b420a8d59153e 0x217444288d70256))) (q (q (w 0x211c4748b1b19ee 0x24b449189211042 0x35846b2876f0f0e 0x150441544158642) (w 0xde401b826305f2 0xd6c68c83d3198e 0x20ae1b387791a72 0x98a42ecd471479)) (q (w 0xf4c6638379006e 0x357c69c835b1a32 0x105416e82e505be 0xc8414d882b10ba) (w 0x189468f8622882b 0x5e43ac807d0546 0x20844238d3b11d2 0x4d43c3892d1246)))) (q (q (q (w 0x174c2ec84150efa 0x17fc300876f0592 0xb2667787c30b9e 0x35aa20ac0470091) (w 0x204c45388ab11a2 0x10540a48811102a 0x2c6c0bc817b01d6 0x1e1c49689211042)) (q (w 0x1dbc6ab87790c2e 0x30c06c48118b9e 0x234c3e887d9003e 0x359c6ae4813919e) (w 0x173c3e989011216 0x1e1c49688011026 0x2346191876f0efa 0x1b7c06187fb1209))) (q (q (w 0x8c00f862701b2 0x178424288d10486 0x200419183271026 0x1e1c49188e9125a) (w 0x2892061c76f0efa 0x35722f0cd410ac6 0x178406184db197e 0x5e40bd8139025e)) (q (w 0x24ac4108b1b16c2 0x1df43c3892d1242 0x173c6b2876f1022 0x27c16740c380ee) (w 0x4b406c801f19ba 0x33dc0bc817b03c6 0x1e1c49688211002 0xd9c6b0885d1056))))) (q (q (q (q (w 0x35943b783210536 0x7e06180770b9e 0x5e404fc8211259 0x1df409a82cf8f0e) (w 0x174c2ec801f0ff7 0x17fc16480770186 0x1f0c3b78cef0c02 0x80c56e8cf4803f)) (q (w 0x221402481788187 0x188c16f82a3053a 0x23846ac86091a2e 0x24ac41088e91636) (w 0x1e1c49689231242 0x355c42e87790c2e 0xc84061876f1aca 0xb262fa8af08093))) (q (q (w 0x5ec20a80eb0a71 0xffc42d82a302f2 0x345c67c86210c46 0x2c6c4708d590c12) (w 0x2484495882111d2 0x185c3c3892d1246 0x1dbc02482c90ef2 0x1892024c3210186)) (q (w 0x3ac29c82430046 0x2c6c0bc817b082a 0x248c490882111d2 0x1de430b8787125a) (w 0x1dbc6b28d5710ba 0x1c0422086488a73 0x52440a88ab112e 0x1054075850309ee)))) (q (q (q (w 0x23840bc817b0c12 0x248449588211636 0x1de430b8787125a 0x1dc19185390592) (w 0x1dbc19080c30092 0x80c45283f68093 0x188a061c321041e 0x353c15187591a2e)) (q (w 0x208443881791a76 0x26ec57789b88293 0x11062fa89be8593 0x34ba29cc4a7082d) (w 0x14e431385d98952 0x1f4c1ef89011122 0x121c2418d369003 0x1f403882a31002))) (q (q (w 0x1df43c3892311d2 0x352c54d48118ede 0x2e641c548138f86 0x1f4c42c832f060e) (w 0x8e416f829d0486 0x204e5178812902b 0xaa413885f50591 0x204c22083d3102a)) (q (w 0x4bc09c884710e2 0x1f0c49188e90292 0x24b4410817b01fe 0xb263b7877d0f0e) (w 0x121c2418d411a6d 0x24ac5b088110592 0x30c0a4812f0272 0x1e1c496892311d2))))))) (q (q (q (q (q (q (w 0xb263b787c30efa 0xb2e1658d1719f1 0x248c47487c30592 0xb263b7877d0f0e) (w 0x1882408c7030e79 0xf4c66948158c2e 0x21341d1884e9057 0x1d5c36287d30922)) (q (w 0x1884121848f0ea2 0x178441586271a5a 0x4bc69988130882 0x5e40bd8d530272) (w 0xc8c28184f709fe 0x18241648077064e 0x23a45b088e10186 0x248c4958821108e))) (q (q (w 0x1243be8787125a 0x188a024c7c30ede 0x1c41518801080a 0x5d40bd812d00fa) (w 0x1f415442c999ee 0x357c400827d1027 0x216441c832f05be 0x345c3b787d30fa2)) (q (w 0x21761218d249003 0x1b14253884b1161 0x134c31186270ea2 0x5e40f382a30542) (w 0x200407780ed025a 0x345c164885d19ee 0x350469546c58ede 0x121c51c8483091a)))) (q (q (q (w 0x3472241cd170d8a 0x23f448287cd091e 0xaa411c8d62890f 0x176416480ff02da) (w 0x19340f6812d090e 0xc1c18583050612 0x13bc16584830606 0x2d844708cf70c12)) (q (w 0x2084423883111d2 0x24b449189211256 0x82c3b783210f0e 0xb2e09687d08593) (w 0xa8c121848382f2 0x229c69784af0c4a 0x23a4172832f10ae 0x23944108cf711b6))) (q (q (w 0x5e41658856891b 0xb7c1518243065e 0x236c474848d0c46 0xb2e472882119ee) (w 0x123652283d319a9 0x19360bd80ff1ac5 0x1894362c2390546 0x23944108d2f095e)) (q (w 0x2862400c8db11d2 0x212e5118a1f15de 0x121c40086c50c45 0xc1418481ed025a) (w 0x211c1658303060e 0x33dc46d88e91062 0x33e2165c8e51042 0x123416589d91056))))) (q (q (q (q (w 0x120a165c8db11d2 0x3040f6448399ee 0x14e40c784f107ce 0x13c406046c58fc2) (w 0x1b14076853903ce 0x222410587d1025a 0x20061e98b728d8b 0x348c40381930b21)) (q (w 0x2a52415c32f10aa 0x134c026485d9002 0x4cc42e882b099a 0x205c410882f0d8a) (w 0x21e43fa84831032 0x129c197885710aa 0xb7c151829d0486 0x345c31186210472))) (q (q (w 0x33dc247404d8416 0x4b409987d2891f 0x123c40b882f03da 0x123e48089050486) (w 0x1f34096848b02f1 0x1f4a245ccf710b6 0xaa4096813300e2 0x207441787cf03da)) (q (w 0x123c312848b102e 0x23f44818901111e 0x2a7a245c4a90bb2 0x20bc0f6848f8256) (w 0x8e4151864d102e 0xc14184848b0c46 0x12340268303060e 0x13610582cb0c12)))) (q (q (q (w 0x120c1818857065d 0xb7c15182430c9a 0x134c06044838472 0xb1c1f381ed0c9b) (w 0x21f43fb8859065e 0xcbc16383e68d8b 0x1fd43ec885510fe 0x7a40f384d30182)) (q (w 0x1c436287d301da 0x3b667b817902ea 0x121624484850a11 0x12140cb864d03d5) (w 0xf9c03e816d0372 0xb1c17182e10552 0x22d441e832f04fa 0x21f43fb882310b2))) (q (q (w 0xb8e09687d30fb6 0x1c41548269072d 0xd6c076812b05c6 0x282076ccf71096) (w 0x12140cb81b90956 0x208c43a88b50782 0x5b409687d30fe2 0x7b40f5807d00e2)) (q (w 0xc1c18283090552 0x120c07682cd058a 0x28d2076ccf706ce 0x65e5228a3d15de) (w 0x211c418882d01d9 0x182402688f11042 0x212c0cb820b0596 0x3b657789d0809b)))))) (q (q (q (q (q (w 0x1de402689d913aa 0x1d3c3a4874b0e9a 0x212a026c76f0592 0x1e1c0958779153e) (w 0x2374410892502f2 0x23520cbc76f11ca 0x17c4005800f0022 0x163c51785930986)) (q (w 0x288c50e83d315aa 0x122c0ef859083d7 0x123c0bc41df9a36 0x21fc1f342c583d6) (w 0x7b40f383a305a2 0x1884443853883cf 0x4b409981df0f9a 0xa74121885d03ce))) (q (q (w 0x200a0efc1eb0472 0x346c47e85910326 0x77c31186c10bb2 0x1e1c3a4874b0e9a) (w 0x23a4417892b091a 0x206440b881f1042 0x140c06b84f7058a 0x82c3b781970c12)) (q (w 0x134191832700ee 0x27641e983f2809b 0x522026c321009a 0x23840bc860900ee) (w 0x248c495882111d2 0x1df409a8787125a 0x7c024820b009a 0x7e3b78cef0f86)))) (q (q (q (w 0x12625684b10c4d 0xe4a026c2e51a29 0x1d8c3d740d786b6 0x2c620a4c3d306fe) (w 0x24120cbc62107a6 0x77e3608d2f10a6 0x296214ec5a30221 0x2b8c54a42c58ac6)) (q (w 0xb2e45283808593 0x2f469f87e101fe 0x28c1d380d907d2 0x21e443b87f30786) (w 0x23f448285a30b12 0x34bc0ef8d21009a 0xa8c16f823906ce 0x7aa051c8e90486))) (q (q (w 0x11423640d99aaa 0x22243fa84170182 0x116197885710aa 0x306579818f1589) (w 0x1f8407f81010595 0x11405e8d3f0182 0x28c31080d903ce 0x1d243a5874d0ef2)) (q (w 0x237449587870e9e 0x23a441787fd113e 0x205c40e881b103e 0xb243b781791032) (w 0xa8c16f82390b3e 0x2a7c0f540458486 0xc1c18481ec8147 0x12b425886208183))))) (q (q (q (q (w 0x1de406c80c1008a 0x20bc49587870e96 0x206440b881f11d2 0x1dbc051812b02f2) (w 0x16a466e40458546 0x14407829d0922 0x5ec097813907be 0x1e1c496882102f2)) (q (w 0x180c022418f8efa 0xb243b78367031e 0x11612182a30b3e 0x11b442b888919c1) (w 0x2fc26c804d065e 0x1de406c80c103ce 0x24ac3c386030e96 0x207c474882f113e))) (q (q (w 0x5e440c8817103a 0xb243b780a30256 0x1ef205fc4810b3e 0x7b6220818f8e06) (w 0x32fa14eca9b1516 0x110414e87bd0df6 0x4d407f81490597 0x208458d817902f6)) (q (w 0x1df43c3892d1242 0xb7c1518045017e 0x1162cf876f0472 0x1dc05e827d0551) (w 0x23f40f3804d106e 0x3641728d2f0182 0x1e1c3a587790c46 0x20bc3e7892b0092)))) (q (q (q (w 0x205c40e881f11d2 0x167c164876f1032 0x2f66638d10809b 0x3fc05fccc70589) (w 0x1340bc817500fa 0x123c0f5404d83d6 0x1362fe8045009a 0xd6403e8d330c49)) (q (w 0x34ec0bc81750eb2 0x5260248d0f1042 0x4d42cf8ae30539 0x211c15482710292) (w 0x1e1c496892311d2 0x356a0f3c77d0ede 0xe2c18383eb058e 0x21fc69786230eb2))) (q (q (w 0x1dc1508005090e 0x4bc09a81e700e2 0x343c47480490292 0x248c4388821108e) (w 0x1343be8787125a 0xb243b780c3008a 0x33bc00f85fd0b3e 0x13657189d8808b)) (q (w 0x1340228ae31489 0x150a00fc01f0b3e 0x147c23f40458a62 0x5263bc8c788187) (w 0x35120f3c07d08d9 0x13c423642a38d82 0xb360758cdc8593 0x5ea168c039080d))))))))) (q (q (q (q (q (q (q (q (w 0x158c50842e380fa 0xe9e281846e8613 0x2e9a00fc7c3003d 0x8415443c180d2) (w 0x4400788ae8787 0x28bc27483e78016 0x2b5437385b7175a 0x1f0c54183d30b1e)) (q (w 0x120e53f83e994fa 0x1efa00fc01f19de 0x1c415644878e06 0x1de4639448b8486) (w 0x12c62b18a54895b 0x5e40bd80470599 0xc22023ccc30556 0x2fc18442cd953e))) (q (q (w 0xc2609388c2817f 0xc243e783d31969 0x5d440e81eb02be 0x4ac05f80ff01e6) (w 0xaaa05fc07d059a 0x5e4134881d0f9e 0x2a7c09582cd8726 0x210c15644d386b6)) (q (w 0x24aa27bc17b09b3 0x2fc269458996c2 0x7c3e181eb0f86 0x255411184c0817f) (w 0x134e1e885310ac6 0x265a2c8c7030cc5 0x1dc269c4d30ac6 0xd9c2f0804700fa)))) (q (q (q (w 0x2b8c16240478916 0x10140cb8a448b47 0x1f42d1419787fe 0x11ac27884448b53) (w 0x1142d1840f08de 0x5ec15580ff04e2 0x65c3e888930b52 0x122c3e1804719c6)) (q (w 0x23a45b083c11986 0x248c4958821108e 0x2fc3be8787125a 0x167c023c76f003e) (w 0xb6c06388c2817f 0x65e54b835d06be 0x230c09a80c5137d 0xdfc07f811502ea))) (q (q (w 0x39407380a9032e 0x147c1a58cf31972 0x2a6c4d289650446 0x45603b8065114a) (w 0x150a0cbc217035d 0x2fa222c531024a 0x1d8c3dd40bf8c0a 0x16a622087ba8b47)) (q (w 0x28e09581350145 0x2b544d285310981 0x134c22f87c3114a 0x11c109820f0406) (w 0x134e517829c808f 0xb122ecc135071d 0x45452c45e1945e 0x17f62e785e0822b))))) (q (q (q (q (w 0x251c1e9834b07e5 0x7ac66582c50962 0x17d42e4898a8963 0x1dc25881150bc2) (w 0x6cc1d18198822b 0x1d641c7838b02da 0x28436f8ce102db 0x1dc03882a7047a)) (q (w 0x6ce24484810efa 0x6cc14f8cd30c4d 0x32fc269844107a6 0x23a4416887109a2) (w 0x1fbc4908b1b1246 0x14e43e9882311fa 0x208467187cd110e 0x24b44238cc300d2))) (q (q (w 0x1c43b7877d0f0e 0x188414f816c8367 0x121425484ab0c4e 0x208c29c81b30a12) (w 0x1f343e988b3110e 0x182408a8ce30fa2 0x23a44708cc3091a 0x21c44108847105a)) (q (w 0x1e1c49689231256 0x1dc2fe84b10efa 0x4563b7807100d2 0xf4c092822f07e9) (w 0x332c16280bd01aa 0x26ba05ec1eb0962 0x17d42f8800b001e 0xd7c3d686c90986)))) (q (q (q (w 0x11041e9837f0ec6 0x3fc11c85e10b26 0x2084423817b055a 0x2f43be8787125a) (w 0x1dbc2fd8169022a 0xf4c16240bd8f86 0x5b617783f2822b 0x2dcc69a803704c6)) (q (w 0x176208ac1eb022a 0x16420d9c2a71a86 0x238c20484898d36 0x3c00888c1118a) (w 0x17c436484c30016 0x9a413885930b1e 0x178416283d30366 0x2084423817501fe))) (q (q (w 0x4d43c3892d10e2 0xa6c05e81150efa 0x2cd205ec7c30ede 0xa5208ac5f10e12) (w 0x35c4df815f18e2 0x190c1ad8ccb153e 0x199206cc0d903d6 0x17d44dd89b90e06)) (q (w 0xdfc3b38a2f0aae 0x9a4138829d07a6 0xab415580ff0472 0x24b4410884702f6) (w 0xa6c06c877d0f0e 0xb320d9c07d0ede 0x7aa051c35b0146 0x1f40d980a30ff6)))))) (q (q (q (q (q (w 0x7c67787c3017a 0x7e02380bf0ede 0x1e1c051c8f71251 0x2fe1ed8d0c817b) (w 0x26ba0d9c4c30b1d 0x130c005800f0022 0x164c2f885f50d92 0x7ae1e98a2f0b1e)) (q (w 0xb2a14ecc1105b5 0x1e1c4908b1b03d6 0xa6c3e180d90efa 0x82c023876f19de) (w 0x714071401f803e 0x3c2f9851303f2 0xfda023c15b018a 0x36610b8c99068a))) (q (q (w 0x71642489030db9 0x7e677801f0905 0x7c34283e918c1 0x1c1c146865e803f) (w 0x351c1a28c9883d7 0x2c00788cc83f3 0x3262165ca630022 0x1c243dc42cd817e)) (q (w 0xb342c982cb07b7 0x2b8c3c9858f0986 0x29943e18a6907a6 0x319a00fc01f19de) (w 0x1d7c3df4215842a 0xfa6298855e859b 0x120e4108b3b0089 0x1ee214ec3cb0539)))) (q (q (q (w 0x1af45f1448d8e16 0x304c5c383ef051a 0x17c463489330f6a 0x31741c9815f0bd6) (w 0x2a4c1ad8a9f03f2 0x12ae3c08cbe8953 0x23ec25b84b90905 0x1e043758cbf0e7e)) (q (w 0x1e6454486bd1266 0x326437d87090e06 0x2a0434387bd0f76 0x12a45108a5700fa) (w 0xc842e7829b1532 0x32fc47982aa8907 0x1c0c544878104e2 0x120c3de84b18df6))) (q (q (w 0x295c03e8a810d0e 0x173c14d84a91442 0x33bc00f8a9914ce 0x207444f846e8907) (w 0x258c0bc850309a7 0x103c4de8223026a 0xf442228d130982 0x167c2d589a30a62)) (q (w 0x171c260444594ae 0x1e9a2f0c3d10446 0xb7c17086230ea2 0x24d4474877305ca) (w 0x7a40c988088bfb 0x348c19783e310ae 0x140c27884f90bfa 0x20bc46e80c10c12))))) (q (q (q (q (w 0x5e440c88171036 0x238430440c1826a 0x258c65f850311f2 0xfdc544821b0f02) (w 0x1ef41e786fb0e06 0x3044de85f51932 0x2a444eb8321088a 0x1f454086871482)) (q (w 0x2a642548a2114ae 0xce463f40c18536 0x113c3324193868a 0x1bac3af87991266) (w 0x31120f4cc990f6e 0x2a2439d81e90aae 0x1824134827109de 0x206c3e788dd0556))) (q (q (w 0x1a1c2588193103a 0x26f42fa87bc83d3 0x11140f48179026a 0x1a1c06084b10326) (w 0x288452b807d1502 0x30614d8a990952 0x30454e83d319d1 0x33bc00f8a670906)) (q (w 0x7a6209846a8183 0x9c43128b8d0551 0x49469a432f8c2e 0x1714499444587a2) (w 0x12a613882a88907 0x2ea2258cb9f0711 0x7c68446038696 0x135c32740c18182)))) (q (q (q (w 0x1e0430b866f197e 0x1c0c5f1460584e2 0x1c0c0c9864d8d36 0x1c0411e8b6e8d8b) (w 0x32fc154835707ca 0x2c6c3e785d90712 0x4d440b881d155e 0x24ca3a5c2710f02)) (q (w 0x341a3a6c50d0a2a 0xf4429884c10bc2 0x126c05280e28fb3 0x16e402380cb0a26) (w 0x14c426087d90bc2 0xd2c0aa83d11526 0x11c28f8c66808f 0x26f44b181550696))) (q (q (w 0x83c10582131346 0x299c54c80c10406 0x1eb200fccef003e 0x159400f40478f2e) (w 0x556477817a8183 0x17865b98b8f04c5 0xb423ecc40f08d5 0x1d7c32f47e1801e)) (q (w 0x1fce34c87030f6e 0x2d243db875f0cb9 0x1fce34c87f30e06 0x20fa3fac87111f5) (w 0x17d44d847d58faa 0x1fee3e782a88fef 0x5e2407c68d1705 0x20ae155881b9086))))))) (q (q (q (q (q (q (w 0x2fb2417c4e50f7d 0xce416d48318436 0x21a440b4837868a 0x21663b1837c9097) (w 0x1ef242dc83707e5 0x157a42ecb870e22 0x236c3044869885e 0x21de1e8838090eb)) (q (w 0x294c4d8883112a9 0x2a3c418896090f3 0x21fe3c08ce490fb 0x2a3c008800f1189) (w 0x224e3e28a1e910b 0xc6c14948979446 0x186a149c6610cba 0x32a41bd461b8d9a))) (q (q (w 0x229e673858e8d9b 0x75a455c82111f5 0x171456048b18156 0x234616588b38dce) (w 0xd6c5a381650729 0xcec06480e291a7 0xcbe207832e91af 0x1ee22f0cc7d0bc1)) (q (w 0x1f1453247258e4a 0x240606280dc91df 0x17843d682f916e5 0x7a2f0c79318fa) (w 0x4640b149478f12 0xe4c0f8805d11a6 0xd6c62e81f9153e 0x304531829b02d2)))) (q (q (q (w 0x8e4197854291a7 0x4941bd83810ed2 0x167c2d5899907a2 0x4d44d9432f8ee6) (w 0x26641e883f4943b 0x216a51cc203041e 0x2cec1be485b9822 0x1c47282631042)) (q (w 0x2b6428182970c12 0xcbc41881f312ae 0xf1441b83f90cce 0x1d8c1e78c990b9e) (w 0x216c5c3870b0f72 0x1a6452f8a630536 0x28e43588a4900fa 0x29744a388d31426))) (q (q (w 0x5e2197c0c1003e 0x17e409a84cb0e96 0x1ee43cc832f1366 0xf3c5c38c990e16) (w 0x1f44698a1310b6 0x1ac434c8a4914be 0xa6c2fd89470cce 0x297453089cb14c6)) (q (w 0x7c0608a390e2e 0x29a41e9885a803f 0x304531829b003e 0xcbe06088ef003f) (w 0x1bd417c85410701 0x1d2e3c9858f114e 0x29a41e98cb307a6 0xa6c060801f065e))))) (q (q (q (q (w 0x30603c83a6803f 0x1882197c4331ad1 0x1dcc20883a78db2 0x251e25f842c91a7) (w 0x1f6c65d8277071d 0x192251cc851109a 0x1c02268c4d1099a 0x9fc1c94a539212)) (q (w 0xffc2338a2494c7 0xba41244ad98802 0xba63c08a388493 0x28e632e8b490cbd) (w 0x17c271855d08ad 0x2bc620f826295bb 0x38c07280290175 0x9a409583988053))) (q (q (w 0x13ac02b80d295e7 0x2cee271845c80af 0xfe25a4c6e10f55 0x2dbe1fa83c9106e) (w 0x30fa5c1c7030325 0x1b8c39f4b8d80a6 0x2e7e2b289e49733 0x2e9e4f4867d13dd)) (q (w 0x32341f987290b1d 0xa52608cbad0e16 0x196e030831b0cb6 0x1922609c4311151) (w 0x27aa61fc6fd0866 0x98a633c9e30cee 0x2bc2634c0390c6a 0x313431e4af18842)))) (q (q (q (w 0xdf45c8826298f3 0x32a6299854298ff 0x1e4265ac7c513e5 0x96c31d4c17982e) (w 0x22dc2a84cb98dca 0x332e3528788997f 0x1a4c669c6190c71 0xd6c6448a9e99ab)) (q (w 0x338627487149913 0x30445178c710cae 0x382671c393175a 0x8bc02b816300a2) (w 0x8ba673c1f10ab2 0x10dc2a74ce981c2 0x33ce649839299df 0xa5267ac28d0e22))) (q (q (w 0x32dc5b24cf780ba 0x172456a4d05878e 0x186451c4d0787b2 0x1a4c3c44d098d26) (w 0x4c409d83de9a1b 0x343e45484911466 0x1922688c2f307e5 0xfea68ac54f15d6)) (q (w 0x34661118d17996e 0x33fe30b877319fd 0x2d5a68dcaeb0c9d 0xc5c6054b579a0a) (w 0x2d9410b83f50f7a 0x1eec6378b5c9a0b 0x195c14a4d1d8f7a 0x345e10d8d169a3f)))))) (q (q (q (q (q (w 0xe4a690c03301b9 0x1ef43b18c6f1a3e 0x312a68fc7890f76 0x2c6c5f54c4b80f2) (w 0xc4c14a4beb916e 0x34ae44d846c9a4b 0x2fc2696c51d0e7d 0x8b46484d3780f2)) (q (w 0x185c33486229923 0x34ee09e85529a73 0x1484234807912a1 0x25461ff840109de) (w 0x1daa69ecaaf1241 0xd7c1684d3f8c32 0x5d2168c38106f6 0xb442a14d418212))) (q (q (w 0x350e09283d105a3 0x1acc51a8ce513bd 0x119c2808a3d0d32 0x10141ff84010cce) (w 0x1ef2672c8f7113e 0xc740ff4d458e16 0x15dc5164d4b8f7a 0x355649087869a9f)) (q (w 0x28c43b786830c41 0x10141ff86d10dc2 0x355e2908612880b 0x19726adc51d1449) (w 0x35863878d5d888e 0x1ef2058c0b1156d 0x359e3848d658bce 0xff26b4c5bd1489)))) (q (q (q (w 0x35a26b5c0110016 0x1f0c5224d698eda 0x1b842c74d6d945a 0x1004347846a9adf) (w 0xbe41304d7187fe 0x35d61ec87b29ae7 0x1eba6bbc70f0cc9 0x248c3c34d7987b2)) (q (w 0x113c1494d7b91d2 0x35fe5c188109afb 0x1ef26c0c5e90f79 0x1ec26c1c7090bee) (w 0x123464647b18b92 0x25464a88d5a9b0b 0x28a25eecbdd11e1 0xd4467e4d5b8aca))) (q (q (w 0x361e2be8a4099fb 0x9826c4c2270c25 0x1d7c51c4d8b8de2 0x2e2c6804d8d8f72) (w 0x1004518867f08ce 0x1e40bc4d0187fe 0x100c2008d3a9b1f 0x1dd41b74d918f06)) (q (w 0x2141604d9386a2 0x365e34787869b2b 0x2b526ccc7090f79 0x1a2451e4d9b87b2) (w 0x2894277895115b2 0x2b661a8836e92a3 0x1a3c3c385891ae1 0x1cbe39783f68b13))))) (q (q (q (q (w 0x184a6b8c5bf0c25 0xd2439f4d9d8bd2 0x28f44ef84051b3f 0x1e1c33386890d1e) (w 0x23a444f892112a2 0x34ec45c88bb116e 0x100c20085611452 0x15cc5128a0d0efa)) (q (w 0x28d41a48810880b 0x199c347867713be 0x227c49089510f0e 0x34ec51e88bb116e) (w 0x10042b08a290f82 0x2914512877d0806 0x10162b98a0d080a 0x35a45228ae313ed))) (q (q (w 0x1016202876d0ee2 0x1016202857712e5 0x35aa4a8c6850f0d 0x1b840234d69801e) (w 0x25463be8950808f 0x1bda6b4ca3b1ad1 0x1e642ce4d6b85fe 0x13843de4da18bc6)) (q (w 0xbf437b4da389be 0x10142ba8a409b4b 0x22ec6728788880b 0x28b42bc8a251b22) (w 0x25cc5068783080a 0x2ac0734a0d8afa 0x36463818d0899cb 0x2eb2506ca0d1ab5)))) (q (q (q (w 0x16dc6b48d5b8e12 0x1cf26b4cad50b8a 0x1c3439c4da78a1a 0x36ae14d86bc9b53) (w 0x283452084051ad9 0x1f1c51e8d691adb 0x28345208405145a 0x1f1c51e87931b0a)) (q (w 0x29042028a2d1476 0xe5a202cd6d141a 0x1dec2c44a0d86c6 0x18f46b986388b13) (w 0xa1c15f4d698eca 0x35ce18787009adb 0x36162be87c71481 0x28ec3e18c111489))) (q (q (w 0x28ee6c28d87147a 0x353a6c2c5bd1581 0xa1c1cb4a3b9476 0x3446688858e9a9f) (w 0x44e12a811306f9 0x9826c3c6fb1759 0x9a43294dad85ee 0x36c612a8b469b5f)) (q (w 0x36ce351808f057d 0x30ec39c83391919 0x2aec1c74db58dc2 0x36e61ae83789b6f) (w 0xcc457a4dbb84aa 0xa0c19a82c095eb 0x36fe01c82609b7b 0x1d7c31d863905ea)))))))) (q (q (q (q (q (q (q (w 0x370637083730f56 0x1924327830f04f1 0x371630c89369b87 0x31f43d6863316e5) (w 0x30fa6e3c7890f26 0x87c1fb4c3f8ce6 0x3c00888fe9b93 0x1f724c1c9830016)) (q (w 0x2a1a6e5c5350232 0x1e1a6e6c6770d12 0x2aec1c64dcf8ee2 0x2abc09e87831ba3) (w 0x2c4424dd3916e 0x8146a04885951e 0x171c2dc88849bab 0x3766378863e9baf))) (q (q (w 0x92a6e2c6971b89 0x1f6c419814719e2 0x1c52419c851109a 0x317a6edc31d09da) (w 0x13342214ddd8ec6 0x37861af88829bbf 0x274c1ad8bd70725 0x5d404f878697af)) (q (w 0x7c2b589cc9bc7 0x220c63582531382 0x2d1c4e5815f02ae 0x2bac2a7456b86b6) (w 0x27226f2c437172a 0x3cc4414de78af2 0xf2c6f4cb8f06f6 0x2a7c644839304fe)))) (q (q (q (w 0x27426f5c35b13a6 0x1adc35089c91bca 0x15944e54ded8466 0x220c08d8c6a9bdf) (w 0x46e1ad814f0296 0x220a6f8c1191105 0x37d60798df3824e 0x274c2f089d31b8d)) (q (w 0x206c6a945e19bd6 0x7c41fc4dc780fa 0x1740b28d1f1bd7 0x2d1c4e98b870626) (w 0x371c4e441658a8a 0x2a9268fc6670d56 0x1e226e3c07d086e 0x54c4d382051a3e))) (q (q (w 0x15ac0b2825f1106 0x17414d812b02d2 0x37d45a383d1131a 0xd6c02e8de900ba) (w 0x220a0b2c35b0726 0x2e3c1bd80f31912 0x298c5c3456b86b6 0x274c0b289c10ad6)) (q (w 0x31720b2ca9f06b6 0x1f144ea8a9f02fe 0x27644e9857f139a 0x5960b2896b0bc2) (w 0x193a2b5c57d12d5 0x8dc119877f086e 0x1dcc36986228aff 0x15fc4e88693139e))))) (q (q (q (q (w 0x15be2b789c88bc3 0x204e11882331025 0xe4a27ec12709f9 0x2d1e1ad837d0562) (w 0x46444182850725 0x27525c7c35b168e 0x1e9c4e4871f0d4e 0x211c49a88131986)) (q (w 0x1e1c3c5892d1246 0x272c2cf876b0ef6 0x55c2a1862912d6 0x2a7c63482630296) (w 0xdec1be8b91076a 0x322444181190a6a 0x275c3b6866706b6 0x18a65c789c102ca))) (q (q (w 0x15cc38fc7c31399 0x347e0b289d7171f 0xd6c6358bd70d79 0x18a40938b4702ca) (w 0x30ec14e46299a3e 0x274c63e8c71017e 0x275205fc79306b6 0x2fe05f829d8f8e)) (q (w 0x27641ad89d319c5 0x27c0bd46298c52 0x1af627e8882813f 0xd6c1cb82850232) (w 0xe4c02e86bc872f 0xe5e1ad839701e6 0x1af614280f902c5 0x2f525a3c35b09f9)))) (q (q (q (w 0x298c1cb835b13a6 0x15ec4e4439786b6 0xa344e882331bca 0x272c08d89cf0726) (w 0xd6c54f812b02a2 0x2f562e787bc8237 0x25ac1ad8c6f0236 0x7c2b089cc8237)) (q (w 0x57c0ab888318d6 0x46c54f835b1396 0x306a5ebc3971382 0x31c44ec4c1b851a) (w 0x5944eb835b0eda 0x274c613871e98fb 0x1dc4a48cc713b2 0x8c449688470552))) (q (q (w 0xe5c4e08c7d0f0e 0x2f5c3bd82330236 0x273a08dc16513ae 0x19e434289d11836) (w 0x275c1ad8c6f0236 0xe5c4e0862902ca 0xe4c1458df28237 0x46c54f80f306b6)) (q (w 0x18ec12d82da8237 0x274c1e586e1008e 0x1a2c4ea811b0c52 0x274434289cf0c32) (w 0x27040b289d70cf2 0x1c0c6294629872e 0x1f0c5ebc9cd1706 0x1a2c4ea862913b2)))))) (q (q (q (q (q (w 0x19e44e8868f1392 0xe5c4e08685139e 0x2e1a314c16513ae 0x308208dc11b13a6) (w 0x275a613c11b06b6 0x2fe1cb8165017e 0x2fc4e6811b1645 0x252403b82a8817f)) (q (w 0x24b41fa822d108e 0x1db43e18787139a 0x8c411980bf13b2 0x25ac3bd811b0c52) (w 0x275c1cb89c1184e 0x2c441411b82ca 0x7e21cbc9530022 0x1f044e689d50bca))) (q (q (w 0x272c0b289d70f86 0x2fc4ec411b8236 0x23dc32540bf8236 0x1da41be411b90da) (w 0x18a669e838e82cb 0x254e11a82330f0e 0x220a3d6c6f50f59 0x2c8e005800f0022)) (q (w 0x1363cf85bd0099 0x28ba613c13d071d 0x1e246f68c7d8b9e 0x347e356878899c7) (w 0x271409e8ce3139e 0x338e2b58def017e 0x192a6f4c13d0ad5 0x1ac44e889d50e3a)))) (q (q (q (w 0x330c03e89c90d3e 0x21b43e788f70552 0x8d4119813d071e 0x338c4e082370462) (w 0x27143c187890cce 0x192a6f6c56b017e 0x274458d87811b0e 0x7c6a98693107e)) (q (w 0x15c44e4896b00fa 0x271411b82330ada 0x270402689cd017e 0x272c3c4866719c6) (w 0x1d142a8456d9bda 0x30ec1a4885a8ae3 0x1e4c4e983d307e6 0x27342b689d7053a))) (q (q (w 0x4f44a9404d809a 0x27143c18dee853b 0x1bec5ea456d817e 0x1ace359878890b7) (w 0x274c2f685f31645 0x1604613896a8bdb 0x1b4c31188f110e2 0x1aac4ea89cf0ee6)) (q (w 0x8c411a82330d62 0x276405f89c5046e 0x15944e5856d009a 0x23dc2f045f38cce) (w 0x8c4435886d11d2 0xe3a2f0c667046e 0x8d4119856d1bd2 0x15944e580bf138a))))) (q (q (q (q (w 0x1344ec85e10adb 0x17cc4e485651396 0x23ec438856c8bc3 0x275434c89d10afe) (w 0x199c2b289cb0bc2 0x15b63c485f31392 0x1bec3b088690ca5 0x8dc11987bd0f76)) (q (w 0x61c11489488bc3 0x354c095806500f6 0x8cc4388847071e 0x2fc4e2877d046a) (w 0x47c2f9c56d13ae 0x8ac1fa4653925a 0x27342f2885d0d63 0x1344ec89d30f86))) (q (q (w 0xb6a5eac56d13ae 0x1b94613cb871b76 0x95415d863b0506 0x273c4e083490c32) (w 0x1a24341868f13aa 0x15b44eb89d30cce 0xaec1418c2699c7 0x18ec4e983490dca)) (q (w 0x309e34b861904aa 0x2e340178d17012d 0x1bdc5a082d5079e 0x18ec31e84bf184e) (w 0x274c30c869704aa 0x254c09a89a708be 0x24b442388131382 0x1344ec876d0f0e)))) (q (q (q (w 0x25ac05f89c50efa 0x15b44eb8ce317aa 0xde461b8de09683 0xb0c1448283170e) (w 0x25a61bc9d30576 0x198c18f80550192 0x2e1c14187071b7a 0x1a7461b825307e6)) (q (w 0x33e436989d50692 0x204c4e08b41139e 0x4d442388e9134e 0x1e1c4a9892d1246) (w 0x1df44e9845f19c6 0x25ac02689d90eda 0x27142b689d717aa 0x158c4e44b41817e))) (q (q (w 0x1f044ec4b419682 0x2f562b689d7009a 0x1f044ea4c3793aa 0x27143be829c9a2f) (w 0x15b44eb876d017e 0x2d6214ec04d13b2 0x2734381864d0a3a 0x1344ec89d30f86)) (q (w 0x1a741a4856d13ae 0x2c244d3451d984e 0xa744a9896b028a 0xd2428e89c919c6) (w 0x1db405f89c50efa 0x1344ec856d13ae 0x25aa28ecb411396 0x338c14e87870ca6))))))) (q (q (q (q (q (q (w 0x1db405f89c50efa 0x1344ec856d13ae 0x25aa326cb411396 0x21c41c7813d0af6) (w 0x1df411a8233125a 0x2fc4e2856d13ae 0x19344e48b411396 0x273a329c51d1382)) (q (w 0x27144a887c317ae 0x15b44eb876d017e 0x19344e4804d13b2 0x30dc329851d1382) (w 0x273c3698cf88a3b 0x194e3818b688c9b 0x5ea5a0c3c51b75 0x31044414bd7841a))) (q (q (w 0xb0c02989f9189a 0x2f544ea86a90576 0x9544e98b4115ea 0x220c0158df09107) (w 0x1aa416182bb00a6 0x2d0457a8bd513aa 0x2522441c9d304aa 0xc8403b83f10436)) (q (w 0x269c4238cc31aa6 0x254c3c38135125a 0x1344ec876d0efa 0x274433c80bf138a) (w 0x309e2b689d70a3a 0x37407284bd0bd9 0x252410d80c903fe 0x354c190806500ee)))) (q (q (q (w 0x2e1c4d388471986 0x309c0958135125a 0x1df44e989530f0e 0x272c02689d90eda) (w 0x19e405f89c5053a 0x15b44eb851d13a2 0x269a2f6c8831382 0x27140a2811f1642)) (q (w 0x15ba4a4c12b017e 0x14744e886790be6 0x272c08f856d13ae 0x211c6a980651292) (w 0x1df44a98787125a 0x271402689d90eda 0x220c4e08679017e 0x15b44eb851d13a2))) (q (q (w 0x17ce5578d548adf 0x15be2b785ed12d5 0x17822f6c77d0f0d 0xe3c4d3812b0bea) (w 0x24844388b1b0bb2 0x1df411a8233125a 0x273c335829d1396 0x15b44eb851d13a2)) (q (w 0x1e1c2b780bf138a 0x1db405f89c50efa 0x273c335804d13b2 0x275c28e89d10ade) (w 0x8ac62e40bf8ada 0x2f544ea87c3139a 0x275c02689d913a6 0x13605f896b0ada))))) (q (q (q (q (w 0x115a05fc57d13ad 0x15dc38f429d89ca 0x275228ec57d13ae 0x1e8c3e28cf90d4a) (w 0x15d44e687890cce 0x23a4587823106da 0x8d402689c30eea 0x270c3ba864c8adb)) (q (w 0x2e3c4e4456f809a 0x150a2f0c56d13ae 0x89c1fa464d883e 0x252622f85831107) (w 0x17824a9cca70c49 0xdb41da85451292 0x15b41b88109131a 0x8c411a8b0f0eea))) (q (q (w 0x1344e1851d12d6 0x15b610183f68a3b 0x27322f0c7091b4d 0xa2422b49498aee) (w 0x1cf432e865f0a1e 0x273c30c87031706 0x1a3c34189d11382 0x199c2a289c90cee)) (q (w 0x27342b987c3139a 0x270c3ba87870f86 0x345c28e8923009a 0x275a05fc0bf134f) (w 0x2702590c9a70f12 0x15fc4e886a11026 0x25ac5908de7171f 0x147447a8841017e)))) (q (q (q (w 0x2c8205fc9a713ae 0x28e205fc0bf0cce 0xd841c9451d8e06 0x2c661da8b18934f) (w 0x1ebc590c5c91319 0xdb41b883b50212 0x14fe29f8cd497ab 0x1ec4613c7610a85)) (q (w 0x1b44207898d0b92 0x189407f8109076a 0x23a41b8836d19f2 0x2e5447d88f50fce) (w 0x27244e789d10eee 0x8cc35b86ad0d42 0x270c11b8231046a 0x199c05f89d9009a))) (q (q (w 0x2c843d942338f12 0xdb43688109076a 0x273c3bb862306e2 0x2c6c2bf89d10d26) (w 0x210441f8b0f11d2 0x27042bc89c91026 0x8dc11882350466 0x2fc4ec804d1386)) (q (w 0x15f44b587890cce 0x8de3858c8c8467 0x27543c98db51876 0x3b22bfc9d30f8e) (w 0x27542bf89cf0cd6 0x3b63c387c70cce 0x274c3e38c1113a9 0x8cc4eb80bf13b2)))))) (q (q (q (w 0x178c4e983968aff 0x33e433e89d4872f 0xe5c37686e7139e 0x1b445d68a2f09d2) (w 0x1344e187711582 0x15fc4a443978b7a 0x23b41cb457f92d6 0x2b541da836d10c6)) (q (w 0x276411882350b7a 0x8cc4eb8771017e 0x3b21cbc04d1386 0x2fc4ec8b0f1246) (w 0x275c02689c30ee2 0x2f541cb89cd0466 0x8c411a857f0f26 0x275c3b880bf13b2))) (w 0x13602689c30466 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(15,8412530502476195242009),(19,126033025614159698469126149),(20,515044718053547161499015979150),(34,120960709066900),(35,1139543212245352635),(36,107598678058756989990314020),(38,7919558691),(43,1004398385019674767),(79,1697874653382606856),(81,3088743),(88,4462669916623847844076646281920645),(94,1616858794599284840),(96,99135754568056224505602065),(97,72846340826363998915141768),(104,113260906021007),(107,12282405030),(108,1085489568604741789),(120,130869245464505973024653331),(137,8449424035159406223507),(138,139104395911375),(141,93998336402091954316001318),(164,108203325436006141721624614),(170,1607802660835196936),(178,116010624778388),(182,12617883813),(197,1022563257273840241868556894227),(199,16175128798),(201,16175186097),(203,8043618174189278814354),(205,1116994974048518160),(207,990912328638914717),(208,9224371956933029240979),(217,139103053652156),(226,2271899778577775274351287710793772),(239,2515296122367639808584604935618594),(243,99135754491495030974652441),(244,99135754586070623149162501),(245,8892375605650314944687),(246,9298244507667832733726),(252,16175055029),(266,5030552625516973389041000359534712),(283,1139543212916818109),(292,10773389459995748507652),(293,10773348923201055662084),(316,10846928735012546469894),(317,10847144907794660253702),(318,10847144912193109417990),(329,70126220951332925597876358),(334,1076477972109123718),(337,13134604256868827963428),(354,138552894521416),(356,99135754568059523376398344),(357,981902380337037398),(358,15973769438),(359,299617157098853675141968347144),(360,8117513251720191443078),(363,72846562326915467196104877),(369,10330505466592283009044),(372,28317776302989068642130713059196548773031746617348),(388,9297974246605583335548),(407,886400735277397600364078424137),(437,1387141674136010772),(441,1139543212245614780),(452,1396149973036613654),(456,6715326459403781218327),(466,1270082716897075218),(467,881451091183166767883663024196),(471,100067639189659),(480,10330424401798990340103),(481,89464347758918367367462917),(485,1139539361270243502),(486,1139539361270186141),(493,16779190479),(494,1139548159443640477),(495,15089733908562725355524),(499,8634103167071704154212),(500,122060220711062),(502,9150589481488167305336),(510,80273342496835),(514,1491011),(515,108311694327940),(516,109411205955716),(517,116008275722372),(518,124804368744580),(522,108203214755541699262603271),(523,1459208065542299652),(524,1459221259950268420),(534,1026932878649892996),(544,1135029716073283614),(545,12027736546106405347334),(546,12282405021),(554,1035945575865450695),(555,963883583378350214),(556,1035941177416278150),(557,1035945575462789254),(558,1035945575865442438),(577,9335169515515287289976),(578,12396716470724299653136),(579,137455128600798),(580,1085494517279801510),(581,89464348029139843910148101),(582,16779190447),(583,12282404887),(584,15053020595190753755202),(586,112709740839044),(589,113809252466820),(592,120406322233476),(593,1053969318680035478),(596,89464348038150891455676424),(597,108202919607636520111366185),(598,108203325463028289376133158),(600,18740379517029239962648584),(602,126035128835749417312296977),(608,564567156582745544208336289949),(616,108203214755541699263078479),(617,10367538587771379154952),(620,10367538570177045364744),(635,257506036793989633953746812936),(638,99517749076101),(654,1121528813937549538),(668,1459210814321369092),(669,1044934630963486856),(671,1121526065091354845),(679,1540282755446259734),(682,1265563178176659478),(693,16710393880),(694,12617908257),(695,13135108669923302113315),(696,12618104435501102194710),(708,36574286079820937403113480),(711,16980476092),(712,1085495069048881318),(721,1818803),(724,1135044559480258590),(726,1026930674324349033),(741,1139543210634739869),(748,93696104699460626340372505),(752,1085495067438293168),(758,1693419988130267191),(761,1400686012485501032),(766,126035128849273411609174061),(769,132503768916113),(770,13208332683068297371689),(781,15436906723),(788,13909376486572957155350),(806,1031445275041407124),(809,623994626214584628575450038444),(813,131404995559591),(856,15101034649),(857,16712081577),(862,529893651406141811864989008023),(866,132506654974153),(867,1769982831532654650),(870,103366241173637),(878,13429734148748914294828),(879,13429788193594314162220),(889,1135039063399366860),(890,1080994217999302828),(891,1135039063399170220),(892,1135037413527748780),(896,1648379043718479918),(906,1080995317645164718),(911,123153691910179),(914,137455128649961),(919,1085498915863101600),(928,10367606130769331109908),(933,9335133490566760202421),(934,9150670547930928717944),(942,130568490055422470280331314),(968,12618036868861838114889),(982,76473782543651418662207660),(998,14351864145614343290884),(999,3481897),(1000,14499438098204019703812),(1001,14647012050793696116740),(1002,10957897438628055236646),(1003,124824616366432827151122451),(1004,12101951378659562012680),(1005,14942159955973048942596),(1006,7748447747163028619411),(1007,1126024165750956215),(1008,70730204155725630730969234),(1009,31133308234815862091358230),(1010,3514653),(1011,3547445),(1012,129660319644891343849947155),(1013,15237542059880044871702),(1017,136905372786910),(1018,2941239),(1019,1004420927825969182),(1020,8412724170455587283040),(1021,15680200859556904206344),(1022,3481873),(1023,3514641),(1024,139100503318692),(1025,14352044302795457003554),(1026,14499618255385133416482),(1027,14352044320389790793794),(1028,14499618272979467206722),(1030,3252501),(1031,1080989261941514281),(1032,1085495069048963248),(1034,107598678076773038438522948),(1037,1337586683192983560),(1039,3514649),(1040,3547417),(1043,3318043),(1044,3416349),(1045,257506036793998641153001570312),(1046,3547421),(1047,137453853335751),(1048,128655008456849),(1049,1900382778440186671201445867713481947895299497678977777668),(1051,132506856145073),(1053,3252519),(1057,2433305),(1059,3547433),(1060,14942340130748496445506),(1061,84931392507254564823752729),(1062,14610298719827390726178),(1063,126035018123768025208995866),(1064,14905446625006743552034),(1065,15089914065743839068194),(1068,138000857333908),(1069,909407),(1070,1053969321297420469),(1072,2531609),(1075,115154169283443240294711316),(1076,999917328870326343),(1080,3547447),(1081,126035018231867610875183154),(1082,15348127970173423058976),(1083,99516809453716),(1084,900819436108496912),(1086,1080963427042459664),(1087,108202698242201285109932073),(1089,15101034653),(1090,1080983771162443888),(1092,3219781),(1093,3252549),(1094,3285317),(1095,3318085),(1097,1080963974516449334),(1098,3252551),(1099,1135039059707306038),(1103,3481929),(1104,15827774833589406449672),(1106,103915996545052),(1107,139104999809212),(1108,14610298737421724516418),(1109,2941209),(1110,756685010740740136),(1111,1026900988382969956),(1112,66498484090639526938181777),(1113,16980517069),(1115,3383639),(1118,3514711),(1120,900800198816596040),(1121,1134987379439861884),(1122,1080944183911415920),(1126,963850593599782998),(1128,9335137988668359819350),(1129,107599010100150317097787465),(1130,819735405523927094),(1131,72845455265533977341075596),(1136,3514721),(1137,1035908187637710950),(1140,3416421),(1141,3449189),(1142,3481957),(1143,1080981566702493782),(1145,2941225),(1147,3481959),(1151,684627416702812184),(1152,53198639737299335484866695),(1155,1008886589873487968),(1158,810728206269186100),(1159,657604719426961424),(1162,3481969),(1163,7221300425027028199148616788811796),(1164,84931208287543697500405808),(1165,881448370804924729786653646889),(1166,126034354072493372836585513),(1167,1026930674324283433),(1170,3449209),(1171,8486326530506617061529),(1175,3434472669205577010996348624683282611283591174),(1176,8412530547011919970441),(1177,1117012568181407864),(1178,3416445),(1179,8560329705973257527465),(1182,8892402627798036652237),(1187,1067478469435760772),(1192,13872496542762947502121),(1193,7221082575991346526734764930252836),(1210,1139548160584810669),(1217,981897982155882520),(1226,9335178533160573698252),(1235,12550856870),(1239,711649014467035166),(1251,571997214337965579348380541060),(1264,13909367482122682908692),(1276,1031423831812767891),(1286,100616455241875),(1287,32519705015408352836630375904680141983094006906914),(1294,7895918079571503816727),(1299,8486403092793753395252),(1301,1085497268071956649),(1303,2072798),(1305,65969876167093161302309371872576454660),(1307,9298240002412830990441),(1308,1121527164670107874),(1309,1253443),(1311,1080990362527146085),(1313,1116972980930379896),(1315,138553766912117),(1321,1765472634030112814),(1329,100617260753065),(1359,12282405014),(1360,846776247090651269),(1361,28412966809682178847457288),(1362,3579060201952221798408),(1363,12618009843414641926169),(1364,2810185),(1365,1481735960290443286),(1366,7261870196598804012851693875413014),(1367,3383607),(1368,2547993),(1369,292172589650934328110566522900),(1370,1071984270166614182),(1371,544759509646406076895413289100),(1372,2393557092255444932944096265420817),(1373,1540282755446104086),(1374,11437512784544503603222),(1375,11437373172956055117855),(1376,16980476124),(1377,93091568025196665124397081),(1378,2150158270771006118241827568320546),(1379,8744567407048492089396),(1380,1134995625105686558),(1381,108203214782563847118823494),(1382,98964100153396),(1383,10268639304),(1384,136899398795288),(1385,8053653528),(1386,16980345020),(1387,1116981226327769118),(1388,11363716799950899027988),(1389,139104396026076),(1390,122608969900183),(1391,88520954478622),(1392,92369245175848),(1393,16980345013),(1394,123155570753608),(1395,10268442696),(1396,16778977439),(1397,2941271),(1398,16779190503),(1399,16980517095),(1400,905331838540906661),(1401,12281241623),(1402,128655344148649),(1403,1873515038850056200),(1404,11363739315200122454036),(1405,132507191689388),(1406,139104396107965),(1407,12617949331),(1408,109413554888838),(1409,16174776489),(1410,846776247359185044),(1411,139104999932085),(1412,11812462745),(1413,3088693),(1414,107598678058756988312379428),(1415,3416373),(1416,10367592619970448998420),(1417,100617059377302),(1418,810736453881167924),(1419,963858841211764822),(1420,139102985756733),(1421,3383655),(1422,2941285),(1423,107900983300638041969311782),(1425,1053962173398220835),(1426,1040442026653720711),(1427,123705729663118),(1428,703187724824897537175839735820),(1429,8892402627794479456421),(1430,1085478022457639048),(1431,2531625),(1432,1044961022799585444),(1433,1017933926738911410),(1434,16980492510),(1435,5829855722268025618455),(1436,5608458756888971116553),(1437,1035950524204638342),(1438,2150098843603384418178676142686212),(1439,623994323983129723818510745796),(1440,125906632220841),(1441,11363716799950899028004),(1442,115461875466333),(1443,100617462030469),(1444,1139548160853319900),(1445,9335097462319832735940),(1446,11437512784544503603238),(1447,12654997889560707645462),(1448,89464348029142593159110694),(1449,1053942930132549804),(1450,11812470845),(1451,128653532045457),(1452,623994626362167588914137268428),(1453,9261274453928635383966),(1454,16845750444),(1455,28412966809694825110355993),(1456,3514697),(1457,1085498367650693229),(1458,11812462749),(1459,12617900199),(1460,623994626362167588914137006252),(1461,99135643779503741924089881),(1462,10330361346455935041553),(1463,139104396066976),(1464,125356406153333),(1465,103366375415972),(1466,6641476438213530296372),(1467,8634116660276118233255),(1468,99136086609449551411879961),(1469,66497856896837421320347788),(1470,99136086640987943144570948),(1471,11437512804885938495526),(1472,99135754459968184181399577),(1473,16175128753),(1474,1261096408027660296),(1475,128655545508014),(1476,1391629878721413128),(1477,2924873),(1478,1044962122310688903),(1479,7261835573874783879067065920020505),(1480,99517749108884),(1481,2109568691251538281200733216997384),(1482,13208332683068834390054),(1483,900799097895395409),(1484,8892375604549595537584),(1485,756683907134595081),(1486,9335097462319832473764),(1487,136900472651816),(1488,26297162157928486757777430),(1489,1540314091997552710),(1490,7895855029175781105673),(1491,8855464068462723014696),(1492,103365905473681),(1493,1126003273486491802),(1494,2072814),(1495,10367592616121956859924),(1496,11437512780696078565398),(1497,812155164439587352626661474312),(1498,846844682976043694841674383382),(1499,1044961022799282309),(1500,12618104419006816870422),(1501,10330415389651463372805),(1502,89464237222577360865640456),(1503,7674638256168252850185),(1504,1481701871268839432),(1505,12282150963),(1506,120960373522453),(1507,762637562868388334203147034674),(1508,89464237222577360865640473),(1509,137454121574547),(1510,7748434239113395355795),(1511,1126028015450906802),(1512,124258908332187),(1513,15200585535083281694788),(1515,10330307299411780313096),(1516,136905304703072),(1517,138555176222816),(1518,13171443669380897226788),(1519,107598678076773038303895588),(1520,8412616116501197168692),(1521,1085498367650930864),(1522,113260906135695),(1523,279796513545776008663348224020),(1524,89464679944432381115809817),(1525,1022574139820154865835366203414),(1526,128655008465041),(1527,139100369068205),(1528,99136086640974748803276808),(1529,62870636662092569238446216),(1530,136354542321736),(1531,16712081639),(1532,1121523316177813670),(1533,963857191877664901),(1534,1076488969305669804),(1535,1080995313484038288),(1536,9150553435095270719608),(1537,16779059415),(1538,136354542321750),(1539,900799093062967305),(1540,103915996954748),(1541,128655545450653),(1542,16779059359),(1543,272378244514514778272773226518),(1544,16980517098),(1545,980480550969046753614878007362),(1546,66497856833789775383339156),(1547,59489889687644719326842746525016703014),(1548,12654934849062871531528),(1549,8781695141208258961583),(1550,132506855932061),(1551,940872213290279999756806357052),(1552,103366241173657),(1553,11745419424),(1554,12282380311),(1555,138003474841748),(1556,1044962122310148135),(1557,127005875388591),(1558,15101321392),(1559,7261949424761318277198634274832406),(1560,1697908742404227094),(1561,9224218816401005338781),(1562,139104060448956),(1564,1035937873579024425),(1565,1139548160853319868),(1566,8855401035659521876039),(1567,108203214796074095909396553),(1569,1949923),(1570,130857387475110),(1571,124807187701924),(1572,12101951378660031799304),(1573,99136086640974748669124625),(1574,124806717800596),(1575,16778666159),(1576,9298185943824139755625),(1577,8892402626148500578480),(1578,1067447680156934276),(1579,9150620954448621805607),(1580,8449626707038779580580),(1581,99135754491495030840434705),(1582,132506856104096),(1583,100617260753056),(1584,1080989263015518249),(1585,8855256897381701705751),(1586,886400735498763035596462563366),(1587,8486403086198965608488),(1588,1049447026616762533),(1589,1031423832416747653),(1590,2048111),(1591,131403921899695),(1592,139100503294127),(1593,108203214782563847118823462),(1594,100617059303574),(1595,66497856797758229383905413),(1596,8560320682280187363476),(1597,138004749852849),(1598,2072671),(1599,8412530547011919970436),(1600,123705259655192),(1601,9298239956233342033961),(1602,8855473062466562695209),(1603,15100936351),(1604,12282404999),(1605,16980459680),(1606,139103925936302),(1607,1135011022027219100),(1608,139103926231185),(1609,1949875),(1610,1071984270167023814),(1611,12654934852911363571720),(1612,16175055020),(1613,1080973869852729385),(1614,100617461948569),(1615,9297978755151536250903),(1616,1130533264211607716),(1617,14899593388),(1618,125355601207437),(1620,120960977502356),(1621,564567155771003225575670390932),(1622,99136086640987943144554504),(1623,1080994217999442085),(1624,17614360195764927671581866039235985412),(1625,9335079442970970595496),(1626,1134999472658194472),(1627,128655344148625),(1628,8892375604550803300525),(1629,119988322814686348131360772),(1630,10330320812410021150725),(1631,15237542081323005001750),(1632,16778125407),(1634,11437512784544503349267),(1635,139100503318676),(1636,118209782366367),(1637,16712081637),(1638,3088681),(1639,1117018059497611305),(1640,16980304031),(1641,1062977070912282820),(1643,1139547059596656760),(1644,11437512796089845473302),(1645,139102986404027),(1646,163423802475829895813851561988),(1647,887303695062114436),(1648,1080995317645303982),(1650,62871706577752443885592712),(1651,304930057210720372840730451391680854769804),(1652,37222603058978762911321896711393214600),(1653,1139547058992545912),(1654,1002751380351690879196421210116),(1655,12618036868861838041110),(1656,93696104699460626541625351),(1657,15973408934),(1658,15503646895),(1659,1035923583082487959),(1661,10330505466592283009046),(1662,93696104730988573517668377),(1663,107599010140684363347304516),(1664,76170738873498934113280067),(1665,32038858784285829523324958),(1666,128657759920285),(1667,2072733),(1668,136905171460325),(1669,1135043453593198689),(1670,16711999717),(1671,31240913386210107012429784649009799789119212298244),(1672,16980082861),(1673,103365905473693),(1674,2393596711475411674350242536931350),(1676,1053945679381242001),(1677,103669742931986839857840166),(1678,122058073063596),(1679,16711983273),(1680,53198824209243672341971077),(1681,277330607474187983474303189008),(1682,1035925232349929606),(1683,12433582936723997425730),(1684,2271892346101135253292025345753104),(1685,15200585535083281694728),(1686,8892393620598513279152),(1687,13429788193594314162225),(1688,188188649182078803550041849860),(1689,22972247214591635890520070),(1690,103366375415956),(1691,99136086640974748803342353),(1692,107598678099293235598630948),(1693,103367511400510442147602457),(1694,3088695),(1695,1126026915805282482),(1696,10330415389651731947542),(1697,990907378890416262),(1698,16175055023),(1699,132506050797744),(1700,108203214755541697383784486),(1701,999895335282401430),(1702,9298127387684947132540),(1703,1040432131183288470),(1704,93696104699460627078701094),(1707,8892344075504718184593),(1708,108203214755541699464142895),(1709,16980517071),(1710,8781695141208057831625),(1711,4464598511778985189412),(1712,1044962122311262409),(1713,815247201072742524),(1714,15973753039),(1715,16175079631),(1716,70126147096801536703266948),(1717,1135039063399170189),(1718,8560329682331811217544),(1719,139104396026044),(1720,1013431975908999325),(1721,1648379043718479911),(1722,139104060407965),(1723,1040455772629680294),(1724,139104999932061),(1725,1607851595344543848),(1726,574474002033395901436303573126),(1727,132506722296016),(1728,15973752991),(1729,16174932127),(1730,16980476129),(1731,2072687),(1732,1013431976714698909),(1733,71637304344289428509073540),(1734,136905171468519),(1735,10330505461644010897425),(1736,136905372786917),(1737,11363757332347545362452),(1738,8560081976655523029127),(1739,13872496543863465910313),(1740,16175055055),(1741,16980344989),(1742,1013430876397371551),(1743,1085497268139327657),(1744,1013430877135978650),(1745,1712335),(1746,1135039063399170237),(1748,8892393620597305114799),(1749,9150634525732254580777),(1750,810740302977540228),(1751,108205022599515166208704582),(1752,1031424932129874068),(1753,8523301078498788278405),(1755,846844682976075229384914812950),(1756,103366643851428),(1758,8892375605646892277896),(1759,887308094182588581),(1760,76473450466229845700804776),(1761,59488916131983744046680402108340305926),(1762,1040457421293019305),(1763,31133418915280303409061913),(1764,123707676033183),(1765,99516138307731),(1766,1080990362527146057),(1767,1693419988264484917),(1768,846844682976075229385384714262),(1769,15237433991081979469849),(1770,10330415389101976133654),(1771,1080985420429500528),(1772,8449626711987856973988),(1773,131957436235919),(1774,138000991641760),(1775,12027736547755672788998),(1777,299617157098853675141968347156),(1778,31133566520765789206003734),(1781,122607358959767),(1783,16710811683)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743026,get4 s2743026 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743026 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274c2c78cf51919 0x1a4c17986f4817f 0x2fc3c483f3114e 0x274c3c98aef191a) (w 0x27143bd89d719ea 0x1343bf89d10f06 0x2c6c5c7856a817f 0x272447888e7108e)) (q (w 0x199c349869f0ade 0x275c3bf89d10f12 0x2fc4ec804d0ef6 0x2fc5fb89d4817f) (w 0x1dec4eb877f13a2 0x1c0c6c6404d809a 0x3b634c851c817f 0x2c8a118c04d1bdd))) (q (q (w 0x1b9c2c7423393a6 0x1c242f58c8d0466 0x274c5d68a2f0e16 0x2732119c04d1396) (w 0x1344e587c71806 0x27543c9823113ae 0x1342b089ca846b 0x8ce1198234809b)) (q (w 0x276211ac3d90b95 0x13438f42338466 0x13611889d70466 0x15a118ca3b12e5) (w 0x131c6b5405783ea 0x526335814883eb 0x2542119c66b0959 0x1a746de43978ede)))) (q (q (q (w 0x14763bb891a895b 0x229a2b5c66b1abd 0x1e0c69d456f8f26 0x172e00389c68aff) (w 0x245a38fc77f17d5 0x1e0c6db47b18eee 0x245e3078ce69027 0x12aa089c35f0225)) (q (w 0x21c2e544ab8cde 0x246e3528dc08b97 0x290a48bc17f122d 0x20024a4c9f1010e) (w 0x1ddc3124951849a 0x348a4b5c6170482 0x25ce02683b9077a 0x2636026810719d9))) (q (q (w 0x319a3f0c0110fc1 0x2ce44bb49c19872 0x35ec4b549c3980e 0x373a4e2c7790cd6) (w 0x2cf24e3c77113c2 0xc1c1cf80eb082a 0xe3c153837106da 0x21c442387e7169a)) (q (w 0x134138878106a2 0xa9c170836c9393 0xd4442387e71392 0x1f5415349c984e2) (w 0x1e043378d590622 0x1f6a3eac4ab04e2 0xe3c011841501d6 0x23a455783710c4a))))) (q (q (q (q (w 0x1ddc420883f161e 0x185c1c1840506a2 0x9c433782410f02 0x641b84023809a) (w 0x10141a887e71392 0x12bc20b44158706 0x1894311801d08c6 0x8c154841511e2)) (q (w 0x193c3bb8851111e 0x185c3c082710cde 0x1b0c12083510faa 0x1d72011c04d0956) (w 0x105a297c78f0a5e 0x1d7625788a91116 0x8c3ae852f1a61 0x188c23184af05ca))) (q (q (w 0x1ddc20a88f10c4a 0x1b0c3028383080a 0xaa402182a70956 0x1e04138866f0c9e) (w 0xdc2297c04d0c2e 0x1a41544605848e 0x13bc236475d84e6 0x2abc45b88128f1f)) (q (w 0x14b409885528fab 0x27263bf8437111f 0xc2c1838b7f0c95 0x1dec3bf8a88860f) (w 0x272e21b86488617 0x4f40bb49cd8c2e 0xf9e53e83e6939f 0x34ca4e8c04104f1)))) (q (q (q (w 0x1340bd817901d6 0x2756098855093a7 0x275e0428285057d 0x177e40488cf0bbd) (w 0x233e3bf84370aa5 0x1d1420886d50c41 0x14dc2af49d98eae 0x5041ac838e93c3)) (q (w 0xe5c3ea89209477 0x3792590c13d14fb 0xc6c15c4b238256 0x2ce63658b8715ea) (w 0xe0427e835d1926 0x2cf608f808d04a6 0x101c5bfc5cd0a85 0x150a5c7c4950942))) (q (q (w 0x1f0c5494bd5885a 0x300e3e38a9a97d7 0x2a3e54987c7151d 0x295261bcd0b1531) (w 0x16b62d68a7f0d06 0x30dc601c7c31805 0x2a4e5498c5c9883 0x1f0c54bca9718b9)) (q (w 0xf4c2be8c411526 0x2fac6044a9382fe 0xfbc15c8281170e 0x1da45c78085030e) (w 0x47c089825506fa 0xf441e9857d167a 0x149439d4beb9526 0x2e1c24c849f0d92)))))) (q (q (q (q (q (w 0xb0c14482810d72 0x2ce411483ef0572 0xd7c5c78085030e 0x2cf408f837d0ed2) (w 0xf141e9857d0af6 0x1b2c3dc449987a2 0x139422a449f8d9e 0x1ee418e80630caa)) (q (w 0x1d8420582811b2a 0x1c3422a80628d93 0x164c5ea4455863a 0x1ef4367c5f9092e) (w 0x1ae422a831f019e 0x12b462040cf8502 0x2e3c1408d95019e 0x15f42b3857b0d92))) (q (q (w 0x2bd45c383d107a6 0x2fac1e28b3d093e 0x47c54981870432 0x125c2cb8bd4819f) (w 0x1b2629a8dcb0356 0x47c0c38219019e 0xf441e2857b167a 0x2dfa067cbeb1526)) (q (w 0x1df45094187885a 0x6141fc4a938ef6 0xf1424f8af5019e 0x28843c18a66819f) (w 0xcc41f94b399526 0x2dfc54782da96ff 0x9341bd835d0afa 0x2a3e08f80cf0702)))) (q (q (q (w 0x61e249849d030d 0x33e0678b03151d 0xdec1ae8af507e5 0x2a3e0678a71023e) (w 0x1eec29987130bf1 0x1ae25c7c76b0f72 0x21761e7885d1932 0x2e3a0c3c1870d9d)) (q (w 0x21740c387610eca 0x36545c383d107a6 0x1b241ba89070502 0x15ec59e811f0932) (w 0x2e1c1e8857d0ace 0x33c53883c515ea 0xae20c3c17f151e 0x44c12a89070502))) (q (q (w 0x2e1c59e8185030e 0x29c454783c515ea 0xf1457a83f9019e 0x44e0678a71151e) (w 0x8641e28af507f1 0x33c5388a8f0226 0x44e3e08a72819f 0x2ff20c3c7c51531)) (q (w 0x295224cc6650d96 0x243a283c5070a06 0x257c007800b0022 0x145c2e086128d93) (w 0x1b3e47487b08d97 0x188c25786d71589 0x154236bc04d0c4a 0x110a42ec1370bb6))))) (q (q (q (q (w 0x1d942a1495f9132 0x24be026892e951f 0x283a59ec04d1961 0x1343e64a0f809a) (w 0x1602680048f9b 0xf7a3e8c04d0fa1 0x1343e943df809a 0x1f6e02687da8fa7)) (q (w 0x214a428c04d10a1 0x1344264853809a 0x200e0268802909b 0x28ca402c04d1009) (w 0x1345624a33809a 0x2e3e0268d22958b 0x33725eac04d1a65 0x1340ef4beb809a))) (q (q (w 0x2ff60268d0283bf 0xba2620c04d1975 0x13468742e9809a 0x136026883298cf) (w 0x1cfa419c5930bf1 0x159c5334ca789de 0x15f44bc4cb1930e 0x32c4661c5651977)) (q (w 0x33562be89849963 0x33763ed883d04f5 0x2792671c7db10a1 0x2592673ca5d0482) (w 0x1fb2676ca590a06 0x20d203fc07f0f9a 0x241a125c24b0fb6 0x29c4008800b001e)))) (q (q (q (w 0x29c61ef84908fdb 0x28bc2c984e91305 0x163c57184c3175a 0x88c1fb4cf987a6) (w 0xe3c3ac864a9a07 0x24b449088711636 0x345e12083709a1f 0xaea11bc2371759)) (q (w 0x75a691c2c1005a 0x16ba698c2ff05fa 0x92a699c807118e 0x861b6836f0042) (w 0x22a2125c25d0c81 0x2d4a69dc5d50ba2 0x2d4e1cc839504fe 0x150a05cc2ff0171))) (q (q (w 0x1d9c1d94d53824e 0x4f41c64d558ebe 0x19926afc3510f06 0x15422b4d6b84d2) (w 0x3636348865e9af7 0x19726cac2410559 0x110a6d3c65f00c2 0xaaa44ac8a9112a)) (q (w 0x5e2666c787199a 0x9c45904db58412 0x36de13882aa9643 0xe526ddc10317a9) (w 0x188a6dec39319ee 0x2bac3c84bdd97ba 0x2a7c67b83929b83 0x15e435d4cf786b6))))))) (q (q (q (q (q (q (w 0x379e3e387ec9bc3 0xdb26f4c43708cd 0x4f43ea4ded965e 0x37c603e8c489bdf) (w 0x2e8a4afc3df12bd 0x2e8e332839b085e 0x37ce31d8dbf0c71 0x15426fac42b0c7d)) (q (w 0x33642bf4df78282 0x22dc4968871027a 0xbac3114cd99242 0xd5459e42e785ce) (w 0x10dc60b42eb86a6 0x10fc0a38c2e982f 0x37e60a287e2985f 0x305a6fdc07d0559))) (q (q (w 0x116260bc8b71636 0x1bfc5624dfd80c2 0x37fe45b88ce8dff 0x20f66e187db1079) (w 0x370e3108b8b08cd 0xdb2700c71f102d 0x1162701c2410eee 0xdc1304e0580b6)) (q (w 0x189412486209c0f 0x38260818a708493 0x2e3c705c35306d9 0x224420c497392e6) (w 0x383e59e864e9c1b 0x2f32285cd270a15 0x2f3629a836302a6 0x349e139843f0291)))) (q (q (q (w 0x1f4a708c07d08dd 0x204a709c84d04de 0x4ec1ef481384e2 0x1c43e94e158262) (w 0x11dc23886409c2f 0x11de290873a88e3 0x1f4a70cc07b08d9 0x202c0874e1b828e)) (q (w 0x9dc617410f8f9a 0xc34188864a9017 0x38762ae8664985f 0x90430b84150551) (w 0x1a409d8176882b 0x10c02582aa9c3f 0x17a451744438886 0xf7c21f85529c43))) (q (q (w 0xe6c4c94e239c2a 0x31ce14f8c729c4b 0x39427380c508b9 0x17a46ab4e2788fe) (w 0xab4182827c9c53 0x1dc1564e2b8552 0x38be43d83ea9c5b 0x26d2659c3d31965)) (q (w 0x27fa718c217044e 0x38ce4d58a0b1c42 0x36471ac3d51931 0x38de1ab885081b3) (w 0x327650f8c9d1375 0x33e64b78cf91311 0xf0a71cca9f1445 0x20e471543c38032))))) (q (q (q (q (w 0x38f6191884c9c77 0x38fe34887031929 0x39065358e21136d 0x390e19483251099) (w 0x1902193c3271c79 0x382a71ec6e10d4e 0x2b8c53b4e0b8772 0x37244b44e4593fe)) (q (w 0x38f417a8c989c8f 0x36b2724c7931876 0x392e31f8dad8066 0xd541a98b3d0c95) (w 0x8ec1dd836a9c9b 0x1fa60a087e89c9f 0x363630c87031b19 0x1b621c806d08d5))) (q (q (w 0x27fa728c2710ca1 0x394e53b8a151002 0x52c72ac14f1185 0x288c1ad8c6b153e) (w 0x395e50589891506 0x18e272cc4e50e6d 0x1c4459a4e5b8ebe 0x397e34886389cbb)) (q (w 0xaa2662c1411989 0x28ec1ef8025003a 0x280c6c68a069cc3 0x1bbc1304e639402) (w 0x397e30c8e5e9ccb 0x128a16dc49f05b5 0x127c5b444a3893e 0xf3624f83cc96d3)))) (q (q (q (w 0x2e1a59fc49f167d 0x127c6054b87893e 0x2d6624f8b589817 0x323262ec49f18b9) (w 0x127c1e54c8d893e 0x2fb624f8bec8797 0x32da005c49f0015 0x127c0074cb7893e)) (q (w 0x4624f8010801f 0x20c2608c49f1821 0x127c41b4831893e 0x2dbe24f8b6e906f) (w 0x3072645c49f1915 0x127c5ab4c1d893e 0x341624f8d0496af 0x3462648c49f1921))) (q (q (w 0x127c57a4d19893e 0x1f8624f87e095eb 0x2dda329c49f0ca5 0x127c11b4b77893e) (w 0x127e24f8b52846f 0x1ef41fa87111811 0x25ec10f896896a7 0x317c6de4adf95be)) (q (w 0x2c4864e6786b6 0x39ae19083f89cd3 0x177e56283e30bbd 0x39b6005801111a9) (w 0x238a737c0111185 0x39c60058011001e 0x39ce10d82171289 0xfd273ac34907f1)))))) (q (q (q (q (q (w 0x39de1fc8331170e 0x39a6008800f1cd1 0x1aa412886e50c75 0x94437286409cf3) (w 0x168c1ca4e7b8d52 0xfc273ec14d0b47 0x444564e7f95ea 0x2bd41fc48ad8016)) (q (w 0x3a0e1fa83c91d03 0x188a742c3d31605 0x7bc35e4e878c2e 0xb6c1b083b30726) (w 0x1abc63c41ef893e 0x2c0078e6e8d7b 0x39be21c855298f3 0x1ef2744c6170c49))) (q (q (w 0x352c6514e8b8df6 0x39be0a38e6e9a97 0x2552696c6b51a59 0xf1c7404e8d9aae) (w 0x32406e4e8187ea 0x3a461e68ad49d1f 0x3a4e19a834105b5 0x378a74ac1371ba9)) (q (w 0x3a5e3bd8137040a 0x3a664f98e211351 0x7ba74dc25516e5 0x7be1f98331067a) (w 0x20ba74ece391415 0x3a8622e8e9f89c6 0x28bc5d684e90bf1 0x4400780129d47)))) (q (q (q (w 0x8e43114ea58016 0x1af612a86bc9d4f 0x1fb23c6c78d109d 0x288a427c5ef0bee) (w 0xd8c6a74e559caa 0x170c72e8e909d53 0x22b600788ac8b87 0x24da72ec00f1cd9)) (q (w 0x9ea736cd4f0ece 0x28ec662827b861a 0x3aae14383929d23 0x74473fc19d1cfd) (w 0x13141a380b683a3 0x39fc0e881cd07e2 0x28546638a76839b 0x39fe10f8e8283a3))) (q (q (w 0x2d043578af50585 0x1aa41334ead84aa 0x184a757c2b90582 0x1a747364eb18a1e) (w 0x1aa43708e5a9cdb 0x99c15d4e5b9692 0xed44e34eb39a46 0x3ade41b83f69d6b)) (q (w 0x3ae60ac81531485 0x1dfc5658aeb119d 0x3aee22f8a03144e 0x2e1a740c2271d01) (w 0xb02531c35b14c6 0x1a843c44d7b9af6 0x2e761288b9c9d7b 0xf445508b050399))))) (q (q (q (q (w 0x2a86383865e839b 0x2c1628885191265 0x5d268dcd1b0afd 0xd246a34ebf827a) (w 0x1c36386873a9d83 0x290a761c5ef1265 0x1bdc3204ec580a6 0x1bbe37782da9d8f)) (q (w 0x3b2631d84bf0ded 0x1bd62b786f50b1d 0xb6a575caeb1399 0xdec1c0835d049a) (w 0x1af44fc84069d97 0x306660c857e8d7b 0x11b2269c4d302f1 0xa145214ecd913e))) (q (q (w 0x1b8c20e86409d9f 0x178c2f389329da3 0x3b0e2fb8ec29da7 0xf5476ac70b16d1) (w 0x173c3dd4ed79816 0x3b6e03c894c9db3 0x2ad42728e931af5 0xa1c6a78e6d06c2)) (q (w 0x353e21c8a70956b 0x5d2475c8eb1d4d 0x2bac3c84d7b90c2 0x39b6134838e95d7) (w 0x3a9e0a981591185 0x2ff26b6c6971ad9 0x3b761c78bfd861a 0x1cfa76fc20912c5)))) (q (q (q (w 0x1e0c50c4ee18a2a 0xef45fe4ee38efe 0x3b9e60583fa9dcb 0xfd2653c6d1194d) (w 0x10f45384ee98406 0x9dc6714eeb887e 0xcfc19982da9ddb 0x3bbe10c8e828667)) (q (w 0x1c445d64ef1930e 0x3a0c3c981ee9de7 0x3bde281846c9deb 0x5d2713c0931c4d) (w 0xf343d74ef9902e 0x265c35b87889df7 0x3bf610b83f48d6f 0x29aa5a7cb4f0aa1))) (q (q (w 0x1e2277fca6d1a1a 0x10e45d0469f8d3e 0x16c22b426f84de 0x316e2818c5a9e03) (w 0x3c0e34c86a514f1 0x3c1650b86a5143d 0x28ba396c72d0325 0x3c1e3c987b909d2)) (q (w 0x1bec2e78dc11ca1 0x1dfc3c987b9145e 0xa741494dc1886e 0x2db61098b6c853b) (w 0x256c4db8b571339 0xab441d8e4296af 0xf2465b4f099c56 0x3c2e10d83f507f2)))))))) (q (q (q (q (q (q (q (w 0x36f226cc4d902ed 0xe62786c39316ce 0x393c4974f0f8636 0xdac58c87b0925f) (w 0x272e3bf89ca9633 0x5da788c31b0e29 0xf4c6df4f1390c2 0x36fe31c863b07ae)) (q (w 0x98278ac21f1351 0x1c1439e4f1785ea 0x3c6e2c989329e33 0x32342c78ad50986) (w 0x28bc5d68f070e22 0x18e4732863c9e3b 0x2a0433f8a989ccb 0x108c12f863c9e3f))) (q (q (w 0x1f84286873e8847 0x18e43ca8837083a 0x1a1453547e18c76 0x31845d34f2193ce) (w 0x318657a82c0974f 0x30ec023875f0fc1 0x19f453547e18dc2 0x164c7514f2394e6)) (q (w 0x1c4432f4f25945e 0x3ca618b87149e4f 0x3cae10c814d18e9 0x26f205bccb7016d) (w 0xd6c7554f2d826e 0x3bce7798c8c9e5f 0xe3a3f0c6a70fc1 0x46e3a387430236)))) (q (q (q (w 0x31c61ad8c7119ed 0x284450f87e1142d 0x33de02880968fc3 0x3c4604d239a46) (w 0x1f82798c0110016 0x9fc75947e19dea 0x3cce430836a9d67 0x3c9a023c047106d)) (q (w 0x2d2a793c2db16ee 0x143478c4b4b883a 0x3cd637482da9e33 0x3cde34c869b14ad) (w 0x357219dc33b17e5 0x19bc7434bf38e0a 0x1c2478d87ba9abb 0x163c3d786e7175a))) (q (q (w 0x3b0c5174e878f26 0x37cc177863a9e37 0xd541a98e0e9be7 0x3ce638a8bac9c1f) (w 0x28bc2f785f71109 0x1bbe3cb86ee9e77 0x39c279ec06902f1 0x1bbc3d94f3f8bde)) (q (w 0x3ce2377c3cd0f5e 0xbd431f4f399e0e 0x6562c681949e83 0x306a2c6c40f1cc9) (w 0x1bf437f4c1b8e22 0x1bfe05584c88dfb 0x6ba732c23b06d9 0x51c1374f438b32))))) (q (q (q (q (w 0x337e01a8cde84df 0x278205cc4c70171 0x1a9c76849e18bd6 0x25ae337896a9da3) (w 0x28ea4ecc67f13b1 0x1dc42f64a3b8f06 0x87610e8e288bdb 0x2b62662c7831989)) (q (w 0x1a6c5f94ad98ee2 0x77e17281de97e7 0x21724e2c76f1389 0x1ddc302485d8a56) (w 0x27363bf89cc8c0b 0x365a6dbc6791b6d 0x10044af4e298ee2 0x3d163c08e5092bf))) (q (q (w 0x30723f4c3590fd1 0x1e0c7374f47844e 0x305e3bf8c169cdf 0x202a66cc78319b1) (w 0x100444a480b8f06 0x3bae2008eea912b 0x1bf208dc7810235 0x1dfc68a46fd8d86)) (q (w 0x115638384549a2b 0x3a5a183c275060d 0x87c5a94f498212 0xe0018e9096a7) (w 0x2ad25a7c783169d 0x9042974ab58d3a 0x388e3bf8e228a5f 0x1b5a0f7c1ef07e9)))) (q (q (q (w 0x1e0c02646d78546 0x273633689cc809b 0x7323f4c52d0fd1 0xc6c22a41cd842e) (w 0xc1e3c0830688ab 0xa5a9c5e916a5 0xf6476b40038f06 0x3b5e03e89ce9d23)) (q (w 0x305a7a5c6330f65 0x19ec5434f4d84d2 0x1e5c79a4f4f8d1a 0xf3479ac7af0f66) (w 0x2c6c3e7852e879b 0x3d463b1839a8a5f 0x193a7a9c2e313e1 0x229c78d47f58fea))) (q (q (w 0x1fac40b48a78f26 0x3d5611f83709e37 0x2e827abc05308fd 0x4f43c18d1b0eb2) (w 0x1a4c3878a389a37 0x247c4f14a398c32 0x279c33c8a6c9eb3 0x19c433c89ee9eb7)) (q (w 0x279c3458a729ebb 0x3d6434189e89ebf 0x178c5174f59923e 0x3d8e3b383949ec3) (w 0x3d9674982d71e4d 0x25fa3fcc7f914d9 0xb6a7b3c97d0cd6 0x293a66dc3cb19b6)))))) (q (q (q (q (q (w 0x29e27b4c6830cd6 0x3da67b48a4d0cee 0x3c008800b0819 0x1d9c1b08f269ed7) (w 0x293a7b6c2870726 0x258a7b7ca550ce2 0x1a1c5004f7180ee 0x15d45254f7393b6)) (q (w 0x3dde2ba89fe9eeb 0x90458788e91631 0x4c46bd83709633 0x15540ba4f7986aa) (w 0x1b3e58786ce8aab 0x26527bdcbd91531 0x14fc48d4f7d8f2a 0x1714456453f8dc2))) (q (q (w 0x2c6457b491b8b6e 0x256478589b495ef 0x28527bfc20d040a 0x88c1fc4f818aea) (w 0x3e167798ad49f07 0x3d4e53a8f5317e9 0x3e1e5408ccf1631 0x25d63c989751581)) (q (w 0x3e2650387b114fd 0xb6a7c5c34f0735 0x17144c14f8d851a 0x8fc7154f8f8b6e) (w 0x29409181d69c57 0x186434a8b309f23 0x7fc26f80e49f27 0xa347a840cb8196)))) (q (q (q (w 0x120e2db84829f2b 0x3a92766cecd1039 0x2eda752c5b70b8a 0x24da7cbc61904ae) (w 0x214249bc40d0812 0x2c321dbc3b70776 0x2c3612386050826 0x14ac4ecc9d91151)) (q (w 0x345a7ccc5511466 0x16f47c24d178eee 0x11ac003858c9f37 0x10bc27284570d1a) (w 0x14fc5fc8f7b0cbe 0x117c53586190d26 0x16362bc8a4a8a7f 0x3dee7c28f071f1d))) (q (q (w 0x355a77dc5c91df5 0x9046fd4225844a 0x3c00884069f1f 0x150a7cec42b084a) (w 0x103c48e4f9f8816 0x11b42088d4e9f43 0x10e45514d4f88de 0x10c4af4fa380d6)) (q (w 0x38ee3e88e3a92bf 0x3cf27d2c4a708d5 0x4ec7d14f3d8276 0x90411d804c9f47) (w 0x3e9e1ec8882809b 0x203c52a86811499 0x3e6e7cd899a901f 0xe0c20283510099))))) (q (q (q (q (w 0x3ea60d08010809b 0x15442a985d512bd 0x3eae210858292bf 0xe427d6c41b0a85) (w 0x125c2fc4391827a 0x17147344faf8926 0x14ac2a84fb18b6e 0x43e118810e9f67)) (q (w 0x50e3e981431465 0x3aa26fbc52d1bed 0xcac1554ea98296 0x3ede06280de9f6b) (w 0x33c27dcc0c701b9 0xed448e4cf1828e 0x41408687da923b 0x2cbe597836a820b))) (q (q (w 0x380a082c105076d 0xed470143b786a2 0x33ae7838cea9f77 0x4343024fbd87a6) (w 0xdac1aa8bd49f7f 0x12bc2c783b506da 0x9042b58d270da2 0x2c6c49687e7138a)) (q (w 0x1dec33c87871242 0x318c4094fc18ee2 0x8646454813943e 0x30c661885ec9f87) (w 0x26ec2eb8a1f18c6 0x3d1442d8c1698c7 0x3ce40f88b129f8b 0x1c7a7e3ce83145e)))) (q (q (q (w 0x9c43ea4fc99d16 0x17641da87e09f97 0x2a9c55d864506de 0x19dc5878aaf116e) (w 0x206440b8f5d147e 0x4dc2eb8e951e92 0x4243b8877b0a8a 0x2ff23f0ca87130a)) (q (w 0x2b646af838f0776 0x206440b8b0f155e 0x1dec09e835102ea 0x23a47c443bb8212) (w 0x248c36886ed0fce 0x17146e78ac1125a 0x3f1c79d89ef1eba 0x1f844dd83bb143e))) (q (q (w 0x2a343bd8367150e 0x341c4d0820f0212 0x8dc74347e1930a 0x5d44308ad8947f) (w 0x30ec3358a7a97fb 0x2ff41dd83b5150a 0x1dec084820f1bc6 0x373a1ddc13d0ee2)) (q (w 0xd4433c82710c52 0x2b5457e87bc8c53 0x22cc456891b0bde 0x16dc1f34afd9b06) (w 0x22cc3c98ad51876 0x8dc7928ad49d0f 0x15aa79dc5fb0a8a 0x3e263688f5d8482))))))) (q (q (q (q (q (q (w 0xdba7e6c4e308ad 0x205c58788b70ae2 0x83c08481751032 0xdba2b8c351027a) (w 0x22dc2a88abb0e8a 0x3f3e40c8817161e 0x261c09b81091baa 0x3f4e579854e9fa3)) (q (w 0xfda7e7cfcf02e9 0x4247e74fd58432 0xe4a7ecc1371faf 0x5147e54fdb8ed2) (w 0x175c7ec89869f97 0x341c4d189bd040e 0x14cc7514fd9876a 0x1824207859f0a86))) (q (q (w 0x22dc44f88d908ce 0x28840a2854f1176 0x10dc0c1817f093e 0x2b3c74185010ce6) (w 0x3bcc1eb8a891fb2 0x175c54c85fb0a8a 0x341c4d189bd040e 0xc2a7ecca3f19d6)) (q (w 0x15c27eccfd91e3a 0x3bcc7e38a2118fa 0x341c4d18ef1076a 0x3f646758ef30616) (w 0x37e45104a3f947e 0x2eb40bf8f0e9bf3 0x3f445678df91916 0x33ac4f883b5191a)))) (q (q (q (w 0x175c78e8a890616 0x28fc68389a3137a 0x4ac7878bac947f 0x83c2b88fcf1442) (w 0xed44d189870212 0x28fc6838fc3191a 0xc2c51f88a718fa 0x8dc3f048a79e3a)) (q (w 0x30f46e68c62947f 0x127c6088a8714aa 0xf5c2a28e8302fe 0x1f8251fca3f0af6) (w 0x3c1c4424c639e76 0x2b542db85c51606 0x3f4c60b4a3f947e 0x27bc2eb881319d7))) (q (q (w 0x26ec5438a55187a 0x21c460888b70a8a 0x27043c3892d1242 0x1dec51f8c630af6) (w 0x3c947c248138ee2 0x204e2fd85451026 0x39c251fc271182d 0x16dc36882411aba)) (q (w 0x8dc56a858f1d0e 0x27043c3892311d2 0x360c45987710ef6 0x3f047384c6395fa) (w 0x8dc56a8e870b6e 0x22cc57e8c6308be 0xeec4c14c639b06 0x7bc2db8ea51cba))))) (q (q (q (q (w 0x1514777823715aa 0x22cc0ec8d070f26 0x3f120f7cc631b06 0xeee13889211636) (w 0x7be0f78fc30fc1 0x3c1c2db85c51109 0x7bc5778f850fc3 0x7be45387c71026)) (q (w 0x18a2409c1451861 0x1d5c4a948a7827a 0x3f2c49049538a52 0x17ec2a28ea29863) (w 0x3cec5038ae30b6e 0x3742631c7c703de 0x24b44908871116e 0x1a146e8c77b0f0e))) (q (q (w 0x17bc6a24df98ede 0xf5c1e48e6905b6 0x1822778cd8307a6 0x22443de85390b9e) (w 0x12ac5ca8e610df6 0x2c6c47086211016 0x21c442388e9116e 0x248c490892b0486)) (q (w 0x9c41cb856b125a 0x1dbc3bd8383080a 0x2352730c6170cd6 0x3a1457e8e6118e2) (w 0x39a4008800b0422 0x1b44364800f1ce2 0x3a1c2cf85b71d4a 0x3bc456a858f0c06)))) (q (q (q (w 0x341c4598aef1b06 0x46c68787868d93 0x281c3f08ae28237 0x4f45b646c98d92) (w 0x2bf612683788fc3 0x2fbe5f7804704c5 0x318c3e381ef0d91 0x258c03c8a568d93)) (q (w 0x1b247de8a0898c7 0x1b345f741ef83de 0x3a14400835b07e6 0x14cc3b546c987a6) (w 0x31c6004894697df 0x25b2687c4371545 0x25a2730c98f0ae2 0x25fa4c5c98b0ae2))) (q (q (w 0x25da743c99f0ae2 0x3a1c3f189970ae2 0x262e730898b028a 0x264c09b820b1fad) (w 0x3b8c4c589ad12e2 0x14405d80e09317 0x8bc1b18bfb02c6 0x3ebc64583930732)) (q (w 0x347c4c54e61945e 0xc5c2bc85231cc2 0x3ce46ed83b50636 0x3e144ba8ad5132a) (w 0x3c1c2e78faf0b6e 0x151451787b91d46 0x15f468387930bf6 0x51409e89689317)))))) (q (q (q (q (q (w 0x370468f89da9de3 0x3454730875713ea 0x27ec51385230ce6 0x376c2bc831b062e) (w 0x25d44ca8f391406 0x3ebc37d85b71f0a 0x28bc3dc8ea31e0e 0x3b6468385fb0a8a)) (q (w 0x33e409b8a070f26 0x262c4d5879f0afa 0x5d43a787409317 0x3cec4c547419f9e) (w 0x15e4460498b83de 0x39867438a189b83 0x1e242bc8f850d75 0x102c09485429d0f))) (q (q (w 0x3e74008800b001e 0x3dc1b24f0f8dda 0x2b4a07bc76b0a86 0x1ada78ec97d15d6) (w 0x284235bc99d15d6 0x1adc2b88a1715d6 0x14a473087851e3a 0x199c7e38ee301ee)) (q (w 0x3af43c4861b0af2 0x3c3c4ca8e87097e 0x2b0456a83b50792 0x173c783857d1a0e) (w 0x1ee437d8a2f0bde 0xb8c48d45718f26 0x39c44e683e685c7 0x2c6c1718ebd1a3e)))) (q (q (q (w 0x182447288d91042 0x83c2bc8f310a02 0x3a9444289830212 0x341c2b8859f0b8a) (w 0x17bc2e78f070afa 0x1e4c3dc86fb145e 0x322c0f8839885c7 0x3aec56643e7945e)) (q (w 0x27d407b813d0a52 0x280430d866907ce 0xc6c5018f0f097e 0xf246468ef31582) (w 0x281c734856f0b8a 0x17bc37d82e319f2 0x15f451787b91e0e 0x1e4c3c2879f1a0e))) (q (q (w 0xb8e0f7898b1822 0xe4c1ca82691645 0x205c45b8aba8ae3 0x83c6bd8d168d6f) (w 0x3b340bd49838212 0x2e544798bbc9317 0x2c8e799817a91e7 0x3be26bcc5c91af1)) (q (w 0x2f042364d7b8faa 0x396c3ca8f9c9783 0x1d5c3fa4e619692 0x19823facba1071e) (w 0x15e452a4e6d9cda 0x3a962be896c9d0f 0x346e68d875b0fe9 0x15e41c086330d75))))) (q (q (q (q (w 0x2b8c3c4858f0a82 0x1a4c3a54ebb87a6 0xf4c57187891d76 0x3d2a3a5c2e303de) (w 0x30443a54ebb8a82 0x3b3641b83f28e97 0x3be63cb8af507e5 0x1eb2583c3d3160e)) (q (w 0x1504765879305a6 0x347c1e98b070b8a 0x304417181ef0e96 0x29ac7ae8a6c83df) (w 0xb8e4ff8a7513ce 0x1fb23a5c23715a9 0x1d2c2de85b71ab6 0x387c49747ad9166))) (q (q (w 0x1eb60f787ac960f 0x26741818109160d 0x29ec1da83d9191a 0x15b40bd4b079462) (w 0x18fc70385429ab7 0x323441b870c9c0f 0x178c243470d8792 0x3c9678387ec9e3b)) (q (w 0x5e2799c2711729 0x10dc5e04f3b841a 0x254e3a289529e97 0x1a1c12184130c49) (w 0x3cd66468f349ebb 0x3ef62db85c50fd9 0x2e747498da905b5 0x1aa4370875f0f2e)))) (q (q (q (w 0x2e761068d8e8f2f 0x3aba56cc10915b1 0x2c4c35a8bfb19ee 0x39fc6488eb304fe) (w 0xc7a67bc2d30692 0x178c3de4da980b6 0x2d243cb8e609cff 0x2b8c36882e28f2f)) (q (w 0x2b2a171cf851582 0x17b44908b1b1b0e 0x1ae421b8eb3142a 0x29ac791877b1496) (w 0x3e145368ae314ea 0x361e56a8c8d0662 0x424730c351138d 0x3bbc7e3897b142a))) (q (q (w 0x15ec4bd4eaf8ef6 0x361c75789b51e92 0x25d456a83b505c6 0x266c3cf8e451f0a) (w 0x29ac3b78f231a0e 0x3c1c7de42e394ea 0x7bc3d682e312eb 0x1e443ab89ca85c7)) (q (w 0x2eb42e786fb1b0f 0x22dc7c28a6d145e 0x1dec3c389211636 0x387c4bd4eb38ee2) (w 0x193407f8ae7125e 0x20843f38eb31496 0x29bc5168787125a 0x1dc4683899b0ef6))))))))) (q (q (q (q (q (q (q (q (w 0x2b546468303076a 0x2b0437687ed0a66 0x279c3cf8fbd1c8a 0x346e09e8d1a925f) (w 0x24be7af8f07125d 0x60e29981830a85 0x18c431b81850585 0x3d244bd8e830306)) (q (w 0x1fb47578331136a 0x1bb41da8c8d0ce2 0x2b0456a877114da 0x1e7c7de8e451f0a) (w 0x24bc683899b14e6 0x18c642d871e8307 0x29d41718f070305 0x2a1a0c1c7ad03de))) (q (q (w 0x29fc7c282410ad6 0x90469c42e393de 0x3abe4b6897d125f 0x3a664c78f491d31) (w 0x3abc74c892f160d 0x24b43f388210f3e 0x1dec3c3892311d2 0x2c1e7bd897e925f)) (q (w 0x3902757cf9b133d 0x4241b58e990482 0x24bc5838eaf1e92 0x3614368879f05c6) (w 0x1f9c6838ad5076a 0x1dec5d38787125a 0xb8e2de8ae316e2 0x81437d8c7302f1)))) (q (q (q (w 0x34e47198bad026e 0x281c67c8f851406 0xb8c4ed8a011322 0x248441088e91636) (w 0x1e7c3c3892d1246 0x2e9c6c286d10ef6 0x15dc5718b711a0e 0x7bc3d681830b7a)) (q (w 0x24be1388d1a85c7 0x15dc583cf611e1d 0x16f45718d071b0a 0x9c421b8d1a96e3) (w 0x60c5b882e2974f 0x1c4e3898d6485c7 0x60c2de8ad5191a 0x14ac53842e385c6))) (q (q (w 0x233c4e48c3f14e3 0x3a0c3078a2e96e3 0x31ce6e68f6e987f 0xb8e1718c3f0305) (w 0x2482031c0c700c5 0x1eea69cc13d1f92 0x272420b4dcd8bc6 0x188413b82470fa2)) (q (w 0x22dc476838f0c46 0xdbc42f8863155e 0x185c444813d06a2 0x20647a948898eee) (w 0x26f44f882051f0e 0x42454c8e21187e 0x2b8c5048577130e 0x2c1c68389a30b7a))))) (q (q (q (q (w 0x323438985771b0a 0x341c2de8ae315aa 0x60c3d682e303de 0xb8e07981288307) (w 0x2652389c72103cd 0x1eb63c98ad5046e 0x28520cbc19703a9 0xc6c08483e71112)) (q (w 0x2eb44cd897b0efe 0x1b441da8c8d14da 0x341c49f857d1d46 0x1f2c5608ad51f0a) (w 0x1e142a2879f1c8a 0x125c0f78a2d0306 0x7bc53587ad094a 0x1f2e5d78ed68f5b))) (q (q (w 0x1eb60f789750f59 0x22263d68ccb0305 0x29b249fc57d12f5 0xe3c13482710a7e) (w 0x205c40e8aaf113e 0x1e0c4f387850a8a 0x266a29fc9ff06a2 0x3b5c08489759a0e)) (q (w 0x1f430e813d0a7e 0x26d229fc9ff13ce 0x256438f8f0b026e 0x227c0f385050e36) (w 0x2c1e21b8817103a 0x2ebe0848f7f02f5 0x2d9c61fc7630725 0x266c1ec8d790dde)))) (q (q (q (w 0x285477f8b07175e 0x24fc4f3807d0a7e 0x1eb430e888914e6 0x7bc4ff81831496) (w 0x3bfc5838bae8a7f 0x1f429f85c91336 0x292c0c189ff127e 0x222453987ad0c3a)) (q (w 0x24ba29fc1ef13ce 0x3aec3c446ef8efe 0x10dc37781d11ca6 0x15f41e9897b1dfe) (w 0x1e7c4f3853f06ce 0x1eb430e8a4b0306 0x1eb40c18d1f03de 0x29b20e8c1830af2))) (q (q (w 0x19fc3368a7317ee 0x14fe0e8818303de 0x332c53986731dfd 0x60c0f7853f14d6) (w 0x60c0f7858d03a2 0x295433a8a4e83a3 0x19cc4f541ef9e9e 0x14fe0f789ef13c6)) (q (w 0x60e0c1857503a1 0xfca0e8c75b119d 0x2e9a2c6c349046e 0x173c68a47ad8f06) (w 0x19ec3d648898df6 0x24be38d871e8f5b 0x22dc583c5cf0a9d 0x2e9e09e89211a72)))))) (q (q (q (q (q (w 0x105642382710829 0x25fa5d7c5f71e7d 0x15aa69cc99f041e 0x1a6c78c4e218da2) (w 0x38c17d80289c67 0xdcc3af8dbe8053 0x3afa5a4c6e11692 0x100c2a64dbf841e)) (q (w 0x8a41fc44018802 0x390614883928807 0x2732722c11f0a85 0x4fc0a14e538df6) (w 0x1c470a413f9466 0x32f60388cbc8287 0x345a70ac0711775 0x32745034e9997aa))) (q (q (w 0x3a8e10183f8993b 0x3e62757c13f1151 0x50470d4eb38862 0x1b0c4e68a848283) (w 0x20241878a529c37 0x386e70d89cd172a 0x11b4233801d0831 0x10bc2a58e6c88cf)) (q (w 0x3aee21b8ba69cdb 0xf7a6a0c13d1a81 0x732777c10b0206 0x107c23f41cd824a) (w 0x1abc5984eff8d5e 0x3c3e12a88009e17 0x3c6650f86891421 0x3cfe25d84b70c71)))) (q (q (q (w 0x22dc3ea86450a9d 0x265c34489a08c8b 0x280c33b89fa9e9f 0x3d7e0ac840c9ea7) (w 0x2e027b7c9a718c1 0x3d047034b81886e 0x67e299819e9c0f 0x2e9a7a0c1590735)) (q (w 0x4246f14f7b944e 0x7a603981e89eff 0x3e1e09d843f0a9d 0x20f24eac52d13a9) (w 0x1e5a41ec4371392 0xe1c32847978b7a 0x3f21c3cb1b0e3e 0x8140bc40fd8a6a))) (q (q (w 0x38b27ccc1370ca3 0xd1c5d44e2d8656 0x197c03084569753 0x3acc2a74f9b8cba) (w 0x3d061488f409d67 0x37d27dec40f1951 0x4147014df584be 0x2c6c41e4fc19a2e)) (q (w 0x4ac5e0483d916e 0x27403780269f87 0x9e1238413021a 0x7ac32e82d705b5) (w 0x1ee43af87990f36 0x31aa037c7031706 0x27c3c3409d824e 0x4363828c94813f))))) (q (q (q (q (w 0xa8a157c2af07e5 0x19bc1208acb163a 0x384a151c6c30eee 0x12cc05042d784d6) (w 0x133c3ab854c8143 0xbac1b646c389a2 0x31041c74705854e 0xd44081810b05ae)) (q (w 0x321c1e28836963b 0x2d8c3d34c4187ea 0x31ae2f48d0496c7 0x378a313c6810c4d) (w 0x1a247bf4c95826a 0xccc7dc84a09a0b 0x1e44f2842b12ae 0x11bc7088a5d00ca))) (q (q (w 0x24ac4748b61102a 0x19dc3bc8dcf1246 0x13bc20785c314be 0x70c36886130a86) (w 0x1dc41d581bd0382 0x1ebc3d5859d1df6 0x1584524897913fa 0xf740c185730a66)) (q (w 0x6862d987950342 0x150c4a3862b0ed5 0x6a400480fb01ea 0x30343d783ab0f56) (w 0x1e542b985330b3a 0x3d62bb81a10b66 0x3ee03b820d013d 0x1eca0d0c0610735)))) (q (q (q (w 0x2f9a0d4c6e907ae 0x1dc47a441bd8656 0x3a1467b8f348383 0x2d9c1c943338b7a) (w 0x96c1f98047069a 0x3244400835b07a6 0x11c2de8cb2808f 0x5c457982a8808f)) (q (w 0x83458c88191082 0x299c4cc86850212 0x16f42ba80771f4e 0x27944ab8a5d19ce) (w 0x60c2b089fd12f2 0x297a0b8cc91008e 0xab21eec7791f0a 0x90403e8bbd060a))) (q (q (w 0x1d7c3b08e06860b 0xb2c37687ab186a 0x16f42b08f071f3a 0x60c7b0804702e2) (w 0x4ac6828a48808f 0x26646468b130ae6 0xf7474182031d02 0x1dc43cb8a650b7a)) (q (w 0x1eba0b8cf0f13fa 0x15844bc81711df2 0x16f40238183180a 0x3bd402341718aea) (w 0x2c4c0958f7e8b67 0x25e44fe85b3191a 0x26643b785bd07ba 0x19f474182031d02))))))) (q (q (q (q (q (q (w 0x299c023833314ca 0x5c40c18a5d0aea 0x25445bf8cda82e3 0x16f4023817107a6) (w 0x1e404f40478ac2 0xcce0688f5082e3 0xf7630c8f8d0cc9 0x11a2d9c0771b69)) (q (w 0x34f45a640478aee 0x17ce2f983888b87 0x37a20cfc5b9033d 0x156c22d462b8ce6) (w 0x1c3c227865c88b7 0x19f61df8ad88ab7 0x1ba60bc801902e9 0x1e0c13b843f1a35))) (q (q (w 0x1e5611680e4887f 0x1e5e71f80611b19 0x2eda3d9c3bd1cc9 0x18f2400c25f189a) (w 0x195c3dc49518d26 0xea45e74ad98ec6 0xfd417882db16ba 0x20da58cccf507f2)) (q (w 0x36f41fc8b4d86c2 0x2dfe1a283f896cf 0x153a5f3cc1711b1 0x301645b871f1982) (w 0x234c467858b1c35 0x133c47488b71636 0x5e45e08819102e 0x19b430b86431546)))) (q (q (q (w 0x302c1fa458b886e 0x58a648c227186b 0x23449b4cb381e6 0x3aa414382bf13ae) (w 0x275e5c38eca926f 0xd2457a8b410d71 0x27f235cc2b9057e 0x19e43c34cdb8306)) (q (w 0x141445088f899ef 0x1c2422c855e9143 0x34163dd87bd0ec2 0x157a69ec4310a9d) (w 0x224420b416182c2 0x23a45ef86049bd3 0x2f7e1238777161e 0xd4442f852f10c5))) (q (q (w 0x390c0348e168a5f 0x2d44154835506a6 0xdea5a8c2411a2e 0xde2703c35b170e) (w 0xabc5b94e1382da 0xabe1ad8a630726 0x379a70bc5750fd9 0x128424a849b0bca)) (q (w 0x230a6f3c5651486 0x290c6f387c1145e 0x31ec1fa4de78aca 0x385a721c7bd07f2) (w 0x230c3e089330f8a 0x126c6f382cb0306 0x2dc2250c4a1092a 0x2dc63bf88b71636))))) (q (q (q (q (w 0x34c431f82f51829 0x31661778c58982b 0x3d9432e4d3187ee 0x1a743af87990f36) (w 0x154a6f3c4870e06 0x2fba3a4c7490ea6 0x60c54e4bef8f32 0x399614282b89c2f)) (q (w 0x26226cbcd9712ed 0x1dec0c18d970eda 0x3a0e09a8b6c9b2f 0x1282742c1030fa1) (w 0x1542442c8850016 0x43c3e9813d1a76 0x40c1208f78821f 0x1ac3bf883c9d53))) (q (q (w 0x206c156483d80e6 0x17542188aa29d97 0x436227810c9deb 0x113e138861717b9) (w 0x1f2a5eec2711761 0x21840bc47cb86a2 0x18e277cc13d1686 0x302a77dc6a50dc6)) (q (w 0x10dc3fa4f0f866e 0x5e27a4c78304e2 0x3d8603582771e36 0x3d961ca836105b5) (w 0x2ef2254c07d0951 0x27a40dc07d1036 0xefc1b54f8d80fa 0x11d43314fa78212)))) (q (q (q (w 0xee416b4fb98e0e 0x3f1e2d88ca89f8b 0x147c226808308fd 0x225626a88949f93) (w 0x337a7e7c68f1bf5 0x3b741c64cdf85ee 0x3f4625384189dbb 0xaea4a8c61912a1)) (q (w 0x9c458f4fd78692 0x2c7e337861712d6 0x380c58f84130a5d 0x29c258fc78106a2) (w 0x189443982430a5a 0x1bac7704a7191d2 0x1b8c354873e9fb3 0x124c24e85cc9fbb))) (q (q (w 0x37bc614854e9fbf 0x2c2614c13d116e 0x34a058c4970b82 0x2ffc3dc45c1863a) (w 0x3f862dd8e6897ff 0x3f8e505856519b5 0x39a27f2c0070251 0x3827f3c50f0a2e)) (q (w 0xe6414a8be500a6 0x13a439582fb122e 0x1eec3dc878905b6 0x36f43b1836106c6) (w 0xfe41f98c8f0436 0x3fa65fb834b1f06 0xe542b8855913f9 0x32643dc85cf0ec6)))))) (q (q (q (q (q (w 0x280460583d50e16 0x3fae5fb8a031996 0x27f41cc8f4d11b1 0x173c2fa81f10c12) (w 0x16ac6de87630f76 0x3fac4c88c8f045e 0x332c7b983f907e6 0x25341098bf71406)) (q (w 0x27fc7f1879f1fd2 0x1f147f14f7392de 0x3fb633488149fd7 0x3ca63dc8f2907e5) (w 0x28247bb8feb1411 0xb5e1ab82d69eef 0x12aa7f5c5f501b1 0xfca7f7cb1b18da))) (q (q (w 0x8841fc4ff1969a 0x3fd62b28a089fe7 0x27d47b98fe916e9 0x1cb450189db0f5a) (w 0x281c3c48bf70d66 0x2b344ff896f1eee 0x3f8c3cf85750afa 0x2b367fa89fd1412)) (q (w 0x302a5bac29f0c49 0x2d9410b83f50672 0xfe478783f49ee7 0x2e6628a8b989e1f) (w 0x1dec505876d0f0d 0x397a7bbc9fd19b6 0x3fde7ce8ff58dc6 0x281c2b087c713fd)))) (q (q (q (w 0x3fee01b85429ff3 0x27fc3e18aef1415 0x157a7fccff90ac2 0x13b42e0455f82ba) (w 0x1cc03587d289db 0x3ff612b8f0a8b83 0x115a7ffc5bd13fd 0x2f84800ce3f0f2e)) (q (w 0x1b9472f4be19ea6 0x86c06480289cbf 0xd2c6814029866e 0x2cd62f88b349a07) (w 0x3bfa086c6910219 0x150a224c0870892 0x3bfe20f8535022e 0x2c5223bc34b08ed))) (q (q (w 0x4545034b158f86 0x347f250038f8e 0x363e1098d8e9fcb 0x2dea802c0c501c5) (w 0x2dee19b8cb71816 0x112803c7990f75 0x1f416750098856 0x2bee57d87bea017)) (q (w 0x3a127f0c5b11fc1 0x30fc3df4e858216 0x1b0e26686c2987f 0x6741cd80d103ed) (w 0x392c264500d86c2 0x4244cc4e4b8dc6 0x40464fe900f92f2 0x386a809c7c11309))))) (q (q (q (q (w 0x7420b4e1b8c86 0x109c05384c8803b 0x4b409987d2882f 0x14d45ae876a825b) (w 0xb5416c861906b6 0x405e08c837ea02b 0xb6c12d863b05fa 0x40541ad8619051a)) (q (w 0xd6c079839aa033 0xbf41bf5019a032 0xb6a80dc25b0c76 0x405480c901b1836) (w 0xe6a80ac35b0c32 0x2edc203501980be 0x102412f8bb78c7a 0x186432f865d0522))) (q (q (w 0x1284462465fa02a 0x2ede5db825f118b 0x2edc14890190cc1 0x1c0c80a835b0c32) (w 0x1c0c32e465f8cbe 0x2e14309465d8812 0x35a5c2c4ef08ca 0x369232cc65f0cb2)) (q (w 0x31bc1ee50158986 0x34d45c883c5170e 0x12621eec65906b6 0x4641ee46598f36) (w 0x376612d8dd8a033 0x2fbe3878bef001d 0x39021eec12707b9 0x40641ee88c506b6)))) (q (q (q (w 0x29da1eec65f0d22 0x3e7431c465f8f82 0x40667a887b89c83 0x35da6d6cdad0991) (w 0x2542228c29108a2 0x18647ce8e411b16 0x16ec4564d778d26 0x107c72f48ad8b62)) (q (w 0x10c0208bb49b17 0x22dc49688710f06 0x4245eb40419242 0x32f479e87d28087) (w 0x1d7c3cd8f26976b 0x32f63ad8e6e97af 0x1de40a48d731595 0x16c42dd89329ae7))) (q (q (w 0x3c9e34b8f969cbf 0x282427c5e9109d 0x17c22d40a185da 0x116e1e78afc85db) (w 0x200257ec7831bed 0x1e646e64801824e 0x2e663538b989b9b 0x229a6fbc69b1f91)) (q (w 0x1e0c67848a78f06 0x33de3bc8cf699e3 0x2c23d9c7750f65 0x19ec5c040b18012) (w 0x19663af86589703 0x1b0a314c7810c51 0x19ec25446c38efe 0x2dee1118b7a8953)))))))) (q (q (q (q (q (q (q (w 0x2baa519c4011465 0x40c7bc4aeb8efe 0x46e3c0811a9ef3 0x4fa586c7771619) (w 0x1dfc68d413f8802 0x3dfe3b88f7e9a37 0xe1a6bdc13d1af5 0x19bc22743878f02)) (q (w 0x3d2633d8f48889f 0x10523fac77f0fe9 0x4e47b044158cde 0x20f603e883c9ec3) (w 0x3aca2a4c5491cd9 0xc5406944018802 0x2a2a06fc0e701be 0x2a0a18aca590cee))) (q (q (w 0x2862736ca8b0cd6 0x2a6a759ca110cee 0x26227cbc9f30d16 0x36b47684fc9a026) (w 0x68c5d54dad8dc6 0x3fd25d5c79d1816 0x1e6478e4ff5883a 0x16d62da8d889e3b)) (q (w 0x404e541868513e5 0x406e4cb8677133d 0x407652c86891535 0x407e4d886891375) (w 0x408652c868f13e5 0x262811c2df0c45 0xa9a812c009001a 0x8444aa4d519aa2)))) (q (q (q (w 0x7fc0c480c5036a 0xefc56140c583f6 0xe7c1c642118eea 0x22542a843a18742) (w 0x225609e87830afe 0x1d8c32c8b871c25 0x1ef43dd86550e22 0x384e547863c9587)) (q (w 0x2c4c73cce7905b5 0xd8473c50279ec6 0xd848134e798ece 0x2f545ba5027872a) (w 0x1d6c3ab80ef071e 0x1f4034813d112a 0x22560c189f281df 0x2dd62368fd108d5))) (q (q (w 0x3f463cc8ff518f1 0x40a611c811906f9 0x3652815c07912c9 0x1c445ae4d958d0e) (w 0x317c14a8392a05b 0x29a20a7c14f1632 0x2c6c5564c5f8aca 0x2ab6496892110e2)) (q (w 0x1de433c827119ee 0x46c42d8b4ea05f 0x300a5a7c7450e8e 0x2bd415d4fd79fae) (w 0x9543578fd6a063 0x2d3c134827113e6 0x29dc3b88a471416 0x9545a090309faf))))) (q (q (q (q (w 0x40ce1098964a063 0x40d6032809302f2 0x7345058e8515f1 0x1f44374820f134a) (w 0x26fc1f5887b148a 0x1b1c3238872a06f 0xfac296887b0aa6 0x4f43bf8385206e)) (q (w 0x1b5c54d438584ea 0x40d47568ec11506 0x191c55e8a591416 0x175443888e9086e) (w 0x248c66c85cf0ba2 0x29143c38dd1125a 0x191e13a813d0efa 0x1dc452382551415))) (q (q (w 0xe241ab86468d8f 0x24b4438813d071a 0xe12323c77d0f0e 0x2a0a1c2c5d10bae) (w 0x18242cf80490c9a 0x3fc03f8eeb09fe 0x29646f182cf0dd2 0x14a429584370416)) (q (w 0x2bf42a8854f206e 0x4f45228a95070a 0x1f9c13a89f3087e 0x22dc49188e9125a) (w 0x1e1c49588e11242 0x1aa460140498efa 0x1dc45238a0b2062 0x2f545b886de870b)))) (q (q (q (w 0x185c3118e89095e 0x240c15c82551506 0xb3c374898d00ca 0x26941078dbf0202) (w 0x26fc5a18a0b039a 0xe7c3f388e915ea 0x24841ce82c707c6 0x1e1c024892d1246)) (q (w 0x291454a8269070a 0x27cc21f813d0efa 0x175c1ab90368093 0x1f9c6f7838f1476) (w 0x1e1c496892110e2 0x12408d8b4f0622 0x27cc21f813d0efa 0x1df45a785f28093))) (q (q (w 0xe1432342c7827a 0x27cc02482c704d2 0x1a5c30c85488093 0x22540c18a471516) (w 0x1db42a88553119e 0x4f43be87470e8a 0x1a8c0248a8a870b 0x40d415c8c610472)) (q (w 0x9a457a857b1312 0x24b44388821071e 0xd5c1ce877b0f0e 0xe7e4f98a59148e) (w 0xe7c2f9c57314ed 0x14ec5bb439f94b2 0x116c329453b8582 0x14ec04788c306be)))))) (q (q (q (q (q (w 0x39b41ce8e93164a 0x29641cf8667146e 0x3dfa1ceca0b13e6 0x1aa4818439f841e) (w 0x116e3b88a471416 0x14ee095813d1d39 0xb0a323c2691475 0x332c54146d784ae)) (q (w 0x1b7e34686871536 0x2592149c4570525 0x8f422748738fc2 0x2ffc6ee834c889f) (w 0xbc61fc83f505e2 0xd363cc85ef0f75 0x196e32d8f570529 0x29da43dc745197d))) (q (q (w 0x15dc53b49039806 0x33e2bb80ce969f 0x24943cb83971505 0x1e1a46ec60911ba) (w 0x22dc49585510e8a 0x316c44d8b61124b 0x23742cf8e45081e 0x1f8c3e38a8b1536)) (q (w 0x1da41ad8a23193e 0x1f8e4df85d70ef6 0x1a441478da90cc5 0x305c1388e56851f) (w 0x237621b846d1136 0x1f1c54d8455051d 0xfbc30e88dd1516 0x1f8c1bd8c7f1812)))) (q (q (q (w 0x5a41b385451186 0x33b40c282032042 0x27cc114896500f6 0x26fc2eb857b14b2) (w 0xa3e2bb8a770432 0x186401d80b90c7d 0xc9a05cc42b04be 0x211c45b82ad027e)) (q (w 0x37e4496892107c6 0x128c5118c9f072e 0x1dec54a823904b2 0x96600a807b137e) (w 0x358c1be87071925 0x2a0c3e38a9b04b2 0x25940c290210172 0x15ec52c89f30452))) (q (q (w 0x8644df85d7019e 0x3a7205cc57714ee 0x11b444d8b1b1e66 0x2a6a0c2c43711ba) (w 0x18dc3e382598e7e 0x165c2928ca90c6a 0x6ac1f7849d092e 0x2bfc1be8c7f0756)) (q (w 0xa3c29a835f0fba 0x175c0c28a8b0172 0x259467689bf00f6 0x5a41b382290432) (w 0x29642bb8a7713e6 0x2e6067857b2042 0x33e3e38a971535 0x2e62bb8a770172))))) (q (q (q (q (w 0x2e40c2c57d1539 0x15dc53b80cf02fe 0xfc02040b9830a 0x2d0c0828af8807f) (w 0x12f463c40418ee2 0x3740ff80e50bde 0x11d471f40cb8196 0x2a2c7cb90212026)) (q (w 0x34fa06ec9f30cf2 0x32a4461859506be 0x107c30c84231602 0x164c24341058a66) (w 0x61601b864d0b2a 0x31e4299810504c2 0x37dc06e847f088e 0x3e4c20f8d8b1fea))) (q (q (w 0x19e454590130cce 0x27cc7cb90210a3e 0x26fc2f787be81bb 0x3f4463c842f154a) (w 0x18646b08e3f0e06 0x3744b280771fea 0x19e4545857b1312 0x3e5c809902113e6)) (q (w 0x14cc69f40dd8cce 0xb6c63c83610f3a 0x362c30c81eb17e6 0x3742f941eb9fea) (w 0x158c53440dda042 0x193206ed02101ba 0xe7c01b89a50b72 0x29dc0828a0b04c2)))) (q (q (q (w 0x31e409e85730a66 0x7ac7fa89891446 0x1dec7c98d8b0af6 0x112c223844d14d2) (w 0x240a082c0dd1c7e 0x2dca0f5c1050ae6 0x88406741ff9812 0x2a745a7811f0172)) (q (w 0x2e62b38a690afa 0x2c4c46180511cc9 0x31e42128dd8851f 0x360c1a6875f1932) (w 0x111e4df85a90882 0x9a41388d8d1515 0x11563638b308897 0x5fc1fc82b3029d))) (q (q (w 0x53e1ca83930f12 0x3dba1ebc3d71a21 0x50c0bd4475850e 0x131c37c414382ea) (w 0x1f0c566459585fe 0x281c7d8874a8b2f 0x165c50587c72006 0x3e942364597959a)) (q (w 0x242448588090b82 0x165c66d45f38e02 0x165c4ff47079416 0x1e765058cdb008e) (w 0xe5c49087931fdd 0x27d47f18a091416 0x3ffc7c2479d8f3a 0x336c3ce8a030b2e))))))) (q (q (q (q (q (q (w 0x224400e45979416 0x3cf45ea89d30286 0x1f763e08acc8f3b 0x273450145978b2e) (w 0xb223f1c6fb0e06 0x35ac15442c98862 0x1a1c7ae82430c2a 0x25347f0821c9013)) (q (w 0x132c27884f513fe 0x14ac09b88a91356 0x27dc502854d0a9e 0x1f8c3de44f58ef6) (w 0x165c50384f50b9e 0x11b44908b1b116e 0x2d845b5841100fa 0x15143438f771256))) (q (q (w 0x133c295850a89eb 0x153c2a9820f041a 0x387c79e813b0222 0x104427a880d0fa6) (w 0x223c5b581e908da 0x24ac41088b716c2 0x3ddc3bd892d1242 0x1a1c2cb89f7140a)) (q (w 0xe32088c07d0a8a 0x1e0c55788b71772 0x13d66378dbc899f 0x16ca3f1c5051781) (w 0xb4598480d9042 0x2b32447c7651ad2 0x93c6d948dd8f0a 0x2a5e34781e693a7)))) (q (q (q (w 0x24de34b8251126d 0x92a566c2870731 0xbcc2388097005e 0x24dc15d8d6d067e) (w 0x1a5c02f8f6d04a2 0x282a04bc2871b8a 0x1a7450387c107ae 0x2374504833d0576)) (q (w 0xd8c1c9424b850e 0xbd40b6433f921a 0x2b743df416d8496 0xd8416d84990e22) (w 0x5b475587630ece 0xcfa0b6cacd050e 0x1a8c2e58f6d13a6 0xa1c566809702da))) (q (q (w 0x282c58a8b18812f 0x5b646e8a0919b6 0x26445f58c0b1ab5 0x17a42c1424b93ee) (w 0x27541258f991356 0x23a445b828d1012 0x24843328821108e 0x10bc21c892d1246)) (q (w 0x25bc03e81111eee 0x173c3af89fb02da 0x64c0c787b90d36 0x165c503870300de) (w 0x1dec04b89db0d0a 0x336c505876d13fa 0x1ba04bc8dd1412 0x1f7450341118d22))))) (q (q (q (q (w 0x4440b6ccdb1416 0x1f7a04bc0971402 0x2822125c2db16ba 0x25e04b88dd1ff2) (w 0x27f219fc5031c31 0x3baa238ca270ac2 0x2a9c09b89d50dd2 0x1b5a2cbc5d70416)) (q (w 0x15cc7a945cb811e 0x1b5e46e8a09012e 0x289c3eec1370a9d 0x17942f489fd1356) (w 0x3c3c17847df8b9e 0x182c6cc48099d02 0x1f04503890d9fc2 0x237450480471416))) (q (q (w 0x226c3ec84c8926f 0x1c2403c871f1cd2 0x11c417e82fb0df6 0x15cc64c87bd13f6) (w 0x3f9c36b80971406 0xfcc116894d1b9a 0x282c3e08a070692 0x4dc46e8a09008e)) (q (w 0x25bc49b856113fa 0x183c10f89ab0456 0x27f409b82ce88e3 0x11c44ed80770ac2) (w 0x8b44b789ab129a 0x1de4101822b043e 0x1b5c3b680971406 0x237450480471416)))) (q (q (q (w 0x15cc45b87de88e3 0x15dc3c3896f1242 0x3f9c49b84710c26 0x1f045038dcd0dae) (w 0x1de40238a0b0eda 0x237450480971406 0x27fc3e18706812f 0x2374504809708e3)) (q (w 0x23742388a08812f 0xbfe17f8c5488e3 0x1b5e1a4869d1021 0x27f2383c57708e1) (w 0x27d42e785e51ba6 0xa623ecc471012e 0x3d4c7bd47df80a6 0x25c4fa88dd1412))) (q (q (w 0x2b1c6c249379406 0x28243b6876f1416 0x11c24a6c47111ba 0x243423849918ac2) (w 0x199c76d82ce921b 0x1cf44fd8203045a 0x179c2b986130326 0x11c43be850f0e12)) (q (w 0x25c4fa88dd1412 0x276a4d5c717129a 0x27ec49b807d1bce 0x398a4e9c4710ae6) (w 0x20e4775827b01de 0x1f44134852b094a 0x1f542a785511cd2 0x173c2f187d915fa)))))) (q (q (q (q (q (w 0xb3c374803f13a6 0x11c44fb8a051bc6 0x27f409e890d1356 0x24b441088711322) (w 0x248445b892311d2 0x1df438b894d0f0e 0x2374504809713ea 0x9ee5c183f8807f)) (q (w 0xfc1018573126e 0x2824238877d0f0e 0x25344c889fd11ba 0xfe04b89f50e2e) (w 0x15cc46e8be11411 0x11c448689ab007e 0x25c4fa89fd027a 0x1c1c4b7403f9322))) (q (q (w 0x824167403f807e 0xfc0b6409780f2 0x139c702403f9322 0x11c62be8a6682db) (w 0x9ac43888471aa1 0x1f662b98a5a8e0f 0x404401f83b51cc1 0x16f46838ae315aa)) (q (w 0x15dc0238a931426 0x1f64524868914b6 0x1f1c3e08a690fb3 0x179c75848dd94ca) (w 0x23442f180f4921b 0xb2a07ac5bd121a 0x3d446e48d19ace 0x24de62e803e81eb)))) (q (q (q (w 0x15ac73a894d99ce 0x15aa4b7ca5d0da2 0x255a4a6ca5d129a 0x2ac38287d3064e) (w 0x25e4808810b0eba 0xd541a9836b0992 0x380c673840f0aee 0x1b6c62e803f138a)) (q (w 0x211c3f3894d0f46 0x29844f28cf7125a 0x25bc52e866b1452 0x1db428b827b14be) (w 0x39d446e80f514d2 0x3734165427b91ba 0x9ee46e827b121a 0x9ec2dd85b111a1))) (q (q (w 0x314c7e6427b91ba 0x2e0c71f8797031e 0x2d3449347058e06 0x8244d9475d87f2) (w 0x1e6c03b8c0d013e 0x23461a5883712ae 0x3e7416586e30c7d 0x1ef43dc85e70ebe)) (q (w 0x8fc175864b0df6 0xdac3ac82390476 0x1de45148a61138e 0x145c72549278cf2) (w 0x24347ce82cb151e 0x253607f90110b7e 0x25344688b55124d 0x24b449087e71636))))) (q (q (q (q (w 0x1de467b867912f2 0x373401f8a5f0eba 0x1d764f28c5d0222 0x17644cc8c6b1365) (w 0x2a4c50983510cfa 0x2e946db48d192f2 0xfa493c3210696 0x23441fb894d970e)) (q (w 0x21c442387e7124e 0x33dc509892d04e2 0x25e43b689e50eba 0x39d43aec70514be) (w 0xce43ae48d18e16 0x24f437186a90e76 0x178c2f382cb0a2e 0x9ec2bb88d10f7a))) (q (q (w 0x3d646e80f514d2 0x29a213dc5c30bd9 0x3d452d87c31916 0x164c2e282ca81eb) (w 0xb2e3a58f07145e 0xb2c53287c70fb1 0x292433b80968597 0x8b44ab876d0ae6)) (q (w 0x87c4d981350ef2 0x1f0c58b897914b6 0x170e07a82cb14d2 0x40423a5cb41007d) (w 0xb3c04f812b153e 0x25e44f280770cf2 0x183c64c475d8ef2 0xd2469683f305fa)))) (q (q (w 0x2c5c3b682030eba 0x255c11387c114ca 0x170c50980f5045a 0xb2c53487c314b6) (w 0x298c808809e8fb3 0x1e43ae834907e6 0x284c3ec8a490cee 0x1db410187790b86)) (w 0x25e411387c114ca 0x296c1168957162e 0x3d41658a690f86 0xb87))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,1805979735667294212),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(14,1459208065542299657),(15,8412530502476195242009),(16,419247151880939454853230208444748456411142),(17,886396201694690895436865437737),(19,126034243265919892595023877),(20,62871669742819338093822097),(31,1474612),(32,51177732271744540592822693277680771078),(33,10330415388002196004872),(34,120960709066900),(35,16980385975),(36,3122447353025631909537071112179736471700537369),(38,421967749017621098016838501415330152333316),(43,122607224676495),(49,59848285179029953738506375),(54,99135754523020228232028167),(55,132506722295991),(63,178283314408939000453610389508),(75,2454463750953809491413888158318609),(78,125906229543045),(79,299617157098853675141968330760),(80,1207024624592855044),(81,3088743),(88,68009641239055924328562821),(91,7527109348922510909572),(92,138550613057660),(94,1616858794599284840),(95,136905372795111),(96,99135754568056224505602065),(97,72846340826363998915141768),(98,25944129717593045019225135130826755858509297066004),(101,5111603023376948925511746670624892),(103,9297974252651420786785),(104,113260906021007),(107,12282405030),(108,132506050617501),(110,1134999473396588649),(111,515045321926098099812703469702),(118,136905372786914),(119,146467081652318135064054231881505223414115103963709899127910473737),(120,130869245464505973024653331),(122,117658482581590),(123,619038332069011620116506788020),(125,2454463750953809347297600570818577),(126,801725406134829203),(130,5111763977345377464972581509496953),(134,1085494519158989007),(135,255925562459837279535665931684104993732218125291667460),(136,132506655170743),(137,1080987064260829280),(138,139104395911375),(141,36574064795469738422878230),(150,14647012049144898576388),(159,983027758704023976658424029188),(160,14647106643980540108804),(161,1012719580152844817852717539348),(164,13208413748962578186278),(167,136901480038553),(170,1607802660835196936),(176,4503227309703474807797720865194118),(178,116010624778388),(182,126457260597391),(184,2454463750953809491414437914116113),(193,2072663),(194,596756922851231226875797086341),(195,1117024657372807265),(197,1022563257273840241868556894227),(199,16175128798),(201,16175186097),(202,10404391531424638009371),(203,4462669911486872354917104068214924),(205,1116994974048518160),(207,14698143901),(208,896316943107276935),(212,139104395952301),(217,139103053652156),(222,279796513287508077533527703569),(224,36573843357952170841579545),(226,2271899778577775274351287710793772),(230,99517145014429),(232,12618036865012607639574),(239,37480832969660160073408558),(243,99135754491495030974652441),(244,99135754586070623149301765),(245,623991906020796503921966153849),(246,9298244507667832733726),(247,1080990367828746281),(250,138554573168781),(252,16175055029),(255,824258249289400444),(264,11363757328498918924313),(266,5030552625516973389041000359534712),(270,1085491220019667089),(274,8892344075504718160017),(280,548888),(281,13208413752811003355174),(282,139104395829405),(283,16980517053),(292,59156568563266547544185103954687098884),(293,1017928976788996268),(300,76171034543873903486271600),(311,26297162171439285639913479),(316,10846928735012546469894),(317,36574359943352377787457574),(318,10847144912193109417990),(327,5111620359373792580683309211746428),(329,4706091024657542326584348369027206),(334,4848070369274782622717381442863238),(337,35667259745789626152296489),(343,12282405033),(354,138552894521416),(355,299612925378793133324431048729),(356,99135754568063921825587208),(357,139102583201878),(358,15973769438),(359,299617157098853675141968347144),(360,8117513251720191443078),(363,2150098842696874520912291057254404),(365,12483674284),(369,6641530511650326749316),(371,107598678058756990325727277),(372,3456759802610970293228846808983953707041439748),(373,2150190453584401461496005454520324),(374,126457260597399),(376,1080964527158460560),(383,130302598029444),(386,732891939054826197901163962393),(387,108210298305266000844955695),(388,9297974246605583335548),(389,136354877857879),(394,9298194951023394496617),(403,14610298719827592028177),(407,886400735277397600364078424137),(409,9261193367140814684303),(413,72845455265533977341075592),(415,99135754568056224639950865),(422,1794207),(437,1387141674136010772),(441,1139543212245614780),(450,6937351643847551194069481413738521),(451,1022571721747150195295640870967),(452,1396149973036613654),(456,819741999438700567),(459,1693419987123232809),(462,343042511369504239912566730895841894400022),(463,299617156656100303720688066582),(464,11437512783995016241174),(466,1270082716897075218),(467,881451091183166767883663024196),(471,100067639189659),(475,11363649245956488470569),(477,933438225492907840121103376425),(480,10330424401798990340103),(481,10920940888539839766533),(485,139100905971886),(486,1139543211641258141),(491,2072749),(493,16779190479),(494,127008962437301),(495,1842008532686258180),(499,139100503195807),(500,122060220711062),(502,9150589481488167305336),(510,80273342496835),(512,484618917385840316845448570179328858570756),(513,11812413585),(514,1491011),(515,108311694327940),(516,109411205955716),(517,116008275722372),(518,124804368744580),(522,8783169758512061568340150718996521),(523,8707854109071897665669),(524,1459221259950268420),(529,8560320698774204096645),(534,1026932878649892996),(543,3837386685925652897799),(544,1135029716073283614),(545,6612798422729536300421297610293289),(546,12282405021),(547,76171218997807690325917726),(548,8449545648294411444359),(549,76171218997757654090457127),(551,287234733911821991750637297705),(552,1040455772629557383),(554,5111741693517791369857539643482229),(555,963883583378350214),(556,1035941177416278150),(557,76171218727564770823577717),(558,1035945575865442438),(563,812186592599971416576866459718),(568,117658012811350),(570,1044962119425269896),(571,1085498367919530129),(577,1139547059999326328),(578,12396716470724299653136),(579,137455128600798),(580,1085494517279801510),(581,89464348029139843910148101),(582,16779190447),(583,12282404887),(584,15053020595190753755202),(586,112709740839044),(588,8523413684433733386406),(589,113809252466820),(591,100616858050710),(592,80273342496881),(593,127005875339414),(596,89464311009554755215458329),(597,13208364209366676987945),(598,1085494515534733448),(600,18740379517029239962648584),(602,126035128835749417312296977),(608,564567156582745544208336289949),(615,15237402456538739040278),(616,108203214755541699263078479),(617,257515709381282286892631638024),(620,257506036793989630105254789128),(630,131402243891334),(634,1076486767061123240),(635,257506036793989633953746812936),(638,99517749076101),(643,1080973868241920017),(645,2271892347914856037619194541916176),(654,107598382910851808959569961),(663,93393320049403090404974596),(668,1459210814321369092),(669,9297717507335653629975),(671,1080990367829262441),(676,6288121451134050686827150770102322),(679,1540282755446259734),(682,28412966809682178847457300),(685,1044962122311327951),(687,8191322758108935544991),(693,544994935452770340),(694,12617908257),(695,16980222140),(696,55314923752185818608492617),(703,12617964804669589348377),(708,36574286079820937403113480),(709,170159794741748499914795756004939950899208),(710,16980517033),(711,16980476092),(712,1085495069048881318),(714,138554371768461),(715,465552803321283097726092635656624212795417),(721,14899667094),(724,1135044559480258590),(726,1080989268317249641),(729,10330361345906179227665),(730,1013431976647590045),(736,14647043593583743614985),(737,117655865188438),(741,8560320685028630929541),(748,93696104699460626340372505),(751,144295676237479092629783422816950273032236),(752,1085495067438293168),(758,1693419987324559413),(761,29962032558117612831505744547553486302732116762642),(766,126035128849273411609174061),(769,132503768916113),(770,11363649242107861958661),(781,15436906723),(787,881448370989410184922258546724),(788,4464575966839457521686),(789,99136086636478846428848196),(792,124825428261900788135673878),(802,124825465155388385798840342),(803,1396207699544694803),(806,1031445275041407124),(808,10330316308810393894920),(809,76171219011327288455594156),(812,1130530513351966886),(813,4848070368971887026478075889385639),(814,72846340961487377543512196),(815,1135030259520774240),(830,93091900341310668878880793),(847,16711999689),(856,15101034649),(857,16712081577),(859,1265563178176503830),(860,614087780099689331463759888520),(862,69218419579299602711494788),(865,108211478896886720404004943),(866,132506654974153),(867,9297920212204671410293),(868,139104395649205),(869,8892344075503711551645),(870,103366241173637),(871,126034501659974902867107860),(875,132506654998697),(878,13429734148748914294828),(879,9298280477633597218857),(884,1261025489527685125),(887,31435871731111196889522201),(889,1135039063399366860),(890,1139542662422429868),(891,1135039063399170220),(892,1135037413527748780),(894,279808000370424893023302664236),(895,71334740861516989099909265),(896,1648379043718479918),(898,1085494519159070934),(899,1072091741169988442425332670500),(902,9335137998563561824445),(905,812122821762865142198591365145),(906,1080995317645164718),(911,124825649627337670324174870),(914,137455128649961),(918,16175145137),(919,1085498915863101600),(928,232759023736076107084845989908),(932,1540298698364862486),(933,125906632122420),(934,9150670547930928717944),(966,126035128804232467466305562),(967,12102005421855090458632),(968,12618036868861838114889),(970,8301971678658546483336),(971,132506655170695),(974,46524744610296222429038937919946170386),(982,3800421132487614603289),(984,881506399244266231986032812052),(985,11363757328498919055401),(997,2352974937655355013874126740987924),(998,1751936540138848260),(999,3481897),(1000,1769950938648330244),(1001,1787965337157812228),(1002,15237433991081509568534),(1003,124824616366432827151122451),(1005,1823994134176776196),(1006,12617996332615759814681),(1007,1035927981531652233),(1008,84628386433217748785111057),(1009,2292169798806289013269453636509704),(1010,3514653),(1011,3547445),(1012,15827698258648691277843),(1013,15237542059880044871702),(1014,1008926177124515936),(1017,136905372786910),(1018,257522661221262924919569956886),(1019,1004420927825969182),(1020,8486529217774857560160),(1021,15680200859556904206344),(1022,3481873),(1023,3514641),(1024,127558718234757),(1025,1751958533056086060),(1026,1769972931565568044),(1027,14352044320389790793794),(1028,1080987617909276829),(1029,108211478896886720403791879),(1030,15975065032461302022161),(1031,1080989268317118505),(1032,1085495069048963248),(1033,299612925046751744395705753631),(1034,107598678076773038438522948),(1037,250085952787394322802864758806),(1039,3514649),(1040,3547417),(1043,3318043),(1044,3416349),(1045,257506036793998641153001570312),(1046,3547421),(1047,137453853335751),(1048,12148007057),(1049,8265145769249180598430),(1051,16174760113),(1053,3252519),(1054,68623504908040331697814292930874253321),(1057,2433305),(1059,3547433),(1060,14942340130748496445506),(1061,84931392507254564823752729),(1062,1783483730447679532),(1063,122609238007904),(1064,1819512527466643500),(1065,1842030525603495980),(1068,138000857333908),(1069,909407),(1070,12618104421206980812825),(1072,2531609),(1075,115154169283443240294711316),(1076,999917328870326343),(1080,3547447),(1081,5679698654328172285917706078986265),(1082,15348127970173423058976),(1083,99516809453716),(1084,900819436108496912),(1085,15237542093967858524182),(1086,1080963427042459664),(1087,108202698242201285109932073),(1089,15101034653),(1090,8855419053362740609158),(1092,591802740230241978953385951254),(1093,3252549),(1094,3285317),(1095,574473397017020715468198314121),(1097,1080963974516449334),(1098,92367298945064),(1099,1135039059707306038),(1103,3481929),(1104,108505261742988124907249672),(1106,103915996545052),(1107,36573806464465124410597401),(1108,14610298737421724516418),(1109,2941209),(1110,1013431426019033128),(1111,1026900988382969956),(1112,66498484090639526938181777),(1113,16980517069),(1115,3383639),(1118,3514711),(1120,900800198816596040),(1121,1134987379439861884),(1122,131951194325124),(1126,963850593599782998),(1127,12618036865013211799574),(1129,107599010100150317097787465),(1130,819735405523927094),(1131,72845455265533977341075596),(1136,3514721),(1137,1035908187637710950),(1140,3416421),(1141,127245530462460982172885090),(1142,3481957),(1143,1080981566702493782),(1145,255046176679795866753950859272),(1147,3481959),(1151,684627416702812184),(1152,53198639737299335484866695),(1153,1135039062526099577),(1155,1008886589873487968),(1158,1085491220020060320),(1159,657604719426961424),(1162,3481969),(1163,4523492377869821477881241731743884),(1164,84931208287543697500405808),(1165,1139532215585407016),(1166,126037490032514844821200937),(1167,1026930674324283433),(1170,1059801499683804273550593548310),(1175,1022572628441514906268260155414),(1176,8412530547011919970441),(1177,1117012568181407864),(1178,3416445),(1179,16174546996),(1182,8892402627798036652237),(1183,136904230830104),(1187,1067478469435760772),(1188,74960817064825511073480744),(1190,12685000756),(1192,1121523316177797284),(1193,107602515179684354985713700),(1199,465525886129827611764275708054290032566276),(1205,13134545706772720951337),(1209,419248647587067170928275128061873673764880),(1210,139103254085660),(1217,250093206342352544623625445398),(1221,257515709381291294091886362632),(1222,14942159953224739758086),(1226,9335178533160573698252),(1235,12550856870),(1239,711649014467035166),(1248,1035937876733272169),(1249,900803498021822473),(1250,4464575992129231691817),(1251,36574359943351278141587476),(1252,12618036865012607426579),(1253,108202919607636519910301769),(1254,13208364209366677250121),(1255,10330568524683177787400),(1256,10846928735012546469897),(1258,12618104422856248205331),(1259,99517480640660),(1260,65804006608978724842772776996427079746),(1264,120410953269398),(1276,1031423831812767891),(1286,100616455241875),(1287,3969690553638714945877731433676775144420655140),(1294,7895918079571503816727),(1301,1085497268071956649),(1303,2072798),(1305,983027758704023976658423955460),(1307,9298240002412830990441),(1308,136904701681871),(1309,1396163716931960851),(1311,1022569908321486752808014635049),(1313,1116972980930379896),(1315,138553766912117),(1321,1765472634030112814),(1336,20941159335382589571854621911774299336481496424048079925485574),(1342,299612018352387025176547868694),(1351,124809335308436),(1355,99136381680793537099407385),(1359,12282405014),(1360,8892375605650314879142),(1361,28412966809682178847457288),(1362,3579060201952221798408),(1363,12618009843414641926169),(1364,2810185),(1365,1481735960290443286),(1366,933442456770242035414397665302),(1367,3383607),(1368,2547993),(1369,292172589650934328110566522900),(1370,72846303991423745291264150),(1371,544759509646406076895413289100),(1372,2393557092255444932944096265420817),(1373,1540282755446104086),(1374,11437512784544503603222),(1375,11437373172956055117855),(1376,16980476124),(1377,1049465721669984422),(1378,262470492037476332793191841836),(1380,1134995625105686558),(1381,108203214782563847118823494),(1383,10268639304),(1384,136899398795288),(1385,8053653528),(1386,16980345020),(1387,1116981226327769118),(1388,128108608250023),(1389,139104396026076),(1390,122608969900183),(1391,88517128732696),(1392,92369245175848),(1393,16980345013),(1394,123155570753608),(1395,10268442696),(1396,16778977439),(1397,272378244514577835265767391305),(1398,16779190503),(1399,16980517095),(1400,905331838540906661),(1401,12281241623),(1402,12483698857),(1403,42041297754332823351920070234126581768),(1404,11363739315200122454036),(1405,1126032412893462700),(1406,1540282755446136851),(1407,12617949331),(1409,16174776489),(1410,9150598490336890331256),(1411,1540353673946251286),(1412,11812462745),(1413,3088693),(1414,881506399096678753204311326725),(1415,3416373),(1416,10367592619970448998420),(1420,128108608282784),(1421,3383655),(1422,4427119891651573693960647503465179189317148693),(1423,255046176163273525740431646761),(1424,299612623073582792313586130969),(1425,18135842811238431282331656),(1426,1040442026653720711),(1427,123705729663118),(1428,703187724824897537175839735820),(1429,8892402627794479456421),(1430,1085478022457639048),(1431,1337602078234935316),(1432,1044961022799585444),(1433,1017933926738911410),(1434,139104194584783),(1435,5829855722268025618455),(1436,136353804632183),(1437,1035950524204638342),(1438,2150190453584585897409895756611588),(1439,76171182117838041390874820),(1440,125906632220841),(1441,11363716799950899028004),(1442,115461875466333),(1443,100617462030469),(1444,9335137996365947961512),(1445,9335097462319832735945),(1448,3434717673673645988339221014867557638708862996),(1449,1040455221128716412),(1450,11812470845),(1451,1026875692635357200),(1452,76171219038349435975893196),(1453,9261274453928635383966),(1454,16845750444),(1455,28412966809694825110355993),(1456,3514697),(1457,63143218449827566906698596972170543164),(1458,11812462749),(1459,8892366572059291353248),(1460,76171219038349435975631020),(1462,10330613552982870114321),(1463,16980517024),(1465,103366375415972),(1466,812186592599971412728172576772),(1468,99136086609449551411879961),(1469,8117364616987958976652),(1470,99136086640987943144570948),(1471,16174653600),(1472,99135717629532080812924953),(1473,16175128753),(1474,5679631829143646060664992987029524),(1475,12685058222),(1476,1391629878721413128),(1477,2924873),(1478,1044962122310688903),(1479,33853833920188962826453008),(1480,99517749108884),(1481,2109568691251538281200733216997384),(1482,13208332683068834390054),(1483,900799097895395409),(1484,1085493418036633776),(1485,756683907134595081),(1486,10330505459994743455761),(1487,136900472651816),(1488,26297162157928486757777430),(1489,6937173413731375961323562964074583),(1491,113945095885364726375833625),(1492,103365435711633),(1493,986391135013683357),(1494,2072814),(1495,1035950523533221990),(1496,11437512780696078565398),(1497,812155164439587352626661474312),(1498,8052809885368284702762095335383058),(1499,72544109497576523344003206),(1501,10330415389651463372805),(1502,89464237222577360865640456),(1503,7674638256168252850185),(1504,257515709381291294091886379016),(1505,12282150963),(1506,120960373522453),(1507,762637562868388334203147034674),(1508,89464237222577360865640473),(1509,137454121574547),(1510,100615985537171),(1511,1126028015450906802),(1512,124258908332187),(1513,15200585535083281694788),(1514,2804229396311583113222),(1515,1130531065322373289),(1516,136905304703072),(1517,138555176222816),(1518,93696104915636158239940630),(1519,126034501659974902866935813),(1521,1085498367650930864),(1522,113260906135695),(1523,106691540967680800759291942),(1524,89464679944432381115809817),(1526,12148015249),(1527,8818584123005593862279),(1528,99136086640974748803276808),(1529,1085494518957596873),(1530,136354542321736),(1531,16712081639),(1532,1121523316177813670),(1533,963857191877664901),(1534,299599625423736802445373915156),(1536,9150553435095270719608),(1537,138554572218465),(1538,124830814715678308998627350),(1539,900799093062967305),(1540,103915996954748),(1541,12685000861),(1542,16779059359),(1543,272378244514514778272773226518),(1544,2072817),(1545,980480550969046753614878007362),(1546,567044850418962585529831628948),(1547,124825428261900238379884582),(1548,2109586025132282222282367259844616),(1549,1044962122512392367),(1550,16174547101),(1551,940872213290279999756806357052),(1552,103366241173657),(1553,11745419424),(1554,12282380311),(1555,138003474841748),(1556,1022608598670675382811293573145),(1557,127005875388591),(1558,15101321392),(1559,108203214755541699262930991),(1560,113945058951344181303648287),(1561,9224218816401005338781),(1562,11678253213),(1563,1135043461646319713),(1564,1035937873579024425),(1565,1139548160853319868),(1566,8855401035659521876039),(1567,130856783372454),(1568,1085491217402429599),(1569,1949923),(1570,130857387475110),(1571,124807187701924),(1572,12101951378660031799304),(1573,99136086640974748669124625),(1574,124806717800596),(1575,16778666159),(1576,9298185943824139755625),(1577,8892402626148500578480),(1579,9150620954448621805607),(1580,1031448572636569773),(1582,16174719136),(1583,138555176222806),(1584,1044937379474096264),(1585,9150485859658302169097),(1586,886400735498763035596462563366),(1587,3813588059840100953665745196412329075820142596),(1588,1049447026616762533),(1589,15100797085),(1590,2048111),(1591,131403921899695),(1592,1067478469435760787),(1593,1080990367828877417),(1594,100617059303574),(1595,66497856797758229383905413),(1596,1135026966690889852),(1597,138004749852849),(1598,2072671),(1599,8412530547011919970436),(1600,123705259655192),(1601,9298239956233342033961),(1602,8855473062466562695209),(1603,15100936351),(1604,12282404999),(1606,16980091054),(1607,1135011022027219100),(1608,15100919965),(1609,1949875),(1610,2454463750953809410349645024141332),(1611,12654934852911363571720),(1612,16175055020),(1613,1080973869852729385),(1614,8855126267699847921694),(1615,9297978755151536250903),(1616,1130533264211607716),(1617,14899593388),(1618,125355601207437),(1619,1085495065357164625),(1621,564567155771003225575670390932),(1622,99136086640987943144554504),(1623,1080994217999442085),(1624,8053768216),(1625,7895918115861831000198),(1626,1134999472658194472),(1627,12483698833),(1628,8892375604550803300525),(1629,136903559659544),(1630,12617964799720780357639),(1632,16778125407),(1633,16710811672),(1634,1396163717401862163),(1635,139100503318676),(1636,118209782366367),(1637,16712081637),(1638,299617157098853683939135242248),(1639,1117018059497611305),(1640,16980304031),(1641,1062977070912282820),(1642,136905304703000),(1643,1139547059596656760),(1646,252559716987521837668862312452),(1647,108312969576589),(1648,1080995317645303982),(1649,262463237744553761983627837444),(1650,62871706577752443885592712),(1651,8412679160296561352741),(1652,37222603058978762911321896711393214600),(1653,8377481972607204719257306616373318),(1654,9298059812248247607377),(1655,12618036868861838041110),(1656,11437373169107428777991),(1657,15973408934),(1658,15503646895),(1659,1693419988130258985),(1660,83571205636120),(1661,10330505466592283009046),(1662,93696104730988573517668377),(1663,107599010140684363347304516),(1664,76170738873498934113280067),(1665,132503768899729),(1666,72846267133972642369028230),(1667,2072733),(1668,136905171460325),(1669,1135043453593198689),(1670,16711999717),(1671,255044061059611529606949158920),(1673,103365905473693),(1674,272378244514564324466885181462),(1675,11363649242107862130708),(1676,103366576545937),(1677,31435871731111196889497625),(1678,122058073063596),(1679,16711983273),(1680,53198824209243672341971077),(1681,4706014257261873500687430625394825),(1682,1035925232349929606),(1683,108203325431501441642864647),(1684,2271892346101135253292025345753104),(1685,15200585535083281694728),(1687,13429788193594314162225),(1688,8449626707039517778080),(1689,262472305979671133941301526556),(1690,103366375415956),(1691,99136086640974748803342353),(1692,8486204919017993150497),(1693,119687567288493311217205314),(1694,12617996332616364138518),(1696,84628017354219986402648089),(1697,990907378890416262),(1698,16175055023),(1699,132506050797744),(1700,108203214755541697383784486),(1701,999893686014959766),(1702,9298127387684947132540),(1703,29961965646353279914391515904291907012083186728964),(1705,990907379897245829),(1706,124807187751066),(1707,8892344075504718184593),(1708,108203214755541699464142895),(1710,107598678076772488547999780),(1711,11437373172956055117849),(1712,1044962122311262409),(1714,15973753039),(1715,16175079631),(1716,70126147096801536703266948),(1719,139104396026044),(1720,1013431975908999325),(1721,7424248316578778289887558092046406),(1722,139104060407965),(1723,5050891988826462662457761843183748),(1724,16980590749),(1725,28412966742131483441569812),(1726,574474002033395901436303573126),(1727,132506722296016),(1728,15973752991),(1729,16174932127),(1731,886468435344661454830715985993),(1732,1013431976714698909),(1733,1085494519158874285),(1734,132506655170726),(1735,10330613570575056158737),(1736,136905372786917),(1737,11363757332347545362452),(1738,89464237222577361335427080),(1739,113646406426018295895629848),(1740,16175055055),(1741,16980344989),(1742,1013430876397371551),(1743,1085497268139327657),(1744,1013430877135978650),(1745,1712335),(1746,1135039063399170237),(1747,1071984270166999175),(1749,9150634525732254580777),(1750,4888627757516640124024896825491624),(1751,108205022599515166208704582),(1752,1031424932129874068),(1754,10330316306611169271816),(1755,89464975227449398050234376),(1756,103366643851428),(1757,22972247214602081519443974),(1758,1035928531555958952),(1759,84628386433217747979804692),(1760,1121476580557750344),(1761,2353026940507877404997256078737476),(1763,31133418915280303409061913),(1764,123707676033183),(1765,99516138307731),(1766,1843419),(1767,1693419988264484917),(1768,299616552193177004301131112470),(1770,10330415389101976133654),(1771,1080985420429500528),(1772,8449626711987857039533),(1773,131957436235919),(1775,12027736547755672788998),(1776,9187559540726467166376),(1777,299617157098853675141968347156),(1778,31133566520765789206003734),(1780,1837510434241421316),(1781,122607358959767),(1782,10957888430329154650148),(1783,15237433991081509568537),(1784,99139185693982980500168729),(1785,71335183677961894102442152),(1786,1062975421308903557),(1789,89464347903039054343864345),(1790,1035941177416278183),(1791,15237474523479968129046),(1792,84931097580054907558871062),(1793,11363649245956354228265),(1795,100617462071444),(1796,17614096554156082120614521895129235460),(1797,11363757363134139375652),(1798,1837523628649390084),(1799,32702415023542671729326757736682542253991788879876),(1800,99135754491495030840434713),(1801,8560320695475333529748),(1802,10330415394599735599109),(1803,136347764326487),(1805,59485224696296771090072243376925253698),(1806,71939609680768615469858967),(1808,1067419639053328420),(1809,8296352310013454361379438493581316),(1810,6567788573550717616156),(1811,315820256148460409418912161107197832716433),(1812,13872496543860580065321),(1813,49187399129987718660791845226631184389),(1814,89464680084040120937947153),(1815,1765445692438200350),(1816,88521222914078),(1817,1085494517682479280),(1818,132506050863261),(1819,14905446623357811671084),(1820,1135006621967024182),(1821,402911604467305548626650698080924291088388),(1822,9335137994714801275044),(1823,132506655170758),(1824,8707908163813708087502),(1825,16846143648),(1827,8301881606666467917848),(1828,9335137994716210602180),(1830,32702415028987521927355516847590023453765615820804),(1831,11363433064927097757716),(1832,886400735498763035595321565225),(1833,13208945173718608044105),(1834,76167972019532010070442038),(1836,8892393620597372477639),(1837,9335137994716076343465),(1838,981897982156128310),(1839,1117016417478754424),(1843,1035928531757236384),(1845,1310769),(1846,9298194966416557285481),(1847,12617964804669790674951),(1848,1035947774888738918),(1849,88521356574736),(1850,16174620832),(1851,12148088992),(1852,8892362068459999576233),(1853,1085493417432424617),(1854,122058072907929),(1855,15973753051),(1857,84628386289094863456772113),(1858,14499438108649850052614),(1859,136905304703048),(1860,107598678058758090038738980),(1861,1818735),(1862,596755109204251885999418310672),(1863,53199193144132843315757192),(1864,8892375603998564417693),(1866,10330568523584068886553),(1867,299616552193145448315199102996),(1868,51177326549277879107529656045695811590),(1869,1031427681043259561),(1871,16778911943),(1872,1126026365042745478),(1873,1441825),(1874,136900472274968),(1875,9297983259302731743356),(1876,287232617701125675311106826259),(1878,1031434827734524040),(1879,3813588059840100953665745196412329075820191748),(1881,8486403093895547002934),(1882,57126209620339000407900180),(1883,132503769137312),(1884,9150409306713055330424),(1885,113945095885364726577160217),(1886,16711999657),(1887,10330568524683647590420),(1888,132506050797737),(1889,1117015316825890936),(1890,9150337241971252297848),(1891,623994323909329222978881552548),(1892,623994323909329235073576566948),(1893,257506036793989633953746829320),(1894,16174776506),(1895,74960153085638142573183096),(1896,1085493418036633764),(1897,1117016417612955768),(1898,76171219011325635698483372),(1899,84628017435285879810891796),(1900,2048095),(1902,6287839163020074151458660036100118),(1903,9150233644879191466009),(1904,8892393620597171101872),(1905,126456051982423),(1906,37782842856461103320588318),(1907,96768701497501),(1908,1540129),(1909,262474421489161483201370275844),(1910,17614360195764928077432756408097587204),(1911,15089733919008555704326),(1912,711652309847171095),(1913,16980435133),(1914,240186664672854735527751106568),(1915,99135754568056224639754248),(1916,2352974933726346100123832875687944),(1917,9187564042126802657476),(1918,12617769117),(1919,1031445274437066899),(1920,963883583378350223),(1921,1121528814003601508),(1922,9187527987483609169974),(1923,2072783),(1924,402913099930024543022337191212044221743110),(1925,1031448572972048548),(1926,1035931280670605480),(1927,10738704529),(1928,1080995317645164711),(1929,1391626030229389320),(1930,1013402285939949598),(1931,851279296895164548),(1932,8855337975369738035254),(1933,10367601624420723245078),(1934,132506655138011),(1935,9150666049822886010953),(1936,8412724196295184293984),(1937,8855464099249048592480),(1938,1139533865658450016),(1939,127008962322565),(1940,1126031863674683580),(1941,100617059295385),(1942,9150296695277598482455),(1943,127005875413161),(1944,981897982156275784),(1946,139104395952302),(1947,1085495618804056136),(1948,139104328925358),(1949,10330307299411914530824),(1950,10330568516987066195975),(1951,1044961022799651021),(1952,1040432131183206535),(1953,1004404982089474194),(1954,108202919607636518030991401),(1955,16175079581),(1956,31133049917338539434254358),(1957,2109625640724954896877488093446152),(1958,124827752556162073682960457),(1959,8855337961076086874140),(1960,138000991568022),(1962,93091567993669817861308421),(1964,1026930677478531177),(1965,8486511172590022500448),(1966,107598678045244540498288645),(1967,8375646055617254277252),(1968,292184981804677181808480296967),(1969,15235211414),(1970,100616992293014),(1971,8486529178192438960152),(1972,1035953272043544681),(1973,124809201172684),(1976,9150233644879728287753),(1977,16174538909),(1978,136902620217416),(1980,35062058741003645136085011),(1982,9335133490566693347532),(1983,299617156655902133792211673110),(1984,136901412257846),(1985,11812446353),(1986,16980435164),(1987,12618036868861837647879),(1988,8744301683124866555945),(1989,100616455241779),(1990,2454463750953809491419386186244116),(1991,732891939054826197901231071257),(1992,8117414157133615865989),(1993,127008962584740),(1994,1130530512345358486),(1996,10330568511489306730504),(1997,71939646596776410226475208),(1998,125908712800453),(1999,8117450179332826775684),(2000,126037785180420023637155881),(2001,3468379739159299039239),(2003,11363757328497979400217),(2004,75566055071188231870718099),(2005,9150593984537434456197),(2006,990907380501389460),(2007,1008928926440464542),(2009,12618104422856517148694),(2010,89464680084040121072099336),(2011,62870046294216368882516103),(2012,72846340961473635594584201),(2013,11364045585263551201321),(2014,120960977109061),(2015,11363649242107862032389),(2016,51177428023221085351112044226535464966),(2017,373889326887302676429458841608),(2018,170158797070203461017491916287379673071620),(2019,123709756571796),(2020,1135039057694236696),(2021,124825391327875843876003871),(2023,89464975092337560468619289),(2025,12618397156832027656231),(2026,103365905473689),(2027,343041848317259324853574490297255202316310),(2028,8892375591354986004653),(2029,14161469606),(2030,8892362082205639770281),(2031,1135030266232430748),(2034,810733705035423879),(2036,76171514199738472954396817),(2037,132505580855453),(2038,107598678099293235598630980),(2040,132503769112755),(2041,11812446361),(2042,1085494519158907081),(2043,8892371100950639263949),(2045,990907379897114757),(2046,1031448572972048517),(2048,8892371100950370828488),(2050,62870636594538024132509831),(2051,1818843),(2052,1031445275376517253),(2053,2454463750953809491419386186244118),(2054,510087820219872651512143593616),(2055,7895909108658213396501),(2056,7896017197252722999317),(2058,1135039063399309501),(2059,846776247694688403),(2060,130854165987478),(2061,8486403079601895841820),(2062,9298239987019668201577),(2063,8855337962175598501918),(2065,881448370804924729788666880045),(2066,900812294652584073),(2067,1085493416559976598),(2068,99517748895781),(2069,9297807599670575439881),(2070,138004750196908),(2071,36574286151876881368293398),(2072,1044961019779424422),(2073,9297807599672186118169),(2074,5679698671557025602557134556569622),(2075,126717913166502108745321573257180036950654383443451547393932279814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743026 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170c52f860f031d 0x1f0c3e08a5b14ca 0x3d607a82cb14d2 0xa3a2e1c3d3007d) (w 0x36c45a381ff0232 0x1ef20ffcb4115ea 0xd3c1bc8c090636 0x9a46f7838f0b9e)) (q (w 0x24b44388921027a 0x296475d8a8a851f 0xa3c81886af0d2e 0x95405c89890ef6) (w 0xa3e0c1877b0f0e 0x14c461811913f1 0x199c40090310586 0x9545a08af5051e))) (q (q (w 0x2bfc184428f8306 0x3ee23aecb8713ae 0x2c943ae84ad0506 0x39b451b8c510692) (w 0x8344b244ad8cce 0x31840328093059e 0x2e1c6dc47d98d46 0x8e415c833115ea)) (q (w 0x24b44108049206a 0x15cc2568a770f0e 0x1dec14d813d051e 0x1260c180b91312) (w 0x124468c0d71445 0x40c2024c1831516 0x60c0248a470d5e 0x11b438d86488093)))) (q (q (q (w 0x15fc45d889f11ee 0x1ae454d8a2300ca 0x291c363845b03fe 0x1dec3c287430e8a) (w 0x10dc18a80b91312 0x60c545804914b2 0xa3c0ff8a2288b7 0x17ca0ffc18304aa)) (q (w 0x7a429587d313b2 0x153c2a989c909b6 0x23a445b871f16c2 0x9d449189211256) (w 0x4f421f8d1b0f0e 0x7fc54180d71446 0x296418a843708b6 0x2a543bd8a8b0092))) (q (q (w 0x60c05c8989148a 0x35e34b90308093 0xa3e52384ad0f0d 0x311c1c28f0b14b1) (w 0x24ac147825503fe 0x205c40f8aaf116e 0x3fc4b2820d1d7e 0x1dec5c389d71752)) (q (w 0x269405c89890536 0x1220e6c183039a 0xa0c3ae40d781ae 0x10dc54583858512) (w 0x1d1406b82691742 0x262409e81ff0e8e 0x26fa22dc1830172 0x2e44c48e97039a))))) (q (q (q (q (w 0x269407f84ad148e 0x7360c189d7024a 0x8344df8ba912c9 0x4944d28de31d2e) (w 0x1dec5c389d701fe 0xe1406b84ad148e 0x26247978a23027a 0x273a26dc1830172)) (q (w 0x1f640838a5900e6 0x1ba410183f1114a 0x37bc57e804b19ba 0xa6c522877b0a9e) (w 0x2e44c4813d0c86 0x1a8c78045f3916e 0xc7c5eb865909ce 0x17cc2e787110f7e))) (q (q (w 0xb4c16c83030662 0x24b4490882109b6 0x12b47978a23051e 0x15141c280d7148e) (w 0x231206bc1830ef6 0x13f42eb90372052 0x15cc760834f14ee 0xe3c1c48a3b0b9e)) (q (w 0x1f9c6f78a59073a 0x248421b88711042 0xa3c68d843f125a 0xa6c1b3877b095a) (w 0x262409e82691516 0xa0418181830172 0x1032147c0d70092 0x11542e586bd0232)))) (q (q (q (w 0x7fc22d8a590d5e 0x60c1988281051e 0x29620ffc0d70092 0x734029845b1d5a) (w 0x1240c181ff0eba 0xa143ae41cd81ae 0x1240e68a2304fe 0x230a024c18301ae)) (q (w 0x2e1c57f86cd1912 0x73651180d786b6 0x242c38e843d0e01 0x2ed4153864f0c96) (w 0x22ec410884711ee 0x34742e78551117e 0x38e475389bf040a 0x1d14523809d0a76))) (q (q (w 0x1dec52283670e86 0x262408088d104d2 0x8e422289a50172 0x288c1ad80ff06fa) (w 0x3a9c10d8d2083ff 0x34747ef8832851f 0x31fc29a864d0ae6 0x38e41478bfb02c6)) (q (w 0x19418c8545088a 0x1dc4b2807d14b2 0x1e1c49688470552 0xc0c145831303fe) (w 0x2a2c46882690ef6 0x3740e682d31856 0xd6c07f837d0472 0x27cc05c89891446)))))) (q (q (q (q (q (w 0x5ec1018c2283ff 0x9a41548845103e 0xc2608c8308854f 0xc4c18c828f153d) (w 0xa9c03b896500ca 0xa2c184837d0472 0x2e44c480dd06b6 0x3264601428f93e6)) (q (w 0x15cc53b8fdf1066 0x31fc46185350c9a 0x2fec184844506b6 0x1f452c828f1c72) (w 0xc241be8239054e 0xb4c468828b03fe 0x26244f980dd039a 0x1514511835b0172))) (q (q (w 0x150c7d785cc839b 0x1ee431a87991a3a 0xdf42ba84450f12 0x58c63f853506b6) (w 0x2e42a2835b17f6 0x15e452c41ff8612 0x7fc6f58d1c851f 0x2a7c637828b0626)) (q (w 0x35c54e835b05a6 0x288c1ad81cd0726 0x7c2b08a7681af 0x26246a6809d039b) (w 0x2a7c534835b0172 0x35e4f98a2301ae 0x83c52c856914ed 0x7fe0bb817500fa)))) (q (q (q (w 0x354c26187251b49 0x10ac4008df50702 0x1e1c52382a784be 0xe043489014870b) (w 0x97c4008df52012 0x9c45348a8b039a 0x26241c6838b027a 0x15140e6438b8172)) (q (w 0x25920e6c0b91312 0x184452c8bed173a 0x26242df89a50ae6 0xa44df439d8172) (w 0x2e742778f9912ca 0x302452c8e1100fa 0x350c2b9840f114a 0x26241ce854305a2))) (q (q (w 0x150a014c3090172 0xc2401485bb084e 0xec1ba83f28053 0x109c05385830116) (w 0xd7465b87850172 0xe7665b83f285a3 0xe8c2218aa70331 0x22c01d809b036e)) (q (w 0x666107858308be 0x66467d842114b1 0x3bc41188990902 0x16143e983df0542) (w 0x83c2e68101059e 0x22941e883751b7e 0x2a542cf839d076a 0x541ae8785148a))))) (q (q (q (q (w 0x248c474882d108e 0x33c41c58921116e 0xd3c438838f04e2 0x208453b8b6d12ca) (w 0x1d9c3b48385125a 0x29a409e877d0ec6 0x150a077c0b91312 0x259416880ef1f56)) (q (w 0x4f40148a7716da 0x2a0c52381cd14d2 0x2d8449688210f0a 0xd7c46183851256) (w 0xc243b187670ed2 0xa9c05c89890efa 0x1d9c3b4835f1186 0x7a014c3090ec6))) (q (q (w 0x262453b85830a8a 0xfe2077c7850172 0x3f3c19080ef0c22 0x3be05c898914b2) (w 0x189431184af0f39 0x1d5c30b895e8333 0x83c08082cf0332 0x29a453b813d1b7e)) (q (w 0x3bc22f85630ae6 0x208442388e9116e 0xe5c49689231242 0x5404e8a83148e) (w 0x1df405c8989148a 0xdf411c837b114a 0xe3a00ac3090052 0x9c416383eb06ae)))) (q (q (q (w 0x1df42a8895f0bae 0x7aa077c071027a 0x151c07741b78d2a 0x21c445b8def1102) (w 0x24b449081cd931a 0x3f5c3c382cf1bc6 0x2a2c138843f0dde 0x29a4107813d036e)) (q (w 0x117c2b9856314ee 0x2e44c489f3148a 0x7ae074877d01ba 0x192c37d84410f79) (w 0x1e1c3a387430bb2 0x29a45578b1b1252 0x12a43d6883f0f9e 0x240a150c77d04e2))) (q (q (w 0x26fc2208b531932 0x1df405c89890bb2 0x15843e38a76854f 0x1e1a168c44b1536) (w 0x24a415383758e8e 0xaa441f87cf155e 0x8e45c8877d05a2 0x262452c807d06fa)) (q (w 0xdd41c742a78172 0x20fc3e78aaf1252 0x2592154c77d0552 0xb46101820d17da) (w 0xdd645280b91312 0x22dc2bf842f0931 0xb3c0bc8745102e 0x4f4154826906ea))))))) (q (q (q (q (q (q (w 0x2a2c30c82a714d2 0x7ac52c807d0542 0x262400a88c318fe 0x22945c8877d0172) (w 0xc0c1be8239078a 0x374014837b1812 0x5618489f301ae 0xc84277872104b1)) (q (w 0x3a3a12ccecb09a6 0x8144b289bf196e 0x3e72153c203041a 0x29a44df81a51afa) (w 0x4ac09e81351b96 0xa8454582a704b2 0x18dc31a862f19be 0x150c52c9025081e))) (q (q (w 0x274461853503d6 0x229405c89890706 0xdf411c83d1078a 0xa41bd8c090606) (w 0xc244f980d701ba 0x4f453441a5802a 0xe41538045059e 0x291c4988c7f194a)) (q (w 0x1df405c8989034a 0x30241e288a506fa 0x35c06e802906f6 0x69600a830913e6) (w 0x21c445b888101dd 0x24b44908101131a 0x2a0c52383971bc6 0x29a4205813d013a)))) (q (q (q (w 0x11410785290a6a 0x15cc5788a770a86 0x69403e806914b2 0x1df405c8989148a) (w 0xc0c4528b9106fa 0x374014837b1812 0x5418489f301ae 0x2abc225838e802b)) (q (w 0xa640b87471806 0x83c3be81ff1bc6 0x29dc2238c0280d3 0x2694034813501df) (w 0x29dc00f80ff024a 0x1a605c89890a8a 0x151453b80ef003d 0x3be05c8989026a))) (q (q (w 0x2a2c13484530931 0x8e412d82a10552 0xdec1c0876706ba 0x1f42a28a77003e) (w 0xb3a0d2c0b91312 0x22941078cfb0052 0x296403e80ef034a 0x29dc00f80690ac6)) (q (w 0x26244f985450ac2 0x35c3be80dd0172 0x36346014029802a 0x291c557838f04d2) (w 0xb3c54588170e8e 0x1df403e87ad19f6 0x4040e64069827a 0x378c188892d1242))))) (q (q (q (q (w 0xb1c08d8787059e 0x291413886ef1fae 0x1a452c813d0efa 0x662077ca77041e) (w 0xd3c3ab838f053e 0x23a445b8c7f12be 0x3fc08088711042 0x24b4491892100e2)) (q (w 0x291c1cb82cf1bc6 0x3bc54581b71506 0x29dc107806914b2 0x1df406e89f3148a) (w 0x3be05c8989027a 0xf40148a690ae6 0x69606b8015000e 0x4f43be82d1059d))) (q (q (w 0x6de05c898900fa 0x1eb45458b53137d 0x15220e6c0b91312 0x154413485cf1586) (w 0x2abc45b838f0afe 0x18640e68f99102e 0x6dc3a38745148e 0x296403e87ad1516)) (q (w 0x3744f980ef034a 0x5401e80070efa 0x35c0148a69027a 0x2da077c0b91312) (w 0x32ac1f8842505ee 0x16fc113854303ae 0xdec1ae87690702 0x1a9c08240b7824a)))) (q (q (q (w 0x9c46418a471516 0x1dc1548ecb059e 0x88c034896514b2 0x2dc53b80cf0406) (w 0x269409283810472 0x29a409e80ef114a 0x27cc00a80070052 0x1df406e80b91312)) (q (w 0x1a4465c401581ae 0x9c408d40298c32 0xb3c43d881680d3 0xd0c1fb40b782f2) (w 0x32f467840cf879e 0x6966868a9c81df 0x245439186fb1889 0x207430f8269085e))) (q (q (w 0x3b2c41584d31782 0x259464182130fc2 0x2a2c03e813d1062 0x140405c89890f5a) (w 0x22dc20041b79536 0x206440b841311d2 0x82c2eb8cfb09a6 0x2a6c28081b7137e)) (q (w 0x1b7c0d28a8317ee 0x296403e87ad1516 0x4f43c189f3152a 0x15d453b80b91312) (w 0x15e406b8015153a 0x2a7462f8015153a 0x2dec74740d7802a 0x15e421641a59816)))))) (q (q (q (q (q (w 0x17c41f641b78a86 0x7ae1ac82d6839b 0x2a1c03c82131a1d 0x71c18041ff92c2) (w 0x6dc379832107aa 0x3ebc76589a104ca 0x9044c18bfb1066 0x7c401f818300fa)) (q (w 0x27bc16d8a7f0406 0xd3c3b4835b06c2 0x2fdc67a8d0d1632 0x199c3da84e9179e) (w 0x5a42a285fb0f12 0x302c4cf42598256 0x1c2c01f83f31306 0xd6c1b088371e06))) (q (q (w 0x13d44f58a87069e 0x9663c4812b04b2 0x9045de83b51bd9 0x3c0c03e83f30eee) (w 0xb6c38a89eb068a 0xc6c32b834f06c2 0xe641ca803f04d2 0x1e242748259153e)) (q (w 0x4242818e7284b3 0x302c0bd846d045e 0x3fa410183f31736 0x205c44d83d7068a) (w 0x305c16d871516ce 0x1e2433382690636 0xd8421b81690bf6 0x190c27a835b007e)))) (q (q (q (w 0x332c7f4895a84cb 0x3a8c67d42a19822 0xa840ff89ef196e 0x301430b88171b1e) (w 0x9941cc812b1a2a 0x10dc27a835b06c2 0x1bec2e782590c86 0x1e2433387b509d2)) (q (w 0xb647c183e083ff 0x36f41898bad05a6 0x9661c984f51e1a 0x2ec028852301c1) (w 0x15645fd81631f5e 0xb4c18d821b0732 0x376c38a83f91f06 0x1eec3dc8cb709d2))) (q (q (w 0x9643b1836306c2 0x11ac6568c3c8177 0x72444f8543081e 0x5e4419822f103a) (w 0xe64095855903e2 0x13a438a8f290636 0x1d8c3b487bb0f72 0x190c2fd845f02d2)) (q (w 0x3ed44ab42598406 0x305c3e789e514ca 0x173c40b881d0ab2 0x9a409587bd02f2) (w 0x9641c9839509ea 0x2ec5cd82f10406 0x117c0b486430a7e 0x321415540bb8bf6))))) (q (q (q (q (w 0xaac4f7425993d6 0xfcc30483210a02 0x33d40db8c0b0b3e 0x3ebc07982591a12) (w 0x199c1178bfb02c6 0x1e242e781f10ab2 0x17ec3dc87bd0ec2 0x1e2212cc2f10406)) (q (w 0x239412c84f50cae 0x5e440e88210f9e 0xe54134805d0256 0x2e6c05d81690726) (w 0x1c8a12cc2f10406 0x27a44f985010da6 0x1f14541426593de 0x9946ca8a7f0543))) (q (q (w 0x1f3c48a83f30642 0x5e4117881d1816 0xe641eb812b03e2 0x343432a86570932) (w 0x2e6c2fd816919ea 0x199c37d82f10406 0xf6411742658f12 0x1f141cc8a8b03e2)) (q (w 0x2a1c38a8f290636 0x1eec3dc84e904ca 0x9643b1876706c2 0xfc2fd816905e2) (w 0xf5c37a42598176 0x31747434265991a 0x17ac80342a7807e 0x48c08b88c48553)))) (q (q (q (w 0xab43d989728557 0x208442387e716da 0xb4627f8608858f 0x2d9a16bc84b1d05) (w 0x1acc5b78bf7191e 0xbc61b38c1d07ea 0x4f43ea88170fc1 0xd0e2b28a488627)) (q (w 0x3cc21bac7291be5 0x2f8c3dc8da30f32 0xe1635281930e7a 0x219440f8dbf0685) (w 0x302c4cb81090422 0x2184021438b86a2 0xb5c4d8439d8422 0x1d9c1ce89971866))) (q (q (w 0xdd44aa89c316ba 0xfdc1a58345106e 0x1c2c4f1835106ce 0x9c41c2870b0716) (w 0x1a946c88a4f0f02 0x278c1788a11149a 0xdd63858ee685af 0x3b4701852f149d)) (q (w 0x1ee41fb875f076a 0xd2c1ba835100e2 0x218c13887fa870b 0x3b47018667149e) (w 0xfdc3af83b51d22 0x90430e83510f72 0x3b61a58375070a 0x26c452487f701b1)))))))) (q (q (q (q (q (q (q (w 0x25521bace830fc2 0xfda076c37501da 0x8c52783759706 0x380c3d98e0b076a) (w 0x206440b8b0f1636 0x9043ba835101da 0x3143f98d048047 0x1f9452489b10fee)) (q (w 0x2194095813d026a 0xefc2d582111306 0xb5c01189970212 0xbc4508835113c6) (w 0xa9c2bc8e870afa 0xd0a011ce870d66 0x8c062ca590306 0x1e1456940238af2))) (q (q (w 0x15e47ba802301db 0xa9e2bc8f748047 0xb5e4f182411f4d 0x22dc705885d141d) (w 0x10f41918b0f11d2 0x2a947658819102e 0x25544e1813716da 0x80c10b82231362)) (q (w 0x185c3bf8775144a 0x207c0cc42f18482 0xb5c431886511da 0x90475482f1132e) (w 0x1e2452686670c2e 0x292c5248a4f1996 0x80c2ba856517ee 0x1dd435989e3144a)))) (q (q (q (w 0x15e4062857d0046 0x26220ccc57d15a2 0x9c46bd42d78306 0x58c08c8c7e85e3) (w 0xd6c54f8c8917f6 0x1b6425388148647 0x182445a84851a52 0x16ac06a8101176a)) (q (w 0x28941018997045e 0x26c42eb877314a2 0x88c4aa43859496 0x236447383850fc2) (w 0x37bc178843d102e 0xc8c50882710dde 0x2fdc52789b10bae 0x278c3c4866714b2))) (q (q (w 0x15d45258ccb149a 0x80c5688c110d66 0x15f401185790a8a 0xc4a178c199007e) (w 0x2a7c18f8a1104d2 0x1c2c2e781f103e6 0xfcc1e78b871932 0x292c17881d910f2)) (q (w 0x1acc39689e30aea 0xfc56885790f12 0x8e2be80230332 0x8c0ccc5790685) (w 0x2992178ce870047 0x29ca189c1830ac6 0xee46c943438ae6 0xc4c6018342870b))))) (q (q (q (q (w 0xc4e1788a9914aa 0x2af41c7830d1dd9 0x2a6a1a1c3510efa 0xeca1c5c1830f86) (w 0xe021d1c2db16ba 0xf4c2c78ae3195e 0x175c09b80b687a7 0x6ee0dd83b287d7)) (q (w 0x7de0fd84eb03ed 0x1be21d9cff11e19 0x42436743ed8986 0x1dec3bc8a5e87e3) (w 0x110e1a28fd88857 0x111e02980510731 0xfa0abc1570929 0xd2c3ca445583f2))) (q (q (w 0x27044e182ce88b7 0xfa240c97713c6 0x3f747b481c1055e 0x265c09b84810692) (w 0x8ac113822d12ee 0x11c52c876d0406 0x3ad2157c5170ef6 0x3bac1a583f70216)) (q (w 0x2aec4ea854f12aa 0x208445b85b310ba 0x270467b892d1242 0x25dc73a813713c6) (w 0x184c2bb803f0b9e 0x294452782af18ba 0x1dec0238a590eda 0x16ec28b84a51492)))) (q (q (q (w 0x2f1436742af9362 0x1b444a387611246 0x247c39d87b91b9e 0x1c0c5c189e3149a) (w 0x317401f8e752002 0x145c2498a490ef6 0x199c03744818b76 0x1db44f189c3059e)) (q (w 0x12164bb804714b2 0x2ad423a82871a45 0x4dc24283490d3a 0x80c115822d12ee) (w 0x1dec4d882af0902 0x87c6ce44759492 0x16ec28b84750903 0x145c24082ae88eb))) (q (q (w 0xabe18985730b76 0x1e6c14686eb05b5 0x2e0c3dc90190e76 0x17a428b8bfb0e06) (w 0x16ec28b86130aee 0xabc189857308ea 0x4dc55a8484895b 0x8b44bb89b117f6)) (q (w 0x12b4101822b043e 0x1dec1898475055e 0x3cc2115c5731492 0xc4c1158dcd1ace) (w 0x1ba115c5610ae6 0x1f0c52c42af9632 0x1116222803e88eb 0x2bbc11b858d0765)))))) (q (q (q (q (q (w 0x150c6388196890b 0x7543b0859b0762 0xc4c242847483ab 0x521d8c22b1496) (w 0x262200aca690092 0x2e0c69240498172 0x55a23ac3f31606 0x1be40708faf0116)) (q (w 0x1cf439d86a70b2a 0x7c40bf822f0a3e 0xf4462e81f9153e 0xa2c1e28837079e) (w 0xe4c5c3831b0632 0x11d41c9408b86b6 0xc4c0458c8902af 0xfc1ad83b10456))) (q (q (w 0x22e189803f0d92 0x296a0fcc1830595 0x12bc6dd428b8306 0x3a24257801c8597) (w 0x3b244a8401d8ad6 0xc6613086930c32 0xec62b281831425 0x299223ac10b1c11)) (q (w 0x15f44c444858aca 0x130e60d824a895b 0x287c2ba87c51429 0x136c1d88a2289b7) (w 0x136e36a86228763 0x3e9a273c2271011 0x7c465944eb8fce 0x2c6432b8e070f7a)))) (q (q (q (w 0x1e246448cf50726 0x151427ec35b153e 0x27bc539801f02d2 0x80c40d452399aa) (w 0xe4c3c482691632 0xfc1898c250a77 0x29fc1d885750a46 0x33546868ebd13de)) (q (w 0x1ee40ff87ba8a47 0x1d8c34f8a5519aa 0xec42ba8a730a46 0x345a242c4851d7a) (w 0x2b643c445239712 0xfa29fc3950732 0x82c67d4547803e 0xa822a4ca59137e))) (q (q (w 0x12142b28a5d0306 0x1f1424242a19a1a 0xd4c0258f088ad3 0x227c1b88b5116f2) (w 0x206440e8b0f0f9e 0x1f43bb824102ee 0x29a467a82648b1b 0x163408489a484cb)) (q (w 0x96458c812b0446 0x60c6808a950a7e 0x14042b4878904ca 0xd9c2b283b10c86) (w 0x343475e8485101e 0x296212cc2a10eee 0x29240c182658f8a 0x9662b2848504b2))))) (q (q (q (q (w 0x60c150c7c50959 0x12142b282591976 0x60c4f242598d3e 0x12142b4c565196a) (w 0x13f212ccebd04b2 0xfc0a7c35b029e 0x9661d8856504b2 0x3eea0a7c565029d)) (q (w 0xc8440c83f3161e 0x14ec7658179069e 0x14fc58c812b0406 0x29ac12086810f12) (w 0x25ec03e814f007e 0x1a7c52589e70afa 0x343475e83b1090a 0x296a0a7c2590aea))) (q (q (w 0x2fdc0a742598aca 0xec65958b68829f 0x405a242c2fd0df1 0x17447d944fd86be) (w 0xd4438382c68a77 0x13e408742c78eea 0x23c4036846f12a6 0x42c16388a3117e)) (q (w 0x9044c187cb0206 0x1e0c1c184050d0e 0x1dd409e807d06a2 0x14fe092887680db) (w 0x254c208826f021d 0x260c1c1840500da 0x42c08180ff06a2 0x23c445f87770f96)))) (q (q (q (w 0x1f41208687058e 0x842036c13d0f06 0x34f4633410f8fce 0xe3c772836e858f) (w 0x1e0c43788651abe 0x16363ba8351027a 0x51e0a384390a9d 0xe222cdc575127d)) (q (w 0xe0c202838d03d6 0x187e3878d648be7 0x18960c1856714b5 0x1f9c3838cf11f81) (w 0xd441c1840510e2 0xef47e2462f8482 0xdb431ac383080a 0x19563e289888c6f))) (q (q (w 0x1a7e5f784971aed 0x2612351c2d506ca 0x166c05f86b98f8a 0x1af62be81831312) (w 0x166c35e86990d71 0x330c2be81831312 0x65e0cb81d68b37 0xfa179c2f31be5)) (q (w 0x8e45a146b99b96 0x47e08f803e8d7b 0x26ea363c13d1439 0x1b265398a65154a) (w 0x2792367c00b0815 0x3c44246df803e 0x1bd636f8a5a8de7 0x2cd2379c0110de5))))))) (q (q (q (q (q (q (w 0x1d647ae471d8e1e 0x3b2a391c38d0be6 0x2564603832b1dd2 0x1e2468c89e70cce) (w 0xdec11c835d1d7a 0x29cc1e881250a7e 0x166c09e803f17ee 0x3b2a392c579029e)) (q (w 0x177a3aec32b041a 0x2f0442e84010862 0x22dc20984110e46 0x205c26988e9155e) (w 0xc9419487211032 0x2fb41018ecb02f2 0x29cc5378383080a 0x1f40a7813d0f06))) (q (q (w 0x2fdc41889b50b36 0x29cc3ae8959007e 0x1c944cd813d17ee 0x279c03e814f0cce) (w 0x1dcc2cd85791496 0x60c06b869314d6 0x2b0a192c03f0d42 0x10042e787bd0cae)) (q (w 0x206440b88e9116e 0x4f43c1803f1f32 0x177e2cd807d029e 0x22dc20085cf1585) (w 0x206440b826911d2 0xcac5ce820d1056 0x177c4da883112b2 0x29ac03e83250486)))) (q (q (q (w 0x199c350869313ce 0xfc5fb8a7314de 0x53c2cd813d0f06 0x1c944cd85791496) (w 0xc9647589388487 0x90e12c82430f11 0x90a12cc42f1889 0x343400f42438aea)) (q (w 0x2e7c01f82430b36 0x29943e28a68803f 0x7e75e801e8bbf 0x83c1098bed1289) (w 0x191c56147238406 0x173c2e884131a9e 0x1f143048a8d14fe 0x2084557889f11ca))) (q (q (w 0x3bd42698817103a 0x101403c85031b1e 0x53c09e8bf70706 0x60c06b86930cce) (w 0x90c2cd801f0f12 0x29c2269c03f1d7a 0x1d4c3ab84f908c2 0x239455d85510c12)) (q (w 0x20842eb8439116e 0x1b2477a8819102e 0x1f467d87731376 0x2a344f78a7f10fa) (w 0x134c3e285450bf6 0x1e0c5fb8383080a 0x1a4c333814f027a 0x7c3c4818301ae))))) (q (q (q (q (w 0xfc75e82430b36 0x16ac3e289a08873 0x35c5fb87230872 0x90c2cd801f0306) (w 0x2d1200fc03f1d7a 0x80c177843918d2 0xdec3b483f507e6 0x7c1e881250a7e)) (q (w 0x7e01f8ebd0f12 0xb2221cc50712c1 0x11862ea84311556 0x1522092c125007d) (w 0x3c36744d3826a 0x3162bc80c48a0f 0x90c3e2801f05e1 0x90c00f80c48487))) (q (q (w 0x1ebc2c986f2803f 0x662062c7930ade 0x83c29142438306 0x1f452d90111332) (w 0x3e144f285bd0b92 0x90c0a783511d7a 0x7c1b3818314ba 0x90e686859b02d2)) (q (w 0x18640038f270525 0x2eec43086048a7f 0x1f429145bd80e6 0x90e2b282428a47) (w 0xe3a2dec10b0b79 0x2c3c5578d1702d6 0xd445de8841107e 0x3c4c68b416b80fa)))) (q (q (q (w 0x16dc2e286f28ba3 0x1742302cf850bab 0xe3a323c10b00e2 0xd4443887e70c6e) (w 0x1e417846378eea 0xe943d387c50142 0x143e688250fde 0x4d40978139002e)) (q (w 0x5ec0ba8b29036a 0x1f9c40f87e51276 0x8441df85ab10ca 0xd441c184050eea) (w 0x83c00f8109029e 0x1f1452a40058b36 0x4be03e85d0802f 0x4bc40d81030c69))) (q (q (w 0x4e61a881350416 0x206409c8b0f076d 0x4d4105864719f6 0x2fdc532413986a2) (w 0x296c1218a690f8a 0x1a7a1d2c5650aea 0xb541b28bf909ca 0xd9c12180070632)) (q (w 0x1a4c14e800d003e 0x18641d285450af2 0x364a1b2c14f0706 0x652272c17510c2) (w 0x28cc29687d703c2 0x209c3e5823f009a 0x10144268851163a 0x9ac6af88b70706)))))) (q (q (q (q (q (w 0x4f43c18aaf071e 0x3c4c108404d86a2 0x1f1415341958212 0x174610284e4854f) (w 0x1e9c31a816b1035 0x1f4c21888a90b0e 0x1d443ab826f0aa6 0x100428e86230822)) (q (w 0x18dc45f88f11276 0x4bc32382410206 0xd441c184050da6 0x1a343ba813d0f06) (w 0xc6400686a284df 0x342451c853f0526 0x29ac30c86930527 0x29bc75e89e704de))) (q (q (w 0xe0c3e282a70aea 0x166c0a7801f06ce 0xe942a285790486 0x86c06542a78e2e) (w 0x207c5f485491906 0x21b443782f30f9e 0x1c5c6838f0632 0xa74134805d00b2)) (q (w 0xd9c1c1829b06ca 0x4f43c1801f06a2 0x29642cd8717029e 0x18641d285450af2) (w 0xa9c5ed8d090d26 0x3af44f940cb8486 0x32e12182a70196 0x104444e88e90c4d)))) (q (q (q (w 0x1f4c4548d4f0daa 0x2abc45b8cf10a76 0x14043c18383080a 0x152214ec67f08c2) (w 0xedc19083b51a26 0x205c41f885f1b2a 0x260c08189a5053a 0x1f409786470482)) (q (w 0x2a0c3bb8ebd13e6 0x2f6c52c8a950196 0x90c00f8351054e 0x166c1d2813d0af2) (w 0x2fdc54d40cb829e 0x27ba14ec2430196 0xa9e06586990d42 0x8443ba87b30099))) (q (q (w 0x2c7442642f386a2 0xe0c20287b31b26 0x1c3c3de431986a2 0x26ec0368dd70bee) (w 0x15d4539806d8272 0x29fc03e81951342 0x1a6434982a7151a 0x53c09e801f06a2)) (q (w 0x166c1d2829d0196 0x2684546806c854f 0x7c75e89ef000a 0xa741d2859b029e) (w 0x186414940058196 0xd9c1c1800514fe 0x32c2a285790486 0x3af40a7801f054e))))) (q (q (q (q (w 0x1615380bf074a 0x32c0028bf717b1 0x3bda002c0cb05e2 0x1eba00fc94b1736) (w 0x242c380406d9236 0x17e408085c10996 0x86c2aa8aa3131e 0xfe43cc82030446)) (q (w 0x10dc2e789df0f72 0x27ac38b802313ca 0x279c00f86fb000a 0x153c45d889f0aea) (w 0x379421b8d1504ea 0x8c333856513ca 0x1a944f486170e2e 0x173c396800513d6))) (q (q (w 0x15c40ff8c92803f 0x15d44f3856513ca 0x27ac2e7801f13ba 0x27a438b8023000a) (w 0x1d8c2b8401f8d4a 0x2fe3de87b90b9e 0x23ec01f810f131d 0x272c1a7835b1816)) (q (w 0x2fc37d84f50e16 0x27ac30b87170046 0x30444f980050766 0x32e1e8803e817f) (w 0x362087c545173d 0x2a9c2a789a90b9e 0x3240668b5a829f 0x3264385831f0f72)))) (q (q (q (w 0x9a468183d51816 0xd2c09e8351071e 0x7fe5f6803e819b 0x363c4a58223019a) (w 0x53c45f88711042 0x144f584370efe 0x279409e87170046 0x7c6a340cd93ce)) (q (w 0x7e09e87890e5a 0x175c517858d13e5 0x35042aa881f0b9e 0x83c00f803f0212) (w 0x27b44f380cd131e 0x8c00289eb086e 0x15d44f2813d0e2e 0x27a433680be803f))) (q (q (w 0x27ac00f89dd1996 0x279438b8023000a 0x1c3200fc10f1d4a 0x125c7be40bf8a26) (w 0x7c2b489ee819b 0xde200fc57513ce 0x33fa087c25b079e 0x16dc066414f8cd2)) (q (w 0x8dc08a806c819b 0x1f0c4f789f30f26 0x1b600f89f10f8e 0x1b44f287c31129) (w 0x3392036c01f13e2 0xfa121c2230696 0x3eb42c142938d9a 0x1cc0858176853b))))))))) (q (q (q (q (q (q (q (q (w 0x27943e0889480e7 0xd963be8c94854f 0x7c4f88561054d 0x25a153c06d13ce) (w 0x1e3a1bcc77b026e 0x22b44f58613086e 0x3c542f48d83031e 0x24ac5b083791352)) (q (w 0x1dec15389ef0f0e 0x15844f288950eda 0x252c00f89f113ce 0x1b4570896d1736) (w 0x27043828f5886f3 0x1ee44568c26874b 0x264015802f1ace 0x165407380e3009e))) (q (q (w 0x1c0c6bf84770d22 0x8b4290818315c2 0xe944f183790696 0x15844f282a713de) (w 0x7c4f8806d13ce 0x26a42e787dc805f 0x359c456821d0c26 0x22dc01789eb086e)) (q (w 0xde44908521045a 0x22543b683a50f0e 0x2b844f2896d0ef6 0x279c00f89f10ac2) (w 0x278c15389ef00da 0x1df409a8096803f 0x876372873e805f 0x1b44f38573003d)))) (q (q (q (w 0x1b62fa8c98803f 0x2aea153c35f007d 0x93401f435f8256 0xde61be803e849b) (w 0xfa1bdc37b007d 0xf3c01f437d878a 0xdfe1bf803e874b 0x4a21c0c381007d)) (q (w 0x48401f412986ce 0x46608c803e8243 0xfa093c127007d 0xd6c01f425384a6) (w 0xf161b383e086b7 0xfa1aec35d007d 0x96c01f425584aa 0x97e12f803e84b7))) (q (q (w 0x99a130c36704c1 0xddc01f426786ce 0xebe1b383ae86ef 0xfa1e7ca9f007d) (w 0xf2c01f43d19722 0xf86623803e8797 0x323a23bcc4d007d 0x331c01f451d86ce)) (q (w 0x14fe5b9803e8a77 0xfa260c4c1007d 0x302401f45699a6a 0x166e571803e8b1b) (w 0xfa313c8a5007d 0x322401f46359062 0x191e1b38d688c6f 0xfa334ce67007d))))) (q (q (q (q (w 0x123c01f46939d5a 0x1a6674d803e891f 0xfa34fce77007d 0x308401f44238846) (w 0x3de1b380f68d43 0xfa351c801007d 0xd9c17146c99882 0x1b361b38f1685c7)) (q (w 0xfa367caff007d 0xd9c6d643dd87ba 0x1c165db803e8dab 0x3f92386cdd9007d) (w 0x27401f470f86ce 0x2e605c803e813b 0x223a391c859007d 0x59401f472586ce))) (q (q (w 0x126024803e82cb 0xfa00ac015007d 0x13f401f40cf819e 0xc26184803e89fb) (w 0xfa05dc3670175 0x35c01f43238646 0xa6014803e81af 0xfa1b3c3d3007d)) (q (w 0x1bd401f43d38dbe 0xfe087803e8dbf 0x30d2087c23906fd 0x1e402146f598ea) (w 0x1d463e28a5a8087 0x3c1c61d80c50f75 0x15d43a8475d8f26 0x3d523ceca690f1f)))) (q (q (q (w 0x1d0c32547bf8216 0x403c41f836f1636 0xc841da83d917d2 0x19d40b483f907ea) (w 0x403a3a1c00514be 0x5ec19086c716ca 0x1f3c40f8be902f2 0x1f40b4886d10de)) (q (w 0x403c0de89568f97 0x17644d982170436 0x1e243558a490f96 0x9c41a8878102d2) (w 0x6f6101800514be 0x17644d98c6b0ea1 0xc845f4883f155e 0xd44108899907f2))) (q (q (w 0x1ee437d87428ea3 0x1d4453487438f26 0x6f43c486ab1492 0x297c13883510f02) (w 0x1d4614d8ce7000a 0x339c3a88ccb14c9 0x332c52e47518536 0x26cc7b9900f1a2e)) (q (w 0x12a441f8aaf0bb2 0x1e040b48a6505e2 0x1452f827106a2 0x6f43a147518ea2) (w 0x1e242bc81990d76 0x9c414d83510f02 0x1d4438b800514be 0x39aa0ccc7510f3a)))))) (q (q (q (q (q (w 0x218c3e78be9037a 0x1452f82710332 0x27920decccb14ca 0x6f652e81bd1a3e) (w 0x1d0e3cd835d0ed5 0x24ca1f7c3ef063d 0x408a3a8c5930972 0x8a449b42e585ca)) (q (w 0x1e642f587b68453 0x5142eb8de48f3b 0x1f2e1ee85468f6f 0x248458d8e8b1e89) (w 0x1fbe58881748fb3 0x107437186a70c71 0x1fce19c83f2883b 0x1fde16d8c4f07e5))) (q (q (w 0x9ea3fdc0f508e1 0x9ee3be830f0622 0x3a22187cb030765 0x1dbc3118af90596) (w 0x148a165c6170cd6 0x2534605834f201e 0x27944bc870b09ea 0x7c440d83229003)) (q (w 0xe4c1ca82690256 0x20043dc87bd0ec6 0x141f983f90406 0x27943c4872d14ba) (w 0xc8e4bc8ccb0d66 0x6640b585bd0a5d 0x1e0436f827106a2 0x27942ba83231426)))) (q (q (q (w 0x332c52f8a5d0d66 0x3d453380050046 0x8e53287fb12f2 0x299a0b5c21f0d91) (w 0xefc51143238306 0x12e42e646c99326 0x1b7e0c38a748973 0x3902400c7c30225)) (q (w 0x20262e68f6b0dc2 0x15ec2e582e3204d 0x1172407c3490d4e 0x112240ac4931fea) (w 0x141c323840b0a1a 0x1126353841f0a6a 0x2622323c7c31445 0x1b1c50948238f86))) (q (q (w 0x1db407d48258722 0x266c4ac89e71eb6 0x1f0c06b40fb94ee 0xfac1a689be81af) (w 0x31e44b280dd00ee 0x3d400f87c31312 0x1f0c4b240dd8856 0x15ec06e88230426)) (q (w 0x147c28a850d0ac6 0x11cc71f856303f2 0xfae819898881bb 0x20262e485b71011) (w 0x1932413c645102d 0x164c2f7822f0392 0xd245818c9907f2 0x39ec28f85730af6))))) (q (q (q (q (w 0x143463c841f01ba 0x158c0fc87c30a2a 0x14d4299850681bb 0x19342dc899a9063) (w 0x15ec4bd80ff0212 0x1d041da8b029097 0x213c4da8209026e 0x1a4c4258c990b9e)) (q (w 0x25ec23e841f1cf6 0x147c4ac87ed0af6 0x20c406e856314b6 0x11f62b985150a1a) (w 0x27c0cf82091369 0x1dc53b876d01f6 0x27e7ad895913ce 0x28544cd813d1e75))) (q (q (w 0x212c326808b0b72 0x24b4410809f01fe 0x117c71f8a6d19ee 0x1dec3f684730e2e) (w 0xa2c53b876d14b6 0x25644f380770ac6 0x20c406e897b0a3e 0x15ec2b985150a1a)) (q (w 0x4f427240dd88fa 0x173c612874081f7 0x3ec50a87bb1cf2 0x26d2239c2db0e96) (w 0x83410289591c4e 0x25ec1df84730406 0x1b5c2b18a5b0af6 0x1cf438582db0e96)))) (q (q (q (w 0x107c73d86a70692 0x209c1b244738ae6 0x16741018ebf0b9e 0x26d441283f7142a) (w 0x67c6058bab0346 0x212c239899b0b72 0x29b438582db0e96 0x1e641a486d70e7a)) (q (w 0x15ec4bd80dd0d4e 0xa2c53b876d14b6 0x107c73d85730ac6 0x1a9c1a485e08347) (w 0x1c240c985e088e7 0x2e62413c6a708fb 0x1b8c6cf48598692 0x1a9c0d184730fda))) (q (q (w 0x9520d1c57301ba 0x2cc420e8ffd0892 0x1a9c0d187650a66 0x141c74f847e8347) (w 0x14d42998725083a 0x1a9c20f87610eca 0x3262239c1a301ba 0xb423f850789c6)) (q (w 0x1a9c20f86e504c2 0x11fa392c1a301ba 0x1a9c20f802d1cb2 0x9841a2873e8ecb) (w 0x37435387250eca 0x13ac49647258346 0x29b42e38cf71336 0x37420f8ff50daa))))))) (q (q (q (q (q (q (w 0x158c1458a770eda 0x15cc4bd81a313ce 0xd1410e44eb8af6 0x16e4326812304c2) (w 0x24b43f38fa71336 0x3743538a6d19ee 0x25ec0d189e70eda 0xa2c53b84730af6)) (q (w 0x8e427587ed0ac6 0x98210ec7250ae6 0x1fb410e8d8b030a 0x68c11c872509d6) (w 0x32620c2c4730ae6 0x16c750421d8b9e 0x1941a580e508fe 0x4dc6f181770406))) (q (q (w 0x29dc3b68a5b0ef6 0xd344da44eb8516 0x296c3bd809f09d6 0x33dc49688211eb6) (w 0x29dc3b689e714da 0x11cc06e884b0516 0x1a9c20f8b310ebe 0x25ec0d181851f26)) (q (w 0x27e2b985630af6 0x11fc02980510735 0x27c1ed87ec88e7 0x6147688b310ebe) (w 0x1fb204fc5730d4e 0x6163af8799083a 0x22a0d0c05f0341 0x27c1edc71708be)))) (q (q (q (w 0x46c6608dee89d7 0x3d6c67b82711242 0x1b5609e89e714da 0x20c420482a70ed5) (w 0x3fd43cb8e3f0846 0x209c0c286d50c32 0x25ec35384eb142a 0x29dc3b68a5b0af6)) (q (w 0x68c2b985630516 0x96c320409f813e 0x49454741a38dca 0x26244538a8a8847) (w 0x7c3e180d7020a 0x27c353857b0306 0x1cdc274880881af 0x1b844598e4915b6))) (q (q (w 0x4162b986a7083e 0x35e2b180d701e9 0x310a275c56301e9 0x1b1c59b46d58e12) (w 0x3fc1da8bfc8d8f 0xb6c54783a30e96 0x1c2c2c985990416 0x1f0c3dc87bb1312)) (q (w 0xd3436387670306 0x1d7c04f80d71cf6 0x3b4436a8f6b083e 0xe8e2bd856309d6) (w 0xd341d187c3137d 0x60c76886d51ed6 0x367a1d1c09f09d6 0x37435383a30c5a))))) (q (q (q (q (w 0x14cc22443a381ae 0x14ce2c98c988893 0x5d43c386010c89 0x2194587881f1246) (w 0x193407f8af910be 0x17845458c790a66 0x4f43e183490dae 0x39ec3be809f01ba)) (q (w 0x8e42758183083e 0x2cc412a84490ee2 0x107406b8ffd0d4e 0x13ac0c188230746) (w 0x31e206bc09f0af6 0x21642f087c30a66 0x107c73d809f0d4e 0x1b846cf43a38692))) (q (q (w 0xe8e06e86a70746 0x14cc3dc87091ed5 0x2cc432086e50ebe 0x1666353841f1da2) (w 0x205429985070015 0x984003802d08fe 0x3742b186a7083e 0x1cfa1d1c3a30b32)) (q (w 0xe8c372850785de 0xe8e2cc80dd0d4e 0x180650981830c8d 0x191a1d1c3a307b5) (w 0x35c1d180dd020a 0x158c30043a3813e 0x27a06bc0d7013e 0xd3463c409f8f86)))) (q (q (q (w 0x374082809f1b06 0x16740d38afa813f 0x3d7a082c7990bde 0x27c20e8f6301e6) (w 0x1c24166409f81ae 0x11fc00582cd9676 0xac7c98ed11662 0x41404f8007006e)) (q (w 0x3742b186a7083e 0x190204fc53d0746 0x1a9c20f86e50a0e 0x27e04f810581ba) (w 0x11fa0d0c1a108e5 0x9fc043831f00b6 0xb6c130870b066a 0x6843b383611662))) (q (q (w 0x41406e86a7083e 0x409c130431f81ae 0xc7c65980d7020a 0xf6e2bd8563013e) (w 0x2cc2166c2cd08b9 0xc7c65983db1ec6 0x27c2b186a70af6 0xb3423f409f81ae)) (q (w 0x1c01b802b1662 0x158c353841f013e 0x1864261409f81ba 0x35c3538105013e) (w 0x2cec417409f8a7a 0x2fcc003802d08fe 0x10743b088310892 0x27c547864d1662)))))) (q (q (q (q (q (w 0x3742b186a7083e 0x117c06b808b0746 0x107c0d0409f8e2e 0x35e3538b310ece) (w 0x37ba06ec0870d25 0x4163f08817043a 0x384072822305fd 0xd2c041847f00b6)) (q (w 0x27c4138810512c6 0x29d422f8ad301ba 0x68c2b18a670ae6 0x2a24353841f0c82) (w 0x15e451080071f26 0x1732041c0d7013e 0x4640658a8f0a66 0x1a8c52140d789fa))) (q (q (w 0x68c2b9808301ae 0x27c768841f0f3e 0x20e3538b310af2 0x20c32087271885) (w 0x20e20f86a71662 0x24da06bc5b90845 0x35c64c8ec3045e 0x1a9c0d185730af6)) (q (w 0x1d3428a851f083e 0xfca06bc579013e 0x1d443de40dd86ee 0x1cd439380dd0c9a) (w 0x143441880d70c72 0x1a9c2bc809f0a2a 0x1cf206bc083083e 0x95435384f50326)))) (q (q (q (w 0x35c1ee835b0106 0x1a9c0d1821c81af 0xbfc07040dd883e 0x1cfc2f0845d00b6) (w 0x1941a5847f1022 0x4f43f0817912c6 0x3634544410594ce 0x205c6f7826904e2)) (q (w 0x1a9c0d8820f020a 0x38fc62b410594ce 0x2a8c40b842f1bde 0x258c109807716da) (w 0x268c065813d1a06 0x2b4c12f80dd020a 0x2884041825513e2 0x158c533841f01ae))) (q (q (w 0x15e404f857314ea 0x374304410588be 0x2084472821309de 0x41428f896316da) (w 0x4f4041825513e2 0x158c53380d71442 0x2b4c2b9857914ea 0x268a041c45f013e)) (q (w 0x167c2d5864d024a 0x145428688310106 0x15e404f8a75020a 0x27c5338e170ae6) (w 0xc8a041c5630af2 0x35e2b18579013e 0x17843af87510f75 0x1b9417786390e7e))))) (q (q (q (q (w 0x15e404f8599083e 0x42407d40dd8d4e 0x2c8a082c20f077e 0x2e644f8834b1ee2) (w 0x83c1df810910b2 0x2a7453a89a30b9a 0x171c23e89328343 0x1a9c06e85330342)) (q (w 0x20c2b9845f15a6 0x8e42bc809f01ae 0x107441840d78b32 0x35c20f864d151e) (w 0x68672d8b4881bb 0xfe40e482e3093d 0x72c0d241a387e6 0x1941fb8963137a))) (q (q (w 0x80c109820b1346 0x207c07d8dbf02ee 0x4f407f836b10ca 0x207c2b68174834b) (w 0x6941b883b510ca 0x68c510813d06a2 0x112432680ff0eea 0x117c569857b1732)) (q (w 0x158c533857314ea 0x35c0d08a9d0472 0x20c2bc809f0d4e 0xd2412b841f1cf6) (w 0xbbc36683f28343 0x68604181a104c2 0x2fcc23f8b3b1931 0xb454780dd0a1a)))) (q (q (q (w 0x684003803704ba 0x35c2b186a7083e 0x1ca460583f28343 0x8520d1c7b90e16) (w 0x268c28f834b1dfe 0x82c1078963137a 0x29d422f8ad30426 0x35c2b98579013e)) (q (w 0xe6c385865a834b 0xefc07d8a210f72 0x3fc08b80f31346 0xac750847e81e7) (w 0x3cc0d1870f0252 0x1c9c3dc40f394ce 0x117c56981a501e6 0x38f454e8f930ac6))) (q (q (w 0x2a3c32087670ebe 0x107c35381a11662 0x15e4041857b01ae 0x3bfc76740f3813e) (w 0x15e440783930b96 0x2a3c3b38083013e 0x107c0d080d71662 0x4a607983490d4e)) (q (w 0xaf40ba82691e35 0x268c77f81231292 0x4f41a880fb077e 0x2b4c1a481291442) (w 0x3e4c185808308be 0x38f454e856314ce 0x2a3c07f8579013e 0x107c35381a11662)))))))) (q (q (q (q (q (w 0x694079829b01ae 0x35e3e28e168107 0x35c53a40f394ce 0x3ce2b180f28253) (w 0x299a0d0c0d71531 0x158c2b981a38252 0x29d20d2c0831532 0x3cf477741b18ae6)) (q (w 0x21742cb41438286 0x8762e388b08393 0xb364a6872f0c25 0x2be2050c7f10141) (w 0xc8a177c5ed1616 0x15840fc85750ac2 0x295c6778a6685ff 0xc8e37686f2863f))) (q (q (w 0x39421d1c13d0aa9 0xf7c6f443db886e 0x108e1f18abe883b 0x7c04480811485) (w 0x142c44584668893 0x27c4bb445d9152 0x27e3218f670cee 0x3c32233c699003d)) (q (w 0x11ce1ad80050b86 0x1c608580711645 0x8a23ec6b3003d 0x86c1fc447f8e2e) (w 0xf9c509449f996e 0x29743558a4887cf 0x38540bd852f00fa 0x6643c48865103e)))) (q (q (q (w 0x25e40028a5f201e 0xf4a0ccc78508e2 0x7c0cc85c30eba 0x341c4cc8a5b041e) (w 0xbfc3c2847112f2 0x1aac05d8a488333 0x11fc0028a5f08e6 0x1e14238897914b6)) (q (w 0x664509878905fe 0x11fc00287891bc2 0xdbc43080428177 0x25e41a881bd0eee) (w 0x403c1f3878508e2 0x127c5b289571332 0x15e4524878508e2 0x1ee418d831705b2))) (q (q (w 0xed40028f390f26 0x3c1c23f8a2f018a 0x347c06685f88333 0x66405d847f05fe) (w 0x2ee3c98f070f76 0x3c1c51785c30189 0x1fea05dc0bb08fe 0x30441b340c58ace)) (q (w 0x666161801e819b 0x166a0dec0cb0701 0x1ee20d9c5c30366 0x95400f42c38e46) (w 0xb665cb843884ab 0x1aea1e9c76306f5 0x16043fb825b049a 0x4a41ae80050f12))))) (q (q (w 0xe0435883d3018a 0x2a621f3c6a10e2e 0x1a841ae83e71d9a 0xd7476643e78afa) (w 0xf4c3fb44398d42 0x2e2239c6a106ba 0x96c06684c39002 0xf9c1c086b108e6)) (q (w 0x60c06243e78872 0x334c54444398172 0xa9415682710cce 0x368c06e8524854b) (w 0x1c2c5b48be30e7a 0x170c1d2894d0452 0xdf441b857707ce 0xdd87ce))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,2040039),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,1135024762164027444),(11,1080973870121099336),(14,59157217612756891678654317486921777161),(15,1376296),(16,419247151880939454853230208444748456411142),(17,14362214486),(19,126034243265919892595023877),(20,1085494519158644788),(23,299616552193082411114689667089),(31,125906028175412),(32,51177732271744540592822693277680771078),(33,10330505473189151449105),(34,120960709066900),(35,16980385975),(36,138546787024920),(38,4605261792128860688716603029852557289625714713),(43,122607224676495),(49,59848285179029953738506375),(52,36574064795469738422902806),(54,132505580961951),(55,132506722295991),(56,18135842833758628912242693),(57,10330505473188882989061),(63,178283314408939000453610389508),(65,16175112393),(69,824225259779063860),(75,2454463750953809491413888158318609),(78,125906027847732),(79,8892015257198864949272),(80,1783485376896278532),(81,3088743),(88,68009641239055924328562821),(91,2454463747326663160739470982168584),(92,138548733771828),(93,139104932773974),(94,1616858794599284840),(95,9335137998563494568081),(96,99135754568056224505602065),(97,72846340826363998915141768),(98,1253462),(101,12684861492),(102,139103522947124),(103,95118494408756),(104,113260906021007),(107,1116958685869645911),(108,132506050617501),(110,1085495063813980212),(111,515045321926098099812703469702),(118,16710696984),(119,103374594950229797806350343),(120,130869245464505973024653331),(121,1117003216560463969),(122,14362288214),(123,619038332069011620116506787893),(125,309511306171778702873188311060),(126,801725406134829203),(130,37782510923150869070585881),(134,1085494519158989007),(135,846774596413063205),(136,132506655170743),(137,1080987064260829280),(138,139104395911375),(140,10000425012),(141,36574064795469738422878230),(143,10268876852),(144,86321663090740),(146,10537312308),(147,10000310324),(148,1117015860944183383),(150,14647012049144898576388),(151,250085952787434856848308748308),(156,20771337619650504671431755893536186393),(159,983027758704023976658424029188),(160,14647106643980540108804),(161,1012719580152844824450391343129),(163,12617996332615961337863),(164,13208413748962578186278),(167,13134644792563942072388),(170,1607802660835196936),(171,1085470876571680902),(176,4503227309703474807797720865194118),(178,116009483796532),(181,132506251943988),(182,126457260597391),(184,2454463750953809491414437914116113),(193,2072663),(194,75868987542908982512918624),(195,1117024657372807265),(197,1022563257273840241868556894227),(199,16175128798),(201,16175186097),(202,37780887443024900887068680),(203,544759510679549845812714553484),(204,1044931881580167208),(205,1116994974048518160),(207,14698143901),(208,1117024657037074519),(209,1117015867252473969),(210,136354811420792),(212,139104395952301),(216,136352931709024),(217,16980222004),(219,75264044977215658114842756),(221,75564800543957035869511829),(222,90170490781748),(224,36573843357952170841579545),(226,2271899778577775274351287710793772),(228,56830176186680065640392165788546752537),(230,1117015317564457080),(232,12618036865012607639574),(234,41709335863394957172004026708449722508),(239,37480832969660160073408558),(243,99135754491495030974652441),(244,99135754586070623149301765),(245,262463237633895815541051154436),(246,9298244507667832733726),(247,1080990367828746281),(250,138554573168781),(251,932333094467485846),(252,16980295801),(255,10738606132),(264,11363757328498918924313),(266,5030552625516973389041000359534712),(270,7564011834922329342097),(274,8892344075504718160017),(276,132501419991092),(277,1013410529593393224),(280,548888),(281,13208413752811003355174),(282,139104395829405),(283,16980517053),(289,8892267504960976068744),(292,59156568563266547544185103954687098884),(293,1017928976788996268),(294,95119098552372),(297,92919806599220),(298,125905154768936),(300,130857387212871),(301,125905692565556),(303,125905155432500),(304,774711505958502453),(306,1135017064844238920),(307,1026915284114505781),(311,20771479608898340068388040859938267161),(316,10846928735012546469894),(317,4464612022574645682223),(318,10847144912193109417990),(325,139103255052384),(327,138555176222792),(329,103366039478324),(334,614085967448978313798688637076),(336,1135044002879119384),(337,35667259745789626152296489),(338,402935533289476175374275104854427744632840),(339,12013690932),(340,1794263),(341,131951932645510),(343,132506654793888),(353,130852890771508),(354,138552894521416),(355,3813588059840100953665745122611838131057639428),(356,99135754568063921825587208),(357,484613268227680699450930671332025167978502),(358,596759340555310019839098355764),(359,299617157098853675141968347144),(360,106389051217826614702506001),(363,83571205922840),(364,1080973871396167761),(365,12483674284),(369,5756068781163868618805),(370,107598678058756990325628973),(371,107598678058756990325727277),(372,3456759802610970293228846808983953707041439748),(373,2150190453584401461496005454520324),(374,126457260597399),(375,4464580470439084851220),(376,16711024712),(377,562197647966791730944219014152751562432537),(383,2072801),(386,732891939054826197901163962393),(387,108210298305266000844955695),(388,1134989028707237940),(389,136354877857879),(391,132506587726007),(393,16107044936),(394,9298194951023394496617),(396,3457034754419874204058988976873740450589384729),(399,846825948168123464490605592598),(401,9335133495515099644110),(402,115156272266314690425823330),(403,14610298719827592028177),(407,886400735277397600364078424137),(409,9261193367140814684303),(413,72845455265533977341075592),(415,99135754568056224639950865),(417,3456780220052196516919280683034774613589639172),(422,1794207),(429,12282388532),(430,12550823988),(431,1540314091997552691),(434,299616552193001333677013278740),(435,1139542662422102068),(437,1387141674136010772),(441,1139543212245614780),(442,132506654834848),(443,103914923008052),(444,97867541938228),(445,103366039601204),(446,12685107252),(447,846774597487591476),(448,103365100077108),(450,11363757331797789548564),(451,1022571721747150195295640870967),(452,1396149973036613654),(453,1080930438539386967),(456,819741999438700567),(459,1693419987123232809),(462,37780887443024900887027720),(463,299617156656100303720688066582),(464,11437512783995016241174),(465,28412966809694823700963348),(466,12684992564),(467,881451091183166767883663024196),(471,100067571884085),(472,76171219038349435975631013),(473,1085493966651449512),(475,11363649245956488470569),(477,933438225492907840121103376425),(480,10330424401798990340103),(481,10920940888539839766533),(482,9298010295745312423989),(485,139100905914420),(486,1139543211641258141),(487,12282150964),(488,97868145918004),(489,138001326964788),(491,2072749),(493,7261394825205866787606221319233577),(494,127008962437172),(495,1842008532686258180),(496,124807187562548),(499,103364361879604),(500,122060220711062),(501,9297843639466133823521),(502,1135037413527888044),(503,8781501455633728413838),(504,1032474637598514404287347662873),(510,80273342496835),(512,484618917385840316845448570179328858570756),(513,11812413585),(514,1491011),(515,108311694327940),(516,109411205955716),(517,116008275722372),(518,124804368744580),(522,8783169758512061568340150718996521),(523,8707854109071897665669),(524,1459221259950268420),(526,22972247214609227875139588),(529,11437373171306787676191),(533,126458199482487),(534,1026932878649892996),(540,10268672052),(543,3837386685925652897799),(544,1135029716073283614),(545,1085495067304075437),(546,12282208308),(547,12282044551),(548,9150242665829321605160),(549,76171218997757654090457127),(551,287234733911821991750637297705),(552,1040455772629557383),(554,16175054900),(555,963883583378350214),(556,1035941177416278150),(557,8892344067803103477896),(558,29962032551311633104973249542144464379913752297488),(560,31435650370187261385031688),(563,1031427681042202664),(568,117658012811350),(570,2150158270771006118239077379776518),(571,124805576818740),(574,16712081448),(575,16174989398),(576,123709823778975),(577,1139547059999326328),(578,1135037413527748797),(579,137455128600798),(580,1085494517279801510),(581,89464348029139843910148101),(582,16779190447),(583,12281348119),(584,15053020595190753755202),(586,112709740839044),(588,8523413684433733386406),(589,113809252466820),(591,12483551377),(592,80273342496881),(593,127005875339414),(596,89464311009554755215458329),(597,13208364209366676987945),(598,138555176222744),(600,18740379517029239962648584),(602,126035128835749417312296977),(604,9298167940976811319452),(608,564567156582745544206926979124),(609,9298240000215753891892),(615,15237402456538739040278),(616,108203214755541699263078479),(617,46528091514915948631836379312331939865),(620,257506036793989630105254789128),(621,881448370989392170525762625572),(626,309503145738019844644566908948),(627,131956496326813),(629,13489872982),(630,131402243891334),(635,257506036793989633953746812936),(645,2271892347914856037619194541916176),(654,1135011021691519029),(657,250085952787434856848778534932),(668,1459210814321369092),(669,139100503048244),(671,103366375276596),(675,8412152194057900466201),(676,5679698671254388260722213331869718),(679,1540282755446259734),(685,1044962122311327951),(687,8191322758108935544991),(692,103366375145524),(693,544994935452770340),(695,16980222140),(696,55314923752185818608492617),(703,12617964804669589348377),(708,36574286079820937403113480),(709,170159794741748499914795756004939950899208),(710,103915526783028),(711,16980476092),(712,1085495069048881318),(714,138554371768461),(717,16980344884),(721,14899667094),(724,1135044559480258590),(726,1080989268317249641),(729,10330361345906179227665),(730,1013431976647590045),(734,30528070408622418444886021),(736,14647043593583743614985),(737,16980090932),(744,2535449769885858562826891715330068),(746,139104328851662),(748,93696104699460626340372505),(751,1135039061854789718),(752,1085495067438293168),(758,1693419987324559413),(761,6287839163020111044943508718927876),(766,126035128849273411609174061),(769,132503768916113),(770,139104328933582),(781,15436906723),(783,15503990991),(786,139103254552672),(787,103912170749980),(788,4464575966839457521686),(789,99136086636478846428848196),(791,71946858858666526644473327847519625245),(792,124825428261900788135673878),(794,10671497268),(795,12282028084),(802,124825465155388385798840342),(806,1031445275041407124),(808,10330316308810393894920),(809,76171219011327288455594156),(810,1134990676565172248),(812,1130530513351966886),(814,72846340961487377543512196),(815,1135030259520774240),(820,1035928530884755508),(830,93091900341310668878880793),(847,11342708788),(849,127558717841460),(859,1265563178176503830),(860,84672462872628),(862,11363937507119301320757),(865,108211478896886720404004943),(866,132506654974153),(868,9297978754047796494389),(869,8892344075503711551645),(871,12617670708),(875,132506654998697),(878,13429734148748914294828),(879,1117024664016625784),(884,1261025489527685125),(887,31435871731111196889522201),(889,131956026753228),(890,100616052646038),(891,1135039063399170220),(892,1135037413527748780),(894,279808000370424893023302664236),(895,71334740861516989099909265),(896,1648379043718479918),(898,72544109497576520995094580),(899,1072091741169988442425332670500),(902,8449626711987856973876),(903,702645114753835061),(905,812122821762865142198591365145),(906,1080995317645164718),(910,139103724822735),(911,124825649627337670324174870),(913,137999716352052),(918,16175145137),(928,232759023736076107084845989908),(929,124258908332084),(932,1540298698364862486),(934,9150670547930928717944),(966,126035128804232467466305562),(967,1121513963348959318),(968,12618036868861838114889),(970,8301971678658546483336),(971,132506655170695),(974,15973703895),(982,3800421132487614603289),(984,881506399244266231986032812052),(985,11363757328498919055401),(987,255046177048793809618980880415),(991,93091567993669817861349381),(997,69822218027972258880102425),(998,1751936540138848260),(999,3481897),(1000,1769950938648330244),(1001,1787965337157812228),(1002,15237433991081509568534),(1003,124824616366432827151122451),(1004,113949449321478517550407721),(1005,1823994134176776196),(1006,12617996332615759814681),(1007,1035927981531652233),(1008,84628386433217748785111057),(1009,2292169798806289013269453636509704),(1010,3514653),(1011,3547445),(1012,15827698258648691277843),(1013,15237542059880044871702),(1014,1008926177124515936),(1015,287220224957082512602662354964),(1017,16174776495),(1018,257522661221262924919569956886),(1019,137451571462316),(1020,8486529217774857560160),(1022,3481873),(1023,3514641),(1025,1751958533056086060),(1026,1769972931565568044),(1027,14352044320389790793794),(1029,108211478896886720403791879),(1030,15975065032461302022161),(1032,1085495069048963248),(1033,299612925046751744395705753631),(1037,250085952787394322802864758806),(1039,3514649),(1040,3547417),(1042,963870386418819095),(1044,3416349),(1045,257506036793998641153001570312),(1046,3547421),(1048,14161658060),(1049,8265145769249180598430),(1051,16174760113),(1053,3252519),(1054,68623504908040331697814292930874253321),(1057,2433305),(1059,3547433),(1060,14942340130748496445506),(1062,1783483730447679532),(1063,122609238007904),(1064,1819512527466643500),(1065,1842030525603495980),(1069,909407),(1070,12618104421206980812825),(1075,115154169283443240294711316),(1076,999917328870326343),(1080,3547447),(1081,5679698654328172285917706078986265),(1082,15348127970173423058976),(1087,108202698242201285109932073),(1089,15101034653),(1092,591802740230241978953385951254),(1094,3285317),(1097,1080963974516449334),(1099,1135039059707306038),(1103,3481929),(1104,108505261742988124907249672),(1107,36573806464465124410597401),(1108,14610298737421724516418),(1109,2941209),(1111,1026900988382969956),(1112,66498484090639526938181777),(1113,16980517069),(1115,3383639),(1118,3514711),(1120,900800198816596040),(1121,1134987379439861884),(1122,131951194325124),(1126,963850593599782998),(1127,12618036865013211799574),(1129,107599010100150317097787465),(1130,819735405523927094),(1131,72845455265533977341075596),(1136,3514721),(1137,1035908187637710950),(1140,3416421),(1142,3481957),(1143,1080981566702493782),(1145,255046176679795866753950859272),(1147,3481959),(1151,684627416702812184),(1152,53198639737299335484866695),(1153,1135039062526099577),(1155,1008886589873487968),(1158,1085491220020060320),(1159,657604719426961424),(1163,4523492377869821477881241731743884),(1164,84931208287543697500405808),(1166,126037490032514844821200937),(1170,1059801499683804273550593548310),(1175,1022572628441514906268260155414),(1177,1117012568181407864),(1178,3416445),(1179,16174546996),(1182,8892402627798036652237),(1187,1067478469435760772),(1190,12685000756),(1193,107602515179684354985713700),(1205,13134545706772720951337),(1210,139103254085660),(1217,250093206342352544623625445398),(1221,257515709381291294091886362632),(1222,14942159953224739758086),(1226,9335178533160573698252),(1235,12550856870),(1239,711649014467035166),(1249,900803498021822473),(1250,4464575992129231691817),(1251,36574359943351278141587476),(1252,12618036865012607426579),(1253,108202919607636519910301769),(1254,13208364209366677250121),(1256,10846928735012546469897),(1258,12618104422856248205331),(1264,120410953269398),(1286,100616455241875),(1301,1085497268071956649),(1303,2072798),(1311,1022569908321486752808014635049),(1313,1116972980930379896),(1315,138553766912117),(1321,1765472634030112814),(1342,299612018352387025176547868694),(1351,124809335308436),(1355,99136381680793537099407385),(1360,8892375605650314879142),(1361,28412966809682178847457288),(1362,3579060201952221798408),(1363,12618009843414641926169),(1364,2810185),(1366,933442456770242035414397665302),(1367,3383607),(1368,2547993),(1369,292172589650934328110566522900),(1371,544759509646406076895413289100),(1372,2393557092255444932944096265420817),(1373,1540282755446104086),(1374,11437512784544503603222),(1375,11437373172956055117855),(1376,16980476124),(1378,262470492037476332793191841836),(1380,1134995625105686558),(1381,108203214782563847118823494),(1383,10268639304),(1385,8053653528),(1386,16980345020),(1387,1116981226327769118),(1388,128108608250023),(1390,122608969900183),(1391,88517128732696),(1394,123155570753608),(1395,10268442696),(1396,16778977439),(1397,272378244514577835265767391305),(1398,16779190503),(1399,16980517095),(1401,12281241623),(1403,42041297754332823351920070234126581768),(1404,11363739315200122454036),(1406,1540282755446136851),(1409,16174776489),(1410,9150598490336890331256),(1411,1540353673946251286),(1412,11812462745),(1414,881506399096678753204311326725),(1415,3416373),(1421,3383655),(1423,255046176163273525740431646761),(1424,299612623073582792313586130969),(1425,18135842811238431282331656),(1427,123705729663118),(1428,703187724824897537175839735820),(1430,1085478022457639048),(1431,1337602078234935316),(1433,1017933926738911410),(1436,136353804632183),(1438,2150190453584585897409895756611588),(1439,76171182117838041390874820),(1441,11363716799950899028004),(1445,9335097462319832735945),(1450,11812470845),(1451,1026875692635357200),(1452,76171219038349435975893196),(1454,16845750444),(1455,28412966809694825110355993),(1456,3514697),(1457,63143218449827566906698596972170543164),(1458,11812462749),(1460,76171219038349435975631020),(1463,16980517024),(1466,812186592599971412728172576772),(1469,8117364616987958976652),(1470,99136086640987943144570948),(1471,16174653600),(1472,99135717629532080812924953),(1473,16175128753),(1474,5679631829143646060664992987029524),(1477,2924873),(1478,1044962122310688903),(1479,33853833920188962826453008),(1481,2109568691251538281200733216997384),(1482,13208332683068834390054),(1484,1085493418036633776),(1486,10330505459994743455761),(1489,6937173413731375961323562964074583),(1491,113945095885364726375833625),(1494,2072814),(1495,1035950523533221990),(1496,11437512780696078565398),(1497,812155164439587352626661474312),(1498,8052809885368284702762095335383058),(1503,7674638256168252850185),(1504,257515709381291294091886379016),(1505,12282150963),(1507,762637562868388334203147034674),(1508,89464237222577360865640473),(1509,137454121574547),(1510,100615985537171),(1512,124258908332187),(1513,15200585535083281694788),(1514,2804229396311583113222),(1517,138555176222816),(1518,93696104915636158239940630),(1519,126034501659974902866935813),(1521,1085498367650930864),(1522,113260906135695),(1523,106691540967680800759291942),(1524,89464679944432381115809817),(1528,99136086640974748803276808),(1530,136354542321736),(1533,963857191877664901),(1536,9150553435095270719608),(1537,138554572218465),(1538,124830814715678308998627350),(1541,12685000861),(1542,16779059359),(1543,272378244514514778272773226518),(1544,2072817),(1545,980480550969046753614878007362),(1546,567044850418962585529831628948),(1547,124825428261900238379884582),(1548,2109586025132282222282367259844616),(1550,16174547101),(1551,940872213290279999756806357052),(1554,12282380311),(1555,138003474841748),(1556,1022608598670675382811293573145),(1557,127005875388591),(1558,15101321392),(1559,108203214755541699262930991),(1560,113945058951344181303648287),(1563,1135043461646319713),(1564,1035937873579024425),(1566,8855401035659521876039),(1567,130856783372454),(1569,1949923),(1570,130857387475110),(1572,12101951378660031799304),(1573,99136086640974748669124625),(1577,8892402626148500578480),(1580,1031448572636569773),(1585,9150485859658302169097),(1586,886400735498763035596462563366),(1587,3813588059840100953665745196412329075820142596),(1589,15100797085),(1590,2048111),(1591,131403921899695),(1593,1080990367828877417),(1595,66497856797758229383905413),(1596,1135026966690889852),(1597,138004749852849),(1598,2072671),(1600,123705259655192),(1603,15100936351),(1606,16980091054),(1608,15100919965),(1611,12654934852911363571720),(1612,16175055020),(1613,1080973869852729385),(1614,8855126267699847921694),(1615,9297978755151536250903),(1616,1130533264211607716),(1617,14899593388),(1619,1085495065357164625),(1624,8053768216),(1625,7895918115861831000198),(1627,12483698833),(1633,16710811672),(1634,1396163717401862163),(1636,118209782366367),(1637,16712081637),(1638,299617157098853683939135242248),(1639,1117018059497611305),(1640,16980304031),(1642,136905304703000),(1643,1139547059596656760),(1646,252559716987521837668862312452),(1648,1080995317645303982),(1649,262463237744553761983627837444),(1652,37222603058978762911321896711393214600),(1653,8377481972607204719257306616373318),(1654,9298059812248247607377),(1656,11437373169107428777991),(1657,15973408934),(1658,15503646895),(1659,1693419988130258985),(1660,83571205636120),(1661,10330505466592283009046),(1662,93696104730988573517668377),(1665,132503768899729),(1666,72846267133972642369028230),(1667,2072733),(1669,1135043453593198689),(1673,103365905473693),(1674,272378244514564324466885181462),(1675,11363649242107862130708),(1677,31435871731111196889497625),(1678,122058073063596),(1683,108203325431501441642864647),(1685,15200585535083281694728),(1687,13429788193594314162225),(1688,8449626707039517778080),(1689,262472305979671133941301526556),(1691,99136086640974748803342353),(1692,8486204919017993150497),(1693,119687567288493311217205314),(1696,84628017354219986402648089),(1698,16175055023),(1700,108203214755541697383784486),(1701,999893686014959766),(1703,29961965646353279914391515904291907012083186728964),(1706,124807187751066),(1707,8892344075504718184593),(1708,108203214755541699464142895),(1710,107598678076772488547999780),(1711,11437373172956055117849),(1712,1044962122311262409),(1715,16175079631),(1719,139104396026044),(1720,1013431975908999325),(1721,7424248316578778289887558092046406),(1722,139104060407965),(1724,16980590749),(1725,28412966742131483441569812),(1728,15973752991),(1729,16174932127),(1731,886468435344661454830715985993),(1732,1013431976714698909),(1734,132506655170726),(1735,10330613570575056158737),(1737,11363757332347545362452),(1738,89464237222577361335427080),(1739,113646406426018295895629848),(1740,16175055055),(1741,16980344989),(1744,1013430877135978650),(1745,1712335),(1747,1071984270166999175),(1749,9150634525732254580777),(1751,108205022599515166208704582),(1754,10330316306611169271816),(1755,89464975227449398050234376),(1760,1121476580557750344),(1761,2353026940507877404997256078737476),(1763,31133418915280303409061913),(1764,123707676033183),(1766,1843419),(1767,1693419988264484917),(1768,299616552193177004301131112470),(1770,10330415389101976133654),(1773,131957436235919),(1775,12027736547755672788998),(1777,299617157098853675141968347156),(1778,31133566520765789206003734),(1783,15237433991081509568537),(1784,99139185693982980500168729),(1789,89464347903039054343864345),(1790,1035941177416278183),(1791,15237474523479968129046),(1792,84931097580054907558871062),(1793,11363649245956354228265),(1797,11363757363134139375652),(1798,1837523628649390084),(1799,32702415023542671729326757736682542253991788879876),(1801,8560320695475333529748),(1802,10330415394599735599109),(1803,136347764326487),(1805,59485224696296771090072243376925253698),(1806,71939609680768615469858967),(1808,1067419639053328420),(1809,8296352310013454361379438493581316),(1810,6567788573550717616156),(1812,13872496543860580065321),(1813,49187399129987718660791845226631184389),(1814,89464680084040120937947153),(1815,1765445692438200350),(1816,88521222914078),(1817,1085494517682479280),(1818,132506050863261),(1819,14905446623357811671084),(1821,402911604467305548626650698080924291088388),(1823,132506655170758),(1824,8707908163813708087502),(1825,16846143648),(1827,8301881606666467917848),(1830,32702415028987521927355516847590023453765615820804),(1831,11363433064927097757716),(1833,13208945173718608044105),(1834,76167972019532010070442038),(1838,981897982156128310),(1839,1117016417478754424),(1846,9298194966416557285481),(1847,12617964804669790674951),(1848,1035947774888738918),(1850,16174620832),(1854,122058072907929),(1855,15973753051),(1858,14499438108649850052614),(1860,107598678058758090038738980),(1862,596755109204251885999418310672),(1864,8892375603998564417693),(1866,10330568523584068886553),(1868,51177326549277879107529656045695811590),(1873,1441825),(1875,9297983259302731743356),(1879,3813588059840100953665745196412329075820191748),(1881,8486403093895547002934),(1883,132503769137312),(1884,9150409306713055330424),(1885,113945095885364726577160217),(1889,1117015316825890936),(1890,9150337241971252297848),(1891,623994323909329222978881552548),(1893,257506036793989633953746829320),(1897,1117016417612955768),(1898,76171219011325635698483372),(1899,84628017435285879810891796),(1900,2048095),(1902,6287839163020074151458660036100118),(1903,9150233644879191466009),(1904,8892393620597171101872),(1905,126456051982423),(1907,96768701497501),(1909,262474421489161483201370275844),(1911,15089733919008555704326),(1912,711652309847171095),(1913,16980435133),(1914,240186664672854735527751106568),(1916,2352974933726346100123832875687944),(1917,9187564042126802657476),(1918,12617769117),(1921,1121528814003601508),(1922,9187527987483609169974),(1923,2072783),(1927,10738704529),(1928,1080995317645164711),(1929,1391626030229389320),(1932,8855337975369738035254),(1934,132506655138011),(1935,9150666049822886010953),(1936,8412724196295184293984),(1937,8855464099249048592480),(1938,1139533865658450016),(1941,100617059295385),(1942,9150296695277598482455),(1944,981897982156275784),(1946,139104395952302),(1947,1085495618804056136),(1948,139104328925358),(1950,10330568516987066195975),(1951,1044961022799651021),(1952,1040432131183206535),(1953,1004404982089474194),(1955,16175079581),(1956,31133049917338539434254358),(1957,2109625640724954896877488093446152),(1958,124827752556162073682960457),(1959,8855337961076086874140),(1960,138000991568022),(1966,107598678045244540498288645),(1968,292184981804677181808480296967),(1970,100616992293014),(1972,1035953272043544681),(1977,16174538909),(1978,136902620217416),(1980,35062058741003645136085011),(1983,299617156655902133792211673110),(1984,136901412257846),(1986,16980435164),(1987,12618036868861837647879),(1988,8744301683124866555945),(1989,100616455241779),(1990,2454463750953809491419386186244116),(1991,732891939054826197901231071257),(1992,8117414157133615865989),(1994,1130530512345358486),(1996,10330568511489306730504),(1997,71939646596776410226475208),(1998,125908712800453),(1999,8117450179332826775684),(2000,126037785180420023637155881),(2001,3468379739159299039239),(2003,11363757328497979400217),(2004,75566055071188231870718099),(2007,1008928926440464542),(2011,62870046294216368882516103),(2014,120960977109061),(2015,11363649242107862032389),(2017,373889326887302676429458841608),(2019,123709756571796),(2020,1135039057694236696),(2021,124825391327875843876003871),(2023,89464975092337560468619289),(2025,12618397156832027656231),(2026,103365905473689),(2028,8892375591354986004653),(2029,14161469606),(2037,132505580855453),(2038,107598678099293235598630980),(2041,11812446361),(2043,8892371100950639263949),(2045,990907379897114757),(2048,8892371100950370828488),(2050,62870636594538024132509831),(2053,2454463750953809491419386186244118),(2054,510087820219872651512143593616),(2061,8486403079601895841820),(2062,9298239987019668201577),(2063,8855337962175598501918),(2069,9297807599670575439881),(2070,138004750196908),(2071,36574286151876881368293398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743026 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ebc6d1847b0a49 0x1be431982c288e7 0x35147d784730e76 0x15144a682290e16) (w 0xf9c2e183a5018a 0x20dc58480dd0aee 0x130a06ec3e706fa 0x15dc1f380dd0b86)) (q (w 0x170c05c857d0dbe 0x2e61f380dd0aee 0x7a06ec69f0cd1 0x47c05c4085810a) (w 0x47e72187ba8173 0x3652114cccb14d5 0x7a161c241165e 0x2cb400f42bf857e))) (q (q (w 0x7c73a8a7287cf 0x29d405c8e290f82 0x38fc53644738afa 0x904535842f086e) (w 0x63c3ec8a6c88f7 0x1a3c23d854d0b9e 0x1df47148921116e 0x3d241e181408987)) (q (w 0xf0e1c1840504e2 0x40045c184dd0e79 0x13763488e3f0e06 0x8841e1837514d9) (w 0x134426899b12f6 0x2d0c7058041076a 0xe0c2028af90e0e 0x211c347877114de)))) (q (q (q (w 0x1ecc4388cf11242 0x1df4714892d0fce 0x1374536404186a2 0x29ac3ab847b10fe) (w 0x2c6c02082410986 0x1df42a28e291242 0x1fb2020c68f08be 0x136086869117c6)) (q (w 0x17c42ad875f090d 0x1a7425d87ed06eb 0x1e745c18a2b0dae 0x17c40c743c38e06) (w 0x4d475182ce88f7 0x1df4062897b00fa 0x29d43b6801f142a 0x30ac4a640c5800a))) (q (q (w 0x544117448787e6 0xfcc1ea83f9072a 0x130e375873b0a36 0x92c1468e1d0735) (w 0x1d7c3b087630986 0x29dc2a287b9018a 0x2e0c0268f2115de 0x1b14525800514ea)) (q (w 0x1e741e1847b0fda 0x63c2fa89b50e06 0x13746b08184809b 0x1ee43af804d0d22) (w 0x368c3f640c58e06 0x1e645c18be31022 0x1f520c2c7030f72 0x12141f943c3828a))))) (q (q (q (q (w 0x2e0c24984df0e76 0x134381818f0516 0x2c244bd447b818a 0x24b413488471792) (w 0x121c22b8e29188a 0x1ee43b1877b1e82 0x1453a8a5b1496 0x2e42c14487803e)) (q (w 0x17e42438a150082 0x29dc5c1801f08f6 0x1ee43cc818f0516 0x292c0628a6b0e06) (w 0x13452d81850d36 0x61434e800514ea 0x3ce437387ec809b 0x28bc2c785eb1e0e))) (q (q (w 0x30ac1d940c5991a 0x297a0c2cf351606 0xe0c3c08b39000a 0x19cc3448a888767) (w 0x121e2e7857088f7 0x241a261c12503ad 0x304446244df8f86 0x1ad400f44f59186)) (q (w 0xece3c183b289fb 0x33e2283c1830175 0x1f1c06b450d8172 0x116e290845a81af) (w 0x3fda297c7751c15 0x146c12145338926 0x15363be8bb08487 0x3c3a182c6870609)))) (q (q (q (w 0xd6c1c945558446 0x15b63368aea8ab7 0x7122c0c67b147d 0x1e0455641c58d82) (w 0x165e3c08f608b1f 0x2da2ccc66b1ae5 0x1e0c31740b78ef6 0x7263bf81c88b3b)) (q (w 0x7a0eac1d503ad 0xd0400f433d867a 0x93e127801e8683 0x7a126c24d003d) (w 0xd1c00f43318662 0xd261a4801e868f 0x7a2e5c6ad003d 0x1a5c00f46018d52))) (q (q (w 0x18be357801e8c5b 0x7a323c69d003d 0xad400f4335866a 0xace159801e856b) (w 0x7a048c091003d 0x25400f40938126 0x236046801e812b 0x7a044c089003d)) (q (w 0x21c00f40818102 0x94e129801e810f 0x7a13fc27f003d 0xa0c00f42818502) (w 0xa26144801e8507 0x7a143c287003d 0x95c00f425184a2 0x23e047801e84af)))))) (q (q (q (q (q (w 0x7a15bc2b7003d 0xa1400f42b18562 0xaee15d801e850b 0x7a15cc2b9003d) (w 0xaf400f42c18582 0xa5e14d8296803f 0x98a14ac29b0529 0xa6c13042638536)) (q (w 0xaf614d86be84c3 0x26232dc29b0d75 0x1f0c27a40998536 0xa6c2b089068537) (w 0x17641ab8b8e8cd3 0x1e1c4968871005e 0x1a5e11c863c8d27 0x18f234cc0831181))) (q (q (w 0x1594521469d84aa 0xbe413046698cd2 0xb0234fc6390c7a 0xa1c33046a18692) (w 0x13f404980c28d4f 0x38c30180d28187 0x1654242870b045a 0x13d43cf873f0e7a)) (q (w 0x2314290849b092a 0x6060c08198890b 0x126e49687e71685 0x137a14dc29b120d) (w 0x22ba354c4f50aee 0x2314342868f0d32 0x1aae300869c8d33 0x1aa6354857d1485)))) (q (q (q (w 0x2312356c6a50d3d 0x2314323840d0cba 0x4dc10287408cbb 0x1ac61a483f88d5f) (w 0x1ace462836b0482 0xfdc1908f8f0691 0x231434186b3076a 0x1f9c42386a911fe)) (q (w 0x984399863e8d67 0x1ad61a483450d3e 0x18f431f87310901 0xfdc1da836b0472) (w 0x1f9c35988af0d6a 0x87c462840d080e 0x15cc46085751486 0x17a40c788e28d6b))) (q (q (w 0x1ad44968dcf0cee 0x19a4466877b118a 0x15cc46085751486 0x238c26e88ae8d6b) (w 0x23146e786770d06 0x19a4466877b1182 0x1cec30086f88d07 0x39c27680a90e7a)) (q (w 0x90c1a4852108b6 0x824032807d121e 0x5d40bb80130406 0x1a0c49688211d2a) (w 0x231435a89af026e 0x19a446684f50f3e 0x15d452185731182 0x3e7a22dc6a911fe))))) (q (q (q (q (w 0x116e22d80ff080e 0x1e9c45786d11941 0x1d5411c86b30f76 0x1f9c49a82111f4e) (w 0xefc341892d1246 0x16fc30580130212 0x290c22d859f0c22 0x101c2b985751182)) (q (w 0x13d43ba86a911fe 0x6da14dc29b0027 0x12547b982e30b9a 0xd3413483991fb6) (w 0x26bc45788d511e6 0x371c356807d0f5a 0x1417888e308fa 0x2314250829b1486))) (q (q (w 0x13d43cf840d080e 0x19a446686a911fe 0x2312009c013120e 0x1eb46e041b788fa) (w 0x238c35488ff036e 0x7c40b141b7800a 0x151449b83cf08aa 0x23140db88d50026)) (q (w 0x23320dbca430d52 0x6de52181b70aca 0x238a14dc18f1a09 0x6dc34c866b0cba) (w 0x14ac1978e1a88b7 0x22dc09e857f0a9e 0x125630b8b1b086e 0x16642958e231225)))) (q (q (q (w 0x272421b8b1b1c36 0x11b4268860b916e 0x234c0f48495107a 0x23a425083fd086e) (w 0x24ac5b08b1b1246 0x248432e88e30c2e 0x1aa447f845b0f0e 0x23343bd84f50eda)) (q (w 0x137a1fec1b70cd2 0x13d41fe88c10ae6 0x5ac0b143fd836e 0x23543e18907079e) (w 0x4c35488c509ea 0x243a24ac669036e 0x5ac11689af0b66 0x23fc00988c5126e))) (q (q (w 0x13d43e189070d52 0x165439d44a1836e 0x2646d580e70e06 0x14843c286a90f3e) (w 0x1f0c483822d118a 0x12142b981b709ea 0x1d0c41b87c3120e 0x2314009840d0816)) (q (w 0x6dc27a88af07fa 0x37241d28c98890b 0x243c2d989af0bd2 0x102c3a18837090a) (w 0x2084009840d118a 0x1db422d8787125a 0x4f445783fd0ef6 0x23fc33488cd092a))))))) (q (q (q (q (q (q (w 0x13d43e189070d52 0x216c59043fd836e 0x123c250445b8956 0x1a643c3892d1042) (w 0xff435584f50eda 0x2314203840d0026 0x6dc33488cd0ef6 0x238c2048e3e890b)) (q (w 0x230424288d50f5a 0x23341fe80830d56 0x1aa447f80130cd2 0xff64628407081a) (w 0x101e3c381f9148d 0x173c38686590f75 0x3e743798269085e 0x37341c7857f0aa2))) (q (q (w 0x1d1430c8a770c3e 0x1e1c2038c030e8e 0x207c55788b71256 0x151454d868b102e) (w 0x1eb4545813d0ef6 0x259410e89a48813 0x1c442d98f99129a 0x309c60687b9137e)) (q (w 0x37347ce86f30b76 0x101c6018a770c3e 0x151454d868b1256 0x3fc3d68a8b0ef6) (w 0x10240bc820302ee 0x1542206c07d027a 0x150c61385291db2 0x5dc07f877b0b76)))) (q (q (q (w 0x22f409e807d0812 0x187c3794485881a 0x3f1c3d68a8b090a 0x1f4204817701fe) (w 0x31246134485827a 0x8ca24ac0ff02de 0x291c54187870146 0x13f40cc44a18ef2)) (q (w 0x5412083490957 0x7411c80831506 0x3e1c4ea83df1122 0xb3c6f180650032) (w 0x4dc522820b0bae 0x22dc49188e91506 0x190c73687871242 0x151452c8083148e))) (q (q (w 0x207c492401d8efe 0x3372268c77b102e 0x137e025843700e6 0x42c0bb801b06e1) (w 0x368c6b88a768037 0x17dc6c18a9b01ae 0x337477584a518f2 0x291400d8a69152a)) (q (w 0x240a27ac19f042e 0x2a0c5458c6b1b1a 0x26fc27a82410c52 0x1e1454a885107c6) (w 0x1f9c3b8801b0fb6 0x29a43bd8dcf125a 0x3b1a27ac269148a 0x20c252841f0c5e))))) (q (q (q (q (w 0x137c5418eeb14b2 0xb7411d824519ba 0x8e45348a95148a 0x15fc27a8dd08aff) (w 0x1f9c3b88abb0036 0x27542a8852b125a 0x373c49088b70a9e 0x13d653484d10ef6)) (q (w 0x1934308c5bf1205 0x10dc5418a590106 0x13d413c827d0482 0x20e42a885290a9e) (w 0x6c4ea8a450fa2 0x1dc449088b71576 0x1dec6e7892d0fce 0x269407f8a6909a2))) (q (q (w 0x136c54142798212 0x136e54d86110c9a 0x2a0c74484af0c45 0x3bac52c84db0106) (w 0x136e5348a95086e 0x107c111821d167d 0x29644b286950106 0xab46fd861900ee)) (q (w 0x213417382e11506 0x2a2c66e827d0742 0x4241da89a509b6 0x2a541b8836d01fe) (w 0x248c474884710e2 0x14ac3ab85290a9e 0x1f4441c87d30aa2 0x2aec00d89d5148a)))) (q (q (q (w 0x1f9c3b88921116e 0x13443bd8dcf125a 0xa7c4e8427d94d2 0x21440bb89c70742) (w 0x2a5413e857f04f2 0x1544295854f10e2 0x29143e888390fb6 0x22dc55d801b13aa)) (q (w 0x24b43f387711242 0x29a4268877b1b9e 0x2a440028a8484f3 0x142be897e84fb) (w 0xd0419a82da853f 0x299c21b87dc855b 0x48c2a142e794ae 0xe4a19ac531084e))) (q (q (w 0x109432043a1850e 0x1a9c78c441f8dc6 0x173c3ee8c29085e 0x199c2408d89203e) (w 0x109e45b8c731936 0x134652c87c114a9 0x15cc2b08a490306 0x13d61a4873e89b7)) (q (w 0x145c29986e31872 0x199c2b9849709b6 0x145c37184f489b7 0x136c347866709eb) (w 0x26ec74a8f4e8aff 0x219440f8481084e 0xd3c1d0442790be 0x184657c83711e32)))))) (q (q (q (q (q (w 0x6bc2058f411e31 0xf1c3b485351686 0x73c0eb8543076a 0x2684113861101fe) (w 0x8e412b84271f4e 0x3cfc34e876d03ea 0x186454d86390c7a 0x299454389850306)) (q (w 0x19dc344868f0afe 0x10942b0849709b6 0x199c2b985770b76 0x109e3888c0a835f) (w 0x268c11381d71f36 0x158424980ff0212 0x7d42bb89870b76 0x18f412a86390dda))) (q (q (w 0x1a3433384250c32 0x295c24b85331532 0x136e2ba8573035e 0x194631834701cd) (w 0x207c0ba81770406 0xd4409e837110ca 0x115c02f84a28aff 0x136c2bf405f8d4e)) (q (w 0x299c249805f1442 0x3cfc2bb89870ac2 0x1dd411c86f103ea 0x2a64346863d04aa) (w 0x15cc52b84970a66 0x186431c86ed153a 0x6bc2ba84250cce 0x19ec27a8a988947)))) (q (q (q (w 0x295c2518a8908f6 0x15d42b98667035e 0xd24300873e835f 0x136e63689ca8947) (w 0x268c1da81c707f5 0x1f9c07f8fa706d6 0x1eac54e84db11f6 0x18543af898714ce)) (q (w 0x258c6318bf0838f 0x23e41a38b6109eb 0x185454784db038e 0x125c2498e410ebe) (w 0x10dc2bb8987035e 0x10942b08a671512 0x2a642b98a570b76 0x15d426384bd0946))) (q (q (w 0x258c63188a08c23 0x295c21b834709b6 0x2a3c0e386150ebe 0x299c2bb8987035e) (w 0x295c2dd84250ac2 0x12f42518a990ae6 0x2f020e3c575098e 0x258c63185050412)) (q (w 0x18be64389bd14ae 0x18bc31cc22d07f1 0xad464389bd026e 0x261c0d781c70c7e) (w 0x299c54484370aee 0x15cc52b84250ac2 0x131c25e84a31532 0x295a0e3c6110aea))))) (q (q (q (q (w 0x12044de42b589ea 0x184c2e782e709eb 0x2d8445e82b5045a 0x328430a84db11f2) (w 0x2a640e382390c7e 0x6bc26384bd0946 0x2a2421b8577130e 0x16ec212856114ce)) (q (w 0x71e2ba857314ae 0x1204069851d07f5 0xff429a8543022e 0x132404480810dda) (w 0xd1c28c80e701c6 0x16ec2128493045a 0x4dc31887dc87f7 0x1202308c8b7086e))) (q (q (w 0x4ac38f462f8976 0x18346c08d4b0df6 0x2b5c4de862f0992 0x2a2421b85fb0c22) (w 0x328430687ba8c63 0x18c437882510992 0x2a2421b82b51136 0x1b8c251463194ae)) (q (w 0x2043ca44a38a2e 0xcc405a81b7018e 0x2744a680cb0232 0x1d9c1f08477007e) (w 0x13240e382550c7e 0x18c2063c4250b76 0x125c0638b05097a 0x299c2bb8987035e)))) (q (q (q (w 0x15cc2dd84250ac2 0x31e2ba84a31532 0xad444d861109e9 0x71e52b8a89086e) (w 0xff429a81190a85 0xfec07380890102 0x7d40e3822d068e 0x2a6406384bb0dda)) (q (w 0x299c0d785730946 0x261c2dd84250ac2 0x7fa063c5750aee 0x120406f41c7845a) (w 0x7fe116809901bf 0x5da1f0cb7b2009 0x26f409b8611102e 0x3fc0ff870f07c2))) (q (q (w 0x1584533869f151e 0x8b44c38a5700fa 0xb40158e1283ff 0x71c0ff800701be) (w 0x2a242b98577045a 0x18bc4de402b8aea 0xac15a889b0c22 0x12ec0fa8a99057a)) (q (w 0x10dc0d784930dc6 0x31c3d68a21008e 0x15cc52b8577130e 0x10942b08a671512) (w 0x38b2015c5750b76 0x228c32088470472 0x258c38b82b5057a 0x98422280b4805b)))))))) (q (q (q (q (q (q (q (w 0x355475b40df8066 0x2d411381cb037e 0x37c31f8a8f0062 0x10c45586488063) (w 0x18fc29f86fb0c2a 0xbdc17d873b1346 0x132401883450166 0x258c0168a990a2e)) (q (w 0x288421b830b035e 0x15dc4c380c70f5a 0x299c544857314ae 0x15d42dd84250ac2) (w 0x147414a402d8056 0xb8c1fb870f0736 0x1d9c547834b126e 0x15dc320863f057a))) (q (q (w 0x8b402385750ae6 0xc413081c68063 0x105c26480ab015a 0x2884015802d0a32) (w 0x158453380c70f5a 0x15dc4c385bb084a 0x15d4544857314ae 0x17a47968aa28057)) (q (w 0x13c071402d8b9e 0x1d0c24c403181ce 0x154421782690a52 0x22dc2e7802d1bde) (w 0x2ce09e8179102e 0x2d63de902d0f75 0x1c345108b390166 0x10942b08a6707ba)))) (q (q (q (w 0x295c03e802b0c32 0x15d42bb89870ae6 0x108c63589bc8167 0x205c5878aaf05e6) (w 0x6540bc89a31032 0x299c5488351027a 0x2d2063c98700fa 0x1d0431f85cf0de2)) (q (w 0x3e9c08483bf0472 0xb6a06fc619084a 0x1e6c3888c0b1a62 0x6fe30c87bb0f7a) (w 0x10c429587bf1d5d 0xb42a88abb137a 0x89c0df85cf0bd2 0x2c3c45b80df1346))) (q (q (w 0x12940bc8819102e 0x1dd403e8a411522 0x299c4c38183153a 0x15cc52b80b30056) (w 0x15d421285610aee 0x2c9c582833281bf 0x4dc4de8481181a 0x125c24980df0256)) (q (w 0x60c54e80c71442 0x295c0598a67130e 0x16ec2b085770ae6 0xc5c12540df8aea) (w 0xa441fb866518b2 0x45c3a083fd076a 0x186407f853d0246 0x18fa0e5c1bf0b9e))))) (q (q (q (q (w 0x2f2c1308ab7098e 0x72c61380b1182a 0x6fc2f4802d085e 0x125c0ca89a3044e) (w 0x31c510807d0c32 0x2cc4c38183153a 0xac2bb857314ae 0x158453380df0e9e)) (q (w 0x37e2ba85bb084a 0x360479f86571ea1 0x4dc4de8481181a 0x31c51080df0256) (w 0x299c0598183153a 0x15dc4c385bb0ac2 0xac30c857314ae 0x318c77c40b38aea))) (q (q (w 0x2adc0eb83e1076a 0x268c29a840b044e 0x15fc07f81090a86 0x2a7402f87751442) (w 0x7d4378823904ae 0x3cfc34e863d0dda 0x124c059862d1c82 0x10942b08a670ae6)) (q (w 0x15d42bb89870b76 0xac30c84970a66 0x10bc20c8c188167 0xa241ef86611122) (w 0x14a429a840b007a 0x5bc08581030a86 0x2904533857f01fe 0x2882063c77514ae)))) (q (q (q (w 0x95c54e80c700be 0x1bb40fa86f10472 0x390479f869d0c7a 0x187425284930c5a) (w 0x186424b8533084a 0x2f441e381d280bf 0x45c1fe80310336 0x12044de82051346)) (q (w 0x15d42bb89870a7a 0x268a063c0d50406 0x3d044de8ab7040a 0x150c5e587690816) (w 0x13d206ac203184e 0x31c06fc9630412 0x2cc24b861901aa 0x16ec2128577130e))) (q (q (w 0x982063c02b0aea 0x31c263863f05ee 0xac059805f0c32 0x15d40d78577130e) (w 0x16ec21285610ae6 0x48c24080b0818f 0x35610284f48163 0x31c06a80b11345)) (q (w 0x15dc4c380b30406 0x268a058c5750b76 0x2c144b1820d037e 0x80c24b80b10c1a) (w 0x10942bb89870166 0xbca058c5750056 0x210441f8b0f0a5e 0x18fc1958239054a)))))) (q (q (q (q (q (w 0x125c58284bb12c6 0x982063c07d1522 0x18fc26482f70066 0x14d42408ab68067) (w 0xbca08bc1f50a86 0x206440b8b0f070a 0xcc08b80ff1dae 0x4f40ca89a3018e)) (q (w 0x2a740588a2106a2 0x18645338a910306 0x80c24b85331532 0xac059805f00fa) (w 0x16ec2128561035e 0x15dc4c3857314ae 0x3544d1405f8aea 0x31e4c381250163))) (q (q (w 0x26f206ac1650a85 0x83410289631f6e 0x32c0eb41178406 0xff45c681171346) (w 0x35429a825f0c66 0x1bb40fa80c70a86 0x2cc10184970a66 0x17c30c8577130e)) (q (w 0x16ec21285750056 0x2cc05580de818f 0x13242ba8577130e 0x2c421285bb018e) (w 0x15d42bb89870166 0x32c26140b18b76 0x12f44b1820d1346 0x80c02f80b1160a)))) (q (q (q (w 0x16ec24b89870166 0x6f202fc5750aee 0x1b8c01940b1824a 0x14cc54540b38a2e) (w 0x288c53487ad090a 0xbfc212849714b2 0x269431388b0818f 0x2594101820501fe)) (q (w 0x4d42d982cf02ee 0x1d471540d58efa 0x641d813f0002 0x37e142815f0731) (w 0x1a147e7848b0839 0x40c1aa8370822f 0x1f040268a72827f 0x5961458a7702bf))) (q (q (w 0x9a43b18c6d0465 0x198a0b7c399072a 0x3820cdc44d0512 0x1bac39d41bd8a36) (w 0x72e14082b8837f 0xb6a0e9c6a5083d 0xe541b0839904fe 0x7fe19882da83eb)) (q (w 0x8ce14386470581 0x15f453a854502c9 0x1dec6328ae482cb 0xe5212bc57d14ea) (w 0xd8c1ca425f82fe 0xa964028e2e84c3 0xb8e2a984d50aa1 0x1d8c1348c6d04ad))))) (q (q (q (q (w 0x2c6c33c83950732 0x5945368cf71242 0x15141458a770eda 0x44a18bc57d14ea) (w 0x28542bd8a4b0082 0x29dc05c812b062e 0x15f453a85450516 0x1514145865e8083)) (q (w 0xfe2089c57d14ea 0x44c539819302fe 0x2c6c33c82570df6 0x2f7450a83171242) (w 0x33dc49688710082 0x15141458a770eda 0x1dec05c816514da 0x30fa12bc57d14ea))) (q (q (w 0x153c38f85cf0df6 0x9a42bd8a4b086e 0x1045ee8a1504ae 0x24b44908871116e) (w 0x1db43bd867919ee 0x29d42a2828b14ee 0x59453680b90afa 0x24840bf84728083)) (q (w 0x10dc67986fb0e3e 0xe642bd812b1496 0x15141458a770ef6 0x15f453a816514da) (w 0xe1c42d854e84af 0x21c41a8877b071a 0x17b449088b7125a 0x10dc05c857d14ea)))) (q (q (q (w 0x2c2218bc16514da 0xdc653983338692 0xc5c0a289b50f82 0x95c50a857b1496) (w 0x29d42a2828b14ee 0x95e13480410afa 0x292c53980950d41 0x95c33386770ce2)) (q (w 0x29b42be8a7504d2 0xdb212bc04102ca 0x24843f38b1b1a92 0x66411c8787125a) (w 0x10dc12b876d0ef6 0x5945368ae70cee 0x1047f9899b077e 0x29d41458a770172))) (q (q (w 0x2e521c2c5450afa 0x1dec3008a6b017a 0x2b9c33b82570eda 0x29dc020816514da) (w 0x15142be8a750516 0x52e0a58260817b 0x52c50a8145062d 0xe14042808d07fa)) (q (w 0x1c5c1b889b5017a 0x29b457386770082 0xd242be8a7502ca 0x106020811314e6) (w 0x240205ec6b907f9 0x3c4c1b541138102 0x1b6c122862282cb 0xda43d342578eea))))))) (q (q (q (q (q (q (w 0x1d1447489350c46 0x292a130c7570ea6 0x19dc53983178106 0xdae53687f90ce2) (w 0x3e1451785930fd9 0x1a2430c8a4b1696 0x1c745778a731e46 0x199c0af8a770516)) (q (w 0x29dc0af836a86e3 0x29b20afc4eb0306 0x57c525867706e2 0x15bc2f587ec82bf) (w 0xa2c779871d145e 0xdae53987c114ee 0x28ba0d9c1b31e49 0x1f0453b828b0be2))) (q (q (w 0x189453b437194e6 0x3e2a1c2ca730f82 0x4246ea89c70256 0x20841da83d91336) (w 0xc6c2b78dcf125a 0x33444da8bad1e72 0xa2c15481b30ef2 0x37544ba431b94da)) (q (w 0x208418d8a15026a 0xe144bd8dcf125a 0x1de40d983710fda 0x26d41b58a6d0552) (w 0x1f0453b828b19a2 0x3120d9c15f14e6 0x6cc0268793091a 0x2f0c1b740c58516)))) (q (q (q (w 0x158c2128daa8517 0x1fb45f185c7008a 0x1e647a885f104fe 0xce4246870b1a8a) (w 0x3fc084899b1816 0xaa61da804d0516 0x266c60585591a89 0x4ac0ae89b51baa)) (q (w 0x24b441087e70552 0x1de43b687851b9e 0x159c4bd804d14da 0x4ac805827e8553) (w 0xf3c4a6855b0406 0x1c5c154808b126e 0x13453687790eda 0x3882154c56712f6))) (q (q (w 0x1c8c535873b0472 0x1f44ac86010a36 0x3fc2b18a4b005e 0x1fb41b282cf17c6) (w 0x17ac2f88205026a 0x266c246870b136a 0x25340368c99106e 0x1db41d2837d0196)) (q (w 0x28540268a6d0ef2 0x29dc2b3897b0552 0xba41228a6a8637 0x2f8c31483e30c02) (w 0x26d43f6813519fa 0x351403687990be2 0xc0c19c848d0e16 0x42c4cd8c0b07aa))))) (q (q (q (q (w 0xd4433e8b430206 0x21c43f3831b1b26 0xaa450a8787125a 0x28b41da856712f6) (w 0x1de453b876d14de 0x7a154c04d14da 0xba427e83bd0d7a 0xf8c525810300ca)) (q (w 0x38c404b8365059e 0x340c1fb89590406 0x6c1a48269061a 0x28b455e86290a9a) (w 0x21c43bc876d14de 0x1f9c108899b1042 0x25e1a885ed125a 0x25c09a8feb1369))) (q (q (w 0x13453682111336 0x17b449687e706a2 0x25c2b3897a812f 0xc0e1a483f2812f) (w 0x80c37483c10fa1 0x64c38083f71212 0x1bec26b831106b2 0x40bc034838f0712)) (q (w 0x24b441088710e2e 0xc4613887790f0e 0x1eec3ec876110d1 0x4ac09a89b50bea) (w 0x25ec3c383030622 0x1db451680970172 0x25e0268a6d0ef2 0x55e1ad863702ad)))) (q (q (q (w 0x171c188cf9d0089 0xce6026830e8637 0x29dc1548097142a 0x1a442d87d4812f) (w 0x1e1c181892104e2 0x1db419c8a15027a 0x25ec0268a6d0ef2 0x3b544a642a98082)) (q (w 0x3a444cd867d074a 0x29ac22d834909fa 0x2c6c21b8a4b0106 0x24b44908ba70fce) (w 0x29b43bc876d0f0e 0xaa4020897b009a 0x9fc2ad433994ee 0x12ac525436b929a))) (q (q (w 0x1941b684370472 0x4ac05b8abb0a9e 0xd2464c81f50b9e 0x248445b892d0fce) (w 0x13453687791b9e 0xa2a05bc04112f6 0x266c0848f7f0256 0x24b43f380b707aa)) (q (w 0x1ac4101836b1b9e 0x13453687790eda 0xaa41da804112f6 0x25c52d8339142a) (w 0x3140af81b314ee 0x1fb45cc8a4a816f 0xd3409588cf14d6 0xa2c3ad82411b06)))))) (q (q (q (q (q (w 0x4241088fa7136a 0xd141ea899b0382 0x24b43f382a9076a 0x29b467b8921116e) (w 0x1db4020897b009a 0x10dc18b8a6a86db 0xc5e55d854f1c06 0x302c24687610539)) (q (w 0x424427899b0b8e 0x4dc14589b501fe 0x32642e783170256 0xaa41da878506da) (w 0x248445b892d0fce 0x25ec0268a6d19ee 0xa2e3b68a5b0082 0x11542478437160d))) (q (q (w 0x248445b828b0116 0xce450a80b719ee 0x134536809714b6 0x57c0628a770eda) (w 0xf2a04bc1b30e2e 0x2de3c9856f091a 0x6a2062c5eb145d 0x442f58c990b6e)) (q (w 0x57e08a83fd1166 0x45406288b30015 0x3160c180f502be 0x24b44908b1b0829) (w 0x28bc2f5800e82bf 0x3d406281151166 0x1e7400740c58306 0x1cea0d4c7030d8a)))) (q (q (q (w 0x13f45458a831f12 0x2f8c0d48b990a2a 0x242a0d4c79d001e 0x6a438080230282) (w 0x52437d827b09ae 0xb0413484a10a9a 0x21c43f38b1b1f7e 0xd442f6892d1242)) (q (w 0x13f42f08087148a 0x526541866b0692 0x21c27e82850d41 0x26fc13485d88353) (w 0x21c44c48d130582 0x26944968ff31d22 0xd2433581490bda 0x1df4541808709fa))) (q (q (w 0x5260d48a2306a2 0x66e27e87030335 0x2a2c0a485630029 0x6620a4c0830336) (w 0xa0402982db049a 0xfa409a84408337 0x19402a805102f2 0x24b4410819b0582)) (q (w 0x291c30d87870e86 0xaea0d9c0490a62 0x6cc12a819900a6 0x5451189370406) (w 0x2622029c3490c6e 0xfa42b38441026a 0x9a402e80610a9a 0xbc22041b39446))))) (q (q (q (q (w 0x1444c4896507d2 0xb0404280550102 0x17b449688710366 0x1dc433b80df1446) (w 0x6ce2eb83c280a3 0x2c2416089bf04d2 0x24845d382d7010a 0x111c160427b8bda)) (q (w 0x10dc13d8a23050a 0x14633b80510046 0x26fc0178d0312c9 0x4241da89a51a26) (w 0x24b43f382ef1686 0x1dc433b87790f0e 0xd24028805284f7 0x296433b87790c86))) (q (q (w 0x1463e187c70292 0xfa40d6805b0401 0x3fac1a6815b0f36 0x344df85a90882) (w 0xf8c122834280a7 0x291467e827b0206 0x16e09a8779152a 0x16642cf832f0c11)) (q (w 0x103c23284630a86 0x263441a89110492 0x16c49b8223134a 0x21c44748b1b11c2) (w 0x24b449189211256 0xb3c07f801912ca 0x4d41b2802f0f0e 0x1de41a48a450416)))) (q (q (q (w 0x262200cc6170cee 0x288c00c815b8ace 0x6601e853101be 0x111c15c82f504cd) (w 0x204c511830f050a 0x8c00a84370bae 0x190c1a480070032 0x2a0c0a48a590cee)) (q (w 0x5c44b24019948e 0x2694101821b0212 0x3dcc00a83f91312 0x644df80531612) (w 0x19dc0288601148e 0x52452c83490ef2 0x7a00cc7c30f8e 0x1ce42c882f900aa))) (q (q (w 0x1e5c32382890ca6 0xd2400c8a8b0e06 0x310c6d340198f86 0x9a453e40518e06) (w 0x11446228a23193e 0x1d7c3cc85f909c6 0x8c2eb87b9031e 0x7643cb8a830e06)) (q (w 0x82c09a881a80ab 0x288c2b389890a8e 0x151454182690522 0x1c0c02a8453188a) (w 0x14434d8a590f2e 0x3f541da83b680ab 0x160a0a4c2d70a1a 0x1f9c0a4817182d2))))))))) (q (q (q (q (q (q (q (q (w 0x3d045118397125a 0x14c01187b90ec6 0x14434d8055137e 0x1c0c3cb8b831506) (w 0x116c02440518f0a 0xe5c490815f1636 0x5ba024c76f152a 0x56467b89211636)) (q (w 0x1563b780491446 0x181c0a18e151c19 0x50e21b81e71702 0x8647958b7f1ec9) (w 0x20845b0814305ae 0x3c496892b094a 0x18dc1a681591c52 0x360c33c87790f86))) (q (q (w 0x1f642e785808287 0x14341dd85ec8293 0x10dc0a18a230f5a 0x154541808314b2) (w 0x1f1c4df80530046 0x6433c87c3148a 0x24847a6839880a7 0x204c7148a231caa)) (q (w 0x19e43bc82d70a1a 0x8c6e384370bae 0x17c418d800e80ab 0x2dd421789e107d2) (w 0x2d841ef89a51122 0x3ac08581090256 0x3e34167892b01fe 0xf452287711c52)))) (q (q (q (w 0x1faa075c07d1506 0x152416788170e8e 0x18dc5118271026a 0x1de4105807d01d6) (w 0x56c52c81d90cf2 0x2a0c0418a5900aa 0x1445458007001a 0x45c4828d2e81d7)) (q (w 0x12bc70a813f07be 0x15ac41088470fce 0x271467b8241125a 0x15140ad85470416) (w 0x1dbc30e803d148a 0x5bc05184068287 0x12416b8a231caa 0x50c0118055003a))) (q (q (w 0x19e402980eb0c3a 0x640288a8b0ef2 0x1f0c3e3800d000e 0x380a00cc097018a) (w 0x24b43f3816f06be 0x33dc4908b1b116e 0x10dc67540518ee2 0x144541808314b2)) (q (w 0x3f2c511830f076a 0x22dc33c86430bae 0x1463b88cf71242 0x53479582950731) (w 0x248421b814880a7 0x29640418a8280ab 0x14c51180550092 0x19e467b8051137e))))) (q (q (q (q (w 0x1ee2028c7710c86 0x1b14029cc790f32 0x1565c187031c66 0x26941da822107ed) (w 0x2a541a8859d1c06 0x28e3f3850d05ae 0x33cc56c825f07f1 0x24b40518a2300de)) (q (w 0x13743478e291506 0x1c0c5c1805514b2 0xb5c28680511516 0x117c2c140518ef6) (w 0x8c02881690f0a 0x1f0c06280190f8e 0xd4c68b4055812e 0x45c5ea8d5903be))) (q (q (w 0x2714252856b027e 0xd340458c790482 0x349c4df8a231b06 0x211c522801d0092) (w 0x248458d892d0fce 0x1a143bd8a470f0e 0x7652c80831506 0x1bc28f88731445)) (q (w 0x1c0c362869b16b2 0x24b4410801d1516 0x2a0c52386850f0e 0x14402a8a590106) (w 0x643e380230ef6 0x7604b87c3018a 0x4ac024c4410535 0x2a543b886290d26)))) (q (q (q (w 0xb7c138877908be 0x211c6db83070952 0x1a3c4908b1b00fa 0x134a028c92d10e2) (w 0xe941bf405583b2 0x16a4036808b8ec6 0x1441848055137e 0x208442384a90472)) (q (w 0x56c545845f125a 0x16a412d808a80a3 0x152045c1d900da 0x22c4df85d91562) (w 0x38a43a38a470612 0x117c138805119ee 0x1460ad8a8b0ef2 0x38a422a8559079d))) (q (q (w 0x2714541408b8ef2 0x171c022840f084a 0x17c42f589a518f2 0x3fc1e78d050212) (w 0x82c2a4817b0256 0x122051ca8b137e 0x208405181d902ba 0x144511808b125a)) (q (w 0x117c545815b00fa 0x1ee43b1839480a3 0x9a440d408b8e06 0x262462287cb0416) (w 0x22c09581510aba 0x4440c78a830882 0x1762045c7030a8a 0x2abc3a38a470896)))))) (q (q (q (q (q (w 0x1541058817059e 0x1a3c22f807d0efa 0x288c0f6815b026a 0x7416280510116) (w 0x25c06287c30f8e 0x16c1b2401d8032 0x24b443887710416 0x9ec12387791b9e)) (q (w 0x4ac1cf89a480a3 0x1444df80491fd6 0x29646e78ebb01ea 0x271a028c7790f86) (w 0xe7c084812b1786 0x1c2c13f8cf280ab 0xed402a89a480b7 0x288c02d830f1816))) (q (q (w 0x2a0c545877900a2 0x199c300864709fa 0xc52028c3490f86 0x154045ce6d0106) (w 0xed46058779134a 0x1bc187805b1516 0x3d42b1804880ab 0x1f0c095813d026a)) (q (w 0x20c1658a828093 0x259411c807914b2 0x23a46058d03003e 0x269403282770fce) (w 0xb3c08d892d1246 0xa640458dcf073e 0x1bec38587031516 0x288c3be87710692)))) (q (q (q (w 0x368c029401f80aa 0xd2400f873d17c6 0x302c3858be2803f 0x360c0cf860318f2) (w 0xfac10589a5137e 0x288c024801f041e 0x5a41a4805100aa 0x1f0c0628019003a)) (q (w 0x156405e401f812e 0x17ac39181ab04a6 0x16340368c99091a 0xfcc1be80cb074a) (w 0x1f0c00f8309002a 0x31400e83490032 0x14743f9401f812e 0x1462b380f48093))) (q (q (w 0x142029c01d0605 0x24ac5b0846d086e 0x33b40a58a230bda 0x194046809107fa) (w 0x1463e18a591516 0x10dc2078c1717a5 0x8c08e803b0bae 0x100c2b383fd19da)) (q (w 0xae413482990296 0x13f45458a5900a2 0x26fc3e386670c8e 0xd247f980491612) (w 0x22c028403b8f86 0x66439c80950e06 0x1f0c17e82fb0076 0x3f41fe403b8692))))) (q (q (q (q (w 0x6640c0808d02fa 0x2560bf81f480ab 0x13f402882b90532 0xea402a86670c8e) (w 0xec16d83f90756 0xee1a48ff30092 0x269c511849b0bd9 0x8e43b886670562)) (q (w 0x14414c82c080ab 0xb6c02a83f9012a 0x2d74576808b076a 0xbd41a48ff30092) (w 0x7c28689890076 0x3140298019003a 0x26242bd80970f86 0x31404b87c3003e))) (q (q (w 0x7601a81d48033 0x7e32382831541 0x2b0201ac4fd1dc1 0x28bc2ea85eb0646) (w 0x15640fa403b9e0e 0x3da028ca2f07ae 0x2b043d784bf0792 0x14e3c9859b132a)) (q (w 0x14c02acf070ba9 0x1c7430240958a62 0x9047108ac08147 0xd6c78380510baa) (w 0x2a1c30d876b012a 0x14c401d8a7f0146 0x6460181f90f26 0xab200cc0970f8e)))) (q (q (q (w 0x25639b873b1b56 0x640c1856101e9 0x1b941a0873e812f 0x158400c40bd8c02) (w 0x3ae2bb8018818b 0x7a423686c30c15 0x2c6c41e8b6111a6 0x248449588e9116e)) (q (w 0x185c33b84371246 0x3f62b9801881ef 0x319a08bc6911279 0x25c268411b9eba) (w 0x1c4419e82da823b 0x1eec3de83f70f36 0x253419e83f2827f 0x1ef43cd871105b6))) (q (q (w 0x25c7e441438f76 0x9742148ca08293 0x3aec511414d8de2 0x3aec50f41519516) (w 0x373c0a887c1150e 0x52406280f50856 0x31cc08e809701d6 0x30f45d3878682a3)) (q (w 0x1f043b68a87143e 0x158407a842b002a 0x640a880b90292 0x288a0a8cc73012e) (w 0xfe20acca8b0f5a 0x2b244b2815b868e 0x17ec4d281c10086 0x233a0afc0970032))))))) (q (q (q (q (q (q (w 0x8441a7875b184a 0x57c3e08a871342 0x248441087e7116e 0x642738dcf125a) (w 0x15a410f8cb282bf 0xdac06e83cf0c6e 0x642bb814902be 0x1a5a0afc42b01ea)) (q (w 0x19247e78a830c2a 0x103c38d87211596 0x2a2c21b8b81152e 0x24b442380971536) (w 0x24ac5b089211636 0x1a7c2dd8ffa82df 0x1d7c3b08b3f0c7a 0x301409b89ba82fb))) (q (q (w 0x103c53f817d181a 0x2a1c61e8b8101ee 0x2d842c4816f0f82 0x1dc471489211256) (w 0xaf407a842b0706 0x15dc0a4807d0f0a 0x6404b856102be 0x5be08e8c7302a2)) (q (w 0x123c101876d059d 0x1f40b780dd002a 0x10ac0af85770292 0x6463981510ac2) (w 0x2f1a06ec11d012e 0x4fc3b084b7076a 0x5462dd87bb0c26 0x248445b814704f1)))) (q (q (q (w 0x4f42a68d5f061a 0x57e2f6892d10e2 0x80c1138d411349 0x5240af85cf02a2) (w 0x187c6e686f30aee 0xd4449688210fce 0x6480e8a230bda 0x31407a80dd012e)) (q (w 0x153a0b7c771023a 0x5442e789d509be 0x19f418689a1044e 0x1f9c45b8d5f0a9a) (w 0x24b449088711042 0x1bcc1a887c10ee2 0x4f400c861f1b9a 0x373c0d785ac82a3))) (q (q (w 0x1bcc075814902a2 0x37400c861f1b9a 0x3d43c28b39080a 0x1f0450f811d018a) (w 0x3e7434e415182de 0xbc33385ad0c32 0x37340a185e91376 0x52406e811d0c3e)) (q (w 0x640e389610172 0x543e0876d143e 0x5604b80c502a2 0x7744d28c6b137d) (w 0x4f46af82cf0212 0x52403e8ed702be 0x6404b8a2301d6 0x24b441088710ee2))))) (q (q (q (q (w 0x3d43c28b391c52 0x268463589ba81d7 0x357c179867d07c6 0x287c54680190292) (w 0x1f9c07585770f82 0x38a4496892110e2 0x1e1406280f51672 0x5464d8019023a)) (q (w 0x50e277849481d7 0x3544df8c0d0902 0x326c2dd80c7148e 0x5e476b840d16c2) (w 0x3d409e807d0812 0x5404b8a230ac2 0x2e40a4811d0032 0x373437940c781d6))) (q (q (w 0x37406380d58c3e 0x50c3dd40c78032 0x37c20a1c2030c26 0x14ac2d985430a16) (w 0x15444dd84310a52 0x50c2e785e90a9e 0x17ec06a84a50b76 0x2d8476b80ff151a)) (q (w 0x24ac1678821116e 0x1e1c09e892d1242 0x2ce43e0876d143e 0x1f42b080f5018e) (w 0x326c07580b90292 0x643c28405002a 0x30b200ac0dd023a 0xd8416d87bb067a)))) (q (q (q (w 0x31e1d08cf50ec6 0x64167814302ed 0x2c9c28c80d081d7 0xe6c4df80d18902) (w 0x1d8c075812b026e 0x642dd80970f76 0x304c3ee41438ef6 0x26fc000c85d0002)) (q (w 0x2a540a185cf0bd2 0x12941c180970032 0x208403e87710b12 0x248445b892d108e) (w 0x1dec714892b16c2 0xe6c06889ba8287 0x3ac3b1812b026e 0x1dec2bb81490f76))) (q (q (w 0x642dd856101ea 0x17a400089ba81a3 0x1f0454680d10b9e 0x211c45b8b610286) (w 0x24b4490892b1042 0x326c03e85891c52 0xe0c3218771018e 0x15dc0a484a50c3e)) (q (w 0x158407a877b023a 0x6400a80dd01aa 0x1b3c14983fc8003 0x18dc1ad8cf5129a) (w 0x606e80150002 0x2c008800f0025 0x34611386ca802b 0x2a2c4bf867d133d)))))) (q (q (q (q (q (w 0x67c1088e2481bb 0x9a409588250eb2 0x1bec632871f1396 0x178c6d087bd075e) (w 0x128c00a88310b62 0x286407b8437142e 0x1c5c51189711422 0x24b43f38d67080a)) (q (w 0x3d43c389211636 0x6404b80010aee 0x3ae062842b0ee2 0xed41e282dd0041) (w 0x3bc4723819f034e 0xe1c38f8abf198a 0xd444bb8437139a 0x8658d88b71016))) (q (q (w 0x265c08ec2271dcd 0x8475d8a590cfa 0x24843b88349012e 0x368449687e710e2) (w 0x1bec6a288310b62 0x359c00a85e30f7a 0x372010c0190002 0x178c6a28021023a)) (q (w 0x359c1a48097002a 0x24b43f380190002 0x25dc33e89968043 0x1bec38f843714b2) (w 0x25c00c87bd01a2 0x6c77541438002 0x10dc2958a5112ee 0x173c57e854f0aa2)))) (q (q (q (w 0x24b43f388210286 0x1dc43c38921116e 0xfe20a1c4a506a2 0x3bc40a180dd044e) (w 0x842dd85170902 0x1e1c49687e701d6 0x3d41a4842b080a 0x42bb8771018a)) (q (w 0x3a32010c019012e 0x4242728203041a 0xefc04f8677027a 0x80c6ab895c813f) (w 0x4240ca84e500f2 0x27c527897f027a 0x351408e901b077e 0xd4400a85b10bc6))) (q (q (w 0x22c7b48eb30946 0x3d41a48d670042 0x25c0008577018a 0x1e46da40218032) (w 0x293c4bf89b912ba 0x25343078d448117 0x41a483f307f2 0xaea010c0210032)) (q (w 0x10c4c9409f8336 0x16142f185b508ba 0x286c20287170bf6 0x1d7c1c88c0481d7) (w 0x542dd80b30902 0x129c27786c301d6 0x2e0450b846d081e 0x286407b807d086e))))) (q (q (q (q (w 0x25c51189711422 0x24b441084050e2e 0x2d844908b1b116e 0x42bb87871256) (w 0x8461c877101ea 0x3ae062842b0032 0x50e4bf83db12ed 0xbcc0cf83e31371)) (q (w 0x2a2c5428a4f01ba 0x1bec0a188a71abe 0x21c404b85e30f7a 0x248458d892d0fce) (w 0x30e43b885770f0e 0x108c17940dd8032 0x293c4bf89b90287 0x3bc45ee8a8b150a))) (q (q (w 0x542dd85170902 0x21c43f380eb01ba 0x15dc3c3892d1242 0x3d400080971ace) (w 0x30e400c80c50856 0x2e1200ac7710042 0x16c42f18fc701fe 0x217422e40dd881e)) (q (w 0x12044d683910b66 0x1b0c06e8e5d0b76 0x2e0454b84a709de 0x208445b8b1b16c2) (w 0x24b4490892b01ee 0x28643b68cf7086e 0x286c51189711422 0x438b80970bf6)))) (q (q (q (w 0x30e400c842b080a 0x3d400a80b90042 0x17a477840dd818a 0x9c421b858f0fb2) (w 0x644bf89771b2e 0x1bec73f40eb9872 0x359c3d680691e62 0x3de09e80190002)) (q (w 0x35143de82030599 0x1f42d885e3059e 0x2a2c5278e710eda 0x359c61c809701ee) (w 0x3ac09e80190002 0x173c61840f78172 0x1bec3b687bd0f0e 0x1eb40348a591362))) (q (q (w 0xfda034c13d012e 0x8141a5899f0196 0xbc167895d0406 0x293c4dc876d00fa) (w 0x145c24080691516 0x3ac09e80f70b76 0x404b8d6701ba 0x8461c80190856)) (q (w 0x31407a80150172 0x3c00583fc802b 0x2f8c287800b8022 0x3c7432383491022) (w 0x145c0df400f8e06 0x1e6c41b8c2c8023 0x54010c18f15da 0x36aa00ac0010032)))))))) (q (w 0x1c2c5f1873b0dc6 0xdf41b5894d106e 0x19c1ef402f82ae 0x226c013849108d6) (w 0x1c7c47a85db0bba 0x25f421b8c650ae2 0x25fc4b3894315be 0x13c2311302))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107765881),(1,93702598165064096694992915),(2,2040039),(5,14631420108),(7,132506655137832),(8,8892402623948134940845),(9,80273342496821),(10,13423263865),(11,1080973870121099336),(12,1835129),(13,762655693287050616750425161733),(14,41709335863394957172044573948503031941),(15,1085494518957334568),(16,16175128801),(17,14362214486),(19,426166457110740342430445764933264807816061500943484506402272400407894684371959826),(20,1085494519158644788),(21,1035953823477768312),(22,5030594722125334740207542342983688),(23,614091105752619533099993587764),(24,7674638256168252833927),(25,4787215711312213236697871264686121),(26,8892393605753495486504),(29,139104328917207),(31,125906028175412),(32,123155570753623),(33,10330505473189151449105),(34,120960709066900),(35,16980385975),(36,1135039608993841205),(38,132506655129696),(40,139102650818600),(41,76473413554725650505023670),(42,16980508893),(43,122607224676495),(45,132503433502760),(47,125909182554232),(49,59848285179029953738506375),(54,132505580961951),(55,132506722295991),(56,18135842833758628912242693),(57,10330505473188882989061),(63,178283314408939000453610389508),(64,79723788034088),(65,16175112393),(66,84121834545192),(67,110510113611816),(68,79723788017704),(69,693315942613850076918548578326),(70,84121834528808),(71,110510113595432),(72,84122371432488),(73,110510650499112),(74,5030634340744343984657919081251002),(75,2072697),(76,7379382251952721133609),(78,125906027847732),(79,70124560519167615516966952),(80,1783485376896278532),(81,139104328933591),(88,11007139892),(89,4888627759330656110301540145078313),(90,15503966380),(91,139104395829300),(92,1253428),(93,139104932773974),(94,1085493418237730856),(95,9335137998563494568081),(96,99135754568056224505602065),(97,8892235975917911023656),(99,127008694001704),(101,12684861492),(102,139103522947124),(103,95118494408756),(104,1085491220154261661),(106,131956899324108),(107,136347025940567),(108,132506050617501),(111,118209782013992),(118,16710696984),(119,103374594950229797806350343),(120,130869245464505973024653331),(121,1117003216560463969),(122,14362288214),(125,309511306171778702873188311060),(126,1646713),(130,37782510923150869070585881),(134,1085494519158989007),(135,846774596413063205),(136,132506655170743),(137,53198639737299335484858408),(138,139104395911375),(139,8892402627248280838349),(140,10000425012),(141,17879282284589851341294028131688178508545904571088041083740185),(142,123706870710429),(143,1818784),(144,86321663090740),(146,10537312308),(147,10000310324),(148,1117015860944183383),(150,14647012049144898576388),(151,250085952787434856848308748308),(156,20771337619650504671431755893536186393),(159,1040453572331044904),(160,14647106643980540108804),(161,4605525884809369043811123131964265614845141017),(163,12617996332615961337863),(165,12282175635),(166,1130529414310109317),(167,13134644792563942072388),(170,1607802660835196936),(172,623991299749632836744430034969),(173,10738606120),(176,4503227309703474807797720865194118),(178,18135842811234582790307848),(181,132506251943988),(182,126457260597391),(184,1117015867253129241),(193,2072663),(194,9335137989766126428338),(195,1117024657372807265),(197,1022563257273840241868556894227),(199,16175128798),(201,16175186097),(202,37780887443024900887068680),(203,544759510679549845812714553484),(204,1044931881580167208),(208,1117024657037074519),(209,1117015867252473969),(210,136354811420792),(212,1085478023396909096),(216,136352931709024),(217,15237447501880391680031),(219,80273342496888),(221,75564800543957035869511829),(222,72845344589564887233036424),(224,36573843357952170841579545),(226,277331515718263861816842534956),(227,15100682292),(228,6937277362911205783907758458003481),(229,6494042134049633394728),(230,1117015317564457080),(232,12618036865012607639574),(233,1121528813736009892),(243,99135754491495030974652441),(245,262463237633895815541051154436),(247,1080990367828746281),(250,100616857894952),(251,932333094467485846),(255,102266461061160),(264,11363757328498918924313),(266,5030552625516973389041000359534712),(270,7564011834922329342097),(274,8892344075504718160017),(276,1121528813399605344),(277,1013410529593393224),(280,548888),(281,8892371075659052679208),(282,139104395829405),(283,16980517053),(289,1085480220675416200),(293,1017928976788996268),(294,95118829191208),(295,95118829854760),(296,125905692565544),(297,90718635196456),(298,125905154768936),(299,107599010100150317097590829),(300,130857387212871),(303,100617260638361),(304,8458074322377402419131193340895253),(305,1026915284114505769),(306,1135017064844238920),(307,1026915284114505781),(311,20771479608898340068388040859938267161),(318,8053940326),(319,100617059360808),(320,96218475716648),(321,127005338427432),(322,100616522227752),(323,127005875298344),(327,138555176222792),(329,103366039478324),(330,1035923583015108649),(331,1035927981061619753),(335,16710942744),(336,1135044002879119384),(337,35667259745789626152296489),(338,3910993502291873857566),(339,12013690932),(341,131951932645510),(343,132506654793888),(345,128104984272936),(346,6653244428708837631189820144926745),(347,128104178720808),(348,792724804889280552),(349,1044931881714614312),(351,1044926384022028328),(353,250085953045702788528489005064),(355,3813588059840100953665745122611838131057639428),(356,99135754568063921825587208),(359,299617157098853675141968347144),(360,106389051217826614702506001),(364,1080973871396167761),(365,12483674284),(369,12618104419007622406166),(370,107598678058756990325628973),(371,6937198167393267421107041014636569),(372,3456759802610970293228846808983953707041439748),(373,2150190453584401461496005454520324),(374,126457260597399),(376,16711024712),(377,562197647966791730944219014152751562432537),(383,2072801),(385,16174776360),(386,89464237222577361268318233),(389,136354877857879),(391,132506587726007),(392,8449599697538193670292),(393,16107044936),(396,3457034754419874204058988976873740450589384729),(397,69219046921740840957354132),(399,846825948168123464490605592598),(402,115156272266314690425823330),(403,14610298719827592028177),(408,11879702568),(409,132501822709800),(410,990910129280098437),(413,72845455265533977341075592),(414,11879686184),(415,99135754568056224639950865),(419,11879456808),(420,16174686248),(422,1794207),(429,12282388532),(430,12550823988),(435,1139542662422102068),(437,103916130172968),(441,1139543212245614780),(442,1085495069049020623),(443,103914923008052),(444,97867541938228),(445,103366039601204),(447,846774597487591476),(448,103365100077108),(452,1396149973036613654),(453,1080930438539386967),(462,37780887443024900887027720),(465,28412966809694823700963348),(466,12684992564),(467,881451091183166767883663024196),(472,76171219038349435975631013),(473,14362271799),(475,11363649245956488470569),(481,15237433991081509568543),(485,139100905914420),(486,1139543211641258141),(487,12282150964),(488,97868145918004),(489,138001326964788),(494,127008962437172),(495,1842008532686258180),(499,1085478022256066600),(500,122060220711062),(501,9297843639466133823521),(502,1135037413527888044),(503,8781501455633728413838),(504,1032474637598514404287347662873),(510,9798992004),(512,484618917385840316845448570179328858570756),(513,11812413585),(514,1491011),(524,1459221259950268420),(527,1085495068914720932),(529,11437373171306787676191),(531,131407143215261),(533,126458199482487),(534,1026932878649892996),(540,10268672052),(543,3837386685925652897799),(545,1085495067304075437),(546,12282208308),(547,12282044551),(548,9150242665829321605160),(551,287234733911821991750637297705),(554,16175054900),(555,963883583378350214),(556,1035941177416278150),(560,31435650370187261385031688),(563,1031427681042202664),(568,117658012811350),(570,2150158270771006118239077379776518),(573,1117019159009239113),(574,16712081448),(575,16174989398),(576,123709823778975),(577,1139547059999326328),(579,67404366753543919485247561),(580,1085494517279801510),(581,89464348029139843910148101),(582,16779190447),(583,12281348119),(584,15053020595190753755202),(588,8523413684433733386406),(591,12483551377),(593,1085493419378843688),(596,89464311009554755215458329),(598,138555176222744),(600,18740379517029239962648584),(602,126035128835749417312296977),(604,9298167940976811319452),(608,564567156582745544206926979124),(615,15237402456538739040278),(620,257506036793989630105254789128),(621,108208084695977158584754249),(622,1085494519158980808),(626,309503145738019844644566908948),(627,131956496326813),(630,131402243891334),(635,257506036793989633953746812936),(638,132506789158952),(643,16980582614),(654,1135011021691519029),(657,250085952787434856848778534932),(663,1387177408666705956),(665,1085494519159013581),(668,1459210814321369092),(669,139100503048244),(675,8412152194057900466201),(679,1540282755446259734),(682,1286289),(687,8191322758108935544991),(694,33249260523596731722121289),(696,55314923752185818608492617),(704,124825391327875845084078121),(709,170159794741748499914795756004939950899208),(714,138554371768461),(715,31132533327436932286980103),(717,16980344884),(721,14899667094),(729,10330361345906179227665),(734,30528070408622418444886021),(736,14647043593583743614985),(737,16980090932),(741,136904835899432),(744,2535449769885858562826891715330068),(751,1135039061854789718),(752,1085495067438293168),(761,6287839163020111044943508718927876),(766,126035128849273411609174061),(768,132506789388328),(769,132503768916113),(776,124825428261896389149319193),(781,15436906723),(783,15503990991),(789,99136086636478846428848196),(790,128108608659496),(794,10671497268),(795,12282028084),(796,15100936337),(802,124825465155388385798840342),(803,132506789404712),(808,10330316308810393894920),(809,76171219011327288455594156),(810,1134990676565172248),(813,8855486620552901754921),(846,8560320698773867495464),(847,70126147164355527891656745),(848,1085495064686297128),(849,127558717841460),(853,8892362092100639424552),(855,232759023736076106535358636052),(856,16174546984),(859,1265563178176503830),(866,132506654974153),(868,9297978754047796494389),(871,12617670708),(878,13429734148748914294828),(884,1261025489527685125),(887,31435871731111196889522201),(890,100616052646038),(891,1135039063399170220),(894,279808000370424893023302664236),(895,71334740861516989099909265),(896,1648379043718479918),(898,72544109497576520995094580),(902,8449626711987856973876),(903,702645114753835061),(905,812122821762865142198591365145),(906,1080995317645164718),(911,124825649627337670324174870),(913,137999716352052),(918,16175145137),(928,232759023736076107084845989908),(929,124258908332084),(932,1540298698364862486),(934,9150670547930928717944),(966,126035128804232467466305562),(967,1121513963348959318),(968,12618036868861838114889),(974,15973703895),(982,3800421132487614603289),(984,881506399244266231986032812052),(985,11363757328498919055401),(987,255046177048793809618980880415),(991,93091567993669817861349381),(998,1751936540138848260),(999,3481897),(1001,1787965337157812228),(1002,15237433991081509568534),(1003,124824616366432827151122451),(1006,12617996332615759814681),(1007,1035927981531652233),(1008,84628386433217748785111057),(1009,2292169798806289013269453636509704),(1010,3514653),(1011,3547445),(1012,15827698258648691277843),(1015,287220224957082512602662354964),(1017,16174776495),(1018,257522661221262924919569956886),(1019,137451571462316),(1022,3481873),(1023,3514641),(1025,1751958533056086060),(1026,1769972931565568044),(1027,14352044320389790793794),(1029,108211478896886720403791879),(1030,15975065032461302022161),(1037,250085952787394322802864758806),(1039,3514649),(1040,3547417),(1042,963870386418819095),(1044,3416349),(1045,257506036793998641153001570312),(1046,3547421),(1048,14161658060),(1049,8265145769249180598430),(1051,16174760113),(1053,3252519),(1057,2433305),(1059,3547433),(1060,14942340130748496445506),(1062,1783483730447679532),(1065,1842030525603495980),(1069,909407),(1070,12618104421206980812825),(1075,115154169283443240294711316),(1080,3547447),(1082,15348127970173423058976),(1087,108202698242201285109932073),(1089,15101034653),(1092,591802740230241978953385951254),(1094,3285317),(1097,1080963974516449334),(1099,1135039059707306038),(1103,3481929),(1108,14610298737421724516418),(1113,16980517069),(1115,3383639),(1118,3514711),(1127,12618036865013211799574),(1129,107599010100150317097787465),(1131,72845455265533977341075596),(1136,3514721),(1140,3416421),(1142,3481957),(1143,1080981566702493782),(1145,255046176679795866753950859272),(1147,3481959),(1158,1085491220020060320),(1163,4523492377869821477881241731743884),(1164,84931208287543697500405808),(1166,126037490032514844821200937),(1175,1022572628441514906268260155414),(1177,1117012568181407864),(1178,3416445),(1179,16174546996),(1187,1067478469435760772),(1190,12685000756),(1193,107602515179684354985713700),(1205,13134545706772720951337),(1217,250093206342352544623625445398),(1221,257515709381291294091886362632),(1222,14942159953224739758086),(1226,9335178533160573698252),(1249,900803498021822473),(1252,12618036865012607426579),(1254,13208364209366677250121),(1258,12618104422856248205331),(1264,120410953269398),(1286,100616455241875),(1303,2072798),(1313,1116972980930379896),(1315,138553766912117),(1321,1765472634030112814),(1361,28412966809682178847457288),(1362,3579060201952221798408),(1363,12618009843414641926169),(1364,2810185),(1367,3383607),(1369,292172589650934328110566522900),(1372,2393557092255444932944096265420817),(1373,1540282755446104086),(1378,262470492037476332793191841836),(1383,10268639304),(1385,8053653528),(1386,16980345020),(1387,1116981226327769118),(1388,128108608250023),(1390,122608969900183),(1396,16778977439),(1398,16779190503),(1401,12281241623),(1403,42041297754332823351920070234126581768),(1410,9150598490336890331256),(1412,11812462745),(1414,881506399096678753204311326725),(1415,3416373),(1421,3383655),(1423,255046176163273525740431646761),(1425,18135842811238431282331656),(1427,123705729663118),(1428,703187724824897537175839735820),(1433,1017933926738911410),(1436,136353804632183),(1438,2150190453584585897409895756611588),(1441,11363716799950899028004),(1450,11812470845),(1451,1026875692635357200),(1454,16845750444),(1455,28412966809694825110355993),(1456,3514697),(1457,63143218449827566906698596972170543164),(1458,11812462749),(1460,76171219038349435975631020),(1463,16980517024),(1466,812186592599971412728172576772),(1470,99136086640987943144570948),(1472,99135717629532080812924953),(1473,16175128753),(1477,2924873),(1478,1044962122310688903),(1479,33853833920188962826453008),(1481,2109568691251538281200733216997384),(1482,13208332683068834390054),(1484,1085493418036633776),(1486,10330505459994743455761),(1489,6937173413731375961323562964074583),(1495,1035950523533221990),(1497,812155164439587352626661474312),(1498,8052809885368284702762095335383058),(1503,7674638256168252850185),(1504,257515709381291294091886379016),(1508,89464237222577360865640473),(1510,100615985537171),(1517,138555176222816),(1519,126034501659974902866935813),(1521,1085498367650930864),(1522,113260906135695),(1523,106691540967680800759291942),(1524,89464679944432381115809817),(1530,136354542321736),(1533,963857191877664901),(1536,9150553435095270719608),(1538,124830814715678308998627350),(1541,12685000861),(1542,16779059359),(1543,272378244514514778272773226518),(1544,2072817),(1547,124825428261900238379884582),(1550,16174547101),(1551,940872213290279999756806357052),(1554,12282380311),(1555,138003474841748),(1557,127005875388591),(1559,108203214755541699262930991),(1563,1135043461646319713),(1564,1035937873579024425),(1566,8855401035659521876039),(1570,130857387475110),(1573,99136086640974748669124625),(1577,8892402626148500578480),(1585,9150485859658302169097),(1586,886400735498763035596462563366),(1587,3813588059840100953665745196412329075820142596),(1591,131403921899695),(1595,66497856797758229383905413),(1597,138004749852849),(1598,2072671),(1600,123705259655192),(1606,16980091054),(1608,15100919965),(1611,12654934852911363571720),(1612,16175055020),(1614,8855126267699847921694),(1616,1130533264211607716),(1617,14899593388),(1619,1085495065357164625),(1624,8053768216),(1627,12483698833),(1633,16710811672),(1636,118209782366367),(1637,16712081637),(1638,299617157098853683939135242248),(1639,1117018059497611305),(1640,16980304031),(1642,136905304703000),(1643,1139547059596656760),(1648,1080995317645303982),(1649,262463237744553761983627837444),(1652,37222603058978762911321896711393214600),(1657,15973408934),(1660,83571205636120),(1661,10330505466592283009046),(1662,93696104730988573517668377),(1665,132503768899729),(1666,72846267133972642369028230),(1667,2072733),(1669,1135043453593198689),(1673,103365905473693),(1674,272378244514564324466885181462),(1677,31435871731111196889497625),(1678,122058073063596),(1685,15200585535083281694728),(1689,262472305979671133941301526556),(1691,99136086640974748803342353),(1692,8486204919017993150497),(1693,119687567288493311217205314),(1696,84628017354219986402648089),(1698,16175055023),(1703,29961965646353279914391515904291907012083186728964),(1710,107598678076772488547999780),(1711,11437373172956055117849),(1715,16175079631),(1719,139104396026044),(1720,1013431975908999325),(1722,139104060407965),(1724,16980590749),(1725,28412966742131483441569812),(1728,15973752991),(1729,16174932127),(1731,886468435344661454830715985993),(1732,1013431976714698909),(1735,10330613570575056158737),(1737,11363757332347545362452),(1738,89464237222577361335427080),(1740,16175055055),(1741,16980344989),(1745,1712335),(1749,9150634525732254580777),(1751,108205022599515166208704582),(1761,2353026940507877404997256078737476),(1763,31133418915280303409061913),(1766,1843419),(1773,131957436235919),(1775,12027736547755672788998),(1778,31133566520765789206003734),(1783,15237433991081509568537),(1789,89464347903039054343864345),(1790,1035941177416278183),(1791,15237474523479968129046),(1792,84931097580054907558871062),(1793,11363649245956354228265),(1799,32702415023542671729326757736682542253991788879876),(1803,136347764326487),(1805,59485224696296771090072243376925253698),(1809,8296352310013454361379438493581316),(1812,13872496543860580065321),(1818,132506050863261),(1819,14905446623357811671084),(1821,402911604467305548626650698080924291088388),(1824,8707908163813708087502),(1830,32702415028987521927355516847590023453765615820804),(1831,11363433064927097757716),(1833,13208945173718608044105),(1839,1117016417478754424),(1847,12617964804669790674951),(1854,122058072907929),(1858,14499438108649850052614),(1864,8892375603998564417693),(1866,10330568523584068886553),(1868,51177326549277879107529656045695811590),(1873,1441825),(1875,9297983259302731743356),(1884,9150409306713055330424),(1889,1117015316825890936),(1890,9150337241971252297848),(1893,257506036793989633953746829320),(1897,1117016417612955768),(1899,84628017435285879810891796),(1900,2048095),(1902,6287839163020074151458660036100118),(1903,9150233644879191466009),(1905,126456051982423),(1907,96768701497501),(1911,15089733919008555704326),(1912,711652309847171095),(1914,240186664672854735527751106568),(1917,9187564042126802657476),(1918,12617769117),(1921,1121528814003601508),(1922,9187527987483609169974),(1923,2072783),(1928,1080995317645164711),(1935,9150666049822886010953),(1947,1085495618804056136),(1950,10330568516987066195975),(1952,1040432131183206535),(1953,1004404982089474194),(1955,16175079581),(1956,31133049917338539434254358),(1957,2109625640724954896877488093446152),(1960,138000991568022),(1972,1035953272043544681),(1977,16174538909),(1978,136902620217416),(1980,35062058741003645136085011),(1983,299617156655902133792211673110),(1984,136901412257846),(1986,16980435164),(1987,12618036868861837647879),(1992,8117414157133615865989),(1994,1130530512345358486),(1996,10330568511489306730504),(1998,125908712800453),(2000,126037785180420023637155881),(2001,3468379739159299039239),(2003,11363757328497979400217),(2004,75566055071188231870718099),(2007,1008928926440464542),(2014,120960977109061),(2017,373889326887302676429458841608),(2021,124825391327875843876003871),(2025,12618397156832027656231),(2028,8892375591354986004653),(2037,132505580855453),(2038,107598678099293235598630980),(2041,11812446361),(2048,8892371100950370828488),(2054,510087820219872651512143593616),(2069,9297807599670575439881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743026 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dfc16780791289 0x103c0b180e9004e 0x1324095805d04d2 0x1bac17d83950726) (w 0x1ef464c87630df6 0x1c5c11585fb0f76 0x145c2408771094a 0x3d46e68d670016)) (q (w 0x8b41018f470856 0x15dc251860f0032 0x37346b3800b0b76 0xfcc1fc8f690032) (w 0x145c01785610946 0x46e68d670016 0x9e00c80150f0a 0x1d7c2dd84250165))) (q (q (w 0x1bac6d5873e80cf 0xbc3dd8c9900ce 0x37346b3800b0a2e 0x267c0e089b880d3) (w 0x1c2c6c3811d12fe 0x36aa059c0190df6 0x1ee4033cbe300ce 0x2c6c03485cf0166)) (q (w 0x30e47148921116e 0x120438b822b004e 0x3d42bb842b0b76 0x2c28b802f0ac2) (w 0x1e140008dcd1ace 0x22a013c019002a 0x9a46c3839b0256 0x173c41088b71636)))) (q (q (q (w 0x1bec4968921199a 0x38a44e18c9906c2 0xd1441b81931872 0x9c19083490696) (w 0x15dc24080f50856 0xbc3b885bb0ac2 0x145c38b822b0f0a 0x546e68d670016)) (q (w 0x2e8a013c0010032 0x92c490828d116e 0x2e0c3bd80110f0e 0x1d843b18a4701ea) (w 0x1a3c2e785e50ebe 0x3c0c78aed022e 0x359c00580270e06 0x6400a822b1b9a))) (q (q (w 0x60008717012e 0x1d6c29587bf18cd 0x3f400040118f22 0x21404680128003) (w 0x560208a5a8027 0x14dc22c8fa902c1 0x6624e84970f32 0x9e187805b1815)) (q (w 0x1e6c017c33d03fd 0x2622020c7bb07ee 0x324202dc9bf0416 0x1a611383f90662) (w 0x1b940cc84790c81 0x2c2f58c9904a2 0x13f41a485e11732 0xd347ec800a810b))))) (q (q (q (q (w 0x1cfa045c5e100da 0x147c04980e10b2a 0x22c04280d3045e 0x21627e83490bc2) (w 0x2c28f85ef045d 0x2da45f1873d18a6 0x24dc4a6870b1a8a 0x32c2e180b90bc2)) (q (w 0x544bd408b874a 0x1e741ba800a802b 0x1e74005408d8e06 0x23204bc115016e) (w 0xd24381864717c6 0x20ec00187d28167 0x48463b837e8007 0xf8c1f2884c816f))) (q (q (w 0xd7459940c58be6 0xe3c1ab82a481bb 0x9a412c40e98712 0x3d605c897081d7) (w 0x25f207bc3510f65 0x1c2c1e540fd8172 0x4204bcd6f012e 0x3c2008c07d0592)) (q (w 0x19415c40f18322 0x25ec32a8984822b 0x80400681ac822f 0x360b682ed08b2) (w 0x32090c08901c1 0x326416a855f1fd6 0x1c240c787bb0f32 0x4d4328400d8f7a)))) (q (q (q (w 0xec30d80528293 0x14c445985c50146 0xf64681405180a2 0x28e13f8c8c80a7) (w 0x54651788b30399 0x1e220abc62d0c75 0x14cc499415f8b96 0x14640054161821a)) (q (w 0x158453a41638a22 0x1ebc3b1818482db 0x1f40aa416f87b2 0x3c443dc415592d6) (w 0x5f61ca83990ec6 0x11d20bfcddb0f79 0x2bda0c0c4330876 0x61652b807d0d0e))) (q (q (w 0x10620c8c33107e5 0x148c52b4025804a 0x83c084834f00a2 0x1dac4ca85631502) (w 0x54401d861b1346 0x14c47c28d9b0f26 0x15944c38a750b3e 0xf1c7a181ce8327)) (q (w 0x241118f91014a 0x64c61b40a58246 0x14920cdc56514ea 0xc0420f84e10152) (w 0x1b9412880bd0e72 0x2a6300834907aa 0xfda05ec7a51645 0x1d9c60582db0376)))))) (q (q (q (q (q (w 0xc44720870b0f6a 0x17ac2f886e317c6 0x18040548c99039a 0x65a054c3490ac6) (w 0xf54057830f0032 0x2cc7f58c9905aa 0x732004c0070012 0x158c0918009066a)) (q (w 0x64c54e85ab1346 0x15940cd859f14ea 0xee41f28ac48013 0x124477784e51566) (w 0x340c6314019826a 0x6427884331782 0xd4409a87810b2e 0xb741ea830f1442))) (q (q (w 0x2a2452b8a411522 0x3fac4de820b0166 0x3bbc1de84e4815f 0x6609a84910032) (w 0x48e032824318c5 0x6421984f11781 0xd4409a87810b2e 0x30040fa41978416)) (q (w 0x73409181971442 0x2a4400480af1932 0x261c2d085a71482 0x2a043368feb137a) (w 0x268c2b18a570152 0x29d40c98a9d0b56 0x66c0598a890b3e 0xf541f940098aca)))) (q (q (q (w 0x3932054cc99068a 0x18541b786fb0e9e 0x32845878b1b0f72 0x1e9440c88170c7e) (w 0x5ec11c823b047e 0xc4454480ff017a 0x2a4421286e302c2 0x295c03e87751482)) (q (w 0x26f4105859f0ac6 0x2be2d589a31fd6 0x12c0c087cf1c75 0x33ec40d8bc1103a) (w 0x40c085824100fa 0x21047d08c26832f 0x29045448e3b15da 0x2e2c0f3419b8482))) (q (q (w 0x4cc0cd81811aba 0x40c3d087a5032e 0x4e405e80ff0216 0x2a440578a810482) (w 0x16842d387751482 0x167c2b18a5700fa 0x268c7f589bd0416 0x13c04c40af8b56)) (q (w 0x29412180ab01c6 0x140c4b182230696 0x17ac2f880af09de 0x295c7f580a9039a) (w 0x261c0048c370ac6 0x64c54e85ab1346 0x13e2b2859f14ea 0x1c0c0468b8317c5))))) (q (q (q (q (w 0x199c33d8a89011b 0x30dc2b18a57009e 0x159453a81930012 0x1bfc4b140098ac2) (w 0x26603c8960809f 0x2960b485451961 0xec4ca40098012 0x662028c79300a2)) (q (w 0x14461b40a9811e 0x29d4685805514ea 0xd463140519532 0x24cc0fd86eb0436) (w 0x360c036834d0312 0x26f40bd81b50bea 0x4ac09a881f0fca 0xefc10887ef10ca))) (q (q (w 0x240a88a9d0eea 0x268c084820f0692 0x28c1f9403586a2 0x574051c39900ab) (w 0x28e1a480a2815f 0x11424187a9017d 0x9fc15c80370072 0x30040448349191a)) (q (w 0x8bc1a483f30146 0xde5b78349015e 0x13f404980550d41 0x17d400640398692) (w 0x3427e80a8801b 0x9fc0db82db049e 0xe643b4836306c2 0xd240ae80df1992)))) (q (q (q (w 0x146c069812080ab 0xbec0e685f1036e 0xe540fa8d0506c6 0x146c05380e08127) (w 0x24ca02bc1cd00ae 0xbec38484ed037a 0x1eec64c87bd0f32 0x24c600808900ae)) (q (w 0x37c0248085045e 0xd2402a83f9061e 0x29d401a8a21006e 0x1440598051130e) (w 0xd411a8cd6806b 0x16e4005403780a2 0x3fac01a40498b8e 0xef4426405580a2))) (q (q (w 0x79430440578772 0x295c631850301b6 0x158c042c9630416 0x340c4018855065a) (w 0x20841f287fd11ca 0xed41dc83bd103a 0x2427281751566 0x4d410587171522)) (q (w 0x2260598a890f02 0xcb416f80571685 0x239467e808507ca 0x20845878aaf0ffa) (w 0x363c40c8817103a 0x4d43ba8a9112c6 0x88c358405794ae 0x3a143e9885700ae))))))) (q (q (q (q (q (q (w 0x40c2b18a570b2e 0x290400480890216 0x1e0410583510e2e 0x1544de80b31512) (w 0xd40288a75130e 0x9a01bc037153a 0xd401b8a210166 0x74216402780a2)) (q (w 0xdcc6ba80451af2 0x7611a85c907b2 0x182201ac21716dd 0x5ec41088e518fa) (w 0x2452b807d0a02 0x158c66889bd0416 0x2a643e28a9d0212 0x341c4d1403794ea))) (q (q (w 0x2a643e28a9d006e 0xde0138a75130e 0x71432784350f99 0x63433d82eb11fa) (w 0x12cc4de8a890dba 0x2a04298800d0222 0x90411f8a210f4e 0x1d3c3aa875906aa)) (q (w 0x3e9c6c981b50372 0x2a743ba83bf0422 0x24d458d8e4f02a2 0x206440b8829161e) (w 0x2452b807d02f6 0x83c38b8a411522 0xdc4d185630212 0x364c38a75004e)))) (q (q (q (w 0x3fc540820b0309 0x742e48373137a 0x29d44c383d9006a 0x760068037004e) (w 0x2c39585c70065 0x1e643848f9d1c82 0x1b943dd87bd0ebe 0xdc00680271932)) (q (w 0x13bc281804e8067 0x18242e386e3084a 0x2401985cf039a 0x3fac4de820b14ae) (w 0x29d44c38037001a 0x1ec2019c82111ca 0x9043438b230f46 0x2c3c47480331502))) (q (q (w 0x295c03e817b1032 0x3fac4de820b004e 0x29d44c38037001a 0x13e2f88d98806b) (w 0xfa43dd8dfd1ea1 0x7342f5831a80a3 0x2884088804f00a2 0xcc67d812b026a)) (q (w 0x26f41058a57004e 0x261c01b800d1fd6 0x12c236403394ea 0x2e3c42685030fa6) (w 0xc146ca8bc90bfa 0x2c3c3e7889f0a5e 0x90403e8819103a 0x78c304404b8d0e))))) (q (q (q (q (w 0x21143ff88e101b6 0x602027c5031b2a 0x11b430484110ba6 0x227c4708e3b0182) (w 0x14bc43188650f9e 0x1f4281804f064e 0x1a1c12081030416 0x42c09681330272)) (q (w 0x12347ca8daa809f 0xd2c6818c0b1d22 0x33ec095804f12c6 0x2a0409c8a210096) (w 0x3fc08581030066 0x3fac4de820b006a 0x2a44004801d153a 0xdc38b80271482))) (q (q (w 0x261c53a8a57001a 0x2605285610ac6 0x22006c3470571 0x19fc53c40098aca) (w 0x5c52c401d8ce6 0x26dc7b9899c802f 0xaec3ef8198804f 0x267c08485228067)) (q (w 0x1f3c5e440359a72 0x104c170881d05d6 0x2c8c27b817b0a46 0xde03e824102aa) (w 0x258c631820d02e5 0x13e70b8a668097 0x17c49940518012 0x4fc21387bc80ab)))) (q (q (q (w 0x17744de4057844e 0x22f400d82c6810b 0x21ac4378b0f103e 0x3d041558c268113) (w 0x30342408763096e 0xda46fd409381aa 0x1f4410884702ee 0x184c6e68162814b)) (q (w 0x6542728c630406 0x299c09e83510212 0x9bc54040a78012 0x268c06a805700be) (w 0x245338a91014e 0x1742053ca571532 0x1ac23440a98212 0x3dc0018245004a))) (q (q (w 0x1f9c44f80731686 0x223445f88bb1042 0x232c464854f1006 0x16bc21884f3118e) (w 0x357c211830d1a66 0xd443ba8089071e 0x1a2001c13d0152 0x357c21183e50632)) (q (w 0x217445f88710fce 0x129405489a30006 0x173c2f48ed3137a 0x288459c813d014e) (w 0x2a645338a911482 0x167c544800914ae 0x152c389400394ea 0xfc40b282c3113a)))))) (q (q (q (q (q (w 0x904346807d0212 0x34cc0498084804b 0x15454080251346 0x295c5488a410b0e) (w 0x187c6e680c70b3e 0x29d454480d5094a 0x2a640048a6701ae 0x258c19582c280d7)) (q (w 0x120402f8b051502 0x1abc4de40859532 0x245338109010a 0x2a02042ca5700fa) (w 0x12dc613408980be 0x38ea057c7bb1b12 0x1f47d181791086 0x21427389a2817b))) (q (q (w 0x373406a806b010b 0x2a244c38003018e 0x29d43d287a10b3e 0x2a640048a6701ae) (w 0x187c72f400380a2 0x2fe004858280d7 0x206440b8b0f05e5 0x299c54880571dae)) (q (w 0x35202bca210012 0x15c07f81d7097a 0x2fc2df82271b12 0xed44c38a570b9e) (w 0x1441df89a30772 0x14ac218801880af 0x82455c8fa3005a 0x2a44520896318c6)))) (q (q (q (w 0x288409e8b3914ae 0x17a44de800914ce 0x2f205fced3094a 0x40c1b4821d1dbe) (w 0x29a060c0ff0216 0x261c2e7805700d6 0x35c53a8a8900a2 0x288454c800914ce)) (q (w 0xc422b8c4480af 0x9bc38883370506 0x220c0558a811816 0x2c1405489a300be) (w 0x3b4c05f89bd045a 0x29c2f485e70bc6 0x295c54c8a9100d6 0x299c4c38a21027a))) (q (q (w 0x220c4d140318012 0x15c01883b5077e 0x35c53a8a8900a2 0xc60048a671532) (w 0x219c4d180ff015d 0x29d43ba87a7004a 0x1a340048a6701ae 0x1b4c2e787bb0f16)) (q (w 0x4dc26c40258482 0x4744de80ff0642 0xefc4d18093015e 0x1545408241004a) (w 0x37342e787bd0e22 0x1f430f8e5f01aa 0x29d454480c70d1a 0x2a640048a6701ae))))) (q (q (q (q (w 0x397c6e68084804b 0x4bc0444055930e 0x22fc55d80c114ae 0x26f41908137014a) (w 0x268c113809307ee 0x9402a83b5077e 0x29040638e5f0d1a 0x187c1c1898714ae)) (q (w 0x35c53a8a8901aa 0xc454c800914ce 0x1472001c0510006 0xfdc15a81130386) (w 0xcc444d80f902ce 0x1c5438f8b2703fa 0x36046d186fb1bb6 0x1e7c4de8ad70902))) (q (q (w 0x19cc21b864300a2 0x28843d6813d1532 0x299c0018a57130e 0x149a012ca750012) (w 0xc66d183f7068e 0x268c38f885f0421 0x946c085bf0df6 0x19cc21b8051137a)) (q (w 0x4f41a88a570006 0x35c53a89871442 0x15654c800914ce 0x18ac07f8fbd1609) (w 0x217c44d8d93056a 0x13bc3de86fb0e3e 0x268c11385bf1ae2 0x2a6433984370152)))) (q (q (q (w 0x24533813d14ae 0x35c4252803080af 0xef44d18ac5044e 0x15c1da83bf0772) (w 0x173c02a85db0bba 0x1eb40288a911482 0x261c21b8d1b04ea 0x28840018a570ce6)) (q (w 0x2453380d714ea 0x17a401240319532 0x8444d185bf137a 0xc418f88bf0fce) (w 0x1444c38003027a 0x35c53a8a2106a2 0x9654c800914ce 0x213402f82451501))) (q (q (w 0x9402b84231da6 0x364c5a181030fa6 0xd1c11183f7076a 0x1cc10882b51346) (w 0x21c441087e7113e 0xc418f88bf1176 0x2a4452080d714ea 0x4f41a880510eea)) (q (w 0x346c13a843f0f5a 0x261c0048a67086e 0xc52b8a990ce6 0x240d140259442) (w 0x54c0d640319532 0x26f456b8b2703fa 0x1eec3cd8dcd0bf6 0x58c65b8bbe80ab)))))))) (q (q (q (q (q (q (q (w 0x205c0258173045a 0x15409b82050e3e 0x299c21b89a30212 0x1e6c6e68a570012) (w 0x139c3de86fb0f76 0x190c4c387bd1bb6 0xc452b8a990ce6 0x33ca02ac0250006)) (q (w 0x27345ca86fb04d2 0x22ec47b802b1502 0x17a476989bd05ce 0x261c01880550b9e) (w 0xc0048a670c86 0x299a001c02514ae 0xa012c0090342 0xe0128a750ae6))) (q (q (w 0xae5ae814d0d3d 0xc62ee81dd0031 0x37fa02ac61902ad 0x364a02bc8170eb6) (w 0x5dc40c8b0f16aa 0x12c02b819480d7 0x2452b8a6718c6 0xd2c31c40578212)) (q (w 0x15e4c3800300ae 0x360c72f85170901 0x360c1a689330b06 0x160a039c0090006) (w 0x22600480858bf6 0x42049c2171dcd 0x2c3c45b889f1a76 0x206440b881d0fa6)))) (q (q (q (w 0x262c0bd823f09f2 0x10dc1df820f1646 0x2963ba867b00fa 0x29e28182131315) (w 0x4032057c4dd1501 0xd2c41b819d03ee 0x2c6c70740bf842e 0x205c3ac823f0476)) (q (w 0x834021839d1646 0xefc084867b00fa 0x268c7b980028087 0x60c54e8a21020a) (w 0x6c40048a67130e 0x23c35040c180e6 0x323475c808f84fe 0x245a051c4fd0146))) (q (q (w 0x131c0fa8ca302a6 0x1d34499873f0886 0x28c28e8d83069a 0xd2427e86b107e6) (w 0x28e06080730006 0x2f34049808f07f9 0x6a41a484fd0146 0x23e06080730006)) (q (w 0x35745da80a11651 0x23b440f87e500ee 0x218c4328b2300e2 0x3de40848fa7077e) (w 0x24e3bb8241041e 0x245338a4100a2 0x2860478a89130e 0x1dc05f812b1d95))))) (q (q (q (q (w 0xc841a589630426 0x84c03b8b228147 0x854613896301fe 0x1ee4024874d0836) (w 0x1c2c6c1834d1d86 0xfdc1da8c0b1a8a 0x90433789870146 0x2f3410b80831502)) (q (w 0x2a0405089a30006 0x30403980030106 0x1ba024c08f1512 0x304024845f1e6e) (w 0x1cc0d8800300e6 0x17240c883cc8093 0x2abc0a1407387b2 0x1b640858bde80ef))) (q (q (w 0x95c21e801905d2 0x202c42e89d504ea 0xf0c3228423154e 0x23a455788b71636) (w 0x82c09b8819102e 0x23e30b83510bae 0x1fc13084ff10e9 0x202c2a885a70db2)) (q (w 0x22dc58d86450392 0x40c37481790bae 0x82c09b808f02ea 0x169c168807e8143) (w 0x5e42eb81c91f0e 0x1fe10581370dd2 0xba41de82451685 0x21c42118d5f07ca)))) (q (q (q (w 0x217c46c807f117e 0x5d437481030142 0x2a043bb8051011e 0x2a4452083510106) (w 0x261c10581370006 0x22422f8049137a 0x24533830b1512 0x2dbc01c822e80ff)) (q (w 0x182201cca9d00e6 0xefc2d587a7194e 0x3a441f940738eea 0x1d4c03989a3011f) (w 0x24d445b88e50aa2 0x4dc40c88171042 0x26f42eb89870416 0x299c185834909fa))) (q (q (w 0x22403f8a210072 0x2400180490bf6 0x30c210826680e7 0xfe40cc822f05ea) (w 0x4240b983f300ca 0x261c10581371346 0xd2427e8a67137a 0x20c00480490bf6)) (q (w 0x10bc04780030112 0x13f44de8987154e 0x240248a670692 0xc044808300e6) (w 0x1a845f28ce88143 0x17841fc809b09de 0x5cc0dc860900ca 0x268c08483bf0b56)))))) (q (q (q (q (q (w 0x175c4c3820b026e 0xd2427e8a67137a 0x1242fd80890072 0x236404780090006) (w 0x28445f88b7105a 0xd2427e808300e6 0xc044807f1442 0x24cc3cc8aec8073)) (q (w 0x22427e86c50bc2 0xe601c80030692 0x4dc4c186b71d29 0x20344b140738bae) (w 0x1b446ae805311e2 0x3a62029c5c91aea 0x35747c38abb0db2 0x2c3c47488b712d6))) (q (q (w 0x9043bb8819102e 0x1cec18e8c0a80ff 0x3942ca834b1a06 0x147c1a5822301ce) (w 0x5e42d9806512c6 0x268c0298a9d00fe 0x1ddc1208f7900e6 0xc54480831502)) (q (w 0x175c4c3820b026e 0x245338049137a 0xe601c808908be 0x268c0418b83011d) (w 0x3cdc4c38a21020a 0x2a74001808908be 0x2453380390306 0x117c01c8f3700de)))) (q (q (q (w 0x2a201cc0030112 0x227c5d94053877e 0x5e4035881d01fe 0x89441884ef18c6) (w 0x16fc48680d11ae2 0x89c52b84370006 0x299c09b80531346 0x2a7402489bd0012)) (q (w 0xe453a898705fe 0x3b4c091802c80e7 0x295c21b800300e6 0x299c09b80531346) (w 0x2a7402489bd0012 0x261c01c8a7505fe 0x95c21182e8805b 0x21c4474810b0206))) (q (q (w 0x9d403586170cda 0x48c54088bf1172 0x3b4c02f82e716be 0x2a445208d710b9e) (w 0x89c52b843706a2 0x299c09b80531346 0x148417f8a9d0012 0x261c016820912c6)) (q (w 0xe453a8049137a 0x36bc1c9402d8006 0x1eec3de87630df6 0x233c18f87570b9e) (w 0x12c40b88b71636 0x3d1c31c89a30212 0xc2c21b802d1442 0x1244de81371512))))) (q (q (q (q (w 0x29d44c3800914ce 0xc1a48a570072 0xe453a8003001e 0x1eb40108a88805b) (w 0x261c0048a671442 0x295c01c8a750006 0x19c2464053805a 0x243408e89330e16)) (q (w 0x89c2df80031b9a 0x2a7454480571346 0x26f409b802d05fe 0x261c0048a670092) (w 0x16ca02bc03914ea 0xd2c4b18611102e 0xc544867b00ae 0x299c02489bd026e))) (q (q (w 0xb452b89870012 0x59412080ae80af 0x4dc0018109077e 0x245338049137a) (w 0xe453a82ff153a 0x261c52b802d00fa 0x2b7424c402d80ae 0x1e6c1ea828d0736)) (q (w 0xfdc08e875f0ec6 0xc38187b9031e 0x268c113805300ae 0x2e0c01c8a75005a) (w 0x6c2001c00300ae 0x1d02001c0030072 0x4dc0848205077e 0x22dc0e8836e805b)))) (q (q (q (w 0x5dc40c8817161e 0xd4413887f48073 0x3bf41988c0a8093 0xccc001405396ca) (w 0x13741d8819880af 0x19e1a486470e06 0x1824281840312c5 0x2a2418f88b711b2)) (q (w 0x19e52b834900ce 0x1d4c323870316c5 0x22dc18f85511512 0x182446d88d9126a) (w 0x52c4b18b390a06 0x81c03380130122 0x1dd43cf80030b56 0x26f42eb8a570692))) (q (q (w 0x15e0048a6700ae 0x268c033c3491fe5 0xa02bc00300ae 0x9402b806b8af6) (w 0x124510405780a2 0x1ce2e7818e8093 0x22dc3ea80eb0a9d 0x1c0c5408e0310be)) (q (w 0xd447a48a8909ba 0x1fe52b800914ce 0x10dc33d8e7d0091 0x299c2e780731512) (w 0xc7a024c0030012 0x140c21b867b192e 0x2e0c4b18a8900f6 0xc0248b090696))))))) (q (q (q (q (q (q (w 0x1260048a6714ae 0x258a039c34b0805 0x22ec44f8073067e 0xc21b867b063e) (w 0x20e0048a6714ae 0x1bc6798ad904bd 0x1c0c03f8a21055e 0x26f42eb80831512)) (q (w 0x2453380030092 0x19ec60b8d2a8093 0x3b0c0c7406f886e 0x117c567407f8d8a) (w 0x9403580488107 0xccc012404980ae 0x199c5f340578006 0x16ac28181990c12))) (q (q (w 0x4c134896305ea 0x100c18789a30406 0xfe40a5839903ea 0x4ac0018a8900ce) (w 0x299c0a28a210bae 0x4a033c3490012 0x19c1198287141a 0x51451080250692)) (q (w 0x295c0288057137a 0x124095800914ce 0x34aa009c06b0006 0x1ec21b867b0b02) (w 0x7ec2e780578a06 0x2e0c4b183ab1512 0x2c241fa834b106e 0xc0a289bd0432)))) (q (q (q (w 0x245338a570256 0x1ae281806e80cf 0x1aa037c67b182d 0x258c2e78a8900f6) (w 0x1d8c13487bb15da 0x28841ca839900e6 0x299c52b802500ce 0x12409580030012)) (q (w 0x4e00180830026 0x173c2eb80d91379 0x88460e80248093 0xc02883bf1346) (w 0x15dc00140138026 0x1e32001c01314ea 0x2a72009c5db031a 0xcf437b402585fe))) (q (q (w 0x2862028c1990c76 0x19e002829f027a 0x1ae00180090a0d 0x1ce6a0813d1c01) (w 0x2a2a03dc0090bbd 0xe8a041c97f020a 0x45c084807310b6 0x140418673086e)) (q (w 0x143e28a8a80e7 0xc2be80728113 0x1cc10782a080e7 0x1ce001806b00f6) (w 0x1cc54d810519a9 0x225c001806b00f6 0x40ac5c9407380d6 0x47c4df812b0436))))) (q (q (q (q (w 0x23e2e785d70b46 0x5f2048c07d1315 0x1bec2748d150256 0x15c43b187bb0f72) (w 0x2a0c30b808f0137 0x244002815f0f8a 0x140421b86730212 0x1952044c0890caa)) (q (w 0x2e4a044c089041e 0x26ec095821b0132 0x173c2eb811f0b46 0x1ee458d8e52811f) (w 0x15c4304876311b2 0x23e0028a87011e 0x1ee43dd851d19c1 0x15c41a3876307e6))) (q (q (w 0x29fc04785ff05b2 0x23e0028a8702be 0xe4098813b0149 0x1e24333808f00fa) (w 0xefc2d58109041e 0x30f44c2877f0eea 0x2a1c51e8a8d1536 0xc00280090112)) (q (w 0x15f4035807b00e6 0x1c543dc40738006 0x127c28e85f7075a 0x269203dc3f5023e) (w 0x1ac03989a10f8a 0x256200bc06b002e 0x1ce101820d02b6 0x1453687ad01f6)))) (q (q (q (w 0x26a044c3bf0212 0x23e21b80050c2e 0x30944da8361093d 0x10c3a0802d12b2) (w 0x28b40478a6b02be 0x10dc3bf810914de 0x29cc0028a6d0ce6 0xb60448a15077e)) (q (w 0x170445488d314d5 0x1d5c295852d02be 0x303c14a84cb02e6 0x17438a881711ce) (w 0xe4c637871f04d2 0x1ef409587630df6 0xb42e785a30f76 0x10dc0848a6f145a))) (q (q (w 0x29cc0028a6d0ce6 0x1ac5ed8089142a 0x545258a5b1336 0xb600b80030012) (w 0x8144ac807b1369 0x266c0168203041a 0x240358017002a 0x1c200bc003000a)) (q (w 0x15f44c0402d847e 0x1ae2be897c8087 0xc4a038c5790005 0x1c400b407b8f8a) (w 0x5c2ba8002802f 0x1c62388978802f 0x2a2a044c0bb14d1 0x1ee2048c0050a0e)))))) (q (q (q (q (q (w 0x103c07f859f184e 0x23646e183a30c12 0x22dc37d87191446 0x175c5538d15011e) (w 0x10dc3bb8617026e 0x744df805b0a02 0x2f6c2568a591506 0x15f4683815f00a6)) (q (w 0x22400b8091000a 0xc2bc80090006 0xc0048090803b 0xfac7e186f480b7) (w 0x1f44df8555042e 0x371c280843702b2 0x5c6838bdb14b2 0x740f780090112))) (q (q (w 0x16c001857d000a 0x7468384ac803b 0xc2bc8003002e 0x742838a9a803b) (w 0xfca00ec0090006 0x31bc1c98c0b0566 0x16e3dd87bd0ec6 0x296c048c7c50039)) (q (w 0x1f1453640998012 0x1e45e0409b800a 0x1fa443740a18426 0x76c77783df071a) (w 0x104400c84910062 0x17742ed81370826 0xc4267401986a2 0x3fb46e188e709f6)))) (q (q (q (w 0x16c50a843f0032 0x1dfc3ba85cf0bb6 0x185c3338a6f145a 0x14c4da81370da6) (w 0x40c0784019886e 0x95c17486fd0a5a 0x23a4211801b11a6 0xd4443888210fce)) (q (w 0x285413a88bf1172 0x23c6f287dd1a2a 0x185c09b84370032 0x29ac4da86671496) (w 0x57c02987890af2 0x26c0488a2d14de 0x743ba80170132 0x14c4dd40198006))) (q (q (w 0x23a018c5d70037 0x57c3c48a7f0cce 0x338a02dc005150e 0x16f4081842304ae) (w 0x21c4474843f04ea 0x185c6f283510746 0x287c45f88b90cce 0x4dc553878914fe)) (q (w 0x14c4dd815f00b6 0x2a3451e8005150e 0x6a018c03114aa 0x5c61e80310416) (w 0xc0028a87003a 0x64539800914ca 0x7622f83128037 0x1f8a00cc0190036))))) (q (q (q (q (w 0x47c09589590406 0x10dc33a85a30aaa 0x292c3d68a1500fa 0x6e2e7800514da) (w 0x211c45b8fd317d1 0xcac0f388a31136 0x19d42aa89590a0a 0x29b43d68a15086e)) (q (w 0x15e4525801b000a 0x5c004809114b6 0x79a00dc0190006 0x4ac05040319136) (w 0x155437a896105b2 0x7bc3778a1f042e 0x2a1c52a8dc71376 0x2a1c00b8c3d000a))) (q (q (w 0x245328003000a 0x6400d8a73003a 0x5c0488014802f 0xc00b8cd50012) (w 0x3d242be8ef0802f 0x15f44b4401986a2 0xc2ba80168037 0x5c004847e802f)) (q (w 0xce1698032803b 0x14e001847d002d 0x29b202dc7ad1f01 0x20cc56a408f8aea) (w 0x28bc11b8f07175e 0x2a048c0051166 0x8e47818a79083e 0x14bc1db8d83069a)))) (q (q (q (w 0x1dc1798edd1372 0x205c5878aaf01ee 0x3b8c02980171032 0xd4400e8067150a) (w 0x1de00180051432 0x324055851b01c5 0x360c1a68c0b0016 0x82c1a589b91a26)) (q (w 0x1f8467d895d0406 0x564041899f00ee 0x2450c80670122 0x5a400b8003000a) (w 0x19e2fd801d00a6 0x1de00288b302b1 0x3e746a2875f0055 0x3c1450b85cf1db2))) (q (q (w 0x101438b858b1546 0x2c03b843700fa 0x371c4d68d83069a 0x5c00e80530f5a) (w 0x1b24016402b8006 0x173c69d80d90fa6 0x42041ca1b080a 0x23e43f38b61117a)) (q (w 0x136a008c67b11f6 0x3bea048c75f0c2a 0x264a04cc00b1f3a 0x26450b80931ee6) (w 0x4ec04180110122 0x3b8c202802b0262 0x129450d867b000a 0x2c03b87750f3e))))))))) (q (q (q (q (q (q (q (q (w 0x371c4d68d83069a 0x5c00e80530f5a 0x235c60540118006 0x264c30180ab0a36) (w 0x80c109820f129e 0x360c1a6800b0022 0x19c3d68dc7135a 0x46029801d002e)) (q (w 0x16c0018005011e 0x14c00e80030022 0xae002808e8023 0x5c38b801105e1) (w 0xd3c01a40118006 0x4dc4dc8f73072a 0x14c00e81690256 0x5c0088ccb14f2))) (q (q (w 0x5ba01ac003000a 0xdc084899b0b92 0x28b45b78a6b0406 0x440238ccb14de) (w 0x5c00180530cf6 0x16e28d800a808f 0x38d2033cccb14f5 0x40c05e899f0b9e)) (q (w 0x594101810b0212 0x199c396824107f2 0xc3c3c48a79076a 0x5c0028ccb006a) (w 0xc0088383003a 0x388a01ac05300fa 0x221c44888070a56 0x22dc44f89c916ea)))) (q (q (q (w 0x205c40e84f909e2 0xdc016817b1316 0x19ec03e8109041e 0x332c5ab402d886e) (w 0x23cc5798038806f 0x5c05380370eee 0xc21b867b00fa 0x4400e80531b8e)) (q (w 0xe66088a82806f 0x380c380871f10bd 0x4ac1a7890908c2 0x9cc1cc83931d0a) (w 0xe4479826904da 0x1c5c0168ccb006e 0x10dc33d807d0022 0x5c00e8053006a))) (q (q (w 0xed418740378006 0x5c0088005006e 0x332c01340378006 0x162c41b8ea2804f) (w 0xe641c9812b06c2 0x23cc13480398e2e 0x4403e802d004e 0xd46e38003002e)) (q (w 0xb601b801d00a6 0x1de00b80270005 0x2c3c4748b0d1679 0x365426c88410262) (w 0x904479826d171e 0x5c38b80a700ee 0x371c21b867b00fa 0x1de00e8053006a))))) (q (q (q (q (w 0x40c0138b3d11e5 0xee41de80770216 0x1f401b802d077e 0xd46e38003002e) (w 0x19a013c01d00a6 0x1dfc21b80270546 0x7400b8003006a 0x2474518402780a6)) (q (w 0x19ec665889d061e 0x141ff8a351702 0x44029801d002e 0x15d4114402d8006) (w 0x11c01c8bda806b 0x9a40018011002e 0x74029807d11e6 0xb4013802b006a))) (q (q (w 0x1c5c1788003002e 0x1aa008c003002e 0x1d7c03a809911e6 0x173c69d87bb0282) (w 0x10c00480710462 0x1294008829f04e2 0x360c001834d0016 0x8e40e9401d802e)) (q (w 0xed458f8b4300d6 0x16044a1885f0c06 0x12b43ba801d00ae 0x360c1a6800b1166) (w 0x5c1a880191e92 0x1c4001829f086e 0x182200cc0110012 0x2c6c46f89cd10b6)))) (q (q (q (w 0x140c236889b113e 0x259c4e189430b56 0x19ec22f8f730436 0x254a00ec203086e) (w 0xe6447482950e1e 0x15b4419891711ea 0x1c2439582fb139a 0x1ee416d8c0b0df6)) (q (w 0xd841b187bb091a 0x6c2eb85710ec6 0x12b412083f9003a 0xc3c608806b0e5a) (w 0x644b88ccb0f12 0x17ec0048071000a 0xc14f867b002e 0x14c001857d0022))) (q (q (w 0x5200bc01115a6 0x4400b80158aea 0x4002001c0030012 0x216c03740098c3e) (w 0xa008cb1b18ca 0x5e21c80038002 0x3e7416d800301b9 0xa4086801f0d56)) (q (w 0x3a9a00cc0030c32 0xc1ad8395013a 0x7e14081148037 0x9e00085651539) (w 0x9c01d8003012d 0x9c000804e804f 0xa2016c15f0053 0x6c4df4035851e)))))) (q (q (q (q (q (w 0x22401a81591b8e 0x2f6c00b8989004e 0xb401480051516 0x5e01380290a0e) (w 0x43a00dc001130d 0xc05c4027869e 0xe341358e368053 0xf94429402d8712)) (q (w 0x1244424802d07c6 0x4a016c383080a 0x6a009c52b0b4a 0x41c1ef401b8052) (w 0xde201ac1010922 0x2c201bc2a70232 0xcc64c40398006 0x107c00c81cd0692))) (q (q (w 0x9541c18a990c02 0x29d43e280030002 0x299c2b08001002e 0xc01b40198002) (w 0x66476282ba8067 0xcc30083490d46 0x3201bc00304aa 0x226c0bc82b500ca)) (q (w 0x216c18f400d902e 0x9a400688b70e3e 0x11ec54484371a36 0x3609e854514ae) (w 0x1c1425f8b8d00a1 0x186431680550d3a 0x95401980170f3e 0x112415c403b8006)))) (q (q (q (w 0x346c4b18269068e 0x2a240068437041a 0x268c54c803b08f6 0x6401c80370066) (w 0x95400081a514ae 0x12a2006c0030036 0x2abc3e7838f004e 0x9c43c08817103a)) (q (w 0x4d410581790006 0x49403e8feb137a 0x268c065856114ea 0x1a4404640198006) (w 0x295c00680191512 0x61c00081a50036 0x400b856114ea 0x3e743af870c8033))) (q (q (w 0x2ba4036834d0016 0x294a005c0031b06 0x21fc32588050866 0xe3c254875905be) (w 0xf8c5578b1b0f9e 0x20ac40b881d07ca 0x26f409a81490962 0x1f45488a990016)) (q (w 0x1e0400d8019041e 0x69452b867b04e2 0x5c3e2800d0002 0x584381879c8017) (w 0x5c0058a89030e 0x299c0b6800114ce 0x1514042400b8002 0x69400d81690016))))) (q (q (q (q (w 0x151400440198002 0x1eb4544801914ea 0x295c006801b0016 0x17c06a8001034a) (w 0x1eb4544801914ea 0x295c006801b0016 0x71a004c001034a 0x111c15f400b8006)) (q (w 0xcc415c400d850a 0x119c12a894d088e 0x2745218003050a 0x28841ad82550066) (w 0x6600180010012 0x299c1ca809d1801 0x240008a2106b6 0x184440b40278006))) (q (q (w 0xf3c75c89bd1f32 0x9c22289a3013a 0x295c00c807d0cf6 0xf74544835b034a) (w 0x6c00080091442 0x662b280098006 0x2992013c7170046 0x5c01380190f1e)) (q (w 0x57c00440198012 0xde6658008804f 0xdc01dc7c519a9 0x1ea021c009002e) (w 0x6402180170f5a 0x22021c027006e 0x1f1454340478af2 0x1400b80370086)))) (q (q (q (w 0x5400440438012 0x11c7ba404f8a8a 0x6402780090f5a 0x10c0478043004e) (w 0x224a013c009000a 0x3e040138017006e 0xff2013c009004e 0x27412a8033001a)) (q (w 0x242e5800306b6 0xce31b83fc801b 0xdc00b856511dd 0x54c01940438012) (w 0xce001835b072a 0x13e5438dc71375 0x5a028c07b002d 0x13a01dc0090076))) (q (q (w 0x18dc1fe81530f8a 0x10c028803b079e 0x2740028017006e 0x9c006800906b6) (w 0x173c55140178006 0x1f44cd8d1d040a 0x26d4222803f086e 0x123c2ba80331496)) (q (w 0x159400c802b002a 0x2740068017008e 0xc004802706b6 0x3600183788013) (w 0xe9200ac00306f5 0xc1bf40178006 0x9e00183808033 0x462015c0030249))))))) (q (q (q (q (q (q (w 0xc09340338006 0xee001835a806f 0xdda01fc00306b9 0xc2e140438006) (w 0x13e001894c808f 0xf42028c003079d 0xc29d40538006 0x15e00184c080ab)) (q (w 0x166a02fc00308a9 0xc2a340678006 0x1be001893680d7 0x3272038c0030525) (w 0xc67c40758006 0x1ee00186ce80ef 0x1c8a041c0030c6d 0xc06740858006))) (q (q (w 0x23600183668113 0x18d2047c0030889 0xc06540918006 0x25e001816a8127) (w 0x33204cc0030e85 0xc1e9409b8006 0x28e0018252813b 0x22a052c0030499)) (q (w 0xc04f408b8006 0x29e001836a813f 0x3d2054c00301f9 0xc05b40ab8006) (w 0x299c3d68a568007 0x2c60498014815f 0x29d205bcbdb1539 0x144c02d40b98002)))) (q (q (q (w 0x1c41fe405b81c2 0xdc1fe407180f6 0x28c00640338066 0x29415c40bb806e) (w 0x11c18140bd867a 0x28e0518026808f 0xa041f340bf87fa 0xdc0514087810e)) (q (w 0x1ec05f403787fa 0x2c601580b08147 0xb6a01bc07b006d 0x28c052803f010e) (w 0xac01c80930162 0x14e029826280f7 0x25a2043c5790cb5 0xbdc13140a38052))) (q (q (w 0xac0eb80030032 0x16fc02b87690012 0x2411380930ae6 0x24029800c8007) (w 0x660148986801b 0xda015c0011531 0x10bc2444053814e 0x2423e8a7e80af)) (q (w 0xa403d8582814f 0x13f404583f280f7 0xc4c0008a570692 0x40798a568117) (w 0x2943fb408b8116 0x24c01c8763017f 0x5c1f940398162 0x732036c34900da))))) (q (q (q (q (w 0x27841f4805b015a 0x2f4030805d00b2 0xdc3f9808105b6 0x2cc30d80990692) (w 0x18a02cc0090a62 0x155c2ac80810502 0x251c1f680450066 0x73405d851b012a)) (q (w 0x1c2c2468c990ec6 0x8bc02c804f002e 0x186c04c803900da 0x5a429881510166) (w 0x116004806f0032 0x4f422f8c630b15 0x386a02cc0091502 0x2364469860909e2))) (q (q (w 0x22dc474801311ee 0x175c55388b91176 0x16410d89bd00b7 0x2a0430b866d086e) (w 0x16600485ab0406 0x5c052809f006d 0x2a24323865305aa 0x268c0238a9d00b2)) (q (w 0xd240228a6700f6 0x645108a9900de 0x117c2fd84050002 0x150403340458012) (w 0x1f140048a9d011a 0x22c02280010e2e 0x15842c58a66808b 0x4d42b98a5718c6)))) (q (q (q (w 0x3c1018ad71512 0x29d4037800b004a 0x2a0400c8a211532 0x2402284050002) (w 0xfe463d8040801f 0x1062f48d81181a 0x40228bf514e9 0x3c7c1068f4a808f)) (q (w 0x258c03c85050e2e 0xd40b940598012 0x208445b8e6f05c6 0x1884451889b0eae) (w 0x4f403c820d1896 0xd64296818a806b 0x2074218889f1a9e 0x2a440258b93102e))) (q (q (w 0x1e422f820d1502 0x12e004813d12c6 0xdc2e780170169 0xf7c45b803d028e) (w 0xde6a784911136 0x10c42008aa90569 0x12c08080370bba 0x2a4400980350826)) (q (w 0x3c7c22f86d30ee6 0x2a2403c85050e2e 0x23a400c813d00b2 0x244b18a81096a) (w 0x26f456b8040806b 0x10c401b403d94ea 0x217408081070822 0x22e40b98c4b1a6e)))))) (q (q (q (q (q (w 0xf401a8819113a 0x299c09e80591512 0x141403c85611672 0x268c10680471e3e) (w 0x2c012806912c6 0x2a0400c8a2114ea 0x3c38b80011522 0x3e0048405008a)) (q (w 0x3c01ac08300a5 0x26a01bc579001f 0xf600480670a82 0xe6058803f0071) (w 0x9c04e803f017d 0x22243dc4015802a 0x3c3c486670f76 0x258416c80a0804f))) (q (q (w 0x16c4dd403f827a 0x83c2d5803f0122 0xf454d80391342 0x185c2b28023187a) (w 0x287c4c28a8714e6 0xa400282f1014e 0x1e24333847d006e 0x29aa01fc405001e)) (q (w 0x2401e8a830f8a 0xdc1328a4a8083 0x1f1403b4037807a 0xbc1f940458052) (w 0x186c00a853d0132 0xbe004800f000a 0x23a445b8953119d 0x8e45be889d1136)))) (q (q (q (w 0x199c2a18085081e 0x1d8421b800f0f12 0x10c00f8b92808f 0x1e2433380ff0066) (w 0x7e0278331001e 0x4f421b85010141 0x3847d7817e8097 0x131402589650122)) (q (w 0x11c15b85cd0972 0x9c3cc801f010a 0x83c017804f0662 0x269421b813d0c2e) (w 0x145118a691516 0x15943c4866708fa 0x140401c803d001e 0x1f140208037008a))) (q (q (w 0xbe6138026803f 0xfcc02780430395 0x3012021c0330102 0x226c20780ff184e) (w 0x1e469b8dc31726 0x11621b86170a0a 0x53c6e1892f11cd 0x1b4c3b984370c2e)) (q (w 0x103c021802e808f 0x1144ac8347008e 0x25ec09e87890cce 0x296c21b86170052) (w 0x1dcc0028a6d0aca 0x3c3c280b70da6 0x25ea017c59f007a 0x307a023c02900e6))))) (q (q (q (q (w 0x1c7c00a8749076a 0x226c2a08935116e 0x199c69b8045113a 0x1dcc21b800f0f12) (w 0xc943d340458da6 0xed4013878b010a 0x3c3c48667002a 0xd1c02187730c2e)) (q (w 0x11c017804512b2 0x266c09e84370da6 0x29b44bd8a5b016e 0x10401b801f142a) (w 0x142b2803d0072 0xfc00780290f0a 0x3e0078575006a 0x9c41c48c2f01d1))) (q (q (w 0x3b400d4015801e 0x86c19d804e803f 0x2403540278c06 0x340c4b14029801e) (w 0xbe00780930fc2 0xd613480571511 0x22dc6f78fcb0fba 0x1244de802f102e)) (q (w 0xbe00785791ee6 0xde004869b0ca5 0x2a246ae8fcb11cd 0xb7436d823d006e) (w 0x3c54087730f3e 0x19bc1d340378012 0x377c29c84cd0a12 0x1f742a886090eae)))) (q (q (q (w 0x21bc47488bd11c2 0x175c01b80c510d6 0x4f42a283b31522 0x22d44b1834b003e) (w 0x240078a810ee6 0xdc01389bc806f 0x224444c87c90b56 0x147c5da83df1282)) (q (w 0x258c080898d00ca 0x3cf4374817502f2 0x268c107813d0fc2 0x3c00f8579005e) (w 0x3f2c01a8aa6804f 0x3c45b85d70366 0xb9436d844e805f 0x2a243378617002a))) (q (q (w 0x1dcc01789bd00fe 0x2abc58d8183153a 0x9c40c881711d2 0x151420283b3027a) (w 0x2a04548801f0052 0x2884004800f0af2 0x5600083130af2 0x400a857914e9)) (q (w 0x342b18bfa802b 0x17c037803303e2 0xec18980510106 0x7c0b48015001e) (w 0x41788a56802b 0x7c2b98015003f 0x1edc00e80a2802b 0x1dc138806f1986)))))))) (q (q (q (w 0x642be829f12f6 0x5405580a90002 0x311200ec009001e 0x10bc40b81b304d2) (w 0x82c552870302f2 0x288405789bd1512 0x7e0078545104a 0x1e24396809307e5)) (q (w 0x26b46e38a18804f 0x1d5c27c811a805f 0x22dc47285510c12 0x205c41088e90026) (w 0x5242d58ef51032 0x267c69c87730bae 0x1eb413e8a791372 0x24007807d02d2))) (q (q (w 0x15144128405005e 0x9c002800f1dc6 0x3c22f807d003e 0x9c6088158804f) (w 0x1f422f801f000a 0x15140b8401f801e 0x140c01840278052 0x28644a784370022)) (q (w 0x1c00680ff1af6 0x7cc1f78269052e 0x12346a287630b9e 0x1cb41f9804f0e16) (w 0x1e24101821b0cce 0x9c0028ee300de 0x422f8029003e 0x7801e))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,121),(1,15100780585),(2,2040039),(3,8892339549906603155481),(4,229),(5,1843345),(6,97866468065321),(7,40),(9,15385147557460805148701),(10,917576),(11,1548461),(12,16643981336),(13,2031640),(14,1085490667713331224),(16,16175128801),(17,14362214486),(18,136354542354552),(21,16644964464),(22,421969743245059792974715913064066467487766),(25,1220742),(29,1499315),(38,132506655129696),(39,1548462),(40,1499286),(42,16980041876),(47,1974494),(53,1026874047126118425),(55,1974432),(56,12617924742),(58,1080948030725079070),(65,1499271),(67,9187559540726467166249),(68,11611144337),(71,1499293),(75,16175079583),(84,15301640216),(87,614082944396136117078457655321),(90,15503966380),(92,16644833376),(98,65803073630516355561479434714822656004),(119,103374594950229797806350343),(148,1117015860944183383),(245,262463237633895815541051154436),(335,16710942744),(453,1080930438539386967),(512,484618917385840316845448570179328858570756),(579,67404366753543919485247561),(581,89464348029139843910148101),(696,55314923752185818608492617),(709,170159794741748499914795756004939950899208),(761,6287839163020111044943508718927876),(982,3800421132487614603289),(999,3481897),(1001,1787965337157812228),(1003,124824616366432827151122451),(1045,257506036793998641153001570312),(1103,3481929),(1115,3383639),(1140,3416421),(1164,84931208287543697500405808),(1367,3383607),(1387,1116981226327769118),(1436,136353804632183),(1486,10330505459994743455761),(1524,89464679944432381115809817),(1533,963857191877664901),(1554,12282380311),(1557,127005875388591),(1600,123705259655192),(1624,8053768216),(1633,16710811672),(1639,1117018059497611305),(1728,15973752991),(1789,89464347903039054343864345),(1996,10330568511489306730504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2743026 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x29b42b287ad0045 0x1c50a8a75009a 0x3c00a801d0002 0x330c243805e800f) (w 0x2a40008019053e 0x24003803b002a 0x1442ac805e8023 0x2fec019800c8033)) (q (w 0xec0b480510106 0x7c4037401d801e 0x7401d839500be 0x1e00380110032) (w 0x2400787ad00d5 0x660008cb08023 0x760038a730716 0x261400e857d1531))) (q (q (w 0xe2c54c401d800e 0x1ac0088a87000a 0x1c5398015003a 0xaa008c009001e) (w 0x175c2b88a87000a 0x29fc4c2801900ea 0x660048a1f0076 0x30ac543858b00d5)) (q (w 0x83c02a804f1536 0x2684095803300e2 0x1f404780510106 0x4450f803b0032) (w 0x1c5398a3d14fe 0x1e004800f002a 0x1c00085771901 0x28840578a888023)))) (q (q (q (w 0x66007845f0aea 0x542b080010042 0x3200ac011000e 0x25c01985e517f6) (w 0x5a4028808300be 0x4400a800f0076 0x15d4015400d800e 0x29e2003c007001a)) (q (w 0x333c3408675000a 0x2e2006c009001e 0x46007800900d6 0x1c00880010251) (w 0x562b980118036 0x11bc21884110059 0x34194872108da 0x4043eb401d801e))) (q (q (w 0x7ac0f087d30a5a 0x8f420080c50be6 0x745f48dfb0916 0x22dc3e7889f01de) (w 0x20744748013155e 0x347cc8819102e 0x4e007813d00fa 0xc8428289191739)) (q (w 0x5c04483f712c6 0x17a46c080b50df6 0x4f40098ad7137a 0x345108b390032) (w 0x1b4c5208a910bf6 0xc4d180251502 0x1584533801514ae 0x6c00080070022))))) (q (q (w 0x20aa009c009001e 0x258c134832b041a 0xec0058393184a 0x5452b807d0026) (w 0x4400080031346 0x3c003800d0036 0x1c5c04387888003 0x240008005000e)) (w 0x1e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h64 h81 h92 h95 h96 h106 h108 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z776 u95 95),Z4042,(R Z776 u95 95),(R Z776 u95 95)⟩,(R u37 (R u1 Z1672 1) 37),(R u64 Z2445 64)⟩,⟨⟨Z173,Z3611,Z173,Z173⟩,⟨Z968,Z4145,Z968,Z968⟩,(R u37 Z1873 37),Z2660⟩,⟨⟨Z460,Z3813,Z460,Z460⟩,Z1128,Z2028,(R Z2830 u63 63)⟩,⟨⟨Z602,Z3934,Z602,Z602⟩,(R (R Z1340 u92 92) u122 122),(R u108 Z2269 108),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3439,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z815 96),Z4062,(R u96 Z815 96),(R u96 Z815 96)⟩,(R u106 Z1753 106),Z2562⟩,⟨⟨(R Z270 u5 5),Z3658,(R Z270 u5 5),(R Z270 u5 5)⟩,Z995,(R u101 Z1898 101),Z2682⟩,⟨⟨Z502,Z3858,Z502,Z502⟩,Z1182,Z2057,(R u64 Z2879 64)⟩,⟨⟨Z651,Z3957,Z651,Z651⟩,(R u21 Z1452 21),Z2332,(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3509,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z898,Z4097,Z898,Z898⟩,Z1787,(R Z2593 u122 122)⟩,⟨⟨(R Z323 u5 5),Z3733,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1040 u92 92),(R u101 Z1938 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z528,Z3891,Z528,Z528⟩,Z1221,(R u108 (R u106 Z2156 106) 108),(R u57 Z2914 57)⟩,⟨⟨Z703,Z3981,Z703,Z703⟩,(R Z1522 u32 32),Z2370,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z930 u81 81),Z4127,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1819,(R Z2644 u123 123)⟩,⟨⟨Z402,Z3762,Z402,Z402⟩,(R u21 Z1078 21),(R u101 Z1987 101),Z2790⟩,⟨⟨Z559,Z3914,Z559,Z559⟩,(R u121 Z1274 121),(R u108 (R u106 Z2250 106) 108),(R u121 Z2940 121)⟩,⟨⟨Z740,Z4021,Z740,Z740⟩,Z1551,(R Z2408 u63 63),Z3330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3410,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z782,Z4047,Z782,Z782⟩,(R u101 (R u65 Z1698 65) 101),(R Z2457 u44 44)⟩,⟨⟨Z179,Z3633,Z179,Z179⟩,⟨Z972,Z4151,Z972,Z972⟩,(R u37 Z1879 37),Z2664⟩,⟨⟨Z471,Z3820,Z471,Z471⟩,(R u21 Z1132 21),Z2034,(R u127 Z2840 127)⟩,⟨⟨Z618,Z3938,Z618,Z618⟩,(R Z1362 u28 28),(R u37 Z2285 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z820 96),Z4083,(R u96 Z820 96),(R u96 Z820 96)⟩,Z1757,Z2571⟩,⟨⟨Z287,Z3665,Z287,Z287⟩,(R Z1013 u28 28),(R u37 Z1908 37),Z2686⟩,⟨⟨Z506,Z3862,Z506,Z506⟩,Z1195,Z2064,Z2889⟩,⟨⟨(R Z665 u69 69),Z3963,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1478 85),Z2344,Z3204⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3517,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z904,Z4104,Z904,Z904⟩,Z1798,Z2615⟩,⟨⟨Z334,Z3745,Z334,Z334⟩,(R u21 Z1048 21),Z1957,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z538,Z3898,Z538,Z538⟩,(R u96 Z1226 96),Z2187,(R u57 Z2919 57)⟩,⟨⟨Z709,Z3993,Z709,Z709⟩,(R u96 Z1530 96),(R u106 Z2374 106),(R u64 (R (R Z3286 u32 32) u63 63) 64)⟩⟩,⟨⟨⟨Z149,Z3572,Z149,Z149⟩,⟨Z936,Z4131,Z936,Z936⟩,(R Z1840 u44 44),Z2648⟩,⟨⟨Z406,Z3776,Z406,Z406⟩,(R u21 Z1083 21),(R u101 Z1998 101),Z2794⟩,⟨⟨Z565,Z3919,Z565,Z565⟩,Z1305,(R u108 Z2254 108),(R u121 Z2944 121)⟩,⟨⟨Z747,Z4026,Z747,Z747⟩,(R (R Z1576 u32 32) u63 63),(R u127 Z2418 127),Z3340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3424,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z792,Z4053,Z792,Z792⟩,Z1724,(R u108 Z2474 108)⟩,⟨⟨Z184,Z3641,Z184,Z184⟩,⟨Z982,Z4156,Z982,Z982⟩,(R u37 (R Z1888 u5 5) 37),Z2674⟩,⟨⟨(R Z484 u42 42),Z3824,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u21 Z1144 21),Z2046,(R u127 Z2850 127)⟩,⟨⟨Z631,Z3944,Z631,Z631⟩,(R Z1366 u28 28),Z2299,(R Z3129 u63 63)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4087,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1770,Z2579⟩,⟨⟨Z291,Z3689,Z291,Z291⟩,Z1019,(R u37 Z1913 37),Z2690⟩,⟨⟨Z516,Z3867,Z516,Z516⟩,(R u96 Z1213 96),(R u121 (R u106 Z2093 106) 121),Z2897⟩,⟨⟨Z671,Z3969,Z671,Z671⟩,(R u85 Z1493 85),(R u106 Z2356 106),(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3524,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z922,Z4108,Z922,Z922⟩,Z1810,Z2619⟩,⟨⟨(R Z349 u69 69),Z3753,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),Z2753⟩,⟨⟨Z548,Z3904,Z548,Z548⟩,(R u57 Z1239 57),(R Z2193 u44 44),(R u57 Z2923 57)⟩,⟨⟨Z720,Z4003,Z720,Z720⟩,(R u96 Z1538 96),Z2383,Z3319⟩⟩,⟨⟨⟨Z155,Z3579,Z155,Z155⟩,⟨Z945,Z4136,Z945,Z945⟩,Z1848,Z2652⟩,⟨⟨Z429,Z3783,Z429,Z429⟩,(R u85 Z1104 85),Z2016,Z2798⟩,⟨⟨(R Z586 u28 28),Z3924,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1312 u28 28),(R u108 Z2259 108),(R u57 Z2950 57)⟩,⟨⟨Z757,Z4031,Z757,Z757⟩,(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u127 Z2425 127),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3433,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z809 96),Z4058,(R u96 Z809 96),(R u96 Z809 96)⟩,(R Z1737 u42 42),(R u121 Z2516 121)⟩,⟨⟨Z191,Z3651,Z191,Z191⟩,⟨(R Z988 u81 81),Z4162,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u101 Z1892 101),Z2678⟩,⟨⟨(R u106 Z495 106),Z3832,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u85 Z1167 85),Z2052,(R u64 Z2861 64)⟩,⟨⟨(R Z644 u5 5),Z3951,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u101 Z2317 101),(R u127 (R u121 Z3143 121) 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,Z4091,Z883,Z883⟩,Z1774,(R Z2588 u122 122)⟩,⟨⟨(R Z297 u69 69),Z3718,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z1036 u92 92),(R u101 Z1933 101),Z2694⟩,⟨⟨Z520,Z3876,Z520,Z520⟩,(R u96 Z1217 96),(R u121 Z2106 121),(R Z2907 u128 128)⟩,⟨⟨Z697,Z3974,Z697,Z697⟩,Z1507,(R u106 Z2362 106),(R (R u127 (R (R Z3259 u95 95) u123 123) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3547,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z926,Z4112,Z926,Z926⟩,Z1814,Z2630⟩,⟨⟨Z375,Z3758,Z375,Z375⟩,(R u85 Z1066 85),(R u37 Z1971 37),Z2770⟩,⟨⟨Z555,Z3909,Z555,Z555⟩,(R u57 Z1251 57),(R u108 Z2203 108),(R u57 Z2927 57)⟩,⟨⟨Z724,Z4013,Z724,Z724⟩,(R u96 Z1542 96),Z2391,Z3324⟩⟩,⟨⟨⟨Z159,Z3606,Z159,Z159⟩,⟨Z957,Z4141,Z957,Z957⟩,(R u108 Z1859 108),Z2656⟩,⟨⟨(R u65 Z443 65),Z3791,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1109 85),Z2022,Z2804⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3930,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R (R Z1336 u92 92) u122 122),(R u108 (R u106 Z2263 106) 108),(R u57 Z3001 57)⟩,⟨⟨Z772,Z4037,Z772,Z772⟩,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z2430,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3401,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z777,Z4043,Z777,Z777⟩,(R u37 (R u1 Z1677 1) 37),(R u64 Z2449 64)⟩,⟨⟨Z174,Z3613,Z174,Z174⟩,⟨Z969,Z4146,Z969,Z969⟩,(R u37 Z1874 37),Z2661⟩,⟨⟨Z462,Z3816,Z462,Z462⟩,Z1129,Z2029,(R u127 Z2837 127)⟩,⟨⟨(R u108 Z604 108),Z3935,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1341,(R u108 Z2274 108),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3445,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z817 96),Z4063,(R u96 Z817 96),(R u96 Z817 96)⟩,Z1754,Z2563⟩,⟨⟨(R Z272 u5 5),Z3660,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1001,(R u101 (R Z1904 u69 69) 101),Z2683⟩,⟨⟨(R u106 Z503 106),Z3859,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1188,Z2058,Z2882⟩,⟨⟨Z654,Z3958,Z654,Z654⟩,(R u21 Z1461 21),Z2333,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3512,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z899,Z4098,Z899,Z899⟩,Z1788,Z2594⟩,⟨⟨(R Z326 u5 5),Z3735,(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z1041 u92 92),(R u101 Z1939 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z530,Z3895,Z530,Z530⟩,(R u96 Z1222 96),(R (R u106 Z2168 106) u122 122),(R u57 Z2916 57)⟩,⟨⟨Z705,Z3983,Z705,Z705⟩,(R Z1526 u32 32),Z2371,(R u64 Z3276 64)⟩⟩,⟨⟨⟨Z139,Z3568,Z139,Z139⟩,⟨(R Z932 u81 81),Z4128,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1822,(R Z2645 u123 123)⟩,⟨⟨Z403,Z3763,Z403,Z403⟩,(R u21 Z1079 21),(R u101 Z1995 101),Z2791⟩,⟨⟨Z560,Z3915,Z560,Z560⟩,(R u121 Z1277 121),(R u108 (R u106 Z2251 106) 108),(R u121 Z2941 121)⟩,⟨⟨Z742,Z4022,Z742,Z742⟩,Z1565,(R u127 Z2411 127),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z784,Z4048,Z784,Z784⟩,(R u101 (R u65 Z1703 65) 101),(R u108 Z2462 108)⟩,⟨⟨Z180,Z3635,Z180,Z180⟩,⟨Z979,Z4152,Z979,Z979⟩,(R u37 Z1880 37),Z2665⟩,⟨⟨Z473,Z3821,Z473,Z473⟩,(R u21 Z1133 21),Z2035,(R u127 Z2841 127)⟩,⟨⟨Z619,Z3940,Z619,Z619⟩,(R Z1363 u28 28),(R u37 Z2287 37),Z3105⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z822 96),Z4084,(R u96 Z822 96),(R u96 Z822 96)⟩,(R u106 Z1758 106),Z2573⟩,⟨⟨Z288,Z3668,Z288,Z288⟩,(R Z1014 u28 28),(R u37 Z1909 37),Z2687⟩,⟨⟨Z512,Z3863,Z512,Z512⟩,Z1201,(R u57 Z2076 57),Z2891⟩,⟨⟨(R Z668 u69 69),Z3964,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1481 85),Z2345,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3519,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z906,Z4105,Z906,Z906⟩,Z1799,Z2616⟩,⟨⟨Z335,Z3746,Z335,Z335⟩,(R u21 Z1049 21),Z1958,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z541,Z3900,Z541,Z541⟩,(R u96 Z1228 96),Z2188,(R u57 Z2920 57)⟩,⟨⟨Z714,Z3997,Z714,Z714⟩,Z1533,Z2375,(R u64 (R (R Z3287 u32 32) u63 63) 64)⟩⟩,⟨⟨⟨Z150,Z3574,Z150,Z150⟩,⟨Z941,Z4133,Z941,Z941⟩,(R Z1842 u44 44),Z2649⟩,⟨⟨(R u1 Z408 1),Z3778,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1085 21),(R u101 Z1999 101),Z2795⟩,⟨⟨Z566,Z3920,Z566,Z566⟩,(R Z1309 u28 28),(R u108 Z2255 108),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z748,Z4027,Z748,Z748⟩,(R (R Z1577 u32 32) u63 63),(R u127 Z2420 127),Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3425,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z795,Z4055,Z795,Z795⟩,Z1728,(R Z2485 u128 128)⟩,⟨⟨Z186,Z3644,Z186,Z186⟩,⟨(R Z983 u81 81),Z4157,(R Z983 u81 81),(R Z983 u81 81)⟩,(R u101 Z1889 101),Z2675⟩,⟨⟨Z488,Z3825,Z488,Z488⟩,(R u85 Z1156 85),Z2047,(R u127 Z2852 127)⟩,⟨⟨Z634,Z3945,Z634,Z634⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u101 Z2304 101),(R u127 (R u121 Z3132 121) 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4088,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1771,Z2580⟩,⟨⟨Z293,Z3690,Z293,Z293⟩,Z1022,(R u37 Z1915 37),Z2691⟩,⟨⟨Z517,Z3868,Z517,Z517⟩,Z1214,(R u121 (R u106 Z2096 106) 121),Z2898⟩,⟨⟨Z693,Z3971,Z693,Z693⟩,(R Z1496 u95 95),Z2358,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3525,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z923,Z4109,Z923,Z923⟩,Z1811,Z2620⟩,⟨⟨(R Z352 u69 69),Z3754,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1060 85),(R u37 Z1962 37),Z2764⟩,⟨⟨Z550,Z3905,Z550,Z550⟩,(R u57 Z1242 57),(R Z2194 u44 44),(R u57 Z2924 57)⟩,⟨⟨Z721,Z4006,Z721,Z721⟩,(R u96 Z1539 96),Z2386,Z3321⟩⟩,⟨⟨⟨Z156,Z3595,Z156,Z156⟩,⟨Z946,Z4137,Z946,Z946⟩,(R u108 Z1849 108),Z2653⟩,⟨⟨(R u65 Z434 65),Z3784,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1106 85),Z2017,Z2800⟩,⟨⟨(R Z587 u44 44),Z3926,(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z1314 u28 28),(R u108 (R u106 Z2260 106) 108),(R u57 Z2951 57)⟩,⟨⟨Z759,Z4032,Z759,Z759⟩,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z2426,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3434,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z811 96),Z4059,(R u96 Z811 96),(R u96 Z811 96)⟩,(R u106 Z1749 106),(R Z2537 u81 81)⟩,⟨⟨Z247,Z3652,Z247,Z247⟩,⟨Z989,Z4163,Z989,Z989⟩,(R u101 Z1894 101),Z2679⟩,⟨⟨Z499,Z3835,Z499,Z499⟩,(R u85 Z1168 85),Z2053,(R u64 Z2867 64)⟩,⟨⟨Z645,Z3952,Z645,Z645⟩,(R (R Z1393 u95 95) u123 123),(R u101 Z2322 101),(R u127 (R u121 Z3144 121) 127)⟩⟩,⟨⟨⟨Z87,Z3501,Z87,Z87⟩,⟨Z894,Z4092,Z894,Z894⟩,Z1775,(R Z2589 u122 122)⟩,⟨⟨(R Z298 u69 69),Z3721,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1037 u92 92),(R u101 Z1934 101),Z2696⟩,⟨⟨Z521,Z3879,Z521,Z521⟩,Z1218,(R u121 Z2109 121),(R Z2909 u128 128)⟩,⟨⟨Z698,Z3977,Z698,Z698⟩,Z1517,(R u106 Z2366 106),(R (R u127 (R (R Z3260 u95 95) u123 123) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3548,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z927,Z4124,Z927,Z927⟩,Z1815,Z2639⟩,⟨⟨Z378,Z3759,Z378,Z378⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1972 37),Z2771⟩,⟨⟨Z556,Z3910,Z556,Z556⟩,(R u121 Z1265 121),(R u108 Z2205 108),(R u57 Z2928 57)⟩,⟨⟨Z728,Z4017,Z728,Z728⟩,Z1544,Z2395,Z3325⟩⟩,⟨⟨⟨Z160,Z3608,Z160,Z160⟩,⟨Z959,Z4142,Z959,Z959⟩,(R u108 Z1861 108),Z2657⟩,⟨⟨(R u65 Z449 65),Z3792,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1110 85),Z2023,Z2806⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3931,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1337 u92 92) u122 122),(R u108 (R u106 Z2264 106) 108),(R u57 Z3002 57)⟩,⟨⟨(R Z773 u95 95),Z4038,(R Z773 u95 95),(R Z773 u95 95)⟩,(R (R u96 (R Z1658 u92 92) 96) u128 128),Z2435,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3403,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z778,Z4044,Z778,Z778⟩,(R u37 (R u1 Z1678 1) 37),(R u64 Z2451 64)⟩,⟨⟨Z175,Z3620,Z175,Z175⟩,⟨Z970,Z4148,Z970,Z970⟩,(R u37 Z1875 37),Z2662⟩,⟨⟨Z465,Z3817,Z465,Z465⟩,(R u21 Z1130 21),Z2030,Z2838⟩,⟨⟨(R u108 Z609 108),Z3936,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1352,Z2276,Z3052⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3446,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z818,Z4079,Z818,Z818⟩,(R u106 Z1755 106),Z2565⟩,⟨⟨Z284,Z3661,Z284,Z284⟩,(R Z1010 u28 28),Z1905,Z2684⟩,⟨⟨(R u106 Z504 106),Z3860,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1189,Z2059,Z2886⟩,⟨⟨Z657,Z3959,Z657,Z657⟩,(R u21 Z1467 21),Z2339,(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3514,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z901,Z4099,Z901,Z901⟩,Z1791,Z2604⟩,⟨⟨Z331,Z3741,Z331,Z331⟩,(R u21 Z1044 21),(R u101 Z1940 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z531,Z3896,Z531,Z531⟩,(R u96 Z1223 96),Z2170,(R u57 Z2917 57)⟩,⟨⟨Z706,Z3985,Z706,Z706⟩,(R u96 Z1527 96),(R u106 Z2372 106),(R u64 Z3278 64)⟩⟩,⟨⟨⟨Z141,Z3569,Z141,Z141⟩,⟨(R Z933 u81 81),Z4129,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1831,(R Z2646 u123 123)⟩,⟨⟨Z404,Z3764,Z404,Z404⟩,(R u21 Z1080 21),(R u101 Z1996 101),Z2792⟩,⟨⟨Z561,Z3916,Z561,Z561⟩,(R Z1282 u81 81),(R u108 (R u106 Z2252 106) 108),(R u121 Z2942 121)⟩,⟨⟨Z744,Z4024,Z744,Z744⟩,Z1570,(R u127 Z2414 127),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3415,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z788,Z4051,Z788,Z788⟩,(R u101 (R u65 Z1704 65) 101),(R u108 Z2466 108)⟩,⟨⟨Z181,Z3637,Z181,Z181⟩,⟨Z980,Z4154,Z980,Z980⟩,(R u37 Z1882 37),Z2666⟩,⟨⟨Z476,Z3822,Z476,Z476⟩,(R u21 Z1140 21),Z2043,Z2842⟩,⟨⟨Z622,Z3941,Z622,Z622⟩,(R Z1364 u28 28),(R u37 Z2291 37),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z823 96),Z4085,(R u96 Z823 96),(R u96 Z823 96)⟩,Z1761,Z2574⟩,⟨⟨Z289,Z3670,Z289,Z289⟩,(R Z1015 u28 28),(R u37 Z1910 37),Z2688⟩,⟨⟨Z513,Z3864,Z513,Z513⟩,(R Z1204 u32 32),(R u57 Z2080 57),Z2892⟩,⟨⟨(R Z669 u69 69),Z3965,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1482 85),Z2349,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨Z113,Z3521,Z113,Z113⟩,⟨Z920,Z4106,Z920,Z920⟩,Z1801,Z2617⟩,⟨⟨Z336,Z3750,Z336,Z336⟩,(R u21 Z1050 21),(R u37 Z1959 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z544,Z3901,Z544,Z544⟩,Z1231,(R Z2191 u44 44),(R u57 Z2921 57)⟩,⟨⟨Z718,Z3999,Z718,Z718⟩,Z1536,Z2379,Z3317⟩⟩,⟨⟨⟨Z151,Z3577,Z151,Z151⟩,⟨Z943,Z4134,Z943,Z943⟩,(R Z1843 u44 44),Z2650⟩,⟨⟨(R u1 Z411 1),Z3780,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1086 21),(R u101 Z2000 101),Z2796⟩,⟨⟨Z567,Z3922,Z567,Z567⟩,(R Z1310 u28 28),(R u108 Z2257 108),(R u57 Z2947 57)⟩,⟨⟨Z749,Z4028,Z749,Z749⟩,(R (R Z1578 u32 32) u63 63),Z2421,Z3351⟩⟩⟩,⟨⟨⟨⟨Z35,Z3427,Z35,Z35⟩,⟨Z805,Z4056,Z805,Z805⟩,Z1731,Z2488⟩,⟨⟨Z187,Z3645,Z187,Z187⟩,⟨(R Z985 u81 81),Z4158,(R Z985 u81 81),(R Z985 u81 81)⟩,(R u101 Z1890 101),Z2676⟩,⟨⟨Z491,Z3829,Z491,Z491⟩,(R u85 Z1158 85),Z2049,Z2855⟩,⟨⟨(R Z642 u5 5),Z3948,(R Z642 u5 5),(R Z642 u5 5)⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u101 Z2310 101),(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4089,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1772,Z2583⟩,⟨⟨(R Z294 u69 69),Z3691,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1028,Z1931,Z2692⟩,⟨⟨Z518,Z3874,Z518,Z518⟩,Z1215,(R u121 (R u106 Z2100 106) 121),Z2901⟩,⟨⟨Z694,Z3972,Z694,Z694⟩,Z1500,Z2359,(R u127 Z3251 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3545,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z924,Z4110,Z924,Z924⟩,Z1812,Z2626⟩,⟨⟨Z353,Z3756,Z353,Z353⟩,(R u85 Z1062 85),(R u37 Z1969 37),Z2765⟩,⟨⟨Z551,Z3906,Z551,Z551⟩,(R u57 Z1245 57),(R Z2195 u44 44),(R u57 Z2925 57)⟩,⟨⟨Z722,Z4009,Z722,Z722⟩,(R u96 Z1540 96),Z2387,Z3322⟩⟩,⟨⟨⟨Z157,Z3601,Z157,Z157⟩,⟨Z954,Z4138,Z954,Z954⟩,(R u108 Z1853 108),Z2654⟩,⟨⟨(R u65 Z437 65),Z3786,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1107 85),Z2018,Z2802⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3927,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1319,(R u108 (R u106 Z2261 106) 108),(R u57 Z2953 57)⟩,⟨⟨Z768,Z4034,Z768,Z768⟩,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R u127 Z2427 127),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3436,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z812,Z4060,Z812,Z812⟩,Z1750,Z2541⟩,⟨⟨Z258,Z3653,Z258,Z258⟩,⟨Z990,Z4165,Z990,Z990⟩,(R u101 Z1895 101),Z2680⟩,⟨⟨(R u106 Z500 106),Z3841,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u85 Z1171 85),Z2054,(R u64 Z2868 64)⟩,⟨⟨Z647,Z3953,Z647,Z647⟩,Z1447,Z2325,(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z88,Z3505,Z88,Z88⟩,⟨Z896,Z4095,Z896,Z896⟩,Z1782,(R Z2591 u122 122)⟩,⟨⟨Z305,Z3722,Z305,Z305⟩,Z1038,(R u101 Z1935 101),Z2697⟩,⟨⟨Z522,Z3881,Z522,Z522⟩,(R u96 Z1219 96),(R u108 (R u106 Z2147 106) 108),(R Z2910 u128 128)⟩,⟨⟨Z700,Z3978,Z700,Z700⟩,Z1518,(R u106 Z2367 106),(R (R u127 (R (R Z3262 u95 95) u123 123) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3551,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z928,Z4125,Z928,Z928⟩,Z1817,(R Z2641 u123 123)⟩,⟨⟨Z400,Z3760,Z400,Z400⟩,Z1076,(R u101 Z1985 101),Z2776⟩,⟨⟨Z557,Z3911,Z557,Z557⟩,(R u121 Z1268 121),Z2214,(R u57 Z2929 57)⟩,⟨⟨Z734,Z4018,Z734,Z734⟩,Z1545,Z2400,Z3327⟩⟩,⟨⟨⟨Z161,Z3609,Z161,Z161⟩,⟨Z962,Z4143,Z962,Z962⟩,(R u108 Z1862 108),Z2658⟩,⟨⟨Z455,Z3810,Z455,Z455⟩,(R u85 Z1111 85),Z2024,Z2812⟩,⟨⟨Z596,Z3932,Z596,Z596⟩,(R (R Z1338 u92 92) u122 122),(R u108 (R u106 Z2265 106) 108),(R u57 Z3003 57)⟩,⟨⟨(R Z774 u95 95),Z4040,(R Z774 u95 95),(R Z774 u95 95)⟩,Z1659,(R u64 Z2438 64),Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3408,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z781,Z4046,Z781,Z781⟩,(R u101 (R u65 Z1692 65) 101),(R u64 Z2455 64)⟩,⟨⟨Z177,Z3632,Z177,Z177⟩,⟨Z971,Z4150,Z971,Z971⟩,(R u37 Z1878 37),Z2663⟩,⟨⟨Z470,Z3818,Z470,Z470⟩,(R u21 Z1131 21),Z2031,Z2839⟩,⟨⟨(R Z612 u92 92),Z3937,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1358,(R u37 Z2278 37),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨⟨Z61,Z3447,Z61,Z61⟩,⟨(R u96 Z819 96),Z4080,(R u96 Z819 96),(R u96 Z819 96)⟩,(R u106 Z1756 106),Z2567⟩,⟨⟨Z286,Z3663,Z286,Z286⟩,(R Z1011 u28 28),(R u37 Z1906 37),Z2685⟩,⟨⟨(R u106 Z505 106),Z3861,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1194,Z2060,Z2888⟩,⟨⟨Z660,Z3961,Z660,Z660⟩,Z1470,Z2343,Z3183⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3515,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z903,Z4100,Z903,Z903⟩,Z1797,Z2610⟩,⟨⟨Z332,Z3742,Z332,Z332⟩,(R u21 Z1046 21),(R u101 Z1941 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z532,Z3897,Z532,Z532⟩,(R u96 Z1225 96),Z2181,(R u57 Z2918 57)⟩,⟨⟨Z708,Z3990,Z708,Z708⟩,(R u96 Z1529 96),(R u106 Z2373 106),(R u64 Z3281 64)⟩⟩,⟨⟨⟨Z148,Z3570,Z148,Z148⟩,⟨(R Z934 u81 81),Z4130,(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1839 u44 44),Z2647⟩,⟨⟨Z405,Z3775,Z405,Z405⟩,(R u21 Z1081 21),(R u101 Z1997 101),Z2793⟩,⟨⟨Z562,Z3918,Z562,Z562⟩,Z1288,(R u108 (R u106 Z2253 106) 108),(R u121 Z2943 121)⟩,⟨⟨Z746,Z4025,Z746,Z746⟩,(R (R Z1575 u32 32) u63 63),(R u127 Z2416 127),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z790,Z4052,Z790,Z790⟩,Z1712,(R u108 Z2468 108)⟩,⟨⟨Z183,Z3639,Z183,Z183⟩,⟨Z981,Z4155,Z981,Z981⟩,(R u37 Z1885 37),Z2667⟩,⟨⟨(R Z481 u42 42),Z3823,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u21 Z1142 21),Z2045,(R u127 Z2849 127)⟩,⟨⟨Z630,Z3943,Z630,Z630⟩,(R Z1365 u28 28),(R u37 Z2296 37),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z825,Z4086,Z825,Z825⟩,Z1765,Z2577⟩,⟨⟨Z290,Z3672,Z290,Z290⟩,Z1016,(R u37 Z1911 37),Z2689⟩,⟨⟨Z515,Z3866,Z515,Z515⟩,(R Z1206 u32 32),(R u57 Z2083 57),Z2895⟩,⟨⟨(R Z670 u69 69),Z3968,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1490 85),(R Z2351 u42 42),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3522,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z921,Z4107,Z921,Z921⟩,Z1808,Z2618⟩,⟨⟨Z345,Z3752,Z345,Z345⟩,(R u21 Z1052 21),(R u37 Z1960 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z546,Z3902,Z546,Z546⟩,Z1235,(R Z2192 u44 44),(R u57 Z2922 57)⟩,⟨⟨Z719,Z4001,Z719,Z719⟩,(R u96 Z1537 96),Z2382,Z3318⟩⟩,⟨⟨⟨Z154,Z3578,Z154,Z154⟩,⟨Z944,Z4135,Z944,Z944⟩,(R Z1844 u44 44),Z2651⟩,⟨⟨(R u1 Z415 1),Z3782,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1103 85),Z2011,Z2797⟩,⟨⟨Z576,Z3923,Z576,Z576⟩,(R Z1311 u28 28),(R u108 Z2258 108),(R u57 Z2948 57)⟩,⟨⟨Z751,Z4030,Z751,Z751⟩,(R u96 Z1646 96),(R u127 Z2424 127),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3432,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z806 96),Z4057,(R u96 Z806 96),(R u96 Z806 96)⟩,(R Z1734 u42 42),(R u57 Z2490 57)⟩,⟨⟨Z189,Z3647,Z189,Z189⟩,⟨(R Z986 u81 81),Z4159,(R Z986 u81 81),(R Z986 u81 81)⟩,(R u101 Z1891 101),Z2677⟩,⟨⟨(R u106 Z492 106),Z3830,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u85 Z1159 85),Z2051,Z2859⟩,⟨⟨(R Z643 u5 5),Z3949,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1391 u92 92) u123 123),(R u101 Z2311 101),(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4090,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1773,Z2586⟩,⟨⟨(R Z296 u69 69),Z3716,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1031,(R u101 Z1932 101),Z2693⟩,⟨⟨Z519,Z3875,Z519,Z519⟩,(R u96 Z1216 96),(R u121 Z2102 121),(R Z2906 u128 128)⟩,⟨⟨Z695,Z3973,Z695,Z695⟩,Z1506,(R u106 Z2361 106),(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3546,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z925,Z4111,Z925,Z925⟩,Z1813,Z2627⟩,⟨⟨Z363,Z3757,Z363,Z363⟩,(R u85 Z1064 85),(R u37 Z1970 37),Z2766⟩,⟨⟨Z554,Z3908,Z554,Z554⟩,(R u57 Z1248 57),(R u108 Z2201 108),(R u57 Z2926 57)⟩,⟨⟨Z723,Z4011,Z723,Z723⟩,(R u96 Z1541 96),Z2389,Z3323⟩⟩,⟨⟨⟨Z158,Z3604,Z158,Z158⟩,⟨Z956,Z4139,Z956,Z956⟩,Z1854,Z2655⟩,⟨⟨(R u65 Z440 65),Z3789,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1108 85),Z2020,Z2803⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3928,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1331,(R u108 (R u106 Z2262 106) 108),(R u57 Z2955 57)⟩,⟨⟨(R Z771 u95 95),Z4036,(R Z771 u95 95),(R Z771 u95 95)⟩,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R u127 Z2428 127),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3437,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z813 96),Z4061,(R u96 Z813 96),(R u96 Z813 96)⟩,(R u106 Z1752 106),Z2560⟩,⟨⟨Z262,Z3656,Z262,Z262⟩,Z992,(R u101 Z1896 101),Z2681⟩,⟨⟨(R u106 Z501 106),Z3854,(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1180 u95 95),Z2056,(R u64 Z2874 64)⟩,⟨⟨Z648,Z3954,Z648,Z648⟩,(R u21 Z1449 21),Z2329,Z3158⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3508,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z897,Z4096,Z897,Z897⟩,Z1785,(R Z2592 u122 122)⟩,⟨⟨Z309,Z3724,Z309,Z309⟩,(R Z1039 u92 92),(R u101 Z1937 101),Z2698⟩,⟨⟨Z525,Z3888,Z525,Z525⟩,Z1220,(R u108 (R u106 Z2154 106) 108),(R Z2911 u128 128)⟩,⟨⟨Z702,Z3979,Z702,Z702⟩,Z1519,(R u106 Z2368 106),(R u127 (R (R Z3263 u95 95) u123 123) 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3563,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z929,Z4126,Z929,Z929⟩,Z1818,(R Z2642 u123 123)⟩,⟨⟨Z401,Z3761,Z401,Z401⟩,(R u21 Z1077 21),(R u101 Z1986 101),Z2777⟩,⟨⟨Z558,Z3913,Z558,Z558⟩,(R u121 Z1271 121),(R Z2222 u123 123),(R u121 Z2939 121)⟩,⟨⟨Z736,Z4020,Z736,Z736⟩,Z1546,(R Z2406 u63 63),Z3328⟩⟩,⟨⟨⟨Z164,Z3610,Z164,Z164⟩,⟨Z967,Z4144,Z967,Z967⟩,Z1867,Z2659⟩,⟨⟨Z459,Z3811,Z459,Z459⟩,(R u85 Z1112 85),Z2026,Z2813⟩,⟨⟨(R u108 Z598 108),Z3933,(R u108 Z598 108),(R u108 Z598 108)⟩,(R Z1339 u122 122),(R u108 Z2268 108),(R u57 Z3013 57)⟩,⟨⟨(R Z775 u95 95),Z4041,(R Z775 u95 95),(R Z775 u95 95)⟩,(R u37 (R u1 Z1666 1) 37),(R u64 Z2443 64),Z3397⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
