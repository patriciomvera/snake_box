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
private def s2743024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 57349) (lf 57349)) (lf 56627600613383) (lf 5436448781) (lf 139104396091597)) (node (node (lf 86321394720901) (lf 131951865233436) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 1794259) (lf 7852564533)) (node (node (lf 47830836387863) (lf 136351656640566) (lf 47830836387863) (lf 47830836387863)) (lf 11437512784544503480342) (lf 139103322218653) (lf 3522833)) (node (lf 1302559) (lf 55530505150469) (lf 108203214755541699262988326) (lf 3342661))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (lf 1384489) (lf 1695823) (lf 16175194287)) (node (node (lf 113810124972175) (lf 11274616867) (lf 113810124972175) (lf 113810124972175)) (lf 26941189333009) (lf 12618104422856248672278) (lf 2056411)) (node (node (lf 118209782210711) (lf 16644595832) (lf 118209782210711) (lf 118209782210711)) (lf 4228358203) (lf 15101321435) (lf 3293467)) (node (lf 18144022437905) (lf 56630687899719) (lf 62129454243881) (lf 3211601))) (node (node (node (lf 4764917767) (lf 15771762704) (lf 4764917767) (lf 4764917767)) (lf 8560081976655523119240) (lf 16040714383) (lf 132507057856721)) (node (node (lf 10134659219) (lf 13087604776) (lf 10134659219) (lf 10134659219)) (lf 16174686381) (lf 1646745) (lf 16779165918)) (node (node (lf 1269787) (lf 131955757547606) (lf 1269787) (lf 1269787)) (lf 12685107357) (lf 6510338081) (lf 3162411)) (node (lf 123705863938193) (lf 8486430125394151096454) (lf 128108608659657) (lf 3342687))) (node (node (node (lf 40133852209157) (lf 10201423896) (lf 40133852209157) (lf 40133852209157)) (lf 3288702989) (lf 123709085573265) (lf 811091)) (node (node (lf 10182836931262867980292) (lf 125356405981236) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1482805) (lf 1810525) (lf 3260675)) (node (node (lf 85837127537679366701088780) (lf 15435915366) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1432179320012783646) (lf 107598678076773038304280644) (lf 3359031)) (node (lf 55528894275589) (lf 745549) (lf 909419) (lf 3506535)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (lf 88859811084653856798556166) (lf 7315628109) (lf 139104127590573)) (node (node (lf 112711552868493) (lf 92369580261406) (lf 112711552868493) (lf 112711552868493)) (lf 3154436111) (lf 14698569875) (lf 7986798679)) (node (node (lf 47830836371475) (lf 14362001475) (lf 47830836371475) (lf 47830836371475)) (lf 1499305) (lf 139103053652125) (lf 3277077)) (node (lf 86441664369572614550798358) (lf 125907840344261) (lf 1071984270166999238) (lf 3342663))) (node (node (node (lf 10000343173) (lf 83572547584016) (lf 10000343173) (lf 10000343173)) (lf 26940786647049) (lf 6375989319) (lf 16040714415)) (node (node (lf 1187857) (lf 13422362659) (lf 1187857) (lf 1187857)) (lf 11216124826914795126824) (lf 14967038103) (lf 8389615725)) (node (node (lf 1253401) (lf 123158724870216) (lf 1253401) (lf 1253401)) (lf 12685107379) (lf 123710025097375) (lf 3359007)) (node (lf 53328528777241) (lf 56630687883271) (lf 66528037642341) (lf 3473751))) (node (node (node (lf 11208302727) (lf 86871619387416) (lf 11208302727) (lf 11208302727)) (lf 483375) (lf 44535523123217) (lf 1085498367919390896)) (node (node (lf 12013756563) (lf 125355600674856) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 6376104027) (lf 16779165918)) (node (node (lf 10404369013426501148690) (lf 126458870415456) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12685058221) (lf 12986944728738600452128) (lf 3309867)) (node (lf 8264866511433774596240) (lf 40136939708425) (lf 132506789404841) (lf 3490145))) (node (node (node (lf 40134926016521) (lf 138548666662936) (lf 40134926016521) (lf 40134926016521)) (lf 7315234829) (lf 123709085556881) (lf 2056419)) (node (node (lf 10537345173) (lf 136351522422836) (lf 10537345173) (lf 10537345173)) (lf 11363716799950764785684) (lf 68725987057693) (lf 3350935)) (node (node (lf 88521223397525) (lf 16107044971) (lf 88521223397525) (lf 88521223397525)) (lf 1597507) (lf 130307497681093) (lf 3522871)) (node (lf 125905424130181) (lf 745539) (lf 1925347) (lf 3244397)))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (lf 127005875314855) (lf 15906513101) (lf 9298226494919463764140)) (node (node (lf 774704907479523460) (lf 109961766567966) (lf 774704907479523460) (lf 774704907479523460)) (lf 11879702695) (lf 1810581) (lf 1693419988264583272)) (node (node (lf 47832446984199) (lf 15301640259) (lf 47832446984199) (lf 47832446984199)) (lf 1482905) (lf 53332690034719) (lf 3375385)) (node (lf 999887088878043286) (lf 13758931077) (lf 1071983720075411622) (lf 3490121))) (node (node (node (lf 11074117765) (lf 98965710602256) (lf 11074117765) (lf 11074117765)) (lf 10920940892388331929608) (lf 14966989007) (lf 7584211025)) (node (node (lf 6493974569610265067656) (lf 15435874339) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 1843415) (lf 8389369917)) (node (node (lf 10330320810210796666888) (lf 131954818023496) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1126003273486450842) (lf 14967070879) (lf 3211559)) (node (lf 10805829789) (lf 127007486189767) (lf 66527500738601) (lf 3178845))) (node (node (node (lf 11208417415) (lf 100065759117336) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 62127843418129) (lf 958563)) (node (node (lf 15944596496403) (lf 136350717116456) (lf 15944596496403) (lf 15944596496403)) (lf 3959873587) (lf 8255135771) (lf 8121098337)) (node (node (lf 102814874558611) (lf 136354475212896) (lf 102814874558611) (lf 102814874558611)) (lf 16980091053) (lf 15101304993) (lf 3244337)) (node (lf 811043) (lf 12101532526851584983048) (lf 132506789388457) (lf 3391845))) (node (node (node (lf 110510650499207) (lf 98966515908636) (lf 110510650499207) (lf 110510650499207)) (lf 12684992677) (lf 132506252353681) (lf 1859763)) (node (node (lf 12147925125) (lf 109963377180726) (lf 12147925125) (lf 12147925125)) (lf 12685058197) (lf 123709890977949) (lf 3383707)) (node (node (lf 103914386186381) (lf 16912449643) (lf 103914386186381) (lf 103914386186381)) (lf 811075) (lf 1062977070778040484) (lf 3326271)) (node (lf 810742502202318980) (lf 1679555) (lf 62129722662989) (lf 3211631)))) (node (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (lf 127005875298439) (lf 13758931085) (lf 16175194343)) (node (node (lf 87420906365063) (lf 126454441230366) (lf 87420906365063) (lf 87420906365063)) (lf 16040452263) (lf 47834326425623) (lf 8255135803)) (node (node (lf 118208171532435) (lf 1925187) (lf 118208171532435) (lf 118208171532435)) (lf 2039977) (lf 52232909938719) (lf 3490073)) (node (lf 1318945) (lf 1630279) (lf 57731273498697) (lf 3244363))) (node (node (node (lf 1105927) (lf 109960827043856) (lf 1105927) (lf 1105927)) (lf 11342749833) (lf 16040714439) (lf 132507192107217)) (node (node (lf 7674638256168252850312) (lf 16912449571) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686313) (lf 1843401) (lf 139104999932092)) (node (node (lf 1261025489527685128) (lf 125358687682646) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 33538661785629) (lf 14966972575) (lf 3408169)) (node (lf 15100813471) (lf 127008023109831) (lf 62129453998121) (lf 3211615))) (node (node (node (lf 22541666164743) (lf 117657945423896) (lf 22541666164743) (lf 22541666164743)) (lf 128655344124076) (lf 101553901283135817486237712) (lf 974899)) (node (node (lf 29139004497941) (lf 13087703092) (lf 29139004497941) (lf 29139004497941)) (lf 12148170899) (lf 14832853147) (lf 3187075)) (node (node (lf 837756402579759250) (lf 15772450916) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905906333) (lf 15504023779) (lf 3391797)) (node (lf 29139809902597) (lf 13490512009) (lf 136904835670185) (lf 3539301))) (node (node (node (lf 110512261177481) (lf 117658213859356) (lf 110512261177481) (lf 110512261177481)) (lf 15906218125) (lf 6107619411) (lf 8121131109)) (node (node (lf 30238247673875) (lf 126456051843126) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579116744491030) (lf 15101305037) (lf 3260687)) (node (node (lf 8117414157133615939732) (lf 138555109113976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1859779) (lf 1892455) (lf 3195205)) (node (lf 30239724216359) (lf 1053962173398220994) (lf 110016824881924623630434348) (lf 3342703))))) (node (node (node (node (node (lf 155655) (lf 3539315) (lf 155655) (lf 155655)) (lf 56628540203047) (lf 6241755205) (lf 139104396091565)) (node (node (lf 112709673787525) (lf 136349911810076) (lf 112709673787525) (lf 112709673787525)) (lf 3288719375) (lf 1728659) (lf 8121147495)) (node (node (lf 30238247673863) (lf 138550679928886) (lf 30238247673863) (lf 30238247673863)) (lf 100617260679318) (lf 16980353229) (lf 3358995)) (node (lf 52231030431771) (lf 11953832472922519257092) (lf 108203214782563847118569510) (lf 3162439))) (node (node (node (lf 4630683653) (lf 3211649) (lf 4630683653) (lf 4630683653)) (lf 26940786663461) (lf 5436465223) (lf 16040911055)) (node (node (lf 113811198713999) (lf 12080021539) (lf 113811198713999) (lf 113811198713999)) (lf 26941055115281) (lf 12618104419007622332438) (lf 2056379)) (node (node (lf 118209782145159) (lf 16912449603) (lf 118209782145159) (lf 118209782145159)) (lf 4094124083) (lf 123710025195679) (lf 3391773)) (node (lf 53328528793625) (lf 47833655336967) (lf 66527500755017) (lf 3244369))) (node (node (node (lf 4765048839) (lf 136349106503696) (lf 4765048839) (lf 4765048839)) (lf 483373) (lf 1712209) (lf 132507057856689)) (node (node (lf 10403094675) (lf 109962437656616) (lf 10403094675) (lf 10403094675)) (lf 11879653521) (lf 2039961) (lf 2048238)) (node (node (lf 50029859676187) (lf 136353804124246) (lf 50029859676187) (lf 50029859676187)) (lf 16980091067) (lf 6510321745) (lf 3195179)) (node (lf 15100813469) (lf 8486466154191170060422) (lf 128108608659625) (lf 3375457))) (node (node (node (lf 40134925950981) (lf 15771828248) (lf 40134925950981) (lf 40134925950981)) (lf 7315267629) (lf 132505178595473) (lf 811059)) (node (node (lf 99516339626131) (lf 126455917625396) (lf 99516339626131) (lf 99516339626131)) (lf 33538661720085) (lf 68725987057755) (lf 3285391)) (node (node (lf 85837127663781805736280084) (lf 131956831289446) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1548465) (lf 107598678076773038304280612) (lf 3408183)) (node (lf 88255274378863047984037892) (lf 647235) (lf 876643) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (lf 88859811120685952352403462) (lf 7315496973) (lf 130307497500845)) (node (node (lf 112710479093893) (lf 98966650126366) (lf 112710479093893) (lf 112710479093893)) (lf 7449468967) (lf 1728709) (lf 7986798647)) (node (node (lf 47832446984211) (lf 14362894422) (lf 47832446984211) (lf 47832446984211)) (lf 1499289) (lf 9298167940976811278492) (lf 3211543)) (node (lf 86441664369572614550765582) (lf 15369576645) (lf 1071984270166999206) (lf 3375433))) (node (node (node (lf 11074084997) (lf 85771570872336) (lf 11074084997) (lf 11074084997)) (lf 10920688686960707141640) (lf 7449731143) (lf 8855513644349823500462)) (node (node (lf 82209907356971112272592904) (lf 14362001443) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11216124826914795126800) (lf 14430036119) (lf 8389615709)) (node (node (lf 18143619768341) (lf 125357748158536) (lf 18143619768341) (lf 18143619768341)) (lf 12685107355) (lf 15101321375) (lf 3227941)) (node (lf 53328528777233) (lf 98530627489893313900199942) (lf 62129454227529) (lf 3490135))) (node (node (node (lf 13355786375) (lf 10200834072) (lf 13355786375) (lf 13355786375)) (lf 876591) (lf 53331750412305) (lf 1085498367650955440)) (node (node (lf 14161240211) (lf 126455112319016) (lf 14161240211) (lf 14161240211)) (lf 3691421747) (lf 6241869907) (lf 8389599345)) (node (node (lf 87421711769747) (lf 15033262176) (lf 87421711769747) (lf 87421711769747)) (lf 12685058205) (lf 15101321437) (lf 3326251)) (node (lf 303139) (lf 44535120437257) (lf 136904835915945) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 86871887822876) (lf 40134926082057) (lf 40134926082057)) (lf 11879686309) (lf 132505178579089) (lf 2056403)) (node (node (lf 99516339626117) (lf 138550545711156) (lf 99516339626117) (lf 99516339626117)) (lf 11363716796102272647188) (lf 12839366271999406604316) (lf 3482023)) (node (node (lf 103914654638235) (lf 16108052592) (lf 103914654638235) (lf 103914654638235)) (lf 565315) (lf 130307497681061) (lf 3211583)) (node (lf 125906229502117) (lf 876635) (lf 2056427) (lf 3309933)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 14027432077) (lf 1957999)) (node (node (lf 918828891648401540) (lf 117658348077086) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702671) (lf 120960373522580) (lf 2040041)) (node (node (lf 84023517546408279781031942) (lf 15302418532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 2039989) (lf 53332690001999) (lf 3408153)) (node (lf 999887088878043278) (lf 125907840311429) (lf 1908841) (lf 3539273))) (node (node (node (lf 13221601413) (lf 100065222246416) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331913224) (lf 16040730831) (lf 7584194609)) (node (node (lf 7674566190327676371080) (lf 1925155) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702673) (lf 1761481) (lf 114852565098911132447113276)) (node (node (lf 10330320810210796666888) (lf 136352864600136) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1548349) (lf 14967038159) (lf 3227943)) (node (lf 10805829785) (lf 113812943986823) (lf 57731139051561) (lf 3244381))) (node (node (node (lf 13355901063) (lf 10201096216) (lf 13355901063) (lf 13355901063)) (lf 1532077) (lf 62128917192777) (lf 958547)) (node (node (lf 29138736029715) (lf 138549740404776) (lf 29138736029715) (lf 29138736029715)) (lf 3691405331) (lf 104576584825608357357961242) (lf 211114555015280)) (node (node (lf 120407060603027) (lf 138553498501216) (lf 120407060603027) (lf 120407060603027)) (lf 16980091037) (lf 1013431976714698912) (lf 3260721)) (node (lf 1351717) (lf 12101532530700077023240) (lf 136904835899561) (lf 3424613))) (node (node (node (lf 110512261111943) (lf 100066027552796) (lf 110512261111943) (lf 110512261111943)) (lf 11611185293) (lf 8265082710607389065360) (lf 1728691)) (node (node (lf 6641530511650192507012) (lf 117659958689846) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846776247694688404) (lf 16980353243) (lf 3178761)) (node (node (lf 121506572230797) (lf 16913358972) (lf 121506572230797) (lf 121506572230797)) (lf 1614019) (lf 1044961022799544484) (lf 3350935)) (node (lf 1026915284316102788) (lf 1794253) (lf 68726792429645) (lf 3244399)))) (node (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (lf 819750800968704134) (lf 15906611405) (lf 132507192058063)) (node (node (lf 96216999387271) (lf 131951999451166) (lf 96216999387271) (lf 96216999387271)) (lf 16040452239) (lf 52232641372183) (lf 2072827)) (node (node (lf 118209782145171) (lf 16107044931) (lf 118209782145171) (lf 118209782145171)) (lf 2039961) (lf 52232641437727) (lf 3522841)) (node (lf 18144022470681) (lf 47834058006599) (lf 57731273498665) (lf 3293515))) (node (node (node (lf 2617319431) (lf 117657408552976) (lf 2617319431) (lf 2617319431)) (lf 15637749925) (lf 13893165199) (lf 132507192107185)) (node (node (lf 7674638256168252833928) (lf 98967321215016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 2040033) (lf 1139548160517701820)) (node (node (lf 1261025489527668744) (lf 126458199326806) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68723570810925) (lf 8265145767599913156766) (lf 3457321)) (node (lf 88521223381137) (lf 127007486173319) (lf 66527500509225) (lf 3244383))) (node (node (node (lf 40133852209159) (lf 123155503644696) (lf 40133852209159) (lf 40133852209159)) (lf 1417261) (lf 101553901350691461298487312) (lf 1007715)) (node (node (lf 29138736029701) (lf 109963242962996) (lf 29138736029701) (lf 29138736029701)) (lf 12550856883) (lf 14967070875) (lf 3195139)) (node (node (lf 981886983818403986) (lf 131956697071716) (lf 981886983818403986) (lf 981886983818403986)) (lf 9298010295745849426076) (lf 1053968771944571074) (lf 3473717)) (node (lf 55528894308389) (lf 8560226109437932765320) (lf 9150634525732254580904) (lf 3359079))) (node (node (node (lf 7379454317793297612932) (lf 123155772080156) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8707709976289488437388) (lf 5839151123) (lf 8121131061)) (node (node (lf 47830433718291) (lf 12214689846) (lf 47830433718291) (lf 47830433718291)) (lf 11437512784544503578662) (lf 16980386013) (lf 3326223)) (node (lf 8117414157133615939724) (lf 1613893) (lf 57731273252903) (lf 3227973)) (node (lf 56628003282983) (lf 1679437) (lf 139104396091621) (lf 3482023))))) (node (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (lf 56628540137479) (lf 7315497029) (lf 132507057627309)) (node (node (lf 95118293082253) (lf 138548935098396) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 14698602707) (lf 8121147479)) (node (node (lf 47830433718279) (lf 13422362691) (lf 47830433718279) (lf 47830433718279)) (lf 1499317) (lf 14832738461) (lf 3178773)) (node (lf 52228882882575) (lf 11953940561512599404548) (lf 131407277777063) (lf 3211591))) (node (node (node (lf 4630814725) (lf 3309953) (lf 4630814725) (lf 4630814725)) (lf 22542605918217) (lf 6376005711) (lf 16040911023)) (node (node (lf 927837190414786694) (lf 12214255651) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695672361) (lf 12618104422856248573974) (lf 16846119099)) (node (node (lf 7895918115861830975622) (lf 16913031292) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4228341787) (lf 15101321431) (lf 3490077)) (node (lf 53328528793617) (lf 56629748359175) (lf 66527500754985) (lf 3359063))) (node (node (node (lf 9597689991) (lf 138548129792016) (lf 9597689991) (lf 9597689991)) (lf 876589) (lf 53331750412361) (lf 1085498367919587536)) (node (node (lf 12013707411) (lf 117659019165736) (lf 12013707411) (lf 12013707411)) (lf 16174686377) (lf 1117015867253129368) (lf 2048222)) (node (node (lf 50031738740763) (lf 138552827412566) (lf 50031738740763) (lf 50031738740763)) (lf 139100906021045) (lf 6510321697) (lf 3244331)) (node (lf 15100813465) (lf 8486466157489704943750) (lf 136905372803303) (lf 3408225))) (node (node (node (lf 22541666230281) (lf 131951596797976) (lf 22541666230281) (lf 22541666230281)) (lf 4094009381) (lf 132505178579145) (lf 679987)) (node (node (lf 10537312403) (lf 12080472116) (lf 10537312403) (lf 10537312403)) (lf 11363464594523139899412) (lf 68725718605853) (lf 3293443)) (node (node (lf 85837127663781805736280076) (lf 136354877866086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1548449) (lf 107598678058756990325784612) (lf 3473719)) (node (lf 125905692598437) (lf 745551) (lf 1941739) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (lf 100617059377319) (lf 14027432133) (lf 8855504637150434525356)) (node (node (lf 112711552835717) (lf 100066161770526) (lf 112711552835717) (lf 112711552835717)) (lf 4228243471) (lf 1728661) (lf 7986667575)) (node (node (lf 47830836371463) (lf 15033172035) (lf 47830836371463) (lf 47830836371463)) (lf 2039991) (lf 1826911) (lf 3227927)) (node (lf 720663361889681550) (lf 125907571875973) (lf 1044962122311188646) (lf 3408201))) (node (node (node (lf 13221568645) (lf 86871082516496) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331929636) (lf 7449862223) (lf 1974385)) (node (node (lf 82209907429036952849072136) (lf 15033172003) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879702697) (lf 122609976533143) (lf 8389501021)) (node (node (lf 13745439023113) (lf 126457259802696) (lf 13745439023113) (lf 13745439023113)) (lf 12550824091) (lf 14967070935) (lf 3309861)) (node (lf 53328528744465) (lf 98531217785703672605851654) (lf 62129454227497) (lf 3539287))) (node (node (node (lf 11208351879) (lf 92369177608216) (lf 11208351879) (lf 11208351879)) (lf 483363) (lf 53331750395977) (lf 1085497268139327664)) (node (node (lf 7748434236364146507923) (lf 11275165736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 6376087635) (lf 8389599329)) (node (node (lf 102815008792731) (lf 15772418144) (lf 102815008792731) (lf 102815008792731)) (lf 16980091061) (lf 15101321425) (lf 3178801)) (node (lf 319523) (lf 12101532530700077023300) (lf 136905372803301) (lf 3539297))) (node (node (node (lf 79791760605864921497911300) (lf 10469269532) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879686285) (lf 132506252353737) (lf 2056371)) (node (node (lf 10537312389) (lf 12214362166) (lf 10537312389) (lf 10537312389)) (lf 11363716799950764670996) (lf 15101305051) (lf 3514795)) (node (node (lf 86322065875085) (lf 16643981419) (lf 86322065875085) (lf 86322065875085)) (lf 581699) (lf 130307766132901) (lf 3277119)) (node (lf 125905692565637) (lf 12175328519692063703106) (lf 1941613) (lf 3342701)))) (node (node (node (node (lf 106662426886276) (lf 3219847) (lf 106662426886276) (lf 106662426886276)) (lf 100617059360903) (lf 14832738501) (lf 62129856897103)) (node (node (lf 918828892453707908) (lf 123155906297886) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040468655) (lf 1761367) (lf 2056315)) (node (node (lf 118209782161559) (lf 15435874371) (lf 118209782161559) (lf 118209782161559)) (lf 16711590057) (lf 53332690001951) (lf 3424537)) (node (lf 999887088878010510) (lf 15369543813) (lf 62129454243941) (lf 3162443))) (node (node (node (lf 11074183301) (lf 9664225296) (lf 11074183301) (lf 11074183301)) (lf 11342766245) (lf 14027448463) (lf 7583965233)) (node (node (lf 7674638247921714299016) (lf 16107044899) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16174686383) (lf 2040023) (lf 139105000063196)) (node (node (lf 1261025489527685140) (lf 138551887888456) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 33539064504349) (lf 122609976598687) (lf 3309863)) (node (lf 10805829777) (lf 127008023060679) (lf 66528037642313) (lf 3277149))) (node (node (node (lf 13356032135) (lf 13087473688) (lf 13356032135) (lf 13356032135)) (lf 1925293) (lf 53331750363153) (lf 958515)) (node (node (lf 29139004465171) (lf 100067638165556) (lf 29139004465171) (lf 29139004465171)) (lf 12282405043) (lf 14967087323) (lf 211114555015264)) (node (node (lf 120409073885339) (lf 126459138850916) (lf 120409073885339) (lf 120409073885339)) (lf 139100905971885) (lf 1859683) (lf 3326257)) (node (lf 29140078370853) (lf 12101532530700077006856) (lf 128108474212521) (lf 3457381))) (node (node (node (lf 92918464454789) (lf 13087506460) (lf 92918464454789) (lf 92918464454789)) (lf 15906218149) (lf 8855378520966094717072) (lf 137454121795762)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 14832853149) (lf 3178765)) (node (node (lf 103914386137229) (lf 136355548954736) (lf 103914386137229) (lf 103914386137229)) (lf 1630403) (lf 1062975421309026468) (lf 3547567)) (node (lf 1026919682362613892) (lf 1695939) (lf 68726792429613) (lf 3260783)))) (node (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (lf 1035923583082487942) (lf 15906480269) (lf 132507192058031)) (node (node (lf 113809185431687) (lf 136350046027806) (lf 113809185431687) (lf 113809185431687)) (lf 1071953480082833550) (lf 12618104422856248672326) (lf 16980599003)) (node (node (lf 100615985488007) (lf 16107724912) (lf 100615985488007) (lf 100615985488007)) (lf 1116992775226982552) (lf 12913153249393756454942) (lf 3244315)) (node (lf 18144022470673) (lf 56630151028807) (lf 66528037642343) (lf 3342667))) (node (node (node (lf 4764803079) (lf 123154966773776) (lf 4764803079) (lf 4764803079)) (lf 15637815465) (lf 16040845519) (lf 132507192074449)) (node (node (lf 1543675923) (lf 100066832859176) (lf 1543675923) (lf 1543675923)) (lf 132503030833321) (lf 1843353) (lf 139104060407996)) (node (node (lf 1319065) (lf 14362173526) (lf 1319065) (lf 1319065)) (lf 68723570810909) (lf 1843297) (lf 3506473)) (node (lf 10805813401) (lf 127008023044231) (lf 132506789404901) (lf 3277151))) (node (node (node (lf 40134925950983) (lf 125354526933016) (lf 40134925950983) (lf 40134925950983)) (lf 3288703013) (lf 132505178595529) (lf 1007699)) (node (node (lf 29139004465157) (lf 117659824472116) (lf 29139004465157) (lf 29139004465157)) (lf 12282388627) (lf 16846119067) (lf 3227907)) (node (node (lf 981886983952621714) (lf 136354743648356) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638576148511) (lf 1876069) (lf 3506485)) (node (lf 55528088969221) (lf 647245) (lf 9150666052579047833768) (lf 3408231))) (node (node (node (lf 42333143965709) (lf 125354795368476) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 6107586579) (lf 8389566565)) (node (node (lf 17044108140551) (lf 15772074038) (lf 17044108140551) (lf 17044108140551)) (lf 11437512784544503578646) (lf 15101304989) (lf 3457297)) (node (lf 8117414155484147122316) (lf 55530505183301) (lf 108203214782563847118798918) (lf 3260741)) (node (lf 30239321546759) (lf 5436448837) (lf 132507057823949) (lf 3539313))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375481) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88858040197222780681601030) (lf 5167947789) (lf 139104127590605)) (node (node (lf 112710479126669) (lf 10603487262) (lf 112710479126669) (lf 112710479126669)) (lf 4228243495) (lf 14430134419) (lf 8121147447)) (node (node (lf 47832447000599) (lf 13423370312) (lf 47832447000599) (lf 47832447000599)) (lf 16711606453) (lf 16980353181) (lf 3227925)) (node (lf 52231030431759) (lf 13758963909) (lf 131407143297191) (lf 3260743))) (node (node (node (lf 9463472261) (lf 3342721) (lf 9463472261) (lf 9463472261)) (lf 26940786663433) (lf 7449747535) (lf 131407143362735)) (node (node (lf 927837191354310790) (lf 1597475) (lf 927837191354310790) (lf 927837191354310790)) (lf 62125695639569) (lf 14967038151) (lf 2072701)) (node (node (lf 7896026202252887867526) (lf 117661166649416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8254873627) (lf 15101321423) (lf 3522845)) (node (lf 18143888220177) (lf 56630687948871) (lf 57731273269289) (lf 3408215))) (node (node (node (lf 10134560903) (lf 85772107743256) (lf 10134560903) (lf 10134560903)) (lf 385059) (lf 62127843434569) (lf 1085498367919587504)) (node (node (lf 10403111059) (lf 123156577386536) (lf 10403111059) (lf 10403111059)) (lf 16174686353) (lf 1794139) (lf 1949918)) (node (node (lf 10404369013426501156891) (lf 125359358771296) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 139100906021021) (lf 6510223393) (lf 3260715)) (node (lf 15100813457) (lf 1646665) (lf 132506789404873) (lf 3440993))) (node (node (node (lf 40133852274697) (lf 136349643374616) (lf 40133852274697) (lf 40133852274697)) (lf 7315365933) (lf 132506252353741) (lf 111830139851395718072385586)) (node (node (lf 12147925139) (lf 131953475846196) (lf 12147925139) (lf 12147925139)) (lf 11363716799950764785700) (lf 68725987057741) (lf 3326211)) (node (node (lf 85837127663781805736230924) (lf 138553901154406) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12617908384) (lf 107598678076773038304034852) (lf 3506487)) (node (lf 125906229469349) (lf 876623) (lf 1958123) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 14832771277) (lf 9298240007368015970476)) (node (node (lf 112711552966797) (lf 13087522846) (lf 112711552966797) (lf 112711552966797)) (lf 7449600047) (lf 1810629) (lf 2039929)) (node (node (lf 47832447049751) (lf 15033983072) (lf 47832447049751) (lf 47832447049751)) (lf 1482921) (lf 53332690034775) (lf 3277079)) (node (lf 8191075032088930599054) (lf 15369609413) (lf 1071984270166769830) (lf 3457353))) (node (node (node (lf 10000375941) (lf 92368640737296) (lf 10000375941) (lf 10000375941)) (lf 10920940888539839889416) (lf 14027448519) (lf 7584211053)) (node (node (lf 114910844559501) (lf 15301640227) (lf 114910844559501) (lf 114910844559501)) (lf 97318524493969) (lf 999917328870719638) (lf 8389500989)) (node (node (lf 18143619751945) (lf 13422649416) (lf 18143619751945) (lf 18143619751945)) (lf 16845856923) (lf 122610245099679) (lf 3162407)) (node (lf 88521357631633) (lf 98531217821735768159698950) (lf 66527500738633) (lf 3391835))) (node (node (node (lf 13355835527) (lf 98966247473176) (lf 13355835527) (lf 13355835527)) (lf 10994736881380318609442) (lf 53331750395921) (lf 974965)) (node (node (lf 1220629) (lf 131952670539816) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 6376087579) (lf 8389533793)) (node (node (lf 120407194837147) (lf 131956428636256) (lf 120407194837147) (lf 120407194837147)) (lf 12684992669) (lf 15101321377) (lf 3211569)) (node (lf 417827) (lf 12101424440460528091144) (lf 132506789388489) (lf 3375461))) (node (node (node (lf 92918464454791) (lf 92369446043676) (lf 92918464454791) (lf 92918464454791)) (lf 15906250925) (lf 132505178546321) (lf 1859795)) (node (node (lf 12147990677) (lf 13087719478) (lf 12147990677) (lf 12147990677)) (lf 12685058213) (lf 139103322218715) (lf 3547567)) (node (node (lf 103914386186389) (lf 16644923512) (lf 103914386186389) (lf 103914386186389)) (lf 680003) (lf 1062977070778040516) (lf 3309887)) (node (lf 125906229436549) (lf 1695949) (lf 68727060930661) (lf 3162479)))) (node (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (lf 127005875364007) (lf 15906480325) (lf 13503521126143666798638)) (node (node (lf 9961593105864873598982) (lf 125354929586206) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11745419407) (lf 52232641470535) (lf 8389615707)) (node (node (lf 100615985488019) (lf 15436636262) (lf 100615985488019) (lf 100615985488019)) (lf 1384601) (lf 53332689936415) (lf 3473689)) (node (lf 999886538786652302) (lf 8412634141899923931268) (lf 66527500755045) (lf 3195211))) (node (node (node (lf 13221798021) (lf 13087408144) (lf 13221798021) (lf 13221798021)) (lf 11342766217) (lf 14966972615) (lf 111225344864161882050265136)) (node (node (lf 7674638256168252850316) (lf 16643981347) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849681) (lf 1761433) (lf 139105000063164)) (node (node (lf 1261021641035644936) (lf 123159664394326) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723570860085) (lf 14967038111) (lf 3375401)) (node (lf 123705863954577) (lf 127007083520135) (lf 66528037642281) (lf 3162463))) (node (node (node (lf 1122313) (lf 109961363914776) (lf 1122313) (lf 1122313)) (lf 1532079) (lf 62127843385361) (lf 974931)) (node (node (lf 15944596496389) (lf 12080144436) (lf 15944596496389) (lf 15944596496389)) (lf 12550840499) (lf 16846135515) (lf 3162371)) (node (node (lf 120409073901723) (lf 15301697636) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971869) (lf 6913040483) (lf 3375413)) (node (lf 55528357437477) (lf 14027399367) (lf 132506789159081) (lf 3506533))) (node (node (node (lf 110510650499205) (lf 109961632350236) (lf 110510650499205) (lf 110510650499205)) (lf 15906349229) (lf 1728595) (lf 8389599349)) (node (node (lf 17044108140563) (lf 125356540198966) (lf 17044108140563) (lf 17044108140563)) (lf 34638307581975) (lf 139103053766813) (lf 3244301)) (node (node (lf 8117288054694580748428) (lf 138554572243056) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1728707) (lf 1062977070777794724) (lf 3178821)) (node (lf 1368103) (lf 1794243) (lf 110016382146554406048989228) (lf 3285391)))) (node (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (lf 1035927981531652230) (lf 8707854109071898083468) (lf 16175194319)) (node (node (lf 96217938927759) (lf 138549069316126) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 12617996332616565440534) (lf 16980598971)) (node (node (lf 118208171532423) (lf 16643981379) (lf 118208171532423) (lf 118208171532423)) (lf 1531963) (lf 12913148743045081579550) (lf 3277083)) (node (lf 53328528793629) (lf 43435608825863) (lf 62129454243913) (lf 3178833))) (node (node (node (lf 2617434119) (lf 126453501706256) (lf 2617434119) (lf 2617434119)) (lf 15637749897) (lf 14966972559) (lf 132507191877809)) (node (node (lf 82814444134824463330082835) (lf 11274838056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686289) (lf 2040009) (lf 16846282975)) (node (node (lf 1253513) (lf 15772336214) (lf 1253513) (lf 1253513)) (lf 12685107381) (lf 6510338129) (lf 3522857)) (node (lf 10805813393) (lf 7896134315035445444742) (lf 136904835916005) (lf 3318163))) (node (node (node (lf 22541666164741) (lf 126454038577176) (lf 22541666164741) (lf 22541666164741)) (lf 4094042157) (lf 132506252353743) (lf 1007667)) (node (node (lf 10182728842672787832836) (lf 123157382692916) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 837769598330101906) (lf 9224371956933029675162) (lf 3252619)) (node (node (lf 1286173) (lf 138553766936676) (lf 1286173) (lf 1286173)) (lf 34638307647519) (lf 59930162274341) (lf 3522869)) (node (lf 55528894341157) (lf 630851) (lf 893035) (lf 3457383))) (node (node (node (lf 9887797121270329483268) (lf 126454307012636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 1761491) (lf 8389566517)) (node (node (lf 30238650343447) (lf 131953610063926) (lf 30238650343447) (lf 30238650343447)) (lf 11437512780695877238806) (lf 123709890863261) (lf 3490065)) (node (lf 8117414157133615890572) (lf 55530236715013) (lf 108203214782563847118798886) (lf 3293509)) (node (lf 56628540153895) (lf 7315529805) (lf 132507057823917) (lf 3359091))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f424bdc3a10939 0x195c24f47d19036 0x1bc43d2849f894a 0x195e09c84a58e22) (w 0x1064049497d8a2a 0x25fe28a849e8127 0x1e2c3d2c8210f49 0xbfa4c1c49f1303)) (q (w 0x1d9c4c2c5810cc6 0x1eac37586ed0fbe 0x169c0ff849f0f52 0x1d82375c68d0742) (w 0x262638889879042 0x262e165813505fa 0x5f240cc81b1031 0x1b0220ac419082a))) (q (q (w 0xcac0ae498d8cd6 0x1c424c7c17702fe 0x19c09c84a10f4a 0x196433284a09323) (w 0x265616582fc9327 0x1a6c35a4997821e 0x266e06c82e89333 0x267616e82db02b5)) (q (w 0x23824bfc10112fd 0x267e47388eb0bf6 0x26864a981b9113d 0x236a4d1c5570af9) (w 0x24ca4d2c8e9097e 0x215a4d3c4c30982 0x269c43389a9897e 0x1c8e40d87229357)))) (q (q (q (w 0x22724d6c69b0d71 0x26624d7c9510372 0x20543cb49b18bf6 0xc6c18b88d09367) (w 0x26de25e88c6936b 0x199a4dcc34d1359 0x24a23ffc6f10ffe 0x1b124ddc4bd0982)) (q (w 0x1fec3d449bd8a6e 0x186436149bf8fbe 0x226c4e1c69b1383 0x1f224e2c899113e) (w 0xc9c0a447c98f96 0xc64433432789a2 0x1ada268c9b5109a 0x130447849c78d36))) (q (q (w 0x1b8e37186f89393 0xbea37cc597128d 0xbea144c28d0512 0xb2c175428d8ec2) (w 0xbb432a82e49397 0xbb62fd86bc85cb 0x1e6a376c6ed0e49 0x93c1f687490f7e)) (q (w 0x179c31082588e4b 0x273e1a18351139b 0x1d2a4e8c0e70029 0x20223a5c24f0dd2) (w 0x15924e9c7591036 0xd5c35c49d58cc6 0x275e34f825886af 0x1d62386c8050e19))))) (q (q (q (q (w 0x248400a49d99036 0x142430086bc9243 0x276e3e5875c8a13 0x277643285a910b9) (w 0x1af24efc1c5126d 0x20843ed49e18bda 0x16044f2c7cf13c7 0x27a634e84de93cf)) (q (w 0x137a3a4c749049d 0x6520a9c48902a6 0x52244c1b90a56 0x13a40b3488f911e) (w 0x274607889d093d7 0x27b63ac881b0e71 0x1b024f7c38b0ae5 0x43c42449f18d36))) (q (q (w 0x27d6034882893e7 0x1d144fbc8050db9 0x9d430749f9800e 0x9624fdc56f0ae6) (w 0x1e621a2c34506aa 0x27de1f6800713ee 0x1b1a4fec2cb05cd 0x12fc25a83bf086e)) (q (w 0x27fe2c3805506ea 0x13de0a784f709bd 0xbea500c6070add 0xd6412c4a038596) (w 0x1ba43734347868e 0x1b9e16d867486b3 0x1d9c374c7cb0f55 0x28160ed822c8f57)))) (q (q (q (w 0xfe2503c33306cd 0x192c323842f0c0a 0x9bc3224a0986ea 0x1a344cb4a0b8c96) (w 0x2836350853a932f 0x282e3228a0b0c21 0xbfa507c6a304b1 0xb2c24f87ab8f56)) (q (w 0x4044be4a11820e 0x1e463e5879092fb 0x1a38dc6ef0e35 0xa3236ec6df0dba) (w 0x1c4c09d428d8de2 0xa4614883668dbf 0x191c32584110c21 0x28562d983d09427))) (q (q (w 0x285250bc0650271 0x1bbc39f4a1580d6 0x1da637787688e7f 0x5ea50cc20f04b1) (w 0x1bbc3af4a1b829a 0x27e64fc824e8ddf 0xbea3a2c745049d 0x1ac1e84a1d8cc6)) (q (w 0x28860cc813a943f 0x9623ccc79907d9 0x53c26f433f867e 0x1c4a0a7c6a10a62) (w 0x4ec3acc7591036 0x28963e8878c9447 0x1c5c3c7c7fb0f1d 0x28a606482de944f)))))) (q (q (q (q (q (w 0x20ba515c2c905e5 0x15c2516c06b00ce 0x262409c4a2f8c12 0x1b6436b80069463) (w 0x1b663fd873a8daf 0x1eac251473b8e2e 0x28d607a849e9467 0x20ea507c5eb141d)) (q (w 0x40c09c4a3780ca 0x25f60d1897c9473 0xcc238ac80b0e29 0x1a6c3614a3b85b6) (w 0xc0432c82f8947b 0xc0618688f285f3 0xbaa51fc1011119 0xb2c17f4a418eb2))) (q (q (w 0x124c1bd83ce9487 0x28463468a10948b 0x4ea523c3950ae5 0x16cc1174a4981b6) (w 0x1d8417f4a4b83b6 0x1d8607f86f18de2 0xba2526c0570171 0x193c4edc71913b6)) (q (w 0x289e5138138949f 0xba4528c0cf0925 0x29560358a4a94a7 0x295e24182dd0ce9) (w 0x2966072814b0199 0x28ca52dc8210e6d 0xcb433a4a338d1a 0x26cc3dc4a5d865e)))) (q (q (q (w 0x2924d9c51f07da 0xd2419f40a5852e 0x297e25d894e867f 0x15c2530c4bb12a5) (w 0x1cfc1164a63882e 0x299e331856294cb 0x1d7c3e98a6985d6 0x207c40e87751016)) (q (w 0x192c20886468ebf 0x202e03582308fa7 0x19842be481d8b72 0x115c1e94a6b8946) (w 0x29be04f80b894db 0x1632538c4b91265 0x492539c5bf0ab2 0x96253ac00b0012))) (q (q (w 0xd3c0be4a778c4a 0x236129808d02ba 0x1b1208dc11b1241 0x12040ad4a798a4a) (w 0x1ac032883894f7 0xd344b9833e94fb 0xd041a7825894ff 0x2a0e29586c49503)) (q (w 0x5fa3bcc8150ef1 0x19842c04a8584e6 0x27461ba89d0950f 0x162a4c0c98107a1) (w 0x1f2c3eb4a898ab2 0x1f7e3fd87de8faf 0x1f523edca5b0fb5 0xe642c647d58ff6))))) (q (q (q (q (w 0x2a1c2514a5b83ee 0x127c3d288069517 0x2a3e0a68330951b 0x5e2548c4fb0d79) (w 0x16944964a93829a 0x17ec35b4a958b76 0x25041d08930952f 0x2a6e025858c9533)) (q (w 0x164454ec6690d85 0x2a861bd83d4953f 0x2a8e2e7846d0c95 0x1a552c41d0129) (w 0x7fc4b2435986b2 0x2aa61378574954f 0x2aae2db85b112b5 0x2ab647f810f1135))) (q (q (w 0x2e2557c3a10b05 0x184c3614ab18132 0x2ad62ab857e9567 0x160255bc03102fd) (w 0x1a241d08ab98aae 0x2af650786c29577 0x25da55fc4bb10cd 0x1c62560c845054e)) (q (w 0xd0c12c47d78fae 0x95c1ad4ac386a2 0x15642c44ac584a2 0x1b143108a0e958f) (w 0x16dc4984ac98d8e 0x43c4814acb8b76 0x19a42ba4acd913e 0x2b4650786c4959f)))) (q (q (q (w 0x2b4e018827303e5 0x292049c0330125 0xdd41e240a5809a 0x18ae2f3862a878b) (w 0x156a1e0c3750781 0xdd41df455b86f2 0xe5e1b98396877f 0x18321e1c3750785)) (q (w 0x1794307460d8bca 0x18462f286108c1f 0x17e2196c32d1451 0x177c2fb45f98bbe) (w 0x81e0e682068bef 0x822105c1cd0415 0xdac1c24209839a 0xeae1b683aa870b))) (q (q (w 0xeb21d7c36d075d 0x178430b43ad86da 0xe0e1b583828c2f 0x272a0f1c1cb03c5) (w 0x166455d49cb8cf6 0x25ee344897a9453 0x1d7a12ac2551411 0xfcc046475f8d02)) (q (w 0x1b963728006811b 0x1a36dc6db000d 0x1c0c05f40078dc2 0x1b863a0824e817f) (w 0x93a381c743049d 0x1e541f6424f8e8e 0x1d0e3cb83ec8e83 0xfb23a3c79b07d9))))))) (q (q (q (q (q (q (w 0x1ebc26943ed8f3a 0x1e56400866689a7 0x1ca2333c8030ccd 0x208405f47299042) (w 0x134e40d84d2817f 0x1bf23cac81b0f29 0x1f2c37f46fd8ff6 0x1c663e587188dff)) (q (w 0x1c02393c7750e4d 0x204c39747018eea 0x1dd640987828e5f 0x1fba3c1c8130f6d) (w 0x204c37047979026 0x1d0640987408dc3 0x1b6a3cdc8150fcd 0x205438146db902a))) (q (q (w 0x1d0e40a87428e07 0x1caa383c8050e0d 0x2014399472b900a 0x1dee402877a8e67) (w 0x1df23cec7f70fe9 0x1fdc3a9477d8fee 0x1e1e3fb87868ea7 0x93a003c7f7000d)) (q (w 0x1efc390424f8fee 0x1dfe3df877e8e43 0x1d1a372c7bf0dc9 0x1dcc3b847478f7e) (w 0x1bee3b986fa8ee3 0x523aac7730ea9 0xddc00a43f587ea 0xdce1b9801486ef)))) (q (q (q (w 0x523b9c8a70029 0xdd400a436986d2 0xde61bc801486eb 0x521f8c3f10029) (w 0x230400a43f787ee 0x1ede48980148f5f 0x523dfc9070029 0x247400a47cb924a)) (q (w 0x1fbe48580148fcf 0x523fac8ef0029 0x215400a47f7922e 0x200648780148ff7) (w 0x52401c8d90029 0x21d400a4805906e 0x4e00983f8802b 0xfe2006c00d07f1))) (q (q (w 0x2c04640118022 0xfe60ed8a68811b 0xb9a409c1db0acd 0x24aa40ac1db13aa) (w 0x27e240dc5bb0b62 0x764410c2cf059a 0x205241bc2e505d2 0x205634089d90fa2)) (q (w 0x3400880131241 0x119c322485592de 0x149c00848758bfa 0x9dc35c48a78a42) (w 0x274c174460d8c1a 0x236c1d088e29183 0x172430c864691b3 0x241e34d86c491df))))) (q (q (q (q (w 0x127c23d83a30db9 0x16d4495490b8942 0x16a44b1490f8b52 0x183435a49138b2e) (w 0x19dc33c895e8c1b 0x19e433d88e0922f 0x236c2d788e0923b 0x17fc1078a0e924b)) (q (w 0x186447786c30b16 0x124a504c5d10ab2 0x114c1ea4a6986f6 0x1ae413789d69577) (w 0x8044fc49d78d7a 0xacc12c41fb83f6 0x15c05d4ad5857e 0x8840e98ad30466))) (q (q (w 0x2b6607c86dc95af 0x2ad256dc0d70275 0x14343604add83fe 0x72c1164adf8c26) (w 0x121427b4ae1839a 0x1ff227bc69d0a5e 0x464066452f8e36 0x38c0a582d9090e)) (q (w 0x25bc56a8842819b 0x44c003870e8233 0x121e16982fc8297 0x1b6440647fd81f2) (w 0x16dc2d6895c95c7 0x2b9e29b890695cb 0x1584574c5ed138d 0x2bae1b583711222)))) (q (q (q (w 0x10f4576c52d10a9 0x1c22577ca3d120e 0x3fc09c4709800e 0x158c0ee838295e3) (w 0x4d2579c6790ac2 0x160257ac0f901a2 0x106c35c4af783fe 0x1a6c4e38aef15f3)) (q (w 0x106c279885495f7 0x2bf634d89c70d72 0x18da57fc0d10dc9 0x2bec4a1452f8a5e) (w 0xbfa31bc34d0da2 0x1dc05d4b0183fa 0x1c455840778102 0x6a418288729563))) (q (q (w 0x16407e81389607 0x7442b188ae960b 0x40c56c4b078396 0x2c26035813895b3) (w 0x1db2585c0ff05f9 0x93e1908361049e 0xe5a586c5570415 0x5fc24984190066)) (q (w 0x2ac4490441981de 0x13d442a4ab180ee 0x2c462598942961f 0x25e208dc1230235) (w 0x18dc3688b138d9e 0x2c5630189c68c6f 0x916122824b0555 0x4ea125c0fd13ed)))))) (q (q (q (q (q (w 0xfc11749f7819e 0x1cfc38d80590272 0x2c660d88366962f 0xaac2fc879b0e9d) (w 0x17e258dc26307fe 0x8ba58ec7410fca 0xe0c13f8b1f80be 0x1fac3aa877f0556)) (q (w 0x157c20285f90fda 0x177c58e455f84c6 0xaac370874c963b 0x1e7e3a0879e9643) (w 0x1de43a1837115e5 0xbea591c4590f42 0x15842b386630446 0x20243e888110ed2))) (q (q (w 0x2c9e13185f8964b 0x2ca61c183590f01 0x2bca595c36b0046 0x1e6c5938b230bc6) (w 0x2c8e22c87a10ef2 0x23fc47c861913e1 0x4e411382fe965b 0x4ea597c71b0ed2)) (q (w 0x17c2b38b318046 0x3e408186db03ba 0x2bcc3318b2f1667 0x1de43cd8b27160e) (w 0x116459187a107d2 0x1f44408871b0cf2 0x2852591c6871012 0x91259ac36d06d6)))) (q (q (q (w 0x147c4d987bd0ea6 0x2cde0e98a2a848b 0xd9a59cc5e30ac5 0x227c0da8ac90692) (w 0x115409c884501fe 0x240c259893500d6 0x204438d829f060a 0x92e12589b29677)) (q (w 0xbe24d9c34b06cd 0xbea59ec28104fe 0x72c1174b3f8502 0x6d41b34b41839a) (w 0x1c2638480e09687 0x2c361178b0d0ac9 0x1602596cb2d1205 0xc145964b458082))) (q (q (w 0xa1413f8ab4965b 0x1b6c0818b2e968f 0xaac590874f05a2 0x25dc30c89669693) (w 0x20325a5c9070d8e 0x155c34885630faa 0x23ea5a6c6790d06 0x241c45c4b4f860a)) (q (w 0x2c9c1118b4c96a3 0x147c30b83e1156a 0x1a4440389e3168e 0x15f25a9c6830cf2) (w 0x2d4c2148b55885a 0x1e6c3c1879716af 0x2d1c155874f0e9a 0x155c348880713c6))))) (q (q (q (q (w 0x15923c1c6790d06 0x91436e81dd0702 0x2c92122c51f0f76 0xdac1ef8b59964e) (w 0xbec0818663048a 0xa0413f87fd05f2 0x1ef43cd87530556 0x20443b4851f0f72)) (q (w 0x2cca122c8090fa2 0xb443cd8b2f164e 0x1c6c1558b210e9e 0x2bca3a9c3e107d2) (w 0x1fb41d78b2707a6 0x7741ac87810f12 0x1ac2af4b338452 0x2d6e2b18565045e))) (q (q (w 0xbec08186631666 0xa0413f87fd05f2 0x1f44408873f0ed2 0x1a4440787911012) (w 0x1d4a599c6790d0e 0xfa41f08b3307d6 0x1f444088783048a 0x19e434386911012)) (q (w 0x4ec1e98b2a848b 0x1b6c0ee805f0ace 0x2cbc593810301f2 0x2c843a782d10f36) (w 0x2d621f4c71b0556 0xf4c1ac8b2b0fda 0x1c6c11481dd0276 0x1da43fe880f0f22)))) (q (q (q (w 0x40c3318b5b1022 0xa0413f82f905f6 0xf8c1f3842907d2 0x1f443c8824507ba) (w 0x202440787690e7e 0x2cb434386911022 0x14345a886790f06 0xf9e0358382848b)) (q (w 0xd6438487810276 0xfae02f8b3087d3 0xf84267816507d1 0xf741f4442987d6) (w 0x10a40a4851f02ca 0xd6436e87c10e3a 0xdc459780f907d6 0x1f442b185670cc6))) (q (q (w 0x202438d8727162e 0x2cb434386911022 0x98412e825f169a 0xb84122824304c6) (w 0x9162868b510cf2 0x4ec09c80bd06b1 0xf9a130c22903ba 0x9842b3822f07d6)) (q (w 0x1dec3aa82ab04fe 0xf9e58e879907da 0xaac1f4cb471659 0x4e405e86dd0ea2) (w 0x10a611481dd0276 0x1d4e1a6834b1109 0xeac30b85831659 0xaac3a687750f2e)))))))) (q (q (q (q (q (q (q (w 0x4e4035822707d2 0xe045864755960a 0x1d3436d872f00be 0x3dc1f482ab0e9e) (w 0x2c141f384290eaa 0x1c6c39f87d113c6 0x1a444088809100e 0xe065a78b510cf2)) (q (w 0x23b21f3c6831659 0x2d3459643e9860a 0xfa41c0826304ba 0x157c2b1438187ce) (w 0x198c03582290aca 0x1cfc59787d10272 0x1a4440888090e36 0x145c1c0868701fe))) (q (q (w 0x150433c82450a22 0x18dc366850d0a7e 0xe0601f8b44848b 0x1e6c3ce87bb16ad) (w 0x44c385870f0e1a 0x4e409d80bd0702 0x2044403871b13c6 0x2cb434185570d22)) (q (w 0x2aa2afc50d0cf2 0x1b6c371801f012e 0x2d2a371c7b90f7a 0x1b743f487f316a6) (w 0x204438086e30a1a 0xa8433c86870d22 0x25c37d87ec8e17 0x7c2b380ab0bf2)))) (q (q (q (w 0xf8438581dd0046 0xa8415186e30a3e 0x20243e888110e02 0x25e33c86870d22) (w 0x147e59a84b31209 0x25c2168add1695 0x4ec08180f90a3e 0x1c6c4f187910272)) (q (w 0x1a444088807101e 0x2d4433c855f0d0e 0x92a04bc0650a1a 0x2ac00f870900fa) (w 0x4e409d818501ee 0x204438d8701160a 0x2d3c1f483e70d22 0x14345a8867905c2))) (q (q (w 0x204200fc09700ca 0x1a4409c807d8e36 0x92e34380ff0157 0x25c2888517003e) (w 0x150429f824500ca 0x7e36686790c6e 0x25e0cc89b31605 0x88c2148b450271)) (q (w 0x2c6c2b1825d0452 0x278c3e48b470a92 0x201c407871b0fa2 0x155c34888111012) (w 0x2d4459683e90d06 0x91614f80970cf2 0x52a1f3c5371389 0x4e409d8381017a))))) (q (q (q (q (w 0x158c1b583eb0452 0x152458d8b070ac2 0x1f444f187c9168e 0x2024403880f0e36) (w 0x1a0c2ab86911022 0x25c33c824507ce 0x8c2b24245853e 0xe0405e814b03ba)) (q (w 0x1f444f181390276 0x204440488070e36 0xfa434185570d22 0x52e33c8b51165a) (w 0x1e1c30b83ab0af9 0x112c089870f0f3a 0x15241c080bd08aa 0x278c3e481390276))) (q (q (w 0x2044403880f0e36 0xf9c34185570d22 0x91403282a10296 0x25e33c829f012e) (w 0x6a40cc875306cd 0x2c6c2b14113853e 0x2cbc59e82290cc6 0x52e38d87690272)) (q (w 0x91644d89c31131 0xe0a1f3c537113d 0xffc59343e987fa 0x1fa43c083e90ace) (w 0x2c8a1f5c6dd06b2 0x8a41f583e307be 0x20243e8806b00be 0xfae33c86870d22)))) (q (q (q (w 0x10a63668b3b12ed 0xaac1408a2b05f5 0x88c0ee86dd0ea2 0x10a2111c1d304ba) (w 0x19e43438691120e 0x7fc29b82448853 0xf9c1a68223045e 0x40c39f87690852)) (q (w 0x20243e8814b01f2 0x1c6c09d80cf0d9a 0x19e434386911022 0xf7c59a8b228447) (w 0x1e441f5822307c6 0x52c07c8103101e 0x204440487d10226 0x19e436686870d22))) (q (q (w 0x91c58d8b068447 0x20243e886cd0446 0x88e33c86870d22 0x1582122c6190c95) (w 0xd3457443df8aae 0x1d1419284d287c7 0x19842f186dd07da 0x15840ee82610cb6)) (q (w 0x147c1f18567164a 0x3e4595842907ce 0x4e409d8b410206 0xa8422a844b089e) (w 0x152411180650546 0x1f443c887c90226 0x2024407871b0e7e 0x25c34386911022)))))) (q (q (q (q (q (w 0x8ba04bc6cd0cf2 0x98458f422380d6 0x9863f287ed0dae 0xf8e491834d15d5) (w 0xf861f283e108b1 0x22d41f5c9c31161 0x4400987f48853 0x135420d8533001a)) (q (w 0xd344d689c7120e 0xc14216c90311fa 0x1524032814a8897 0x1c6c3e887c90272) (w 0x1a444088809101e 0x68c225868701fe 0x18dc366801f012e 0x10242b3401f8cf2))) (q (q (w 0x19b435c40978806 0x27820a5c34d05e6 0x1fb2201c561069a 0x10262ef8b270e96) (w 0x25c228bc4b31269 0xa0c0c5455f9372 0x1864363418b8502 0x259c2f1c3e70507)) (q (w 0x184c56e46e392ee 0x1bee1f386e30d8e 0x4ec07f80cf0296 0x201c38d89e30272) (w 0x112c34386911022 0x138433c81d30452 0x1ac59585648297 0x4e409a866305a6)))) (q (q (q (w 0x25c58b871b165e 0x13844dc86e28453 0x8bc0ff822901fe 0x204440487d10e7e) (w 0x1c0634386790d22 0xa041b082431691 0x2c9c2b1866305f6 0x89c00382610eda)) (q (w 0x3fc380805f00ca 0x1f4404b822901f2 0x1da438d873f162e 0x1a1c34888111012) (w 0x19e4089814b0896 0x18dc00f84e10abe 0x44e4dc88b8812f 0x44c04b89b91245))) (q (q (w 0x124a00fc01f09c2 0x1a0c55c409788fe 0x89e03583d28297 0xf4a114c5df1671) (w 0x2f43844243888a 0x1c0601b837284c3 0xf52385c06b0275 0x1b3400f470d88aa)) (q (w 0x1c3e02c8a38803f 0x1eda397c021045d 0x1d4600680130022 0x13cc51e8907087a) (w 0xd344e389ad0c02 0x1d564ac86cd12be 0x7c31b876d92b6 0x1dd630c86c8803f))))) (q (q (q (q (w 0x1e0e0ee805f0465 0x9823c3c6831569 0x8c409c813b007e 0x3c43e5403f95c2) (w 0x1e5e39d823284c3 0x1e44407479b8276 0x1eee366844a8f3b 0x12cc41c81bf0831)) (q (w 0x163a3dec34b08fe 0x12cc43b47c18c32 0x1ac03287bd8f7a 0x1e0c170851f007e) (w 0x147e4dc8516807f 0xdac1b884031245 0x1fa6035851e8807 0xf541e88445075d))) (q (q (w 0x7fc04b851f06f6 0x1fa409d8231019e 0x2bd420186db0f0a 0x2b843c186cd007e) (w 0x1cfc3e887910e1e 0x2044404880f0e36 0x7c3dd86870d22 0xebe270803f8cf2)) (q (w 0xb6412c809b0f95 0x227a201c97305ae 0x4d43e580ff0132 0x100c17980cf01c6) (w 0x2b5c05c80bb010a 0x6fc23782c700ee 0x1d4c4bb8885108a 0x57203bc06500ae)))) (q (q (q (w 0x3bc24940e38362 0x15141d7440388fe 0x147e1638366875f 0x10622a2c3e70d89) (w 0x1d4c4d6888508fe 0x6643de83c70d9a 0xfe01f81ad0352 0xbfa3c2c9070dc5)) (q (w 0x241c28b47bb81fe 0x1de03b89348f7b 0x21aa3f4c50d0f79 0x1dc3de85370a0e) (w 0xc940a440778896 0xbfc17d812d02c2 0x17e4579812d8cc6 0x17c11681d700fe))) (q (q (w 0xf941ee868700ca 0x89457485668293 0x1e141f3834d0292 0x1c9c3b4842715ba) (w 0x201c4f188090fa2 0x1b7438e87e50dea 0x2bd436b877707d2 0x1cfc57080590e36)) (q (w 0x19e434386911022 0x894096414980be 0xffc20085670ac2 0xfa40a4845907c2) (w 0x1b743d087770e3a 0x1dc57a86db0dae 0x1f2457083e30a92 0x1c6c39f87270fa2))))))) (q (q (q (q (q (q (w 0x2044404880f0ed2 0x1fa422586870d22 0x19e402f805900ca 0x34008888e80ef) (w 0x179420d85370a66 0xbcc33682d90d6e 0x1ef426a83e7069a 0x4ec11980cf03a6)) (q (w 0x1a44408871b0e7e 0x19e403b844b0d0e 0x2cdc3dd40778d9a 0x171c3e0412d845a) (w 0x1f9c3fb83750293 0x3400880130f7e 0x271c29985e50836 0x4b40fb81ff09aa))) (q (q (w 0x33c3de8517069a 0x1da438d873f026a 0x1a1c07f86911022 0x1b3433c80770896) (w 0x14cc30f89f080ef 0x226430c8590825b 0x241c25385371136 0x1b8c1a682f30ce2)) (q (w 0x33c0e981f703fe 0x1cfc09d82330462 0x1a1c34888110e36 0x58603586790896) (w 0x584182824b0859 0x18dc366807700d6 0xfc1d78679003e 0x1de3ef880c803f)))) (q (q (q (w 0x271a0b0c3551629 0x4c447424b8836 0x179420d800d0022 0x271c26a85330a6e) (w 0x278c37d834d120e 0x112c3438691100e 0xfc33c86370d9a 0x2da00fc01f0346)) (q (w 0x14d4231818f02e6 0xfe08f80990022 0x6c456482c106cd 0x1d1c3f585f682e7) (w 0x18dc00f876c831f 0x16c43aa8aaa803f 0x85c2c5401f803e 0x443f743258c3a))) (q (q (w 0xd5649f8013001a 0x1b0a0b0c1611591 0x13541aa83af8c3e 0x1a6c4e3841b02c2) (w 0x1b344a2834d1372 0x7e00f86371282 0x1b220b0c1af1561 0x11fc25741af8cd2)) (q (w 0x1c6c4fb809687c3 0xf9631086c287c7 0xf8a1ffc68b15b9 0x19343f1840d081e) (w 0x2154345860515ba 0x186435089650bb6 0x1b1456486130c3e 0x1ac4ae85b30d8e))))) (q (q (q (q (w 0x25d418289011266 0xf8e14f850d0442 0x7fc56e87db0461 0x184c30c89650d16) (w 0x16cc1f186c70803 0x2404499806b12ba 0x25d44a1850d060a 0xf521f1c637003e)) (q (w 0x4e422a87170f1e 0x22740df80ff1086 0x100c58c841906f6 0x13a4441847f0696) (w 0x1062201c93309c2 0x10b61a581bf0a0a 0x97c2b1865b0d65 0x1f4433e826304ba))) (q (q (w 0x5143a1444b9032 0xaac1ae874f0312 0x1114226844b1642 0x1f1c0c5854908aa) (w 0x1c4c38887150e52 0x15220a2c0ff0272 0x2b7422a87e10f92 0x25940da868b1086)) (q (w 0xd24309861906ce 0x227429b8ac90d8e 0x22dc14f8403028a 0x25742d9891f12da) (w 0xc14480893300d6 0xad455e414592ea 0xee42c841898582 0x181433486a110aa)))) (q (q (q (w 0x2a7a0c5cac90d82 0x2594324818b094e 0x15240fb81ff0886 0x1c5436c87c70462) (w 0x16cc20081890e2e 0x227429b86c68317 0x100c0c5813901fe 0x16cc0a284010312)) (q (w 0x2404499806b12ba 0x2bea0a2c975060a 0xf8c0a28979069a 0x51631b801f1286) (w 0x21520c5c37f07a1 0x7fc11743e38a06 0x100e51882f88803 0x2c42253c2c71685))) (q (q (w 0x16020a2c145003e 0x155c2cd8add0856 0x1f4a29ac1ff0d16 0x18640c485c70c32) (w 0x117423288548bcb 0x10642168b0e8bf3 0x2da371c34b08fe 0x28423183f50102)) (q (w 0x1b8c21684f5007e 0xd2c4b7847f0832 0x2ac201fc2c7019a 0x334163803f08de) (w 0x6b4441889d1086 0x5140cc81a90346 0x18dc00f894312ea 0xfe34f86b6803f)))))) (q (q (q (q (q (w 0x4ea066c4b5003d 0x4438041458fae 0x1b04334858a885b 0x1622231c5c50c32) (w 0x18644ff86c10cd2 0x1f8a231c5c508c6 0xa3439b46378ed2 0x1a7e29b8890851b)) (q (w 0x4c2371c6d9045d 0x1cec09c41318e32 0x1b22380c2310df7 0xad412c47158872) (w 0x1d84388471d8582 0x1d561cc84ae8e53 0x2bda3b6c7c50a91 0x443f347858d16))) (q (q (w 0x23fa3d0c96b0026 0xbca3dec9030d9e 0xa6410d47c585ae 0x156a3e3c58d0b12) (w 0x2be44e3455b8bd2 0x1f5e38d87e28bd3 0x26623f4c08702fd 0xd543f5c6010a06)) (q (w 0xadc04f80b68ffb 0x24fe04c80b091fb 0x7a4b7c0ff1125 0x19c386401f8626) (w 0x25ce1ce8b548e1b 0xdf44d9c5f30ac1 0x105c1cb49c58cfa 0x2b6410282fe93ef)))) (q (q (q (w 0x28ae3a487450dca 0x109e21384230af9 0x2412518c7f10c2d 0x28e61b6836b079a) (w 0x9e05c8027016d 0x162a515c68b1455 0xefa4ffc58913fe 0x2ac60298437095a)) (q (w 0x1ad255cc4370789 0x18640c44abd8bf6 0x2a6e0248a9a95af 0x231256ec5fd0c99) (w 0x16a44674ae9896a 0x161c10e4aeb9192 0x1e622c3c0550532 0xe742be4af38736))) (q (q (w 0x168c46546158c2a 0x12042494af59186 0x2bee36788d295f3 0x1282543ca8712f5) (w 0x15642b74b038f4a 0x127a586c5bf160b 0x141c4d64b0f8742 0x15644ff4b1186a6)) (q (w 0x4141ac4b158b7e 0x1e641f6890b01f6 0x127c4df857c962f 0x2c764df85809637) (w 0x29ae3d289e314d5 0x158a58fc78b07a5 0xbea591c5570b2a 0x128a17dc1cd039e))))) (q (q (q (q (w 0x19c41a4b25820e 0xdb42218471079e 0x684578483586d6 0x261c4034af180ca) (w 0x2cbe2ac8674965b 0x214a598c0d90269 0x18843634b338986 0x1b1c14d8194966f)) (q (w 0x2cee40386909673 0x244433c85af0ac1 0xdc41b585ed0bf6 0x2d062388552967b) (w 0x1622236c46d1209 0x2d163118b438762 0x1b1a045c08b131d 0x2d2e30f8b498a4e))) (q (q (w 0xda25a7c4fb1245 0x2d3a5a8c013001a 0xd2c0ad4b4f8cee 0x1b344914b538656) (w 0x17ec4e34b55921a 0xdb42dd83d096af 0x9d40f84b5986d6 0x2d761a986bc96b7)) (q (w 0x2bda5afc6230b21 0x1ae257bc37106da 0x20243484b6186a6 0x9125b2c7d116c7) (w 0x14ac3634b6795ae 0x187c29c86c696d3 0x1aee28386ba96d7 0x1ada5b6c3e51585)))) (q (q (q (w 0x20d423646b786a2 0x20d653287d888db 0x2422532c6ef0fb1 0xb2c5854b6f896a) (w 0x1a2c2d38af69617 0x2dc60e1855295ef 0x27fa5b9c60b03e1 0x15c25bac6c30cd2)) (q (w 0x19c09c42ef85de 0xdbc1b68b2496ef 0x2cce5998b798d1a 0x2dee165867f05d1) (w 0x1b1a5bec5bb0d21 0xd4c4d64b7f8c3e 0x28e42da891a9703 0x11b6482844308da))) (q (q (w 0x2d625c1c2cb05d1 0x1e762dd86910f3a 0x154a31fc63f06cd 0x14ac2a94b5989fa) (w 0x2e1e162864c970b 0x16ec48d88bf167a 0x11b434885930b6a 0x1e943e8878f100e)) (q (w 0x242459287a70f52 0x1a1c1b7836d0962 0x2cf625c890511da 0x22fc48a82c50489) (w 0x1a442c985bb0b46 0x1e943c7880708da 0x1b2c592891b0f52 0xdbc1b684b11212))))))))) (q (q (q (q (q (q (q (q (w 0x2cf449189050d0e 0x235a236c4b911da 0x19ec5a789231372 0x214a236c46d0cee) (w 0x1a42236c46d097a 0x445a84b3d8b62 0xfe2fd803e969f 0x2d3a59ec6871679)) (q (w 0x9e43074b4f9232 0x148435084de96a3 0x10c421986c69713 0x11b425d891e9717) (w 0x1e2c3d28b3288db 0x241422985b91472 0x23b418c88bf097e 0x28e65b7846d121a))) (q (q (w 0x11ac599c0870175 0x2e3e30c8b14971b 0x2bdc59a89151222 0x1e3c3ef8319117e) (w 0x246c4768b790f52 0x241426188531472 0x28f245fcb6f097e 0x13cc5a788ed8c3e)) (q (w 0x192a482c9ad0a06 0x8842ed491588ba 0x247c2368b548bb7 0x246c4828a39917e) (w 0x247c236890d0da2 0x165c2b04905917e 0x24121b5c37106d6 0x1b4448d869b16da)))) (q (q (q (w 0x247c236890d1232 0x1e721b8ca39117e 0x2d6c2b7446d8d0a 0x185a3cec66f0ae6) (w 0xc2c1b848bf8516 0x246627d8998920b 0x7c248dc6131479 0xad45614a3984e6)) (q (w 0x2bde2fd8a970c8e 0x7c259ac99305fd 0x15bc1388037806e 0xbb435a86690ae2) (w 0xa2c1034b558bf6 0x18525adc57d0b02 0x193c17e46158b3e 0x6e41b3464f8caa))) (q (q (w 0x4400987fa96db 0x258a431c863001a 0x1a425b7c5a30b6a 0x264c17e4b798cf6) (w 0x25ac00687a09723 0x25ae0cd8b308f43 0x2e4e28284f50f41 0x15d2410c82105d1)) (q (w 0x2c040f14b958c16 0x1d14372872b0222 0x1104315472b8e92 0x108c1d64b978536) (w 0x4d403e86909733 0x2e7625a88aa9737 0x2e7e03583a112f9 0x73434483a10b01))))) (q (q (q (q (w 0x17bc2b14ba183a2 0x72c0e682229747 0x2e9636688ac8447 0x2ea645b8ba78972) (w 0x203636c880d0d21 0x22a203ec07d0275 0x14343634bab8982 0x2a2610b8a88975b)) (q (w 0x22b456b86191545 0x22e42fd88ae975f 0x4ea5d8c6770cf2 0x343b94bb380ca) (w 0x15fa5dac8a70026 0xbfa5dbc7650fbe 0x7343488bb9965a 0x4c3b94bbb839e))) (q (q (w 0x44a3b9c00d0022 0xbfa089c6a709f6 0x14344834bbd820e 0xd345ab88b4977f) (w 0x44c45680cd0da2 0x22ac4258313116e 0x2f0618788a0819b 0x2cf445740cd819a)) (q (w 0x271c54b88a11762 0x1b4445a834d061e 0x201c08988ad0d36 0x33408382ff130e) (w 0xc4c45b86871096 0x73c0e68305114a 0x44e32984a0819b 0x2eea066c3110199)))) (q (q (q (w 0x184c5d64bb1820e 0x73c0e68bbc975b 0x22dc2dd8bc09777 0x88c5e04bc38626) (w 0x2f0c34888110e7e 0x33445c86770d0e 0xc4c45b83111096 0x22a25e0c305114a)) (q (w 0x22e25e1cbc10966 0xc4c45b80cd0d96 0x1a1c5d84bc5916a 0x22dc33b8305114a) (w 0x2f1e06688b90626 0xbfc08384c11095 0x73c0e688110ed2 0x229418988b70d0e))) (q (q (w 0x22a45e188ab060a 0x2ebc4574bc39782 0xc144528b3d0d9a 0x22e418988b70cee) (w 0x22845e088a9019a 0x2ebe5e28bc3061e 0x4ea5e0c6191425 0x261c59d4bc3834e)) (q (w 0x2f1634386909677 0x229406688b90cee 0xc3c45085a5060a 0xc4c45b8baf1162) (w 0x1e243b883609793 0x15fc2c0842b0756 0x1da44f187bb05f6 0x7345e48811100e)))))) (q (q (q (q (q (w 0x91c0e88005039e 0x212c5e38687049a 0x169418288a50622 0x2ebc458830f1142) (w 0x88a002c313116e 0xc444258005101a 0x1a1c18788a10b4a 0x22dc33b8305114a)) (q (w 0x22c406688b90626 0x130c45b4005975e 0x10e41df40cd8b62 0x2e92126c58b048f) (w 0xbee26188b7097a 0x124a1d5cba71151 0x29a42b247718716 0x2ebe2dd83aa974f))) (q (q (w 0x204439f82230755 0xc3445b8baf0d22 0x228400288a30cfe 0xeae17d884b0612) (w 0x22a411183191141 0x19fc5d888b7097e 0x41c17f87650db2 0x73c0e680051146)) (q (w 0x22bc1628a089763 0x16d42d788b1116a 0x282618c88b70b46 0xa7c5e3c19906cd) (w 0x2284035822b0272 0x28260e581cd1412 0x282445484bf1751 0x1d9c36c87191762)))) (q (q (q (w 0xb9c17f83330eca 0x212c1d588a5020e 0x72c0e781cd05f6 0x276400288a30cfe) (w 0xeae30f891485f7 0x228445b8baf16f1 0x144518309061a 0x229248ac2fb1012)) (q (w 0x73c0e68915177a 0x1a4248ac2fb0ec6 0x282600288a30cfe 0x22dc50485bb1755) (w 0x202418b831b1142 0xbee48a884b05f6 0x278248ac61913fd 0x141c43649e18666))) (q (q (w 0xccc06c86b91413 0x2d525d4c2e705d6 0x22d445780d91412 0x1ac2dc85b3026e) (w 0x1c6425f88a90446 0x41c3b287670db2 0x229442588a11776 0x228c186831b0632)) (q (w 0xc6e17d88b9000a 0x124a5d5c48f1619 0x141c35d8baf8cd6 0xccc2f6837b10da) (w 0x2c1c2b280cf01b2 0x1bbc3e882eb05ce 0x1a0451487e30fba 0x172c45488af1162))))) (q (q (q (q (w 0x73c0e685d90ba6 0x1445181d10396 0xc6c2c982fb1172 0xccc50486bc8ba7) (w 0xbac17385ed01b2 0x16fc45786810ac6 0x1f444f18ba11162 0x88c39c873713b2)) (q (w 0x174c45084bf1152 0x228c0e881cb039e 0x164c17d88b9000a 0x746261884b0636) (w 0x74445b867b1019 0x2d8a111c0051146 0xd9c19982e713b2 0x19ec0e581cf0366))) (q (q (w 0x1445181d1116e 0xc5c450431b853e 0x221c111831b15c2 0x73c0e682ff021e) (w 0xc6e3108ac28447 0x22d434d8af7152e 0x164c2e9c8b30da2 0x22e425e88ad0446)) (q (w 0x88e0e888b705f6 0x228414f80cd15c1 0xb9c199831706ce 0x72c0e7873f0dde) (w 0x3360d980051146 0x1a442d485970851 0x88c45780cd1022 0x22dc33d82fb1172)))) (q (q (q (w 0x221c00288a303a2 0x73c0e682ff021e 0x165c1f540cd9096 0x164c45a85d3115e) (w 0x22b40e6c6910da2 0x3344c38807097a 0x22dc33d82fb1172 0x212c00288a303a2)) (q (w 0x2294185884a819b 0x22cc5da40cd819a 0x16a445a42238a42 0x181c30088af160e) (w 0x28f4483843d0446 0x228c33d89990bda 0x1d6c3ea84fb000a 0x13ec4d6833305ce))) (q (q (w 0xbec45c81cb039e 0x228c0e888b70cf6 0x20240e64223800a 0x19ec17d88b913b2) (w 0x74445b80051146 0x1a6c5d48223115a 0x22e40e581cf019a 0x74445b867b05f6)) (q (w 0x2292002c0051146 0x1a1445b868d061a 0x18645ba4005800a 0x24520e5c5c5019b) (w 0x145ce41cd8b8a 0x7464598772839f 0x2b0c0e88601138d 0x241c310861f0a5a))))))) (q (q (q (q (q (q (w 0x1445588b3147a 0x1b4453c88ac83a3 0x73c45b80051156 0x22aa111c8b50d36) (w 0x88a002c0050962 0xd4c28441d183a2 0x7460e888b88447 0x22dc0e880051749)) (q (w 0x24144294005839e 0x74620e8b50839f 0x1e1a0a5c5970295 0x19e459e42fb8b2e) (w 0xdae33c836a87d7 0x2d32214c6811025 0x1a6c2f445098b2e 0x17663468b248ba7))) (q (q (w 0xfe235dc68914d5 0x1a3459a43f98d02 0xffe2cd83fe8ee7 0x24823c3c5cd16a9) (w 0x1592406c8d100e6 0x204e2ab81db0d02 0x1419b833b1641 0x1406b8afe9097)) (q (w 0x10b6009842c81af 0x215a429ca9515e9 0x204a436ca7d13ea 0x221e341859716ca) (w 0x228633d88c116f1 0xc8405e838113f1 0x8b417582e70502 0x1cfc3778a0305fe)))) (q (q (q (w 0x7fc34582cb0ed2 0x97c17348a3800a 0x1cfc37788a3045a 0x8b2451c1ff0596) (w 0x166c5a3828f051a 0xa361ff81ff0d16 0x8c1c080bd0dc9 0x261c175856505fe)) (q (w 0x1ce439b89d90fa2 0xbd41b882cb0d02 0x166c0ed868b0aae 0xbaa011c00503fe) (w 0xb2c37788a30032 0xe0a1c0c2f506e2 0x158c00e83c9080a 0x8bc1c087d90aca))) (q (q (w 0x1a043a4877f0046 0x1a2c0ff859b0b02 0x76c165828d0aae 0x8e00283ff0bc2) (w 0xa3634c847d0ccd 0x10143cc877b0705 0x11f41468b2888fb 0xf2420282630046)) (q (w 0xe043ec85650ac6 0x14d417a83710d02 0xf411683ff0bc2 0x7fc2cd8581045e) (w 0xa3600285570d16 0x8ba1e4c1e105d5 0xf4a23ec20100b2 0x1e943b946678886))))) (q (q (q (q (w 0x3ec2514699930e 0x1a241d0877f88f6 0xbac53285649147 0x28742bf48a58d02) (w 0x2592140c2850502 0x15f2454c6850d12 0x22b62ab88ab8742 0x1d42457c107026d)) (q (w 0x1a6c33a475192b2 0xee01d82069163 0x4ec09c80bd1655 0x3ec25048b3800a) (w 0x1d0c3dc851c916b 0x1a241d084a28a3b 0xdf42f885608f73 0x12ba45bc6610ca6))) (q (q (w 0xb4c17f4485890a 0x1a6440348b98216 0x241608388c187d6 0x25d248ac6d112ed) (w 0x16bc49849599626 0x2452487c90f12b6 0x179c36149158d9a 0x1a1c47945eb8bd6)) (q (w 0x6ac42149f58d0a 0x2404346894293f3 0x1b2c4a74a0993ea 0x29ae3678974943b) (w 0x29e641681ab10d5 0x29e40cf81a51055 0x16442f38a76833f 0x340098804834b)))) (q (q (q (w 0x154a2f3c8410022 0xfe2415c46709fe 0x146425048418fa2 0x1e241d64a778202) (w 0x29e63378492875b 0x7ea41bc005106d 0x1436b41fb800a 0x1e00280068daf)) (q (w 0xd6236dc0050db5 0x1436e4359800a 0x1b9600286e48dbb 0x1d2a3a4c0050e91) (w 0x143a2474b800a 0x1b8600286e08e8b 0x242a381c0050e05 0x14392490b800a))) (q (q (w 0x29f60028b208e4b 0x1c22570c0051655 0x142044709800a 0x93e002824e8813) (w 0x28aa56cc00515b1 0x1458b4a2b800a 0x2086002882095eb 0x14ea002c0050e55)) (q (w 0x12dc4a1472b89aa 0x130c42c4af790ce 0x2bdc583c4b515ff 0x2c5e261886495ef) (w 0x2c8637287350411 0x2312592c6e50e91 0x5f2594c93903b6 0x2c01a803102ba)))))) (q (q (q (q (q (w 0x1b436b86f29657 0x78c372872c80db 0x34008880083c7 0xfb2379c94d0026) (w 0x10f4431472d86b2 0x106c51e890709aa 0x25361a689c71372 0x15fa59ac1bf06cd)) (q (w 0x1da44f182ff0cc6 0xbaa59ec811100e 0xc6c51e4b4d83b6 0x9e413b817e8637) (w 0x32e0658a7a96a3 0x1d063a087b109d5 0xb9c174802103c5 0x9dc137836683c7))) (q (q (w 0x144c287879894f7 0x19a4338833096ab 0x1a3408382fc96c7 0x7dc2c84b658596) (w 0x2e7602583be96eb 0x8ca5d0c5bd0b15 0x1542c44ba583b6 0x2b8c1184ba98b16)) (q (w 0x3fc17c4ae38d22 0x68409c4bb183fe 0x2eee0ff8904976b 0x2b825dec1ff0461) (w 0x20d42b14bc981a6 0x2f2e4df897a906b 0xf325e6c6d10de5 0x41c34c4bcf8742)))) (q (q (q (w 0x2f4e0358aa097a3 0x28d21d6c3590759 0x28d62c883030732 0x2f562b880370add) (w 0x2ca5ebc10b0941 0x99c2b14095812a 0xb3c0fd426584ca 0xe845434267859a)) (q (w 0xea40888a8a950f 0x2f6608786ea9517 0x2a1a5edc06b0465 0x1fe2543c7a513c6) (w 0xf025eec6170e96 0x1f6c55a4bdf80aa 0x1e943dc4a05940a 0x2d6c372873497c3))) (q (q (w 0x2d6e35d87108e6b 0x2f8e0ed868105cd 0x2e8a5f2c04f0781 0x2e8e33f855703b6) (w 0x7c25f3c0d31455 0x34c3964be9806a 0x2fb616682e697d7 0xe12425c84b14fa)) (q (w 0x1e7c22d4bef8f02 0xb7408b8a5888b7 0xea40a5479f8906 0x1ac1ea42018402) (w 0x1d140fe86dc94b3 0x1dce0ff877297e3 0x2fce07d810506b1 0x19225fac50116b9))))) (q (q (q (q (w 0x44436e4bf788e2 0x1b5c38280de97f3 0x1c161028a8a81bf 0x2a2e143828f0afd) (w 0x8ba5fdc4ad0b21 0xe060ed85570702 0x2ff602c8105026d 0x128a5ffc52b120d)) (q (w 0x30065f983590752 0x2ad2601c30310e5 0x2641e24ab5844a 0x30161ed80b90876) (w 0x82a603c52b1681 0x3026117823304fe 0xd82605c0650465 0x70c44a476b8ed6))) (q (q (w 0x2ffc46f4c0d8362 0x2b22607c88b11d6 0x1d220b9c173069e 0x25344344c1185a2) (w 0x64397494d909e 0x304e3988c088e5f 0x2b1a150c2a10e89 0x225a60ac5bd0c32)) (q (w 0xa8244bc94717fe 0x173c2bb42a18546 0xcdc5f642a38bf6 0x237c4dc895297db) (w 0x30665b68848982f 0x2b222afc55f11c9 0x1a6c54b82a304e2 0x307628a889e9837)))) (q (q (q (w 0x15d451cc0311471 0xb340fd857e983f 0xce417241fb859e 0x18645d04c2183aa) (w 0x1741e84ba18ab2 0x7fc2c1405d8746 0x309621c86449847 0x27c2613c6690add)) (q (w 0x16f42b74c298c4a 0x121e08584869857 0xd64012801d045d 0x18240f84c2d9172) (w 0x30ae2ac8c2a985f 0x284a12cc5eb04b1 0x17ac1a34a138bd6 0x27ee2f589fa868f))) (q (q (w 0x2a0219fc5eb067d 0x17ac5054a818bd6 0x2b0e2f58ac29417 0x321a2c5eb0689) (w 0x17ac4eb400d8bd6 0x2b562f58ad493af 0x4a008c5eb0021 0x17ac45340138bd6)) (q (w 0x1c762f5871c914f 0x2f02216c5eb0859 0x17ac50c4bc18bd6 0xc6e2f5831a9433) (w 0x200a2f5c62514fd 0xd7428e4803801a 0x4c3fa451d8e4a 0x4c3e54a7f801a)))))))) (q (q (q (q (q (q (q (w 0x4c00887f69863 0x6e44354c33801a 0x200a61acc0d10f6 0x15da401c0130022) (w 0x30de2e881e50bfe 0x1ebe00680130f5d 0x30c261cc5570ac5 0x128a618c00d0022)) (q (w 0x155c2b24c3b8746 0x30fe30986c6987b 0x30ea620cb3915a1 0x2d0441c4c3b8222) (w 0x311604f80b09887 0x25aa623c3471359 0x66c5cd4c498202 0x2222625c6850202))) (q (q (w 0x1c52626c8d317fe 0x31461e28c4f886e 0x241c51e843d0a75 0x4c008801498a7) (w 0x9c435e4c55801a 0x134e34b84d298af 0x316629885390de5 0x14062808c29188d)) (q (w 0x29fa3d7c0110f5d 0xa1c1044a7f8022 0x154a104c8b9090e 0x17ec6134c2988be) (w 0x311e55e85d1184f 0xd9a62dc3331141 0x9342c64c5d8e3a 0x1ee262fc5cb049b)))) (q (q (q (w 0x236434489a3137e 0x21524dfc3c711c6 0x1762630c46108d2 0x41c09a4b1d963a) (w 0x3196298885498c7 0x183a633c60f0aed 0x317a307c571082e 0x26042ec4c699536)) (q (w 0x17f41c485769303 0x1484293885498d7 0x319629c8c6498db 0xd3c637c6211425) (w 0x14343624c719502 0x31d6033883098e7 0x31de082805b026d 0x4d263cc3a30e59))) (q (q (w 0xa1c1274c7b8eb2 0x210a63ec2ff049f 0x11943264c7f8342 0x1a2434688f89903) (w 0x321619d824e9907 0x321e1d483a70e59 0x962592c2051649 0x1342157c2bb055e)) (q (w 0x189451e42bb8442 0x1e603c8c0489a3 0xea435d87110269 0x14e453f4c05820a) (w 0xd1c35c4c898a62 0x322e4f1828c868f 0x28ca3d5c7ab0941 0x25520fec1fd0746))))) (q (q (q (q (w 0x23fa646c5c50b9a 0x322a647c8f70b9a 0x158c3ec87cf0e7e 0x322e165855703b6) (w 0x1a6c361843d120d 0x14345e58c229923 0x1a6c36189070c26 0x1f1a5e5c3a10d12)) (q (w 0x6b450b4247848e 0x2ece0d68bb2942f 0x20da3cbc797026d 0xc3446a4c939842) (w 0x27841fc4c958626 0x1a2445549e185ca 0x325e3ac81369157 0x15c41a8834d006d))) (q (q (w 0x6e444440378ade 0x326e13881f09933 0x215264ec61b0c95 0x26b420d8c9f89aa) (w 0x32443128ac3138e 0x15ca20dc907147a 0x15ca617c56f185e 0x19321c6c38d03de)) (q (w 0x1c741c4842d08ba 0x10b62b8856f0d3a 0x328646385b1128d 0x10b2555caab15d5) (w 0x17ec54b803f0cd2 0x253c2d48946807f 0x241c26a8c52885b 0x2bae080889c8b53)))) (q (q (q (w 0xfa268c4d11585 0x2edc17f403f8b9e 0x23da5dbc6550ca2 0xfe47888ff007e) (w 0x4c00680110f7d 0xfe184803e9947 0x2552652c75905c9 0x2802653c95b0b3a)) (q (w 0x117464e4a018712 0x17142e38932993b 0xade15b8a6e9953 0x30e2537c61b1685) (w 0x327c3624b438b36 0x1ae43008a3d0c3e 0x241a61cc69b138e 0x240f84c9f98ca))) (q (q (w 0x2f5413585709957 0x2f563158a3c8ae3 0x241c29885390f41 0x32be02c8138995b) (w 0x2f52658c5311865 0x315c5174bd59922 0x9c42ba4c578c12 0x51e26781469967)) (q (w 0x2a22267c37b185d 0x21c20f4a898c4a 0x32d60ea82e6985f 0x7f265bc4db02b9) (w 0x14b424241fd8222 0x31ae2e78c6a890b 0x22da409c59b1025 0x1a3445c48b78b56)))))) (q (q (q (q (q (w 0x2f1633d8bc49173 0x121a603c1b7180d 0x19ec5c144878d1a 0x29be2e38a6e9707) (w 0x221a204c2630811 0x11e453b48878cf2 0xf2634083c894ef 0x2ef2456c6891159)) (q (w 0x19ec5be4bbd8b4a 0xeb61b683ac9973 0x2e8a65dc68b1845 0x1a3461d4ba38b2a) (w 0x2a1e3448a869877 0x321a382c68d0e09 0x1a2c5db4c8786da 0x2c6e3448b1a976f))) (q (q (w 0x2812140c2030501 0x3646254a058b36 0xe00182089897 0x1eaa104c59b1915) (w 0x76c14647ab8d1a 0x30063448c00851b 0x22b2002c68d0009 0x1a2c14048ad8b32)) (q (w 0xe34680028503 0x31c2104c6810411 0x1ac4574c7186a6 0x16e42d38962915f) (w 0x278c36c828c9917 0x32fe3368302997b 0x1602660c70b11a1 0x17a464f4cc38c6e)))) (q (q (q (w 0x1bc438845e98d36 0x33160ec82ea993f 0x28ca663c04907b5 0x41c3468b1d0cc6) (w 0x16fc31189fe963b 0x206c46149ff8ab2 0x231c2d289489993 0x16742d288ce9997)) (q (w 0x231c2db894e999b 0x33242d788c8999f 0x148448348c99036 0x1be637c89489993) (w 0x334642e859710bd 0x334e2d785971259 0x334c49585a312a9 0x4c006837899a7))) (q (q (w 0x244c6534cd58022 0x24c42ce892c994f 0x3366032884299af 0x237a66dc4bb1251) (w 0x1f444f04cdd8976 0xbaa4f0c1db13b2 0x337e16780fb18f6 0x2102252c4a50269)) (q (w 0x297c4ba484193b2 0x17ec5d5878699c3 0x13cc28187ae99c7 0x1b7e4f086de99cb) (w 0x26b2673c4bb11e9 0x33045384ce989a2 0x2b944f04cc192a2 0xacc4eb4ceb92ba))))) (q (q (q (q (w 0xfe44ad49d786ce 0xb241814ced91ce 0x13cc281886299df 0x33ce2d8884099e3) (w 0x5fa604c1d91811 0x65267ac08101da 0x33e62948cf78142 0x33ee2ac85c113dd)) (q (w 0x2840ca84310171 0x33f610b8cbe8863 0x31521f1c4f307c5 0x291a67fc4f30a06) (w 0x1d22523c55903d2 0x275219ac3350672 0x27560f083c906fe 0x242c23c88b70f31))) (q (q (w 0x10341cb48b78942 0x2d363408b4c9a03 0x133a681c4fb19d1 0xefc2dc83d10012) (w 0x33842c583990872 0x15642df8ce314e6 0x24a2267c3c7128e 0x32446784ce1897e)) (q (w 0x141c1a34ce399d2 0x33c60e08b40868f 0xdca682c1db17b5 0xe541c780110026) (w 0x34261bb84929a0f 0x31e240ac37b1029 0x31e61ea83d306fa 0x342e02d83a30cad)))) (q (q (q (w 0x304a686c03d0759 0x275c0494c138db6 0x275e1a9817f16a2 0x342a657c105195d) (w 0x275c5d74d0b820a 0xd4c0e18bf50d72 0x75400249d78a0e 0x340c43d400583b6)) (q (w 0xdc4165800497eb 0x12e443b400585ea 0x144c6864d0390f6 0x124a686c4a10946) (w 0x41c51f4d0f870e 0x13cc2818802947f 0x344e23c84a09a23 0x242a06fc1cf01bd))) (q (q (w 0x2f5a086c6dd021a 0x2640594bd788f6 0x26e04d80b09a2b 0x1b92580c1111601) (w 0xb9268bc0d501ba 0x345c19a49ed93da 0x345e1658be2866b 0x8a68cc7d11685)) (q (w 0x324457e4d1b93c6 0xf2268ec34d15fb 0x18bc41a4d1f81ba 0x155c0ed8681140a) (w 0xffc4f28b228c5f 0xb941678ae093cb 0x10144e3833305ce 0x76c28482010bda))))))) (q (q (q (q (q (q (w 0x278c40886ef110e 0x1a142d28691100e 0x2ab43b94a058cf6 0x181c4cc477391fe) (w 0x1f743198d18955b 0x24040ff8a290c5e 0x257434081db0616 0x22a44b289750b72)) (q (w 0x31941f18aac8c5f 0x2a345e243e38a72 0x32ec5d68a868c67 0x2a3661f86ba8fbb) (w 0xfa556c1ff0d31 0x15ec17487bb0666 0x261c3d2897f1326 0x333448985a313b2))) (q (q (w 0x312462587130e22 0x19ec34281010a2a 0xfe4b1886501b2 0x2d9417f8339049d) (w 0x1c444ec89871706 0x41c16581350e26 0x33b2127c0d90d0a 0x17b430386ef0fa2)) (q (w 0x2de44cc88111012 0x32b44678ccd0a06 0x226c12788ff0612 0x1a141708963007e) (w 0x22040d480d912d2 0xa3201fc8651622 0x1b643ef8b4d01ba 0xb2c3b1876513b2)))) (q (q (q (w 0x1d6c36c8c2c8673 0x1b6c06e83c9114a 0x155c19c8b011172 0x7fc16581db0b36) (w 0xce618d8c3881bb 0x229609a87591705 0x258454b859712ad 0x2e6c452824f0666)) (q (w 0x19ec34280d90352 0x2ee45bc424f820e 0x22e616585a503fe 0x14c44d689cf0d8d) (w 0x2dac3f587af19ca 0x2a5c27987509227 0x1d463f5869b135a 0x125418d85a91359))) (q (q (w 0x76c28449cf8a7a 0xefa61cc5ed1773 0x44c1744cad886e 0x1c4c38889d90f4a) (w 0x41c0d480d9026a 0x194c17441138596 0x27643d284a11326 0x25ac676c7130e22)) (q (w 0x3466433810101b2 0xd9a676cced0269 0x3646764d218366 0x2ab60878aac9a47) (w 0xc244808bbf0225 0x2c4444182bb0666 0xaee57e84d11152 0x269c1858bd91201))))) (q (q (q (q (w 0x2bf446883331a32 0x145420d89651152 0xaec5888883113a 0x26741b2818c95fb) (w 0x14c45cb82990606 0x240407a8907147a 0x3640d4811319da 0x2b0c199888310ce)) (q (w 0x1bac07a8b38933b 0xc2c317890107c6 0x2c444ce81b3134e 0x2bf415d88d10672) (w 0x17a45df8ac312ca 0xaee20d88a915fa 0xc5c19cc9cf007d 0x4f609e836687c7))) (q (q (w 0x127c55683a11185 0x24b220dc7a5021e 0x22422f4c83f08aa 0x2722317c82d08aa) (w 0x18bc20d883308aa 0x1b1c28685490bd2 0x4f4163863b033e 0xc6c4d689c709c2)) (q (w 0x1f244038b110616 0x13044298691101e 0x1dca09ec67b0d0a 0x258c46785150616) (w 0x1da409e87a51136 0x214c3488811100e 0x1a141f183390982 0x16a4674413d8cf6)))) (q (q (q (w 0x4f629e8495027a 0x30ca19cc1ff150d 0x13cc2f681db1686 0xc6c4d689c70ea2) (w 0x214c34888090fa2 0x2dac3f5867b0d0a 0x281461943e39226 0xc6c4d6875109e6)) (q (w 0x1fac48983e3078e 0x93c43143e396d6 0xc242798cff14fe 0x1a6c18b831b135a) (w 0x2dac3f581811622 0x278c3ee424f87c6 0x1a441f1c1ff100e 0x33344988a9911fe))) (q (q (w 0xc5c260830b119e 0x12541278963007e 0x1e8201fc67b0d0a 0x93e64884f30a06) (w 0x4f401f89c319d2 0x18ca01fc2bb0da2 0x41c45c413d821e 0x11dc3308ba68577)) (q (w 0x16a655688068837 0x13cc29e849518a5 0xfc4e788e71372 0x1e945c845e98da2) (w 0x1a4440888070ed2 0x14c459b462f8d0a 0xd441a1880304b2 0x1522319cb6b069a)))))) (q (q (q (q (q (w 0x1e0436383e90a1a 0xffc5148c2d0c26 0x278c3e485610e0a 0x1da439f87d10f4a) (w 0x2024403880f03ba 0x7fc1f585091022 0x19e434282f506e2 0x1fd23b9c5570b2e)) (q (w 0xc3c4898773060a 0x200c009800d0356 0x17b42f380111866 0x1d4427084f319fe) (w 0x18cc4d689c7094e 0x2c443f589c316d6 0x2edc59e86908bcf 0x239c12789b88c67))) (q (q (w 0x41c50b424f8bce 0x1b4401f824e8bcf 0x19c499424f8bd2 0x347447445e99086) (w 0x19d201fc03f049e 0x1d5c5f1424f8902 0x1f7616d88b08ee7 0x2132416c00b13ed)) (q (w 0x2122458c86f0226 0x217a435c86b0226 0x215a489c87f0226 0x244c37588770226) (w 0x1bae458886b021e 0x21cc08081a31a45 0x320c375888d10a2 0xccc25f830d0632)))) (q (q (q (w 0x14342798ce9135a 0x14f424a890718a6 0x2122375c4c31622 0x22ea424c10f020e) (w 0x198446a8bcb0632 0x23642cf8b1b061a 0x33a447184bf11b6 0x1b0c629861309e6)) (q (w 0x1a6c639853d092a 0x130c4a6810111ce 0x1bae375888b0d4e 0x33b409a8659149d) (w 0xfc4e786ea90d7 0x339406e8c888dd7 0x26b43a88319061a 0x30cc401831b0d12))) (q (q (w 0x209c2988c55169e 0x1b4c4838b6b1046 0x1a3c35389c31622 0x1efa06ec7eb0c5a) (w 0x37401f4751897e 0x76c4f240dd8dd6 0x213442e88510d02 0x1a643b9482790ca)) (q (w 0x44c0ff810710fa 0x2c8a089c2cb1162 0x76c6028c9314ca 0x168406c81a90d02) (w 0x22f447d887311ee 0x209c1b8811311fe 0x44c48988f88227 0x33a45ea8c8304fa))))) (q (q (q (q (w 0xccc4cc85ed1622 0x1434261830d135a 0x1a6c3618613120e 0xddc07984928227) (w 0x341c009800d0022 0x31416f47738c0e 0x44a413c6750926 0x2c444cc87730632)) (q (w 0x241c2988c910986 0xc643858ce48227 0x114c2a487cd0e36 0x3640d484bf1946) (w 0x140c67f87a110c6 0x130c588811309c2 0x241c298850d1922 0x11dc4df89a48227))) (q (q (w 0xc3446a8827020e 0x105c470855b0b2a 0x13444cc88e30ee6 0x200c2e985030686) (w 0x184c089894d11ce 0x241c3618c910a62 0x1a3c3538b110986 0xfc37580dd0d36)) (q (w 0x1bbc3978b4c81bb 0x8245a187d90e7e 0xb2c340859b03b6 0x1e944c9411383fe) (w 0x31ec5a642098e22 0x292a2cac0d90352 0x4ea375ca290fb6 0x1f6e06c870b994a)))) (q (q (q (w 0xf4a458c50716c1 0x1a7455e4913944e 0x2c3430d848f1a0e 0x330a4cec5fb162a) (w 0x269e51982ff0cc2 0x21324dfc4bf1261 0x19944d349c98986 0xc4c06e49cf963a)) (q (w 0x2ee44a4403f807e 0x237c4a888c7128e 0x279618d89ac81bb 0x13ec27988ed0de5) (w 0x324a476c7eb13ca 0xfc4764a0597fa 0x208663b882091db 0x21f413e80d91409))) (q (q (w 0x255c19983531586 0x2f1c09d487d9222 0x15d45f484929223 0x2816290877492af) (w 0x4e2513cc910de5 0x194c20d4a33834e 0x7741bf85648837 0x140c3794a4f8b66)) (q (w 0x69c5bb4a6589e6 0x2bf606c8b82950f 0xb940ef89d51041 0x275629086c69043) (w 0x26644dc85ed01b9 0xb2c45040dd99d2 0x216c47a80d91637 0x2c7634283170612)))))))))) (q (q (q (w 0x305c4d6833301ba 0x10b4588887b0d4e 0x324453240dd92a2 0xfc47680dd1673) (w 0x25ec33088aa81bb 0x28f42868613167b 0x1e946748949120e 0x1a14348880713c6)) (q (w 0x2ff442d4b4f8cf6 0x1dc406789bb1926 0x1c6c3778b4f1252 0x252c48686911022) (w 0x19ec588887b0d0a 0x26b4561827d0666 0x266430386f30902 0x231c3538a65182e))) (q (q (w 0x273e08389ce9377 0x26ee6678c911375 0x2524199859d1639 0x299460b8ce9135a) (w 0x2c4443d894f0d4e 0x2eb435d49bb9376 0x37464889ba94cb 0x376476803f12a2)) (q (w 0x33a40ed850912c5 0x2c8a4ddc8cf12b6 0x213442e8b1d83b6 0x21bc6258c4c969f) (w 0x16c3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,421967749017621098016838501415330152333316),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(15,8412530502476195242009),(17,886396201694690895436865437737),(19,7674638256168252850309),(27,76473265998789109008015528),(29,10846928735012546469897),(31,16979337303),(46,99135754523020228232028167),(54,178283314408939000453610389508),(59,3088743),(60,315820256148460409418912161107197832716433),(62,1697874653382606856),(69,4462669916623847844076646281920645),(70,66498484023084433015996549),(73,108313439240333),(74,4219246329085289787507094672441476),(75,120960709066900),(77,53199193144125146398785671),(82,113260906021007),(85,299617157098853675141968347144),(95,124824616366432827151122451),(101,116010960257179),(102,136905372795111),(107,14942159953224739758086),(110,139104865747031),(111,1033125766064871882756),(113,8043618174189278814354),(134,65969876167093161302309371872375095300),(137,3984960646211910934569),(140,1116994974048518160),(141,9150553435095270719608),(150,139104395911375),(152,15827450544176243048456),(158,299612925046751744395705753631),(162,1607802660835196936),(163,10404391531424638009371),(164,1085494517279801510),(165,13208413748962578186278),(167,990912328638914717),(169,9224371956933029240979),(176,5030552625516973389041000359534712),(185,132506050617501),(196,16175186097),(197,99135754586070623149162501),(199,2271899778577775274351287710793772),(207,711654512695975969),(210,8523413684433733386406),(215,15973769438),(229,16712081639),(230,136905372786914),(231,548888),(232,138554573168781),(241,419247151880939454853230208444748456411142),(253,32702415028987521927355516847590023453765615820804),(254,26297162171439285639913479),(256,108203325431501441642864647),(259,10846928735012546469894),(260,1265563178176503830),(261,10847144912193109417990),(273,139104395829405),(275,99135754491495030974652441),(276,13134604256868827963428),(289,99135754568059523376398344),(290,1085495069048963248),(291,4848070369274782622717381442863238),(293,139103053652156),(294,70126220951341722898841734),(295,137454121869490),(298,72846562326915467196104877),(300,12483674284),(304,9297974246605583335548),(306,107598678058756990325727277),(307,2150190453584401461496005454520324),(320,108210298305266000844955695),(321,16175128798),(324,11437512780695877312527),(326,7261835529744121302002566739337220),(328,103365838430368),(336,14610298719827592028177),(337,9335137994714801275044),(343,102266461036689),(347,72845455265533977341075592),(349,299617156619161780678117629977),(370,1387141674136010772),(374,1139543212245614780),(375,8707908163813707849909),(380,1396149973036613654),(381,13208413752811003355174),(384,136903559659574),(397,16980517053),(402,8892375605650314944687),(403,1270082716897075218),(406,100067639189659),(410,262463237855265752723526688774),(412,1022569908321486752808014635049),(415,12685058222),(418,139100905971886),(419,139104999555229),(426,981902380337037398),(427,1139548159443640477),(428,1842008532686258180),(436,80273342496835),(437,13134626775416653520963),(440,1491011),(441,108311694327940),(442,109411205955716),(443,116008275722372),(444,124804368744580),(448,4828598669015099560052797649971023293461110822),(449,1459208065542299652),(450,1459221259950268420),(454,8560320698774204096645),(459,1026932878649892996),(469,1085495067438293168),(470,30830486416546749686530052),(471,16779190479),(479,963883583378350214),(480,1035941177416278150),(481,1035945575462789254),(482,1035945575865442438),(484,11363649242107861958661),(495,107598678076773038438522948),(496,122060220711062),(497,933438225492907840121103376425),(498,16779190447),(499,1135029716073283614),(500,1459210814321369092),(501,1693419987123232809),(502,15053020595190753755202),(504,112709740839044),(506,113809252466820),(507,120406322233476),(508,881506399244266231986032812052),(511,13208364209366676987945),(512,89464348038150891455676424),(513,18740379517029239962648584),(516,37480832969660160073408558),(522,7564052382712138514580),(524,564567156582745544208336289949),(525,107602515179684354985713700),(531,108203214755541699263078479),(532,107598382910851808959569961),(534,8855464099249048592480),(536,62568405139634367174418568),(549,126035128849273411609174061),(557,2271892347914856037619194541916176),(561,136905372786910),(566,36574286079820937403113480),(574,89464348038143194538647559),(578,120410953269398),(579,1396163717401862163),(580,123705729663118),(591,1540282755446259734),(594,28412966809682178847457300),(595,132503768916113),(615,2010823489439334749967731944955225418086237436475554996232),(616,16980435133),(617,126035128804232467466305562),(635,1139531116677685405),(640,1139537714419056797),(644,544994935452770340),(651,138552894521416),(654,144295676237479092629783422816950273032236),(655,132503768924305),(663,84931208287543697500405808),(666,13208332683068297371689),(674,1135044559480258590),(685,15436906723),(687,120954601431092),(696,71335183677961894102442152),(707,131404995559591),(714,250093206342352544623625445398),(724,113945058951344181303648287),(745,16980222140),(748,12617964804669589348377),(749,9150634525732254580777),(753,9298244507667832733726),(754,132506654974153),(755,84628386433217748785111057),(756,9150485859658302169097),(757,1076487317219614844),(763,13429734148748914294828),(764,9150670547930928717944),(774,9335178533160573698252),(775,623994323909329235073576566948),(776,1135037413527748780),(778,108203214796074095909396553),(779,1648379043718479918),(789,1080995317645164718),(791,299616552193177004301131112470),(793,299617156877492785292129910806),(795,2941239),(799,1085498915863101600),(807,1396180210076278806),(811,28412966809682178847457288),(819,12102005421855090458632),(844,15237433991081509568534),(847,1004420927825969182),(859,139105000063149),(861,124825649627337670324174870),(875,1751936540138848260),(876,3481897),(877,1769950938648330244),(878,1787965337157812228),(879,42041297754332823351920070234126581768),(880,1751958533056086060),(881,15680200859556904206344),(882,1823994134176776196),(883,1126024165750956215),(884,3514711),(885,255046176679795866753950859272),(886,3514653),(887,3547445),(888,15237542059880044871702),(889,1008926177124515936),(892,8486529217774857560160),(893,1337586683192983560),(894,3481873),(895,3514641),(896,257506036793998641153001570312),(897,1769972931565568044),(898,108211478896886720403791879),(899,3252501),(900,19949194611137382822494212),(901,18135842811238431282331656),(902,99135754568056224505602065),(903,10330424401798990340103),(906,137453853335751),(908,3514649),(909,3547417),(910,16174760113),(912,3318043),(913,3416349),(914,262470492037476332793191841836),(915,3547421),(916,84931392507254564823752729),(917,8265145769249180598430),(918,262470492037476332790507159556),(919,10920940888539839766533),(921,3252519),(922,3991994021096221501340137090413146846458331140),(925,2433305),(927,3547433),(928,262472305979671133941301526556),(929,14499618272979467206722),(930,1783483730447679532),(931,14942340130748496445506),(932,1819512527466643500),(933,1842030525603495980),(936,1121476580557750344),(937,103915996545052),(938,999917328870326343),(940,2531609),(943,115154169283443240294711316),(944,124825944554537327589056537),(948,3547447),(949,1765445692438200350),(950,15348127970173423058976),(952,1031445275041407124),(953,5132036482521614609736889760186520),(954,137455128600798),(956,3219781),(957,3252549),(958,3285317),(959,12618104419006816657427),(961,89464348029139843910148101),(962,108202698242201285109932073),(963,76473745654667421699965096),(967,3481929),(968,3514697),(970,126035018231867610875183154),(971,257506036793989630105254789128),(972,14610298737421724516418),(973,257506036793989633953746812936),(974,70126147096801536703266948),(975,100615985537171),(976,1080983771162443888),(978,3383639),(981,28412966863738020437475350),(983,981897982156013608),(987,1026900988382969956),(988,12618036865013211799574),(989,93696104699460626340372505),(990,1135039059707306038),(991,900800198816596040),(992,1085495069048881318),(994,846779546430898324),(995,70126220951332925597876358),(996,3514721),(997,1134987379439861884),(1000,3416421),(1001,1085498367650930864),(1002,3481957),(1003,2941209),(1005,18135842811238431550808072),(1006,1139534964633067703),(1007,3481959),(1011,1080944183911415920),(1012,66498484090639526938181777),(1013,16980517069),(1015,963850593599782998),(1018,819735405523927094),(1019,1035908187637710950),(1021,684627416702812184),(1022,9335137988668359819350),(1023,124826092412252981700476978),(1024,1008886589873487968),(1025,981897982156111924),(1026,657604719426961424),(1029,89464347903039054343880729),(1030,74960817064825511073480744),(1033,13134545706772720951337),(1034,126037785180420023637155881),(1036,3416445),(1037,1026930674324283433),(1038,89464679944432381115809817),(1040,2182504148732798509178196646814019964439319080061993426964),(1043,619038332069011620116506788020),(1045,8892344075503711551645),(1046,1067478469435760787),(1050,2353026940507877404979661744947236),(1051,419247152002633912475140212974033521770502),(1056,126034501659974902867107860),(1060,711652309847171095),(1061,419248647587067170928275128061873673764880),(1065,1035937876733272169),(1066,1117012568181407864),(1073,981897982155882520),(1077,232759023736076107084845989908),(1078,900803498021822473),(1082,8892402627798036652237),(1086,419274404158462846550240972091180995387417),(1091,4464575992129231691817),(1095,711649014467035166),(1099,1139536056761974814),(1104,36574359943351278141587476),(1105,12618036865012607426579),(1106,299599625423736802445373915156),(1107,123710025072775),(1108,136354877857879),(1109,108202919607636519910301769),(1110,13208364209366677250121),(1111,84628017435285879810891796),(1112,16980590749),(1113,693269394247027544480156811270),(1114,103367511432038389123325971),(1115,32522225018673593348898117115159058527139943071748),(1116,36574359938844929735073814),(1119,1648379043718479911),(1120,299612018352387025176547868694),(1124,1026930677478531177),(1132,8486403092793753395252),(1142,16980516951),(1143,1085497268071956649),(1150,72845455265533977341075596),(1154,299612018352387025176547868697),(1155,2072798),(1157,8052963399303364416785811996065796),(1159,1080989268317249641),(1160,10331023454765995687944),(1161,257515709381291294091886379016),(1162,138554572218465),(1163,138553766912117),(1164,16980476129),(1165,2072687),(1166,125356406153333),(1168,1116972980930379896),(1170,8412616116501197168692),(1183,53198639737299335484866695),(1190,83571205636120),(1195,4787215711312213245700121644335272),(1196,1135043461646319713),(1205,10330415389101976133654),(1207,7895918079571503816727),(1209,886400735277397600364078424137),(1213,12618036868861838114889),(1214,3579060201952221798408),(1215,12618009843414641926169),(1216,2109586025132282222282367259844616),(1217,1481735960290443286),(1218,7261870196598804012851693875413014),(1219,3383607),(1220,2547993),(1221,292172589650934328110566522900),(1222,15973728467),(1223,544759509646406076895413289100),(1224,2393557092255444932944096265420817),(1225,1540282755446104086),(1226,11437512784544503603222),(1227,11437373172956055117855),(1228,16980476124),(1229,93091568025196665124397081),(1230,1139547611097522405),(1231,8744567407048492089396),(1232,1134995625105686558),(1233,108203214782563847118823494),(1234,98964100153396),(1235,2393581855892118372950695221706774),(1236,136899398795288),(1237,8053653528),(1238,16980345020),(1239,1116981226327769118),(1240,139104396026076),(1241,881451091183166767883663024196),(1242,10268639272),(1243,92369245175848),(1244,16980345013),(1245,5132043909859618641888166684753973),(1246,16778977439),(1247,136905304703048),(1248,16779190503),(1249,16980517095),(1250,107599010100150317097787465),(1251,16980476092),(1252,136900472274968),(1253,11363739315200122454036),(1254,132507191689388),(1255,292185285143080856073082814489),(1256,109413554888838),(1257,3088693),(1258,15973753051),(1259,139103321694356),(1260,3416373),(1261,10367592619970448998420),(1262,8855464059666629992472),(1263,963858841211764822),(1264,1032518465439133596883513319444),(1265,3383655),(1266,16980517084),(1267,107900983300638041969311782),(1268,9335052421375286984858),(1269,703187724824897537175839735820),(1270,1337602078234935316),(1271,1044961022799585444),(1272,16980492510),(1273,5829855722268025618455),(1274,117659958976631),(1275,1067478469435760772),(1276,9150233644883486449693),(1277,76171182117838041390874820),(1278,11363716799950899028004),(1279,136904701681871),(1280,9335097462319832735945),(1281,11437512784544503603238),(1282,1126032413497762011),(1283,11812470845),(1284,136353804632183),(1285,76171219038349435975893196),(1286,9261274453928635383966),(1287,16845750444),(1288,28412966809694825110355993),(1289,76171219038349435975631020),(1290,99135643779503741924089881),(1291,10330613552982870114321),(1292,1040433780048076967),(1293,66497856896837421320347788),(1294,1080987064260829280),(1295,99135754459968184181399577),(1296,1261096408027660296),(1297,1391629878721413128),(1298,2924873),(1299,1139533865658450016),(1300,13208332683068834390054),(1301,3456759802610970293228846808983953707041439748),(1302,756683907134595081),(1303,9335097462319832473764),(1304,1765472634030112814),(1305,10330307299411914530824),(1306,6937173413731375961323562964074583),(1307,7895855029175781105673),(1308,98967322140813),(1309,1126003273486491802),(1310,2072814),(1311,819741999438700567),(1312,10367592616121956859924),(1313,11437512780696078565398),(1314,812155164439587352626661474312),(1315,1044962122512277637),(1316,10330415389651463372805),(1317,89464237222577360865640456),(1318,7674638256168252850185),(1319,107598678045244540498288645),(1320,120960373522453),(1321,762637562868388334203147034674),(1322,89464237222577360865640473),(1323,137454121574547),(1324,99135754491495030840434713),(1325,1044962122310148135),(1326,124258908332187),(1327,136905304703072),(1328,138555176222816),(1329,8560320698774472663204),(1330,124825428261900788135673878),(1331,107598678076773038303895588),(1332,120960373129285),(1333,1117024657372807265),(1334,99136086640974748803276808),(1335,1085494518957596873),(1336,136354542321736),(1337,1121523316177813670),(1338,963857191877664901),(1339,12618104421206980812825),(1340,124809335308436),(1341,15906218144),(1342,33853833920188962826453008),(1343,981897982156128310),(1344,12685000861),(1345,16779059359),(1346,66497856833789775383339156),(1347,10330505459994743455761),(1348,1044962122512392367),(1349,108203214755541699262930991),(1350,124829781698010181263736854),(1351,9224218816401005338781),(1352,139104060448956),(1353,66497856896837421320347796),(1354,1035937873579024425),(1355,1139548160853319868),(1356,8855401035659521876039),(1357,1044962122310688903),(1358,1949923),(1359,130857387475110),(1360,12101951378660031799304),(1361,8892402626148500578480),(1362,1067447680156934276),(1363,9150620954448621805607),(1364,8449626707038779580580),(1365,1080989266169765993),(1366,124825391327875843876003871),(1367,886400735498763035596462563366),(1368,122608969900183),(1369,2048111),(1370,7261394825205866787613915752996873),(1371,66497856797758229383905413),(1372,1035950524204638342),(1373,99136086640987943144554504),(1374,1139548160853319900),(1375,123705259655192),(1376,9298239956233342033961),(1377,16980091054),(1378,1135011022027219100),(1379,1071984270167023814),(1380,16175055020),(1381,1080973869852729385),(1382,9297978755151536250903),(1383,1130533264211607716),(1384,14899593388),(1385,125355601207437),(1386,12483698833),(1387,16175128753),(1388,14647012062339038109700),(1389,10330320812410021150725),(1390,8892375604549595537584),(1391,16778125407),(1392,2804229396311583113222),(1393,299617157098853683939135242248),(1394,1117018059497611305),(1395,16980304031),(1396,136900472651816),(1397,9150296695277598482455),(1398,9150589481488167305336),(1399,1139547059596656760),(1400,10330424401798923231249),(1401,980480550969046753614878007362),(1402,3813588059840100953665745196412329075820142596),(1403,8053768216),(1404,120960977502356),(1405,1134999472658194472),(1406,93091752492638501932867609),(1407,136903559659544),(1408,93696104843578564000686087),(1409,15237542081323005001750),(1410,1062977070912282820),(1411,16710811672),(1412,10330505466592283009046),(1413,93696104730988573517668377),(1414,1121526065091354820),(1415,12618036868861838041110),(1416,2072733),(1417,1135043453593198689),(1418,136905171460325),(1419,136905304703000),(1420,103365905473693),(1421,36574359943351278275829780),(1422,881448370989410186023984865321),(1423,15200585535083281694728),(1424,252559716987521837668862312452),(1425,107598678099293235598630948),(1426,17614360195764928077432756408097587204),(1427,13429788193594314162225),(1428,8412679160296561352741),(1429,544759510679549850211432243333),(1430,3088695),(1431,1126026915805282482),(1432,10330415389651731947542),(1433,62871706577752443885592712),(1434,103365905457297),(1435,16175055023),(1436,139103255109728),(1437,1400686012485501032),(1438,886468435344661454830715985993),(1439,93696104699460627078701094),(1440,8892344075504718184593),(1441,107598678076772488547999780),(1442,1044962122311262409),(1443,108203214755541699464142895),(1444,15973753039),(1445,16175079631),(1446,11363649242107862130708),(1447,59155270617812185586262793669562507288),(1448,8744747577974843482260),(1449,981888634763567250),(1450,119687567288493311217205314),(1451,139104396026044),(1452,1013431975908999325),(1453,84931097580054907558871062),(1454,139104060407965),(1455,1040455772629680294),(1456,306282047181119044224057643470630171246617),(1457,124807187751066),(1458,11437373172956055117849),(1459,132506722296016),(1460,15973752991),(1461,16174932127),(1462,123707676033183),(1463,1080990362527146057),(1464,1013431976714698909),(1465,71637304344289428509073540),(1466,1071983720075411495),(1467,10330505461644010897425),(1468,1693419988264484917),(1469,11363757332347545362452),(1470,13872496543863465910313),(1471,16175055055),(1472,16980344989),(1473,11363739317949035880468),(1474,1013430876397371551),(1475,1085497268139327657),(1476,1013430877135978650),(1477,1712335),(1478,72845344589573134576918664),(1479,136905372786917),(1481,1080985420429500528),(1482,8449626711987856973988),(1483,131957436235919),(1484,12027736547755672788998),(1485,299617157098853675141968347156),(1486,963883583378350217),(1487,31133418915280303409061913),(1488,132506655170726),(1489,107599010140683813456879657),(1490,89464348029142593159110664),(1492,1071984270166999175),(1493,1121526065091354845),(1494,909407),(1495,138003474841748),(1496,93695551328666361425813529),(1497,10330613552982870097937),(1498,10330316306611169271816),(1501,299612623073582792313586130969),(1502,89464975227449398050234376),(1503,2072671),(1504,76171219011327288455594156),(1505,10330307299411780313096),(1506,1693419987324559413),(1507,12617908257),(1508,22972247214602081519443974),(1510,8265123243004034752625),(1511,99135754595085519656919108),(1512,15237433991081509568537),(1513,99139185693982980500168729),(1514,139104328925358),(1515,12618104422856248451091),(1517,89464347903039054343864345),(1518,33854018603818425759678508),(1519,1035941177416278183),(1520,15237474523479968129046),(1521,11363649245956354228265),(1522,1035941177416278159),(1523,28317776302989068642130713966038496449290116964356),(1525,17614096554156082120614521895129235460),(1526,11363757363134139375652),(1527,1837523628649390084),(1528,17613609726801645310645872814238875652),(1529,15089828501747556081668),(1530,1139537709787512860),(1531,8892402629996791070865),(1532,119989097627488584571437060),(1533,71939609680768615469858967),(1534,10330568516986596392967),(1535,16980385951),(1536,8296352310013454361379438493581316),(1537,6567788573550717616156),(1539,1085491220019667089),(1540,49187399129987718660791845226631184389),(1541,89464347790445215033270289),(1542,88521222914078),(1543,810716109090488350),(1544,14905446623357811671084),(1545,402911604467305548626650698080924291088388),(1546,132506655170758),(1547,1008927271132332084),(1548,8301881606666467917848),(1549,9335137994716210602180),(1550,9297870650066969813079),(1551,71335072983970160288530573),(1552,11363433064927097757716),(1553,886400735498763035595321565225),(1554,8892393620597372477639),(1555,9335183037310225391812),(1556,8892344075504718569632),(1557,1085497268072390852),(1559,71334740861516989099909265),(1560,1135026966690889852),(1561,1035947774888738918),(1562,88517128732700),(1563,1085493417432424617),(1564,8744301683124866555945),(1565,12617964804669790674951),(1566,107598678058758090038738980),(1567,1818735),(1568,999893686014959766),(1569,596755109204251885999418310672),(1570,53199193144132843315757192),(1571,9335137994716076343465),(1572,10330568523584068886553),(1573,299616552193145460409961259033),(1575,16778911943),(1576,1126026365042745478),(1579,9335097462319832858797),(1580,1008928925768999008),(1581,57126209620339000407900180),(1582,132503769137312),(1583,616563963369094323334083297414),(1584,9150598490336890331256),(1585,10330568524683647590420),(1586,1117015316825890936),(1587,623994323909329222978881552548),(1588,5050894465311299326956853083291785),(1589,1085493418036633764),(1590,1117016417612955768),(1591,76171219011325635698483372),(1592,8892375603998564417693),(1593,2048095),(1594,6641476425017444212745),(1596,29961965646353279914391515904291907012083186728964),(1597,1391629878721429524),(1598,51509978423461052133042600512445464598),(1599,9150233644879191466009),(1600,8892393620597171101872),(1601,126456051982423),(1602,37782842856461103320588318),(1603,262474421489161483201370275844),(1605,1080990361453142057),(1606,1121528814003601508),(1607,9187527987483609169974),(1608,2072783),(1609,419247152002633912475140212972383449022470),(1610,16710549556),(1611,1391626030229389320),(1612,1013402285939949598),(1613,851279296895164548),(1614,8892375605649040023728),(1615,10367601624420723245078),(1616,8412724196295184293984),(1617,981897982156275784),(1619,1080990369707925609),(1620,1085495618804056136),(1621,810742502202318983),(1622,1004420378071195782),(1623,10330568516987066195975),(1624,8486506689886686535782),(1625,8707894651363545030829),(1626,93091568025196665124528169),(1627,1004404982089474194),(1628,13872496543860580065321),(1629,108202919607636518030991401),(1630,8621046651157975999391358970568708),(1631,138000991568022),(1632,693321381599275554452740972564),(1634,93091567993669817861308421),(1635,70125372288515545213755527),(1636,16980386011),(1637,8486511172590022500448),(1640,8486529178192438960152),(1641,1035953272043544681),(1642,124809201172684),(1643,8855473093254163800136),(1644,9150233644879728287753),(1645,136902620217416),(1646,136901278040116),(1647,287228385206301860954808418323),(1648,136904230830152),(1649,139103724306456),(1650,1139532215585407016),(1651,136901412257846),(1652,16980435164),(1653,69291141344005640122102738398063435796),(1655,100616455241779),(1656,8892344075504718160017),(1657,126034981293335217824931860),(1658,8117414157133615865989),(1659,8191286701821508370577),(1660,8301967166263765680273),(1661,127008962584740),(1662,1130530512345358486),(1664,1026935627428962436),(1665,85768350007324),(1666,732891939054826197901231071257),(1667,125908712800453),(1668,8117450179332826775684),(1669,3468379739159299039239),(1670,465525886129827611764275708054290032566276),(1671,990907380501389460),(1672,1139532215585505332),(1673,12618104422856517148694),(1674,62870046294216368882516103),(1675,11363649245956488470569),(1677,1022569606016082725675769102377),(1679,11363649242107862032389),(1680,103365905473689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d3c5b08b1d10f9 0x2044377871b0d4e 0x1a1434888090fa2 0x2c76671885e90fb) (w 0x225a5a7cbf510fd 0x3641728b6103b6 0x21f458e8b4f1896 0x24642f686a71376)) (q (w 0x1bbc58889ad0666 0x1a1455586911022 0x21f627d89b9123a 0x66c3098ab50271) (w 0x2c8c6078a3d0202 0x239c4a68ce911c6 0x21f445d88e110e2 0x201c38d87d113c6))) (q (q (w 0x1a9c34888111012 0x2aac48c85ed0d0a 0x12f44dc891d1622 0xfc47680dd09f6) (w 0x26ee0ff89ce90fb 0x12f43b9ccc90ee5 0x13ec4dc8b111232 0x7fc1d089ce9557)) (q (w 0x374555887c956b 0x18a63148b4890fb 0x2aae27d89ad1586 0x22b243ec87d01ba) (w 0x1c1406a8ae11236 0xc2442840d59706 0x278c06a85609237 0x201c37787d10f4a)))) (q (q (q (w 0x155c5e288111012 0x2774674885f1236 0x1a9c42e894d108e 0x26b419985ed1622) (w 0x18341fd89b9123a 0x35648c869b09f6 0x211e4408afd11cd 0x2fd443f84770f71)) (q (w 0x33c06c84931a06 0x1cb248dc1071706 0x1ee4451861508f2 0x185425c88da8c2b) (w 0x14243828561004a 0x157c67488e30aae 0x278c423891b11c2 0x201c37787d10f4a))) (q (q (w 0xdc434888111012 0x1a1435382f5020e 0x26b419985ed1622 0x105c1fd89b9123a) (w 0x246434d84fb0c1a 0x22b42f088208abf 0x158460087810706 0x199416781e106d6)) (q (w 0x228417288970cc6 0x1bbc38d80d91896 0x1e9440487d11022 0x1a145bc880713c6) (w 0x9f418488f910e6 0x17b45888ce91586 0x24744d683331232 0x13ec30683fb1372))))) (q (q (q (q (w 0x235406a855f0d36 0x13ec4dc855f0612 0x33a465340d581aa 0x335a06ac4fb01aa) (w 0x1dcc06a436b96de 0x246458889b9097a 0x374476803f09f6 0x35606e8aab10fa)) (q (w 0x157e0838a8d100d 0xe0a30ac5210d89 0x8140f086db1146 0x1f5417f85630ac2) (w 0x1d5c3ad89870f4a 0x1de408382cb05d2 0x3302396c6810aae 0x23440cd8ceb0e26))) (q (q (w 0x24045ff8309113a 0x18344ae83fb0e5a 0x17b434d8975123e 0x259445483331232) (w 0x12f443380d919d2 0x13ec4dc88e9135a 0x24643b98b111106 0x26b45618629097a)) (q (w 0x18a658884fb1372 0x208c314859f14e1 0x1a9c67486d512ca 0x23b406a8975007e) (w 0x3ca06ac0dd09f6 0x18d411340dd8182 0x26b418d860c8c53 0x38c0be47738d36)))) (q (q (q (w 0xc3439688f481c7 0x21ec42d868901b2 0x130c2f683331292 0x26b46748b111046) (w 0x1a9c60b86d51332 0xfc48680d50d1e 0xfc4a3877307f6 0x1cb652088ae8dab)) (q (w 0x1b5601f8b390da9 0xbb43c3866905dd 0xbbe2e685fb157a 0x25223b9c4c310b5) (w 0xbfc0fb81ff099e 0x1c4438b89870f1e 0x1a34463868f092a 0x21ea267c8df0596))) (q (q (w 0x22bc06c87799622 0x1ac2ae8107099e 0x23d2267c8df118e 0x1dcc2678787861a) (w 0xfc06a89290daa 0x1b5634489ba899f 0xc6406a8313099d 0x133e06a84bf01aa)) (q (w 0xfc2d98319118d 0xbba410c4cf01aa 0x25244a785fb1756 0xc6446385a70b72) (w 0x35401f8821128e 0x35401f8ce1099e 0x24c42d0892c807f 0x12ec01f42ef9916)))))) (q (q (q (q (q (w 0x1a3455a403f81aa 0x143424f40d58b4e 0x41c403855f0f4a 0x1cfc0ff8380899f) (w 0x157e29c8cb08703 0x8a60ed82290701 0x3272410c5ed0a11 0x19a401b48238b8e)) (q (w 0xde2fd8abd05da 0x1272423c1a918c5 0x4321b6c36d06de 0x2fca084c90b0212) (w 0x17c56d410d80be 0x21f602f8a4886df 0x1e6244bcae11699 0xe6c45b48ed8212))) (q (q (w 0x246e0858bf8916f 0x17862f088ad12c1 0x28a43a1828b1461 0xe122f0c5e1115a) (w 0x1d0e1e983cd003a 0x2cc248ec3a1099d 0x34c1ac49bb820e 0xe2c1ed49dd81b6)) (q (w 0x17544f74a298baa 0x23fc2da88f09483 0x1044206856e9493 0x1a642bd849e94e3) (w 0x16d4440457b8f4a 0x168c46d4a8d90ee 0x8d41814aab91c6 0x4741bc4ab58ce2)))) (q (q (q (w 0x287e1d08a1e957b 0x324a4abccb312ad 0x12040a74adb81b2 0x47608e8302829f) (w 0x2e6a58ec8d9099d 0x26342494b2381b2 0x62e030818a931b 0x2cc608283a9093d)) (q (w 0x1cd245ac47b1169 0x160a39ac3a11146 0xbde4f186bb05ee 0x4e22c1c4570159) (w 0x2d3e0808b398336 0xefa5b0c2a71815 0x2dbe2c4858b00aa 0x47245bc8b7093d))) (q (q (w 0x2f406f411d8432 0x2e9e1bd8af89723 0x2f8a5d5c2950481 0x1cd25dbcb4d066a) (w 0x96239ac7a513c6 0x1a8c192858904aa 0x2b5c36186690d42 0x1f434842558c32)) (q (w 0x186e30d8ac680fb 0x1fa563c1f917e1 0x12e449a407f8816 0x1094330849c9773) (w 0x99c1734bcb884e 0x2b6417f4bd9845a 0xb2c06980db158e 0x159e2d6856695b3))))) (q (q (q (q (w 0xfda5f4c0ff1735 0xe5441d82af0136 0x24e402b8067118a 0x1e441ef83d514b2) (w 0x2de4404880f0fa2 0x140449d85a30d06 0x154c249844306f6 0x5ac0b781710bda)) (q (w 0x137c1a3867b0656 0x216446e86b90d6a 0x12e424084b1124e 0x1a740a98357007e) (w 0x15a433a409b89de 0x324061849313ee 0xcac35a81590016 0x120426f8a830d72))) (q (q (w 0x26c277869d0972 0x69c03e409b897a 0x15418140c380ca 0x180c1a886bc8193) (w 0x56633d8c4a82a7 0x33c06c89d710f1 0x1a0c674893a82d7 0x5ac4f0880916f2)) (q (w 0x231449c89430b62 0x13ec25888dd10b2 0x9fc119416b861a 0x5be0ed806b1496) (w 0x5ae01f830502d5 0x2a44334866b12ad 0x341c1aa86070d6a 0x5ac27d84b11922)))) (q (q (q (w 0xc2401f8cc9060a 0x9fe2fd893882d7 0x2ed2157c0a5197d 0x12f40b5432b80ca) (w 0xd1e5968a0282d7 0x53a1a8cb3b05f1 0x167c5e7414f89ea 0xf0e25583c286af)) (q (w 0xf7e31183b90b11 0x4d2255c33d15f9 0x273a277c1390032 0xea634682050752) (w 0x2e82280c1c70171 0x32d22b4cc1500aa 0x16fc2b946bd8676 0x1aec56f849e92af))) (q (q (w 0x13342f049d78f4a 0x1e944f189c50f72 0x1c4c38884250fa2 0x15e432b81391226) (w 0x13361d085990aae 0x2372092c0c10249 0xe741e649e1807e 0x29662d286909407)) (q (w 0x19ac30f83c1095d 0x127a548c6c50d8e 0x1e041c14afd8736 0x1f4453383c8965b) (w 0xf260f0868113b2 0xb2c3ab8cbd0eb5 0x2cee25d86f294cf 0xfc41fa85251799))))))) (q (q (q (q (q (q (w 0x2f3625a892107ee 0x2f3436589070f95 0x2cea5e6c4b51242 0x1f2c36588550d9e) (w 0xfd45e68355007e 0x2a1259dc3f707e2 0x9c65a8857504e2 0xd9c542c26b1551)) (q (w 0x93e350824e9553 0x215a5e6c03f12f1 0x19dc4344b7d96fa 0x2df6342803f16fa) (w 0x1b6a5e7c0ff142d 0x3459d4bf181a6 0x2d5425047a18f42 0x37e06f86dd020e))) (q (q (w 0x18402d86890e69 0x2fce37d82328e6b 0x20d21dcc3b90c35 0x290a30dc1ff0aae) (w 0xb2c396483583fe 0x2ec21a80b08e5b 0x27f43ac8138886b 0x17f42b74bf5820e)) (q (w 0xe844d34bf98b9a 0x4e25ffc68d03fe 0x301602d8205193e 0x292a200c06b0801) (w 0x3237dc06b0df6 0x1f2607c50509ea 0xcf41724c1780d6 0xcdc5634c2d81b2)))) (q (q (q (w 0x31362768af89897 0x11bc1db807107b5 0x31562dd8bda98a7 0xe1263bcc7d05f9) (w 0x15644ab4c7d87fa 0x204c0ff89e692af 0x299a4f3c59b0aae 0xb2c5f189e706fe)) (q (w 0x3141ba49e78d16 0x174432640c5806a 0x296c24f4c898bfa 0x296e08387a517a2) (w 0x22e1f984ff0115 0x200a27fc29b014d 0x12d44f04c8b89f2 0x240794c9391d6))) (q (q (w 0x117c2338802993b 0x23a43678c929007 0x329e5408366994b 0x32964748ca519b9) (w 0x5ca563c2d1158d 0x2acc1ff4cb18a6e 0x12d44744cb393c6 0x35406688e2996b)) (q (w 0xc6464a86931176 0x213c4d28cb511ba 0x329447388e90986 0xd3c30e8a12934b) (w 0x119456e461d9502 0x23ac33b86909427 0x2b7646e89e10d0a 0x341c64ac5fd1855))))) (q (q (q (q (w 0x12c436888de994b 0xd42494cb591ce 0x1b344e188ea997b 0x32d665a84b111be) (w 0x13fa660c121095d 0x7a452044418882 0x290627d88de89ff 0x330e60a8569077d)) (q (w 0x30aa492caab124a 0xb1c59a4c2b8bfe 0x27c629989f0966b 0x28a21dcc5bd0771) (w 0x124a1d9c0730766 0x28a61c5848301ca 0x239a5fbc2c717ed 0x3272664c6d1025a))) (q (q (w 0x6b45bb4c9d801e 0x333604c80b696ef 0xacc56a8a811435 0x333e35086c49437) (w 0x1b221cac395012d 0x13b464549cd939a 0x2fc606d8bf09917 0x6325e5c4231795)) (q (w 0xb6c0a68303014a 0x17f460f841e99af 0x216406c8878983f 0x2192670c8dd19bb) (w 0x15e42f04ce38d96 0x7600e83828bc3 0x20e1c88083083d 0x3de07b80fd0db9)))) (q (q (q (w 0x1f9a675c0e705e5 0x18642c447e79676 0x7ac2ba458986ea 0xf2c510855299db) (w 0x1a8c0d243cb8886 0x2e560f58b949443 0x93e311824f0021 0x1b0a67fcd070add)) (q (w 0x28e420f4d03997e 0x8641dd8b5e9473 0x33fc5b989568777 0x2d7e2df85591a0e) (w 0x1ebe27684f90f5d 0x2f0a5b9c38b1855 0x32bc36e4bc381b2 0x199461d436f86de))) (q (q (w 0x30ee25b87ee9857 0x1a0c0a588bf1345 0x13b427c8854917f 0x291e2e18a469a33) (w 0x1fa62cc52b18b1 0x14c1e1407f84d2 0x6de0db8cf884d3 0x18521e1c68d17ad)) (q (w 0x173c50946158d42 0x2f5e2e38c529427 0x2c0215dc68d0575 0x1a0c52c4b018d1a) (w 0x1af633f86bc94b3 0x287a045c00b0115 0x19a45104a1f8b4e 0xa36165828c9443)))))) (q (q (q (q (q (w 0x2f2a45cc68b1171 0x169c2004bcb8d12 0x286e0df8a1a8803 0x337a485c36d1215) (w 0x1a2c3194c5381a6 0x4261b681088c67 0x2c8a4e7c689139d 0x1a2c17b4b238cf6)) (q (w 0x186e2cd861a85ef 0x269a5ffc5a717fd 0x166c11449a78d12 0xe062cd83808453) (w 0x1cd2602c1031809 0xdb445b473580d6 0x2cc14980a686db 0x168c4b342938176))) (q (q (w 0x165c4af48b7926a 0x168c47c4cdf92ce 0x16dc4bb4cf991e2 0x338c4344d1d91a6) (w 0x17f451c8c6a99c7 0x2a040aa8a3a9473 0xe2464a4a3b8d4a 0x28163508a04992b)) (q (w 0x234a278c4f116e1 0x21fa691c95f0b62 0x25da692c8770b46 0x226a693c9350b6a) (w 0x234a694c8910b6a 0x158a695c9350b76 0x2d4c3e24d2d84ba 0x8b23e2cc4d02b6)))) (q (q (q (w 0x6ac41c422d967e 0x6540a0809902c6 0xcf44cd40998322 0xc8417e41ab8cfe) (w 0x29e42b943218646 0x266e09183028647 0xf4259fc03f11a5 0x30c21e8c3d318fa)) (q (w 0x1d725a9c6a1192a 0x16cc5d241318262 0x31f63128a0e974b 0x27645a680db0519) (w 0x1d943ef86d90ec6 0x2612697c2ff051b 0x2044403876913c6 0x16940ff8a59130b))) (q (q (w 0x2eb43d54d318d06 0x34ce32986550c66 0x34cc0ff830f11a5 0x211269ac67b11d6) (w 0x34cc1a84d37835a 0x254a1a8c1070d0e 0x6a45914d338972 0x1f1e1df87c69a73)) (q (w 0x186a69dc5e71089 0x14c4362461b83ae 0x331c10e4d3d8d42 0x194c58145878b0e) (w 0x331e48a89529607 0x203c25086530d21 0xcd44e54d3f8f4a 0x30c219ac67b13fa))))) (q (q (q (q (w 0x65405c85310826 0x3052058c4310162 0x34746958d2307b2 0xf6646985a512ce) (w 0x1f2c26b82d9165d 0x15641c689d115f2 0x1dd2218c4810716 0xd43b884d709aa)) (q (w 0x120421881f109af 0xf641ed83b11862 0xe2c5b98c9517ae 0x259c691859319f6) (w 0x3474695846f0b4a 0x14c436443d991a6 0x30c41cc897d113e 0x2d1460a861916a6))) (q (q (w 0x21140328c950ab2 0x259c260886907b2 0x348c69588d30b4a 0x2cba1ecc5931a3a) (w 0x30c416d86a50902 0x15641928a6f04b2 0x34ca192cc9516e6 0x25121eccd2b07b2)) (q (w 0xf6669583d90966 0xd444284f50ee1 0x10c447581f11a72 0x41c25c848112a6) (w 0x325443489031862 0x33ec5b984c1064a 0xec41db89450d0a 0xc961ec8c15076a)))) (q (q (q (w 0xec619284b9198d 0x2b24618838f1729 0xf9c5b58d3d0cd2 0x259a1dac89f0a8a) (w 0x10c60fb81ff1742 0x2ac38886550ec1 0x1ac34380ff1612 0xf6449a83b50d4b)) (q (w 0x234c24a801f0862 0x4d4086813a8d93 0x9e420e8610821b 0x25f636689a48ec3) (w 0x33244738d1113c9 0x26944be88eb0da2 0x274647589e112fb 0x27840b5897d11bd))) (q (q (w 0x1a6c6594af991d6 0x23a447583eb100e 0x2be657c88d51926 0x238c4be8a4119d1) (w 0x25f647589e115f2 0x22cc08687810039 0x2692459ccaf15c2 0x25f64be8a418d96)) (q (w 0x184c30c88ad11c5 0x90e1cd824295f3 0x7742aa8b75045d 0x301a0eec5b3149e) (w 0x112446f88311916 0x1e644458421088a 0x127424f84790202 0x108634288d711ca)))))))) (q (q (q (q (q (q (q (w 0x10842868af90d8d 0x278c3d2897d11ce 0xdf403583d3100e 0x2b744078791142a) (w 0x116a210c4950b66 0x6a40d3842508f2 0x414070849f0946 0x1c1c36e8bfd195e)) (q (w 0x62c1e9837d0842 0x1e943c8877f142a 0x2044403880f0e36 0x235c4728add0d0a) (w 0x1ac24a85b312fa 0x108638d832a81c3 0x19bc3ce802b13dd 0x112634789a4884b))) (q (q (w 0x2442383c5bb044d 0x235c43887091502 0x222c29584c48e13 0x77445a8709169e) (w 0x1cfc3e887a5042e 0x202440385910e36 0x2b741cc83a31022 0xc2c427806b01c2)) (q (w 0x171c286866911b6 0x9540c482830d86 0x16c44be88e70c32 0x237434283091176) (w 0x23a44f088eb0cee 0x16f412a40e18892 0x23ac52088e683bb 0x23840ee870993c2)))) (q (q (q (w 0x283c37340e181c2 0x32d447446e784b2 0x321a070c0e10892 0x25fc08088b509de) (w 0x2aaa3bfc5150346 0x112447480e10972 0x235e080849e90e3 0x14ac46e888b11b2)) (q (w 0x2dfa46cc50d0a4a 0x239c470cc8b0a96 0x23a40b588eb0d96 0x40405548e58892) (w 0x22ec03284b111ba 0x213c44588310612 0x6640e281b9038e 0x19dc07088e30d06))) (q (q (w 0x23a40b588eb10e2 0x1e9446c48318892 0x1a4442788070972 0x23944188553097a) (w 0x239c30a88711006 0x5ac47586770d96 0x23a407088e30d06 0x1b344e840e18892)) (q (w 0x23a4070883191be 0x20c447440e18892 0x9e455248318892 0xb142e4824484f3) (w 0x222e25e883090e3 0x11244748aab1639 0x22ee47180e111aa 0x19e4475899f1231))))) (q (q (q (q (w 0x20c422488e90cee 0x237e258883091b3 0x2aa470c8e11061 0x6640e3859318ea) (w 0x154c0c4864b11b6 0x117c30f85270972 0x112447488310d0e 0x18b446c80e111aa)) (q (w 0x200c438831c91b7 0x1a4425c88bb140a 0x23a409488310d0e 0x236446f88dd0892) (w 0x200e07088d50c5a 0x12e4224892511d1 0x20c447088db1006 0x38446a88dd020e))) (q (q (w 0x222c42740e191be 0x68405540e181c2 0x384384444980ce 0x10ec5f240e191be) (w 0x1c2626189428877 0x7e43b4873f0459 0x200e25c8936845b 0x338407083331635)) (q (w 0x13ec58889b9135a 0x12f40b589f511e6 0x200c49385b5126e 0x1b4436589451007) (w 0x149c61448319282 0x1ff4290809a909f 0xd5204dc4fb109e 0x26c41847fd9696)))) (q (q (q (w 0xbc467980e08137 0x1642445c493019e 0x282410b83031562 0x283c44588090d22) (w 0xd9c334866b0cda 0x17b430284170d86 0x21c432488c9118a 0x1a3c30c8ad70bca)) (q (w 0x222e23385531272 0x2a2c45dc35d17cd 0xccc5858b830596 0x3841b388f303be) (w 0x24f418782c50612 0x165c2ab86831212 0xa3c1ae8bdc91ab 0x23cc1ff8bb10a6a))) (q (q (w 0x2ca40eb80e1060a 0x9442c88d5118a 0x1f444f18561097a 0x202440387690dde) (w 0x17b434885091022 0x155c341862d127a 0x20ea29ac9390b2e 0xffc195861317ee)) (q (w 0x216418288f301fe 0x142459484bd01c2 0x278c408871b1272 0x15864628a59100e) (w 0x2fdc42c8af11075 0xffc07086130622 0x20ea46ac71b0452 0x21c5ec86dd0542)))))) (q (q (q (q (q (w 0x216467080db08fa 0xb3c16682e5083e 0x2f8c594837b097a 0x23cc18280e1110e) (w 0x158435785f511aa 0x1cfc37787d113c6 0x29644088809100e 0x165c484893d118a)) (q (w 0x222c49d85351272 0x119c2a9852b1126 0x20c404d89450cee 0x1bbc255887888fb) (w 0xd9c40888591502 0x23cc3108bc5062e 0xb1418480e10c92 0x165c29a847d061e))) (q (q (w 0x14ac449888b1276 0x19dc41884670aa6 0x11f649c809b128a 0x11f4427861506a9) (w 0x13b43fe447d9062 0x11f6418847d09f2 0x15a41418aa31959 0x14d630c8ad7182a)) (q (w 0x2a0c03e81a11125 0x1c7441d86a300ca 0x17f42ba4561858e 0x149c3348d0706aa) (w 0x15fc30986c70d86 0x74c0ea81d904ce 0x24f445082e50cc6 0x1ff62d286831212)))) (q (q (q (w 0xd5453c8467183d 0x338427e884f1a0e 0x281c3fe488b819e 0x1bbc4f1888b0ac2) (w 0x169442c8811100e 0x24ec185868314b2 0xc140ee861501c2 0xb8418e4561918a)) (q (w 0x2ef2445c68f0ffb 0x235614f82c7146e 0xd9c46cc33f01c1 0x204439f88d51116) (w 0x23142b08a5911e6 0x14d449d88590cee 0x249c2d188a08ac3 0xccc54084b919c2))) (q (q (w 0x3841b388f30596 0x158418782c50612 0x14d449d86830c42 0x192415a85609117) (w 0x119c43a85fd0ba2 0x1b1c290852706aa 0x251423e84bd1116 0x2f1204dc8310136)) (q (w 0x2a5c00f4347868e 0x11f6188834d10b2 0x8a449c831b152d 0x202440387d113c6) (w 0x38433d8bc51022 0x24ec2d2869b08fa 0x1cfc60542299386 0xa7c16388111076))))) (q (q (q (q (w 0x2a5c1b38b791652 0xc1442c831b01c2 0x169411488f30616 0x24ec341869b118a) (w 0x9fc32342299386 0x338445085930b2e 0xccc56183530c42 0x38447983670596)) (q (w 0xc5c1878309058a 0x270c49d86830452 0x26c49b86cd128a 0x140c1aa409b9062) (w 0x2794648890709aa 0x250436888028453 0x168c22442298452 0x20ec33b84b9124e))) (q (q (w 0x224c07f8683038e 0x277c42c89370372 0x26c11489450d9a 0xc3e18780e084ff) (w 0x169403e830519c1 0x1a0c42c88c500ca 0x277c33b81990612 0x26c0e3883b0386)) (q (w 0x1b3449b827f11e6 0xa0a13fc229128a 0x250413f893b0a9e 0x251436686cb126e) (w 0x38204dc09b0452 0x33845bd427f869a 0x4a419f8a8101c2 0x30744a9433f8666)))) (q (q (q (w 0x9821a6c1c7036a 0x12fc49a426181ce 0x1586182890288fb 0x261c407864f0d21) (w 0x193e34387110e32 0x15942b184051165 0xd8416882fe9007 0x343428a81ff06a2)) (q (w 0x17c08386870942 0xec62e083b086c3 0x2f443b7849706c1 0xd8606b87690f4a) (w 0x125e4c3843105fd 0x1c4432a876f922a 0x254c1da89149063 0x2c2441880aa876b))) (q (q (w 0x7dc5d089149063 0x195448b898705fe 0x2c2405589670e22 0x41c343806b01aa) (w 0x201c06883609117 0x2ac5cd828f1022 0x34d41a886330d22 0x1a1c49181ff0daa)) (q (w 0x254c0d4888b020e 0xbfc112880286a3 0x1dbc48b43618cc2 0xcac05587110caa) (w 0x227c42280ff00ca 0x1a1c0cc81b1037e 0x285c24b87108edf 0xed44a244978d0e))))))) (q (q (q (q (q (q (w 0xc44434810701fe 0x2ac32a8496876b 0x6b40328687076a 0xed64a9831110d2) (w 0x245c00f81070155 0x125e0d680650d0e 0x211424b83b51229 0xed6188886912a6)) (q (w 0x15943c083dd0705 0x8943308359075a 0x2eec25083c3093e 0x1ac0838687120a) (w 0x331a02cc05f00b2 0x1dbc3a983b50a3e 0x15841ec888512a6 0xe0e469831110d2))) (q (q (w 0x24c14a852b1319 0x13f40a68ad504b2 0x229c3e5409384da 0x2b54057815116b2) (w 0xcac4228cf5010e 0x5e41b38093113e 0x24e0e184fd02fe 0x188c20980af08e9)) (q (w 0x14344b386c716e2 0x128425c843103fe 0x1954329891705fe 0x261c3d2880f0d22) (w 0x24c1b387110e32 0x70c4a2817f020e 0x3bc1c184b109fa 0x21a44698753110a)))) (q (q (q (w 0x158434383d90622 0x2be0ff86328127 0x546363829515a1 0x4e40558b030e21) (w 0x5e40358bb882f3 0x9b62868525128a 0x61c28e84510159 0x1c5c32781f90dfa)) (q (w 0x2d3c380851b0a32 0x66c07f868702f2 0x12c44a2438380ca 0xb0442289770706) (w 0x9b40a8825b057e 0x1a1c49189710a7a 0x54614f819b01fe 0xec41c1c6c91229))) (q (q (w 0x12542588953003e 0xc44434889f0336 0xeb646985610126 0x201c3e887a500b1) (w 0x257c48b83eb1012 0x222c0bc89350762 0xf6446989230a2a 0x1b1a1dac0ff0d0e)) (q (w 0x54413683670bd6 0xeb44a283b512a6 0x227c0cd80ff0d0e 0xf64049831110d2) (w 0xd420a8c8d30ac2 0x3541d489350972 0x1a9428b426d928a 0x5444b381ff04da))))) (q (q (q (q (w 0xc44434889f0336 0x234c2b083d90126 0x341c53d8cec82a3 0x1b1469e86231442) (w 0x15640fb83990d8e 0x261c3d282ff0bb2 0x1c4432a8653122e 0x5e409c80ab0a1a)) (q (w 0x1a1c25c893500d6 0x259c4a2810702a2 0x15841ec809304da 0xd46469831110d2) (w 0x30c427c84691709 0x2b4c02380b2875b 0x64c06387c5024e 0x15840af82f5036e))) (q (q (w 0x54405084610a52 0x24c1a881a7108a 0x252059c31110d2 0x49c0f581ef008e) (w 0x6dc0c980c70f8a 0x284230852907de 0x154c248848f0166 0x57c17a852908c2)) (q (w 0x69c422856102a2 0xc44434809306a2 0xd2415f8366812b 0xeb42918cce8143) (w 0x69c4228151012a 0xc44434809306a2 0x2ce6158b00812b 0x1e94686866506c1)))) (q (q (q (w 0x3443b4871b0fa2 0x2044404880700be 0x245c1f580ab1736 0x222c49a83b112be) (w 0x259c04a89530352 0x248c4a2826d020e 0xf64188886911a6 0x25604985610d0e)) (q (w 0x6de03586871061 0x12bc21d82831229 0xf9c0db80f5032a 0x6a400f84b3126a) (w 0x604188886912a6 0x254258847f092a 0x15841ec88d302a2 0x19405540958126))) (q (q (w 0x26840e380ff108a 0x21a424a801f12a6 0x245c0cc86870622 0x21141a6805882a3) (w 0x201c03287d10f4a 0x41c1f580ab1012 0x257c0cc86871246 0x5444a24059922e)) (q (w 0x166188886900b2 0x12c44a984b30705 0x2540cc831110d2 0x2b042c141518ac2) (w 0x1bf40c3853512ee 0xd3438b864f108a 0x5e409c89531342 0xec449a806b1116)))))) (q (q (q (q (q (w 0x2514136810712ce 0x2540cc805902a2 0x15841ec86870126 0x166188886911a6) (w 0x16602c831312f1 0x24e5408a1b1889 0x2b1a04ac53315d9 0xc4c070415185a6)) (q (w 0x6de2968cce832b 0x9b607680e50fcd 0x212a15fc1ff1a5d 0x1bbc50b82330d7a) (w 0x15221a6c71b0e7e 0x1ca45e74351889e 0xe0e25a892686c3 0x15c21d6c3630c39))) (q (q (w 0x1a8465143b18c76 0x192c3e986c31716 0xe0a1dac5cd0312 0x6ac3ae8719108e) (w 0xb2c540887701b2 0x6ac3ac8bc287bb 0x2a3c1b0889088a3 0x283c338845110ee)) (q (w 0x1c741d8883910da 0xb841b382c70582 0xf7431088c30596 0x1a2c0ff83b50c42) (w 0x24ac2e68b8f125a 0xd86461830d11e2 0x24b21d8c621194d 0xccc0e68be314ce)))) (q (q (q (w 0x17c36183670cd2 0xed616383b10596 0x24b43ad81ff0dc5 0x31c40e68be30b26) (w 0x1b0c1b386690666 0xed40ed855d0596 0x5ca0e6c2c70762 0x179c44889270d3e)) (q (w 0x73441c43b1979e 0x2b5c1b341cd8762 0xccc011892d0763 0x278c5f186bd17da) (w 0x734389871113b2 0x7360ed867f0596 0x1a7c04c84631521 0x3fc37689271122))) (q (q (w 0x16543ae80f5020e 0x36419e84e90356 0x230c1b081cd10ee 0x130c18688f10596) (w 0xc640ca84bf137e 0x24d401f83828133 0x26625f8099039b 0x2641b0c68f1355)) (q (w 0x336a04cc4bf19b6 0x41c1c143b5897e 0x7fc345828d05fe 0x24b21eec92b0596) (w 0xc6446183dd019a 0x6ac07f813087bb 0x21dc448886d01b2 0x6640e181b9038e))))) (q (q (q (q (w 0x31ec0d541318596 0x118e07f82cb01b2 0x1eea248c5e70705 0x2e3c49681ff0d16) (w 0x20e42488711130e 0x6642318877037e 0x21b422844638596 0x6c40da88771072)) (q (w 0x4c449484631122 0x23c4165869307ba 0x26418c88c3061a 0x26a425f81cd0986) (w 0xfc43440998986 0x26604c81948263 0x26fa0e6c4bf0705 0x1a2c15f43838132))) (q (q (w 0x12cc4a042bf8596 0x12e44a743dd807e 0x118e19b8b7a88a3 0x24c41ee891508a1) (w 0x2c921eec38312ea 0x1a1c4ca82ff050e 0x1b344bb44518596 0x283c1984491807e)) (q (w 0x4040bc449784b2 0x5a419841798a2a 0x64421f818c82d3 0x10fe18280e08663) (w 0x24ea257c0d91081 0x140228ec6850d06 0x21b40554501858e 0x147e42b88c310a6)))) (q (q (q (w 0x32246698159061d 0x21dc080851f058a 0x7140e181c710ae 0x5ac49a86770332) (w 0x316a28fc4670d0a 0x321c163836701b6 0x264c45a849f1072 0x1c6c3d2832b14ee)) (q (w 0x214c52c8811100e 0x215c18481011186 0x154c25e80e10a1a 0x24bc496851f060a) (w 0x1a140b589350cee 0x13e423383fb124e 0x2944420451f9122 0x17b44fb866b1012))) (q (q (w 0x206c32486c316f2 0x186456b88c31256 0xc1407083091986 0x119c1f789270d0a) (w 0x164c12a430589f2 0x19dc461886d0156 0xc2442b816b126a 0xc1428f45238202)) (q (w 0x14a60dc8b84860b 0xc1627c8467060a 0x13e423385290a3d 0x96228fc3dd0972) (w 0x192435182170c0a 0x186456b86c31a06 0x12f4295846714ea 0xc1427c84670aa6))))))))) (q (q (q (q (q (q (q (q (w 0xc1628f83dd0972 0x71c42b85231121 0xc140cc81c50372 0x249c34283dd0a3e) (w 0x2d2c65141c58972 0x12e41ee81c50c2a 0x20b407141c58962 0x19ac26e832f0926)) (q (w 0x2a0454940e382fa 0x5f60d882b50e3a 0x8a2182c31110d1 0xfc49b4229807e) (w 0x13762028bc8865f 0x142461e84050039 0x15643078956803b 0x23ca28fc1f10b7e))) (q (q (w 0x2faa291c4b5007e 0x130c434456181b6 0x160e54486e68acb 0x23d22f5c4bb126d) (w 0x183e47f84bb0d9e 0x148e30785231205 0x30b2307c5f10ac5 0x288c5a6461d8dde)) (q (w 0x7e00f80e08c77 0x24d444f81a31611 0x1a7e36785648c9f 0x12d457d803f1189) (w 0x72c18685228d4b 0x9de13b86108a47 0x344a364c2d919d5 0x8b41a646e38a1e)))) (q (q (q (w 0x37a1a6c67f0596 0x1741ea841b089a 0xd343c987ad0fb2 0x165439680d301b6) (w 0xbd41b885b303b6 0x41c03582cb0d1a 0x7f406f405d8cfe 0xdc402e841b06fa)) (q (w 0x33c165859505ea 0x1a0439680db01a6 0x16cc1a687d90f5a 0x41c346806b03b6) (w 0x37e57e8af480bb 0x2d9417f8c8505d1 0x41c34687670eba 0x127a1a6c67f0596))) (q (q (w 0x162a1d1c1110746 0x106e50c82591756 0xbe22c5c4bb0ee5 0xbd41b882fd02a2) (w 0x1dbe3118b488e53 0x1dce01f84b7126d 0x1bbc1168b01176d 0xb2c17a83710ed2)) (q (w 0xcec62547c583b6 0xb9c401c2f506e2 0x20b636788689037 0x20c612783f316bd) (w 0x219241cc25305be 0x162c06688418d9e 0x212e261803f10d2 0x162c42585c51081))))) (q (q (q (q (w 0x2c1c261803f10d2 0x9be13785708b17 0x27f22b8ca6312ad 0x41c4b7484183a6) (w 0x222e00683769097 0x1e8600980110f41 0x15c62df85590ae1 0x2a7a453c62313e1)) (q (w 0x1b3c4a248b38732 0x260c12148d59282 0x38246dc5130736 0x3bc0704315862a) (w 0x237607f864e81df 0x1e82445c0111115 0x1a6c2e986b909aa 0x238601f81cc91bf))) (q (q (w 0x338443c81a90c75 0x13ec283806b126e 0xb2c18c8ce9118a 0xfc49c88e10a46) (w 0x162c094819505c2 0x8d4655821a89f7 0x86e21c862714e6 0x2c344ab83550c12)) (q (w 0xbd424784f30a06 0xb8401f8b150a46 0x86a247c4fb032a 0x654170852305ea) (w 0x2452387c68437 0xca412746098ab2 0x266448388df0c0e 0x16fc2ac8c5704b2)))) (q (q (q (w 0x120434e8b2e849f 0x33fc30383548c4f 0x93c12b82df0c4e 0x7c411a8c5f001e) (w 0xbd462b821b0c12 0x654170803f0a46 0x23841e385bf0ab2 0x123c27d899d162a)) (q (w 0x93e4ff84fa8437 0x3c16f83430d71 0xb8429182f50f8e 0x16fc2ac83c7032a) (w 0xca619488de84af 0xca450c8c690835 0x189c19689e904ae 0x122c12783550d3a))) (q (q (w 0x86c2b88957145e 0x15642df899d091e 0xfc29182f509f6 0x23841e3819505c2) (w 0x93e035863a8437 0xbfa10dc4b50435 0x27644c38b4d0256 0xb2c52587390e6e)) (q (w 0x325c5a6425780d6 0x13cc28187a08653 0xca2245cce90837 0xbfa247c0db00be) (w 0xb2c3b486ef1036 0x19c1c144fb8cfe 0xc9c35986cf00fe 0x1c36b871f0dea)))))) (q (q (q (q (q (w 0x3fc07c8103002e 0x4ec09a89eb02c6 0x1bbc38c86ed103e 0x6ac19e84e90eba) (w 0xb2c17a83710cfe 0x6a40ca80d90a46 0x1b3c49840078b16 0xc9e0358328802f)) (q (w 0xc9c37d80d31005 0xca616580ff0346 0x1c4c19489d91a2d 0x3fc0d1848f1612) (w 0x72c4a043298596 0x24dc10d89450d9e 0x20c22b8c4b50976 0x94c16f8a730872))) (q (q (w 0xb8410d80090a3e 0x16fc123800f032a 0x15642b88495097e 0x2dea16fc52305ea) (w 0x51a21cc1350eb2 0x242c23d80bf0306 0x1c8439681d9000a 0xdc43a2874915b2)) (q (w 0x7e45b287a505ea 0x41c346898705fe 0x325c0d540058596 0x1b3c1da414781b2) (w 0x189e0cd8438876b 0x1acc40182570df5 0x1b741cd87990992 0x196c33081fd0946)))) (q (q (q (w 0xdb4214856306fa 0x13ec3d687d9103e 0xc9c24781db01a6 0xb2c17a83710bde) (w 0x16e433f81070d1a 0x147c007883883fb 0x2c544ff86090f8e 0x251c2ac85bf04af)) (q (w 0x252c18c88c703fa 0xbd436783b50976 0x162c291819505c2 0x15c424a84bf0436) (w 0x6d405843b58c5a 0x1c6440e864f1582 0x1d943b3826f0db2 0x2454d82ff0a3e))) (q (q (w 0x91c0fb8051009a 0xb8417a822105be 0x41c34681950596 0x24d42c5862d0a46) (w 0x15642b88495097e 0xed45308b150b7e 0xc64469404d8436 0x13610d83b5009a)) (q (w 0xdf43c687d10acd 0x1b743cc8c790be2 0x261c3d28b010dc6 0x114c34682f506e2) (w 0x193a058c5ab11b6 0x345c14f83331632 0x1c4439b8757174a 0x165406988850162))))) (q (q (q (q (w 0x1ac193848f03b6 0x257c340831911a6 0x298449a8971009a 0x86c0ca82cb076a) (w 0x162c2b88107097e 0x72c4bb404d8a46 0x233a058c21b009a 0x91e02685c50b96)) (q (w 0x6ac33f86bd0009 0x2b643a2426f8596 0xbd41b886bd16f6 0x188c36342df8596) (w 0x226c02e8b930a72 0x12ec4a7805d8652 0x256c03581471102 0x17142df824712d2))) (q (q (w 0x148c08381950596 0x162c2b880b1009a 0x22044b4805c848f 0x65418c88cf000e) (w 0x2c42b8858b0a46 0x156412b4007809a 0xb8417a800712b6 0x13424a84bf0436)) (q (w 0xc642918195048e 0x1e12380cd0ae2 0x13400381cb14bd 0x1ae2003c04d0706) (w 0xd2c070404d99ca 0x2c624a8ae880bb 0x127c444850d02e5 0x28c50640cd92fe)))) (q (q (q (w 0x188414e86c3013e 0x2cd41a78a811592 0x41c16582ff03ee 0x2ddc4178195058e) (w 0x3343d687690e36 0x1c46583a10d12 0x2314083862d0132 0xd3446940a3918e)) (q (w 0x1c642868515120e 0x38406c89bb094a 0x28c43781a90626 0x232c1d088cd118e) (w 0x41c3168099000e 0x22f204cc4bb118a 0x2c44e48099061a 0x26435288ce8133))) (q (q (w 0x13204cc4bb118e 0x234c34d831b025a 0x234436886cd119e 0x1b3459f404d8132) (w 0x264468804d118a 0x6fc1638b32809b 0x2c668784c48147 0x33da066c71d1631)) (q (w 0x36c09b41cb8a72 0xd2c18e406180c2 0x1b2c59f421b86ce 0x1a1c5f44247918a) (w 0x2344258824684af 0x91e02688c70132 0xc4e34281010891 0x232c2a983a10ccd))))))) (q (q (q (q (q (q (w 0x14ac5b582830f5e 0x1e4418988891932 0x91c4678691101e 0x231459f86770d0a) (w 0x26446888c70962 0x26dc4268a2d105e 0x14d44644313809a 0x1ebc5d7431d90a6)) (q (w 0xa40168b4b0d86 0x2ec05b804500f6 0x2d9c5fb85bd0ec2 0x11c401f89b70c32) (w 0x230c18982c7038e 0x231412388cf063a 0x234402688c70962 0x143446b402d8132))) (q (q (w 0x1ebc60385531112 0xb446583a11696 0x201c23881c70f4a 0x19dc18e86910626) (w 0x23144268685167e 0x26446884b1136e 0x91c467804d118e 0x3fc224402d9186)) (q (w 0x17fc32640998d0e 0x231c25c802c848f 0x14dc564402d809a 0xb6616c80e0809b) (w 0x382188c31101c1 0xd240704307860e 0xbce17980e08627 0x382079c2e101e5)))) (q (q (q (w 0x39c07040eb81d6 0xbc617880e081cf 0x382078c0f101c1 0xb841ad42d585aa) (w 0xb5e16b80e0863b 0x3820f3c1e701c1 0x7bc07041eb83d6 0x7c617081f083df)) (q (w 0xcb20fac2e103e9 0xd14070432d85c2 0xd261708ac4868b 0x3821a5c41901c1) (w 0x1d4c070434d9372 0xed6170879c86b7 0x209a1c6c38d01c1 0xb8406e441985c2))) (q (q (w 0x10a61708c9a81bb 0x382247c2e11471 0xb8464e44a3972a 0xb86170842489f7) (w 0x382182c30501c1 0x1b2407040a18142 0x98613080e0884b 0xbca02cc05901c1)) (q (w 0x19c5e140e183a6 0x324420d89988a3f 0x14d636789368a47 0x324454b88df0d89) (w 0x309c54b45678d36 0x2aec49b45718b9a 0x156c30385228b17 0x63419680cb0cea))))) (q (q (q (q (w 0x2b0c1a1831b0536 0xd542e9836506a6 0x3d46488a3d1a7a 0xc343dd82ff1126) (w 0x7fc34581950596 0x24ec18c88c50602 0x15fa065c69b000e 0x250430986510b42)) (q (w 0xccc18d8a3d05d2 0x24e4588856719ba 0x1d9414689d90fbe 0xb2c09480cb0ec6) (w 0xc040ff868b032a 0x1c49d8319118a 0x100425f89268197 0xc64462875b0db2))) (q (q (w 0x63618080071276 0x162a146c06b0399 0x1e3c1fd83850976 0xd540e686d70eee) (w 0xa9c41d81b50396 0x1d6c36c828d0462 0x224c69e80f50b42 0x76c0ec89090f76)) (q (w 0xbfc07c8103031a 0x1a2c1658757130e 0x24ec18c88c503fe 0x40e0ca8301000e) (w 0xa7c326840d0aed 0x1ac1aa82310bfa 0xe0c2e68b6b0b4e 0x2ca469e81031282)))) (q (q (q (w 0x1eec449818d03a6 0x1d5c3ad89870db2 0x7fc34581950596 0x24ec18c88c50602) (w 0x1f4c1aa4103800e 0xcfc69e8b6b0c42 0x6ac43c81b106ce 0xb2c06589450206)) (q (w 0x63614f8301032a 0xccc35985430bd5 0x17b42bf865b06ce 0x110c325864d0c26) (w 0x169c33f81ff0d16 0x24ec18c88c50706 0x6ac43c81b1000e 0xb2c06589450206))) (q (q (w 0x25042e68301032a 0x1d943ef87631032 0xc040c6884a8397 0x2b20c6c9410b9a) (w 0x24dc41d828908aa 0x4ac25d84a71456 0xb9c175833301b6 0x19fc484893d17da)) (q (w 0x251416581030d7a 0x3e442589410196 0x1cdc4c3873d0dfe 0xe0c2d3806b0462) (w 0x231418081ff0d16 0x654003893b0632 0x17f4683857681f3 0x74c69e8b6b06aa)))))) (q (q (q (q (q (w 0xc04425818d01f2 0x1cda07cc9410b9a 0x2ca452a8bed1a36 0x1af433f81ff1272) (w 0x329a095c8c50596 0x2ddc0cc8a7d04fa 0x24f425d89370272 0xa7c0d588790d7a)) (q (w 0x1ac3b286d90462 0xbfc3b387190b4e 0x3e40ff868b0596 0x32c4a281030256) (w 0x654003893b0602 0x63618c88c50706 0x72c36d83a5044d 0x68c15588930e9e))) (q (q (w 0x4dc09c8b7701a6 0x12ec0c689370492 0x100411881d9053e 0x1d9c36c878f0e32) (w 0x4ac07c82ff0eca 0x24241c185a700d6 0x1c49d81ff0d16 0xc0416581030d7a)) (q (w 0xc6446280cb128a 0x12ec29a40f9832a 0x32e07c80cb128a 0x19d207cc0db1989) (w 0x2152081c6a305ae 0x34b2095c4d5081e 0x14b4360418d84c6 0x30fc65d41cb8d42)))) (q (q (q (w 0x4d20e6c80713c6 0x173c2b7423193b6 0x2bfa124c3890bfa 0x26c38440cb8196) (w 0xa2c147834684c7 0x137461e42898d0e 0x165c33c85631396 0x32c4a1428b8aae)) (q (w 0xfc4a140cb8136 0x21cc19e8902851b 0xc2c5bd89008557 0x33542fd8cfe85af) (w 0x32541e243018a16 0x11741d9433f87de 0x120c44583b506ee 0x240a1a3c5cf0716))) (q (q (w 0x1b3443443558d9a 0x28fc42588f28713 0x332c33b80c28767 0x254c43d883d118e) (w 0x16636680588187 0x1940bc8d3d113d 0x21a4618884507b2 0x147404d802d0d9a)) (q (w 0x6b4366884482f3 0x12cc26081790712 0x8a4237846508ba 0x5e61eb8c150966) (w 0x21a21ecc3d71829 0x13cc18044dd9a6e 0x6b441d43018a0e 0x148e26e803f10b2))))) (q (q (q (q (w 0x318c29ac57b0e21 0x1dc444f80cf04ae 0x143426a8531020e 0xc2433d8ac91206) (w 0x21a46188967061e 0x1174232809b007e 0xf641c58179186e 0x12cc23786cd0a46)) (q (w 0x120444541798982 0x13d443d43d98906 0x216c06780d90ee2 0x15ec47a45238982) (w 0x4d45cd87110612 0x316444a81a10202 0xc3c2918ac90a1a 0xe2c61b8c151292))) (q (q (w 0x1bcc260885b07ae 0x24dc342846f107a 0x12cc19789530cee 0x119422e83d902f2) (w 0x68444a45438972 0x30c03e814f0acf 0x231c03289530cee 0x28ca061cccb107a)) (q (w 0x13d447a887b020e 0x33c2918771087e 0x2964408871b0186 0x1bcc1eb8c151292) (w 0x254c33b89370d0a 0x231c03284b3065e 0x5e442d846f107a 0x12e4232845d07b2)))) (q (q (q (w 0x10e20bcc5430982 0xc2447a43d7820e 0x22522a1c30f07ae 0x69c0cd883d00f2) (w 0x216c19e85430332 0x21c425989370982 0xe2c2e782c5061e 0x14d412b40798972)) (q (w 0x137c0cc8c630a1a 0x22541d9836711ea 0x53c5408a3b02aa 0x148c03c887b09ea) (w 0x25243108259061e 0x1a8416288710c96 0x130442d81790b9e 0xcbc4a98677126e))) (q (q (w 0xe2c61b84b90966 0x173c16283aa80f3 0x187c0c483aa82ab 0x284a2a1c5cf0a6b) (w 0x17f45c3458b858a 0x173c03c81550de6 0x79a03cc4b902f2 0x27bc12484ff068e)) (q (w 0x173c03c866f0902 0x222c62783da80f3 0x120c24082e10492 0x173c1c5866b0cde) (w 0x2b220aac07902f2 0xac1ed82e1886e 0x173c1c585ff03e2 0xf6a2d5c07902f2)))))))) (q (q (q (q (q (q (w 0x173c1c5802b184a 0x7c4160864c8b7f 0x5e42e785ab0b7e 0x187440845ab80f2) (w 0x25242828a5910f6 0x5e41c58c95091e 0x12cc19789530cee 0x12e442d8079118e)) (q (w 0xb0412345bf8982 0x13d43b880ed03e2 0x20443778c2d10f6 0x5e42e7894914b2) (w 0x216c03c88c70cee 0xcbc4a981550982 0x74c2df86f30966 0x7c2123c5ab0972))) (q (q (w 0x1bcc1238b7309ae 0x1e40e985ab0b7e 0x2b22123c1550972 0x13c62844d78a1a) (w 0x15c16380b907b6 0x4045cd81370332 0x254c33b89370d0a 0x34f444a45ab865e)) (q (w 0x24dc34280c30b56 0x2964408871b1996 0x254c33b88c71292 0x5540bc8523065e) (w 0x173c1c589ef0cd2 0x216c03c824719f6 0x30e25c84b30982 0xf6c02480470605)))) (q (q (q (w 0x30c1d786f28093 0x91c63589ef0cd2 0x1bca061c4b90b9e 0x55633486a10492) (w 0x10fa029c0530191 0x2b7c5e840c98186 0x29640ff88070c66 0x41c46389491996)) (q (w 0xdd416c8674848f 0x15a460a838d07b2 0x5541238559192a 0x173c06488f50a86) (w 0x19dc49b84c110b6 0x12e4259832f12a6 0x15da03cc0c300f2 0x259a061c5ff03d6))) (q (q (w 0x16419288690576 0x130401f802d0d9a 0xc0202cc0790b9e 0x306c4d88645087a) (w 0x173c1c585fb0fd6 0x16404d40c98972 0x12cc04d40598966 0xb6630f8a9c848f)) (q (w 0x2292180c84b13e5 0x125c18780cf0666 0x135426d81a314f2 0x1b0c36288690c42) (w 0xc04338803f0d9a 0x1e402c8c371a7a 0xb6466a838b0cd2 0x1304259824718d6))))) (q (q (q (q (w 0xc04366889e8603 0x31ac16c8cd51a7a 0xb6603c8247007e 0x173c16c856b170d) (w 0xd1a16cc05902f2 0x135456443018902 0x1a442a0857a864b 0x276438c8809026a)) (q (w 0x33c4e587570eba 0x259c61883250ee2 0x1b3416288710756 0x1a1c03c8179020e) (w 0x91c01f838b186e 0x79c180867b03a6 0x16427f85cf13de 0xfc1c482d90492))) (q (q (w 0x16603c84c1048e 0xeac36683251861 0x30dc03c85cf0b16 0x2e1a16cc2c50716) (w 0x5e42e782d90bf6 0x1b0c30f8cd485b3 0x15dc2ff8669064a 0x173c1c58c6b13de)) (q (w 0xc94170800c868f 0x2401583db067e 0x12cc2e7838b03e2 0xb6616c834702f2) (w 0x17fc170c26b0c99 0xd1c0bc85cf05b2 0x23cc01f835485b3 0xb6616c843e867f)))) (q (q (q (w 0xb640bc80c906a9 0xcfa16cc07900b2 0x16602c80790966 0x30c203cc6cd00f1) (w 0x32403c8b6b1a7a 0x55c4e6407982f2 0x326350853109be 0x123c55a80c11579)) (q (w 0xe2c03c824918d6 0x1e602c82d902f2 0x6be55c861f035d 0x31ac4f783db001a) (w 0x2401a802919f6 0x173c1c580c900f2 0x123416c81790966 0x17fc170857680f3))) (q (q (w 0x3260bc85cf0716 0x14c024407980f2 0xa7402783da8093 0x1884158820d00e6) (w 0xb6c4f7825903e2 0x173c1c580490ce2 0xa7602c80c902f2 0x8d41ed80c50605)) (q (w 0x173c1c581f10472 0x49402c80c902f2 0x13042598079053a 0x6be0d783c4818b) (w 0xf6c11b83e50439 0x19a43388303035e 0xa7409280c513de 0x12cc2e784c10716)))))) (q (q (q (q (w 0x1e602c807902f2 0xa44f781af07b5 0xe2c03c8009006a 0x1e60bc84b30b9e) (w 0x32403c85590b05 0x1e624680590b9e 0xac1ed8ab90e29 0xf641808a6f0012)) (q (w 0x1dc44f782490cd6 0x173c1c5807914f2 0x10fc16c81790966 0xe2c024405980b2) (w 0x1e62e789ef0ce2 0x179c38884d717a1 0x2e40df8278818b 0x1c41ed804f016a))) (q (q (w 0x7fc0628843058e 0xf1c4d5830f11a2 0x12cc4a184b912a2 0x173c1c585770186) (w 0x24040048cfb12ca 0x1c603c8059097e 0x17453c83250a15 0x210a03cc42501ce)) (q (w 0x192c062829b004e 0x23641b2836303fe 0x3c418782f311a2 0x10fc48080791242) (w 0x25441e389ab00e2 0xe2c35380c30972 0x250c67d896518d6 0x19c425f84b300b2)))) (q (q (q (w 0x2a72013c5cf13de 0x27bc01385770c72 0x135a013c38b0b9e 0x1c61c585cf0186) (w 0xf1402782790169 0xf6c122864d0756 0x4e44218057058e 0x1e64a181070bce)) (q (w 0x7dc0ff8ba112c9 0x6a403c871117a2 0x1e64a185cf02be 0xe645e88c15154d) (w 0x19450b86570e22 0x41c59a8843035a 0x1c403c888300ba 0x79c46889ab03de))) (q (q (w 0xe2c21f8901004e 0x12e44a884b31286 0x1e61e384bf00b2 0x6b422180710a91) (w 0x210c50b871b0f9a 0x79c468807908de 0x10fc4808107004e 0x12fc4a884b31286)) (w 0xf1c02c89ab0972 0x4f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,4605261792128860688716603029852557289625714713),(3,2040039),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,1080973870121099336),(14,59157217612756891678654317486921777161),(15,8412152194057900466201),(17,886396201694690895436865437737),(19,8892362078351979675700),(22,1376296),(27,9335137996365947961512),(29,10846928735012546469897),(31,2072663),(36,70125372288514444829802631),(38,132505580961951),(41,109413689344135),(44,132506520723577),(46,12684861492),(48,10330505473188882989061),(54,178283314408939000453610389508),(59,3088743),(60,8892362082205370916916),(62,299617157098853675141968330760),(63,1207024624592855044),(65,8707854109071897665669),(69,68009641239055924328562821),(70,66498484023084433015996549),(73,544750744934218374433322664072),(74,1117015317564457080),(75,120960709066900),(76,299616552193082411114689667089),(77,14362288214),(80,95118494408756),(81,8892267504960976068744),(82,113260906021007),(85,299617157098853675141968347144),(87,36574064795469738422902806),(88,614085967448978313798688637076),(89,103374594950229797806350343),(95,124824616366432827151122451),(101,1753174),(102,1085470876772851869),(106,3800421132487614603289),(107,14942159953224739758086),(110,5756068781163868618805),(111,3813588059840100953665745122611838131057639428),(112,846774596413063205),(113,41709335863394957172004026708449722508),(115,10000425012),(117,86321663090740),(119,10537312308),(121,5756068780064155664437),(123,14647012049144898576388),(124,93091567993669817861349381),(129,124258908332084),(132,983027758704023976658424029188),(134,1012719580152844817852717539348),(137,3984960646211910934569),(140,1116994974048518160),(141,9150553435095270719608),(142,1040432131183206535),(149,9150589484786903531640),(150,139104395911375),(152,83571205922840),(158,299612925046751744395705753631),(162,1607802660835196936),(163,37780887443024900887068680),(164,1085494517279801510),(165,13208413748962578186278),(167,14698143901),(168,262463237633895815541051154436),(169,139104395952301),(170,75868987542908982512918624),(172,36573843357952170841579545),(176,5030552625516973389041000359534712),(180,75564800543957035869511829),(181,16980385975),(183,732891939054826197901163962393),(185,132506050617501),(190,8892321532763476041876),(196,16175186097),(197,99135754586070623149301765),(198,107598678058756990325628973),(199,2271899778577775274351287710793772),(202,2039860),(207,711654512695975969),(210,8523413684433733386406),(213,11363757328498918924313),(219,1794263),(226,1013410529593393224),(229,15973703895),(230,113949449321478517550407721),(231,548888),(232,138554573168781),(238,132506655170743),(241,419247151880939454853230208444748456411142),(243,125905424130100),(245,125905692565556),(247,125905155432500),(248,774711505958502453),(250,1026913085091250229),(253,32702415028987521927355516847590023453765615820804),(254,20771479608898340068388040859938267161),(256,108203325431501441642864647),(259,10846928735012546469894),(260,1265563178176503830),(261,10847144912193109417990),(269,74960116223675743241216152),(273,139104395829405),(275,99135754491495030974652441),(276,16980295801),(278,1072091741169988442425332670500),(280,287220224957082512602662354964),(289,99135754568063921825587208),(290,1085495069048963248),(291,13489872982),(292,1085493419445952713),(293,139103053652156),(294,70126220951341722898841734),(295,250085952787434856848778534932),(298,132506722295991),(299,299616552193001333677013278740),(300,12483674284),(304,1134989028707237940),(305,14362550358),(306,107598678058756990325727277),(307,2150190453584401461496005454520324),(308,126457260597399),(310,131951932645510),(311,562197647966791730944219014152751562432537),(312,567044850418962585529831628948),(315,1135037413527748797),(319,16980090932),(320,108210298305266000844955695),(321,16175128798),(324,4464612022574645682223),(325,484613268227680699450930671332025167978502),(326,139104865665144),(328,103365838430368),(329,515045321926098099812703469702),(336,14610298719827592028177),(337,9335137994714801275044),(341,9297978754047796494389),(343,9261193367140814684303),(347,72845455265533977341075592),(349,36573806464465124410597401),(351,31133566345106709893292054),(362,12282388532),(363,762646023245877058829961043988),(367,3457034754419874204058988976873740450589384729),(370,1387141674136010772),(374,1139543212245614780),(375,1080990367828746281),(376,12684795956),(377,846774597487591476),(379,1022571721747150195295640870967),(380,1396149973036613654),(381,13208413752811003355174),(384,72846230190938851801858101),(386,138546787024920),(387,16711606324),(391,1384500),(392,1253428),(393,12684992564),(394,16711491636),(397,16980517053),(398,9298010295745312423989),(400,11437512783995016241174),(401,8560320695475333529748),(402,132505984000172),(403,250085952787434856848308748308),(404,20771337619650504671431755893536186393),(405,10330361345906179227665),(406,100067571884085),(407,139103255052384),(408,932333094467485846),(410,51177732271744540592822693277680771078),(412,1022569908321486752808014635049),(418,139100905914420),(419,1085493419110375588),(420,1135011021691519029),(421,564567156582745544206926979124),(422,16980344884),(424,106389051217826614702506001),(427,99136086636478846428848196),(428,1842008532686258180),(429,103912170749980),(432,16710696984),(436,80273342496835),(437,1080990367828877417),(438,484618917385840316845448570179328858570756),(439,8052809885368284702762095335383058),(440,1491011),(441,108311694327940),(442,109411205955716),(443,116008275722372),(444,124804368744580),(448,8783169758512061568340150718996521),(449,16711024712),(450,1459221259950268420),(458,1031445275376517253),(459,1026932878649892996),(465,12617996332615961337863),(468,3837386685925652897799),(469,1085495067438293168),(470,76171219011327288455700637),(472,132506654834848),(473,963870386418819095),(474,70126147096801535897665589),(476,1085494519158989007),(477,1040455772629557383),(479,963883583378350214),(480,1035941177416278150),(481,1540282755446136851),(484,126034501659974902866935813),(485,5679631829143646060664992987029524),(488,812186592599971412728172576772),(491,309511306171778702873188311060),(492,14161658060),(494,16107044936),(495,1044962122311327951),(496,122060220711062),(497,933438225492907840121103376425),(498,16779190447),(499,1135029716073283614),(500,1459210814321369092),(501,1693419987123232809),(502,15053020595190753755202),(504,112709740839044),(506,113809252466820),(507,120406322233476),(508,881506399244266231986032812052),(511,13208364209366676987945),(512,89464311009554755215458329),(513,18740379517029239962648584),(516,37480832969660160073408558),(522,7564052382712138514580),(524,619038332069011620116506787893),(525,139104328851662),(528,15975065032461302022161),(531,108203214755541699263078479),(532,851272699623800885),(534,8855464099249048592480),(536,76171218997757654090457127),(538,7637744768020833730696),(540,309503145738019844644566908948),(541,126457260597391),(543,1499188),(544,131402243891334),(548,2454463750953809491413888158318609),(549,126035128849273411609174061),(552,3456780220052196516919280683034774613589639172),(557,2271892347914856037619194541916176),(561,11363757331797789548564),(566,36574286079820937403113480),(574,138555176222792),(578,120410953269398),(579,1396163717401862163),(580,123705729663118),(581,139104328933582),(584,1080930438539386967),(591,1540282755446259734),(593,8449626711987856973876),(594,28412966809682178847457300),(595,132503768916113),(597,93091900341310668878880793),(599,1032474637598514404287347662873),(614,170159794741748499914795756004939950899208),(615,113945095885364726375833625),(616,16980435133),(617,126035128804232467466305562),(622,9297843639466133823521),(631,1261025489527685125),(632,1013431976647590045),(635,1139531116677685405),(637,702645114753835061),(640,8892344067803103477896),(644,544994935452770340),(651,138552894521416),(654,126458199482487),(655,10330505473189151449105),(660,123709823778975),(663,84931208287543697500405808),(666,132506722099401),(674,1135044559480258590),(685,15436906723),(687,1035950523533221990),(688,2150158270771006118239077379776518),(690,138555176222744),(691,8264852966541776592913),(692,132506655170695),(696,9335174030110769053884),(701,124825465155388385798840342),(707,4848070368971887026478075889385639),(708,72846340961487377543512196),(709,1085493418036633769),(714,250093206342352544623625445398),(724,113945058951344181303648287),(745,16980222140),(748,12617964804669589348377),(749,9150634525732254580777),(752,59485224696296771090072243376925253698),(753,9298244507667832733726),(754,132506654974153),(755,84628386433217748785111057),(756,9150485859658302169097),(763,13429734148748914294828),(764,9150670547930928717944),(774,9335178533160573698252),(775,881448370989392170525762625572),(776,1135037413527748780),(778,1843419),(779,1648379043718479918),(781,287234733911821991750637297705),(787,2535449769885858562826891715330068),(788,812122821762865142198591365145),(789,1080995317645164718),(791,299616552193177004301131112470),(793,36574064795469738422878230),(795,2941239),(799,1085498915863101600),(807,5679698671254388260722213331869718),(811,28412966809682178847457288),(844,15237433991081509568534),(847,1135044002879119384),(859,139105000063149),(861,124825649627337670324174870),(862,11363757328498919055401),(874,31435871731111196889522201),(875,1751936540138848260),(876,3481897),(877,1769950938648330244),(878,1787965337157812228),(879,42041297754332823351920070234126581768),(880,1751958533056086060),(882,1823994134176776196),(883,1017928976788996268),(884,3514711),(885,255046176679795866753950859272),(886,3514653),(887,3547445),(888,15237542059880044871702),(889,1008926177124515936),(892,8486529217774857560160),(893,250085952787394322802864758806),(894,3481873),(895,3514641),(896,257506036793998641153001570312),(897,1769972931565568044),(898,108211478896886720403791879),(899,99136381680793537099407385),(900,117658012811350),(901,18135842811238431282331656),(902,99135754568056224505602065),(903,10330424401798990340103),(908,3514649),(909,3547417),(910,16174760113),(913,3416349),(914,262470492037476332793191841836),(915,3547421),(916,6287839163020111044943508718927876),(917,8265145769249180598430),(919,10920940888539839766533),(921,3252519),(922,68623504908040331697814292930874253321),(925,2433305),(927,3547433),(928,262472305979671133941301526556),(929,812186592599971416576866459718),(930,1783483730447679532),(931,14942340130748496445506),(932,1819512527466643500),(933,1842030525603495980),(936,1121476580557750344),(938,999917328870326343),(943,115154169283443240294711316),(944,138554371768461),(948,3547447),(949,1765445692438200350),(950,15348127970173423058976),(951,15503990991),(952,1031445275041407124),(953,139103254552672),(954,137455128600798),(956,139103254085660),(957,3252549),(958,3285317),(959,465552803321283097726092635656624212795417),(961,89464348029139843910148101),(962,108202698242201285109932073),(963,136904230830134),(967,3481929),(968,3514697),(970,126035018231867610875183154),(971,257506036793989630105254789128),(972,14610298737421724516418),(973,257506036793989633953746812936),(975,100615985537171),(976,131956026753228),(978,3383639),(981,28412966863738020437475350),(987,1026900988382969956),(988,12618036865013211799574),(989,93696104699460626340372505),(990,1135039059707306038),(991,900800198816596040),(992,1085495069048881318),(994,71946858858666526644473327847519625245),(996,3514721),(997,1134987379439861884),(1000,3416421),(1001,1085498367650930864),(1002,3481957),(1003,2941209),(1005,18135842811238431550808072),(1006,1139534964633067703),(1011,131951194325124),(1012,66498484090639526938181777),(1013,16980517069),(1015,963850593599782998),(1018,819735405523927094),(1019,1035908187637710950),(1021,684627416702812184),(1022,1116992774421545013),(1023,124826092412252981700476978),(1024,1008886589873487968),(1026,657604719426961424),(1029,89464347903039054343880729),(1030,74960817064825511073480744),(1033,13134545706772720951337),(1034,126037785180420023637155881),(1036,3416445),(1038,89464679944432381115809817),(1040,1067419639053328420),(1041,1085494517682479280),(1045,8892344075503711551645),(1046,1134990676565172248),(1050,93696104915636158239940630),(1051,419247152002633912475140212974033521770502),(1056,11363937507119301320757),(1059,84628386433217747979804692),(1060,711652309847171095),(1063,1085491220020060320),(1066,1117012568181407864),(1073,981897982155882520),(1077,232759023736076107084845989908),(1078,900803498021822473),(1080,132506654998697),(1082,8892402627798036652237),(1086,10330415394599735599109),(1091,4464575992129231691817),(1095,711649014467035166),(1099,51177326549277879107529656045695811590),(1104,36574359943351278141587476),(1105,12618036865012607426579),(1107,139103724822735),(1108,136354877857879),(1109,108202919607636519910301769),(1110,13208364209366677250121),(1111,84628017435285879810891796),(1112,16980590749),(1113,130857387212871),(1114,12618104422856248205331),(1115,9298194951023394496617),(1116,4464575966839457521686),(1117,231979223474086451147102306175359783477467349650677764),(1119,7424248316578778289887558092046406),(1120,299612018352387025176547868694),(1130,1135039061854789718),(1131,12617996332615759814681),(1132,12685000756),(1134,46528091514915948631836379312331939865),(1142,3813588059840100953665745196412329075820191748),(1143,1085497268071956649),(1150,72845455265533977341075596),(1155,2072798),(1159,1080989268317249641),(1161,257515709381291294091886379016),(1162,138554572218465),(1163,138553766912117),(1165,14647106643980540108804),(1166,113945095885364726577160217),(1168,1116972980930379896),(1183,53198639737299335484866695),(1190,83571205636120),(1196,1135043461646319713),(1205,10330415389101976133654),(1209,886400735277397600364078424137),(1213,12618036868861838114889),(1215,12618009843414641926169),(1216,2109586025132282222282367259844616),(1218,933442456770242035414397665302),(1219,3383607),(1220,2547993),(1221,292172589650934328110566522900),(1223,544759509646406076895413289100),(1224,2393557092255444932944096265420817),(1225,1540282755446104086),(1226,11437512784544503603222),(1227,11437373172956055117855),(1228,16980476124),(1229,968374537145335943),(1233,108203214782563847118823494),(1235,257522661221262924919569956886),(1237,8053653528),(1238,16980345020),(1239,1116981226327769118),(1241,881451091183166767883663024196),(1242,10268639272),(1245,84628017354219986402648089),(1246,16778977439),(1248,16779190503),(1249,16980517095),(1250,107599010100150317097787465),(1251,16980476092),(1253,11363739315200122454036),(1255,31435871731111196889497625),(1257,3088693),(1258,15973753051),(1259,124830814715678308998627350),(1260,3416373),(1262,15089733919008555704326),(1265,3383655),(1267,255046176163273525740431646761),(1269,703187724824897537175839735820),(1270,1337602078234935316),(1271,1044961022799585444),(1276,9150233644883486449693),(1277,76171182117838041390874820),(1278,11363716799950899028004),(1280,9335097462319832735945),(1281,99135754595081671299113028),(1282,132506655138011),(1283,11812470845),(1284,136353804632183),(1285,76171219038349435975893196),(1287,16845750444),(1288,28412966809694825110355993),(1289,1085493418036633776),(1293,8117364616987958976652),(1294,1080987064260829280),(1295,99135717629532080812924953),(1296,1130530513351966886),(1298,2924873),(1299,1139533865658450016),(1300,1031445274437066899),(1301,3456759802610970293228846808983953707041439748),(1304,1765472634030112814),(1306,6937173413731375961323562964074583),(1310,2072814),(1311,819741999438700567),(1313,11437512780696078565398),(1314,812155164439587352626661474312),(1316,8855337975369738035254),(1318,7674638256168252850185),(1320,120960373522453),(1321,762637562868388334203147034674),(1322,89464237222577360865640473),(1323,137454121574547),(1324,1693419988130258985),(1325,1022608598670675382811293573145),(1326,124258908332187),(1330,124825428261900788135673878),(1332,120960373129285),(1333,1117024657372807265),(1334,99136086640974748803276808),(1335,1085494518957596873),(1336,1044961022799651021),(1339,12618104421206980812825),(1340,124809335308436),(1342,33853833920188962826453008),(1343,981897982156128310),(1344,12685000861),(1345,16779059359),(1346,1031448572636569773),(1347,10330505459994743455761),(1349,108203214755541699262930991),(1350,8855337961076086874140),(1351,9224218816401005338781),(1352,72846267133972642369028230),(1354,1035937873579024425),(1356,8855401035659521876039),(1357,1044962122310688903),(1358,1949923),(1359,130857387475110),(1360,12101951378660031799304),(1364,8449626707039517778080),(1366,124825391327875843876003871),(1367,886400735498763035596462563366),(1368,122608969900183),(1369,2048111),(1371,66497856797758229383905413),(1372,1035950524204638342),(1375,123705259655192),(1377,16980091054),(1380,16175055020),(1381,1080973869852729385),(1382,9297978755151536250903),(1383,1130533264211607716),(1386,12483698833),(1387,16175128753),(1389,419247152002633912475140212972383449063430),(1392,2804229396311583113222),(1393,299617157098853683939135242248),(1394,1117018059497611305),(1395,16980304031),(1397,9150296695277598482455),(1399,1139547059596656760),(1401,980480550969046753614878007362),(1402,3813588059840100953665745196412329075820142596),(1403,8053768216),(1408,11437373169107428777991),(1410,1062977070912282820),(1412,10330505466592283009046),(1413,93696104730988573517668377),(1415,12618036868861838041110),(1416,2072733),(1417,1135043453593198689),(1419,136905304703000),(1420,103365905473693),(1423,15200585535083281694728),(1424,252559716987521837668862312452),(1425,299617156655902133792211673110),(1427,13429788193594314162225),(1429,544759510679549850211432243333),(1430,1837510434241421316),(1432,12618036868861837647879),(1434,132503768899729),(1435,16175055023),(1436,10330316308810393894920),(1437,80273342496881),(1438,886468435344661454830715985993),(1440,8892344075504718184593),(1441,107598678076772488547999780),(1442,1044962122311262409),(1443,108203214755541699464142895),(1445,16175079631),(1446,11363649242107862130708),(1447,10330568511489306730504),(1448,8744747577974843482260),(1450,119687567288493311217205314),(1451,139104396026044),(1452,1013431975908999325),(1453,84931097580054907558871062),(1454,139104060407965),(1456,89464680084040120937947153),(1457,124807187751066),(1458,11437373172956055117849),(1460,15973752991),(1461,16174932127),(1462,123707676033183),(1463,71939646596776410226475208),(1464,1013431976714698909),(1465,1085494519158874285),(1467,10330613570575056158737),(1468,1693419988264484917),(1469,11363757332347545362452),(1470,113646406426018295895629848),(1471,16175055055),(1472,16980344989),(1476,1013430877135978650),(1477,1712335),(1478,72845344589573134576918664),(1480,1033125767164584837124),(1483,131957436235919),(1484,12027736547755672788998),(1485,299617157098853675141968347156),(1486,963883583378350217),(1487,31133418915280303409061913),(1489,107599010140683813456879657),(1490,89464237222577361335427080),(1491,120960977109061),(1492,1071984270166999175),(1494,909407),(1495,138003474841748),(1497,10330613552982870097937),(1498,10330316306611169271816),(1501,299612623073582792313586130969),(1502,89464975227449398050234376),(1503,2072671),(1504,76171219011327288455594156),(1505,10330415388002196004872),(1506,1693419987324559413),(1507,12617908257),(1509,108211478896886720404004943),(1510,136347764326487),(1512,15237433991081509568537),(1513,99139185693982980500168729),(1514,139104328925358),(1517,89464347903039054343864345),(1519,1035941177416278183),(1520,15237474523479968129046),(1521,11363649245956354228265),(1526,11363757363134139375652),(1527,1837523628649390084),(1528,14499438108649850052614),(1529,257506036793989633953746829320),(1530,2352974933726346100123832875687944),(1532,9187564042126802657476),(1533,71939609680768615469858967),(1535,31133049917338539434254358),(1536,8296352310013454361379438493581316),(1537,6567788573550717616156),(1538,292184981804677181808480296967),(1540,49187399129987718660791845226631184389),(1542,88521222914078),(1543,121509860581509),(1544,14905446623357811671084),(1545,402911604467305548626650698080924291088388),(1546,132506655170758),(1547,2454463750953809491419386186244116),(1548,8301881606666467917848),(1552,11363433064927097757716),(1553,886400735498763035595321565225),(1558,11363757328497979400217),(1559,71334740861516989099909265),(1560,1135026966690889852),(1561,1035947774888738918),(1562,88517128732700),(1564,8744301683124866555945),(1565,689131016330182742),(1566,107598678058758090038738980),(1568,999893686014959766),(1569,596755109204251885999418310672),(1571,9335137994716076343465),(1572,10330568523584068886553),(1574,123709756571796),(1576,1126026365042745478),(1577,35062058741003645136085011),(1578,89464975092337560468619289),(1580,122609238007904),(1582,132503769137312),(1584,9150598490336890331256),(1586,1117015316825890936),(1587,623994323909329222978881552548),(1590,1117016417612955768),(1591,76171219011325635698483372),(1592,8892375603998564417693),(1593,2048095),(1595,6287839163020074151458660036100118),(1598,138004750196908),(1599,9150233644879191466009),(1600,8892393620597171101872),(1601,126456051982423),(1603,262474421489161483201370275844),(1606,1121528814003601508),(1607,9187527987483609169974),(1608,2072783),(1611,1391626030229389320),(1615,10367601624420723245078),(1616,8412724196295184293984),(1617,981897982156275784),(1618,8892371100950639263949),(1619,96768701497501),(1620,1085495618804056136),(1623,10330568516987066195975),(1624,132505580855453),(1627,1004404982089474194),(1628,13872496543860580065321),(1629,108202919607636518030991401),(1630,990907379897114757),(1631,138000991568022),(1632,8191322758108935544991),(1633,8892371100950370828488),(1635,1135039062526099577),(1638,62870636594538024132509831),(1640,8486529178192438960152),(1641,1035953272043544681),(1643,510087820219872651512143593616),(1644,9150233644879728287753),(1647,9298194966416557285481),(1649,1135039057694236696),(1651,136901412257846),(1652,16980435164),(1655,100616455241779),(1656,8892344075504718160017),(1658,8117414157133615865989),(1660,8486403093895547002934),(1661,127008962584740),(1662,1130530512345358486),(1663,8707908163813708087502),(1664,1026935627428962436),(1666,732891939054826197901231071257),(1667,125908712800453),(1668,8117450179332826775684),(1669,3468379739159299039239),(1674,62870046294216368882516103),(1675,11363649245956488470569),(1676,1117016417478754424),(1679,11363649242107862032389),(1680,103365905473689),(1682,8486403079601895841820),(1683,9298239987019668201577),(1684,8855337962175598501918),(1688,36574286151876881368293398),(1692,299617156656100303720688066582),(1693,5679698654328172285917706078986265),(1694,1794207),(1695,1059801499683804273550593548310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a43b880ef1105 0x11741ec802709c2 0x1644a8807908ca 0x250c5e684b9097e) (w 0x9e25984bf00b2 0x12cc25f80590519 0x19a409586c480e3 0x9ac2b7864d0756)) (q (w 0x1641a3838b0bfe 0xf5a03cc5cf097e 0x2d60d4833d01b2 0x23441638cd90e15) (w 0xcf406c858b1426 0x2544441850b0352 0x14d442a40c392f2 0x1e419280c30a0a))) (q (q (w 0x12e41e389ab0b9e 0x12fc02c8071004e 0xf62038c34703a6 0xe2c3b88a790492) (w 0x311c01b407980e2 0x22740ba8092806f 0x220c02b83671086 0x4dc0cc81ad0346)) (q (w 0x1d7438c83d7108e 0x24e08380cf05ca 0x1d7438c8bc70269 0xb2c04982eb0666) (w 0x19fc1848901020e 0x284c1808771019e 0x12e44a883c71356 0x25e40e984b31286)))) (q (q (q (w 0x1642e78071006e 0x7a41c58027097e 0x4044c94093858a 0xd9c0d8889d0a2a) (w 0x1c444ec87a505d6 0x11bc4218bb30e26 0x248446887fd0092 0x9ac214867f1452)) (q (w 0x7c42ff856f0ce2 0x24c1da8771019e 0x1c401b89790982 0x9c0e9838b0b9e) (w 0x12e44a884b31286 0x12fc02c83c71356 0xf5c18189008187 0x3740d4833d043a))) (q (q (w 0x19c4061888309f6 0x2dcc2ff80cf0ade 0xed40f8877104a2 0x12e44a883c71356) (w 0xdc4bc84b31286 0x13041c585cf00e2 0x16425f8093004e 0xf6c55c8ac8806f)) (q (w 0x29e403c845d14de 0x2401a81ed0056 0x12cc2e7838b006e 0x1243fe403580e2) (w 0x58201bc6c30c72 0x220c23782c71452 0x68c0d48843113a 0x25441e389ab035a))))) (q (q (q (q (w 0x1c425c84bf00b2 0xc0c31085868093 0xcf41eb89010d86 0x33c07280c11106) (w 0xa462883da80f3 0x2482049c4fb01e6 0x1e404980ed006e 0x18e436140379286)) (q (w 0xf1c4d58049006e 0xa8c4bc8cfb0966 0x29e42bb86710cd2 0xe2c2e7803513de) (w 0x12fc01384c100e2 0x1e6184803780b2 0x90409a81f7193d 0x220c51480ed101a))) (q (q (w 0x41c16583d7067a 0x26ac16280791202 0x33ec4548027078e 0xa8c4bc84b31286) (w 0x29e406784bf00b2 0xe2c2e7803513de 0x12401b822100e2 0xd63678bcc804f)) (q (w 0xd44ba403792a2 0x1c601b89428093 0x9c4ba84b30972 0x24e25c895080f3) (w 0x3060868caf13b9 0x1fa2061ca770efd 0x18fc2a940c58a0a 0x1bdc03f40c991b2)))) (q (q (q (w 0x2f144e989ca80ff 0x12ec258828c81e3 0x250a079c4b10452 0xb2086c933161e) (w 0x181c3d04125862e 0x57e08384a48257 0x2cb20bcc3a11845 0xd744cb41af86b2)) (q (w 0x116c3bd8742846b 0x16442b42378f32 0x1662bc8cd10b46 0x17e06d805f0e15) (w 0x98a11cc3150059 0x92c1a64249896e 0x79c016424b84fe 0x164c582896483cf))) (q (q (w 0x8ae115823303fe 0x225443d819d1079 0x27b45d2419d833e 0x30544a4419f83b6) (w 0x76c4a383990742 0xa0c0e6894884c7 0x16ec131849d0a1a 0x1a1c65c88070f4a)) (q (w 0x2ffc397891a84d7 0x9e617a837103fe 0x330c56b842f0c95 0x9fe2de8c150c32) (w 0x6f413c83b11291 0x143a2887b10b6 0x27f45f683350666 0xbd41b889cb045a)))))) (q (q (q (q (q (w 0x1cfc2dd867b1296 0x1af43b48b01100e 0x1a1c65c88110dde 0x9fc4a440058596) (w 0x251c33082630f0a 0x278c00281db04d6 0x1a1c24a8cb9100e 0x1bca002c5bb078e)) (q (w 0x8b61dc85bd0fa6 0x14cc1ef86690ee9 0x172420886f304c7 0x72c56b88ef10e2) (w 0x14cc141426b8c32 0x66c10d887a84f3 0x1ac07f80ab0332 0x23d4343824910b6))) (q (q (w 0x1c4a88677005a 0xc2c3ed885a8437 0xccc1a7887b033a 0x7d459581c8833b) (w 0x6741b3827b0616 0x104c235883d00d2 0x76c3028649081e 0xc0a0cec947005a)) (q (w 0x674373821717f6 0x19ac33686a3087e 0x1254361821b0cd2 0x8b465089c312a6) (w 0x24a4003895115ae 0x9ac13c86f30bca 0x14dc44a86190396 0x2d140aa419d8506)))) (q (q (q (w 0x19a40ce85bd04fe 0x1bca0aac6190d86 0x2b5c3e982451716 0x72630c86c30d42) (w 0x216a10dc10f0d31 0x10fc116c30b14aa 0x201c39f821b11ea 0x2a7c0fb86911022)) (q (w 0x1a145b58437112a 0x143419789530cee 0x24a44a386190506 0x67449b81c90b8e) (w 0x25440aa8ca1005a 0x1cfc1164249800e 0x32e454f881103ee 0x1a1408e843f077e))) (q (q (w 0x24dc49486c30cda 0x8b6016800712a2 0x23d400283110989 0xb4124853b045a) (w 0x1a84141832f12a6 0x5544a386190d86 0x24dc0e485c71252 0x17240038951033a)) (q (w 0x180437941558392 0x271c2968c9117aa 0x9ea0cecac3120e 0x180c35b41c98582) (w 0xf643ee8258845b 0x270c30086210ab6 0x860108b908493 0x1a2c50480071275))))) (q (q (q (q (w 0x16d44b2426b85ea 0x3bc0bf42798b3e 0xa763668800851b 0x1edc06c824f0059) (w 0x15c40ca83190592 0x2cec1c1831b0cea 0x1a6c1bb837306f2 0x3cc40081a90fce)) (q (w 0x36412b42a38f96 0x40c33c85970fea 0x271c12c87b70492 0xc6c1f28a3d16ae) (w 0xfc3f78ae7111e 0x540d482a31242 0x1a6c58887f7045a 0xfd41bb83791386))) (q (q (w 0x1f2c07988010fce 0x218c01f8c3a845b 0xfc41fb83f5045a 0x175c016422d8f96) (w 0xa8e18c802c8493 0x32a135c68d04d5 0xc444a642b1807e 0xd6368803485b3)) (q (w 0x2fb2170c4710a01 0xfbc65243018cfe 0x28e23580a2862b 0x5ba18bc6871485) (w 0x169c19c416f8b66 0x63e2ef818e8633 0x3012192c68b1309 0x165c45f43358d16)))) (q (q (q (w 0xb5e26182d68673 0x30a19fc68d0f89 0x38c0bf40c38d12 0xae615c802c81c7) (w 0xb215ec2bd0059 0xb0c01642ad855a 0xb16162802c8587 0xb21a3c5d10059)) (q (w 0x175401643558b86 0xe262e4802c86cb 0xb2184c3090059 0x8f4016430f861e) (w 0x1d603a802c847b 0xb2037c06f0059 0x8fc016407380e6 0x8ee11d802c847f))) (q (q (w 0xb2106c20d0059 0x84c016420f841e 0x846108802c8427 0xb20f2c1e50059) (w 0x90401641e983d2 0x876110821c805b 0x7c20f9c22103e5 0x8840fa41f18442)) (q (w 0x90611085dc83eb 0x1ff203dc22100f5 0x1b3411642218442 0xe342588800871b) (w 0x1eec1688a7c875f 0x1a4440887690132 0xf160e98572876b 0x15ca1ebc0270f7d))))))) (q (q (q (q (q (q (w 0x12d449043db83ce 0x9d40f843af875e 0x16321efc56f0ae6 0x129c05342118422) (w 0x9dc31081c7016e 0x1a9c326864b0ec2 0x11c41fa83f1045a 0xe3440040a78fce)) (q (w 0x8b425e829c84ef 0x16ec1eb87b6871b 0xf6a1ebc7e70b62 0x130c49043f1868e) (w 0x16243f3438d871a 0xfd63f3838906f2 0xfde080819b10d5 0xb943fa81db0611))) (q (q (w 0xb12212c22d16f6 0xccc1b3829f1a0a 0x1fec3f385af084a 0x1096377873f071a) (w 0xf7c0f886430ae9 0x14a2214c2c50582 0x74c2b985750c82 0x10a41b3833305ca)) (q (w 0xdcc37784250f6e 0x24840dc87e706f2 0x6e625c87bf0976 0x168c29582830fed) (w 0x1f9c0dc881116f2 0x24841d787ef0d0a 0x6e625c87bf0976 0x16bc3fb827f0f6d)))) (q (q (q (w 0x1efc3f38b790b46 0x10a61d787ef0d0a 0x192c32483470c21 0xb8405d8441010a) (w 0x201405182c508e2 0x6640d0805700d6 0x312409a8137002a 0x40421488110e36)) (q (w 0x1a9c3f381b9111e 0x1efc1d787ef045a 0x1fec25d89210972 0xdcc68441b9871a) (w 0x2b3a0dcc1b9019e 0x1b1435987b70bda 0x30b432f81d3084a 0x202437788190356))) (q (q (w 0x36419e84291022 0x154427e854b002a 0x1efc49081b909c2 0x1fec1b984b90976) (w 0x9dc116867f071a 0x35418687f4802b 0x1c1c187f70546 0x1fec59d80151242)) (q (w 0x561d787ef071a 0x3543a841b98472 0x1fdc1c687fb0372 0x5421f41b9800e) (w 0x6e413bc7f50473 0x12d43f741b99242 0x2a420dcc9210372 0xfd43fb42e18506))))) (q (q (q (q (w 0xf5e0dc83d70b2e 0x127c23c89730bc1 0xe843d281070bb2 0x1fe2212c55713c6) (w 0x178419c84791802 0x1e9445183a113c6 0x1cd41e984270673 0xe844e2818b084a)) (q (w 0x20243e88b3b06d2 0x155c407879113c6 0x1a4440383f50fee 0x19dc1c687fb07ae) (w 0xebc3f78685045a 0x12e414e43698372 0x6e411683690f7e 0x18643b08648853b))) (q (q (w 0x1a9c03d85db0176 0x1f9c238868f071a 0x8b43668801038e 0x200405384b90372) (w 0xddc081871d0d9a 0xa743f3801506f2 0x29e0dc822d0f6e 0x14ac5b683131591)) (q (w 0x29c402832b111e 0x1f9c1bb81030e3a 0x204438d801506f2 0x1a1433b83d70d22) (w 0x9dc08387b7053a 0xe343fd83af0fde 0x6e411686cd1002 0xffc5d68bba814f)))) (q (q (q (w 0x1fdc1ba8c14845b 0x1efc11c87f501aa 0x1fbc053802707e2 0xe343fd8015075e) (w 0x29e3f3837306f2 0x8e63488229122d 0x14342518a210d89 0x341c3d081f70732)) (q (w 0x185417f85d90942 0x194c2ac89530ede 0x1a4411c89150caa 0x1c644c387a5101e) (w 0x12544bb85b70e22 0x3544b381070d0a 0x2114062888484ef 0x18941958b4f11b2))) (q (q (w 0x2ebc54186c3113e 0x185468387a109f2 0x8e448a89530ede 0x12544bb85b7101e) (w 0x33c06a89670d0a 0x9dc09c8199026e 0x128211cc06b020e 0x124c5d7847718e6)) (q (w 0x4dc067868509f2 0x1ba4083806b04ee 0x1dbc3d0429d8472 0x313406a8967053a) (w 0x1ac13b8137019e 0x2a845d7429d820e 0xbea1b4c0cf025e 0x245c4af869100ee)))))) (q (q (q (q (q (w 0x7dc10d40778d06 0x924184802d1206 0x10fc48142fb858a 0x74c17d822d03b6) (w 0x22d41ac8781003a 0x2e6c02b80191662 0x248c0d185150156 0x20243e8895f0202)) (q (w 0x1a4440389e30f4a 0x9c48b857919be 0x34fa00cc689126a 0x7634287110e32) (w 0x10c1d080611641 0x4dc00d82ea85f7 0x2d644a9401b81b6 0x2dac4bb80351716))) (q (q (w 0x321c1fd8c310a72 0x6c4a289711642 0x8840a781b11246 0x25c43a4835d113e) (w 0x6c37281290d1e 0x2de440886ef0cf6 0xbd449189450d0a 0xe2c1b28c6686e7)) (q (w 0x321c49a802707f6 0x77c59082fb12be 0x25c4491825b03aa 0x18ba1b2c1d3128a) (w 0x264c00d836506e6 0x11e440886ef0cf6 0x1e9424f88b50942 0x743428b79100e)))) (q (q (q (w 0x13f46634373928a 0x24d4013877106eb 0x82c0ed83a112be 0x11dc24f8373040e) (w 0x248c36d87310942 0x1e944c9801b116a 0x2044377867b100e 0x251400e868516f2)) (q (w 0x81e06c8885019e 0xdd43b8860f12bd 0x10142b1437392ee 0xdcc013895f187a) (w 0x25c41d08c87126a 0x3144fd4373928a 0x1704013838b037e 0x15640328935108a))) (q (q (w 0x97c4af823317b6 0x82c190874504ca 0x22141b989671642 0xb9c06780d90666) (w 0x1cfc3b4897105d6 0x11dc24f88090fa2 0x1b7425084790cc2 0x22d449186db0e62)) (q (w 0x201c3d289930036 0x2de440886ef0cf6 0x82e4a2801d0d0a 0x228419082250075) (w 0xd941038749026e 0x127c3b489710416 0x1cc437284a108f2 0x6c45a89230db6))))) (q (q (q (q (w 0x19ec40387a51326 0x1a145bc88110dde 0x217a00ec945003a 0x235a01dc0070986) (w 0x81e49989430742 0x11fc1c880ed0925 0x17f41c785768417 0xe641088a48844b)) (q (w 0x34a428688d714b6 0x2b2c2c9852916e2 0x24c2108c7a506d6 0xfc119c9350d96) (w 0x99625c84b1124e 0x2a54173c2c50c99 0x99423383150bfa 0x9962c984b907e6))) (q (q (w 0xb9e23385fd05cd 0xc8613285bb0b26 0x84444d8c491519 0x1d5c3ae87190a52) (w 0x272c1848a488423 0xddc08e8a4886cb 0x19cc24189fd02ba 0x5fc24983330682)) (q (w 0x70c1b280cf02ee 0x7a41088c2d1102 0xf6c33b81d103a6 0x25dc2b7857314e2) (w 0x258c432803f0ab2 0x16d42dd83211282 0x12c41f982650b46 0x12e425e84f9071e)))) (q (q (q (w 0x1894540415d8b26 0x70c0bf8b6f0423 0xfbc06780d91106 0x12f443384f90962) (w 0x79c2b7860703a2 0x164c1c785590ae6 0xfcc18a89750b72 0x12ec25c815d1266)) (q (w 0x17a416180ba84cb 0x4d409b819900ae 0x41c175875d0e32 0x240413283218596) (w 0x219c25889430612 0x74c0e88a71097a 0x16e42b981e70cfe 0x24cc1f9831512ea))) (q (q (w 0x15bc30389790972 0x12ec1c785930ab2 0xb9c4ba41e782ba 0x79c4b282790b4e) (w 0x12e42c9815d1266 0xd1c326415d8976 0x2acc45541e7858a 0x9e6184890084cb)) (q (w 0x19fc06782eb0596 0x25e413287e30dde 0x155433489430d6a 0x210c2f48a6c85cf) (w 0xb9e1738a7886cb 0x5741f983ef19fe 0x13e41c784b112ca 0x12ec20e84b91266)))))))) (q (q (q (q (q (q (q (w 0x12c40ae82e686e7 0x12e449984f9071e 0x15d2173c4bb083a 0xe3c4b282e70476) (w 0x8ee1b984bb083a 0x2272173c3651265 0x143410383658a52 0x1ba417381c70aa6)) (q (w 0x155413287e10f22 0x8ec0e98575159e 0x107420981e712ea 0xe8425e886702ba) (w 0xe3c258894312ca 0x12ec25c893309f2 0x66c21c82788477 0xcf4294889d0202))) (q (q (w 0x124c06780e51106 0x181c05389790906 0x2ec20f807500de 0x250c0e382c308d2) (w 0x219c27c838f0962 0x235a1b9c4bb097a 0x1e941d0810114ca 0xde6208852886eb)) (q (w 0x310430980f50d75 0xde420f854d16d2 0x14f41ba89af113a 0x1b121c5c9650742) (w 0x79420f8acf0a9a 0xb9c3c5838b0c16 0xe2e49989650742 0x79e23385fd03cd)))) (q (q (q (w 0x13e420f823b061d 0x104c1c5423b871e 0x5741f9823b18c2 0x12c44a184bd10ce) (w 0x25d425c84f9071e 0xd9211dc4bb03ce 0xe84173878b06ea 0x124a1c5c93312ca)) (q (w 0x1bc053848301ce 0xb0c1b980bb00ea 0x181c0e8838b038e 0x79c4ba823b0822) (w 0x12c44a1815d0972 0x12f443384f9071e 0x10fc48040e78976 0x12f443380d50477))) (q (q (w 0x12ec4b284b91266 0xe2e294829286e7 0x33321c6c1c700f6 0x1c4409b43af9436) (w 0xebc44e810106ea 0x29e4067838d09f6 0x1ac258894307be 0xe360e388671266)) (q (w 0xe2c01580290645 0x71c1b9838d0012 0x250c4b284b9097a 0x2272004c4bb0962) (w 0xb9c3c5837506f2 0x7444ba82410012 0x5741f785fd0822 0x354480816b0742))))) (q (q (q (q (w 0x24cc25e886701ce 0x12c44a189650972 0x2625d84f9071e 0x15dc39f81d316c1) (w 0x18b417382410f26 0x7c421f40299086 0x2d8c62e402b8062 0x2440e1817502da)) (q (w 0xac2ba8a79005e 0x147c3eb857c8057 0x15d421f86130aaa 0x23c13986491106) (w 0x119c20f802b0582 0x574421802912ea 0x35448083a11152 0x24cc25e886701ce))) (q (q (w 0x12c44a189650972 0x2425d84f9071e 0xc0c1a4821c8053 0x10fc06e836709f6) (w 0x9043388a79058e 0x12e425e85770aea 0xae0e3816b0976 0x22401581f106e5)) (q (w 0x11a4041841f010e 0x35448080090052 0xe3c258894301ce 0x24cc25e886709f2) (w 0x2625d89650972 0x14342958aeb0cad 0xa6c14b85908053 0xd8c05d80b7173a)))) (q (q (q (w 0x11405b402b91b2 0x40c0d2402f8176 0x12841cc81f708ee 0x1e94286802917a2) (w 0x20e08381390e22 0x2263638c7d0d89 0x128c4808a090106 0xe3c2588943087e)) (q (w 0x24cc03580090ab2 0x12ec25e88670972 0x24617a82208107 0x15d4286860b0111) (w 0x36419e81d310d6 0x3762ac838f185a 0x18945408aa904b1 0x156436286c70d46))) (q (q (w 0x11e407c88ec81cf 0x12844c9889d0736 0x39c286852b0052 0x1e9406e88830386) (w 0x4e4389871113b2 0x1ac48f896d07f6 0x219c01f89790cfe 0x24cc04180091286)) (q (w 0xe3c25884bd0972 0x318415740dd8976 0x22742948a830912 0xfbc06e80f50202) (w 0x219c048890107e6 0x12c425e80831286 0x1b9a06ec4bb09f2 0xd9c2c88a85052a)))))) (q (q (q (q (q (w 0x21ac05383330432 0x33c24680ed01ca 0x40e073850d0ab2 0x7c44c7841d0ae9) (w 0x2ebc045827114ae 0x14ac01483990206 0x51c44181c301ce 0x2404035855907e6)) (q (w 0x219c01f89790122 0x12f425c89330106 0x250c06e86590012 0x12ec27c838f0962) (w 0x29c42c28cbe81bb 0x22742948a8316d2 0x240406e80f50202 0x12c44a180830122))) (q (q (w 0x156425e886709f2 0x2fd2041c4bb0012 0x5fc1d783330bd2 0x120c1bb81c3131e) (w 0x33c06c84931106 0xc2433f89010642 0x7440e981e912f2 0x29c41ed85730c0e)) (q (w 0xfbc041835519fe 0xe3c25889430972 0x12ec25e886709f2 0x242ac83f3062a) (w 0xe641c289808107 0x84c1ac858d0f02 0x11dc24183770072 0x4bc06d80d30926)))) (q (q (q (w 0x247c4a18321019e 0x25e413c867f1266 0x181c0e881d303d2 0x33fc53883db0ae6) (w 0x15741fd83ef06aa 0x15641f98315071e 0x29741a0817a8123 0x394053802f0232)) (q (w 0x14a444e819b1106 0x12ec25e8867091a 0x220a054c0a90332 0x47444e898f0336) (w 0x124c52b867306ee 0xd9206ec199175e 0x2a4081c8430342 0x20c1f9855901ba))) (q (q (w 0x13e41c784bd10ce 0x7c2054c0090976 0x2a420e857504e6 0x2404180910ab2) (w 0x12ec0ae84bd10ce 0x13e41c784b10972 0x3b4294808a8153 0x4660cd836481bb)) (q (w 0x2a408c80dd1105 0x12f443380830332 0x220a054c4bb09f2 0x318442181a701ce) (w 0x6641f980a90a9a 0xe3c25e88670106 0x9ba054c4bb0012 0x1ce439b89d90602))))) (q (q (q (q (w 0x15d415381d30456 0xfcc63084111086 0x7c206ec06b12da 0x15d420f82730062) (w 0x120c294898e8063 0x9ba073c1d10926 0x1c4c38889d908c6 0xc407380cf115e)) (q (w 0x41c0a3888301ba 0x25e405489010596 0x15644a1896d007e 0x6641f9831512ea) (w 0x24041809100d6 0x13e41c784b102ba 0x12f443384b91266 0x46444140918976))) (q (q (w 0x37643380ef0153 0xac44181a71085 0x124c33982f300ba 0x2272015c19910ce) (w 0x69c0cd88431a2a 0x1740bf40e78332 0x29c54d80e71106 0xac24181ef0ada)) (q (w 0x181c0e880dd0926 0x6641f9831507de 0x12e425e88670106 0x12ec00480910ab2) (w 0xae27c838f0962 0x219c04180870205 0xac20f84bb097a 0x20c054838f09f2)))) (q (q (q (w 0x13e425d84bd10ce 0x220c02e828c8057 0x31842098843034e 0x20c0cc80910056) (w 0x12f427c83f310ce 0x17f4018402b8976 0xc544b3408388ce 0x240c4a280d5053a)) (q (w 0x3cc1c783f3126a 0x22141ad87e88123 0x21140cc819b019e 0x3fc19580ab026e) (w 0x18c60440a98d0e 0x639981090002 0x16c462a8783035d 0x34c16782ea81bb))) (q (q (w 0xf4020813681cf 0x1b2c0aa894e807b 0xedc109858e8083 0x42630286488207) (w 0x1daa08cc5cd0449 0x1450e412f8e06 0xc2c47a84c11252 0x125419789530622)) (q (w 0x1609284c312a2 0xb920b5c06f127d 0x77c2b1416d992e 0x1aca0bac67f0bea) (w 0x1f4440c856305c6 0x5ee330865d0ca6 0x253c0d7c0271251 0x252437c859d0b46))))))) (q (q (q (q (q (q (w 0x241c26a86f283a3 0x15644948a0119d2 0x270c4a7842d0b6a 0x1044a9832f114e) (w 0x1040e841e98b26 0x106123803f12a6 0x24a42d181e91291 0x14b437940418082)) (q (w 0x134445389070ba6 0x253c3658953065e 0x7a61258a2683a3 0x254c1978533120d) (w 0x254a0f7c94f0d96 0x7c64a786cb0ee6 0x2284115c0f519dd 0xd4c43d80d912d6))) (q (q (w 0x2de4408871b0666 0x28f45ea82990ba6 0x7a43418ae7112a 0x91e4a4832f036e) (w 0x23d407f896b0ef1 0x2de4408871b048e 0x7bc37981f110b6 0x25240db868303d2)) (q (w 0xcbc573889503a2 0x1044a786cb12a6 0x1a6c1f2819c836f 0x67619781b702aa) (w 0x20dc49482851015 0x15fc4a3803d004e 0x7dc0ed81d50b02 0xb2433183030612)))) (q (q (q (w 0x252c48682e905ca 0x176a01ec1551292 0x141404b84b3071e 0x14cc10686f30fa6) (w 0x188459b86a1197e 0x21ec54082b507ca 0x55401e80cf01b2 0x12a459b41d18666)) (q (w 0x22544b5887b1502 0x278c0e880f50242 0x201c38d873f0dde 0x19dc3478b791022) (w 0x216c0aa89490d06 0xc3a0e8c43f096e 0x2ac259892900d6 0x21ec44a819b01fe))) (q (q (w 0x19dc189805d009a 0x23d40aa89490d06 0x254c25b885b03a2 0x28ac0ef894683d3) (w 0x1f4c45c835d068e 0x225437980ff1616 0x2cdc02686a10a66 0x9f415a83e50c42)) (q (w 0x36c43d8a81069e 0xb2c25589fd01a6 0x1da437781e916f6 0x74447a86911022) (w 0x243419984b710b6 0x1a0c4a986771296 0xb20e8c1551292 0x28ac124833b1082))))) (q (q (q (q (w 0xd7449480d300ae 0x303422482570156 0x2cd41b3883d0332 0x6c16281f7050e) (w 0x24344ca88b9062e 0x1da434186771296 0x1bbc0d5887b0e36 0x7a61658bc51022)) (q (w 0x7a407f8cb11129 0x5544a481ab10f6 0x2f1440886ef0596 0x7bc25b885a83df) (w 0x13bc38786da83df 0x185c1b387f10332 0x10ac14782d30312 0x2bc17f82f90c26))) (q (q (w 0x1c6c3b4862d1a62 0x7fc34186911022 0x734335875483e3 0x3fc44a85370d8a) (w 0x1a4418781f101ea 0x24340f7831110b6 0x5544a486830cee 0x7c659a883c83df)) (q (w 0x1c6c591832b10f6 0x25a106cb791022 0x92e28282479a0e 0x8bc06781db128e) (w 0x2cd441e806500fa 0x216c5bc88110e7e 0xcf456d42718de6 0x83407e827110f6)))) (q (q (q (w 0x1a842998199112a 0xf9459b8291009a 0x7dc10e825104fa 0x1bbc33b894b121a) (w 0x25243418b791022 0x6aa10ec85b02aa 0x20443778b230456 0x303c046422b96f2)) (q (w 0x14b429980a70de6 0x1b1416e82db04b2 0x32c465f830307ca 0x225407a832a811b) (w 0x19403e80cf011a 0x21ec6588b35107a 0x204438d86770456 0x216c4a4868316f2))) (q (q (w 0xc2c21f8309043a 0x1342b3408d82aa 0xd9c16382c1107a 0xc7c150421d8332) (w 0x7dc10a8ae304b2 0xb6c1f28258842b 0x48c10a899b197e 0x10542828096842b)) (q (w 0x14b42998cb70de6 0x48c0078cbf0d8a 0x121429982708457 0x8ac0fb805507c2) (w 0x21ec067821504a6 0x252c0328bc300fa 0x225410680f70246 0x1c6c184821d10fa)))))) (q (q (q (q (q (w 0x1a0c21f8b791022 0xc2c42d890d1292 0x36401e407d82aa 0x1bbc39f8677067a) (w 0x204438d880713c6 0x5544a4868316f2 0x2cd403e883c841b 0x48c106887b1962)) (q (w 0x216c21f821d011a 0x7440f788f50616 0x33203ec9530cee 0x225461a8b6b19ae) (w 0x20f403280ab0202 0x19dc106887b166a 0x216c21f89490d06 0x2360aa8309000a))) (q (q (w 0x69c44a8a8f10f5 0x20f450782db0342 0xb1c15a871d0582 0x7c2066c19906ce) (w 0x2c8c055887b00ca 0xc24066808d01ea 0x25243418677087e 0x236002885b02aa)) (q (w 0x7fc0578bad0d31 0x7a4348830f100e 0x19dc04688f5020e 0x216c0aa89490d06) (w 0x31bc46c408d800a 0x31c443d84ab0626 0x251c11682c50492 0x278c1d08929004e)))) (q (q (q (w 0x204440384cf0dde 0x252434186770d22 0x234002885b02aa 0xc2447a40cd92a6) (w 0x6dc03e8937019a 0x24a2091c19d0082 0x1ee44a386f31426 0x76c5b58d3d01ea)) (q (w 0x30b444a803d0cca 0x21ec0ac80d90356 0xccc34182c1069e 0x1bbc39f871b011a) (w 0x201c4f187a51022 0x216c0aa894914b2 0x251a0e8c677000a 0x127c5f183a1035e))) (q (q (w 0x19ac05841af9326 0x21ec2828a8107ca 0x225406780d918b2 0x6bc07a8101007a) (w 0x1a3c0e88ac90a1a 0x1c6c04683330d06 0x1e9440886ef0e7e 0x252452c880713c6)) (q (w 0x24dc002885b02aa 0x23d4091843f0cee 0x254c03e8937019a 0xf60db8041033a) (w 0x1a6c2e983e50689 0x1f629689068083 0x14b456484f302a5 0x4b405387eb0026))))) (q (q (q (q (w 0x1f43f5800c811b 0xfc04d808d025a 0x201c4f1838080fb 0x14b4008408d9022) (w 0x1f409687eb120e 0x4203ec03f0136 0x2c630c85e50396 0x259c4af8c390c91)) (q (w 0x2c450984650492 0x2c60e580110fa6 0x74c092828b10d1 0x246c3f940cd805a) (w 0x10ac05886170196 0xc5c0a586130512 0x347c06681f700ee 0x1da437787d113c6))) (q (q (w 0x2f144088809100e 0xf1c01c89230596 0xb1412483ab00e6 0x1eea03bc95f0b2e) (w 0x2c64066889f03ee 0x1da437787d110d2 0x2044404812518e2 0x165c03b8bc5110a)) (q (w 0x9241e382c50072 0xb2c343895f00e6 0x40a039c3091206 0xc3a03bc2490c32) (w 0x9c03b896700e6 0xf9c07f886880e7 0x15418b83e1096e 0x14648181f700a2)))) (q (q (q (w 0x21141f0809907cd 0x1de28a821a80ab 0x227c04c8b351089 0x36419988851632) (w 0x204437780f113fa 0x19ec2d186830d22 0x1bc02380548163 0x2c40e9802d0096)) (q (w 0x1da448e809b00a2 0x1a4443489031022 0xc3c33d81250612 0x24d42d18683058a) (w 0x11e36686d100e6 0xf840ad804f032d 0x32c469e811f0d46 0x3c44f854507ce))) (q (q (w 0x2c2c1af88ba809f 0x77c02781a304ae 0x2c43b4809b03c2 0x240c40882cb123a) (w 0x494184869110d2 0xb144b88923061e 0x1cc49a85a30d06 0x1142028c6cd0da2)) (q (w 0x2c4069835d03be 0x1a0c4b889231616 0x12dc434405581fe 0x257c48b805080e7) (w 0x11e3668047068e 0x1f0413a804b0059 0xe241098bc10c8e 0x11c4b386190ad2))))))))) (q (q (q (q (q (q (q (q (w 0x2ea2023c6cd058a 0x2302025c619153a 0x2a7c4818acd03ee 0x1a8429d84370776) (w 0x145436182830cd2 0x15a44af86190196 0x3fc37d40518302 0x12dc434801f0346)) (q (w 0x257c0fb82191206 0x1441de8a9f092a 0x171c49a85690c32 0xccc68b40518096) (w 0x33609882d91a42 0x334078c1290989 0x240c1f588110dde 0x32c361866d023a))) (q (q (w 0x171c028889f009e 0x15a456b895f0096 0xc12025c68f0c32 0x201c04689e3045a) (w 0x14633c897107d6 0x102436b82cd01f1 0x3745938b470fca 0x278c185886901ce)) (q (w 0x2044403873f0dde 0x4452c850907f6 0x10fc69e81db110e 0x248c33c80511206) (w 0x2362d286830072 0x151c060887d17dd 0x3061d08227143e 0x1e44060830b0261)))) (q (q (q (w 0x204440783fb0e36 0x10fc69e8cb90022 0x2dac2d286830d9a 0x73428683188183) (w 0xb641f18bc4819b 0xe84060890301aa 0x2344af8027126a 0x227c0278b6b0196)) (q (w 0x169436689230da2 0xc2c481404f808e 0x4c416c813d011b 0x2e7c1d085150b4a) (w 0x92c00840c18196 0xe6424283e10a66 0xd64442878107a2 0x36c06c80f50f22))) (q (q (w 0x2ac40780cf017a 0x248c33d8cb9182e 0x2f6035895f0072 0x2ac38886550de1) (w 0x240c0ff80ff0c9e 0x68c03580bd087e 0x24d40c085a50d06 0x9c49a80c100e6)) (q (w 0x2f6025896712be 0xd6406e87ed164d 0x1bbc202887d01ce 0x2044284871b0e7e) (w 0x68c4438a5903b6 0x248c24a8073003e 0x40e33c855d0072 0x64028808d0261))))) (q (q (q (q (w 0x2f408180cb0182 0x11c0258967009e 0xf403e86cd0da2 0x201c1d080cc808f) (w 0x24d4013895e8097 0xc2c481804b00a2 0x12e33d85a514b2 0x13e61886a10d85)) (q (w 0x2b5c30c88230bca 0xccc0de8366817b 0xb2c19f8be3110a 0x1bbc16c813112e2) (w 0x32e44af8811011a 0x2f449a827f0b76 0xb64025896715ae 0x1312025c6850262))) (q (q (w 0x12c094868f078e 0xf4366807d0196 0x10241668b4c811b 0x39c06e8ae1168e) (w 0x76c44383fb0a12 0x2dac69e843f1862 0x144100889f1206 0x1bbc39f89230032)) (q (w 0x1a4440389e31022 0x257c2d88685122e 0x240a00cc935004e 0x282c12a846f1a76) (w 0x259c30c85e50b8e 0x1a44408871b0032 0x9c4af89170b62 0x1a14025808d126a)))) (q (q (q (w 0x1b3403e86d10196 0xf9c1704019807a 0x22e41da80f50097 0x1a0c1e389710cf6) (w 0xa04200825d03fe 0x278c035873f177a 0x20443b485bb100e 0x2360c088dc80a3)) (q (w 0x2f6336831305e5 0x23444f8545009a 0x10040e9805104c2 0xf1c408871b0e7e) (w 0x2f2028c07312ce 0x604026854503d6 0x1eec4c4808c817b 0x245c13080bd113e))) (q (q (w 0x14452c8cb90caa 0x259c34183c703fe 0x32e421f405180e6 0x221c4af40bd8d06) (w 0x141404b837b071e 0x14cc29688851862 0x33c21f8a9101b2 0x68c327813b01ea)) (q (w 0x12a060c967113e 0x1c6c06081810242 0x14448180bd1022 0xf1c4b3807300d6) (w 0x103c2068a5080a3 0x181438c86490276 0x68c1178a0f0e7a 0x21a40fb821700d6)))))) (q (q (q (q (q (w 0x10fc1858cbf03b6 0x7744af8ad70b76 0x1bea05ec6190d86 0x2a7c21f81a303ee) (w 0x3d408a84ad10d2 0x14cc1f38c31017a 0x11fc0ee828312be 0x1eea05ec6190396)) (q (w 0x261c32a89170862 0x2340d187110156 0x16ec1e3806b0d0e 0x240c2f1807301fe) (w 0x6428b8051017a 0xf403e86cd0da2 0x15412b4019808e 0x20443b4867b0346))) (q (q (w 0x2c40f0868316f2 0x3d469c888480a3 0x14444f804b1962 0x24d45bc891d0136) (w 0x240a028c6830d9a 0x257c4b380510612 0x164c1a383890492 0x22da028c2c50d9a)) (q (w 0x12a02accdf004e 0x41c07f809b0966 0x257a025c6cd01ea 0x19c49a80270516) (w 0x2cd4016884503a6 0x81437787d11502 0x2044404888500ae 0x2de469c80ab0c66)))) (q (q (q (w 0x18644b3821f00aa 0x19ec16286130c42 0xb618489030d0e 0x192c3e98b8b009d) (w 0x1f4a016c2c5005a 0x129c6188a810c42 0x221444f8b6b029e 0xb40d484dd0346)) (q (w 0x14418489030096 0x11c00c8129058a 0xc3c01e86cd00fa 0x494434402d8032) (w 0xf43668019005a 0xcc071401980fa 0xce1248c80805b 0x106c296812b1331))) (q (q (w 0x1062023cc91120e 0x266435c84170686 0x12e34d834d0c1a 0x12c027cc910835) (w 0x229c245405188fe 0x76c410899880e7 0xb5464883090836 0x258c2ad867500a2)) (q (w 0x11fc023895b00e6 0x6448a82290d36 0x26a00cc03d0da2 0xf600c803f0962) (w 0xd1c2ff82bd0c99 0x1f6258801880a3 0xce2046c4bd0031 0x27140c583d31796))))) (q (q (q (q (w 0x1e944f187350f22 0x2024403880f0fa2 0x2c62ab85a30742 0x21d205ec4b90031) (w 0xf411940c18b7a 0x189415c8258819b 0x1b1436383670d46 0x38e01e8ce281bb)) (q (w 0x182c0f68393159d 0x259c48e890281cf 0x258c48e88fe8207 0x14745bc81030d96) (w 0x234071807d0136 0x40e1b580cd007a 0x3544814115861e 0x35447f411f92ce))) (q (q (w 0x26c08f86cb12c6 0x40c18880e300fa 0x40e066803d022a 0x31544af85550789) (w 0x18c431a89a30afa 0xe8450f870706f6 0x1cfc01e897712ce 0x1e4440389e31022)) (q (w 0x13e465e4115901e 0x19ac4fd857307be 0x40444d41238cd2 0x256c0918a8313ae) (w 0x2a6450f80b106f6 0x11b408a86cb12c6 0x32e4403880f0f22 0x26c28e82f50cf6)))) (q (q (q (w 0x38c035868f0482 0xf42588309097a 0x3341b581030032 0x294a081c103087e) (w 0x374335840d0666 0x45627c86c50aa6 0x201c3d283a30039 0x41c18b8b65050e)) (q (w 0x765e288110ed2 0x6640e189bb1109 0x38c00e850d022a 0x1dbc30a87a1097a) (w 0xb2c408871b0dde 0x646938903178a 0x1f404d8103007a 0x127a00ec67b019a))) (q (q (w 0x45428688b505f6 0x12ac14388810386 0x1bbc3d28b65062e 0x204440387690e36) (w 0x1e8416586cb0cf6 0x41c00c876f0c2a 0x2de40ae890e822b 0x1e8404680e3022a)) (q (w 0x40c00c876f0c2a 0x26c3478a0906e2 0x1b2c47f80cd00fa 0x88200ec30f003a) (w 0x23600e868f011a 0x14a408ac44306d1 0x245c054889f1506 0x1e4456584f90122))))))) (q (q (q (q (q (q (w 0x9dc09c88af0472 0x12c404d810700d6 0x6400e803d1206 0x23418880e3019a) (w 0x1dbc30a87a08123 0x6408180910153 0x154c08a86c48123 0x116c5e941158332)) (q (w 0x11dc23c832b0926 0x127c250889b0736 0x13e408a850d0a56 0x25a429e80a907f6) (w 0x1e943c888af019e 0x201c40780ab0e36 0x23fc34881071022 0x24450486cb0cee))) (q (q (w 0x38c03584b10136 0x74565808d0622 0x33400c868f06e2 0x45409b401d8206) (w 0x292046c0190156 0x246294848908d2 0x3d40808303113e 0xf4362866d011a)) (q (w 0x296342801909f2 0x29dc0008af311ad 0x1434295889f0003 0xf400c8971014a) (w 0x19ec23683fb05ea 0x204439f871b00d6 0x203c3c888070f4a 0x226a052c6851972)))) (q (q (q (w 0x3d408083030122 0x38c362808d0cda 0x12c404d8685097a 0x226a046c01909f2) (w 0x234286852b0002 0x1e4405286cb12d2 0x203c38d873f0f4a 0x11b465c8811100e)) (q (w 0x19ec1848acb00d6 0xfec3b782f50af2 0x1a1406684bd01c6 0x40c05484b10136) (w 0x7421f8019003a 0x4c00880148003 0x70c4154015801a 0x217c255887e803b))) (q (q (w 0x6ac601408d92ce 0x3d41d98663029e 0x2abc35d88ab03ee 0x2e24363832d0c26) (w 0x541ec84ed0a42 0x2c41d088f703ce 0x240c42888f111f2 0x1bbc5a583710c5a)) (q (w 0x1a4440389e31022 0xf400084bd0136 0x1f428e867b0032 0xc7412d81e28123) (w 0x30640a781570666 0x1aec4cb84871092 0x215c1d088ad05ee 0x278c3d287050596))))) (q (q (q (q (w 0x3360e18ca6814b 0x247449a84ab10ee 0x19ec162803d014a 0x20443778769100e) (w 0x2cdc1ec84ed1712 0x5429086c70c26 0x29600c80011696 0x2cdc05280cd0119)) (q (w 0xb1401e80150a42 0x1bbc00c80011696 0x12ac43b40a59022 0x1aec1d0893510ae) (w 0x64363801d0c26 0x321a071c001007a 0x11e449788570036 0xf0c24f84a10742))) (q (q (w 0x1bbc38d80e30a1a 0x1a4440387a51022 0x38e1fd82cb0cf6 0x20fc638823f1719) (w 0x22640e1809906ce 0x38c496885f011a 0x119c0f385291092 0x1bbc04880a509f2)) (q (w 0x14741b886911022 0x19ec03e809b058a 0x6401e8001097a 0x6640d38c428123) (w 0x168c08380d90872 0x20fa02cc33d00b2 0x10e403381991682 0x217c08380d9028e)))) (q (q (q (w 0x349419e8059125a 0x13b42908b37019a 0x33e40f382cb002a 0x2d2c048805519a6) (w 0x12f403e809b058a 0x15600c803d0002 0x226441f80671769 0xc3a02cc92d10be)) (q (w 0x147c439405580aa 0x131c29084f1046e 0x23ec1b8862d0a7a 0x19a451f89d680cf) (w 0x5427c80830a52 0xff42218bcb00ce 0x287c47b83d306f6 0x23e4058806b0742))) (q (q (w 0xf4481885111e2 0x204438d83710c5a 0x1e4440389e30f4a 0x425e8691101e) (w 0x15454a867b0136 0x19e03e851d0032 0x24642f817910ad 0x9bc0a7835d1131)) (q (w 0x259c4b0892d011a 0x184c04882bb16ca 0x1da401e85210d8e 0x201c4f188110dde) (w 0x2a5433d84bd0d22 0x8d4137408d8032 0x24b442f88990123 0x212441a896712c2)))))) (q (q (q (q (q (w 0x5427c84670a52 0x1da43778067011a 0x12f43488811100e 0x26c000803d1696) (w 0x2a5400c807d0a3a 0xf2a00ac67b00aa 0x13b42908c4d019e 0x29dc11b406786f6)) (q (w 0x14a44468a3f0656 0x2f2c0338a7f09f2 0x287c38383fd0886 0x1c6c3d289e30f22) (w 0x2044403880f0162 0x23e433b8a590742 0x23ec481885111e2 0x4316803d0a7a))) (q (q (w 0x2a5400c851d06e2 0x26c00a831100aa 0x14ac424406780fa 0x7fc1d08325039a) (w 0x6442f885716fa 0x184c4ea408d952a 0x2d2c06a80af1946 0x29608380190002)) (q (w 0x2cdc36381990191 0x1ac27685210156 0x259c4968c330cee 0x2d2c54a803d014a) (w 0x23408380190002 0x14342d440a58622 0x184c33b86c70d22 0x35405789351122)))) (q (q (q (w 0xd9a057c107007a 0x66c163887f00ba 0x264055883f0332 0x24b444c867700d6) (w 0x119c29480af12ce 0x23408380a509f2 0x401e8b4b00ce 0x15454a80190a3a)) (q (w 0x1f404d80150622 0x4400680a6802b 0x1f4c22f800d8026 0x28141c482c5048a) (w 0x119c08440118c32 0xd9c11082f08027 0x192420b84930a9e 0x1c7427c8467097a))) (q (q (w 0x1dbc33586a3001a 0x186450282831382 0x1a3c00a80558022 0xc2400ac0010032) (w 0x13e41c7808280cf 0x176c326407d8cd2 0x1b14564807d0c0a 0x2d2c0068467087e)) (q (w 0x56444c40838c2a 0x2cf4066885f10fe 0x23600c86130c42 0x1f63e9807d0bb5) (w 0x20c286808d0d86 0x32e440387a513c6 0x18b40e28067152a 0x12f428e84f90a52))))) (q (q (q (q (w 0x119c21f84b10136 0x430a8b4b001a 0x19e00c80150d1e 0x2cf418180f500b1) (w 0x1c6c3d289e303ee 0x20444038ae30a1a 0x21b456482db0c26 0x1c740c48a951972)) (q (w 0xa7c16282c70582 0x14a404d851d00ce 0x19ec27c84b1097a 0x119c31681c5087e) (w 0x5430a8b4b001a 0x28d202cc0010032 0x1b9c40382170f4a 0x2b5c34280130d22))) (q (q (w 0x19ac33689170136 0x16ec28685250cd2 0x4414189c10182 0x2d2c00680590c32) (w 0x6400a81c50c2a 0x6000862d007a 0x199423c80f915e9 0x2f4000401392f6)) (q (w 0x1600289368003 0x2e4043809d0f41 0x11843d04015805e 0x216a00ac01508d2) (w 0x98c0064005800a 0x3200cc6190396 0xf609680410396 0x18641c487d30031)))) (q (q (q (w 0xc36e4041858a 0x2adc17940038e66 0xd7c3a2405981d6 0xa4a033c72906ba) (w 0xb44097408380f6 0x1e62046c2f905fe 0x7dc45940998d2e 0x27616586bc8137)) (q (w 0x2d5c01e86210689 0x1ac1218012807b 0x1bc03a87e68027 0x216c416886480df) (w 0x65c007815a80eb 0x3e21d82690782 0x3a052c0ed0729 0x2b241298cc11962))) (q (q (w 0x187c14186c50d42 0x3fc59c400f8d8e 0x11c2ad804a814f 0x11fc3f5850300e6) (w 0x1ce0dd8b8c8097 0x2cd2025c3090095 0x53419840ab86a6 0x13dc1118c5d001a)) (q (w 0x252057c1b106a6 0x2152058c9070fd6 0x3205ec3b9062a 0x2542060c46108d2) (w 0x2040dc40c98962 0x1bc0e08435002a 0x2ec043800c802b 0x1bc0e08c61002a)))))))) (q (q (w 0x204c0358144802b 0xe741d2856080df 0x1ac2d986de81c7 0x941c240eb9266) (w 0x12c1278932804b 0x25740d480d90592 0x220c33a860d0966 0x1a6c05880470ab6)) (w 0x138423f8ce91702 0x3e625a886712a2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121),(1,8052884166304888524987180295176196),(2,123159664394264),(3,2040039),(4,1035953823477768312),(6,14631420108),(7,72845971954539516845809823),(8,132506655137832),(9,140707112654039586281339179267438393550572671693028077488646201369),(10,41210936204776179090470946564966645800),(11,1080973870121099336),(12,1085495069049020620),(13,762655693287050616750425161733),(14,1085491220154261661),(15,8412152194057900466201),(16,1365185175439756402694),(17,886396201694690895436865437737),(18,1459221259950268453),(19,16175112393),(20,5030594722125334740207542342983688),(21,125909182554232),(22,41709335863394957172044573948503031941),(23,7674638256168252833927),(24,4787215711312213236697871264686121),(25,8892393605753495486504),(26,136347025940567),(27,1117015860944183383),(29,16710942744),(30,1139543212245573684),(31,2072663),(32,132506655055912),(35,139104328917207),(36,1117024657037074519),(37,139102650998824),(38,132505580961951),(39,16980508893),(40,1085493418237730856),(41,109413689344135),(42,1117025214243020982),(44,66497856856305024539598900),(46,12684861492),(47,18135842833758628912242693),(48,10330505473188882989061),(51,65803073630516355561479434714822656004),(54,178283314408939000453610389508),(55,2089338275129462904356425829654548),(56,1117015867252473969),(57,72845344589571485041041544),(58,1135039062526328856),(59,15237447501880391680031),(60,136354811420792),(61,7379382251952721133609),(62,341684707345141593169577123084736947200041),(63,1783485376896278532),(65,283149160955990372486338690967632228679721),(68,15503966380),(69,68009641239055924328562821),(70,6287839163019852749994079937609750),(72,4605525884809369043811123131964265614845141017),(73,136352931709024),(74,1117015317564457080),(75,120960709066900),(76,119688268381867749201772610),(77,130857386434599),(78,11363757329598632009769),(80,95118494408756),(81,1085480220675416200),(82,1031445275376590981),(83,10330424396301230874632),(84,131956899324108),(85,139104395436177),(87,9335137987015400988822),(88,1139547061341577336),(89,103374594950229797806350343),(90,37782510923150869070585881),(94,74962293187207959471120504),(95,124824616366432827151122451),(96,123709689569425),(97,6937277362911205783907758458003481),(98,7564011834922329342097),(100,136353871233120),(101,1753174),(102,123706870710429),(106,3800421132487614603289),(107,14942159953224739758086),(110,1040453572331044904),(111,3813588059840100953665745122611838131057639428),(112,846774596413063205),(113,17614360255191490793514664174337335317),(115,1130529414310109317),(117,344406965854484382507577835573260010594324),(119,10537312308),(120,1117015867253129241),(121,2072801),(123,14647012049144898576388),(124,76472823200327808001482805),(134,846825948168123464490605592598),(137,3984960646211910934569),(140,1121528813736009892),(141,9150553435095270719608),(142,1040432131183206535),(143,623991299749632836744430034969),(146,1253416),(163,37780887443024900887068680),(164,1085494517279801510),(167,14698143901),(168,262463237633895815541051154436),(170,132506655129696),(175,28412966809694823700963348),(176,5030552625516973389041000359534712),(180,75564800543957035869511829),(181,53198639737299335484858408),(182,18135842811234582790307848),(183,89464237222577361268318233),(185,132506050617501),(186,107599010100150317097590829),(189,8458074322377402419131193340895253),(190,8892321532763476041876),(198,107598678058756990325628973),(199,277331515718263861816842534956),(202,2039860),(207,250085953045702788528489005064),(210,8523413684433733386406),(213,11363757328498918924313),(228,8892393596405767504012),(229,15973703895),(231,548888),(238,132506655170743),(242,125905692565544),(249,1026915284114505769),(250,1026911433608568873),(253,32702415028987521927355516847590023453765615820804),(254,20771479608898340068388040859938267161),(259,6937198167393267421107041014636569),(260,1265563178176503830),(261,990910129280098437),(263,127005338427432),(264,131407143215261),(269,15237433991081509568543),(272,1116992773346992169),(273,139104395829405),(274,1085495068914720932),(275,99135754491495030974652441),(280,287220224957082512602662354964),(282,11437373171306787676191),(285,136347495350324),(286,15637815336),(287,15637487656),(291,8449599697538193670292),(292,132506789158952),(293,69219046921740840957354132),(294,70126220951341722898841734),(295,250085952787434856848778534932),(298,132506722295991),(300,12483674284),(306,108208084695977158584754249),(307,2150190453584401461496005454520324),(309,14362271799),(310,131951932645510),(311,562197647966791730944219014152751562432537),(316,136347495350312),(319,1085494519158980808),(321,16175128798),(336,14610298719827592028177),(337,2039848),(341,9297978754047796494389),(342,11879702568),(344,2072790),(347,72845455265533977341075592),(351,31133566345106709893292054),(353,11879456808),(354,16174686248),(363,93092933377028929721114644),(367,3457034754419874204058988976873740450589384729),(371,6653244428708837631189820144926745),(374,1139543212245614780),(375,1080990367828746281),(377,846774597487591476),(380,1396149973036613654),(384,1387177408666705956),(387,16711606324),(388,1499176),(391,426024),(392,1253428),(393,12684992564),(396,124825391327875845084078121),(397,16980517053),(403,250085952787434856848308748308),(404,20771337619650504671431755893536186393),(405,10330361345906179227665),(408,932333094467485846),(410,31132533327436932286980103),(419,132506789388328),(420,1135011021691519029),(421,564567156582745544206926979124),(424,106389051217826614702506001),(427,99136086636478846428848196),(428,1842008532686258180),(432,16710696984),(438,484618917385840316845448570179328858570756),(439,8052809885368284702762095335383058),(440,1491011),(442,124825428261896389149319193),(449,16711024712),(450,1459221259950268420),(459,1026932878649892996),(468,3837386685925652897799),(469,1085495067438293168),(470,76171219011327288455700637),(472,132506654834848),(479,963883583378350214),(484,126034501659974902866935813),(492,14161658060),(494,16107044936),(495,70126147164355527891656745),(496,122060220711062),(498,16779190447),(500,1459210814321369092),(502,15053020595190753755202),(507,232759023736076106535358636052),(508,881506399244266231986032812052),(512,89464311009554755215458329),(513,18740379517029239962648584),(528,15975065032461302022161),(540,309503145738019844644566908948),(543,1499188),(549,126035128849273411609174061),(574,138555176222792),(580,123705729663118),(584,1080930438539386967),(591,1540282755446259734),(593,8449626711987856973876),(595,132503768916113),(599,1032474637598514404287347662873),(614,170159794741748499914795756004939950899208),(617,126035128804232467466305562),(631,1261025489527685125),(660,123709823778975),(663,84931208287543697500405808),(687,1035950523533221990),(690,138555176222744),(701,124825465155388385798840342),(714,250093206342352544623625445398),(749,9150634525732254580777),(754,132506654974153),(755,84628386433217748785111057),(756,9150485859658302169097),(763,13429734148748914294828),(764,9150670547930928717944),(774,9335178533160573698252),(778,1843419),(781,287234733911821991750637297705),(787,2535449769885858562826891715330068),(788,812122821762865142198591365145),(789,1080995317645164718),(795,2941239),(811,28412966809682178847457288),(844,15237433991081509568534),(847,1135044002879119384),(861,124825649627337670324174870),(874,31435871731111196889522201),(875,1751936540138848260),(876,3481897),(878,1787965337157812228),(880,1751958533056086060),(884,3514711),(885,255046176679795866753950859272),(886,3514653),(887,3547445),(893,250085952787394322802864758806),(894,3481873),(895,3514641),(896,257506036793998641153001570312),(897,1769972931565568044),(898,108211478896886720403791879),(900,117658012811350),(901,18135842811238431282331656),(902,99135754568056224505602065),(908,3514649),(909,3547417),(910,16174760113),(913,3416349),(914,262470492037476332793191841836),(915,3547421),(916,6287839163020111044943508718927876),(917,8265145769249180598430),(919,10920940888539839766533),(925,2433305),(927,3547433),(928,262472305979671133941301526556),(930,1783483730447679532),(931,14942340130748496445506),(933,1842030525603495980),(943,115154169283443240294711316),(944,138554371768461),(948,3547447),(950,15348127970173423058976),(951,15503990991),(958,3285317),(961,89464348029139843910148101),(962,108202698242201285109932073),(963,136904230830134),(967,3481929),(968,3514697),(970,126035018231867610875183154),(971,257506036793989630105254789128),(973,257506036793989633953746812936),(975,100615985537171),(978,3383639),(981,28412966863738020437475350),(990,1135039059707306038),(996,3514721),(1000,3416421),(1001,1085498367650930864),(1002,3481957),(1013,16980517069),(1023,124826092412252981700476978),(1033,13134545706772720951337),(1034,126037785180420023637155881),(1036,3416445),(1038,89464679944432381115809817),(1050,93696104915636158239940630),(1060,711652309847171095),(1063,1085491220020060320),(1066,1117012568181407864),(1099,51177326549277879107529656045695811590),(1108,136354877857879),(1111,84628017435285879810891796),(1112,16980590749),(1114,12618104422856248205331),(1130,1135039061854789718),(1131,12617996332615759814681),(1132,12685000756),(1150,72845455265533977341075596),(1155,2072798),(1161,257515709381291294091886379016),(1165,14647106643980540108804),(1196,1135043461646319713),(1215,12618009843414641926169),(1219,3383607),(1221,292172589650934328110566522900),(1224,2393557092255444932944096265420817),(1225,1540282755446104086),(1235,257522661221262924919569956886),(1237,8053653528),(1238,16980345020),(1239,1116981226327769118),(1241,881451091183166767883663024196),(1242,10268639272),(1245,84628017354219986402648089),(1246,16778977439),(1248,16779190503),(1255,31435871731111196889497625),(1260,3416373),(1262,15089733919008555704326),(1265,3383655),(1267,255046176163273525740431646761),(1269,703187724824897537175839735820),(1276,9150233644883486449693),(1278,11363716799950899028004),(1281,99135754595081671299113028),(1283,11812470845),(1284,136353804632183),(1287,16845750444),(1288,28412966809694825110355993),(1298,2924873),(1301,3456759802610970293228846808983953707041439748),(1304,1765472634030112814),(1314,812155164439587352626661474312),(1318,7674638256168252850185),(1322,89464237222577360865640473),(1332,120960373129285),(1333,1117024657372807265),(1339,12618104421206980812825),(1342,33853833920188962826453008),(1344,12685000861),(1345,16779059359),(1347,10330505459994743455761),(1349,108203214755541699262930991),(1352,72846267133972642369028230),(1356,8855401035659521876039),(1359,130857387475110),(1366,124825391327875843876003871),(1368,122608969900183),(1375,123705259655192),(1380,16175055020),(1383,1130533264211607716),(1386,12483698833),(1387,16175128753),(1394,1117018059497611305),(1395,16980304031),(1399,1139547059596656760),(1403,8053768216),(1412,10330505466592283009046),(1413,93696104730988573517668377),(1416,2072733),(1417,1135043453593198689),(1419,136905304703000),(1420,103365905473693),(1423,15200585535083281694728),(1424,252559716987521837668862312452),(1432,12618036868861837647879),(1434,132503768899729),(1435,16175055023),(1441,107598678076772488547999780),(1447,10330568511489306730504),(1448,8744747577974843482260),(1450,119687567288493311217205314),(1452,1013431975908999325),(1453,84931097580054907558871062),(1454,139104060407965),(1458,11437373172956055117849),(1460,15973752991),(1461,16174932127),(1464,1013431976714698909),(1467,10330613570575056158737),(1469,11363757332347545362452),(1471,16175055055),(1477,1712335),(1483,131957436235919),(1484,12027736547755672788998),(1487,31133418915280303409061913),(1489,107599010140683813456879657),(1490,89464237222577361335427080),(1491,120960977109061),(1494,909407),(1495,138003474841748),(1503,2072671),(1504,76171219011327288455594156),(1510,136347764326487),(1512,15237433991081509568537),(1517,89464347903039054343864345),(1519,1035941177416278183),(1520,15237474523479968129046),(1521,11363649245956354228265),(1528,14499438108649850052614),(1529,257506036793989633953746829320),(1532,9187564042126802657476),(1535,31133049917338539434254358),(1544,14905446623357811671084),(1545,402911604467305548626650698080924291088388),(1552,11363433064927097757716),(1558,11363757328497979400217),(1559,71334740861516989099909265),(1572,10330568523584068886553),(1577,35062058741003645136085011),(1584,9150598490336890331256),(1586,1117015316825890936),(1590,1117016417612955768),(1592,8892375603998564417693),(1593,2048095),(1595,6287839163020074151458660036100118),(1599,9150233644879191466009),(1601,126456051982423),(1606,1121528814003601508),(1607,9187527987483609169974),(1608,2072783),(1620,1085495618804056136),(1623,10330568516987066195975),(1624,132505580855453),(1627,1004404982089474194),(1629,108202919607636518030991401),(1631,138000991568022),(1633,8892371100950370828488),(1643,510087820219872651512143593616),(1651,136901412257846),(1656,8892344075504718160017),(1658,8117414157133615865989),(1662,1130530512345358486),(1663,8707908163813708087502),(1664,1026935627428962436),(1667,125908712800453),(1669,3468379739159299039239),(1675,11363649245956488470569),(1676,1117016417478754424),(1694,1794207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x40e0d883ad06cd 0x2041a08cb702ed 0x3b400581bf19ea 0x254407c89588017) (w 0x2142394081896a 0x191c13d82250866 0xd3c2ff81e500a2 0x1c2a028c347058a)) (q (w 0x5a41b340858d62 0x1afc3388a8104b2 0x1f4c1238cff0c42 0x25429685330bfa) (w 0x12cc1a380511592 0xd7c3924051858a 0x277421c898b066e 0x17a2076c0ff07da))) (q (q (w 0x11141ce8913166a 0x3fc345833501da 0xd3c18489010596 0x24cc48f896d04b6) (w 0x22740d1804112ca 0xcec21c41099962 0x3fc1f680ed13ba 0x15c05185e881db)) (q (w 0xe742228912822b 0x3fc345833501da 0x45413c81a30596 0x25b40848ac9012a) (w 0x219c27184e7123e 0x25742cc8cb1113a 0x220c259893300a2 0x254407c897909d2)))) (q (q (q (w 0x204020896509c2 0x14c5484051896a 0x1b140ee83e10cda 0x12cc05282210236) (w 0x82c0fa81c880a7 0x187c42a808f0c0a 0x14c36286c70d42 0x7ea029cac9069e)) (q (w 0x155417486130cb2 0x2b3c4ec89e30d86 0x1ac438987110aea 0x4ec0e981d503b2) (w 0x91c4b280cf010a 0x25b41c785fd017a 0x24cc035867f123e 0x22740d184e10966))) (q (q (w 0x20627488831962 0x10c07186d91825 0x2c2437d89130e2e 0x34c06d81db00d6) (w 0x1ce440a8bae811f 0x247c4b28c131382 0x289411340a583b6 0x3f405280e31686)) (q (w 0x34c35686b1011e 0xca404280cf01b6 0x25b4040895d03b6 0x138c273867f123e) (w 0x1384259893300d6 0x220c658889d0346 0x11403d408189d2 0x2c0518087016e))))) (q (q (q (q (w 0x115442181bf058e 0x14b429980810886 0x24cc6588053012a 0x219c02889590966) (w 0x3e44bc84e91106 0x2e25a84e112a2 0x186400c8ad70fa5 0x164c2d389650033)) (q (w 0x256425989330016 0x12d44a880f900a2 0x30bc421400b8962 0x4a424a8af6808b) (w 0x1832005c00b00a3 0x256434d804b008e 0x2544589804f12a2 0xcc2f4404b92ea))) (q (q (w 0x21540c88605036a 0x2dac0268d3d0282 0x227409d81630a6e 0x3d407f87190dda) (w 0xcf40d582310eba 0x2c05889790cfe 0x220c06c81a9058a 0x14dc00740338596)) (q (w 0x25440198278801f 0x2bba019c04b10ce 0x13e02580330446 0x14e28284f50019) (w 0x1ee051823f0fa5 0x2060258cb10065 0x21619b833b0e89 0x115405681870a91)))) (q (q (q (w 0x210c0d189330bd2 0x1d3415484b3011f 0x1bf43e68b350dc2 0xcec38b871b06be) (w 0x4d44c58333066e 0x18b44b6800b0872 0x259434580ff0346 0x2144fe40a38082)) (q (w 0x23c1af82a904ba 0x261c37e87cd1616 0x1c4438b871b13b2 0x25b44218b770e26) (w 0x21649980ff0cfe 0x2cdc310807b0129 0x2141628b351502 0xcd45f886dd0e9e))) (q (q (w 0x36c06984b31266 0x18b448f800b0146 0x259434581a30596 0x219c040889d0082) (w 0x25e4019804b12a2 0xe5a019c279009e 0x2d7404b88b1005a 0x88c283835305da)) (q (w 0x88409080ae805b 0x1f345df85488083 0x1ac229813b0e36 0x22740d1800b1266) (w 0x25e406c84b315ce 0x12e4a889750d9e 0x25e40258b111105 0x254443389750d9e)))))) (q (q (q (q (q (w 0xe7c36b404b8066 0x99c3f2818f0b02 0x25942fb81430b4e 0x3c0ee840b113a) (w 0x2404359895d08fe 0x198c16781db03b2 0x58c0b386590cbe 0xcf40d58c2d16f6)) (q (w 0x308405889790cfe 0x1c8c4ec881913c6 0x1ac09d87130e22 0x247c4b6800b1266) (w 0x12cc06c81a90c5a 0x2544019804b1106 0x68c075400f90ce 0xbb444e80cf12ba))) (q (q (w 0xd4c020802d0a0e 0x12c019895110ce 0x1414018402d801e 0x341c67f800d0c7a) (w 0x1b1c33486a10c3e 0xcc56485ff0d8a 0x112018c04b001e 0x17f41c7844308aa)) (q (w 0x143404a85490a0a 0x68c499800b0062 0x12c0078cb1113a 0x1c6c3e6895110ce) (w 0x1c2c35783f88063 0xc44ae81db0b66 0x4ec38989d90fa2 0x68c019893300d6)))) (q (q (q (w 0x12c0078cb1113a 0x2dfa020c95110ce 0x2f7c65f40458a66 0x92a027c3e10d8a) (w 0x11402780950a5a 0x3d407f890103ba 0x24cc01980311612 0x3c658889d0346)) (q (w 0xc64a888670096 0x115436e804307a5 0x29542258a7d0e8a 0x1e3c180816f174a) (w 0x1c4c38b89d90db2 0x10e2d981db00d6 0x1f2405681850a91 0x11545d2873d0dfe))) (q (q (w 0xdf428880e2808b 0x304c38683d30a92 0x1d7436c878f0f92 0x11415083010eb6) (w 0x34c0d1806b08aa 0x3f419485b303b6 0x176a022c0db01ee 0x2a0463883e519fa)) (q (w 0x11442182c7166a 0x24040218b0901ea 0x34c018895d0652 0x68c02080cf01b6) (w 0xb44bc8cb1113a 0xcc48f896d0016 0x24cc007804b0c5a 0x12c4259886712a2))))) (q (q (q (q (w 0x1114501400b80a2 0xb6013895c801f 0x24d2005c4b50015 0x1b6452a4017802e) (w 0xdfc12f871704ce 0x1c2c3cd813b049e 0xc603581db00de 0x210c2f481a70265)) (q (w 0x1065e689428067 0xac42a40438016 0x37410886c6808b 0x146c44e404b8386) (w 0x1ba400d80de809f 0x1d8c3b389d90e32 0x4741368bae8037 0x2a0c294866d081a))) (q (q (w 0xb8c5ed40518152 0x1ac38d873f026e 0x154c30a80c080df 0x51c21c85e90332) (w 0x250c08382cb01b2 0x7f44ae407b8016 0x220c054804b0056 0x2c4a1896d00f6)) (q (w 0x189a03dc93312ea 0x16c1e7408181b2 0x27400181df004a 0x1bbc3c7806113fa) (w 0x1df43d687a90e36 0x1ed43d9849f0dc2 0x13ac1cd84470f62 0x2d9411a82870e82)))) (q (q (q (w 0xb2c33f801b05fe 0x332001c1070102 0x9342c8823d0c4a 0xb7c5908039077e) (w 0x1845bd835f01a6 0x7dc2aa8b65046a 0x1e543b4871b0dde 0x132c3d687a70f56)) (q (w 0x204441800314ee 0x149c636889d07f6 0x41c03d850d0a56 0x247c4808a090596) (w 0x24cc4ba894312da 0x13844b2867f0016 0x126c314400392a2 0x12bc0b6819f0f1a))) (q (q (w 0x76c2dc806b01b2 0x1d04028804e8037 0x1144ae801b1106 0x24cc4b6891f0992) (w 0x1dbc30a830909c2 0x25444b280a907f6 0x25d40058943006a 0x210c153819e804b)) (q (w 0x14a40158c6112ba 0xfdc44e403992ea 0x2c4a180d90072 0x257201cc93300d6) (w 0x5b40ed804f8056 0x16e00589430202 0x1b145b8840d175d 0x4e439d8c12810b))))))) (q (q (q (q (q (q (w 0x20a047c06b1a16 0x3140438363005e 0x23c0d088430182 0x22c015895d03b6) (w 0x16c06780db01a6 0x70c028889d0202 0x9401cc0391106 0x1dbc054806b0b72)) (q (w 0xc17a83090c2a 0x25944338933123e 0x1ac435586ad09c2 0x2c4a1803512a2) (w 0x3462001c04312ea 0x2c26240258ede 0x1c444ec826e80b7 0x25b402588af0e26))) (q (q (w 0x12e480800b1286 0x33c0bf84130151 0x70c025cb710096 0x24cc286805b09fa) (w 0x220c19b833310ce 0x3b202dc043067a 0x342c01484790736 0x210c2f481a11322)) (q (w 0x2824499896d123e 0x2c4a18901020e 0x31b41fd852b113a 0x88416180148107) (w 0x31b404180c501ca 0x560e188670a42 0x12e27e81c30096 0xb8c0628c7f011d)))) (q (q (q (w 0x22e06780db01a6 0x143402d802500f5 0x25444b2804310ce 0x25d40058943006a) (w 0xefc54f405b9202 0x1894159820f005e 0x21c4ae8a8103fa 0x204441802b002a)) (q (w 0x20c44e81c718c2 0x14ac293852118da 0x25d44b6802500f6 0x219c48081071266) (w 0x220a00ac00b1286 0xccc19e83370096 0x10c499805b002a 0x25d401a895112ca))) (q (q (w 0x56005894310ce 0x1d7c44180cf0109 0x254433f86b30036 0x16e40058943006a) (w 0x17bc28686c50d2a 0x4043cb401b83b6 0x33444e80cf053e 0xcf44418051010a)) (q (w 0x1144ae81db0036 0x185428686c70c4a 0x1ac3b78d190152 0x25444b283090b72) (w 0x25d40058943006a 0x250c48f80388037 0x185417a89650016 0x16e4433806b1a32))))) (q (q (q (q (w 0x13a012c93312ea 0x264c0458933064e 0xa7c080806f0f5a 0x70c0288367113a) (w 0x94199833d1106 0xc2468c85b90036 0xbd44338933123e 0x25444b280a90ede)) (q (w 0x25d40058943006a 0xe0218003002a 0xb9c0b581710691 0x1e2c063812706ce) (w 0x1aec2448193055a 0x2e2c3098b970c56 0x22744d7852916d2 0xe842bc80430d4e))) (q (q (w 0x35408389750b3e 0xc49988671202 0x564a8800b1286 0x2e2c1b382c308e9) (w 0x1aec3ab81aa8037 0x2da427e86131106 0xe84021889d002a 0xb2c49980030b3e)) (q (w 0x25444338901020e 0x25d40058943006a 0x33c5d38c60804b 0x1e2c5bd82e706ae) (w 0x1b1c30986bb0eae 0x70c27e8b590886 0x167c1d080811106 0x250c083893312ea)))) (q (q (q (w 0xfec00d402f8016 0x220c39281c316b2 0xccc19e83370676 0x9428c851b005e) (w 0x10c4b6891f0a1a 0xe844e7820301aa 0xc499859f10ce 0x250c01a89511202)) (q (w 0x5200dc9750016 0x220c27e889d0a56 0x4343d686ef0356 0x219c00181070036) (w 0x254448082cb0086 0x25d40058943006a 0xac0ef895c802b 0xbc11a8c6d0e8a))) (q (q (w 0x27f406986dd002a 0x6fc1b3833316f6 0x6ac17388830586 0x1c6c377878f00c2) (w 0x4343d687a90ed2 0x247c01a89510036 0xb2c021867f12da 0x80c1d480d5020e)) (q (w 0x2c4a183a1139e 0x24cc4ba859f10ce 0x1c200ac9010006 0x56a00dc9750016) (w 0x26bc2448193022e 0x1a8c30a853d113a 0x2b5452640258d8a 0xcc09981c70182)))))) (q (q (q (q (q (w 0x4040cd86bb0e22 0xe8444180d9004a 0x1854499800b1286 0x1b1c30986c50d46) (w 0x1cfc5d2895c804b 0x11d43c982a70012 0x31845c583d31086 0x70c5ac806b0886)) (q (w 0x1b1c5cb80250612 0x250c1d0857910ce 0x24cc4ba859f0016 0x54001801b0c2a) (w 0x25745d18308804b 0x81c3d387d10012 0x14342958c6d113a 0x10c433801b004a))) (q (q (w 0x25d4001800b0af2 0x1244a14003802a 0x12e400140098016 0xf7a001c00912a2) (w 0x2f8200aca0f01ce 0x2dea00dc7110cca 0x4dc38989d9140e 0x51c00d8136804b)) (q (w 0x250c06c830900d6 0x6e433800b1266 0x2dac68c84670a51 0x2dac69e8855098a) (w 0x1312017c00b0006 0xd600580338a7a 0x335a01cc27f12b9 0xb1c38e814d0662)))) (q (q (q (w 0x2d45e640458362 0x12600589431202 0x6c40018c7106cd 0x219c01380491106) (w 0xc162802f0492 0x12415f895c8093 0x41c0178003004e 0x2c4a188671202)) (q (w 0x126017809312ca 0xf1c65482c50205 0x2d44418003004e 0x219c01f89791202) (w 0x24c110800b1286 0xc24024c02f0092 0xdbc03f89ea8097 0x1c6437680651686))) (q (q (w 0x1d74385805f0faa 0x364616833d0eb6 0x1a040ed81a918a6 0x250c48f8043009f) (w 0x12c4b288670016 0x11407a8bf280a3 0xb1c42181ad00ca 0x1943854045853e)) (q (w 0x2ebc42180cf035a 0x14c2fc838702c2 0x2dac69e8c650d86 0xccc5408b370c42) (w 0x166c433804506ce 0x6c4013895d03b6 0x14444180030f3e 0xbc001802712ba))))) (q (q (q (q (w 0x11602589650092 0x1141e38ca904a9 0x24c001802f0092 0x261c048402f805e) (w 0x17cc06d83c8808b 0x5d41d380ed1456 0x1c1453b88b50406 0x86c2bd823512fe)) (q (w 0x1f444c387a513c6 0x68c08087130e22 0x1262ab82cb0a2a 0x1b40bd844f0ed9) (w 0x1c1425084e70be6 0x1e944f1857b0186 0x34c27781390a2a 0x68c0808049026a))) (q (q (w 0x139c1a8806c8097 0x4e428a80c31662 0x1460d1810109de 0x28ac19d81df13f9) (w 0x1da411a8b6506be 0x1d5c3e180510f5a 0x4d427780d30096 0x257434080430092)) (q (w 0x25b448f82cb004e 0x219c0d181010006 0xd41e3802f113a 0x2c4a188a912ca) (w 0x1a844e0404984f2 0x9242f283ab10aa 0x12400182c5006a 0x16541048c488093)))) (q (q (q (w 0x210a025c5150202 0x2d0c05587d90842 0x1462838b5d0bda 0x2cc44c985f3112d) (w 0x1f443d288131686 0x1a04389871113b2 0xa6c540405b83b6 0x1d841638b350c92)) (q (w 0xb1c0df80bb0172 0xcac02b884308de 0x1444bc805b0272 0x76c629804b1106) (w 0x2594013895d0d02 0x219c0d181010006 0x250c017889d0a2a 0x12401a83c70016))) (q (q (w 0x9541108048804f 0xd41e380271952 0xcf404040278006 0x33c3c78a44806b) (w 0x17a409c80250e2e 0x2d6467883d90886 0xc27e884f003a 0x220c0e189330742)) (q (w 0x2c4a18101006a 0x3cc4bc802f113a 0x76013895110ce 0x7463681150051) (w 0x220c49983a10006 0x2c4a18101006a 0x3cc4bc802f113a 0x76433802712a2)))))))) (q (q (q (q (q (q (q (w 0x34c0ba82351455 0x16643b487d101b6 0x1e9c10180250aae 0x284408a895d0f5a) (w 0x1434636802b040e 0xb2c4b6891f16b2 0x220c0e189330742 0x2c4a18101006a)) (q (w 0x210c23880f312f2 0x2274433801d0342 0xc0138951005e 0xc162896504f2) (w 0x9c4a880030022 0x35402a89648023 0x219c00589431202 0x24cc01389510006))) (q (q (w 0x1f41f2401d8022 0x213c06688550c42 0x70c27e80030c2a 0x744b2801b1106) (w 0x40400880f312f2 0x2c4a1802f113a 0x6e013895110ce 0x210c1ba87110655)) (q (w 0x25942d3801b058e 0xbc44e81010006 0x24cc433800b1286 0x76c01c401b8022) (w 0xc06c833d02da 0x250c017889d0202 0x254407989790016 0x24cc008806b004e)))) (q (q (q (w 0x692008c01b10ce 0xd3c10b83031562 0x334334866d0d46 0x1864361828306ce) (w 0x70c00e801b0006 0x9c4a880111106 0xe001801b15ae 0xe00180270125)) (q (w 0x4616581ff134d 0xa00dc4c10005 0x1434141401d936a 0x105c6808648804b) (w 0x14c42a8baf0722 0x9e36180e9029e 0x1e9434c809b093d 0x18644ae8be30eae))) (q (q (w 0x2ffc4b2802504fe 0xc18589010596 0xa600589431266 0x169c008830b1201) (w 0x250c49980030742 0x319414140118016 0x6c014402f8bca 0x2c7a00dc01d0012)) (q (w 0x1a41d085a70632 0x9fc013402988aa 0xd9c540862116d6 0x4fc03940278366) (w 0x9c4b280291086 0xd9c5408b370a1a 0x3a40a7817d10aa 0x240427084e91106))))) (q (q (q (q (w 0x250c49981b30616 0x101c1f6403596d6 0x1cbc010835902ca 0x1e4416b89fd079a) (w 0x1f8439f86ef0e4e 0x169c0ff8cbb0fc6 0x1b1c4b281410c26 0x126c29f85410322)) (q (w 0x14342878513004a 0x3d4094896d123e 0x19fc0d981110216 0xc2c480810f113a) (w 0x8600589430006 0x110c23589f90a91 0x9c2f688830c92 0x1bbc3e4881f0d66))) (q (q (w 0x1a546328d170eba 0x9fc4e0828312ba 0x19fc001861915ae 0x26435940258016) (w 0x3e1c285f7001e 0xf340c884d914d1 0x1134632885507b2 0x25b448f800f07f6)) (q (w 0x1b5c36e87770fca 0xb5c04e80cf0e5e 0x205c39b87570f16 0x169c0ff831913ce) (w 0x8401289650742 0x243168b6b006a 0x7407a891f1266 0x22740d981110216)))) (q (q (q (w 0x6c1858901021e 0x19fc001800b1286 0x12643c2400f8086 0x1d5c35489e30ffe) (w 0x345c08985570b36 0x2594016867f0596 0x10c0078009005e 0x2404504810f113a)) (q (w 0xc00589430616 0x2272007c01d0036 0x6e286851502e6 0x2b5c421802912c9) (w 0x259200ec367094e 0x227408780110762 0xc2c480801b003a 0x220c0de8009024a))) (q (q (w 0x250c4998043067a 0x3c19980030016 0x8c31b88348023 0x2dac029817c803b) (w 0x14c5a8402186ce 0x2b5c5e086470756 0x744b28ca90c32 0x2574010889d021e)) (q (w 0xf1c4a1807901d2 0xc2c5048901024a 0x220c0058003037a 0x1a9c19e83370676) (w 0xccc00880090086 0x12f40014009801e 0x134a001c00912a2 0x25e2004c5190286)))))) (q (q (q (q (q (w 0x41c47c400f81e6 0xac2008c0070076 0x41c5ad401d8016 0x2c46a40239376) (w 0x217c05a8966804b 0x8c5d6815e804f 0x167c1d0807501b2 0xc2618007004e)) (q (w 0x8c0d4869e8047 0x8e001801d004a 0x8c4bb80b5162d 0x1ef4001801d004a) (w 0xc340014023803a 0x1b3c44240238046 0x5c00e80231102 0x3541514017803a))) (q (q (w 0x24dc3c380071292 0xc00580051252 0x76402f4017802e 0x8e2618860803b) (w 0xa012c4c310b9 0xa00bc017097e 0x216200bc0170976 0xa8c001402d8e12)) (q (w 0x24d4186811e806b 0x2c06580171622 0xe60018007006a 0x5c01c8b110ac9) (w 0x1b3c00184bf0006 0xe61e383dc802f 0x252449480d50f0d 0x5c49b84bf000e)))) (q (q (q (w 0x10e01a80030016 0xbbc36a830d11fd 0x258c54c800712c6 0x2c4a08003000e) (w 0xe601a80430072 0x2c01c80170009 0x5e0018039162e 0xb2c5ff84c31091)) (q (w 0xc25d80168073 0x10e00580ca802f 0x2522024c0d519cd 0x1cac4d6404b8976) (w 0x241c18d8c910abe 0x32028c0070fd6 0x74c6468955044a 0xc0468b8b6b1a7a))) (q (q (w 0x1141378c771132 0x1c444ec8987013a 0x320c01a80170e26 0xb2c021801112c2) (w 0x116001800711f2 0x27c043846b016d 0x2dac69e8a81001a 0x68c16388991632)) (q (w 0x179c584883f0332 0x47c013887f008a 0x2c47c801100a2 0x4a400b8003000e) (w 0x4629e8043006a 0x9e00387eb023d 0x341c59b86690029 0x323c47b850d18e6))))) (q (q (q (q (w 0xdc431684cd0cae 0x3401383a100d6 0x2e7c4468b6b1a7a 0x5c021803501aa) (w 0xaac00e40158006 0x14345aa81730dba 0x31c200ec8fb06e2 0x14c010817d0d26)) (q (w 0x13c06788730362 0x169c1b888f70062 0x34f4006802711f6 0x3545cf888d16d6) (w 0xc00b8043006a 0x1e4437480128063 0x169c3f187e10dde 0x19a42aa82648027))) (q (q (w 0x346838bf8808b 0x4c0228031009f 0x5407d8105003a 0x169c0038c8306e2) (w 0x19fc35383fb11f6 0x2dac69e800d004e 0xd406a8b9f111a 0x4e00180170086)) (q (w 0x21c23588fd1501 0x6a44198873094e 0x340098199035a 0x2e7c4468b6b1a7a) (w 0x10c00b801101aa 0x1c0258011806a 0xc00880490006 0x18b41c180350086)))) (q (q (q (w 0xc1868003002e 0x13c37580248023 0x1b1448d866900c6 0xb40e7850d16aa) (w 0xec0ff80230016 0x34f400683fb0022 0x4e00b8b6b0006 0x27f401281d30231)) (q (w 0x1d5c253833313ce 0x4c01483191052 0x343f585650cfe 0xe45ff8b6b1a7a) (w 0xec1d080170596 0x44005802d0006 0x4c18688508027 0xc26180110006))) (q (q (w 0x4e00889ab006a 0x4400984bb0009 0x330a001c0030016 0x400140058ede) (w 0x25e2005c3110007 0xf2008c001096a 0x4600880470006 0x4e00880010081)) (q (w 0x11f400940158546 0x5c183811e802f 0x2c43480110196 0xc00a8013000e) (w 0x219a008c0110562 0xb2407040138002 0xbf40fc8c10802b 0xd7c3a5401785f2))))))) (q (q (q (q (q (q (w 0xfb43a3801706ba 0x2200bc2f506e2 0x4a004c47909ca 0xc18740138016) (w 0xbfc00a8400803b 0x1c4438b89870db2 0x4e400181ff0d16 0x32c444e80ff0346)) (q (w 0x12c44a880ef00d6 0x56001888300ba 0x544b285bd0031 0x1e40098933003a) (w 0x12c44a88a6b0002 0x128a00ac0010022 0x34f40068d070cd2 0xc5b589bd009a))) (q (q (w 0x1c0c1ce8a30801b 0x198c12e87850afe 0x278c36c82ff0802 0x1c5c1af835d130e) (w 0x29c20187010e22 0x25d4006889d01fe 0x540d4806b12da 0x169c0ff868b0026)) (q (w 0x7400080791266 0x72a006c0110d9e 0x259453580bd0c32 0x44a18011001a) (w 0x3600089430192 0x4a400684950065 0x4600080790026 0x444a884950009)))) (q (q (q (w 0x4c00680d512ca 0x403c8933003a 0x444a8802b0152 0x4c00680d512ca) (w 0x403c8933003a 0x14000823a800b 0x1600181950006 0x10fa006c0030329)) (q (w 0xc18940118006 0x6600182f2802b 0x2362011c00301dd 0xc1a540258006) (w 0x7e001801e804f 0x172014c0030141 0xc02c402b8006 0x250c06a89328007))) (q (q (w 0xc60008950805b 0xc00c827303e5 0x19cc002802302fe 0xac25c84fd004e) (w 0x219a001c0050386 0x44ba400b8016 0x9e1cc81488033 0x7fc17c8a8b0119)) (q (w 0x6c40104033803a 0x4a010c02b0046 0xadc012402386c2 0x7a012c4a7036a) (w 0x210a01ac01d000a 0x7401585e7166a 0x7dc01389648057 0x2f4455688d7004f))))) (q (q (q (q (w 0x227401587110f4a 0x7425f80210036 0x142e38bc08037 0x2d0c55687ce8043) (w 0x17d40eb802112ca 0x257433e86a704b6 0x26ca010c005003a 0xfa421184590b36)) (q (w 0x12842a486611732 0x1f4437487c911ae 0x8403387630ece 0x1254135896d0a2a) (w 0x210c1638023020e 0x744ae867d0f46 0x9444e4021800a 0x1e2436984e90042))) (q (q (w 0xdbc1ac88250f02 0x34406b805708de 0x13bc09a81391086 0x6a408385e7195e) (w 0x8c25f801b1106 0x9c4bf401b803a 0x1e9428a8077155a 0x17d430d4021803a)) (q (w 0x166c2ab8033031a 0x8444e802f12ca 0x278c01f89790cfa 0x1c4c38887d1130e) (w 0xdc413581070036 0x25b40118035092a 0x1400e84bf12ba 0x41ee84bf1202)))) (q (q (q (w 0x6c25f89508037 0x24ca00dc0110002 0x6c010c0010706 0x2a00dc0210972) (w 0x3c2005c001001a 0xf1c0068035092a 0x12d406a80ca8043 0x23d44a881551292)) (q (w 0x6c00580010042 0x7a005c011003a 0x86002801d01aa 0x253c248800115ed) (w 0x130c4ba40238016 0x8e00588650046 0x258c003849112e9 0x6c011801f0042))) (q (q (w 0x1400e800b129e 0x8400888fe8043 0x12f455f400b8016 0x2592010c00b0002) (w 0xf1c25d8901005a 0x1c02a4023803a 0x6c25880010046 0x6e00880210016)) (q (w 0x2c00d84bb0031 0x168400389548017 0x1400e8ae50b5a 0x1400f8030800f) (w 0x401b4019803a 0x66009800b0032 0xdf400b401b8972 0x18d41e983d50736)))))) (q (q (q (w 0x5e00e8007054a 0x1b7423d80d1017d 0x19c39481510306 0x2f6c3c181d706da) (w 0x1e3c0598017103a 0x244c387a50db2 0x1c4c38887170fa2 0x41c0358007169e)) (q (w 0x14bc5434009803a 0xd9c421829f08ae 0x22430980150052 0x26bc44e852b16d2) (w 0x282401181070012 0x25b429e80071202 0x3c4ae85ef123e 0x6c49980031106))) (q (w 0x2c00c84b11286 0x1400e80130002 0xd0022 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R u1 Z3 1),(R u1 Z3 1)⟩,Z946,(R u37 Z1909 37),Z2793⟩,⟨⟨Z284,Z3957,Z284,Z284⟩,(R u21 Z1131 21),(R u121 (R u106 Z2096 106) 121),(R u57 Z2955 57)⟩,⟨⟨Z519,Z4062,Z519,Z519⟩,(R Z1366 u28 28),Z2371,Z3399⟩,⟨Z724,Z1731,Z2618,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,Z989,Z1958,(R u127 Z2841 127)⟩,⟨⟨Z335,Z3981,Z335,Z335⟩,Z1188,(R Z2193 u44 44),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z557,Z4098,Z557,Z557⟩,(R u21 Z1449 21),(R u127 Z2411 127),Z3447⟩,⟨Z782,Z1773,Z2654,Z3690⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3913,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1038,(R u101 Z2000 101),Z2897⟩,⟨⟨(R u65 Z434 65),Z4021,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1223 96),(R u108 (R u106 Z2264 106) 108),(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨Z618,Z4129,Z618,Z618⟩,(R u96 Z1529 96),(R u64 Z2445 64),Z3517⟩,⟨Z818,Z1814,Z2676,Z3757⟩⟩,⟨⟨⟨Z156,Z3934,Z156,Z156⟩,(R u21 Z1079 21),Z2046,(R u57 Z2926 57)⟩,⟨⟨(R Z484 u42 42),Z4042,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1288,Z2329,Z3323⟩,⟨⟨Z693,Z4148,Z693,Z693⟩,(R (R Z1577 u32 32) u63 63),Z2562,Z3572⟩,⟨Z903,(R u37 Z1875 37),(R u37 (R u21 Z2716 21) 37),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,Z959,(R u37 Z1913 37),Z2797⟩,⟨⟨Z289,Z3963,Z289,Z289⟩,(R u21 Z1141 21),(R u121 Z2109 121),(R u57 Z3013 57)⟩,⟨⟨Z525,Z4083,Z525,Z525⟩,(R u96 (R u92 Z1425 92) 96),Z2375,Z3417⟩,⟨Z747,Z1750,(R Z2641 u123 123),Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3895,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1001,(R u37 Z1969 37),(R u127 Z2852 127)⟩,⟨⟨Z353,Z3993,Z353,Z353⟩,(R Z1204 u32 32),(R u108 Z2203 108),(R u64 Z3160 64)⟩,⟨⟨Z565,Z4105,Z565,Z565⟩,(R u85 Z1478 85),Z2417,Z3460⟩,⟨Z790,Z1785,Z2658,Z3721⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3919,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1050 21),Z2018,(R Z2909 u128 128)⟩,⟨⟨(R u65 Z449 65),Z4026,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1235,(R u37 Z2278 37),(R u127 (R (R Z3263 u95 95) u123 123) 127)⟩,⟨⟨(R Z644 u5 5),Z4134,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u96 Z1537 96),(R Z2457 u44 44),Z3524⟩,⟨Z825,Z1822,Z2680,Z3762⟩⟩,⟨⟨⟨Z160,Z3938,Z160,Z160⟩,(R u21 Z1086 21),Z2052,(R u121 Z2939 121)⟩,⟨⟨(R u106 Z498 106),Z4047,(R u106 Z498 106),(R u106 Z498 106)⟩,(R Z1311 u28 28),Z2345,Z3328⟩,⟨⟨Z698,Z4154,Z698,Z698⟩,Z1659,Z2573,Z3579⟩,⟨Z925,(R u37 Z1882 37),(R u101 (R u85 Z2745 85) 101),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,Z971,(R u101 Z1934 101),Z2804⟩,⟨⟨(R Z294 u69 69),Z3969,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1156 85),(R u108 (R u106 Z2156 106) 108),(R (R Z3076 u28 28) u44 44)⟩,⟨⟨Z532,Z4087,Z532,Z532⟩,(R u96 (R u92 Z1432 92) 96),Z2386,Z3432⟩,⟨(R Z773 u95 95),(R u106 Z1756 106),(R Z2646 u123 123),Z3658⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3901,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1014 u28 28),(R u101 Z1986 101),(R u64 Z2867 64)⟩,⟨⟨Z400,Z4003,Z400,Z400⟩,Z1215,(R u108 (R u106 Z2250 106) 108),(R u64 Z3174 64)⟩,⟨⟨(R Z586 u28 28),Z4110,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1496 u95 95),(R u127 Z2424 127),Z3500⟩,⟨(R u96 Z806 96),Z1797,Z2662,Z3742⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3924,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),Z2027,(R u57 Z2916 57)⟩,⟨⟨Z460,Z4031,Z460,Z460⟩,(R u57 Z1248 57),(R u37 Z2296 37),(R u64 Z3281 64)⟩,⟨⟨Z650,Z4138,Z650,Z650⟩,(R u96 Z1541 96),(R u108 Z2474 108),Z3547⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1842 u44 44),Z2686,Z3776⟩⟩,⟨⟨⟨Z174,Z3944,Z174,Z174⟩,(R u85 Z1107 85),Z2057,(R u121 Z2943 121)⟩,⟨⟨(R u106 Z505 106),Z4053,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u92 Z1326 92),Z2359,Z3341⟩,⟨⟨Z705,Z4158,Z705,Z705⟩,(R u37 (R u1 Z1678 1) 37),(R Z2589 u122 122),Z3612⟩,⟨(R Z930 u81 81),(R u101 Z1890 101),Z2765,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,Z982,(R u101 Z1938 101),(R u127 Z2837 127)⟩,⟨⟨Z331,Z3974,Z331,Z331⟩,(R u85 Z1168 85),Z2185,(R u57 Z3124 57)⟩,⟨⟨Z551,Z4092,Z551,Z551⟩,(R u96 (R u92 Z1438 92) 96),Z2395,Z3437⟩,⟨Z777,Z1765,Z2650,Z3665⟩⟩,⟨⟨⟨Z88,Z3906,Z88,Z88⟩,(R u92 Z1029 92),(R u101 Z1996 101),Z2888⟩,⟨⟨Z404,Z4013,Z404,Z404⟩,(R u96 Z1219 96),(R u108 (R u106 Z2260 106) 108),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4125,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1517,(R u127 Z2428 127),Z3509⟩,⟨(R u96 Z813 96),Z1808,Z2666,Z3752⟩⟩,⟨⟨⟨Z149,Z3930,Z149,Z149⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2034,(R u57 Z2922 57)⟩,⟨⟨Z471,Z4037,Z471,Z471⟩,(R u121 Z1271 121),(R u101 Z2311 101),Z3318⟩,⟨⟨(R Z665 u69 69),Z4143,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1546,(R u121 Z2516 121),Z3564⟩,⟨Z897,(R u108 Z1853 108),Z2693,Z3783⟩⟩,⟨⟨⟨Z186,Z3951,Z186,Z186⟩,(R u85 Z1112 85),(R u57 Z2076 57),(R u57 Z2948 57)⟩,⟨⟨Z515,Z4058,Z515,Z515⟩,(R Z1362 u28 28),(R u106 Z2366 106),Z3386⟩,⟨⟨Z720,Z4165,Z720,Z720⟩,(R u101 (R u65 Z1704 65) 101),Z2594,Z3633⟩,⟨Z941,(R u101 (R Z1904 u69 69) 101),Z2777,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R u1 Z9 1),(R u1 Z9 1)⟩,Z954,(R u37 Z1910 37),Z2794⟩,⟨⟨Z286,Z3958,Z286,Z286⟩,(R u21 Z1132 21),(R u121 (R u106 Z2100 106) 121),(R u57 Z3001 57)⟩,⟨⟨Z520,Z4063,Z520,Z520⟩,(R (R Z1393 u95 95) u123 123),(R u106 Z2372 106),Z3401⟩,⟨Z740,(R Z1734 u42 42),Z2619,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3888,(R u1 Z44 1),(R u1 Z44 1)⟩,Z990,(R u37 Z1959 37),(R u127 Z2849 127)⟩,⟨⟨Z336,Z3983,Z336,Z336⟩,Z1194,(R Z2194 u44 44),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z558,Z4099,Z558,Z558⟩,(R u21 Z1452 21),Z2412,Z3452⟩,⟨Z784,Z1774,Z2655,Z3691⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3915,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1046 21),Z2011,Z2898⟩,⟨⟨(R u65 Z437 65),Z4022,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1225 96),(R u108 (R u106 Z2265 106) 108),(R (R u127 (R (R Z3259 u95 95) u123 123) 127) u128 128)⟩,⟨⟨Z622,Z4130,Z622,Z622⟩,(R u96 Z1530 96),(R u64 Z2449 64),Z3519⟩,⟨(R u96 Z819 96),Z1815,Z2677,Z3758⟩⟩,⟨⟨⟨Z157,Z3935,Z157,Z157⟩,(R u21 Z1080 21),Z2047,(R u57 Z2927 57)⟩,⟨⟨Z491,Z4043,Z491,Z491⟩,Z1305,Z2332,Z3324⟩,⟨⟨Z694,Z4150,Z694,Z694⟩,(R u96 (R u92 Z1643 92) 96),Z2563,Z3574⟩,⟨Z906,(R u37 Z1878 37),(R u37 (R u21 Z2719 21) 37),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,Z962,(R u37 Z1915 37),Z2798⟩,⟨⟨Z291,Z3964,Z291,Z291⟩,(R u21 Z1142 21),(R u108 (R u106 Z2145 106) 108),(R u57 Z3014 57)⟩,⟨⟨Z528,Z4084,Z528,Z528⟩,(R u96 (R u92 Z1426 92) 96),Z2379,Z3424⟩,⟨Z749,(R u106 Z1752 106),(R Z2642 u123 123),Z3652⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3896,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1010 u28 28),(R u37 Z1970 37),Z2855⟩,⟨⟨Z375,Z3997,Z375,Z375⟩,(R Z1206 u32 32),(R u108 Z2205 108),(R u64 Z3161 64)⟩,⟨⟨Z566,Z4106,Z566,Z566⟩,(R u85 Z1481 85),(R u127 Z2418 127),Z3491⟩,⟨Z792,Z1787,Z2659,Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3920,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1052 21),Z2020,(R Z2910 u128 128)⟩,⟨⟨(R u65 Z450 65),Z4027,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1239 57),(R u37 Z2281 37),(R u64 Z3275 64)⟩,⟨⟨Z645,Z4135,Z645,Z645⟩,(R u96 Z1538 96),(R u108 Z2462 108),Z3525⟩,⟨(R u21 (R u1 Z836 1) 21),Z1831,Z2682,Z3763⟩⟩,⟨⟨⟨Z161,Z3940,Z161,Z161⟩,(R u85 Z1103 85),Z2053,(R u121 Z2940 121)⟩,⟨⟨Z502,Z4048,Z502,Z502⟩,(R Z1312 u28 28),(R Z2351 u42 42),Z3335⟩,⟨⟨Z700,Z4155,Z700,Z700⟩,(R u37 (R u1 Z1666 1) 37),Z2574,Z3608⟩,⟨Z927,(R u37 Z1885 37),(R u101 (R u85 Z2746 85) 101),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,(R u101 Z1935 101),Z2806⟩,⟨⟨(R Z296 u69 69),Z3971,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1158 85),(R (R u106 Z2168 106) u122 122),(R u108 (R u92 Z3098 92) 108)⟩,⟨⟨Z538,Z4088,Z538,Z538⟩,(R u96 (R u92 Z1433 92) 96),Z2387,Z3433⟩,⟨(R Z774 u95 95),Z1757,Z2647,Z3660⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3902,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1015 u28 28),(R u101 Z1987 101),(R u64 Z2874 64)⟩,⟨⟨Z401,Z4006,Z401,Z401⟩,(R u96 Z1216 96),(R u108 (R u106 Z2251 106) 108),Z3183⟩,⟨⟨(R Z587 u44 44),Z4111,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1500,(R u127 Z2425 127),Z3501⟩,⟨(R u96 Z809 96),Z1798,Z2663,Z3745⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3926,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1062 85),Z2028,(R u57 Z2917 57)⟩,⟨⟨Z462,Z4032,Z462,Z462⟩,(R u57 Z1251 57),Z2299,(R u64 (R (R Z3286 u32 32) u63 63) 64)⟩,⟨⟨Z651,Z4139,Z651,Z651⟩,(R u96 Z1542 96),(R Z2485 u128 128),Z3548⟩,⟨Z883,(R Z1843 u44 44),Z2688,Z3778⟩⟩,⟨⟨⟨Z177,Z3945,Z177,Z177⟩,(R u85 Z1108 85),Z2059,(R u121 Z2944 121)⟩,⟨⟨Z506,Z4055,Z506,Z506⟩,(R Z1339 u122 122),(R u106 Z2361 106),Z3351⟩,⟨⟨Z706,Z4159,Z706,Z706⟩,(R u101 (R u65 Z1692 65) 101),(R Z2591 u122 122),Z3613⟩,⟨(R Z932 u81 81),(R u101 Z1891 101),Z2770,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z983 u81 81),(R u101 Z1939 101),Z2838⟩,⟨⟨Z332,Z3977,Z332,Z332⟩,(R u85 Z1171 85),Z2188,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z554,Z4095,Z554,Z554⟩,(R u96 (R u92 Z1439 92) 96),Z2400,Z3439⟩,⟨Z778,Z1770,Z2651,Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3908,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u92 Z1030 92),(R u101 Z1997 101),Z2889⟩,⟨⟨Z405,Z4017,Z405,Z405⟩,Z1220,(R u108 (R u106 Z2261 106) 108),(R Z3209 u122 122)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4126,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1518,Z2430,Z3512⟩,⟨Z814,Z1810,Z2667,Z3753⟩⟩,⟨⟨⟨Z150,Z3931,Z150,Z150⟩,Z1076,Z2035,(R u57 Z2923 57)⟩,⟨⟨Z473,Z4038,Z473,Z473⟩,(R u121 Z1274 121),(R u101 Z2317 101),Z3319⟩,⟨⟨(R Z669 u69 69),Z4144,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1551,(R Z2537 u81 81),Z3568⟩,⟨Z898,Z1867,Z2697,Z3784⟩⟩,⟨⟨⟨Z191,Z3952,Z191,Z191⟩,Z1128,(R u57 Z2080 57),(R u57 Z2950 57)⟩,⟨⟨Z516,Z4059,Z516,Z516⟩,(R Z1363 u28 28),(R u106 Z2367 106),Z3390⟩,⟨Z721,Z1712,Z2604,Z3635⟩,⟨Z943,Z1905,Z2790,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,Z956,(R u37 Z1911 37),Z2795⟩,⟨⟨Z287,Z3959,Z287,Z287⟩,(R u21 Z1133 21),(R u121 Z2102 121),(R u57 Z3002 57)⟩,⟨⟨Z521,Z4079,Z521,Z521⟩,(R u96 (R u92 Z1421 92) 96),(R u106 Z2373 106),Z3412⟩,⟨Z742,(R Z1737 u42 42),Z2627,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3891,(R u1 Z45 1),(R u1 Z45 1)⟩,Z992,(R u37 Z1960 37),(R u127 Z2850 127)⟩,⟨⟨(R Z349 u69 69),Z3985,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1195,(R Z2195 u44 44),(R u121 Z3150 121)⟩,⟨⟨Z560,Z4100,Z560,Z560⟩,(R u21 Z1461 21),(R u127 Z2414 127),Z3456⟩,⟨Z786,Z1775,Z2656,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3916,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1048 21),Z2016,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z440 65),Z4024,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1226 96),(R u108 Z2274 108),(R (R u127 (R (R Z3260 u95 95) u123 123) 127) u128 128)⟩,⟨⟨Z634,Z4131,Z634,Z634⟩,Z1533,(R u64 Z2451 64),Z3521⟩,⟨(R u96 Z822 96),Z1817,Z2678,Z3759⟩⟩,⟨⟨⟨Z158,Z3936,Z158,Z158⟩,(R u21 Z1081 21),Z2049,(R u57 Z2928 57)⟩,⟨⟨(R u106 Z492 106),Z4044,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1309 u28 28),Z2339,Z3325⟩,⟨⟨Z695,Z4151,Z695,Z695⟩,(R u96 (R u92 Z1644 92) 96),Z2565,Z3577⟩,⟨Z922,(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,Z967,(R u101 Z1932 101),Z2802⟩,⟨⟨Z292,Z3965,Z292,Z292⟩,(R u21 Z1143 21),(R u108 (R u106 Z2147 106) 108),(R u57 Z3015 57)⟩,⟨⟨Z530,Z4085,Z530,Z530⟩,(R u96 (R u92 Z1427 92) 96),Z2382,Z3425⟩,⟨(R Z771 u95 95),Z1754,(R Z2644 u123 123),Z3653⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3897,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1011 u28 28),(R u37 Z1972 37),Z2859⟩,⟨⟨Z378,Z3999,Z378,Z378⟩,(R u96 Z1213 96),Z2214,(R u64 Z3172 64)⟩,⟨⟨Z567,Z4107,Z567,Z567⟩,(R u85 Z1490 85),(R u127 Z2420 127),Z3495⟩,⟨Z795,Z1788,Z2660,Z3724⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3922,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1053 21),Z2022,(R Z2911 u128 128)⟩,⟨⟨Z455,Z4028,Z455,Z455⟩,(R u57 Z1242 57),(R u37 Z2287 37),(R u64 Z3276 64)⟩,⟨⟨Z647,Z4136,Z647,Z647⟩,(R u96 Z1539 96),(R u108 Z2466 108),Z3545⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1839 u44 44),Z2684,Z3764⟩⟩,⟨⟨⟨Z164,Z3941,Z164,Z164⟩,(R u85 Z1105 85),Z2054,(R u121 Z2941 121)⟩,⟨⟨(R u106 Z503 106),Z4051,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1314 u28 28),(R u106 Z2356 106),Z3337⟩,⟨⟨Z702,Z4156,Z702,Z702⟩,(R u37 (R u1 Z1672 1) 37),Z2580,Z3610⟩,⟨Z928,(R u37 (R Z1888 u5 5) 37),Z2753,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3868,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z979,(R u101 Z1936 101),Z2812⟩,⟨⟨(R Z298 u69 69),Z3972,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1159 85),Z2170,Z3105⟩,⟨⟨Z548,Z4089,Z548,Z548⟩,(R u92 Z1435 92),Z2389,Z3434⟩,⟨(R Z775 u95 95),(R u106 Z1758 106),Z2648,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3904,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u92 Z1017 92),(R u101 Z1988 101),(R u64 Z2879 64)⟩,⟨⟨Z402,Z4009,Z402,Z402⟩,(R u96 Z1217 96),(R u108 (R u106 Z2252 106) 108),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4112,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1506,Z2426,Z3505⟩,⟨(R u96 Z811 96),Z1799,Z2664,Z3746⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3927,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1064 85),Z2029,(R u57 Z2918 57)⟩,⟨⟨Z465,Z4034,Z465,Z465⟩,(R u121 Z1265 121),(R u101 Z2304 101),(R u64 (R (R Z3287 u32 32) u63 63) 64)⟩,⟨⟨Z654,Z4141,Z654,Z654⟩,Z1544,Z2488,Z3551⟩,⟨Z894,(R Z1844 u44 44),Z2689,Z3780⟩⟩,⟨⟨⟨Z179,Z3948,Z179,Z179⟩,(R u85 Z1109 85),Z2060,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,Z1341,(R u106 Z2362 106),Z3372⟩,⟨⟨Z714,Z4162,Z714,Z714⟩,(R u101 (R u65 Z1698 65) 101),(R Z2592 u122 122),Z3620⟩,⟨(R Z933 u81 81),(R u101 Z1894 101),Z2771,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z985 u81 81),(R u101 Z1941 101),Z2839⟩,⟨⟨Z333,Z3978,Z333,Z333⟩,(R Z1180 u95 95),(R Z2191 u44 44),(R u121 Z3137 121)⟩,⟨⟨Z555,Z4096,Z555,Z555⟩,(R u92 Z1444 92),(R Z2406 u63 63),Z3445⟩,⟨Z779,Z1771,Z2652,Z3670⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3909,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1033 92),(R u101 Z1998 101),Z2891⟩,⟨⟨(R u1 Z408 1),Z4018,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1221,(R u108 (R u106 Z2262 106) 108),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u108 (R u92 Z610 92) 108),Z4127,(R u108 (R u92 Z610 92) 108),(R u108 (R u92 Z610 92) 108)⟩,Z1519,Z2435,Z3514⟩,⟨(R u96 Z815 96),Z1811,Z2674,Z3754⟩⟩,⟨⟨⟨Z151,Z3932,Z151,Z151⟩,(R u21 Z1077 21),Z2043,(R u57 Z2924 57)⟩,⟨⟨Z476,Z4040,Z476,Z476⟩,(R u121 Z1277 121),(R u101 Z2322 101),Z3321⟩,⟨⟨(R Z670 u69 69),Z4145,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1565,Z2541,Z3569⟩,⟨Z899,(R u37 Z1873 37),Z2698,Z3786⟩⟩,⟨⟨⟨Z262,Z3953,Z262,Z262⟩,Z1129,(R u57 Z2083 57),(R u57 Z2951 57)⟩,⟨⟨Z517,Z4060,Z517,Z517⟩,(R Z1364 u28 28),(R u106 Z2368 106),Z3395⟩,⟨Z722,Z1724,Z2615,Z3637⟩,⟨Z944,(R u37 Z1906 37),Z2791,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3858,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z957,(R u37 Z1912 37),Z2796⟩,⟨⟨Z288,Z3961,Z288,Z288⟩,(R u21 Z1140 21),(R u121 Z2106 121),(R u57 Z3003 57)⟩,⟨⟨Z522,Z4080,Z522,Z522⟩,(R u92 Z1424 92),(R u106 Z2374 106),Z3415⟩,⟨Z744,(R u106 Z1749 106),Z2639,Z3647⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3892,(R u65 Z62 65),(R u65 Z62 65)⟩,Z995,(R u37 Z1961 37),Z2851⟩,⟨⟨(R Z352 u69 69),Z3990,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1201,(R u108 Z2201 108),Z3158⟩,⟨⟨Z562,Z4104,Z562,Z562⟩,(R u21 Z1467 21),(R u127 Z2416 127),Z3458⟩,⟨Z788,Z1782,Z2657,Z3718⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3918,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1049 21),Z2017,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4025,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1228 96),Z2276,(R (R u127 (R (R Z3262 u95 95) u123 123) 127) u128 128)⟩,⟨⟨(R Z642 u5 5),Z4133,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1536,(R u64 Z2455 64),Z3522⟩,⟨(R u96 Z823 96),Z1818,Z2679,Z3760⟩⟩,⟨⟨⟨Z159,Z3937,Z159,Z159⟩,(R u21 Z1085 21),Z2051,(R u57 Z2929 57)⟩,⟨⟨(R u106 Z495 106),Z4046,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1310 u28 28),Z2343,Z3327⟩,⟨⟨Z697,Z4152,Z697,Z697⟩,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2567,Z3578⟩,⟨Z924,(R u37 Z1880 37),(R u101 (R u85 Z2742 85) 101),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,(R u101 Z1933 101),Z2803⟩,⟨⟨Z293,Z3968,Z293,Z293⟩,(R u21 Z1144 21),(R u108 (R u106 Z2154 106) 108),Z3052⟩,⟨⟨Z531,Z4086,Z531,Z531⟩,(R u96 (R u92 Z1431 92) 96),Z2383,Z3427⟩,⟨Z772,(R u106 Z1755 106),(R Z2645 u123 123),Z3656⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3900,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1013 u28 28),(R u101 Z1985 101),(R u64 Z2861 64)⟩,⟨⟨Z395,Z4001,Z395,Z395⟩,Z1214,(R Z2222 u123 123),(R u64 Z3173 64)⟩,⟨⟨Z576,Z4108,Z576,Z576⟩,(R u85 Z1493 85),Z2421,Z3498⟩,⟨Z805,Z1791,Z2661,Z3735⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3923,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2026,(R u57 Z2914 57)⟩,⟨⟨Z459,Z4030,Z459,Z459⟩,(R u57 Z1245 57),(R u37 Z2291 37),(R u64 Z3278 64)⟩,⟨⟨Z648,Z4137,Z648,Z648⟩,(R u96 Z1540 96),(R u108 Z2468 108),Z3546⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1840 u44 44),Z2685,Z3775⟩⟩,⟨⟨⟨Z173,Z3943,Z173,Z173⟩,(R u85 Z1106 85),Z2056,(R u121 Z2942 121)⟩,⟨⟨(R u106 Z504 106),Z4052,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u92 Z1325 92),Z2358,Z3339⟩,⟨⟨Z703,Z4157,Z703,Z703⟩,(R u37 (R u1 Z1677 1) 37),(R Z2588 u122 122),Z3611⟩,⟨Z929,(R u101 Z1889 101),Z2764,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,Z980,(R u101 Z1937 101),(R Z2830 u63 63)⟩,⟨⟨(R Z326 u5 5),Z3973,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1167 85),Z2181,(R u57 Z3111 57)⟩,⟨⟨Z550,Z4090,Z550,Z550⟩,(R u96 (R u92 Z1437 92) 96),Z2391,Z3436⟩,⟨(R Z776 u95 95),Z1761,Z2649,Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3905,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1023 92),(R u101 Z1995 101),Z2882⟩,⟨⟨Z403,Z4011,Z403,Z403⟩,Z1218,(R u108 (R u106 Z2253 106) 108),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4124,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1507,(R u127 Z2427 127),Z3508⟩,⟨Z812,Z1801,Z2665,Z3750⟩⟩,⟨⟨⟨Z141,Z3928,Z141,Z141⟩,(R u85 Z1066 85),Z2030,(R u57 Z2921 57)⟩,⟨⟨Z470,Z4036,Z470,Z470⟩,(R u121 Z1268 121),(R u101 Z2310 101),Z3317⟩,⟨⟨Z660,Z4142,Z660,Z660⟩,Z1545,(R u57 Z2490 57),Z3563⟩,⟨Z896,(R u108 Z1849 108),Z2692,Z3782⟩⟩,⟨⟨⟨Z180,Z3949,Z180,Z180⟩,(R u85 Z1111 85),Z2064,(R u57 Z2947 57)⟩,⟨⟨Z513,Z4057,Z513,Z513⟩,Z1358,Z2365,Z3375⟩,⟨⟨Z719,Z4163,Z719,Z719⟩,(R u101 (R u65 Z1703 65) 101),(R Z2593 u122 122),Z3632⟩,⟨Z936,(R u101 Z1898 101),Z2776,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z988 u81 81),Z1957,(R u127 Z2840 127)⟩,⟨⟨Z334,Z3979,Z334,Z334⟩,Z1182,(R Z2192 u44 44),(R u121 Z3138 121)⟩,⟨⟨Z556,Z4097,Z556,Z556⟩,Z1447,(R Z2408 u63 63),Z3446⟩,⟨Z781,Z1772,Z2653,Z3689⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3911,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 Z1035 92),(R u101 Z1999 101),Z2895⟩,⟨⟨Z429,Z4020,Z429,Z429⟩,(R u96 Z1222 96),(R u108 (R u106 Z2263 106) 108),(R u127 Z3251 127)⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z4128,(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,(R u96 Z1527 96),(R u64 Z2443 64),Z3515⟩,⟨(R u96 Z817 96),Z1813,Z2675,Z3756⟩⟩,⟨⟨⟨Z155,Z3933,Z155,Z155⟩,(R u21 Z1078 21),Z2045,(R u57 Z2925 57)⟩,⟨⟨(R Z481 u42 42),Z4041,(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1282 u81 81),Z2325,Z3322⟩,⟨⟨Z671,Z4146,Z671,Z671⟩,Z1570,Z2560,Z3570⟩,⟨Z901,(R u37 Z1874 37),(R u37 (R u21 Z2710 21) 37),Z3789⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3954,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1130 21),(R u121 (R u106 Z2093 106) 121),(R u57 Z2953 57)⟩,⟨⟨Z518,Z4061,Z518,Z518⟩,(R Z1365 u28 28),Z2370,Z3397⟩,⟨Z723,Z1728,Z2616,Z3639⟩,⟨Z945,(R u37 Z1908 37),Z2792,Z3833⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
