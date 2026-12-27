import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2693879 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3506545) (lf 155655) (lf 155655)) (lf 8264866511433774596240) (lf 8412670172895966150788) (lf 1062977070777794724)) (node (node (lf 42333143965709) (lf 13087506460) (lf 42333143965709) (lf 42333143965709)) (lf 1532077) (lf 6376005711) (lf 131407344877742)) (node (node (lf 117110136316053) (lf 105565196386356) (lf 117110136316053) (lf 117110136316053)) (lf 4094074901) (lf 12617996333166656897094) (lf 139105067180221)) (node (node (lf 33537319477269) (lf 16644866148) (lf 33537319477269) (lf 33537319477269)) (lf 139101174472877) (lf 9298167940976408625308) (lf 3506485))) (node (node (node (lf 78582687194285503361908741) (lf 3506557) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528894275589) (lf 8486466157489704943750) (lf 9076870067985174806694)) (node (node (lf 96217938927759) (lf 13087522846) (lf 96217938927759) (lf 96217938927759)) (lf 11879686285) (lf 1712209) (lf 1007699)) (node (node (lf 47830836371475) (lf 123158187999296) (lf 47830836371475) (lf 47830836371475)) (lf 4228276263) (lf 53332287348761) (lf 141304224751809)) (node (lf 86441664369572614550765582) (lf 516127) (lf 123710025162911) (lf 3227973))) (node (node (node (lf 10134560903) (lf 13087408144) (lf 10134560903) (lf 10134560903)) (lf 6912598055) (lf 1695949) (lf 1925227)) (node (node (lf 7674638256168252833928) (lf 1597475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 5704933395) (lf 1126035161941164210)) (node (node (lf 2214797335) (lf 15436636262) (lf 2214797335) (lf 2214797335)) (lf 8254873627) (lf 68725718605909) (lf 3514795)) (node (lf 53328528793629) (lf 141300197744817) (lf 12986944728738332016672) (lf 3539285))) (node (node (node (lf 10268778631) (lf 13087473688) (lf 10268778631) (lf 10268778631)) (lf 97318121824421) (lf 5167947789) (lf 68726792429613)) (node (node (lf 46730922074117) (lf 2031779) (lf 46730922074117) (lf 46730922074117)) (lf 97318390276241) (lf 102762974726248130400632852) (lf 17181909224)) (node (node (lf 10404369013426501148690) (lf 123159664394326) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723839311901) (lf 139103322218715) (lf 3522847)) (node (lf 123705863954589) (lf 1630403) (lf 15504023779) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (lf 319523) (lf 12027664488512300269574) (lf 56631493189671)) (node (node (lf 95118293082253) (lf 125354795368476) (lf 95118293082253) (lf 95118293082253)) (lf 1925295) (lf 7449731143) (lf 7449944145)) (node (node (lf 117110136283269) (lf 117659824472116) (lf 117110136283269) (lf 117110136283269)) (lf 103915996995733) (lf 12617996332616565440534) (lf 139104127525053)) (node (node (lf 88521223397525) (lf 16644882534) (lf 88521223397525) (lf 88521223397525)) (lf 139100905971869) (lf 53332690001999) (lf 3522871))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (lf 99517145063557) (lf 14027382921) (lf 7047274537)) (node (node (lf 927837190414786694) (lf 125354929586206) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906218149) (lf 6510223377) (lf 679987)) (node (node (lf 87421443301523) (lf 15772155968) (lf 87421443301523) (lf 87421443301523)) (lf 532533) (lf 8255135771) (lf 141304157438144)) (node (lf 105014032031887) (lf 105565935583390) (lf 1008928926708973774) (lf 3342663))) (node (node (node (lf 11208351879) (lf 126453501706256) (lf 11208351879) (lf 11208351879)) (lf 127005338443943) (lf 1695939) (lf 1007723)) (node (node (lf 10134659219) (lf 14362001443) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 14698586323) (lf 7852564565)) (node (node (lf 84122774184073) (lf 2031683) (lf 84122774184073) (lf 84122774184073)) (lf 16845889723) (lf 68725987057749) (lf 3211535)) (node (lf 53330676293663) (lf 141300197728417) (lf 141302345490641) (lf 3473751))) (node (node (node (lf 9731907717) (lf 125354526933016) (lf 9731907717) (lf 9731907717)) (lf 128104984289445) (lf 14832771277) (lf 1067481769849749676)) (node (node (lf 83417800140907063963435012) (lf 105564391079976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 797232803100295312) (lf 121510330671253) (lf 8389615675)) (node (node (lf 120409073885339) (lf 15772336214) (lf 120409073885339) (lf 120409073885339)) (lf 68723570745373) (lf 123709890928845) (lf 3424553)) (node (lf 106113677910161) (lf 55531042086981) (lf 55531981545509) (lf 3359079)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (lf 1368227) (lf 13893165191) (lf 13208364209916567142438)) (node (node (lf 918828892453707908) (lf 16644276252) (lf 918828892453707908) (lf 918828892453707908)) (lf 1417261) (lf 14027448519) (lf 1657385143260282928)) (node (node (lf 7822230220957683957892) (lf 12080472116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103366241173652) (lf 1108007568553951430) (lf 1139548160517701820)) (node (node (lf 121508719730837) (lf 16912449643) (lf 121508719730837) (lf 121508719730837)) (lf 9298010295745849426076) (lf 6510338079) (lf 3178813))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (lf 125906229502117) (lf 15638077577) (lf 128108608659625)) (node (node (lf 44531361882121) (lf 16644292638) (lf 44531361882121) (lf 44531361882121)) (lf 1433647) (lf 15101206733) (lf 2023635)) (node (node (lf 118207768879239) (lf 14228676692) (lf 118207768879239) (lf 118207768879239)) (lf 532505) (lf 14832853147) (lf 3187075)) (node (lf 8191210140627843104918) (lf 35738356260913) (lf 53332690051153) (lf 3260747))) (node (node (node (lf 13356032135) (lf 85772107743256) (lf 13356032135) (lf 13356032135)) (lf 1035923583082487970) (lf 1925339) (lf 2056427)) (node (node (lf 12013723795) (lf 15301640227) (lf 12013723795) (lf 12013723795)) (lf 4362477609) (lf 8043744303020015894674) (lf 16712130775)) (node (node (lf 84122707067016) (lf 117661971955796) (lf 84122707067016) (lf 84122707067016)) (lf 68723839311931) (lf 68725987057693) (lf 3522835)) (node (lf 53328528777233) (lf 1153027620231151776) (lf 141302345375905) (lf 3277149))) (node (node (node (lf 92919001391241) (lf 16644243480) (lf 92919001391241) (lf 92919001391241)) (lf 1044931881915957412) (lf 15906480325) (lf 7449927759)) (node (node (lf 99516339626131) (lf 117659019165736) (lf 99516339626131) (lf 99516339626131)) (lf 3557187603) (lf 990909030104334484) (lf 16980598971)) (node (node (lf 837756402579759250) (lf 126458870415456) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472891) (lf 139103322218653) (lf 3309867)) (node (lf 123705863938201) (lf 14295867589) (lf 107598678076773038304034852) (lf 3506535)))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (lf 55528357437477) (lf 127008023109831) (lf 9076870068535266394278)) (node (node (lf 43432789811215) (lf 92369580261406) (lf 43432789811215) (lf 43432789811215)) (lf 7315365933) (lf 16040714439) (lf 958563)) (node (node (lf 2080579607) (lf 12885450816) (lf 2080579607) (lf 2080579607)) (lf 417831) (lf 1108007568553853078) (lf 210014908956734)) (node (lf 8117414157133615890572) (lf 4362592287) (lf 6375989279) (lf 3473729))) (node (node (node (lf 2617368583) (lf 10939924496) (lf 2617368583) (lf 2617368583)) (lf 8412490009117514285188) (lf 127556637982856) (lf 16712016101)) (node (node (lf 7674566190327676371080) (lf 12080021539) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819243183) (lf 1008921229322190992) (lf 2056371)) (node (node (lf 963853893275631750) (lf 15033983072) (lf 963853893275631750) (lf 963853893275631750)) (lf 1405158271601672216) (lf 1810525) (lf 3375365)) (node (lf 1318945) (lf 11806208975238779502624) (lf 12986944728738600517712) (lf 3391829))) (node (node (node (lf 13745036271621) (lf 92369177608216) (lf 13745036271621) (lf 13745036271621)) (lf 3288670247) (lf 6241787981) (lf 7315693613)) (node (node (lf 46730922074131) (lf 1925155) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783081) (lf 51133264076869) (lf 140754200477928)) (node (node (lf 17044376608787) (lf 14227955796) (lf 17044376608787) (lf 17044376608787)) (lf 35738221977629) (lf 68725718491165) (lf 3277083)) (node (lf 53330676293649) (lf 581699) (lf 1153045214564843680) (lf 3473761))) (node (node (node (lf 6198790635083801870468) (lf 10940022812) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 483373) (lf 15906480269) (lf 7449927759)) (node (node (lf 99516339658901) (lf 11275165736) (lf 99516339658901) (lf 99516339658901)) (lf 12550824083) (lf 48934106587207) (lf 14020088513050675347516)) (node (node (lf 981886983952621714) (lf 138553498501216) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557138605) (lf 8265136760400524181660) (lf 3326257)) (node (lf 123705863905425) (lf 14295801989) (lf 1062977070778040516) (lf 3408241))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539313) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8265006124671624773776) (lf 1630279) (lf 1892455)) (node (node (lf 42334217805837) (lf 116558702215196) (lf 42334217805837) (lf 42334217805837)) (lf 1925293) (lf 7449747535) (lf 131407344681134)) (node (node (lf 99516339626117) (lf 12080144436) (lf 99516339626117) (lf 99516339626117)) (lf 3557072917) (lf 12617996333166656897046) (lf 141304224653533)) (node (node (lf 51131384602653) (lf 138553766936676) (lf 51131384602653) (lf 51131384602653)) (lf 139101174472861) (lf 1826911) (lf 3522869))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (lf 88253503491431971867082756) (lf 15637995717) (lf 1908841)) (node (node (lf 113810124972175) (lf 116558836432926) (lf 113810124972175) (lf 113810124972175)) (lf 15906250925) (lf 6510223439) (lf 1007667)) (node (node (lf 5838659603) (lf 125357211287616) (lf 5838659603) (lf 5838659603)) (lf 4228276247) (lf 53332287332377) (lf 141304224555201)) (node (lf 86441664369572064459407374) (lf 106115691405471) (lf 123710025097375) (lf 3293509))) (node (node (node (lf 11208302727) (lf 116557896908816) (lf 11208302727) (lf 11208302727)) (lf 6912532487) (lf 1679555) (lf 893035)) (node (node (lf 1204243) (lf 1597603) (lf 1204243) (lf 1204243)) (lf 12819226767) (lf 6107619411) (lf 8389566565)) (node (node (lf 2214797333) (lf 1925187) (lf 2214797333) (lf 2214797333)) (lf 12819341499) (lf 51133398294557) (lf 3547567)) (node (lf 53328528793625) (lf 141300197744801) (lf 12986944727638820388896) (lf 3359063))) (node (node (node (lf 11342520455) (lf 116558433779736) (lf 11342520455) (lf 11342520455)) (lf 92919941079177) (lf 7315628109) (lf 139104127590605)) (node (node (lf 46731190509573) (lf 16912449571) (lf 46731190509573) (lf 46731190509573)) (lf 106114751766673) (lf 102762974708232082422267924) (lf 2056315)) (node (node (lf 87421711769747) (lf 125358687682646) (lf 87421711769747) (lf 87421711769747)) (lf 33538661785629) (lf 139103053766869) (lf 3178789)) (node (lf 88521357598865) (lf 1728707) (lf 8634112179769926238370) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3473779) (lf 1597573) (lf 1597573)) (lf 417827) (lf 12027736546106338197510) (lf 13208364209916567371846)) (node (node (lf 112710479126669) (lf 126454307012636) (lf 112710479126669) (lf 112710479126669)) (lf 1532067) (lf 5302181903) (lf 7449944113)) (node (node (lf 6641530511650192507012) (lf 123157382692916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 99517816152213) (lf 122609976631495) (lf 1153060609606910172)) (node (node (lf 103914654638235) (lf 138553901154406) (lf 103914654638235) (lf 103914654638235)) (lf 139100905906333) (lf 6510338135) (lf 3227961))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (lf 125906229469349) (lf 15637995657) (lf 7047258153)) (node (node (lf 927837191354318991) (lf 126454441230366) (lf 927837191354318991) (lf 927837191354318991)) (lf 15906349229) (lf 15101206735) (lf 13651140117477859147826)) (node (node (lf 118207768879251) (lf 16644571200) (lf 118207768879251) (lf 118207768879251)) (lf 434217) (lf 104576584825608357357961242) (lf 141303889002688)) (node (lf 105014031999119) (lf 105565935485086) (lf 1008928926708908190) (lf 3162443))) (node (node (node (lf 13355835527) (lf 15771762704) (lf 13355835527) (lf 13355835527)) (lf 127004935774343) (lf 1794255) (lf 1941739)) (node (node (lf 10403094675) (lf 14362632278) (lf 10403094675) (lf 10403094675)) (lf 3288719401) (lf 14295916691) (lf 7852564533)) (node (node (lf 720660063086346376) (lf 2031811) (lf 720660063086346376) (lf 720660063086346376)) (lf 9224227824150620029082) (lf 53332555767837) (lf 3522833)) (node (lf 35736342732825) (lf 141300197630113) (lf 141302345490593) (lf 3490135))) (node (node (node (lf 92919001325701) (lf 126454038577176) (lf 92919001325701) (lf 92919001325701)) (lf 128104447385737) (lf 15906513101) (lf 1135037413930401964)) (node (node (lf 86321931657363) (lf 11274838056) (lf 86321931657363) (lf 86321931657363)) (lf 864788446912544912) (lf 120960574963908) (lf 1007707)) (node (node (lf 102815008776339) (lf 16644751446) (lf 102815008776339) (lf 102815008776339)) (lf 95507501207548606221221916) (lf 139103322218709) (lf 3162411)) (node (lf 123708011454623) (lf 55531042021381) (lf 107598678076773038304280644) (lf 3408231)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 1466531) (lf 15503909063) (lf 13208364209366475784230)) (node (node (lf 1171471) (lf 138548935098396) (lf 1171471) (lf 1171471)) (lf 3288703013) (lf 14966989007) (lf 1657385142991847472)) (node (node (lf 7822230220957885309060) (lf 15772057652) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 99517749035156) (lf 999917328870719638) (lf 1153060608667254972)) (node (node (lf 6936696433977169445004) (lf 16913358972) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1564735) (lf 6376087639) (lf 3350935))) (node (node (node (lf 13221798021) (lf 83572547584016) (lf 13221798021) (lf 13221798021)) (lf 125905692565637) (lf 127557309087940) (lf 16712016103)) (node (node (lf 82209907429036952849055752) (lf 138549069316126) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3154436111) (lf 14027432081) (lf 2023603)) (node (node (lf 118208171532435) (lf 14362001475) (lf 118208171532435) (lf 118208171532435)) (lf 335897) (lf 14967070931) (lf 3227907)) (node (lf 8191210140627843104910) (lf 4362575921) (lf 53332555800657) (lf 3293515))) (node (node (node (lf 7305658333200028598407) (lf 86871619387416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1035923583015338118) (lf 1053962173398220994) (lf 1941613)) (node (node (lf 14161207443) (lf 15302156388) (lf 14161207443) (lf 14161207443)) (lf 3288670225) (lf 1744981) (lf 16577781975)) (node (node (lf 87971199107208) (lf 123159530176596) (lf 87971199107208) (lf 87971199107208)) (lf 33539064504349) (lf 68725718556749) (lf 3178773)) (node (lf 53330676293661) (lf 1153027620231053472) (lf 1153045214564942032) (lf 3318163))) (node (node (node (lf 10268844169) (lf 138548666662936) (lf 10268844169) (lf 10268844169)) (lf 1044928033423917192) (lf 13758931085) (lf 7449927727)) (node (node (lf 117108525670547) (lf 123156577386536) (lf 117108525670547) (lf 117108525670547)) (lf 483379) (lf 120960574849172) (lf 2072701)) (node (node (lf 981871590655615122) (lf 15033262176) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665309) (lf 139103053717709) (lf 3326251)) (node (lf 106113677893777) (lf 15369609413) (lf 130307766132933) (lf 3539303)))) (node (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (lf 55528894308389) (lf 118211393151111) (lf 8781695141208057757862)) (node (node (lf 9961593105863934074886) (lf 98966650126366) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 90673421238059478307602444) (lf 16040845519) (lf 958547)) (node (node (lf 1677910023) (lf 13087801408) (lf 1677910023) (lf 1677910023)) (lf 516135) (lf 9076798001593970114710) (lf 210014103650366)) (node (lf 1302559) (lf 516155) (lf 123710025195735) (lf 3522881))) (node (node (node (lf 4764917767) (lf 92368640737296) (lf 4764917767) (lf 4764917767)) (lf 8412526040113556504708) (lf 127557309087880) (lf 136904835899561)) (node (node (lf 7674638247921714299016) (lf 12080930868) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702671) (lf 1728595) (lf 1859795)) (node (node (lf 963857191810515078) (lf 15301640259) (lf 963857191810515078) (lf 963857191810515078)) (lf 4228358203) (lf 53332555817045) (lf 3391749)) (node (lf 18144022470681) (lf 106115691421873) (lf 106389051217826615441096736) (lf 3424597))) (node (node (node (lf 84122371432583) (lf 98966247473176) (lf 84122371432583) (lf 84122371432583)) (lf 2751782921) (lf 7315529805) (lf 8389501005)) (node (node (lf 46731190509587) (lf 1335403) (lf 46731190509587) (lf 46731190509587)) (lf 97318524493969) (lf 51132995510293) (lf 140754200477928)) (node (node (lf 32437673631771) (lf 15772319828) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311925) (lf 105181121531399715726917660) (lf 3326235)) (node (lf 88521357631641) (lf 680003) (lf 1153045214430625952) (lf 3490145))) (node (node (node (lf 1155085) (lf 92369446043676) (lf 1155085) (lf 1155085)) (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 7449927727)) (node (node (lf 117108525703317) (lf 15771959336) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 52232775721031) (lf 14020088513050675216444)) (node (node (lf 1286173) (lf 126459138850916) (lf 1286173) (lf 1286173)) (lf 106115557138589) (lf 9298167940976811344028) (lf 3375413)) (node (lf 123708011454617) (lf 15369543813) (lf 1062977070778040484) (lf 3441009))))) (node (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (lf 1335331) (lf 56630687948871) (lf 57731273482279)) (node (node (lf 9887797121270329483268) (lf 117658213859356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433763) (lf 5436465167) (lf 7449976937)) (node (node (lf 117108525670533) (lf 13087703092) (lf 117108525670533) (lf 117108525670533)) (lf 93091568025196665124454420) (lf 12617969311018801217558) (lf 141304224653501)) (node (node (lf 85837127663781805736280084) (lf 15435915366) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103915996946589) (lf 53332690034775) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 13356277897) (lf 7047274597)) (node (node (lf 96217938911367) (lf 117658348077086) (lf 96217938911367) (lf 96217938911367)) (lf 12684992677) (lf 6510223437) (lf 811091)) (node (node (lf 5838725143) (lf 126456722931776) (lf 5838725143) (lf 5838725143)) (lf 4228177943) (lf 1794139) (lf 141303956119745)) (node (lf 88521357615255) (lf 106115691307167) (lf 122610245099679) (lf 3211591))) (node (node (node (lf 13355786375) (lf 117657408552976) (lf 13355786375) (lf 13355786375)) (lf 88859811084653856798556166) (lf 1794253) (lf 909419)) (node (node (lf 1543675923) (lf 14227767331) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 5839151123) (lf 8389566549)) (node (node (lf 84628054144109948558278664) (lf 1597547) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12685107355) (lf 68725718605853) (lf 3383707)) (node (lf 35736342749201) (lf 106115557105825) (lf 141302345490653) (lf 3408215))) (node (node (node (lf 84122371432581) (lf 117657945423896) (lf 84122371432581) (lf 84122371432581)) (lf 128104984289447) (lf 7315496973) (lf 139104127590573)) (node (node (lf 46732801187861) (lf 16912769148) (lf 46732801187861) (lf 46732801187861)) (lf 106114751733905) (lf 102762974726246480931749908) (lf 1024123)) (node (node (lf 102815008792731) (lf 126458199326806) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810925) (lf 121510733455517) (lf 3227941)) (node (lf 106113677910169) (lf 1859779) (lf 1876069) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (lf 811043) (lf 14430101703) (lf 13208364209916567371814)) (node (node (lf 918828891648401540) (lf 10469859356) (lf 918828891648401540) (lf 918828891648401540)) (lf 1925307) (lf 7449862223) (lf 1657385143260479568)) (node (node (lf 7822122132367603810436) (lf 125356405981236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103915996881045) (lf 122609976533143) (lf 1153060609606910140)) (node (node (lf 121508719763613) (lf 2031723) (lf 121508719763613) (lf 121508719763613)) (lf 7084401006900703232156) (lf 53332690001951) (lf 3309881))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (lf 125905424130181) (lf 15638077637) (lf 136904835916005)) (node (node (lf 927837191354310790) (lf 10604077086) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906218125) (lf 14027448465) (lf 2056439)) (node (node (lf 87421443301511) (lf 138551351017536) (lf 87421443301511) (lf 87421443301511)) (lf 434201) (lf 14967087323) (lf 1157563659344150720)) (node (lf 7010483411371519295630) (lf 105015844126878) (lf 1004422578034032798) (lf 3195211))) (node (node (node (lf 11208417415) (lf 16644177936) (lf 11208417415) (lf 11208417415)) (lf 127005338427527) (lf 1925327) (lf 1958123)) (node (node (lf 14161191059) (lf 15033172003) (lf 14161191059) (lf 14161191059)) (lf 3288703017) (lf 14698602707) (lf 7852433461)) (node (node (lf 720660063086346376) (lf 16912449603) (lf 720660063086346376) (lf 720660063086346376)) (lf 1548349) (lf 68725987057741) (lf 3424531)) (node (lf 53328528777241) (lf 869299194305052832) (lf 141302345474257) (lf 3539287))) (node (node (node (lf 10268778629) (lf 10201423896) (lf 10268778629) (lf 10268778629)) (lf 128104984289417) (lf 14027432077) (lf 1957999)) (node (node (lf 99516071190675) (lf 13087604776) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 120960574963860) (lf 1007675)) (node (node (lf 120407194820755) (lf 138552827412566) (lf 120407194820755) (lf 120407194820755)) (lf 106115557187765) (lf 123709890928797) (lf 3195179)) (node (lf 88521223381137) (lf 11953868503918561476612) (lf 107598678076773038304280612) (lf 3424615)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 1859747) (lf 14430036103) (lf 128108608413863)) (node (node (lf 17043571204103) (lf 10603487262) (lf 17043571204103) (lf 17043571204103)) (lf 4094042157) (lf 16040730831) (lf 1657384043480219696)) (node (node (lf 1237015) (lf 16644472884) (lf 1237015) (lf 1237015)) (lf 846776247694688404) (lf 1108007568553951382) (lf 210014909087838)) (node (node (lf 8117414157133615939732) (lf 16913465468) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362592287) (lf 6376054863) (lf 3375425))) (node (node (node (lf 7231862348606289805445) (lf 85771570872336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229436549) (lf 114362498449544) (lf 136904835915945)) (node (node (lf 114910844690577) (lf 11274616867) (lf 114910844690577) (lf 114910844690577)) (lf 7449600047) (lf 123709085556881) (lf 2056419)) (node (node (lf 118208171532423) (lf 14362894422) (lf 118208171532423) (lf 118208171532423)) (lf 4362510361) (lf 14967070875) (lf 3326211)) (node (lf 8191210140627843072142) (lf 4362575905) (lf 53332555735073) (lf 3342667))) (node (node (node (lf 1122313) (lf 10200834072) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 1679437) (lf 8389501029)) (node (node (lf 7748434236364146507923) (lf 15435874339) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362477585) (lf 51133264076883) (lf 136356019618006)) (node (node (lf 87971199090824) (lf 125358553464916) (lf 87971199090824) (lf 87971199090824)) (lf 68723570860085) (lf 51132995575837) (lf 3375385)) (node (lf 53328528744465) (lf 1153027620096835744) (lf 1013431976714698912) (lf 3375457))) (node (node (node (lf 11342585993) (lf 86871887822876) (lf 11342585993) (lf 11342585993)) (lf 1044931881915957384) (lf 15906611405) (lf 909391)) (node (node (lf 117110136283283) (lf 125355600674856) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 1761367) (lf 68726792364093)) (node (node (lf 981886983952629915) (lf 15772418144) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100906021045) (lf 121510330736797) (lf 3506477)) (node (lf 123708011454621) (lf 13758931077) (lf 130307766132901) (lf 3285391)))) (node (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (lf 55528088969221) (lf 127007486173319) (lf 9076843046387410583718)) (node (node (lf 87420906365063) (lf 105563719991326) (lf 87420906365063) (lf 87420906365063)) (lf 11879686309) (lf 14966972559) (lf 958515)) (node (node (lf 47830433718279) (lf 116561118134336) (lf 47830433718279) (lf 47830433718279)) (lf 516119) (lf 53332287348821) (lf 1720442135247568958)) (node (lf 52231030431771) (lf 4228341791) (lf 123710025195679) (lf 3547567))) (node (node (node (lf 4765048839) (lf 98965710602256) (lf 4765048839) (lf 4765048839)) (lf 1368103) (lf 127557309071496) (lf 15638241449)) (node (node (lf 7674638256168252850316) (lf 12885426211) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040468655) (lf 5839167571) (lf 1859763)) (node (node (lf 1253401) (lf 15302418532) (lf 1253401) (lf 1253401)) (lf 4094124083) (lf 68725987057755) (lf 3416479)) (node (lf 18144022470673) (lf 141300197744829) (lf 12986944728738600517664) (lf 3473749))) (node (node (node (lf 9731907719) (lf 105563317338136) (lf 9731907719) (lf 9731907719)) (lf 7046832169) (lf 6241755205) (lf 8389500973)) (node (node (lf 46732801122323) (lf 1925283) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783057) (lf 102762974726248130400632900) (lf 17181909238)) (node (node (lf 50029859676187) (lf 16644735060) (lf 50029859676187) (lf 50029859676187)) (lf 35738221912093) (lf 105181121517887267174711324) (lf 3440925)) (node (lf 88521357631633) (lf 811075) (lf 1859683) (lf 3514795))) (node (node (node (lf 15944059559941) (lf 98966515908636) (lf 15944059559941) (lf 15944059559941)) (lf 1433773) (lf 1695823) (lf 131407143362735)) (node (node (lf 99516071190661) (lf 16644374568) (lf 99516071190661) (lf 99516071190661)) (lf 33538661834773) (lf 52232641470535) (lf 14020088513050138345532)) (node (node (lf 51129237069837) (lf 15301697636) (lf 51129237069837) (lf 51129237069837)) (lf 139101174472885) (lf 9298167940976811278492) (lf 3391797)) (node (lf 123708011454609) (lf 125907840311429) (lf 1044961022799544484) (lf 3457393))))) (node (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (lf 303139) (lf 56630687883271) (lf 57731273252903)) (node (node (lf 86321394720901) (lf 123155772080156) (lf 86321394720901) (lf 86321394720901)) (lf 1532079) (lf 6375989319) (lf 7449976913)) (node (node (lf 117110136348821) (lf 116560312827956) (lf 117110136348821) (lf 117110136348821)) (lf 103915996995749) (lf 12617996333166656798742) (lf 141304224522429)) (node (node (lf 85837127663781805736230924) (lf 15772467302) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100905971885) (lf 6510338139) (lf 3473719))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (lf 125905692598437) (lf 15638077639) (lf 57731273498665)) (node (node (lf 113811198828687) (lf 123155906297886) (lf 113811198828687) (lf 113811198828687)) (lf 11611185293) (lf 53331750395921) (lf 811059)) (node (node (lf 5838659591) (lf 12885778496) (lf 5838659591) (lf 5838659591)) (lf 1396149972701069334) (lf 8255152219) (lf 141304157634784)) (node (lf 105014032031895) (lf 105565935583406) (lf 122609976598687) (lf 3227975))) (node (node (node (lf 10134610055) (lf 125353990062096) (lf 10134610055) (lf 10134610055)) (lf 96218610196615) (lf 1925325) (lf 876643)) (node (node (lf 82814444134824463330082835) (lf 14228414548) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8781505959783715618958) (lf 14430150867) (lf 8389566517)) (node (node (lf 88520954929301) (lf 1925315) (lf 88520954929301) (lf 88520954929301)) (lf 12819325083) (lf 53332555767885) (lf 3178765)) (node (lf 53328528793617) (lf 141300197728433) (lf 123710025212065) (lf 3424599))) (node (node (node (lf 92918464454789) (lf 123155503644696) (lf 92918464454789) (lf 92918464454789)) (lf 97318121808009) (lf 14027432133) (lf 1135037413930598572)) (node (node (lf 46732801122309) (lf 98967321215016) (lf 46732801122309) (lf 46732801122309)) (lf 864788446912544936) (lf 102762974726248130400518164) (lf 8389615707)) (node (node (lf 120407194837147) (lf 14362173526) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810909) (lf 139103053766813) (lf 3326247)) (node (lf 123705863954585) (lf 1613893) (lf 59930162520133) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (lf 1351843) (lf 15503843527) (lf 13208337187768711561254)) (node (node (lf 918828892453732493) (lf 15771861020) (lf 918828892453732493) (lf 918828892453732493)) (lf 1053944579064430754) (lf 7449731087) (lf 1657385143260479536)) (node (node (lf 7822230220957885309074) (lf 126455917625396) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 103366241173668) (lf 135804653068439) (lf 1153060609606779068)) (node (node (lf 121506572181645) (lf 2031851) (lf 121506572181645) (lf 121506572181645)) (lf 9298023808194401632412) (lf 6510338127) (lf 3326265))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (lf 99517413499013) (lf 15637979273) (lf 15638257893)) (node (node (lf 1187857) (lf 15771877406) (lf 1187857) (lf 1187857)) (lf 8707709976289488437388) (lf 123709085573265) (lf 2023651)) (node (node (lf 118208171548823) (lf 14227767363) (lf 118208171548823) (lf 118208171548823)) (lf 532521) (lf 14832853203) (lf 3162371)) (node (lf 8191075032088930599054) (lf 1581121) (lf 1843297) (lf 3244363))) (node (node (node (lf 13355901063) (lf 138548129792016) (lf 13355901063) (lf 13355901063)) (lf 783718705347707014) (lf 1794243) (lf 1925347)) (node (node (lf 10403111059) (lf 15033720928) (lf 10403111059) (lf 10403111059)) (lf 4362477613) (lf 14430134419) (lf 16712130791)) (node (node (lf 87971199107220) (lf 16913031292) (lf 87971199107220) (lf 87971199107220)) (lf 35738222026781) (lf 53332555702301) (lf 3490067)) (node (lf 35736342732817) (lf 1153027620231151792) (lf 141302345474209) (lf 3490139))) (node (node (node (lf 11342520453) (lf 15771828248) (lf 11342520453) (lf 11342520453)) (lf 792726454291169416) (lf 14832738501) (lf 909415)) (node (node (lf 117108257235091) (lf 116559507521576) (lf 117108257235091) (lf 117108257235091)) (lf 434227) (lf 117112082825364) (lf 16980599003)) (node (node (lf 120409073901723) (lf 125359358771296) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187741) (lf 139103322218701) (lf 3244331)) (node (lf 106113677893785) (lf 11953940561512599404548) (lf 107598678058756990325784612) (lf 3457383)))) (node (node (node (node (lf 873787397950718084) (lf 3375485) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 15503777927) (lf 9076870068535266394310)) (node (node (lf 25840603766799) (lf 10940039198) (lf 25840603766799) (lf 25840603766799)) (lf 7315267629) (lf 14966972615) (lf 1007733)) (node (node (lf 47830433718291) (lf 138550545711156) (lf 47830433718291) (lf 47830433718291)) (lf 103366241058964) (lf 1108003719927611542) (lf 210014909087806)) (node (lf 8117414157133615939724) (lf 532543) (lf 6376054815) (lf 3408193))) (node (node (node (lf 1105927) (lf 86871082516496) (lf 1105927) (lf 1105927)) (lf 6641602578041397330052) (lf 1044949476048404616) (lf 15638257833)) (node (node (lf 6493974569610265067656) (lf 11275624488) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702695) (lf 15101206673) (lf 2056403)) (node (node (lf 711652314142883974) (lf 15033172035) (lf 711652314142883974) (lf 711652314142883974)) (lf 4362412057) (lf 9224371956933029675162) (lf 3350935)) (node (lf 8191210140077751713934) (lf 4362477601) (lf 53332287299617) (lf 3375445))) (node (node (node (lf 13745036271623) (lf 10939990040) (lf 13745036271623) (lf 13745036271623)) (lf 26940786663461) (lf 5436448837) (lf 7315693645)) (node (node (lf 1220629) (lf 15436374118) (lf 1220629) (lf 1220629)) (lf 91880723694654925561987088) (lf 51132995625029) (lf 141303956300009)) (node (node (lf 1269787) (lf 126458065109076) (lf 1269787) (lf 1269787)) (lf 68723570860061) (lf 68725718556701) (lf 3522841)) (node (lf 53330676293657) (lf 565315) (lf 1153045214564941984) (lf 3408225))) (node (node (node (lf 11342651529) (lf 10469269532) (lf 11342651529) (lf 11342651529)) (lf 1044931881915941000) (lf 14832738445) (lf 909359)) (node (node (lf 86321931657349) (lf 126455112319016) (lf 86321931657349) (lf 86321931657349)) (lf 12148170899) (lf 52232775721043) (lf 14020088513050675347548)) (node (node (lf 981886983818403986) (lf 16644833376) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021021) (lf 139103053717661) (lf 3178801)) (node (lf 106113677861009) (lf 15369674949) (lf 128108474179749) (lf 3375473)))) (node (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (lf 55528894341157) (lf 127008023044231) (lf 9076870068535266164902)) (node (node (lf 113809185431687) (lf 10603749406) (lf 113809185431687) (lf 113809185431687)) (lf 12685025453) (lf 8781650092566125265038) (lf 1007715)) (node (node (lf 5838675991) (lf 117660629778496) (lf 5838675991) (lf 5838675991)) (lf 319511) (lf 48934106603545) (lf 141304224751841)) (node (lf 86441664369572614550798358) (lf 516143) (lf 123710025162959) (lf 3178821))) (node (node (node (lf 9597689991) (lf 105562780467216) (lf 9597689991) (lf 9597689991)) (lf 6912548903) (lf 12175328519692063703106) (lf 16712016041)) (node (node (lf 7674638256168252850312) (lf 12886237248) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226791) (lf 6107603027) (lf 1728691)) (node (node (lf 18143619768341) (lf 15435874371) (lf 18143619768341) (lf 18143619768341)) (lf 4094124059) (lf 53332555816989) (lf 3449251)) (node (lf 35736342749213) (lf 106115691323553) (lf 12986944728738600452128) (lf 3490133))) (node (node (node (lf 92919001325703) (lf 10201096216) (lf 92919001325703) (lf 92919001325703)) (lf 89464347790445215167578120) (lf 7315497029) (lf 68726792429645)) (node (node (lf 46731190542357) (lf 2031651) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766697) (lf 102762089264516544363790356) (lf 16712122600)) (node (node (lf 10404369013426366930962) (lf 138552693194836) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723839311917) (lf 123709890978005) (lf 3522845)) (node (lf 106113677910173) (lf 1614019) (lf 6913040483) (lf 3539297))) (node (node (node (lf 24740957921293) (lf 105563585773596) (lf 24740957921293) (lf 24740957921293)) (lf 1417379) (lf 5436465223) (lf 131407344877774)) (node (node (lf 117108257235077) (lf 138549740404776) (lf 117108257235077) (lf 117108257235077)) (lf 4094074917) (lf 52232641372183) (lf 14020088509751603462204)) (node (node (lf 51131384569883) (lf 15772450916) (lf 51131384569883) (lf 51131384569883)) (lf 106115557073053) (lf 9298154428528259072156) (lf 3424565)) (node (lf 7084274890716363292816) (lf 125908377182341) (lf 1062975421309026468) (lf 3482023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x265e20285890a01 0x266602d8065002d 0x40c1178385062d 0x40c11483169337) (w 0x267e3728718933b 0x12f428149a18742 0x269635087189347 0x5a4d3c637086d)) (q (w 0x1f8a4d4c06100da 0x26b63fc89ab9036 0xc424d7c4730119 0x209c3e149b186f6) (w 0x1e1641387849367 0x20624dac5911341 0x26e63eb89b79036 0x26f62de89bb8dee))) (q (q (w 0x18624dfc65f0a9a 0x1c5a4e0c6b30d7a 0x27c05d49c38cde 0x5c24e2c4530122) (w 0x114a0c4c1890196 0x13b24e3c5a30b3a 0x272e38589c98d6e 0x273607680fd002d)) (q (w 0x205c4e7c8271049 0x165c37d871913a3 0x4b400b49d38dca 0x1ac428c49d58252) (w 0x167c20685138a26 0x4241fc84ee8a33 0x27664db87f893af 0x1c724edc68d0dee)))) (q (q (q (w 0x209438d49dd8d3e 0x1c8438549df8e8a 0x278648a89171202 0x278e390871f1241) (w 0x278c4bc87251259 0x1c2a4f3c6e113cb 0x27a64f186dd0d5a 0xa3a4f5c1e702a5)) (q (w 0x54a4f6c3a3074a 0x177c30549ef83ca 0x27ce08084ec93e3 0x1c7c4fac63f0dc1) (w 0x239c4fcc91713ef 0x1e524fdc9151216 0x209c3db49df93be 0x24aa4ffc7c313fb))) (q (q (w 0x28064bb88b103d6 0x1e5a4eec9dd0c15 0x20543d64a039036 0x229a3a4c43f0e92) (w 0x54c502c1fb03ca 0x282641387d4940f 0x28362e08a0b904a 0x283e16f822504dd)) (q (w 0x20163a288050d55 0x2482508c6cf0dbd 0x79c44e4a07940e 0x281e0a98a0703f6) (w 0x1f22509c41500a5 0x1ec250ac7ef0ffe 0x285e21f87590fea 0x1f5c50cc81b0f71))))) (q (q (q (q (w 0x21a431c88709437 0x287e31e85f8943b 0x1404504ca090f85 0x288e209861c9443) (w 0x16fc3edc7dd0fb5 0xd040b04a25905e 0x104c28b43418a52 0x289e37287148a53)) (q (w 0x1d743ddc8110f75 0x1c52514c18709ca 0x1f5c2e14a2b8d42 0x13aa516c7b90e7a) (w 0xc7438c4a2f87e2 0x28ce37287169463 0x28d625e851d09bd 0x894115897f051d))) (q (q (w 0x10542894a37841e 0x28ee1cb87189473 0x54c4f781db10fd 0x28fe4138816947b) (w 0x220a520c1db0359 0x226a521c87d0202 0xa3a522c1db01f2 0xfc42794a4785be)) (q (w 0x292e23c87109493 0x239a526c6230d25 0x1fda527c8ef0202 0x294e3f48a51904e) (w 0x295648a810112b9 0x295e4af8101122d 0x10fc3b887d30f65 0x1b4436e4a5984f6)))) (q (q (q (w 0x297617b831094b7 0x3d400b4a5f81ea 0x298e31f86de94c3 0xc5a532c415002d) (w 0xdf43874a67844a 0x137c34d84e694d3 0x9ec39b877289bf 0x24740f7815289cf)) (q (w 0x269427247739106 0x29b626384ec94d7 0xa3a537c3890e1d 0x282c4d04a718de2) (w 0x3ec4834a738b7e 0x10ea521ca4301f2 0xa3a233c43908ce 0x206c3be4a75853a))) (q (q (w 0x23844a580168efb 0x1f9c3ff87bc94ef 0x29ee2f784e314f3 0x276a53ec3890621) (w 0x1b9432a866f0c4a 0x2a063ee87be94ff 0x2402541c54910e5 0x2992542c90b03f6)) (q (w 0x7bc4904a6587c2 0x172c3874a8783e2 0x7c40ed88a69513 0x83c10882729517) (w 0x2a3e2cd8a38951b 0x2a462b4855f08a5 0xe941d182a3051d 0x2a5641387e89527)))))) (q (q (q (q (q (w 0x1bac38c4a978fc2 0x2a6e35187189533 0x9ea54ec6ef0a6d 0x294441247718ee2) (w 0x9d254fc71714a3 0x29ba550c6370496 0x89413b4a6f8ae2 0x26942814aa385be)) (q (w 0x2a963a287c3104a 0x2a9e098812b002d 0x2aa60f780f902a9 0x4ac44b88a1002d) (w 0x229244bc12f0262 0x225c465893513aa 0x22862a88186912f 0x24c446389d51145))) (q (q (w 0x7bc1c183d49557 0x2abe408881c955b 0x2842530c10914c1 0x154437d46158c2a) (w 0x2ace37286fa9563 0x54a55ac1d10b7d 0xcac4784ab780e6 0x2aee29c86fa9573)) (q (w 0xf3255ec9d10df1 0x206255fc2bf056e 0x3dc0aa4a039406 0x2b0e238866a9583) (w 0x208a562c3f70bf9 0x1402563c6fb0e86 0x20443e34ac98b16 0x1404565c82b0f8f)))) (q (q (q (w 0x1cce4078732959b 0x19aa567c0030ede 0x2b462fc85fd0552 0x19ac15182a904ed) (w 0xdd41c3828e95a7 0xc39987ae86eb 0x206437d4733887e 0x26e437d4ad58e7a)) (q (w 0x1eba56cc5c315af 0x1f0c5644adb901e 0x9da3a2c7b70e8a 0x159c29b406780ce) (w 0x198c2fc416782ce 0x2b761a683b88f87 0xdde1bb838b051d 0x1c6210dc21b0bdd))) (q (q (w 0xd1c1d3438b9416 0x1cd256fc1b5035e 0xa8c56147358e6e 0x8ac2fd82770bfa) (w 0x137435285ea8e6f 0x1f8e39e87b90fc6 0x2172561c211049d 0x1f6c2dc4ae1865e)) (q (w 0xf9c2fc4ae3905e 0x1f743e54ae589ba 0x2b9e0788a5c8f97 0x1382574c6e50ded) (w 0x2bae366854b01ca 0x170a576c6cf0db5 0x1bda577c6f71372 0x28842de4af18caa))))) (q (q (q (q (w 0x2bce50d85bc9443 0x16f257ac4bd09c1 0x28242de4ad795ae 0x2be632e86f895ef) (w 0x27b23abc7430ead 0x77c1ea83d306fe 0x2bf625485c095f7 0x137c57fc7bb1039)) (q (w 0x17f432983e70dee 0x1382580c6c50bf6 0x20743df86fb0d42 0x1dfc3c0873f0e82) (w 0x1d14270473f8d8a 0xd3437d4741897a 0x162c2c888a48e8b 0x1e0622f86f68eff))) (q (q (w 0x5a3dfc7430f11 0x9241474b0385ee 0x2c1e32a88f4960b 0x9ea3a1c7430f05) (w 0x1dbc13d4783959e 0x1bdc57f84e08edf 0x2c2634f85ea959f 0xa3a3d7c7af087d)) (q (w 0x85c18b4b0b86da 0xa3a587c5ef161b 0x1bfa1c2c38506e6 0x1a8437d4a039406) (w 0x1ee440c84dd1623 0x1ffc3fe47b98e7a 0x1a5458ac7d91627 0xb841474b178b86)))) (q (q (q (w 0x2c6e15283109633 0x2c76199833111d1 0x2c7e198832d1201 0x17ea590c7210db5) (w 0x73443f4b238cca 0x1cbc0014b2583ae 0x12f4564472f8e62 0x2c9e0e685bc8e63)) (q (w 0x1372594c33311fd 0xccc4784b2b87ce 0x28862c58a20965b 0x128421e4b2f8a96) (w 0x2cce19889289663 0x17f259ac027002d 0xe844e94b3787fe 0x2cee01980169673))) (q (q (w 0x1e6a59ec58b0b79 0x206437b4ac7958e 0x1bea39ec6550e7a 0x28242e04b3f8d46) (w 0x162c4784b418a0e 0x2d1637286fc9687 0x2d1e478832f123d 0x394366854b0e81)) (q (w 0x2d2e2bb84ec9693 0x2baa5a6c3291259 0x28b625e854b145a 0x53a5a7c32b11fd) (w 0x29e42704b5181ae 0x70456b4a798bda 0x14525a9c6c706ce 0xd9437c4b55898e))))))) (q (q (q (q (q (q (w 0x1dc0aa4b578cba 0x2d6e16a83b896b3 0x5da5aec6a10a01 0x2d7e0da81b30252) (w 0x23c2585c3791615 0x29443474b61865e 0x147c4844b638e2a 0x17ea5b2c85b120e)) (q (w 0x13ba5b3c5fd08e2 0x209c3f04b69898e 0x2db60ed8b5896d7 0x2dbe2cb83990e31) (w 0x8e25b8caff0df5 0x7ac1d64b73853a 0x9f414083d5079e 0xc440178239053a))) (q (q (w 0x2a7e54f868e96eb 0x2dde28286a50c15 0xf4c1e882dd1615 0x1c342fa830e96f3) (w 0x1b8436e86ad0d66 0x1ae414e830e8beb 0x27b25bdc2a30e1a 0xc3c1e88b750462)) (q (w 0x2dc65b884e096fb 0x2e063728b7f8aae 0x28405f4b838d8a 0x2e1e3378714970b) (w 0x29625c4c55709c1 0x20925c5c15b02ba 0x29443494b6b96d6 0x19bc5c7c715171b)))) (q (q (q (w 0x20aa5c8c6e50942 0x2b2c38e4b939022 0x12ac3414b959346 0x2e6639286dc972f) (w 0x1b3c31685e10c39 0x2e763928a5a9737 0x1442557caaf0fc9 0x166c2884b9f8b3e)) (q (w 0x133c28b4ba1899a 0x2e9634f86f69747 0x2e0636280df1701 0x13825d3c4cb14ed) (w 0x2c2a4ffc9a313fe 0xa3a5d4c37d1326 0x10ea1bfc36f06fe 0x18e44914bab8c72))) (q (q (w 0x1be451f87e8975b 0x28fe2ef86550c1a 0x28fa5d7c6390dbd 0x8e41874a3f8d86) (w 0xc3a5d8c28105ea 0x12643414bb396ea 0x2ed62ab8ab28933 0xc4c2778235174d)) (q (w 0x29864708a6107ee 0x1b7a5d3c6a50c1d 0x20443fd4bb78c66 0x29623fdc7ed0d1e) (w 0x19741cd839f0b26 0x1c5c38a848108b6 0x1fdc41586930d1e 0x1fa43f688271022))))) (q (q (q (q (w 0x19bc372823f0c22 0x2eee11e860c9773 0x1fee32a87fb0c19 0x8fc31c89230bbe) (w 0x16bc4f1892d0c46 0x10c0a94bbd8cde 0x2ef65de8924977f 0x28fe372866f147d)) (q (w 0x1fea5decbbd0db9 0xc4a3fdc5df0cde 0x2f0607e8155004a 0x27525e1c5971341) (w 0xc9a5e2c1e71782 0x20ac3c3871d0d46 0x1fb43f788110ffe 0x18342ef8bac978f))) (q (q (w 0x2eb62cb866f178e 0x4545e2889d0742 0x2f2631188bf1236 0x188c1d081251759) (w 0x2f2e03089cc975b 0x79c4f58bcd829e 0x24045e48bad113a 0x1b4448f823f0656)) (q (w 0x22fc48d8bbd0d66 0x2ef6199885d124a 0x249c48c88bd1771 0x18a42d789e3125a) (w 0x26b43474bb98dc2 0x26a4065814e9793 0x10ec0f38bc50362 0x128444e83930b06)))) (q (q (q (w 0x1a4c5e187170e2a 0x209c40887f71056 0x22fc48d87e90fda 0x79c2ea47e98dca) (w 0x1c5429c889d0b06 0x207441586fb1786 0x1da41888811069a 0x1544d4825f01da)) (q (w 0x12842fd843b042e 0x246c34786930ca6 0x273212fc6e5117e 0x6d40a9814f007e) (w 0xe4c2c181e7178a 0x2f0c38b8715113a 0x97c3fe87ff105a 0x100c3f4860d0d32))) (q (q (w 0x1b9445f891b1772 0x240435986af0cde 0x8fc3fd89230656 0x16bc4f1892d0dbe) (w 0x21745de86e10c52 0x247a12fc9250666 0x2ef436f825f0da2 0x1da639286e084bf)) (q (w 0x1a3a3f4c66f0c15 0x1a7c30547fd8cde 0x27b41bc8b7c9773 0x28fc4394bbd83d6) (w 0x18e45d9834d06fa 0x8fc195885b143a 0x95442b8b990d66 0x28763b486230e4a)))))) (q (q (q (q (q (w 0xe845e7c597178d 0x54c08a8bc51166 0x177c4e6860d00c2 0x18e411c89830626) (w 0x1acc5e08623129e 0x2f1459c88a897a3 0x25540a986c50aae 0xc4c4e6810100c2)) (q (w 0x2f044448239127a 0x1e241934bd38d66 0x20c4306879d0d4e 0x4942cb8bc3178e) (w 0x16740bb4bd58742 0x3b415d81b5035a 0x18e45e94bd787a6 0x7ec3118bd10ff6))) (q (q (w 0x18e44694bd38cde 0xde45e988e50ff6 0xd34311837d06f6 0x2f6625885da97a7) (w 0x271c5af4bdb8ade 0x7ec4f683d30576 0x4945e749c7851e 0x15844e3889b0742)) (q (w 0xdc45ed866913c2 0x183448b83810706 0x18e448685df147e 0x2f4c45d89051226) (w 0x7ec3118725069a 0x19a24e3c66f0d5a 0x245c3868bdb0546 0x244c31c890d0ff6)))) (q (q (q (w 0x2dd24f0c6ad0c46 0x2784187820f0c72 0x7ec39289c707aa 0x2f1c30649c78d66) (w 0x1f9640887e493c3 0x17d4187820f1765 0x9544e34b5f86fa 0x18e44b149c7847e)) (q (w 0x2dd636886230ff6 0x25b41be85f51765 0x271c465890916ea 0x1b44359872504aa) (w 0x28743b4832b047e 0x2e4c3f649c78666 0x27f64fe8824943b 0x2d7a5bac6e5171d))) (q (q (w 0x1fba5afc6b30e4a 0x2f5c58547ef8ffe 0x2ef40a7837b06da 0x2df60fd8bc516fa) (w 0x17624e3c9c704bd 0x8fc3074b8f8b42 0x10d428684209727 0x110422183f5000a)) (q (w 0x3240c8857f0222 0x176c0a981550a5a 0xfd625b80730bb2 0x2e2a5dec06d1581) (w 0x155c4e94bc7812e 0x25c3c14bcf86ce 0x6840ad8159012a 0x2e6204ac1bd033e))))) (q (q (q (q (w 0x13ba04bc25f138e 0x4040aa89c7885e 0x1b74358832b121e 0x195437c4bd38dc2) (w 0x2ecc4bd834d17af 0x209441388170c72 0x243c5be88ab1786 0x1b444b286e50656)) (q (w 0x261c46b82550d66 0x255c36286e11282 0x2df639281fb17a6 0x1b725d9c32b121d) (w 0x2eca5bec72516fa 0x2df44c586dd16be 0x97c392809710d6 0x22ca04bc33304aa))) (q (q (w 0x1f9a12fc96d0b2e 0x8c0a747e78ffe 0x18b436f47ff82a6 0x3e418b4b5f8d9e) (w 0x53c07689989767 0x2eda4ccc1f902a6 0x25e04b8bd38d9e 0x27b45eec2b707a5)) (q (w 0x27b25efc3791616 0x2f861e883d505c6 0x27b416e80a1058d 0x2f841bc8b0b17be) (w 0x2f8e35c831097bf 0x14125f2c6cf0db9 0x34c59d4ba7974e 0xd2a069c4ed09e6)))) (q (q (q (w 0xf9c21a4b3b82ca 0x2fa656589a297cf 0x2fae0118025062d 0x25c5f6c33310e1) (w 0x2fc60268bbe97df 0x7ec12a8abf049e 0x7ec5df8a76849f 0x29da55fc0ed01fa)) (q (w 0x3f40768abf009a 0xbdc59a84ee957f 0x298411c4b358d7e 0x252c59a83131782) (w 0x2f0c4b54bbf82aa 0x945e28aa71162 0x26a2183c94b060e 0x20a4183831305ee))) (q (q (w 0x1b1455988191036 0x5545df895d0aae 0xde41a681fb04aa 0x22441be89951296) (w 0x53c026830786f6 0x93e1278abf03f6 0x259240cc66f12ad 0x183255fc957097a)) (q (w 0x1c8c5374bbf8cde 0x29d615c8a74978b 0x4942cb8be91785 0x3e45c4889097e7) (w 0x18725fac6c501ae 0xa7418b4bf7808a 0x29d25fcc37907aa 0xf54188831705ea)))))))) (q (q (q (q (q (q (q (w 0x2ff608084ee97f7 0x11c17484af0171 0x5244e684530122 0x15bc2b082b90546) (w 0x1c341ea83d117f6 0x1c8c1be8bc50e1e 0x26641744bc583f6 0x2dec1478349178a)) (q (w 0x2fec1ea80fd0572 0x252c4ca837d07a2 0x25c4c781fb04aa 0x1c8c4ca4349875e) (w 0xd261d780970692 0x2f1637b89d90d29 0x10d43178b911311 0x1edc27283e70872))) (q (q (w 0x165c5e18825104e 0x155c458896b097a 0x5244ea8aa70d8a 0xbec06b80fd14aa) (w 0xc1a5c8c8911296 0xc1e0fd81550082 0x2c0e1888beb1605 0x5540208307860e)) (q (w 0x2ffe4a581fb1722 0x3e455480411605 0xc1c0aa4c0186f6 0x30045ff804f139a) (w 0xebc04b894b03f6 0x1bdc4e88bc297ff 0x2a9c2ab88b112d6 0x224407e8a5513aa)))) (q (q (q (w 0x252c17d8aa902aa 0xd3455e4c038dca 0x25ac45883171786 0x1b409581290472) (w 0x1b0c372894b1352 0x260432a81491302 0x27541d683cc980b 0xde418b8beb053a)) (q (w 0x524602827d0502 0x260436186551806 0x252c0fd825517fe 0x54a5ffc3af012e) (w 0x7ec5ff814f1796 0x2f2e1d780971296 0x114c14381710a6d 0x17242e684ab172e))) (q (q (w 0x10ec23386ad0d62 0x2754027861d0c36 0x55407e80ed139a 0x2e5e0fd81531552) (w 0x1844e68307029d 0x26042f0824f172e 0x188c314862b1312 0x263c0fd894b1796)) (q (w 0xc3a127c3af012e 0x195460143078d7a 0x54c17d8a550d8a 0x2e5e4c081fb02aa) (w 0x209c1f387b709c9 0x2f0c31188250872 0x155c36280d71722 0x27340278aa91122))))) (q (q (q (q (w 0x25ac25e89d51162 0x252c0a980fd154e 0xbec0fd815514aa 0x8bc4f64825972e) (w 0x2dce5b98316904f 0x20961d780971049 0x2ff25c8c6bd0625 0xde46024b97898e)) (q (w 0x2fac5b94bcb84aa 0x7ec12a8bcb07aa 0x11ac2ed4b738292 0x2e442ff866b08ea) (w 0xa5e5c025004e 0x1fc5c540038e6a 0x1cd60de8185030e 0x1b145ffc5571671))) (q (q (w 0xbdc4a58a6112ba 0x2a9c00b88b112d6 0x22441a68bcb13aa 0x2dcc6008b0317f2) (w 0x263c0fd81490082 0x25c4a5824f0de6 0x144a127c825075e 0x1b945e249d58b36)) (q (w 0x7ec1278bcc94c3 0x20941d780971296 0xd341c983d0849f 0x93e1278348904b) (w 0x1941a4c2d31099 0x1040958a5b14ee 0x155c4e988b09607 0x25ac4ae89ed0d8a)))) (q (q (q (w 0x2dce1c9898f1122 0x1fb430686a7064d 0x20ac3ce88110f12 0x1b9433787171062) (w 0x2f2e3378bd48f13 0x1b74367878916f9 0x4541c98b730f13 0xd341bd83791606)) (q (w 0x97412c83d307aa 0x93c0fd81550592 0x114c25780bc9607 0x34c2b4855f0122) (w 0xb0c5e08313109a 0x252c5858b3505a6 0xde41bd83d3131e 0x55402082c907aa))) (q (q (w 0x17dc11c40d383f6 0x1acc2778bc10626 0x34c37086dd0d62 0x7ec1ea837904aa) (w 0x34e1278b030592 0x1b1445889d312d5 0x25744f68aa70aae 0xe4c4c7894b1122)) (q (w 0x34c07e81010f12 0xd3412c825d022a 0xe4c1ea837906f6 0x93c16481fb07a6) (w 0x252c4cc834881a7 0x1cc16988408693 0x53c0a980ed1352 0x34e12781fb01a6)))))) (q (q (q (q (q (w 0x1b3c4c5866f17a1 0x1b8452d86dd12da 0xdf41bc80d3132a 0xb240fd825507aa) (w 0x552069c24f04b2 0x26a60fd878980e6 0x273402384b7017d 0x21344d489cd8292)) (q (w 0x1c944a5834905a6 0x93c16481fb01a6 0x93e04e80be81a7 0x1bea1a4c39913a5) (w 0x277c1dc494b8aae 0x177c30649a98cde 0x2a9e20b843a93bf 0x4ea581cb1b0625))) (q (q (w 0x142258dc007000a 0x19a259ac82f0f96 0x1c3c2fa82a90ade 0x1acc18786ad0e1a) (w 0xb4c41f4b738dba 0x246c04b8999179b 0xe644d4499981a6 0x1b141a44bd18b2e)) (q (w 0x24aa5eac3610aae 0x27343c44bf9865e 0xb4c41f81f91236 0x2fe404b89990592) (w 0x2b1c1dc40d381a6 0x1e6e3ce879a9333 0x2b1e41889cd8772 0x34a600c3990771)))) (q (q (q (w 0x2b2c28140d3865e 0x300e2cb8b749597 0x8e2602c2d31065 0x301e18984ef07ee) (w 0x2e0a604c2d3109d 0x302e06f851f097a 0x211a360c6e30d81 0x2c7442e4c0d85a6)) (q (w 0x7ac4f683d2981f 0x1b3c5e5886a9823 0x21cc60888531732 0x21bc164837d06f2) (w 0x304e3928a5b10ca 0x304c1ea81fd1809 0x2fb419987250592 0x2fbc12e8259181e))) (q (q (w 0x1c6a069c0d304aa 0x20443f64bef943a 0x34e19780d28fdb 0x1b8431c8a3f11a5) (w 0x1b3c4728b7d0e4a 0x97412c834d06fa 0x1c9404b830f0dba 0x22fc107821311c2)) (q (w 0xccc42b425d81a6 0x34e19780d304ba 0x9761c08371051d 0x2df613e82870721) (w 0x2f3a4ffc4bd13fd 0x9c2774bcf8d8e 0x303e35880ff02aa 0x280e32a8a030771))))) (q (q (q (q (w 0xe643728ac716dd 0x1d863ce87609827 0x245260acabd133d 0xb0c12e4c178656) (w 0x1cc25b83f5017e 0x1b841ea83d30c66 0xb2448984d30e4a 0x2a14169883d1202)) (q (w 0x305c19780970b5e 0x127454843f581a6 0x12dc2ed85d9017e 0x20f41fa890700e6) (w 0x2a14489890505a6 0x1c9404b82c90b5e 0x34c60b832f1202 0xccc42d40978656))) (q (q (w 0x25e19580d3012e 0x34c04b832b1175 0x34e3728b6e812f 0xfd64c583611115) (w 0xfbc21f8adb0f41 0x2a4609288b2950b 0x2fec35c864b0e19 0x2b6e1be83d10622)) (q (w 0x4ea5fdc1251155 0x165c4cf4c1785ee 0xac15382389833 0x26be01689ae9837) (w 0x94260dc20f1835 0x193433f42518422 0x10861f084208cff 0x178a340c64d0d01)))) (q (q (q (w 0xf8c26845e387ca 0x10061ef840089a3 0x1a0a129c21104a5 0x192c33446838c9a) (w 0x19ae325866a8cd3 0x8e2333c64b0ccd 0x83c11b4239841e 0x8ee107823a846f)) (q (w 0x29d260ec6d10dbd 0x193424c4a75841e 0x26c607c89b08933 0x91260fc6b30621) (w 0xf5c1f742458412 0x10261ec840887df 0x88a205c3d90815 0xf5c1f64223840e))) (q (q (w 0x2a860318aa087db 0x2e22398c51d0e61 0xe1c5bd4b898d8a 0x1d0628e874096f7) (w 0x2ec2569c64b15a5 0x14745164bb18516 0x2f860f48be0945b 0x28fa3fdc6250ff5)) (q (w 0x1b0c4df4a3f8c4a 0x2d4e2a88b52937f 0x280a567c6c5159d 0x7a45ef4a038d86) (w 0x271600889c497bf 0x8239dc73b0041 0x1d3406340218e72 0x1d363a780c68e73))))))) (q (q (q (q (q (q (w 0x9ea063c751018d 0x1db413d474f8ed6 0xa6e3ba829a84f7 0x10fa3a8c7ab087d) (w 0x1ec421f476b8f5a 0x1dd63d9843e8edb 0x14aa21fc7b5087d 0x201c355452b8f9e)) (q (w 0x1eb640486aa8f57 0x1aaa3d8c80d0d55 0x206c39d46ab9016 0x1eae40d87aa8e77) (w 0x1eb239cc8110e71 0x1f743a647ad9022 0x14ae3ee852a8e9b 0x1d2a3afc79d0ebd))) (q (q (w 0x1e74063474b8f3a 0x1d3e409874e818f 0x9ea3a8c8130ea1 0x20543b5427b902a) (w 0x1d9640787648ed7 0x1e823c5c80f0f15 0x203c3d3479d901e 0x1db63fa876c8f43)) (q (w 0x1dd23d1c7d30f45 0x1e4c3ad47758fa6 0x1d9e3c987668eb7 0x1e3a3bcc7930ef1) (w 0x251c00b478f8f26 0x112622480168f27 0x5a1f1c3e3002d 0x230400b43df87be)))) (q (q (q (w 0x1ece4a280168f4f 0x5a1f0c3e1002d 0x110c00b43e587ca 0x113e22780168887) (w 0x5a3dac8ed002d 0x24c400b47cf927a 0x1f7648d80168fa7 0x5a3fac94f002d)) (q (w 0x250400b4807926a 0x202e43080169013 0x5a406c939002d 0x210400b480f920a) (w 0x5e44080169023 0x114a00ac01508a5 0x2c22948139186 0x4600884528017))) (q (q (w 0x1e4a229c8dd1025 0x8542f1479391ba 0x81610287a68bc7 0xf923d3c8db0f65) (w 0x22dc3da43e5842a 0x1ed646987ce8f67 0x1f723e7c8c70fa5 0x23943fa47d3917e)) (q (w 0x1fd646588068fbb 0x202a403c8d71011 0x233c406480990ae 0x203645d880e9017) (w 0x5a407c8391021 0x14745a4401790f2 0x1cde31d87369023 0xf8a409c0051389))))) (q (q (q (q (w 0x13b427984cb07f2 0x9411c48158ad6 0x29da40dc3131606 0x263c0058011002a) (w 0x21063618bd69073 0x218633482ab0e1d 0x67c420817f0ded 0x20c44148761136e)) (q (w 0x1b942cb83a11786 0xa7411d48818caa 0x18dc55088c184e6 0xbdc18948c38496) (w 0x3fc3d948dd8456 0x19bc48748ed81de 0x246e1148312920b 0x24c61ad836110f9))) (q (q (w 0xf7a430c8610e15 0x1f451449358996 0x220203ec6c907d6 0x2f1c0d048818d86) (w 0x2660d08099033e 0x30249cc52312b9 0xb0c05b493d8942 0xbc18749418572)) (q (w 0x251e5d882f5128b 0xf445bd82b9051e 0xfb24a7cadb07aa 0x306c0cc49c58f3e) (w 0x2e942f64a29862e 0x2d2636189ab136e 0x1cce26084bf0e65 0x137406b86a5161d)))) (q (q (q (w 0x19a2587c6c909be 0x26ac5874ba58552 0x11d45d24b0f9432 0x1c34387830f174b) (w 0x29c25d8c6ad0d66 0x29c6389870f0546 0xc424a7c37d129d 0xa3a5e3c2f5128e)) (q (w 0xf325ebc2e305ba 0x8fc3064c218726 0x2a62611c5df0cde 0x129421f4a998b0e) (w 0x1ae43884c258946 0x30a632b868c984f 0x277a615c6b70a2d 0xc40864c2d847e))) (q (q (w 0x16942668166985f 0x4cc06a41678dde 0x3c40b182f7099e 0x263c5eb884c9863) (w 0x163c21f4c3391c2 0x30942e185c10a8e 0x30de50585bc986b 0x30e629d85871532)) (q (w 0x16f261dc62b1301 0x30fe29d8c3d8b0e 0x1382620c4750cd1 0x1f5450c89cf134a) (w 0x30d2621c5bd0fae 0x14fc61e4c35987e 0x31161718090987b 0x277a239c4730121)))))) (q (q (q (q (q (w 0x164438d4c478cde 0xe5c48c4c498742 0x313620884349897 0x15dc627c10709d9) (w 0x314e2b98a2e98a3 0x309262ac10909d9 0x177c3f44c5782ba 0x100c20989890fd3)) (q (w 0x4400a87d298b3 0x1a40604c5b8016 0x1741274087810e 0xe761ce871898bb) (w 0x81c10685ed11a1 0x318609a8a3898bf 0x318e4188761033d 0x2534632c6550bd5))) (q (q (w 0x319e1eb83dd1276 0xdaa634c6e51081 0x15245a4436b8f22 0xcec38b47918caa) (w 0x144a635c7750ee2 0x1ba437d4c6d8b4e 0x317453b4c6f86ae 0x19545744c5d810e)) (q (w 0x4d453b4ae98d86 0xf5c26e4c718266 0x104c2884c7387b6 0x191c2f64c758da6) (w 0x1934160837498ef 0xfa43994c798422 0x31ce63984e109be 0x121e243848d0c15)))) (q (q (q (w 0x12361be837b1125 0x17aa63dc45707d9 0x1ae43874c7d8bbe 0x1c5263fc37d062a) (w 0x17aa640c6490c8a 0x104c30b4c8388c6 0x31de3218c76990b 0x198633082950df1)) (q (w 0xf7a643c4c7189d 0x443da4c898066 0x14a2645c00b002a 0x23945d44c8d898e) (w 0x41c2784ba986fa 0x83c6444c8f898e 0x316e4948c5a9913 0x15f2648c6ed0e2d))) (q (q (w 0xf82649c4ef08de 0x128421d4c95802a 0x2c00887f4992f 0x317264cc969002a) (w 0x2c0c6034c5d83ba 0x275c17b80f51937 0x327e3788710993b 0x17aa650cbef1859)) (q (w 0x115c37b8ca3955e 0x10ea32fc6c30cbe 0x30dc4cf4ca58826 0x329e2c888b2986f) (w 0x1454288804f026d 0x32ae3728ad69953 0x32b62c785870ee9 0x32be2c785870f5d))))) (q (q (q (q (w 0x32c62a580df1885 0x2c2a659c8050f6d 0x2f845ef8b79058a 0x15442de4bdf83d2) (w 0x84c107830e996b 0x16ee3eb85ba996f 0x32da65cc37b062d 0x211a43cc87906f6)) (q (w 0x325265dc97f17be 0xf8264ac40d082a 0x2c542df4cbd81ea 0x275a660c695197f) (w 0x1b9c37b4cc3898e 0x331e1f38b30998b 0x10e2664c05d0875 0x2b0a665c4670802))) (q (q (w 0x333630e86170582 0x333e21d84670971 0x10ca2f1c64f0bc5 0x13ba668c43b004e) (w 0x12a46604cd381ea 0x286e50d84e099ab 0x25141884cd78b7a 0x33664e78716928b)) (q (w 0x10542118cd307c1 0x1a3a66dccc3098e 0x2c4c2f689df04ae 0x337e26783e299bb) (w 0x282e2de8a0b0e29 0x1a0a670c4010869 0x336c2884ce3892a 0x121c2e04cdb898e)))) (q (q (q (w 0x339601e8408890f 0x120e241847f0c15 0x38426f4487890e 0x2f043d94ce787d6) (w 0x1604222857a99d3 0x160608083108af7 0x130c3d586090a11 0xcfc22d824114b2)) (q (w 0x274c37b83270532 0xe8437286c705de 0x326a19fc9b7024a 0xcfc4738a4f13ae) (w 0x67c0d085bf090a 0x1efc3b087c70fb6 0x20c4414882b105e 0x4944da885911de))) (q (q (w 0x23dc1d085210a3a 0x23f436886cf11e2 0x22dc47c88eb116a 0xcfe2c886b30d62) (w 0x26f222dc3f70471 0x2e1a242c1cd0aa2 0x29f264dc5030d42 0x30253ec6b301f2)) (q (w 0x12dc5ed80730122 0xb5441d81f91782 0xd341c389a90592 0x23dc35988fb16e6) (w 0x1c7c53783970d9e 0xc42675c6ad11fa 0x239c43d8ced81f2 0x1acc1a6835b06c2))))))))) (q (q (q (q (q (q (q (q (w 0x1b8421885da99df 0x23fc2ab887a99e3 0x23b438f80eb11de 0x54c0308cf10f66) (w 0x33c629c87ff029e 0x1b7431c86ad10c1 0x23fc4f186e117b6 0x23bc47385570652)) (q (w 0x21ec0aa80ff01fa 0x4b43d98bbd00da 0x16bc29c8cf10252 0x33ce25585d899e3) (w 0x1b944ed4cf58b46 0x23fc32a8cf78cde 0x2c2ce85d70ac2 0x108421a84a10962))) (q (q (w 0x18e447b88f519ea 0x1c9437086230c66 0x239c19486cd11d2 0x3fc01880fd11de) (w 0x4bc3d9806d02aa 0x33c447d8129025a 0x6bc16180a899e3 0x33e62ce81af8362)) (q (w 0x33ee25584b1002a 0x15fa67cc44b19f1 0x168c67a85d50e3e 0xca44744cfd802a) (w 0x26a45e988f699ff 0x340616a81cf06b2 0x177c681c7ab1051 0x23dc47a86e5133e)))) (q (q (q (w 0x18cc31c88ff05de 0x23a439286e117b6 0xf4a680c3931a02 0xaec19488e90e4a) (w 0x12f468081ad0152 0x6bc2c185a111e2 0x1b3467c8cfd0882 0x23bc67d887b11ce)) (q (w 0x20ec06580eb01da 0x18403987b311da 0x33c43ff814f02a6 0x20c0c341af91f6) (w 0x1d843af80950e6a 0x56439c4083837a 0x10fc39a80030eba 0x1ec427286eb07d2))) (q (q (w 0x1f412180830f82 0xe8407284bd13c2 0x23bc337847d05de 0x15ac2b085ad024a) (w 0x296c4f488f10a72 0x2df40de8bdb0cd2 0x23e447588b510f6 0xd3417d88990b5e)) (q (w 0x18cc47b85df0c46 0x1b8431c88f50d96 0x2d8a03ec2b10b06 0x1954041c66f0dca) (w 0x1f41c182bb91fe 0x188c1d7883b05d2 0xf441e9829f0592 0x18e447a863311ee))))) (q (q (q (q (w 0x1ce62c187250dc2 0x1ce416e825d0575 0xf4445b88fb0b06 0x23dc1e982c90c46) (w 0x1b8431c88f50c66 0x2c08842bb8e4a 0x3245be856b0ac2 0xba40aa81530322)) (q (w 0x12dc25584b10862 0xa7c15d85d90bae 0x1c941e886e107a6 0x1b720c8c2fb11f6) (w 0x26dc42042bb8e3e 0x64467f42dd9052 0xecc4744191835e 0xb244db83d31082))) (q (q (w 0x1b9460c80831052 0x33aa39cc5970caa 0x253c43d88e9037e 0xe8439c88ff14de) (w 0x1ab447888f50b2e 0x1b7452d86230c72 0x226445b88fb0dc2 0x239c5e988f7035e)) (q (w 0xecc34747398322 0x18e447a86551082 0x24c05f475d8c46 0x20ec0d084b700e6) (w 0x1d8416482d5076e 0x23c42cb81251062 0x2c4c3ae86df0da2 0x270c41489b7105a)))) (q (q (q (w 0x2f4c47b866f0732 0x23fc39288e90dca 0x6bc44c87390e3e 0x20ec07c8788876f) (w 0x26a40df81c510f6 0x33bc4788597076e 0x2c4c3ae86df0da2 0x270c414882d136e)) (q (w 0x23a4372866f0732 0x1ce438f872511fe 0x6444738bd311ee 0xeaa0c8c1af1132) (w 0xebc1d4c3a9050e 0xeb21d5c1af0322 0xede1a186f316fa 0x4400a813b02a5))) (q (q (w 0x17642b084ab0862 0x296c356807d10c2 0x2f6c15d825d0702 0x22dc47d83b711fe) (w 0x1b8416483d50c72 0xede47388e90e4a 0x19bc3728abd0e2d 0xedc55688ff0caa)) (q (w 0x23d41c988e70d96 0xb241ea834d0c72 0x1c94370863311ee 0x49444043b791d2) (w 0x21ec47881bd0e73 0xdf41bd8a5b11fe 0xf5431c88f5076e 0x23a439286e10592)))))) (q (q (q (q (q (w 0x11c05643b79132 0x54c056c49d0586 0x12dc03980bf0bb2 0x1c9416483b71076) (w 0x63c04843b791d2 0x2fc150802908ee 0x5540a980ad0172 0x12dc03985d90bb6)) (q (w 0xd0c17483d4815b 0x1c9405683ad0502 0x19543728a9e831f 0x1d7658d81108543) (w 0x12ac00a815502a6 0x15ac2b085d90862 0x296c47389e900fa 0x2f6c4a78aad0cd2))) (q (q (w 0xf5433782a111fe 0x20ec0c7827d0572 0x23dc47a83b7015a 0x1b8431186330c72) (w 0xe4c1d588e90e4a 0x22dc47d81af0322 0x1843d9407d8b5e 0x53c0a980ed015b)) (q (w 0xae45bd82e8831f 0x5520c8c37d07aa 0xeae03681af81fa 0x165c4ff418f831e) (w 0x1f603e88fc876f 0x270c38f86e511fd 0x1e5447889cf14b6 0x2dca218c3b917a2)))) (q (q (q (w 0xd341b088ff0e3e 0x2f4c16a88f70862 0xca41ca88fd11ce 0x171c544443191f6) (w 0x20ec21888e88f63 0x7e40fd889910f6 0x1f40dc81e703e2 0x10c62f9886080fb)) (q (w 0x1c6a440cb130d19 0x206c0aa49e1905e 0x23d24f4c8e7149e 0x293e32986550bfe) (w 0x2fda537c04d1585 0x1840a94a898086 0x226455ec12d153f 0x1bec40b89cf136a))) (q (q (w 0x1b1c1b385510dca 0x7042508a249587 0x13a444c84351892 0x4b4027866f0a72) (w 0x18431c815310c2 0x3ec43d88ed18a6 0x1b7436788f70d5a 0x23fc3908a5b1686)) (q (w 0xca447488fd1586 0x21ec476807d11e6 0x2b0c47f4b6381f6 0x1ac436e8bf78e42) (w 0xca45b188e911fa 0x21ec476807d11e6 0x2fdc3704b6381f6 0x23cc19488e911fa))))) (q (q (q (q (w 0x3ec43d88ed00fa 0x1cec3c148ed96c6 0xc9c03d82410486 0x20a443d87bf0326) (w 0xd9c17f83011062 0x267c1a6835506ca 0xe8447f86c713a6 0x33c47488990e42)) (q (w 0xca417780c30252 0x23dc3d983e70a72 0x13bc5a188f109da 0x307435886cf181e) (w 0x23ac45a86e10dbe 0x15403e88f311f2 0x5540a78041022a 0x1b40aa436591da))) (q (q (w 0x1ecc26589c68e77 0x10447e83650e76 0xd964768155029e 0x23fc372833f16a5) (w 0xcfe37086df0e42 0x19bc2548a250e35 0xe8419f863311ee 0x79443d883b1132)) (q (w 0xca447481ef03ee 0x1f447984ed0a72 0x16fa19fc3650372 0x12a437d873b9372) (w 0x23fc36386e506ce 0x7dc390887b1076 0x23fa3c1c1b903de 0x1c843c1887b0aa2)))) (q (q (q (w 0x1b7419488e903de 0x33fa19fc33f0d62 0x4ac3d947838f06 0x164444c48ed8262) (w 0x131c3688515025e 0x2d0c2c1807d11e6 0x1bfa4e3c07d11e6 0x140a4e9c6551946)) (q (w 0xcfa5a9c5bd1412 0xd9403e88f3138e 0x1f43c188f2867f 0x2894624478386ca) (w 0x20ec44c866f0952 0xca447481f703ca 0x23cc36e86cf11ee 0x1e0c1b281b900fa))) (q (q (w 0x1fb44ef88f486cb 0x188c38d882b0c72 0x11c433447838cde 0x13ac1c085f3144b) (w 0x1ab4358870f0e16 0x23a439086dd0dc2 0x14e42a888ff0652 0x21ec03e88f306ca)) (q (w 0xcfe4e3833f01f6 0x20a21b2c6530bd5 0x267c4e3c6e515aa 0x2d8e2a8836715ab) (w 0x55219fc33f11f9 0x1c8436e4bf780ca 0x33ae07587b29947 0x140a600c2d51801))))))) (q (q (q (q (q (q (w 0x26cc4e78a319462 0x1bec18084e099e3 0x1b9467888170f6e 0x147425e86cd0a92) (w 0xf44549870c99f3 0x1e0a549cafb0706 0x152c4ff831f063a 0x23dc549887b01ca)) (q (w 0x328c37086ad0d9e 0x2d0c67c88ff0e42 0x1b3445b88fb03ca 0x147447e832911d2) (w 0xcfc477807d11e6 0x194c3fe478391e2 0x1c3431182c911ee 0x1b8455686ad0d9e))) (q (q (w 0x1ff63908ca30706 0x21ec3fe89b511fd 0x2864589882f15d6 0x140c3e287c90f96) (w 0x1e0c44c81250b1a 0x23cc47884bd0a3a 0x23a419f88ef00fa 0x33aa3c1c8fd0652)) (q (w 0x1ffc0a78517008a 0x1ff60f7812f13de 0x1c54337841311ed 0x133c28b85150b06) (w 0x4bc56187ff0f66 0x273c4da889903ca 0x1b341b386fb102e 0x23fc37288ef0a92)))) (q (q (q (w 0xf8a549c6d11946 0x27bc2678ac380c2 0x2ef445b812f0ffa 0x2ebc58347fd83de) (w 0x26d441489b70dee 0x2a4c43d87fd1132 0x328c47f85490dca 0x23a447e87830da2)) (q (w 0xcfc47786cd0652 0x26c219fc07d11e6 0x1045f587b305ee 0x7bc554837b029e) (w 0x2fac056478381f2 0x1b24655834d015b 0x10ac28b47fd8a92 0x23bc28e88f10857))) (q (q (w 0x163428a88f09527 0xe240564ceb8b06 0x2a4c67587fd11fe 0x1afc17b88fd0dbe) (w 0x76c40d88990d66 0x23cc0a781510372 0xcfc47380f900fa 0x1eca056c8ef11ea)) (q (w 0x29323fec04117d6 0x23dc3378c4914a2 0x20ec16a84a90c66 0x5540ed81ed1132) (w 0x1acc17b86df0ffa 0x3e447f83890622 0x1ff6473878311d2 0x293616a84a9162d))))) (q (q (q (q (w 0x33ae31185490caa 0x206c03282f70f65 0x3e40f681550082 0x16446778caa99f7) (w 0x1b240e48ceb0dbe 0x1acc6744cef8a92 0x1b7c0ed8129025a 0x7646778ceb1132)) (q (w 0x1e42674c78311d2 0x280c3fc834d161a 0x195416a84a90d2a 0x1b7c44c8623072a) (w 0x147447886d1025e 0x23bc3fe854919d2 0x1e0c47481d901f2 0x33ec41d88fd11ce))) (q (q (w 0x1f447988f5015a 0x2d4a056c33f11ce 0x23c45a184bd0a3a 0x1ff65d787918da2) (w 0x23bc1c488ff0a92 0x1acc5d74a0383b2 0x1e0c4748a030622 0x23cc47e80f9022a)) (q (w 0x2b419f88e700fa 0x23c40928a02961b 0x3e435986d10622 0x22645d7878311d2) (w 0x23f407c814f03b6 0x2b403e88f3161a 0x1e22056c33f11ce 0x3e4056883b03da)))) (q (q (q (w 0x1ff2056c33f11ce 0x74c477854b022a 0x1ff403981508ffb 0x4b403287b28ffb) (w 0x78c0a781550252 0x78c09681529407 0x4945a94b0d80b6 0x33a625e851d0b1a)) (q (w 0x23c4675c6d1175d 0x1ecc586889919d2 0x152c3fe80fd01da 0x1c6a3fec1d311de) (w 0xe642c88cef8cde 0x33f63ea89cf19f7 0x1bac25f815d0a55 0xf420487a50ed6))) (q (q (w 0x12943f687e913be 0x16fc415882f0946 0x33f42c8866f19f6 0x1b7c311863311ee) (w 0x23e447584f50da2 0x1ff447a81d30a96 0x239c056887b1076 0x23bc03e88f3067e)) (q (w 0xf467488f0807b 0x2b443d81d30a96 0xf6477807d11e6 0x63c1d581290f65) (w 0x3f407687b28813 0x226425fcb0d1406 0xcfc473883b007a 0x2d0c3378a0a807b)))))) (q (q (q (q (q (w 0x23dc34b88f10a3a 0x33ac36488f516be 0x23bc2a586c911ea 0x21ec03e88f303a6) (w 0x160c630452b815a 0x1a4c40087db0b7e 0x23dc16a84a90cde 0x1b4436f86230c66)) (q (w 0x1ecc0e988ef0a96 0x2cf23fec0fd01da 0x14742708a190fae 0x35c3fe88f1097a) (w 0x1ff60e988ef0a96 0x18e454986bf1035 0x1b4409786df02a2 0x2006477851d11e2))) (q (q (w 0x23da501c6bf0855 0x2cf65af8a938cde 0x188c34986331525 0xb542e187d91626) (w 0xc746774a938952 0x1b3c3c888f71686 0x273c54986df0da2 0x12a440085c30faa)) (q (w 0x74c477854b0ffa 0x2b443d807d11e6 0x14ac01e833f11ce 0x152c0e98ce88a57) (w 0xeac47647fd91de 0x80c3fe88f1031e 0xf4057852b1132 0x23cc1d7833f11ce)))) (q (q (q (w 0x23f4056887b00fa 0x226425f883a807b 0x54a25fc1c103a2 0x23fa295c05b0262) (w 0x1ff61a6837d1566 0x16fa400c0ed14b9 0x1d843ed819f18ae 0xe844da8831105e)) (q (w 0x10260f2840891db 0x1022476c59111d9 0x23fc4768899025a 0x23ac08a87911946) (w 0x12fc477854b11f2 0x32b433b8a0a8813 0x1bdc1b4865b0ede 0x1f5c4db8c6f0df6))) (q (q (w 0x1e46372854b186a 0x2c1c41d84a919ed 0x63c31c88f703ee 0x63e47486230c66) (w 0x23e447588b50f21 0x1b7a25fc4bf0d8a 0x147447886d1031e 0x23bc2a586c5097e)) (q (w 0x2ec20c7c8e90812 0x1026651837d0bea 0x63c47f84bf8e42 0xce43c6878f0f16) (w 0x21ec01e88e911fa 0x1f4479813d015a 0x23f201ec33f11ce 0xcc11c85f70dc2))))) (q (q (q (q (w 0xc441898b030e0e 0x1ac43598bfd13e6 0xcfc473803d0202 0x63e36e88fc815b) (w 0x328c47e478b815a 0x80c25680ba8f1b 0x55409680470f1a 0x8e414e806102a2)) (q (w 0x441fb80331836 0x314464485630ae6 0x1afc17b8bfd13e6 0x1f447d8311062e) (w 0xcfc473803d0202 0x1b7c47e478d815a 0xc4c01982390bee 0xe1c4f984f30d7e))) (q (q (w 0x2b43c5878d0e0e 0xcfc473803d0202 0xcc2fb8238815b 0x10d43198420870f) (w 0x142be844108d2 0x27a440d8239031a 0x13cc26384c909a6 0x1afc1898b03070e)) (q (w 0x1e2e31c88e70202 0xcfc47383f717f9 0x2abc37f478d807a 0x23dc2ef89d28f23) (w 0x23b636186230c66 0xf9c29c878d11ea 0xd343c58bfd13e6 0x23fc19f88e700fa)))) (q (q (q (w 0xf447e86df015a 0x163466a883a8f17 0x195444c88f10176 0xecc0968131008e) (w 0x10b44768151076a 0x23d460d8061053a 0xf9c64483870a72 0xbdc5fe89f30f1a)) (q (w 0x1e2c18883170d7e 0x23cc47e86df0c46 0x239c01e810100fa 0x23a405688ff067e) (w 0x55402087b28f17 0xc441e4814f1782 0x23b608086bf0996 0x274e0a7804102a9))) (q (q (w 0xcc0aa83c9062d 0x33dc47b49e9804e 0x2c1c61286c30c66 0x1e343c7862311ea) (w 0x149447e83390dbe 0x2ff44f9846f0afa 0x1e0c43d855111da 0x23e4475878b075e)) (q (w 0xf403e88f3027a 0x2b447f833f11ce 0xce63508b52815b 0xcc603478395ae) (w 0x1acc5fe83131606 0x22dc056878b8d62 0xcfc473803d0202 0x40445b878a815b)))))))) (q (q (q (q (q (q (q (w 0xf619f88e7007a 0x63a19fc3f908b5 0x17f201ec0ad007a 0x128421b40ad9722) (w 0x1e7c1f7418f87ce 0x2c0c11c43ef8e5e 0x296222dc313086f 0x1c6424486770dda)) (q (w 0x26cc4e785010e36 0x28425080be8f17 0x1e3e09289fe8f1b 0xf42476c65514c1) (w 0x185430c41918322 0x1a5c67846158c2e 0x1f2c4f04a938faa 0x16342e049e18cde))) (q (q (w 0x131c28b4bc18392 0x42407a87b2980f 0x12a405f883a986b 0xebc58e4c518942) (w 0x2bea62bc03d10b2 0x16f21b7c36f17ae 0x178430a438b8716 0x23dc316c6cf0c5a)) (q (w 0x335633688f50cde 0x1b944de8a0b0caa 0x8c458349bd91fa 0x1b0c66a8a0a99d3) (w 0x26f647e86e5137a 0x23c447b811f1935 0xf442c86d10d9e 0x328c66ac9cf1366)))) (q (q (q (w 0x16f43ea89bd11fe 0x26f647e8c5711d2 0x1c52678c72114b5 0xcb44734cfb8cea) (w 0x141c50a860a99fb 0x1c3c1be8cfc942b 0x1b7401e88590d5a 0x14e447e8c5711d2)) (q (w 0x1b0c6324cff937a 0x23d41f38c658bbe 0x18e427588f70fc2 0x1ac43678cd50c46) (w 0x152447786dd0dc2 0x14e447e8cff11fe 0x41c67e4cd5937a 0xf442c86b109da))) (q (q (w 0x88c3b287ae99ff 0x1984243801f05fe 0x1f6c2f685eb1082 0x20bc4d589b70fda) (w 0x19bc38a88291056 0x23dc36185df0106 0x18e431988f5160e 0x21ec67f86df0c46)) (q (w 0x154429e854d11de 0x1c8447f86e50a92 0x23ac4de853919aa 0x23f462b88e911f2) (w 0x1bdc2d9868c85ff 0x20a441689b71626 0x1b94361866f0e2a 0x23fc47a8b0711ee))))) (q (q (q (q (w 0x328c31186390c66 0x148447886d1183a 0x315c474803d10b2 0x2edc47b448791fa) (w 0x1bdc40b89cf170e 0x1a322d9c6e50b6a 0x19bc5c385b594a2 0x188c31988f70cc3)) (q (w 0x1b0c37285b30dbe 0x121c17f88f5160e 0x315c474872111fe 0x131c27545b391fa) (w 0x23f45d785b2937b 0xdbe1b78be08b67 0x1f1c08389a311dd 0x239c415837b0622))) (q (q (w 0x23c447b832d170e 0x16cc35986d10d9e 0x1c8447f86e50282 0x20ec0e6887b06de) (w 0xbfc0e1889903aa 0x22dc01e8859090e 0x23f462b88e911f6 0xdbe581838685ff)) (q (w 0xe1e01e8b1d10b1 0x1b4406480cd0a29 0x2c413c8084819b 0x1d1c3ac814502c2) (w 0x1ccc3a8876d0236 0x13842e184610982 0x1f6c0c3818509be 0x20843ab875f0f76)))) (q (q (q (w 0x1b1437d8823103a 0x23fc0e6854b0dca 0x40c1a6837d10f6 0x3343d98019128a) (w 0x160c47c88eb116a 0x2d0c2c8858f0b0e 0x148c06b838705fe 0xf442c8c3511de)) (q (w 0x7a45eb83cc810b 0x12a45278aee8163 0x1c8447f86e50d8a 0x2c441d80cd8dba) (w 0xe1c45b88fb13da 0xbfc2c888990da2 0x58601e88590a46 0x148c36880cd070d))) (q (q (w 0x2a066c03d10b2 0x28c235857b0a6e 0x30439082af0352 0x2f7c17180b1016e) (w 0x584066883b03d2 0xa443d81cd0a96 0x1ecc5f581030062 0xbd417b83090616)) (q (w 0x21435c86bd0d7e 0x22dc47d8c3511de 0x160c2d7803d10b2 0xbfc5a185911132) (w 0x55c0c24085870e 0x208c06f81b30ebe 0xef43fe887b0142 0x23ec1a6837b1616)))))) (q (q (q (q (q (w 0x2c2051c1e9116e 0x28a066c317104e 0x14c453688ef0d8a 0x7342a881b302ee) (w 0x2c2c1de887b0142 0xbdc3d980cd06f6 0x160c01e885905ea 0x23fc0f480851686)) (q (w 0x23ec45b8bdf0e42 0xe1c17f85911132 0x9401580b68147 0x2840da81330f66) (w 0xc4c58583bd078e 0x7a45ef80a30622 0xe1c2c188b711f6 0xbfc2c888991686))) (q (q (w 0x336c47740a3810a 0x22dc2e185230dbe 0xbfc2c1803d10b2 0xe6c38b40cd8da2) (w 0x197432d8b3d14b2 0x273c42086fd11ea 0x3343eb87d5136e 0x2c2c43d82b10aa2)) (q (w 0x22d447d834d06f6 0x161c45b88f911d6 0x1b941c382ff0b1e 0x3364dd80cc82c3) (w 0x14e42a48a6d11dd 0x23d458386c3019a 0xc5c17b87b3046a 0x1b9425481610622)))) (q (q (q (w 0x2d0c1c3872111fe 0x20ec0ea808505fe 0x21601e88590146 0x21ec24681df0321) (w 0x28e2a4854b11fe 0x2d0c36880850db9 0x2f84051408585fe 0x152c47f848d0e42)) (q (w 0x28e45b88fb0a92 0xe1c17f8cf11685 0xbfc52d8b4282c3 0x1c5c1cf8c6a8323) (w 0x26dc4e78b3d0df6 0x1f54583865d0cb6 0x12a42e180cd0fae 0x23e447588b503aa))) (q (q (w 0x148c5a1858f0b0e 0x2264051803d10b2 0x1b1437282ff0b22 0x6a61c3816111fe) (w 0x2c1c4e78b3d0e2d 0x148c2e180cd0faa 0x1b94051803d10b2 0xe4c0b088ff0d8a)) (q (w 0x4d41c381e9036a 0x6a441d809d1686 0x160c04285911132 0x33a456740cd85fe) (w 0x146c35f84bb061e 0x21ec04480b7008a 0x148c36881cd0286 0x1b94051803d10b2))))) (q (q (q (q (w 0xf041de816111fe 0x7a40da89ed0322 0x20ec04e8b43026a 0xe1c2c180850352) (w 0xbfc2c8889911f6 0x17462840a3916e 0x6d41e080a3019a 0x6a441d809d03d2)) (q (w 0x4d41c385830322 0x2d0c04285911132 0x2d5447740a385fe 0x1b4444c81350146) (w 0x160c0428b430b22 0xf442c8cfd05fe 0xfdc275408591fa 0xc6c66c88168147))) (q (q (w 0x23d43378a3f1082 0x2dda05bc6e50c72 0x1b82066c9b3152a 0xd341be88ff016e) (w 0x1c9436e86cf11ee 0x2de04288f311fa 0x23f20b0c4a10d25 0x18e411c41918e4a)) (q (w 0x1b841e781a9853a 0x1b74359830f128a 0x25140d4830e84f3 0xf5436e86e10d66) (w 0xeb20d4c8fd016e 0x18e44a3823904fa 0x1acc4a28311061e 0xabe47e86dd0dc2)))) (q (q (q (w 0xaba17fc56b0e25 0x23cc0d481eb016e 0x23f405b8279010a 0x5fe0bf819e816f) (w 0x2144798191016d 0x2de50e8716810b 0xf442c808519f9 0xf601e8859163a)) (q (w 0x2162ef86250bd9 0x29d20c8c4c316a5 0x6a61ea83d1068e 0x13b213cc7250bad) (w 0x67a157c4eb0062 0x164441887610742 0x1ac5604347936a 0xef61988918870f))) (q (q (w 0x3222230c6d114c5 0x121e18b831105ee 0x23aa13cc2791895 0x137a260c33313ea) (w 0x246226fc0df0a96 0x19b431645b38652 0x34c2cb8b348c5b 0x1bf61ed83d9024a)) (q (w 0x162c2a581d30b79 0x1c8453447478a3a 0x1ff60e38afc8eb3 0x4942c681c116a5) (w 0x4141fc84f2904f 0x20ee1158316820b 0x21662cf84ab0ba9 0x8da43dc1e5029d))))))) (q (q (q (q (q (w 0xe0c38948998552 0x23de03b815091eb 0x2e4a294c6d30a51 0xc5a47cc3dd07b2) (w 0xfdc27741a98352 0x26ee0f980be928f 0x86a527c633127d 0x176210dc3dd07ae)) (q (w 0x103428b4a51895e 0x2c0e368851495df 0x52a583cb6b0bd5 0x137a58ec1e300e2) (w 0x11bc27744df8a46 0x324c2764b3d89da 0xd1e0e383469687 0x182a5bbc6e51475))) (q (q (w 0x19bc4e18b93943a 0x23aa5f0c3dd07b2 0x1b7c31a8c35812e 0x319a625c93f0d9e) (w 0x24fc5af893b0d86 0x31464a686e517c2 0xf643378b93170d 0x2e4e49f86e507ba)) (q (w 0x1b821dec7250779 0x2a5c47c4c578c46 0x13c28a4a9798ce 0x4c451c4c678a22) (w 0x4d420d85129473 0x31ae36886da8837 0x324e36884c718cd 0x2f822d9c7250b65)))) (q (q (q (w 0x2fbc3054cd58c52 0x1c8448c866f072e 0x1a0a66cc3dd07b2 0x187430b824d0936) (w 0x146e09a851a99d3 0x26b62f589ad0d19 0x30d267ec05f13d5 0x1b0c54b4c3593ea)) (q (w 0x18e431f893b11d6 0x17e254bc94d0c46 0x162c5bb4cff87ee 0x253439089189a03) (w 0x2e1c38d86e5072e 0x184a682c58b0cde 0x1f1c3f68509063e 0xf643378d051056))) (q (q (w 0xf762c583dd07b6 0x9d2682c32f1231 0x131c6294d0780be 0x342e0ea8afc9a13) (w 0xf325a5c0fb1695 0x1abc5624d0d93da 0x344620b84389a1f 0x344e35686b718cd)) (q (w 0x318268ac2ef0f55 0xfcc21a4d178b42 0xfdc2794d198962 0x35268ec1011a37) (w 0x4ac07682f7099e 0x146454780109a3f 0x348610b8272951f 0x2a3a691c4cb09d9))))) (q (q (q (q (w 0x18409884151a32 0x34662658946951f 0x2a72692c5e10bf9 0x1c8c5344a9d8b36) (w 0x34a603b843a9a4f 0x10cc36880610841 0x24fc54b86df087a 0x1bf44994d2b97a6)) (q (w 0x79c36f889f0da2 0x2464237894d0baa 0x27d43b4843d0e3e 0x25c03e863f00ee) (w 0x15bc2378d2a80fb 0x79c2d646fd8882 0x11042ed8a5b113f 0xfcc6954d2d888a))) (q (q (w 0x284449f86251276 0x20a44d58c510c46 0x160c220894d16ee 0x34b43928919072e) (w 0x34b438f807d0dfa 0x217a03ec6fd00fa 0x217c1de807d0982 0xd7c57c407d80fa)) (q (w 0x1f603e894886bf 0x1fa21dec6dd1291 0x30d44a444c18c4a 0x1fa6155866a8dfb) (w 0x1abc35985fb061e 0x23ac49d822b0dbe 0x2f8466a86230c4a 0x312c42fc94d0dca)))) (q (q (w 0x16cc48c8903072e 0x1f437e871f0e4a 0x2a5c527407d9292 0x2a5e2e486dc949f) (w 0x24fc57cc6350dbd 0x16cc13c890310be 0xef438f85cd0ba2 0x23ac03e8949152e)) (w 0x3bd812e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725355524),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(16,124521868339641412000743429),(30,1376296),(51,8560081976655388745861),(62,15101198403),(65,4612172464368661545008),(66,13134604257418516668452),(67,7674638256169058181253),(74,3189150858733221330172583010611119795462086660),(75,1843241),(76,26125523834744210752942738446213621525698821931025),(81,125908847075538),(86,8560320682280187363476),(88,579414276066963901515499298961),(91,197370525368382),(99,130869245464505973024653331),(102,1022571721747150195846537592854),(105,1720443782971269151),(130,120960574529669),(176,1657439569220272176),(179,1139531116677685405),(191,5801001907481576369783034735730710),(196,837758051981418645),(199,1044943974328574021),(200,240188780772735502629034262550),(212,633896029395852145253445492884),(215,815239503753052293),(258,80273342496803),(269,107598678058756988245286953),(273,10773132750418941878276),(283,810742502202318980),(284,1026915284316102788),(285,1026919682631049348),(290,10847144907794660253702),(295,62870636594538024132477063),(296,126455515512999),(297,126455515504774),(302,9335106449725394895010),(303,1135024764445753439),(316,75263934305763909716959295),(317,14499618255385133416482),(333,129359047465727611898200076),(336,4612181471567781806128),(343,120960574963845),(349,139104933036257),(366,1724947384947744828),(383,9445872506202488479932),(387,124807187701924),(412,304562569583731467790135328790),(415,959375034069352613),(416,1270082716897075218),(419,4612122884635418083345),(420,37783211921961261162004511),(431,14020088513050674995245),(434,107603142224867673034735684),(437,117268165960611931365933084),(439,70427197824966591354544276),(442,9335106447525834768546),(443,9335106447525364908189),(447,8633945525139679756445),(450,8633927506343123763357),(451,761196308493181061),(453,36875816589985437895344160),(462,1720442134173540383),(468,12886466718),(469,99516540985477),(475,287229897655078177119402115092),(478,135255031382083),(494,9482747906825283887171),(495,887298196832829572),(496,896305396087570564),(497,950348591616016516),(498,124804368744580),(502,1459212463857246212),(503,247610979993596671374374518788),(506,9298194926832661831741),(512,1026937276964839556),(516,1153060609539449013),(517,1468229558850871302),(525,999917328669073543),(528,1035945575865442438),(533,9076847541189870796937),(536,633901773896644844117984641221),(539,68915450241121649538793604),(543,15053020595190753755202),(545,923326993851793540),(548,932334193106534532),(551,986377388634980484),(553,119860593524899),(557,8412530547011919970436),(560,16711868585),(563,127557107761288),(569,887303695062114436),(577,13208337187768711651407),(578,2535603292888878138225495933952025),(579,887312492832915590),(582,869298644079050780),(588,16040648878),(607,139104932602037),(608,196819494412358),(616,981902380739747986),(623,12544222866020157857817),(627,15089914065743839068194),(649,122060220711062),(652,123709488226454),(653,74357129229057803179778183),(660,127008023134358),(661,968361891083722887),(701,1135030266232471708),(704,959370086871089305),(729,1157562008531918901),(730,1724939137671037008),(733,125731864331660682236395552),(753,15436906723),(762,9445872513349582291125),(778,9187586565073144701154),(790,136904701681775),(815,309521885896220999690805190733),(816,4501491999926404235344),(819,138554371768492),(820,130307430383788),(821,138554371571884),(831,16040902862),(832,16040902830),(833,16040706222),(853,15643388477438490722354),(864,1108009767241400443),(894,17181712451),(919,14351864145614343290884),(920,1540284404713824326),(921,2150145892881844370974053398265860),(922,25942836127355921462632720756362311845709443399697),(923,623997044066210344282984095880),(924,4612140929820655869981),(925,14056855885013754445856),(926,15385147574505182109788),(927,93394131665628081068408852),(928,35062427851553545898213396),(929,3547445),(930,14020376745076497219676),(931,12986944724889839869981),(932,9998612718994336612418),(933,3547409),(934,129660319644891343849947155),(935,14352044302795457003554),(936,14352044320389790793794),(939,3547417),(940,9335178538107838931125),(941,3350811),(942,529902416524121854051689341074),(943,3547421),(944,3547423),(946,3252517),(947,3350823),(948,136904768757953),(949,14499618272979467206722),(950,14794766178158820032578),(951,14610298719827390726178),(952,14905446625006743552034),(953,64078713818876617916153884),(954,14942340130748496445506),(956,3350833),(958,3416373),(959,117658348167263),(960,114852565098911131373248581),(961,20771540433842114880613154476613959702),(962,3383607),(964,87971199090833),(965,4605248178840402741876468527505210446503575586),(966,53199193144132843315724369),(967,287230502265566441726428831764),(968,13171538282360964087868),(969,129202415255684),(973,3547457),(974,3252549),(976,3252551),(977,3318085),(979,80273342496875),(981,15385134060406556999730),(982,15532708012996233412658),(983,14610298737421724516418),(984,9335178524913900683425),(985,756685010740740136),(986,1026900988382969956),(988,1032479775975929111078129664060),(989,3449173),(991,3547447),(993,9335097462319832735940),(995,3449175),(997,3514711),(999,954843394345042004),(1001,864771401797632064),(1005,3514721),(1006,1134987379439861884),(1009,8458052039456695282286245492465732),(1010,3449189),(1011,3481957),(1012,138554371571901),(1014,3449191),(1015,3481959),(1018,963850593599782998),(1021,563006585048530982),(1022,12986944728738331615249),(1023,87971199107205),(1024,103366240968851),(1026,15237560107816880586802),(1027,1035908187637710950),(1028,684627416702812184),(1029,1008886589873487968),(1030,810728206269186100),(1031,657604719426961424),(1032,3579060210201176481821),(1033,38884340957047103400135936313234882695),(1034,9335065928322052685958),(1036,126458065182804),(1037,8412530547011919970441),(1042,1153027618216861757),(1043,29319845722928921511714845),(1052,136354073264332),(1053,1031427680908943508),(1056,1711436586065633340),(1068,1013430876867518624),(1071,76171514033104182061850686),(1072,9445872513899271258316),(1084,106115020120092),(1085,869282149525799060),(1088,1914090322020597840),(1099,689133764974657566),(1100,1067452079008948356),(1103,68010305583082145873928345),(1104,703187724824897537175839735820),(1120,574473093641759578005508784260),(1121,69823878608783297181966468),(1134,1031423831812767891),(1142,37783211976012155083948080),(1146,9445872506202152771741),(1147,92919001432212),(1148,1612345848116043817),(1154,126455917699124),(1165,815249400431542405),(1176,810733703222796349),(1178,7859263343234412232836),(1180,1117009262330716185),(1182,6493974569610130817105),(1184,7047444454062500708488),(1186,103366241173637),(1187,125908377288852),(1189,114852565098911130903347229),(1191,5192923326925279062997258722361504),(1227,103366958043227526810714191),(1228,2535603292888287698282355087507488),(1229,99517413433477),(1230,846776247090651269),(1231,210015110283326),(1232,210015110283295),(1233,12617996333166656921622),(1234,210013029818430),(1235,8523332619641111781512),(1236,31133308135730623310856224),(1237,3416421),(1238,287235338559212775893325447236),(1239,108313439240333),(1240,869294245831483545),(1241,3383639),(1242,210015110307871),(1243,3416445),(1244,3121505),(1245,62871263855893024783581320),(1246,120960709206212),(1247,309521885785522518650746675232),(1248,1071984270166614182),(1249,210014909030462),(1250,1747442840008957956),(1251,1724947384545017916),(1252,138003474981012),(1253,9445872506202152935572),(1254,15975173135897138167840),(1255,3383679),(1256,3137917),(1257,87971199090823),(1258,1013430327111630998),(1259,117112082702469),(1260,3121521),(1261,309521886338983395354844299344),(1262,945894392933638166542572634174),(1263,13208364209916567396390),(1264,188573157146686),(1265,1157564209166024768),(1266,1157562001754161216),(1267,1121523858886361152),(1268,77680752796699210191896709),(1269,1013397337601654920),(1270,8633945526239057166495),(1271,869282149525799048),(1272,13208364209916567396422),(1273,990909030104211609),(1274,17181909161),(1275,139104932864169),(1276,9187491957590903980084),(1277,810716109090488360),(1278,3137877),(1279,287230502265566441726428758036),(1280,1116981224716894238),(1281,9076847541187790422153),(1282,869283249036984350),(1283,5645379301272462032926),(1284,2892119),(1285,36876296218843253006073888),(1286,14130642861308324216864),(1287,7121258459103539544200),(1288,16712007911),(1289,7932847631706153353351),(1290,2231322579063310946033274303594518),(1291,10441334576763365851202),(1292,3416405),(1293,106691983639995675218427924),(1294,3137895),(1295,1062975421309026473),(1296,29319845722928921512034336),(1297,9076843046387410722982),(1298,130307430326444),(1299,210015110414430),(1300,564567155771003225575670390932),(1301,210014103650387),(1302,29319661241973535297241117),(1303,120960574963917),(1304,115465033895634341009743954),(1305,210015110414398),(1306,102762273749972779681742868),(1307,6863004042621361627236),(1308,122060220342407),(1309,210014908956737),(1310,5866753748655124512796),(1311,563006585048629286),(1312,57429843203460139597349006),(1313,689132662241525788),(1314,5940558740998611959838),(1315,70729281728435107755532450),(1316,120960574922900),(1317,9335178522163913654413),(1318,267426484136034849584998252561),(1319,138555177115715),(1320,9445746397715132317841),(1321,3023207),(1322,1116976830227316788),(1323,9297848145814540156980),(1324,2150158270771006118241827568320546),(1325,17181909207),(1326,103366240927891),(1327,117110606307475),(1328,37783211994028202860871728),(1329,16712122537),(1330,968383332164452484),(1331,846776247359185044),(1332,9445872513898734166197),(1333,7748722302883969331622784384090132),(1334,120960709206164),(1335,95668787273879),(1336,633901773306272447823716139170),(1337,37782510954696409239257119),(1338,1053947328648847525),(1339,136349240836228),(1340,157908964938879235701076567981177285410836),(1341,19275915559573569796066474858350149652),(1342,1139546507558756505),(1343,4612208492615790461008),(1344,3514709),(1345,9297843613625530097688),(1346,262473514794756239832709087236),(1347,725165861937872960),(1348,9076843046387410083975),(1349,725165861937872926),(1350,127554691555464),(1351,8634107674520225783943),(1352,1134993975838171159),(1353,13023928288878298587218),(1354,3383655),(1356,210013231210558),(1357,210013029646387),(1358,76472860116370793573269658),(1359,87971199107207),(1360,127005405552775),(1361,8560158544446727987336),(1362,15237433991633413062678),(1363,1044962121102721159),(1364,869294244422164616),(1365,7822108621017824526366),(1366,9445872482559699689625),(1367,3121509),(1368,114852565098911131708653597),(1369,1711436585662906428),(1370,106389051217826614903808017),(1371,87971199107217),(1372,117659019165749),(1373,14020520860264573075516),(1374,87971601784967),(1375,1035945576267300947),(1376,720662262310830213),(1377,7785255666367503343748),(1378,1044961022799683748),(1379,14130498728526183006240),(1380,12618009843965539008582),(1381,14130629347210840129558),(1382,14130629347210840129606),(1383,309521886043754414385807376404),(1384,76170960756909156876255428),(1385,9298226493818341236872),(1386,4612208487667383910460),(1387,2535603292888472296343975930331168),(1388,2535603292888472287334577115463712),(1389,77380587377131808972079252),(1390,11806767423241975103520),(1391,67102467322050530428240014),(1392,105563317149720),(1393,14130642861308592717904),(1394,56496977043998783962672026143597174866),(1395,103366241001619),(1396,208915598712924),(1397,102762273731957281459183645),(1398,140754200363239),(1399,1108003719927685270),(1400,14020088513050675290204),(1401,12581116359116990382112),(1402,102762974726248130534875156),(1403,12654903335411828588576),(1404,136905708331177),(1405,77379886400854259230040221),(1406,12986944728738331623441),(1407,3121493),(1408,38552257109160264874569080884609851412),(1409,1121518367436062870),(1410,70730683680981960566825122),(1411,115758927359171785233547332),(1412,107598936367221066481573956),(1413,8633945525140149616802),(1414,87421443252359),(1415,8458230324885248585012813404741700),(1416,14020088509750529646652),(1417,3481969),(1418,3023201),(1419,267426484136034849586005016608),(1420,70729023433484029572432017),(1421,117658348609669),(1422,6235715653377287422097),(1423,12886376473),(1424,1139547611433074881),(1425,9335097462319832473764),(1426,864776896871931929),(1427,106389051217826615440678937),(1428,138549740404761),(1429,102765963206876661629493330),(1430,117659019165721),(1431,240186967199511615050736730141),(1432,127556503273553),(1433,15772155929),(1434,14130629346660748673046),(1435,8560320698775009263749),(1436,4612208486567536721951),(1437,75564874335441879278280861),(1438,117112082899092),(1439,14020088509750529458227),(1440,240188780625143531241661005846),(1441,76170591758968490734878868),(1442,1711436585126035516),(1443,117660630450262),(1444,126035128867289459990429732),(1445,1139527817807241369),(1446,138551351017525),(1447,138549740404789),(1448,87971199107093),(1449,240188780772721991280060792854),(1450,1108007568553975958),(1451,14020088513050674896941),(1452,92919471218836),(1453,11806208975238779371537),(1454,12618126940854452674630),(1455,16711999717),(1456,117659019165761),(1457,37783211944483107388170269),(1458,7896161325634938413108),(1459,1044961022799618212),(1460,118211795779732),(1461,3137893),(1462,761195758737367188),(1463,1720442133703827487),(1464,2535603292888287801877792377241620),(1465,77380587629362529391050933),(1466,4612181471567312191536),(1467,210015110283329),(1468,633896029395861152452834492561),(1469,1153060604975915181),(1470,1135011022027219100),(1471,2535603292888140214412753074626580),(1472,37782178872765186920652825),(1473,37782178872765186920652820),(1474,62870636662092569238446216),(1475,210014909030494),(1476,102763306749625409193877524),(1477,17613853160286055090968586459025743899),(1478,1724939137402404912),(1479,9445746393866908729503),(1480,124806717800596),(1481,1035896640752042051),(1482,302090618514056439836755607574),(1483,968391031027835033),(1484,136905708282049),(1485,1121523316177813670),(1486,136904298913985),(1487,9076811512392852299974),(1488,1108009218089869510),(1489,1108003719121911955),(1490,130307430523045),(1491,7261949420530040947505290333700118),(1492,869298644079460476),(1493,1121522215256899720),(1494,616564566577125571948328566815),(1495,16712122597),(1496,9445872512250003554485),(1497,846776246755106969),(1498,14020088509750059696157),(1499,16712122599),(1500,13208422760010325221446),(1501,13208620918393929523298),(1502,87971467567237),(1503,1612345848116297766),(1504,106389051190802268360810527),(1505,210015110225951),(1506,309521886338974385955760898096),(1507,1026924081684324520),(1508,1607845547359404080),(1509,4612154449419322048543),(1510,864770297587703849),(1511,37782141979266043915526173),(1512,31133049881312491060068383),(1513,2040039),(1514,4612077878328575647773),(1515,8633945523490613641361),(1516,1153045214430601376),(1517,1153060607928934560),(1518,9445602264932722991264),(1519,77379886400857008009109649),(1521,138001327235220),(1522,17181909223),(1523,114362497957957),(1524,14130629347210840154134),(1525,103366240837765),(1526,16644243497),(1527,197369719930942),(1528,91819959591047),(1529,562998337772101663),(1530,6896633338210592205112010542325842),(1531,720660062952104069),(1532,16644571177),(1533,1035914782559625239),(1534,959382182505652377),(1535,37783211899442163177742365),(1536,11806208974137388687377),(1537,37782990615075573182365727),(1538,684626311486185496),(1539,1108003720128938134),(1540,1134986279256465449),(1541,4612077878328240087065),(1542,1026899886588960809),(1543,1112506216687542405),(1544,633896030576466281221019943071),(1545,37782141889192951520952351),(1546,37783433390988083551780924),(1547,7896021713497137275014),(1548,1720443782971244575),(1549,125355601207437),(1550,16712007895),(1551,135802303979668),(1552,869298093987987519),(1553,1612345848116322345),(1554,15053020599039849799746),(1555,1139540462862303411),(1556,13577299091390624038989),(1557,1130538760830238870),(1558,13208364209916567396393),(1559,7822306782151550607506),(1560,968373436358566035),(1561,1116998822943662096),(1563,37782510954696409776373792),(1564,3579078226249960112160),(1565,136354743525417),(1566,12986944727089064181789),(1567,12986944727089064615968),(1568,130307430523052),(1569,2352999702804366491168060356165652),(1570,61662338040781445480423556),(1571,1612345848116322342),(1572,210014103674911),(1574,936862535100989575),(1575,990909030104211613),(1577,139102516822221),(1578,990909030104211589),(1579,17181909097),(1580,13208985767694482341989),(1581,981897982156210240),(1582,74961075454362628134158481),(1583,13135108664975164244003),(1584,122060220391559),(1585,115758115495227372037423126),(1586,13134644787616139747396),(1587,1108007568553951367),(1588,208915598712892),(1589,140754200363223),(1590,968387732626989206),(1591,14020088509750529450013),(1592,1117010915759415428),(1593,3791284592382776944835789979695616435442204676),(1594,127008492937426),(1595,13134604256868827963428),(1596,1139542110049312935),(1597,1459212464192790532),(1598,107598678076773038438522948),(1599,77380587498735597255950484),(1600,25636462686),(1601,881448370657337264750505599044),(1602,9076870068535266394327),(1603,990910129817165981),(1604,108312969494662),(1605,8634103167071704154212),(1606,1108012516356300950),(1607,8117535783463230546077),(1608,210014103388219),(1609,1121518367436087431),(1610,70730204196258027511496836),(1611,127556637491281),(1612,981902380337037398),(1613,115465033810065948089704470),(1614,7859258830839094722707),(1615,1139540462862303419),(1616,33249297426095927156260905),(1617,139104933036225),(1618,1044962121573073032),(1619,1134993975838253151),(1620,74357129229057800495366290),(1621,309520072249205632218914324512),(1622,14942340134597927993410),(1623,14610298741271156064322),(1624,2352999702804218903692025400631321),(1625,12581228961202705154098),(1626,106390084249006641569333277),(1627,12617949347),(1628,869294244891959444),(1629,633894216007091187666863816720),(1630,64382642513860942950875268),(1631,13614134027244725207072),(1632,267426484136043858984283013152),(1633,118211795656837),(1634,14020088509751603462235),(1635,127552476291141),(1636,1044949476047986823),(1637,8560316187477793636484),(1638,74357498236005667501834374),(1639,8560298169780749336712),(1640,127557309087877),(1641,959382182505652371),(1643,2352999702804366491168061698342932),(1644,77682819084194710240870467),(1645,74357535088955371967389858),(1646,578539513939231817111603161702168001265705),(1647,968389929234120836),(1648,68916594074382001775902852),(1649,16040730798),(1650,1468220762757849127),(1651,102762421323925919113617413),(1652,74357498236005669179801735),(1653,16711983319),(1654,846776247694631065),(1655,210013633888318),(1656,139104932782273),(1657,1153045214564835488),(1658,1153045213557817503),(1659,37783211994028203599167568),(1660,4612122919274128515125),(1661,210014908956751),(1662,8301796028927767134343),(1663,1062977070778040533),(1664,1720443783642538049),(1665,14130755463394307489842),(1666,12885450793),(1667,8560081976655523029127),(1668,139102651064525),(1669,12986944728738331566097),(1670,579414275993122874328551260319),(1671,1112516666679009444),(1672,1044962120297414791),(1673,138003609215111),(1674,15385134060406556999733),(1675,123709487833223),(1676,125908376780947),(1677,125908847075476),(1678,1031445275242569881),(1679,968373436022988947),(1680,1044928033423687717),(1681,120960574455955),(1682,1044962122512498852),(1683,9335178524913699397813),(1684,1044949476048183449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693879,get4 s2693879 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693879 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16cc13c885f1205 0x1bf438f85cd0ba2 0xef4367893f00fa 0x17244fa42799292) (w 0x252404b88eb04f2 0x1f603e84b100fa 0x341210dc6cb0435 0x240c36e8bb106fa)) (q (w 0x293c3f589ab0436 0x23ac49f893b11f2 0x188c31f86330c72 0x18cc5c9421b8dc2) (w 0x162c390894d0c46 0x9e603e89370436 0xef636783dd127d 0x1f449b82790dbe))) (q (q (w 0xef449b42798436 0xef636f821b00fa 0x188c3198cd9127d 0x24dc2c58729077a) (w 0x1f613c821b00fa 0x293c03e8c1d1265 0x133c29442798de6 0xf763688bb6877b)) (q (w 0x1b441978a6311d5 0x1c8448c807d1266 0x1f610d8279129a 0x206a10dca0d0e35) (w 0x3ec536427980ee 0x1bf611e82708b67 0x10ea42fc3f70865 0x124c21a48eb881e)))) (q (q (q (w 0x4c4289806111f3 0x24ee2c685bc9233 0x24fe0f780f90329 0x29b24a6c24b04e5) (w 0xfdc4de4a4f8202 0x1f603e8948937b 0x237254bc4cd0a29 0x22642fc4b9381da)) (q (w 0x346244cc6bb0bfa 0x15ac2754bb781de 0x30d6080831297c3 0x54a625c4450b55) (w 0x9e40a84c5180ee 0x5ae0b5834a84f3 0x10d266ac06304e5 0x11c4200406980d2))) (q (q (w 0x1f3a66cc43319a2 0x256c008800b002a 0x3b407e87ce9a0b 0x145420f8cde9a57) (w 0x1f3a20fc6d30a26 0x1a0a66fc0eb01ee 0xbd41874d2d857a 0xb645234d2f8456)) (q (w 0xc42748400948f 0x2bac0e08af29a63 0x1b4c6464af38a96 0xe6c1cf8a58991b) (w 0x34d61c4887e9a67 0x34de2a486e51415 0xdde1478377193d 0x2c00880151011))))) (q (q (q (q (w 0x133454e4c9f90de 0x12c40084a9d8ac2 0x8c1374d398956 0x1c8456d4d3b805e) (w 0x1b941b38ab09a7b 0x28be2b48a2e9563 0x22d269fc3291179 0x350e31a8d41812e)) (q (w 0x195462f8aaf0ded 0x42448d4c5f91a2 0x3b407e82049237 0x351654a8bbe840b) (w 0x152c2c881c11885 0x28ae51585029a8f 0x2efa6a4c56b149d 0x188c5dfc20d0412))) (q (q (w 0xcbc31f88b49a97 0x1b845b9837d117a 0xc4a46cc8d90e3e 0x27ac44a4b738d7e) (w 0x53a6a6c115024a 0x225402f81e7040a 0x81608a81251a9a 0x22562b786690e19)) (q (w 0x237a6a6c22b1589 0x18ec37048d991b2 0x35166a287e09a9f 0x23526a8c2311645) (w 0x35563198d539a96 0x1b726abc1e507a1 0x35661be86391762 0x27d445a832f117a)))) (q (q (q (w 0x131c4a34d5b8dc2 0x357e3378c489abb 0x32126adcd5b11bd 0x1c8446f4c858bc2) (w 0x162c23088c89ac3 0x18343f7882d0e36 0xcbc45a88df0cde 0x8246b088bd072e)) (q (w 0x2be445a4d63841a 0x1c8445e86cf065e 0x358c46a88df1ab6 0x23666ad88d9119a) (w 0x2be26b0cd611ab5 0x3f418b4af98d9e 0x35963118a109ac7 0x1acc2fd8705061d))) (q (q (w 0x2344531822b0d5e 0x22d46b288d50c4a 0x188c6ad832f11be 0x23666b088bd11b2) (w 0x35364628d4d11a1 0x17b25f7cbef0c19 0x235436186551a8a 0x188c31d863511a2)) (q (w 0x82419788b50dbe 0x2364471820d040e 0x35c5804d458da2 0x23443618c5e9603) (w 0x29b4083887698bf 0x236447185390aa2 0x18e462f8549118a 0x238c37286df0c46)))))) (q (q (q (q (q (w 0x23326adc6d111b2 0x351445e8d5b173a 0x1b3c6a986e09a8b 0x23526adca950dba) (w 0x17b4042862315da 0x1b0c32a8d5b0fc2 0x35026adc20d040e 0x23426a0c7690c76)) (q (w 0x23644718d411ab6 0x81445a4d418e4a 0x8241cb8327065e 0x22f46a288c90416) (w 0xcc442a42059a82 0x8166a088bd040a 0x2352104cd431aa5 0x1c5c3378d439422))) (q (q (w 0x20c410486e5072e 0x8143c387bf0fde 0x23644718d41117a 0x1b1425e87aa840b) (w 0x352a104c20d0416 0x19542f687e1152a 0x18e446a88d10d86 0x238c10682070c66)) (q (w 0x5523c3c62311b2 0x162c5c348d18202 0x1b3c46a8d418dca 0x1b7c3598c349a97) (w 0x2e1c31688d49aa7 0x2efc6a14d5b8e2a 0x350e3c3882b0fda 0x3586372858b0e29)))) (q (q (q (w 0x23246a18d4b0dbd 0x236447187871a8a 0x1b7a6a1c205119a 0x353445a4d658f0e) (w 0x20a431486250412 0x1abc3678d4b11aa 0x236447186e51aca 0x8144668d451192)) (q (w 0x2bd2102cd430f0e 0x4045ac47878a92 0x82257ac1fb11b3 0x132c64e42098dca) (w 0x17f42388ad2993b 0x7946864d438bf6 0x35161b68d2e9a1b 0x21da102c20511bd))) (q (q (w 0x35c07d830506ce 0x22e436382070416 0xcac45a4207840a 0x81445c8b59116b) (w 0xd9c45e887703de 0x81c10288b906b6 0x13b243bc8c50efa 0x1b1c10389b71576)) (q (w 0x21dc3be82051172 0x1b1c3d584bb118a 0x82c10682051172 0x82e6a588cc840f) (w 0x22e4103832d10a9 0x70c49d4207840a 0x81e3728206841b 0x17e23bec46b0879))))) (q (q (q (q (w 0x2efc46a485588d6 0x355436f48778d9e 0x237c10387eb10ee 0x22f43b4820a90ef) (w 0x21dc31186df0652 0x22e4103882911be 0x1a2462f4207840a 0x162c6b08d5b0b72)) (q (w 0x152441487d70dca 0x1da446682070a3a 0x81419488b88417 0x22f4104820a90ef) (w 0x22d2103c20710ee 0x22e410382098c7e 0x82445c4207840a 0x81c46f4209840a))) (q (q (w 0x11e41568668840f 0x21de2c585b88417 0x237c370820911bd 0x22d43908d3e916b) (w 0x238c46f82051172 0x15c43874205840e 0x22d638f86e0840f 0x176a45cc2db1709)) (q (w 0x307446448bd8926 0x552102c209040a 0x20b4677420980d6 0xef609583bc918b) (w 0x237a464ca1d170d 0x11bc6984205840a 0x23562638b02919b 0x185246fc1011a55)))) (q (q (q (w 0xdec49f46158d9e 0x24ee3148c2291c7 0x2ac249fc0131939 0x144614ab18d8e) (w 0x1ee636287b89187 0x197a3f1c6c90fc5 0x234c65d465f88b2 0x27a601889e89577)) (q (w 0x3282581c58b19f1 0x7346584b858c4e 0x43c0038112977f 0x186c357861e821f) (w 0x186e3138c2c8227 0x2d8a30fc0631185 0x148c5df48c38d8e 0x10e40188cca96c7))) (q (q (w 0x23f403a884c977f 0x23f40318a769847 0x2e8e0648ba2985b 0x317e29d8547087d) (w 0x3276389820b0331 0x1b6a1f7c20507dd 0x11c43894ca18d5a 0x2ff41b78c349963)) (q (w 0x40436e86b10d66 0x1bec57f8b8886df 0x2bfe36286a30d52 0x9cc13b82b71631) (w 0x140a58cc22b1a5e 0xaf46714cbb8b16 0x322e4bf8c8a99f3 0x161426181170a05))))))) (q (q (q (q (q (q (w 0xfb43cf87510e5e 0x11ac334479f840a 0x32f60848cbc9a57 0x6d40db81db02ed) (w 0x10fc2a084dc82ef 0x6de102800307de 0x28642a9878109b9 0x1d4c0744d31936e)) (q (w 0x2fda074c2050e5e 0x3b40a7472f81fa 0x10dc61a47538256 0x7ec0aa44378202) (w 0x246c35f89d697ef 0x34fe2c5896a9237 0x113c1ef857d09e1 0x91c13744f18886))) (q (q (w 0x4b4094880a9a97 0x35561e489f49a9b 0x355418886b314c5 0x356e08088d912ee) (w 0x1f5433689cf1891 0x6e41e185bf058e 0x1c3439c89949acb 0x163433484a91aca)) (q (w 0xa3c42688b112d6 0x4c4023804d148e 0x6e40fb81e51122 0x2aa40a8898f1302) (w 0x14e403b8a6316b2 0x2cf427789f307be 0x1afc17b82f5044a 0x32dc18b86b30d72)))) (q (q (q (w 0x3596080883b0622 0x19543c8c7910109 0x154436186371312 0x35544c089951122) (w 0xd34080826b02aa 0x359410b837b06fa 0x9ae115891b1ab6 0x35561e2826702a9)) (q (w 0x4046aa807704e9 0x112c2108cce9aab 0x132c09582491686 0x1b844c78a77051e) (w 0x5440fb83c9009a 0x9ac6aa826302aa 0xdf41bc8101041e 0x356c6b2837b06da))) (q (q (w 0x352c14742639236 0x13c4228805f148e 0x84c35f82f71686 0xdb41bd82630626) (w 0x4046b2837906fa 0x203a131cd5b1236 0x212c008800b002a 0x13c645e85d684d7)) (q (w 0x3a2425ca091345 0x22f608f8123024e 0x2e1a504c6a119f5 0x1442894a0d941a) (w 0x1142894cfb809a 0x2e3438d4d4b8082 0x117c32c8a58971b 0x117e10285ef0bda))))) (q (q (q (q (w 0x2e8636984131741 0x1c52034c3f900d1 0x102a6aac6eb0b26 0x165452c47a98f52) (w 0x1c2a6adc2050b26 0x16f26b2c8610cca 0x2526b3c5c108b2 0x8145c54095840a)) (q (w 0x1cd610287349717 0xa399c2050e65 0x8143b84003840a 0x26610280988ee3) (w 0x1dba273c20509cd 0x8143a7476f840a 0x9ee102827a8e9f 0x2962639c20518e5))) (q (q (w 0x8143c54a59840a 0x8161028d328f17 0x29da699c0eb14ed 0x1f426b4c0eb01ee) (w 0x18bc6424d6b8eda 0x18fc03b8276990b 0x9bc11e8c469adb 0x188c31b80771312)) (q (w 0x19bc3128bee988f 0x14ec66b4d6f8bbe 0x444054d718b0a 0x35ce4ba80150016) (w 0xec3d582fd01d1 0x740c085e7018a 0x1bec37b85011346 0x26dc3e384e109ba)))) (q (q (q (w 0x3584414882b1432 0x12f403e86e51a6e 0x10fa074c58b0d92 0xec23f82fd8006) (w 0x16e400e83e9018a 0x138426e85011346 0x20bc50c87c70fb6 0x1b2425e88291056)) (q (w 0x74c65a45e78b16 0x2fac17b8808996b 0x11bc6584d75861e 0x35de23484349963) (w 0x2a8413a806f1011 0x18dc30c4d798c6e 0x2c126bdc6bd0d66 0x147c4d14b058422))) (q (q (w 0x35fe11986009afb 0x13ca6c0c2ad011d 0x1e4a6c1c3f901fe 0x25c4ba4d85809e) (w 0x192c328870c9b0f 0x362e35f8bfc9b13 0x4044e98311090e 0x363e07c886e9b1b)) (q (w 0x102e3d787a10815 0x3646096806113dd 0x6ba294c1310a51 0x3443c941af97d6) (w 0x3464e9814f0622 0x1e4c1348b0d05d1 0x1acc076830f075a 0xa0c37086dd01a2)))))) (q (q (q (q (q (w 0xeec0d7828d0512 0x3464c783bf0782 0x6be0a980c902a9 0x263a1ddc32b11f5) (w 0x364e1e083bf93ea 0x34606889130776 0x273c1ddc6e51385 0x193c3258cfe9b2b)) (q (w 0x365e33782a099ff 0x327c6c9833311f5 0x1144226844701a2 0x12f450c84dc81a3) (w 0x20a436285490a3a 0x33fc6b083e712b6 0x33ac31c89690bf2 0x192c39089930cde))) (q (q (w 0x25c6b9898f0c9e 0x23ec228844d088e 0x18e467f4d9392fe 0x26dc3a283d09b33) (w 0x147469b88290372 0x1524372858b1ac2 0x256c52d86c512d2 0x2962068c0d11b32)) (q (w 0x364c068465d8cba 0x3464bf866f131e 0x361a3a2c6390dc1 0x15e2068c8fb01a2) (w 0x25c22884471b32 0xe0c328864b0e16 0x23ec06889931b12 0x3464bf898f1b26)))) (q (q (q (w 0x264a6c3c4030981 0x36663908d938ff6 0xdbc2bc870b1b25 0x1b7435989b10dc2) (w 0x194404b833310de 0x36643258451088e 0x3622328c8fb047e 0x362614489931752)) (q (w 0x263c06882c90ca1 0x10de4eb843681a3 0x20a328c0ff17ed 0x1c946b986550b16) (w 0x364e228844d088e 0x3446ccc32b1225 0x18fc3b440d191f6 0x367639089f49b37))) (q (q (w 0x367e0688993131e 0x34257acaf504c5 0xc444b43bf877e 0x54c21e858b0b22) (w 0x18fc03b8b5916ea 0x1c946b984b90952 0x111c228844d04d6 0x333a6d0c98f0cde)) (q (w 0xc40d781531b0a 0x17e4392807716b2 0x188c312897f131e 0x192c22682c91b42) (w 0x367c06882e50c9e 0x282a6c2c3bf0796 0x35cc2a4858b03aa 0x33ac392895b12d2))))) (q (q (q (q (w 0x18944bf898f19fe 0x114422684470c46 0x32626d0c6e50cde 0x18fc5ba858b183a) (w 0x111c3928d730952 0x36843378451089a 0x118464c4da1931e 0x263c3928d730a42)) (q (w 0xefc6c28c9f1b42 0x344172826b1b3e 0x114422684470592 0x9ae00187a881a3) (w 0x263c1dfc6330c29 0x3444c3864f0c9a 0x193c32683be81a3 0x1ea607b814a877f))) (q (q (w 0x53a6c2c1230a05 0x1240bb4d9f8252 0xf20bbc00d009a 0x3bc0a74da1812e) (w 0xd345da8ba89b47 0x4ac07781509753 0x369625b82ea976b 0x263a6d3c3291225)) (q (w 0xa2414182e715f2 0x32c1f042e781a2 0xe244c94da98062 0x28dc2fd4dab911e) (w 0x192c146828912fe 0x363c4474a378c9e 0x36b604880b89b1f 0x52a6d7c04f0841)))) (q (q (q (w 0xad452c4db1825e 0x36d6198886e9b67 0x264c6cbc6251b2d 0x3445994db78e3e) (w 0x36ee6db89749b73 0xc44383818d071d 0x4044f9826702aa 0x34414682831aa6)) (q (w 0x1b7c35986b10dc2 0x369e06889291b4e 0x36f606883291251 0x36fe035822904e5) (w 0xc3c18980f9071d 0x370e14682831b83 0x2e242ab8aff1965 0x35c07c888f06c2))) (q (q (w 0xc440ed838e95ff 0x370c1338aff02aa 0x264c3728bf3115e 0x344494828d0506) (w 0x2cc45c64267897a 0x19bc31280710b16 0x99c38f82eb12ea 0x177c3648dbf0802)) (q (w 0x36f44898a370bca 0x1b7c35986d112d2 0x1b846d3895b072e 0xa241418db910de) (w 0x34449482c9088e 0x99e4c782e7130e 0x25d403b8da50879 0x36fc4ad84010a3a)))))))) (q (q (q (q (q (q (q (w 0x111c14482831b4e 0x25a451b85e501a2 0x263c13386df0da2 0x21bc2908dba8507) (w 0x1b441cb89690506 0xb2451b86e10dbe 0x261c4c780d11252 0x244a133c26705ce)) (q (w 0x99e13382839b7a 0x23ec223c32f1251 0x99e1338aff81a2 0x2cc62038127174d) (w 0x363a5d3c0f9111d 0x1d943b74cb383a6 0x150437b47658446 0x4bc28946e78dce))) (q (q (w 0x99c31f8afe9b1f 0x2bfe359830e84cf 0x1082133c267131d 0x1441294da580a2) (w 0xb9c14482529b4f 0x160c0bb4db984ce 0xe5c6a38c43115e 0xe241d3888f021a)) (q (w 0x24a4228828d0512 0x36e4002800d01a2 0x28dc36484d301ae 0x36d20bbc26704ca) (w 0x34449481771b86 0x5de184826704c2 0x5dc2a585491b55 0x256c6a98db482ef)))) (q (q (q (w 0x263c068892902ee 0x5de133826104ca 0x21ba184c1d71965 0x1474290895b1aa6) (w 0x5dc36f86d112d2 0x99406889290612 0x5de4c7826704c2 0x99c13286e1131d)) (q (w 0x24a416483971b6e 0x99451b898f01a2 0x346173898704ce 0x25d40bb8aff0dbd) (w 0x99c132826101a2 0x1acc36f40d1931e 0x9944c780d10626 0x16f2068c26704c2))) (q (q (w 0xa0a0bbc5490a3a 0x99c144825101a2 0x26c45a140d185ce 0x1b7c08086b10d66) (w 0x25fc50c8ae484cb 0x12f46b080e91052 0x261c337864b0a3a 0x1b14327864d0c2a)) (q (w 0x264c39289750a92 0x2d62133c6e10e42 0x223c141c1ef01f6 0x244c1958ab111f6) (w 0x20a44ad89b704ca 0x30744b48d6104ce 0x19bc390899308a2 0x1c944ba8615130e))))) (q (q (q (q (w 0x21bc370864f0c9a 0x116400f879e84cb 0x17ac37b8407080a 0x177c04284c10cc2) (w 0x25fc36186550c4a 0x250c320895b19fe 0x26dc4d585210dca 0x20ac3e387ed1052)) (q (w 0x99e2c5866f1ac2 0x99c69b81411345 0x162c6b0882b0f8e 0x25a20a0c66f0a42) (w 0x261c1328141183a 0x1c844ba89930c2a 0x1b84327864d0e4a 0x32c03087928283))) (q (q (w 0x6c40a781530ffe 0x49444788af03b6 0x1f6c4d18747022a 0x1c6c415882f0f8e) (w 0x256c28e83a7072e 0x504494828d0512 0x193430a89870cde 0x114422685a90c9e)) (q (w 0x25d460e89690b16 0xc42132c6e10e3e 0x244c08089f30e0e 0x1b7c35886b30652) (w 0x50449486e104ca 0x9960a089291b6a 0x50437085af0e52 0xd845d3831084cf)))) (q (q (q (w 0xca448986b3069a 0x50449482651326 0x210451b8da08513 0x26dc19489130512) (w 0x261c1cb83bb1052 0x1b940a089290d9e 0x9944c9826712ea 0x50459942658dbe)) (q (w 0x223a0a0c26510de 0x95c306426583de 0x95e4d587ed010a 0x18fc414882b11f6) (w 0x5043118d931ac2 0x19bc32a85df0d86 0x2a543f28cdc84cf 0x177c40b881d103e))) (q (q (w 0x256c2d9888e8513 0x1bdc29c85490aa2 0x25a431f88fb0512 0x504361862304ce) (w 0x261c33786550dca 0xa36199886e84cf 0x502173cd891b31 0xb7438b43098c7e)) (q (w 0x23ea16ec66f0dca 0xf52173c30905ce 0x1bdc1a6855104ca 0x1b0c32a82891082) (w 0x18e44bf40d181a2 0x19bc37280d104cb 0xefc4c381410c46 0xc246d0897511f6)))))) (q (q (q (q (q (w 0xc2447d828d05ce 0x504133826481a3 0x1c844c9872512ea 0x23ec14683bf01a2) (w 0xec44e140d18612 0x1fdc41688410d1e 0x1fac54a87ef136e 0x996372866f0caa)) (q (w 0x23ea133c3970e35 0x111a0a0c1410c7e 0x53a068c14101a2 0x195c52c414181f6) (w 0x2a5449d428d8cb2 0xc265668b8685cf 0x79c09787ff083d 0xec602d8152874f))) (q (q (w 0x1c52068c0d1131d 0x17ba1dfc58f0cf2 0x140210ec21d07d6 0xa223c47f1412) (w 0x1be208bc117023a 0x2e1a08ec6e906aa 0x154459343558dca 0x1c8c2b888f4889b)) (q (w 0x16ce0358bf688a3 0x1832320c0f9029d 0x192e3378b870d3e 0x2cc2326c06b0f51) (w 0x7bc0a0464f8486 0x19e60f283ac8283 0x13723c9c3611295 0x156a3cfc3e91906)))) (q (q (q (w 0x34d22adc76d0fa2 0x1b8c38a476d86fa 0x1ba437c47d18e22 0x77c0fa88a68dd3) (w 0x223e1cb871690df 0x3b4457c0610fb9 0x3e41bd8a2891eb 0xd461a886e891f7)) (q (w 0x1ba61be872307a9 0x201247dc1ef11f5 0x20da489c6490c8e 0x1a32494c1e703f2) (w 0x1ba24a1c47f0912 0x1bb41ce495b83f6 0x1224375843e873b 0x21d24b4c71b0e32))) (q (q (w 0x4843a6497583ce 0x344147412182b2 0x1d360688812851f 0x2bea409c0d113d9) (w 0x34439b497f81a2 0xe1606883848e6f 0x2c2a4c3c0d115a1 0x3441bf498f81a2)) (q (w 0x264e0688a7486ff 0x9724e1c0d11821 0x3441ba425d81a2 0x27b60688b7886eb) (w 0x253a005c0d10015 0x344538494f81a2 0x28a60688bd69413 0x52008c0d10021))))) (q (q (q (q (w 0x3445ef401581a2 0x29c60688c94946f 0x2c253ac0d1151d 0x3440d440b181a2) (w 0x291e0688a468353 0xdda547c0d11a71 0x34458c437781a2 0x2b460688d0c959b)) (q (w 0x2012068c0d11609 0x4a43ee4ae58642 0x219c0f5885295f7 0x7ec4434b05940a) (w 0x2c4064b0b83de 0xdae3a7836a9633 0x316a4a7ccb7129d 0x15842b781e719ea))) (q (q (w 0x2cc607687d2964f 0x31a599c6370865 0x8f44ef40c782b2 0x221c0f588749687) (w 0x4458c486f90de 0x291c1e64b19802a 0x291c1e94b799026 0x2b441138276974f)) (q (w 0x3514378889497af 0xb645bd8a471412 0x2b2374c37d0dd2 0x3492056c22b0c7a) (w 0x7c45ac48958c62 0x30460f38b5897bf 0x310e109820f0625 0x9ca641c5df0bdd)))) (q (q (q (w 0x22c3344c95848e 0x32ce0cc87110112 0x25d65458975110d 0x2a2e0ed81e31069) (w 0x2a2c43a81ed106d 0x17c632a85f09517 0x227266ec0cf0329 0x21fa67fc1e103ea)) (q (w 0x32ca686c1fb03e2 0xc4418b86b90456 0x11e40464d258712 0x1ae41128cb30e22) (w 0x33b441d8199062e 0x32ce1c480f9133a 0x1704676c4a9107d 0x190269ac1b903da))) (q (q (w 0x294029464183b6 0x3c4081880880a7 0x2e4c4074d3790a2 0x17c038806b108e) (w 0x10d431e8d2a9a73 0x10d2695c0770872 0xbc40634d478972 0x45c23f843e818f)) (q (w 0x3842e08c3f1ace 0x45e1ec858b027e 0x89404686b91495 0xc5c0cc83111a4a) (w 0x11c0d842f1933a 0x5945bc447f8366 0x292c409847e9497 0x2de6525819488ff))))))) (q (q (q (q (q (q (w 0x23261fc3cd05be 0x64c1e6847705ca 0x11de525881316f2 0x29a2374c7230dd1) (w 0x29e25bcc37d17c6 0xc9a53cc5390ca6 0x291c13b4be3847a 0x34961158d450c7a)) (q (w 0x359e02f812d0295 0xc4411482f70fa5 0xb7c4094d89862e 0x355e6ab83d51b27) (w 0xdc46ccca471385 0x36ae3918d570702 0x9ba6daccb70dd1 0x31426dbc24700be))) (q (q (w 0x1d9c1224db9822a 0x3640708002848b 0x38633b871681b3 0x18c6125863104e5) (w 0x1e7a3b3c07713d5 0x36ee4d58a190bbe 0x2f7a6dec1e71b55 0x9944ef4bdf81f2)) (q (w 0x126430c4dbf920a 0x224406f88708c33 0x3716067834a9b87 0x219a58acb150d25) (w 0x14026e3c88701be 0x1f2c3ed89a3022e 0xa641b54117897a 0x1bec37b833b056a)))) (q (q (q (w 0x1b942a4899f144e 0x1d1c2a58a1a8533 0x2dac67742b5897a 0x177c38886530bda) (w 0x1b941b08b7e8a03 0x19dc33a845e9437 0x192a513c69f0dd6 0x1f243e587ef105e)) (q (w 0x81e38f820696ff 0x27fa6dfcdbf121d 0x18d45764dc98a96 0x1c54316890e95db) (w 0x2764420462d970e 0x372e198887093b3 0x30446e14dcd97be 0x37344488a1b01ae))) (q (q (w 0x30465f988b1097a 0x373e094812d14ed 0x2b3c06b8b591b85 0xa626e8c8910aae) (w 0x20bc37d8b770302 0x2d4c3e287cb136e 0x162c2a489ff1346 0x11da0c0c6e5097a)) (q (w 0xa661bd899d14ce 0x11fc16f804d04dd 0x268c2f88583042e 0x1ef402089b30fce) (w 0x32427181390f6e 0x26746e7829901ae 0x13d447084bd06f6 0x172421a4477822a))))) (q (q (q (q (w 0x283c409847f07a2 0x4e4616804d009e 0x11dc4ce80c907ce 0x13d41bd8bdf0532) (w 0x19546e888e104aa 0x25dc608892b1402 0x1b9425e81150302 0x21c209ccbf31162)) (q (w 0x25dc0c0811f0c82 0x4e45f988b11b9a 0x35c47b8dc288ef 0x11dc4488a1b0f7b) (w 0x10d223bc139097a 0x1724172804b135e 0xf441e681ad032e 0x77c4098a4b08fe))) (q (q (w 0xeec50e89de8097 0x8f41c989890cde 0xb7c50783cd1542 0x2b3c29c8c2d0096) (w 0x47c0c089770caa 0x3c407c8a7710e2 0x77c4ce829901ae 0x238412a84bd06f6)) (q (w 0x4e45f988b10dca 0x2b3a025c4771256 0x22442ab86550f7a 0x12f437281390096) (w 0x4e612382748097 0x21c40f383ab1b9d 0x2fc050898e835b 0x12a442682e5079a)))) (q (q (q (w 0x22c223bc8e10942 0x6b43b347bd904e 0x26be2d18838835b 0x283e18b82291b9d) (w 0x25dc0d6c13d0359 0x26746e74a679b96 0x53a608c3890c82 0x162c5a94a0f941e)) (q (w 0x74c2a584bd1b9b 0x25a26e8cc111122 0xc50c89ab0f3e 0x1c6407187d70d3e) (w 0x30e42c585e71442 0x12f41cb82b50e8e 0x49c61cc1d30a96 0x30444488dd10246))) (q (q (w 0x265403e8a671b96 0xb3c2478b8a94cf 0xee40d0819f0e36 0x1f2c3cd8761105e) (w 0x6fc2cb89a30f9a 0x49403e8555059f 0xdd4158834d072a 0x22c41c4889111c2)) (q (w 0x195c3f187c4891f 0x165c16789a307d2 0x273616a89cc8fc7 0xac4448848f0fc5) (w 0x1f41a683750712 0x22c41ca812511c2 0x156c1ae82ce891f 0x19d433b879f14b2)))))) (q (q (q (q (q (w 0xe7438d869f0a4e 0x28644d5882f16de 0x165c4d187c50f96 0x85c5134527897a) (w 0xc5c5b7839d0e36 0x1f2c06b89ab105e 0x165c4d189ff0f8a 0xe54092807d0a4e)) (q (w 0x299c4ca848f1162 0x3e40f682f0891f 0x12a44268dcb0712 0x152c3ea88911782) (w 0x268c5a989b30a72 0x494247858d0392 0x265425e8a671162 0x165c5f48718891f))) (q (q (w 0x49469386e30742 0x149c29c83b68a4f 0x28040fd8dc3024a 0x23844bb86e903ea) (w 0x7bc17843b79256 0x317a178c37d01f2 0x19dc1938245848a 0x1c6c54d8cef0cea)) (q (w 0xb940ea884c8a4f 0xe4c23b83cd0b82 0x29dc01b8c2d0a4e 0x9540ef829901e2) (w 0x152c448899d11c2 0x68401c83268ab7 0xe840e18a9b0a4e 0xbc4438855b1162)))) (q (q (q (w 0x1efc3b087d5105e 0x268c3e689b30f96 0x14e42a588910b16 0x2132178c37d04aa) (w 0x17c023855b817e 0x305c25084a9148e 0x283c0a785b905ea 0x35c0dc87d50622)) (q (w 0x268c4ff8b531366 0x162c47084bd09ea 0xa64458479f86fa 0x35c6e181b90386) (w 0x238425e89ff16a6 0x1e7c2c587e390e2 0x26541db892b05e2 0x21341e0824e85e3))) (q (q (w 0x16e40e884a108ee 0x286402f87d70b7a 0x152c2c584e114ee 0x224406b80ed01fa) (w 0x7946088a0f1aae 0x49408f88b110e2 0x24ac1be83b705e2 0x12f40258995091e)) (q (w 0x9ba025c8e100fa 0x8ac4268d3905b6 0x7145ad424f9302 0xe54193823d049e) (w 0x93e3e6879b0f7e 0x2fcc1dbc1ad1161 0x123e4bb8dcb08ef 0x359c0a5806b14ed))))) (q (q (q (q (w 0x1f5c1f387b8941f 0x12a415585c30bfe 0x2c7417a884d071e 0x8ac18b83131722) (w 0x285a1c7c5490de6 0x1bfc23283410b12 0x22840c28cb50df6 0x2a043af87d71042)) (q (w 0x2fd46b887c11432 0xd840e9838f01ae 0x22c443886411122 0x454092811f0246) (w 0xebc24785490302 0x12c4c0807d097a 0x11dc0c089768683 0x9546168d24871f))) (q (q (w 0xc5c078899d11c2 0x2604232c22b06f6 0x17fc17b8c2e88ef 0xd3418b8307061e) (w 0x134c56786fb0ca6 0x2e2454088210dca 0x11dc4488dc30aae 0xe3c4c0822b097a)) (q (w 0xe3e1a0892b0096 0x3f453b805f1a49 0x21c40f28b93141e 0x454092811f1162) (w 0x23841a0892b071e 0x24aa1a0c04b1302 0x21c4693838f8662 0xc5c18780f90d72)))) (q (q (q (w 0x22c223bc5710712 0xdd415881ad059e 0xe5c4708317069a 0x8ac23b88910aaa) (w 0x19bc5dc42cf9302 0x165c4f089a2891f 0x18c44c481ad1162 0xb3c07e8a7700be)) (q (w 0x26045c989950456 0x93c4d142cf872e 0xbb40d688b10b2e 0xc5c189834d06ea) (w 0x93e4c0822b11c2 0x35c4ff8597076d 0x1f44ca82cf049e 0x3514523895a849f))) (q (q (w 0x2604470824f1256 0xafc147424f932a 0x1c3408686651a76 0xc3c1e786b905ee) (w 0x35143918a47062e 0x93c6e5892b06fa 0x8ac47084d308ee 0x2eca127c9951302)) (q (w 0x74c6e642cf8712 0x22442a5879f1256 0xede11584bd059e 0x1f8c2a584651121) (w 0xedc6e5892b0b16 0x26544c0824f12ee 0x3f467e8a76849f 0xede5c981e7141e))))))))) (q (q (q (q (q (q (q (q (w 0x1f5c2ff8a191655 0x12a452685c30ca6 0x152c5c88b1d109a 0x8ac167889103a6) (w 0x11de591828e88cb 0x183c1ba85dd1a5e 0x18f4139823d048e 0x18c42de898909fe)) (q (w 0x286402f8a950fae 0x3f42708a770f6e 0x12f40e9846501ae 0x25dc2a58b9311c2) (w 0xb3c4488115076e 0x18f459143b78456 0x3514523830715a2 0x21c41db892b06fa))) (q (q (w 0x93c092811f1162 0x26041158341132a 0x94a025c8e10096 0xa7c13782770c6e) (w 0x1cf4414424f84fa 0x6b445886e51786 0x25dc5ef88910aae 0xd0628f88710a3a)) (q (w 0x1e144db8b3f064d 0x6fc1dc87950f2e 0x8f41648361072a 0x349413982771256) (w 0xd044c0822b0c7a 0x224403b88e10aae 0x6b4458812517be 0x147c438851d12ee)))) (q (q (q (w 0x18dc5e889888683 0x213402682d504e6 0xc4c1a681f9182e 0x13d418b88f716b2) (w 0x2f7c44881bf00ee 0x26a44c443b79162 0x9cc13786370592 0x23841a68375048e)) (q (w 0x177c5838cee88cb 0x155631b894c89ff 0x13fc1878653184d 0x15544c4859708ca) (w 0x22440df853909b2 0x3f453b88b117be 0x25dc0d683b701da 0x147c43880770a3a))) (q (q (w 0xfac24582fc89ff 0x1394375850907d2 0x1eac3e381210342 0x20bc17687611432) (w 0xc3c41888291056 0x12f42cb846519de 0x26242ef8037037e 0x29dc27f80d70aaa)) (q (w 0xe541db80ed01fa 0x2f7c448807700fa 0x25dc0d688b1024a 0x265428f88710a3a) (w 0x7ec37441218682 0x332c201850888cb 0x26243ca86371366 0x3382245c9a90772))))) (q (q (q (q (w 0xb1c33f84950882 0x11c66582690c6e 0x305c147804d009e 0x122c1a6831105ea) (w 0x2d640fc884d05aa 0x1dc47084f511ee 0x8945ef8891037e 0x13fe45885970452)) (q (w 0x1b8c2aac3190f55 0x35bc67785011052 0x105c5df45018bbe 0x1344360460f8c6e) (w 0x20a42b083190f56 0x177c6b78cef0a02 0x183c4c485e30daa 0x3b4186830b14ee))) (q (q (w 0x13d42cb83a909fe 0x24ac1ca812500ee 0x179445888e108ca 0x134c0908229042e) (w 0x2654232892b097a 0x25dc0d688e10682 0x48628f88710a3a 0xc1c5668b2305d5)) (q (w 0x9cc13b82b706ea 0x4844c0822b0c7a 0x1dc1a0899508ca 0x147c28e887112ee) (w 0x11da025c8e10096 0xadc1ba8d2f060e 0x18f4090c27304ee 0x2d4a185c22b00ee)))) (q (q (q (w 0xc2a18cc1150372 0xe3a1a0c98111c2 0x325223bc87106fa 0xc41ef828f185a) (w 0xc3c2fe8b2305ee 0x9546978317060e 0x134631e822b11c2 0x1b144ca834108ee)) (q (w 0x12e02586c91302 0xd0602f812d13d5 0xa23bcb0915e1 0x14064cb843f0c9e) (w 0x178e035805f0fb9 0x17ec15584710cd5 0x205a307c5fd0557 0x100421e46319b2a))) (q (q (w 0x2f7c55487288c83 0x369c5df464f80ee 0x35b41398313056e 0x1b3c35980770c7e) (w 0x1244320466594c6 0x22aa320cccb0882 0xf9c53d85df17e6 0x12f40f385d1087a)) (q (w 0xf2c39486c50d9e 0x222450d89228d83 0xf2c25e86c50d82 0x17441f3843c8d83) (w 0xad42ef897914f6 0x24b44c1898b0d92 0xf2c06b86c11126 0x13c13a827902a6)))))) (q (q (q (q (q (w 0x332c320842100a2 0x193c33282170452 0x1acc36786e10e6e 0x18fc53180770d5e) (w 0x12c25e84f509a6 0x1b563f784c08d83 0x11ac2ed889f0ba5 0x21843858441088a)) (q (w 0x201c1a088aa8dd3 0x1bfe38285fa8683 0x4861158a8d0241 0xf9c3fb81610879) (w 0x13043378a7b152a 0x58636489710bbe 0x152c3f784c11115 0x12f45648a210f92))) (q (q (w 0x58638f84bd02c2 0x5844b78b2f1111 0xb2406b80f90372 0x13c13a827902a6) (w 0x1904201842100a2 0x1c7c10b82291996 0x1acc09086e10cca 0x18fc531807717a6)) (q (w 0x12f427a84d30d82 0x2f541a041618096 0xd064c5888b124a 0x17bc3f08a950981) (w 0xf9c36483410bbe 0x27d431f85d1087a 0x26621a0c07702a6 0x1b942ab8361072e)))) (q (q (q (w 0xd044bc88871242 0x1dc0a981b90d92 0x1d9c5ea88a88683 0x260c4b788891246) (w 0x54c16483cb0682 0x34028804f04ea 0x332c32084030842 0x193c33282170452)) (q (w 0x27d435786cf0e6e 0x134c31f8a6300ee 0x1a4a1a0c51d09ea 0x1fdc16485ef198e) (w 0x1fac54a82751356 0x100c21084c100a2 0x177c3378ccb0c82 0x25c410b82290d92))) (q (q (w 0x48438f866512de 0x18fc03b8bd313ea 0x134c0b0851d0682 0x21aa0b0c04b09ea) (w 0xcc44f243418662 0x1b0611e82728c9f 0x1c5a39ec3311245 0x273c402860d0642)) (q (w 0x19bc04287e1152a 0xcc4492479f8bbe 0x1f06149868e8f73 0x1bf616482170df9) (w 0xe5c150879f0c1a 0x19bc2ef865504ca 0x21ac42e86c90dca 0x1e7a150c86910e6))))) (q (q (q (q (w 0x32423cfc6e50caa 0x1f8e37682f31a06 0xc4c10b879f0c9d 0x227e36484bd01ae) (w 0x28fc3e9823d19a9 0x21fc1a680f10206 0x85c2ab8aff0626 0x1b9432a879f159e)) (q (w 0x12f444f8331125a 0x298c35985af0c7e 0x1b244fa871f0e4a 0x1c7c15087b90e7a) (w 0x12f45e989f50e4a 0x1cf6025863f02c2 0x273c4028323133d 0x18542ee8af1102e))) (q (q (w 0x162c36484bd10d6 0x1524074866d0dca 0x18fc0c080e90cde 0x152443486c90096) (w 0x1cf40b0886710e6 0x31e415e827081d3 0x2e4418b861506ea 0x30e40938b528647)) (q (w 0x12f42a580db03a6 0x35e22eec58b0d92 0x185414780d1057a 0xc4435e82f505ee) (w 0x8942ee88510712 0x215c31f80d70646 0x346576872110ba 0x338c2208401134d)))) (q (q (q (w 0x105c08982bd1a5a 0x1ee6031824b1542 0x1ee44048d3714b9 0x227e4288389133a) (w 0x1c8442e80d1056a 0x1b2431f84d315da 0x136c2f340d190d2 0x26ac3d585ef0dd6)) (q (w 0x85c1768cef1052 0x21441c483170622 0x1b2425e80d70bba 0x136e1cb85df0b16) (w 0x14ec1f581230a01 0x1fb427084e31346 0x20ac50c8dbb0f8e 0xe5c26d8cef1052))) (q (q (w 0x162c43486c9097a 0x1b6a068c0d110d6 0x21741be87211762 0x219c074863f01a2) (w 0x1cf4025816100fa 0xbd4112828e81a3 0xe14074c311062e 0x371c4378298870b)) (q (w 0x229c46780d701be 0x160c164808289b7 0x25c4409847f079a 0x202c03187b91546) (w 0xdec14c899d01e2 0x2b3c2ab888710de 0x2fcc45384db0caa 0x25bc46789210dca))))))) (q (q (q (q (q (q (w 0x18fc25e84d312f2 0x1b140c042998662 0x1f7403181388303 0x26741c282f705b2) (w 0x310c24688930622 0x117a09cc0d701be 0x192c202823d1a42 0xe6c2ef866f142a)) (q (w 0x1ee4293898b073e 0x2b9c3ee803700c6 0x14ec2468893133a 0x1b2409c89ff0a96) (w 0x20bc0c08983125a 0x1f2c3df89ab0fde 0x35f43e687c50f92 0x47c19882990b16))) (q (q (w 0x58403e825509a6 0x34439e804b0c7e 0x128c2028b408273 0x1ee440542998b12) (w 0xe161c4899d15ce 0x29e2246c63f0f71 0x1c343ac821701ae 0x1ab457f8c1f0bbe)) (q (w 0x2bb436d837d12e2 0x25bc4f189210d92 0x3554202843e89b7 0x249433784c11b76) (w 0x1b2401b848d01b2 0x35f44918d890f8a 0x8a436d811f0e42 0x20bc3f88317183e)))) (q (q (q (w 0x35c06f81170eda 0x18fc03e84bd09a6 0x32843ac45018b16 0x1ee43e945898e42) (w 0x21fc492899d15ce 0x14e42a5876d0b12 0x2aea2eec63f09a6 0x75449188a90e42)) (q (w 0x13845a9820d0d92 0x1f543e28a19097a 0x117a106cd7d1366 0x10143298a590f82) (w 0x13043e886ed0482 0x177c3378b870c96 0x16243b689230d92 0x152c2a3853b0bba))) (q (q (w 0x2c4c417820d0a72 0x1f243e589ab0fde 0x140408f8d7d0f8a 0x136c31f807d0b16) (w 0x1cf406881390662 0x346025863f097a 0x298c357860f15fd 0x183209cc22b0c7e)) (q (w 0x1972106c6730482 0x4e402544db8cb6 0x2a4c15a450181a2 0x2174433858b0e8e) (w 0x23741be80d71a6e 0x8ac25e88091aea 0xdf419889208bbb 0x8ac40582f7061e))))) (q (q (q (q (w 0x21fc57387d28bcf 0x14e42a585890eda 0x20d4573880e8b13 0x17be0e681d50eda) (w 0xcc42c4811f1b9a 0x1d44fb85dd0bce 0x1404090806300de 0x12c25e863f01a2)) (q (w 0x4e4150450182c2 0x27d44fb863f0e4a 0x147c28e8af910ce 0x12f402581610a02) (w 0x586094880c8097 0x2c7a150c2170d81 0x3dc43e45018e4a 0x4b406b880d1436))) (q (q (w 0x79c3b38b59035e 0x1da44808bf31136 0x1dc31f86c5097a 0x24044988ad68b13) (w 0x27bc0a881b9148a 0x2fcc08a889b02a6 0x1b142c581810dca 0x230413a45e78a92)) (q (w 0x16242f3890a8c1f 0x12c48b891500ee 0x245428089f48b13 0x1406025858910b6) (w 0x47c28081811215 0x12c48b858910b6 0x12c48a89f70303 0x4545df81508a03)))) (q (q (q (w 0x1f1c39889a30806 0x162c1cb8cef1056 0x1b8448787211202 0x134c31f807717a6) (w 0x14044858181122a 0x226a2c4c04b10b6 0x49443e815303b6 0x1f6c4d18747022a)) (q (w 0x33bc415882f0f8e 0x243c3908901072e 0x162c03b8bd30dc2 0x245442d85890c76) (w 0x12c280890b0302 0x21f41c189008b13 0x14e42a5870f0662 0x10fc06c89fe8bcf))) (q (q (w 0x355420284070bce 0x24143568dbb0982 0x1c8457686db121e 0x1f2c3f7882f163e) (w 0x162c6be87c50f92 0x12f448686c90c7e 0x242c48a818100fa 0x12c2c4811f0a02)) (q (w 0x27fc06c8c248cb7 0x1a5c12185e70b72 0x2414316864b1aaa 0x1f54417890f0d5a) (w 0x1f2c57686db0fde 0x35f439087c91366 0x196c31d858b163e 0x14044858589023e)))))) (q (q (q (q (q (w 0x12c48a807d0302 0x36fc150879e8303 0x6bc40642a1921e 0x2f12280c1f1177a) (w 0x35b421e82c90942 0x6bc088802f0062 0x2f5444d81e716b2 0x187c280887d0aae)) (q (w 0x134c48686550542 0x24043628077097a 0x2454372863f0ed2 0x16262508b8c8543) (w 0x226c21d82c90b2e 0x2fc4096804f04ea 0x1dc0f8850118a2 0x21f4498894a8a03))) (q (q (w 0xeec41489b70a02 0xa845af890f120a 0x1da448086e5072e 0x242c4fd863f0d8a) (w 0x24540c0851d16ca 0x95427a84d30096 0x6061158afe8097 0x2bea150c3290095)) (q (w 0x12442104501825a 0x44a2f3c439087a 0x101450a465b8cda 0x13c3ee465d8b2a) (w 0x8b41fd86008ce7 0xe1c3ee46c18c7a 0x1d6635785fc8e7b 0x277a3b6c22d07f6)))) (q (q (q (w 0x12a45a0479f816e 0x332c2c6884f0806 0x2c6c45981b903da 0x45427a8b6d16b2) (w 0x19ca3e8c0770c7e 0x1f440648bbf01ee 0x19323e8c0770c7e 0xadc129483583b6)) (q (w 0x21be13b827304a7 0x23064438975070d 0x69e61f81a70329 0x2244498c3671705) (w 0x1ac0aa838701ae 0x7ec02584bd1b9e 0x25364bb8bf31162 0x11fe16f83c708fd))) (q (q (w 0x24ac0fd894d18a1 0x35c498494d92ee 0xe1c0aa887f1263 0x4b409487d300d6) (w 0x1c945f9889d03ce 0x17846a14975897a 0x2d6449888c09333 0x281409681291016)) (q (w 0x25d44908bf3114e 0xa844a6804b097a 0x2fcc3b3889c9263 0x1dc4f749758e4a) (w 0x25d44908bf3114e 0x24c6150894d1262 0x253625082c90d25 0x12c4bac32d10e1))))) (q (q (q (q (w 0xf1c5258196934f 0x24c44d3419785be 0x278617d8b1e934f 0x283e2a9854114b1) (w 0x269c3928b1f10b9 0x24c4150804b05f6 0x285e31d86de934f 0x12c4d3832d10cd)) (q (w 0x27944ca49319262 0x1c9a498c2a11262 0x1b044c049a78b5e 0x269e4d389309437) (w 0xa844968b030095 0x26644374a279262 0x33b45164999845a 0x54c51e81b903c6))) (q (q (w 0x19d41354a3d80ee 0x35843438ace948b 0x16e42a484bd0dca 0x1edc50c89cf0fae) (w 0x18ec4cc468789c2 0x12c58189309333 0x152425e8686949b 0x178c4cc87dc8d0f)) (q (w 0x33ba2f1c12d0252 0x178c4c588b30742 0x2bac44987d116be 0x1f143e58a19105e) (w 0x12f426981151346 0x162c43989a70096 0x224a2f1c931149a 0x27bc0f788b315e6)))) (q (q (q (w 0x162c2f1807718a2 0x12c25e8a4d10e6 0x1a1a2f1ca271262 0x12a42e146878b16) (w 0x178a498c1d50fa3 0x1a0a2f1c04b065a 0x2a8423e811305b2 0x18244c4840b0c6e)) (q (w 0x1eac3e383270a12 0x20c4414882b0f7e 0x13c5e185970742 0x29dc4588037009a) (w 0x150444880f71b9e 0x45425e85530aae 0x115456945418dca 0x260454286c10c7a))) (q (q (w 0x1eec18284e50bd2 0x205c40e8743100a 0x22441b38ab31046 0x22c46e78019177a) (w 0x12f42ca85930b2e 0x35c03b8c510d9a 0x265437281fb16b2 0x262431b843888ab)) (q (w 0x273c28483550806 0xd9c55988171366 0x1dc5de80311122 0x7ec628811516b2) (w 0x260431e8438934f 0x26dc2728af107ce 0x13c5e188291432 0x373c53b88b1144f)))))))) (q (q (q (q (q (q (w 0xbbc2a08455134e 0x2d640d780d70dca 0x21c40fd8c5100ee 0x12f44ca89771256) (w 0x1f428e804b0d9a 0x115615085e30a3e 0x23b616484a111d9 0x35b421e89230aae)) (q (w 0xbc018899910fe 0x4a45ac87d301ee 0x1dc31f81e7025a 0x2efc5cd8924934f) (w 0x2d6411e84030c12 0x1f1c68683270a12 0x20ac5e787bf0f56 0x165c1d088311052))) (q (q (w 0x4544d3889d1786 0x18fc36684bd09a6 0x269e17786e500ee 0x3434526c3a1179d) (w 0x1dc4d38153140e 0x269e4f2892110ba 0x25ba52ecb6b06a9 0x35b421e855711da)) (q (w 0xbc01888c11332 0x4b40948b591016 0x1dc31f88a7140a 0x2efc5cd89709183) (w 0x2d6411e84030c12 0x1f1c58583270a12 0x20ac5e787bf0f56 0x165c1d088311052)))) (q (q (q (w 0x134c08a88c11786 0x1dc31f86cd097a 0x2c2a460c2ef0dca 0x54c50388ed949a) (w 0x1c9443380771182 0x147422a89e5134e 0x12c15085e30a3e 0x178e150892a88ab)) (q (w 0x230655989d11a01 0x194c32a8a1b1b9d 0x2fcc2a08acf1162 0x35c4a484bd0dca) (w 0x31445ac81af05de 0x2654366897703f6 0x28b24ccc87100ee 0x2c0c4cc49a783a2))) (q (q (w 0xcb42f189950096 0xca449549998096 0x1b043be88389437 0x6cc4c0859d0c7a) (w 0xc1427280a90bd2 0x20143dd82e5068a 0x270c1c888130e86 0x93c4118817103a)) (q (w 0xbc01886fb16fa 0x373c096834d01ee 0x1b3417d8d5719ea 0x1dc0a9899511c2) (w 0xbbc0fd8b5901ae 0x22c4513813a8153 0x1b9417785410152 0x12c36684bd09ea))))) (q (q (q (q (w 0x54c22a89951292 0x2d6406b8077035e 0x178c28e897703f6 0x2a64cc851f10e2) (w 0x2a6054845513e9 0x6ce107821104e1 0x12a127c2170609 0x101417e4391865a)) (q (w 0x100c32d42fd880e 0x15063918a1a88ab 0x31722f1c04b0152 0x1284254884d05ca) (w 0x3dc0d385390b72 0x7bc4708dcf0252 0x117c31b8d20834f 0x19dc4c4869f047a))) (q (q (w 0x1c6454c83270cea 0xe84624839d19de 0x22441c181a71162 0x26ac3ea882f15d6) (w 0x26cc3e587bf1432 0x4544d187cd0f8a 0x252405486cd097a 0x12c177858b00ee)) (q (w 0x1dc410f845e8cb7 0x1fbc3ba86ed041a 0x151c29d89ab0f56 0x27fc32e87c50f92) (w 0x162c36684bd1346 0x87e33785df05de 0x87c2c5831f1add 0x151e2548692863f)))) (q (q (q (w 0xb9454a884d0fee 0xc941e689df0592 0x19bc10f831f0726 0x3ac53b861f1312) (w 0x12c17d83830c9a 0x196c2f289490152 0x311c13b421f81ae 0x22e412e8ad1054e)) (q (w 0x128442682e50182 0x1f5c2de85b903a2 0x152c3db8a19152a 0x53c10f889115d6) (w 0x2a402584bd03ca 0x196c2c5807711c2 0x87c0a7431f92ee 0x22c4579889103de))) (q (q (w 0xa84495865b063e 0x12f42f189770b16 0x3714523421f8096 0x9d402783e10782) (w 0x26243718d7b0226 0x33bc38c866d047a 0xbbc1d08c49064e 0xe0c0d388b11636)) (q (w 0x20bc57588911436 0x1f2c3df8a190faa 0x268c3e687c51366 0x238425e84f5022a) (w 0x25dc2c5863d00ee 0x1934699431f8a82 0x65a2f1c1ef029e 0x16a42228567011a)))))) (q (q (q (q (w 0x11fc5258a41093a 0x2f5c16f82e50782 0x2360f7864d0706 0x1f2c3df882f0a4d) (w 0xe844d189ff0f9a 0x35c04688b1024a 0x7bc2f1814f006e 0x23844a4825509ea)) (q (w 0x2f5a046c9770b16 0x213417288b904ba 0x16f42dc81d10942 0x286445887d703ca) (w 0x2244575854b15e6 0x162c18f8a1b011a 0x260431e854112ee 0x12c36684bd043e))) (q (q (w 0x21c403b88e10152 0x1c8c2c58976832f 0xe440cb421f9256 0x36ac2cb88b0832f) (w 0x21c4470892b03f6 0x33d42b08838863f 0xc7a1c8cbdb0bae 0x162c05489770542)) (q (w 0x15065ed897688ff 0x22442b883831939 0x159e0fd80d701ca 0x2ab422882df1a55) (w 0x2c6c09d8111009e 0x1dc5ac8c51035e 0x28642b384e307ce 0x7ec6d589a30f8a)))) (q (q (q (w 0x13d426982a11256 0x12c36682fb097a 0x21c40cb88e10152 0x159e4bb847f0bca) (w 0x193667a859d1071 0x36ac32dc1251161 0x159c150892b03f6 0x21c447080a912ee)) (q (w 0x21343fe88b08acf 0x2ab41c182e51aae 0x1f54575889103de 0x268c3e289b31432) (w 0x24ac32ec8e1097a 0x65c054804b0542 0x11fe2b3847f10e2 0x53c41a861f1a65))) (q (q (w 0xdc44098ba68acf 0x1bb60f28d570702 0xa8449581251162 0x65c47080a908fe) (w 0x79c1c8447f90e2 0x33ba1c8c97710e2 0x39444847758732 0x20d616a89a88efb)) (w 0x79c1c885410c99 0x1c8c97710e2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1842008532686258180),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,124521868339641412000743429),(30,1376296),(37,6235476935654773530676),(41,59848285179034901876375687),(51,8560081976655388745861),(52,959381083127947397),(62,67),(65,4612172464368661545008),(66,13134604257418516668452),(67,7674638256169058181253),(70,105736374182209111320013365567672335368947126954855654028437282901),(74,389300641935207681905832873525591345864708),(75,1843241),(76,3189150858733424164177580376726053472253952017),(81,125908847075538),(84,9297920179767735935061),(86,1031432078955454612),(88,58337681405932862709162129),(91,197370525368382),(99,1072080858955935917306779172883),(102,1022571721747150195846537592854),(104,4624837575007829221203941429780532),(105,1720443782971269151),(108,15089819494548301324294),(112,210014908694575),(116,6936791018916199809172),(130,120960574529669),(135,954862087519273109),(137,1071984270166769830),(139,8701416192574814622396865967235093),(142,14020088509751603191861),(144,9335097462316812542088),(156,1135044010664435881),(160,959372834039341206),(176,54407528636407517608443956),(179,1139531116677685405),(181,75564874335441879278280851),(187,106390084249006641502658592),(191,5801001907481576369783034735730710),(192,1112515014659842217),(196,837758051981418645),(199,1044943974328574021),(200,240188780772735502629034262550),(203,636376139828978503961822290005),(211,3925268747120814153654417904195718684647080024),(212,77378373745324965554774164),(214,9150598469993240977561),(215,87971199082632),(217,127555161366691),(219,254429624301692745535431551915748568815979434134781956),(258,32039854985043497655459884),(259,9335178538108174434461),(260,761196308224704645),(261,15906668685),(262,1612345848116297775),(269,33249039131139350811099168),(270,881448370657337264749968433157),(271,9482766000938252165184),(273,10773132750418941878276),(283,810742502202318980),(284,1026915284316102788),(285,1026919682631049348),(290,144296673199048180279921125094338419023878),(295,93093376058321316285399060),(296,126455515512999),(297,126455716831366),(299,573104794257172554689269018985086574796841),(302,1139516821281816738),(303,1135024764445753439),(305,8265100717857529208985),(306,13245325252058397057089),(307,210014103650369),(309,30830486412040401280090116),(316,8412530547010913353876),(317,1769972931565568044),(321,959372834844680345),(324,943345372842998735876574191657),(326,269902968825080357342314709038),(327,102266259734690),(332,31133418919791602167971862),(333,129359047465727611898200076),(336,6235476935654773530689),(341,76170886956420411942215844),(343,120960574963845),(346,287231408812352695408152256532),(349,139104933036257),(359,1139510222534189209),(366,563006585048645692),(371,227056064176169),(376,2765538797133904745979306066696499358371151894),(382,2150190460839210870385628521054212),(383,9445872506202488479932),(387,124807187701924),(388,36876037950912123319763014),(389,9335083925128846000281),(396,398662333178674640016930168914),(399,626472621581014519846753796120),(401,5132066193989657485290552578818196),(412,304562569583731467790135328790),(415,959375034069352613),(416,126454038577217),(419,4612122884635418083345),(420,37783211921961261162004511),(424,14020088509751603241019),(426,210015110357086),(431,14020088513050674995245),(434,107603142224867673034735684),(437,262462633392378466706752110620),(439,77380439983340797851664537),(442,1139514621721690274),(443,76473265944715673285705885),(447,869298643609600157),(450,42041541457723226854781182570044563552),(451,761196308493181061),(453,36875816589985437895344160),(455,16644571161),(456,9445872512795128102936),(462,210013029621791),(467,69823768117495329786683545),(468,12886466718),(469,99516540985477),(472,720660063086321799),(475,41210631859678591074293493636774158401),(477,210015110357054),(478,127008022667411),(479,1720442134777831503),(494,16711999703),(495,887298196832829572),(496,896305396087570564),(497,950348591616016516),(498,124804368744580),(502,1459212463857246212),(503,30225949706249592599789572),(506,9298194926832661831741),(512,1026937276964839556),(516,1153060609539449013),(517,262474119257666047147430658054),(525,999917328669073543),(527,8523395679379461947524),(528,1035945575865442438),(533,9076847541189870796937),(536,633901773896644844117984641221),(539,68916630976864702724112537),(543,15053020595190753755202),(545,923326993851793540),(547,115465033769530252841328719),(548,932334193106534532),(550,106390084249006641569308697),(551,986377388634980484),(552,1139540463197888669),(553,119860593524899),(554,1044962118283944007),(557,8412530547011919970436),(559,3969690553971082799482829887041415022196932644),(560,16711868585),(562,76472859994752709825937561),(563,127557107761288),(569,887303695062114436),(571,7708197100478817945883887130083396),(575,5030456037479264321138785654579224),(577,13208337187768711651407),(578,2535603292888878138225495933952025),(579,887312492832915590),(581,1520406205760878500513820953822926811298193925032223440918),(582,75264155693709994553827460),(583,1612356293543911494),(588,16040648878),(607,139104932602037),(608,196819494412358),(616,9335169519911320330409),(621,309517956961044677848063229998),(623,12544222866020157857817),(627,1842030525603495980),(632,1153045214430617760),(639,12455167647324799962120866046211820474162175345050838117105686),(640,9297875169613139968124),(649,122060220711062),(652,123709488226454),(653,74357129229057803179778183),(659,4259864300668569554370544349796914875236270086),(660,1040449725516685447),(661,968361891083722887),(675,13577299091390355341329),(682,15385134060406556999719),(685,74961075454363176883257360),(691,41210753670505901407622174626519654550),(701,1135030266232471708),(704,959370086871089305),(708,7711234475950516715568),(729,8301904120816382148741),(730,1724939137671037008),(733,125731864331660682236395552),(750,23112548380543212123114567441605241366298386669592),(753,74960522020514119675986054),(755,8560325195776425787526),(759,5131897807544367752985053929676825),(760,107599010154195162094927908),(762,9445872513349582291125),(775,70126110063686956488917124),(778,1121527164670107874),(780,74357498236005667568992422),(781,1612349146651205673),(783,1040456870329131143),(790,115461603283169072443539508),(792,209465354543166),(800,8560316187478397616260),(805,14094924818162213699622),(807,1157562001754161177),(808,8301994206003068993669),(813,136350045757463),(814,23386847579154239854161690431996571166289907064854),(815,37783433336941040001228877),(816,4501491999926404235344),(818,75264044941170915828596889),(819,138554371768492),(820,130307430383788),(821,138554371571884),(825,9298055312498387615868),(828,7121303502246974333081),(831,16040902862),(832,16040902830),(833,16040706222),(835,37783211944479810531270676),(853,15643388477438490722354),(864,129757741392005),(874,233653133942854),(883,14020088509751603454037),(884,633901773896604307323291877529),(886,77380587377125211902304409),(894,1044928025571156005),(895,77682819007702244307476644),(919,815239503753126021),(920,1540284404713824326),(921,262468981064678267941168398340),(922,3166850113202627131669033295454382120826470417),(923,76171514145718916993065096),(924,4612140929820655869981),(925,14056855885013754445856),(926,623972862819375629482782146684),(927,93394131665628081068408852),(928,35062427851553545898213396),(929,3547445),(930,17181909221),(931,12986944724889839869981),(932,9998612718994336612418),(933,3547409),(934,4422080338314117699579800034803847),(935,1751958533056086060),(936,14352044320389790793794),(937,968373436425642131),(939,3547417),(940,1112516666678870180),(941,3350811),(942,529902416524121854051689341074),(943,3547421),(944,3547423),(946,262460819671553603842240454660),(947,1013402835562471574),(948,136904768757953),(949,14499618272979467206722),(950,1112516666678648965),(951,1783483730447679532),(952,1819512527466643500),(953,64078713818876617916153884),(954,1720431688813125663),(956,3350833),(958,1116978475199537173),(959,117658348167263),(960,114852565098911131373248581),(961,20771540433842114880613154476613959702),(962,3383607),(963,841837009926003066741935742996),(964,87971199090833),(965,562164084331103850326717349548975884582956),(966,53199193144132843315724369),(967,287230502265566441726428831764),(968,309520072655074539185241554980),(969,114852565098911130903388189),(973,3547457),(974,3252549),(975,36876296250373398803759142),(976,3252551),(977,3318085),(979,80273342496875),(980,5903665252851260653701),(981,15385134060406556999730),(982,15532708012996233412658),(983,14610298737421724516418),(984,9335178524913900683425),(985,756685010740740136),(986,1026900988382969956),(988,70126220960347820561326212),(989,3449173),(990,614066015634506124052088373277),(991,3547447),(992,13577299093589848334373),(993,9335097462319832735940),(995,3449175),(997,3514711),(999,954843394345042004),(1000,12986944727638819995665),(1001,864771401797632064),(1005,3514721),(1006,1134987379439861884),(1009,4280140074941199925307),(1010,3449189),(1011,3481957),(1012,138554371571901),(1014,3449191),(1015,3481959),(1018,963850593599782998),(1021,563006585048530982),(1022,12986944728738331615249),(1023,87971199107205),(1024,103366240968851),(1026,15237560107816880586802),(1027,1035908187637710950),(1028,684627416702812184),(1029,1008886589873487968),(1030,810728206269186100),(1031,657604719426961424),(1032,3579060210201176481821),(1033,869299742987010207),(1034,9335065928322052685958),(1036,126458065182804),(1037,8412530547011919970441),(1042,1153027618216861757),(1043,29319845722928921511714845),(1050,31133308135730623310725137),(1052,136354073264332),(1053,1031427680908943508),(1056,1711436586065633340),(1061,13023824702788267057174),(1066,8560320698774741164228),(1068,1013430876867518624),(1071,1044961021927227590),(1072,9445872513899271258316),(1079,8560325171035266678918),(1083,12986944727638820446288),(1084,106115020120092),(1085,869282149525799060),(1088,1914090322020597840),(1095,210014909087809),(1098,1040457421158686884),(1099,689133764974657566),(1100,70126147096801536703266948),(1103,42041541457723226411919706614355165208),(1104,703187724824897537175839735820),(1111,9297848144166145523836),(1114,139104932921569),(1118,26296571781038489540403204),(1120,37783211944482009554362428),(1121,4612122919272450531357),(1122,233103378071614),(1124,197370525311070),(1126,125359158239381),(1128,959366237170901128),(1130,1121518367436087446),(1132,959366237774938265),(1134,1031423831812767891),(1135,815235655193903188),(1137,8117436686676624883865),(1141,1044962121103302792),(1142,3914903716443447002941729024679967),(1146,76169005046208986663125116),(1147,92919001432212),(1148,1004416529646256264),(1149,68916889154720540321357977),(1154,126455917699124),(1161,1860050424959746098),(1164,7933032305682778628231),(1165,117110136447109),(1172,1013398437112299536),(1176,12986944727638819938321),(1178,7859263343234412232836),(1180,1117009262330716185),(1181,196819494412329),(1182,6493974569610130817105),(1183,117110136438931),(1184,7047444454062500708488),(1185,1657384043480211527),(1186,103366241173637),(1187,125908377288852),(1189,114852565098911130903347229),(1190,1657439573716615272),(1191,633901773084789921749530902688),(1197,9335065917328211706009),(1204,1010274528383776625181474701374),(1210,16644243509),(1215,9445602257235269116061),(1219,9298203974172413624516),(1223,869298644079460514),(1225,105015844151461),(1227,103366958043227526810714191),(1229,99517413433477),(1230,846776247090651269),(1231,210015110283326),(1232,210015110283295),(1233,12617996333166656921622),(1234,210013029818430),(1235,29319661241973535297216529),(1237,3416421),(1238,287235338559212775893325447236),(1239,9150598493086273863839),(1240,869294245831483545),(1241,3383639),(1242,210015110307871),(1243,3416445),(1244,3121505),(1245,62871263855893024783581320),(1246,125908847091925),(1247,309521885785522518650746675232),(1248,1071984270166614182),(1250,1747442840008957956),(1251,1724947384545017916),(1252,138003474981012),(1253,9445872506202152935572),(1254,15975173135897138036753),(1255,3383679),(1256,3137917),(1257,87971199090823),(1258,1013430327111630998),(1259,117112082702469),(1260,1661896990164557884),(1261,309521886338983395354844299344),(1262,945894392933638166542572634174),(1263,13208364209916567396390),(1264,12885336089),(1265,1157564209166024768),(1266,1157562001754161216),(1267,1121523858886361152),(1268,9482513769128321556613),(1269,1013397337601654920),(1270,77378373754332164943773841),(1271,869282149525799048),(1272,13208364209916567396422),(1273,990909030104211609),(1274,17181909161),(1275,139104932864169),(1276,9187491957590903980084),(1277,810716109090488360),(1278,3137877),(1279,287230502265566441726428758036),(1280,1116981224716894238),(1281,9076847541187790422153),(1282,869283249036984350),(1283,5645379301272462032926),(1284,77380587498732848208527522),(1285,36876296218843253006073888),(1286,36876037964426220803850272),(1287,2535563671855448907461402672087084),(1288,16712007911),(1289,7932847631706153353351),(1290,2231322579063310946033274303594518),(1291,136905708314793),(1292,3416405),(1293,16644571189),(1294,3137895),(1295,1062975421309026473),(1296,29319845722928921512034336),(1297,9076843046387410722982),(1298,130307430326444),(1300,869296994543485073),(1301,115465033841591145481297942),(1303,123709354033357),(1304,115465033895634341009743954),(1305,210015110414398),(1306,102762273749972779681742868),(1307,9445602259984048185489),(1308,122060220342407),(1309,210014908956737),(1310,31904900019772177521804322627230629941),(1311,563006585048629286),(1313,689132662241525788),(1314,33551454949888854981656580),(1315,869296994543542434),(1316,120960574922900),(1319,990910129817165977),(1320,9445746397715132317841),(1321,3023207),(1322,1116976830227316788),(1323,9297848145814540156980),(1324,262470492037476332793191841836),(1325,17181909207),(1326,196271215009886),(1327,117110606307475),(1328,37783211994028202860871728),(1329,16712122537),(1330,968383332164452484),(1332,9445872513898734166197),(1333,7748722302883969331622784384090132),(1334,120960709206164),(1335,95668787273879),(1336,8043748802220791185540),(1337,37782510954696409239257119),(1338,1031448024155627655),(1339,136349240836228),(1342,1139546507558756505),(1343,4612208492615790461008),(1344,3514709),(1345,9297843613625530097688),(1347,725165861937872960),(1348,9076843046387410083975),(1349,725163654659670032),(1350,127554691555464),(1351,123709689569415),(1352,1134993975838171159),(1354,3383655),(1355,1108007568822427798),(1356,210013231210558),(1358,1139534415481462938),(1359,87971199107207),(1360,127005405552775),(1362,15237433991633413062678),(1363,1044962121102721159),(1364,869294244422164616),(1365,7822108621017824526366),(1366,9445872482559699689625),(1367,3121509),(1368,1711436584387518493),(1370,106389051217826614903808017),(1371,87971199107217),(1372,117659019165749),(1374,87971601784967),(1375,1035945576267300947),(1376,720662262310830213),(1377,7785255666367503343748),(1378,1044961022799683748),(1379,14130498728526183006240),(1380,12618009843965539008582),(1381,14130629347210840129558),(1383,309521886043754414385807376404),(1384,58337607564905675761115289),(1385,9298226493818341236872),(1386,4612208487667383910460),(1388,2535603292888472287334577115463712),(1389,77380587377131808972079252),(1390,11806767423241975103520),(1391,67102467322050530428240014),(1392,105563317149720),(1393,14130642861308592717904),(1394,124826092403235885767188519),(1395,103366241001619),(1396,208915598712924),(1397,102762273731957281459183645),(1399,1108003719927685270),(1400,14020088513050675290204),(1401,240188780625134525140777033757),(1402,959372835650085017),(1403,12654903335411828588576),(1404,16711999657),(1406,12986944728738331623441),(1407,135802303979684),(1408,38552257109160265760026323714493317205),(1409,563003285574426677),(1410,869283245211238424),(1414,87421443252359),(1415,8458230324885248585012813404741700),(1416,14020088509750529646652),(1417,3481969),(1418,1589831148581290032),(1419,267426484136034849586005016608),(1420,981897982156111924),(1421,117658348609669),(1423,12886376473),(1424,1139547611433074881),(1426,864776896871931929),(1427,633901772974235560294386704448),(1428,138549740404761),(1430,117659019165721),(1432,58035117751989548841205824),(1433,1040445876421034153),(1434,14130629346660748673046),(1435,8560320698775009263749),(1436,4612208486567536721951),(1437,75564874335441879278280861),(1438,117112082899092),(1441,13208620918393929523301),(1442,1711436585126035516),(1443,117660630450262),(1444,126035128867289459990429732),(1445,1139527817807241369),(1446,138551351017525),(1447,138549740404789),(1448,87971199107093),(1449,240188780772721991280060792854),(1450,1108007568553975958),(1451,14020088513050674896941),(1452,92919471218836),(1453,11806208975238779371537),(1454,12618126940854452674630),(1455,16711999717),(1456,117659019165761),(1457,35062427860559644097486873),(1459,1044961022799618212),(1460,118211795779732),(1461,3137893),(1464,2535603292888287801877792377241620),(1465,116010624778388),(1466,4612181471567312191536),(1467,210015110283329),(1468,9445872497404247711892),(1469,1153060604975915181),(1471,1544791853705707558),(1472,37782178872765186920652825),(1473,37782178872765186920652820),(1474,4058747622509366460457),(1475,210014909030494),(1477,2150128559605231334346751075393563),(1478,4058752122259763609648),(1479,9445746393866908729503),(1480,124806717800596),(1482,302090618514056439836755607574),(1483,968391031027835033),(1484,136905708282049),(1486,136904298913985),(1487,9076811512392852299974),(1488,127008694296791),(1489,1108003719121903763),(1490,130307430523045),(1492,940892767501369921841075494941),(1493,1121522215256899720),(1494,616564566577125571948328566815),(1495,16712122597),(1496,9445872512250003554485),(1498,968391028141875336),(1499,125908376821907),(1501,13208620918393929523298),(1502,87971467567237),(1503,8560316187477793742984),(1505,210015110225951),(1507,1026924081684324520),(1508,1607845547359404080),(1509,4612154449419322048543),(1510,864770297587703849),(1513,2040039),(1514,4612077878328575647773),(1515,38552257027463477718431273704848826504),(1516,1153045214430601376),(1517,1153060607928934560),(1518,9445602264932722991264),(1519,1013409433303359641),(1520,1139534415078768836),(1521,1396207697866932246),(1522,17181909223),(1523,114362497957957),(1525,103366240837765),(1526,16644243497),(1527,33249297426094277888819238),(1528,91819959591047),(1529,562998337772101663),(1531,1013416029299310728),(1532,16644571177),(1533,1035914782559625239),(1534,959382182505652377),(1535,37783211899442163177742365),(1536,11806208974137388687377),(1537,37782990615075573182365727),(1538,684626311486185496),(1539,1108003720128938134),(1540,1134986279256465449),(1541,4612077878328240087065),(1542,1026899886588960809),(1543,1112506216687542405),(1545,37782141889192951520952351),(1546,37783433390988083551780924),(1547,7896021713497137275014),(1548,1720443782971244575),(1549,125355601207437),(1550,16712007895),(1551,135802303979668),(1552,869298093987987519),(1553,136348636086288),(1554,15053020599039849799746),(1556,13577299091390624038989),(1557,1130538760830238870),(1558,1116972981131706408),(1560,968373436358566035),(1561,1116998822943662096),(1562,959366238378950809),(1563,37782510954696409776373792),(1565,136354743525417),(1566,12986944727089064181789),(1568,130307430523052),(1569,12148039828),(1570,61662338040781445480423556),(1572,210014103674911),(1573,1008928925903593630),(1574,936862535100989575),(1575,990909030104211613),(1576,92919471218838),(1577,139102516822221),(1578,990909030104211589),(1579,17181909097),(1580,13208985767694482341989),(1581,981897982156210240),(1582,74961075454362628134158481),(1583,123314344747336099095494722),(1584,122060220391559),(1585,115758115495227372037423126),(1586,13134644787616139747396),(1587,1108007568553951367),(1588,208915598712892),(1589,140754200363223),(1590,968387732626989206),(1591,14020088509750529450013),(1592,1117010915759415428),(1593,462803294968600701273900144005811613515780),(1594,127008492937426),(1595,13134604256868827963428),(1597,1459212464192790532),(1598,107598678076773038438522948),(1599,77380587498735597255950484),(1600,25636462686),(1601,107598678058758090038738980),(1602,1108016365720871127),(1603,990910129817165981),(1604,108312969494662),(1605,1026940575633997924),(1606,127008023158934),(1607,8117535783463230546077),(1608,210014103388219),(1609,1121518367436087431),(1611,127556637491281),(1612,981902380337037398),(1613,115465033810065948089704470),(1615,981897982155882520),(1617,139104933036225),(1618,1044962121573073032),(1619,1134993975838253151),(1620,74357129229057800495366290),(1621,309520072249205632218914324512),(1622,14942340134597927993410),(1623,14610298741271156064322),(1624,1153060606586691772),(1625,76472675473262179528188057),(1627,12617949347),(1628,869294244891959444),(1629,12618009843965539008534),(1630,7859209291242790887558),(1631,13614134027244725207072),(1632,267426484136043858984283013152),(1633,118211795656837),(1634,14020088509751603462235),(1636,1044949476047986823),(1637,8560316187477793636484),(1638,74357498236005667501834374),(1639,8560298169780749336712),(1640,127557309087877),(1641,959382182505652371),(1643,2352999702804366491168061698342932),(1644,8744801651410431770822),(1645,74357535088955371967389858),(1646,66497856775238581576958099),(1647,7822126636516986896468),(1649,16040730798),(1650,1468220762757849127),(1651,102762421323925919113617413),(1652,74357498236005669179801735),(1653,16711983319),(1655,210013633888318),(1656,139104932782273),(1657,1153045214564835488),(1659,37783211994028203599167568),(1660,16040730801),(1661,122060220457095),(1663,1013398437381013534),(1664,1720443783642538049),(1666,981901280825409620),(1667,8560081976655523029127),(1668,139102651064525),(1669,12986944728738331566097),(1670,1013398437112578076),(1671,1112516666679009444),(1672,1044962120297414791),(1673,138003609215111),(1674,15385134060406556999733),(1675,123709487833223),(1676,125908376780947),(1677,125908847075476),(1678,1031445275242569881),(1679,968373436022988947),(1681,120960574455955),(1682,8449478080004202184840),(1683,9335178524913699397813),(1684,1044949476048183449),(1685,8744648511428230455449),(1686,16040706225),(1688,1032479776197398126353701290061),(1690,7139883598125530781487038408097856),(1694,76473745438468247414636692),(1695,136353803935839),(1696,1720443784045273175),(1699,67707446875820790908059784),(1700,9335065929424987136153),(1701,122060220211335),(1702,8264857501485405077600),(1703,140754200338601),(1704,9335097462319832539309),(1705,9187523500931043066009),(1706,210014103625815),(1707,633883637721648075729028767897),(1708,9445872513349850767541),(1709,262472003526792244406432153644),(1710,125908511531156),(1711,210013633912863),(1712,1720443784515035223),(1713,846776246755074181),(1714,9445872513898734256301),(1716,1116979029519540358),(1717,12876304794493026664514),(1718,1121493075581239449),(1719,463926293265104934),(1721,1008926177124515936),(1723,995408230879887496),(1726,12617996332616766398486),(1727,8707908163811694452869),(1728,1067465272343003277),(1729,120960574496901),(1730,12617996333166656897043),(1731,196825936879717),(1733,959374484917608601),(1734,959370086870941849),(1735,999917328065093785),(1736,106113543643271),(1737,7121303497298836471967),(1739,563006585048645680),(1740,633893309312749000191349375135),(1741,136904298733737),(1742,139104932602025),(1743,720663361822556307),(1744,1843368),(1745,959354691829022867),(1746,1035945575865442471),(1748,7342691439533838475398),(1749,626465669076960151850127188121),(1750,4219246329085289787507094672441476),(1751,1035945575865442455),(1752,7932820615056929751176),(1753,2251609936497372893390938420232236),(1754,76472859994756558921998496),(1755,6494042136800291659911),(1756,92919471218711),(1757,8458052038247732569181269674049613),(1758,76472859994746112286384281),(1760,623979815102177205570130706585),(1761,1116978479696093205),(1763,8264843990133075779605),(1764,2352999702804218912711868837707796),(1765,16644243521),(1767,1116980129031184516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693879 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ab41c182d91411 0x5fe0c1817e8a83 0x262433782fd13b9 0xc1410b801f112a) (w 0x11742a183e702fe 0x39406389ff09c6 0x1b3425e85411122 0xbbc23f89811292)) (q (w 0x1d0c3b083a10096 0x1fbc3e28a190f9a 0x268c3e5882f0f92 0x36ac4588197024a) (w 0x24ac470887103f6 0x2a44bb82a1063e 0x15c43be89fe818f 0x22c409280c70a72))) (q (q (w 0x24ac18f81fb1b56 0x12c36689770542 0x31e43888e10152 0x2a642dc84a50f15) (w 0xc7e31e876c82ff 0x11fe45881250cb9 0x7bc1c18d570b16 0x16343c744e391c2)) (q (w 0x3942a586ed1162 0xa8449584e31122 0x12c3668871018e 0x31e0cb88e10152) (w 0x31a0cbc04b066a 0x2792063c04b065a 0x31c379804b0652 0x150e2c584e38152)))) (q (q (q (w 0x2c54326c1d915f9 0x2d623bec4a905aa 0x2bac43f8d3501ae 0x1f5425e87c51432) (w 0xca442e84e31366 0x1c8402585431346 0x1f4a3c5c0c70152 0x68a3c7c129025a)) (q (w 0x401c875b02be 0x19d4193852718be 0x14ec62483a1073a 0x22743c78c508003) (w 0x1e2c4ff83870002 0x2bac42e887f1a6a 0x28643ea882f0652 0x26cc3e587bf0ec2))) (q (q (w 0x12f44d187cd0f8a 0x31c39086cd04aa 0x1f42a184e30152 0x227201cc04b05de) (w 0x494150885d147a 0x1c840258039022a 0xcb427180a9018e 0x2b2c62440398096)) (q (w 0xf42054c58b024a 0xe44fa415f9026 0xf546c983d08347 0xcac01e438783d6) (w 0x81a293c1a309c7 0xec52242078706 0x1c3431c8ba48a77 0xc4460f86b90db6))))) (q (q (q (q (w 0x216c1be8b79062e 0xf5433c83ce8a87 0x19a413e82810546 0x1c3423a86e10c72) (w 0x355417e44758e1e 0x25c48542fd9592 0x36ec3e5882d05fa 0x24ec3f587f10fde)) (q (w 0x241448686c9097a 0x38c370863911ce 0xdf443e890f01b6 0x1ab436784750706) (w 0x68c06b85431946 0x216a23ac52700fa 0xb9c3db45438812 0x239c48786c909c2))) (q (q (w 0x14e43678bb1121a 0x12f43a286ad0e1e 0x1ba448542e79946 0x286427085390a96) (w 0x177c482860d0fd6 0x8fc3a2890d0d92 0xdf443e88e7121e 0x1ab436782e70706)) (q (w 0x13d423a85431946 0xb9e29381a3097a 0x162c17e81231345 0x1ba217ec66f097a) (w 0x87417e8921164e 0x36ec3e5882d113a 0x1fc43f78bad1356 0x19bc30d823f0fd6)))) (q (q (q (w 0x248c35686c90bbe 0x1d1436e86e1124a 0x23a425e84f517ca 0x1f4173885d0346) (w 0x20b410e82fc85cf 0x1fbc4d58dbb0f96 0x12f449d87eb0fe2 0x248c10ec5df0d92)) (q (w 0x2f4c49286df0c72 0x68c39088e900fa 0x2cc217ec2e713c6 0x1e3c0a9814f00c2) (w 0x2c5457e44758756 0x78c41f82d30952 0xcac48084750372 0x249433780a9113a))) (q (q (w 0x23a42c582fd0d9e 0xb9c39089e310ba 0xf2173c1a3097a 0xb9e17381a30666) (w 0x249a17ec6390db1 0x1c7223ac2e71946 0x20a4281860d064a 0x3452293c7c50fd6)) (q (w 0x1d144be45438d9a 0xc4406b84e10d92 0x14e41be8a190d66 0x191c2a1891114d2) (w 0x1c8435684bd0c92 0x192425e858b0a4e 0x1b3c4c286470c8a 0x14e40f585d68cf3)))))) (q (q (q (q (q (w 0x160c2cb84e1115a 0x39448985270f6e 0x12f436682ef0a86 0x149e32386450c92) (w 0x7ec23285f5129d 0x57a323c37d0e42 0xe845ca415f83d6 0x47c0af88ad0b2e)) (q (w 0x1c34154864710da 0x149c488837d15fe 0x19e44b98207111a 0x11d435686cf130a) (w 0x192432289270e42 0x2c820afc2e711b6 0x23a2103c15f0c46 0x2f4c492862914c6))) (q (q (w 0x315a103c20702be 0x8da173c15f0e42 0x1e3c51e4475854a 0x240433780a9113a) (w 0x1d14185876d13c6 0x1894491862911d2 0x57c31184bd10ba 0xb9c3678925117e)) (q (w 0x19161998527840e 0x1b3c492862502bd 0x512324c2e7040e 0x1d403180d70bde) (w 0x8ac090831300aa 0x1f343ab832d1202 0x1db4490858b1346 0x23a4324892313ee)))) (q (q (q (w 0xb9c293811f0c8a 0x57c31182070d66 0x296052828e82bf 0x17e401587030331) (w 0x2bcc448402b8bfa 0xcac47e41999162 0x57c173c0c7040f 0x17be04b89768a4f)) (q (w 0x17e60f780f915b5 0xf545bd88130f79 0x19161be88e107a2 0x191441381e51161) (w 0x191647085f91122 0x24542fc88910a96 0x238443884bd0a4e 0x31c47e85ef02be))) (q (q (w 0x1b43d445ef82be 0x128c33b8a588c93 0xe7454c871b07d2 0x1f5441784dd0b72) (w 0x1f144d987cb1432 0x19e60e88cd6873b 0x6660f781e50331 0xae1fd80f70055)) (q (w 0x28644e787d702fd 0x5fe25e84dd0f6e 0x140c34980c50a75 0x2c4c27083eb1592) (w 0x1f6450c8b0f1366 0x12f42dc87d70faa 0x23ec44840c58d92 0x31229dc5390a96))))) (q (q (q (q (w 0xb2461980c58952 0x1c0e030814a8dd3 0x2b9c4cd8a771b9e 0x306c49e471d81f2) (w 0x213418b85b900e6 0x26cc0e880d70faa 0x12f44d18b5313fe 0x31616980c48eb7)) (q (w 0x1d0427089fd12d1 0x48c0a7800301ae 0xfac3ad8115024e 0x1c740bf889107d2) (w 0x238425e8ad10522 0x25dc2f2853b0d92 0xb3a091c3cd0726 0x209c4a088911836))) (q (q (w 0xf3409188b1075a 0x14ec1be8bc7097a 0x1cc06389770bca 0x1ba4062884d03ee) (w 0x23f42f28bc70a76 0x3161be8977018e 0x105c030824d00a5 0xbd453b828f1b9e)) (q (w 0x26c4573871d0056 0x18bc2f0837d11c2 0xba415b811280a7 0x17ec34982310cda) (w 0x1f6420186531626 0x7442dc8a21162e 0xb242f080af0952 0x124c2208dac815f)))) (q (q (q (w 0x29dc04e81b50b52 0x251418880cb1b9e 0x1bc417a834b02de 0x2134619807305c6) (w 0x13d40298891015e 0x18bc1be872312ee 0x71c5a9409d8782 0x26c417a8c33024a)) (q (w 0x2bc4138890815f 0x1c8c4bb809d1162 0xbb45f189c0813b 0x22443e689b10f7e) (w 0x2a441389a30cda 0xe4c40988b1024a 0xf32065c8e1097a 0x2d4a04ec37d013a))) (q (q (w 0x2740dc81e50cb6 0x1c8c4bb84bd0196 0x2762f0862f1aa2 0xa3c20b824d0c39) (w 0xac35982f514ee 0x22444d881ef15ce 0x18bc6a8809d0a96 0xdf406289810bc2)) (q (w 0x31c03e8527122a 0x87c4c488e110e2 0x57c2f7872312ee 0x22c42a58826813b) (w 0x3160f781e51122 0x111c3448d550815 0x11fa091c5b9094a 0x21c419588fd0dda))))))) (q (q (q (q (q (q (w 0x5fe2c5815f11c2 0x159c08a884b034d 0x273c3eb8122834f 0x286401d81239366) (w 0x2bac40889ff0f6e 0x162c36684bd01ca 0x1a2c03d829a8463 0x64c18183010d0a)) (q (w 0x33c1d080a9073a 0x69c09d88b101d6 0x1b344ff84bd0332 0x178c08a89a30f96) (w 0x23f417d85e50c3e 0xe0c2c584f50c56 0xa6e4c482311122 0x69c09d80eb19b9))) (q (q (w 0x152c44883830bc6 0x66427a829b0a72 0x23f430f84bd0b16 0x262417d85e50c56) (w 0xa6e0af8206834f 0x20bc34480010b71 0x2a43df87610faa 0x22c43e689b30f96)) (q (w 0xac08a8dcf1346 0x188c25e817b011a 0x1dc12a858b0b5e 0xae2a582308003) (w 0x1b3417780010535 0x178425e858b0332 0x262443881a71302 0x5fc01588910706)))) (q (q (q (w 0x60af807d013a 0x1502015cda112ed 0x2c6c088817f8ae2 0x6665ac8c51035e) (w 0x7ec1c8802b00ee 0x134c00089770e46 0xbec470887109ea 0x12a42dd400182be)) (q (w 0x19120d3c58d1432 0x17e4448854b097a 0x1194015423191c2 0x21c4470823112ee) (w 0x14c05788b08537 0x27fa029c72312ee 0x18453b40af96a2 0xc440a5823505ee))) (q (q (w 0x286409142b7862e 0x35c3a084e10f6e 0x12f40578127056e 0x8d42fe40af92ee) (w 0x1a2438a412387f6 0x1f2c3ea882f0b72 0xb8e25e8a311366 0x1f6c51a818f0b71)) (q (w 0xb8c414882f1432 0x1a5c53b841700c2 0xadc05780d701da 0x12f441388b11b9e) (w 0x26242f0812312ee 0x14c44886231876 0xdf425e80cb079a 0x17846a8872312ee))))) (q (q (q (q (w 0x14e3118c3b1312 0x29dc20b804d0c39 0x3e457386b3056e 0x14c2a588911362) (w 0x48c391897706fa 0x188c61d89890bc2 0x2be25e80c480a7 0x3b4062c7b914ed)) (q (w 0x45417840cb81fa 0x260436480cb029e 0x2bc02988fd0616 0xa6c391821f12ee) (w 0x188c03e86f309a6 0x24544c488e1013a 0x60af88710002 0x14e5468a4704e9))) (q (q (w 0x2a3204ec58d15e5 0x2632057c85700ee 0xb9a000c00102be 0x100c665418f931a) (w 0x21c4118802a8537 0x63c48a898d018e 0x25dc0fd81988463 0x13d426985970cba)) (q (w 0x22c4092891500ee 0xc2c47088710dda 0x18a447e86251302 0x238443880010462) (w 0x273c325419982be 0xc745f74231952a 0x8c43db84e10d32 0x35c07c88910a96)))) (q (q (q (w 0x2dfc2818115056e 0x874458898103ca 0x19bc25e823f0152 0x24544c680c711fa) (w 0x25dc438807d031e 0x14e41bb418f8e46 0x1a442dc88910ca6 0x286458987d515d6)) (q (w 0x23843e287c91366 0x2344d38890843b 0x12a410e8503022a 0xb9416c82df109a) (w 0x2a44588bd70592 0x25dc470898d097a 0xc2c48a86cd0e46 0x189447e898100ee))) (q (q (w 0x19bc0c786230c52 0x21c44708199043e 0x1e32000c00102be 0x1f5c42685b900e6) (w 0x22c466b8a1903a2 0x25dc579854b15d6 0x1c8c10f83c70792 0x97407286cd0332)) (q (w 0x21c44708891122a 0xdf41c1815f097a 0x20439a40018002 0x186430e4081830e) (w 0x61e1968000811b 0xbc20c7c3330001 0x263400086f3023e 0x2604364815f1292)))))) (q (q (q (q (q (w 0x63c47e815f09a2 0x61e0af8187122a 0xdf40c7c32d1229 0x60af8001030e) (w 0x1f0a0c3c6690e21 0x4495419987e6 0x57e197800182be 0xf20e5c1cb110d)) (q (w 0x2f24042421d82be 0xade34b8a0a843f 0xb8e385846b10c1 0x3602016c02d08e5) (w 0x3ec66f42e788f2 0xaee36882ba85e3 0x1cca180c6d31909 0xf5c1f7430387b6))) (q (q (w 0x996312826486ef 0x2d5a135c3d904d5 0x1b0c2f843918d8e 0xf660f88cb2873b) (w 0x4e21edc6c315e1 0x16443fe413993ee 0x3a665b80e887d7 0xe9a1f7c6c51a61)) (q (w 0x147415a43a78b42 0x102e32184da856b 0x1f8a146c6430519 0x189410f44478736) (w 0x11ce3648c72843f 0x262144c6290511 0x31dc22f4099837a 0x6de18181b688bf)))) (q (q (q (w 0x13b2181c38915cd 0x41c2bb83110d7e 0x10c437044798712 0x1c2c35884eb08e2) (w 0x1c7c36e86ad0ad6 0x13461be8db488ff 0x5fa1ecc57107b1 0x18d4191417f8e46)) (q (w 0x6de36281b68647 0x25ec44586c90569 0x1f1c39844db92e2 0x2293c4031056) (w 0xca4000453b8662 0x4545458c508a83 0x1f6c28187470c9a 0x2a4415882f0f8e))) (q (q (w 0x2f4c2c589050e36 0x14ec2a0885b13f6 0x425e86f3072e 0x12a2b3c21d04aa) (w 0x1bc2ee45718c4a 0x227c43545a980c6 0x12c3648625056a 0xbec269886d10d2)) (q (w 0x332c2938cee8b77 0x199453e822909b6 0x16ec5e98a6300ee 0x136e2c585af09a6) (w 0x136c09080770b51 0x136e00085af0c7e 0xc2c293c62512dd 0x233c43389710096))))) (q (q (q (q (w 0x2be4370871f12e6 0xbec1cb853b09b6 0x874000863f0ace 0x14ee198886889b7) (w 0x242a2d4c5970ee9 0x36842ddc8f30656 0x24822eec4db0a3a 0xcbc4f389e31ab2)) (q (w 0x178e28e86f311e6 0x177626d85dd1b42 0x278a2f7c9f710cd 0x17c64fd89f50652) (w 0x136c28e85dd04aa 0x149c02545f98de6 0x1dc4b989710242 0x17bc17d89f70c7e))) (q (q (w 0x17742fc852795f2 0x136e26d851f0a3a 0x24522eec59d135d 0x17be26d85418a82) (w 0x9ae33a866f04d5 0x22fcc0cb1311 0x23f230cc4db1b96 0x41d7861f97f2)) (q (w 0x12ac005463589b6 0x2b9c06246438962 0x13fa062c389133a 0x23dc1d483b7022a) (w 0x224415a8977035a 0x18944c480cb018a 0x1b2431a81970c46 0x263425e84d30bca)))) (q (q (q (w 0x41cb85ef075e 0x187a065c61909b6 0x186406589810616 0x42f783af11c2) (w 0x147401540cb89b6 0x10d2015c4db0196 0x286a0cbc155119a 0xca448a42b583f6)) (q (w 0x1d7462845ef89b6 0x36f40bf8155035e 0x134c27a85ef1256 0x1dc28e897711c2) (w 0x32c28f88710056 0x25dc48a82b509b6 0x32c28f88710a3a 0x13fc1db417f89b6))) (q (q (w 0x4941d48399097a 0x134c18581ad1162 0x21c40bf84651256 0x32c28e89770a3e) (w 0xad626d802b11c2 0x134c15a86250bf1 0x147c438830b1302 0x12c31180cb11c2)) (q (w 0x136c4c6802b05f6 0x75c428402b82fe 0x147443340cb83a6 0x178c2dd417f8a3e) (w 0x57a0ebc21d0a3a 0x75c47e89770a3a 0xcc442d415f9b42 0x159c28e85f083af)))))))) (q (q (q (q (q (q (q (w 0x8760af82550de6 0x273c093826b0e35 0x152c3ea8b531442 0x2144071874703a6) (w 0xe5c25e80c30606 0x30e00083310b16 0x30c115848d1011 0xcc443583230452)) (q (w 0xac06b8c4309a6 0x30e0af821d0002 0x25c41c4883b0709 0x35c26980c31b8e) (w 0x57c31f821d0056 0xfec03183de8187 0x2b605688dd0242 0x1894068833110d9))) (q (q (w 0xbec06180ad0a76 0x18fc01580d71886 0x30e0af821d0002 0x8a43208daf1995) (w 0x1dc18581510cca 0x13d431f8c4317a6 0xac06b815f09a6 0x57c4fb80c3043a)) (q (w 0x147c28e85268187 0x30e0af821d0186 0x2b406240d18a82 0x9ac13340c591c2) (w 0x2d4c3ea803b139e 0x12f42c587471442 0x38c06d854b03a6 0x18944c480c51122)))) (q (q (q (w 0x134c06880ad1302 0x4470802b01ae 0x26340af80c70c46 0x372a056c0c312ee) (w 0x4061815f07b2 0x2b72062c0d1015a 0x305c3e683110f36 0x100c02783950a0a)) (q (w 0x8a44268ccb05aa 0xedc0dc81f9022a 0x23dc03b830b1162 0x3146e181ad16b2) (w 0x31c31180ad01a2 0x12f426984f50002 0x26340af802b01ae 0x122a000c0c311c2))) (q (q (w 0xd3425e84d30b2e 0xb541ca8c170622 0x188c1148ccb009e 0x2454025830b076e) (w 0x213449588b101ca 0x7ec0f381151122 0x23dc0dc81f103f2 0x21c44bb807716b2)) (q (w 0x2384000851f0a3a 0x35c0af80c3131a 0x626984f50056 0xae2c58c81022d) (w 0x582056c41707c1 0x1bbc43040c3825a 0x31e01784f2818b 0x2b12068c4891b65))))) (q (q (q (q (w 0x20e206dc5e10c5e 0xa3a071c5630ae6 0x314c41c41178572 0x2cda093c6b70dde) (w 0x1dc20afc5e1045a 0x2c620b0c34f06ba 0x36120d6c5630ae6 0x153c52c421d898a)) (q (w 0xad624d85d484cf 0x652191c3291241 0x18dc13b41958aee 0xd3e43888fd00ee) (w 0xd7635886b3086d 0x13aa1b7c36f0dc1 0xc3a1c2c5630992 0xccc47e4389844a))) (q (q (w 0xa041d6439590e2 0x1adc275439984fa 0x84c1be830e8753 0xdf40c043b7841e) (w 0xf660fd84f08303 0x19f4126841d0c41 0x107625585d2849b 0xbfa21bc0c90215)) (q (w 0x1ae41be83890cd2 0xf8a17fc56b10c2 0x153c2e1438988a6 0x1226039843c88cb) (w 0x1c3a245cd8b0b01 0x8fc11843a98752 0x131665b88ba891b 0x1572232c4a508c9)))) (q (q (q (w 0x153c2dc44db9ad6 0x10144f844f1894a 0x19bc6aa44ff8ce2 0x1dc31e843c8a0b) (w 0x12b4475452787ee 0x157635d81988a83 0x182a090c63d0241 0x2b122b3c6a509fa)) (q (w 0x2b421c45bb8c7a 0x57c03b8bb707ee 0x2492056c0db041e 0x314a06dc86b04c6) (w 0x124421080110aba 0x1dc29383850872 0x2c1f1415f87ee 0x175607d84ec8abb))) (q (q (w 0xbfc1be83f10751 0x178e1db88ba85ff 0xbfe391856b05fd 0x273c26084fb19dd) (w 0xc9430845ef952a 0x2e32066ca95019a 0xffc2ff45f18cda 0x138c42d43ff846a)) (q (w 0x1dda2fcc03d0666 0x1c1c27646118e9e 0x40436f86b1183e 0x187e26385108c33) (w 0x18d61cf82410f3d 0x191635686b31675 0x261a15fc2bf17b9 0x62c0b8464d8d5e)))))) (q (q (q (q (q (w 0x1c3c0d280cf068a 0xb8c0918a76819f 0xb8a0d2cd17084e 0x19762b086ef0146) (w 0x1c3c6b281a50719 0x5bc54b85130d5e 0x111454e80cf02da 0x175c0f581e10dde)) (q (w 0x19720b6c5610ba6 0x25aa0b7c95d0992 0x174c0b7800102da 0x1d14171416d8ac2) (w 0x5b43778561034b 0x5c20b6c5610ba6 0x6240a841e18516 0x144c214870f068a))) (q (q (w 0x5b43778a9d019e 0x33e2b085d70ba6 0x63a1c6c331123d 0x1c3c0c581ff14d2) (w 0x694438896b153a 0x174c2eb86ef096e 0x5b6000816d0ac2 0x1bbc0d280cf12d5)) (q (w 0x15840b680010ba6 0xb8c3a2816e819f 0x174c06786ef0ac2 0x4c0f040cf8ac2) (w 0x241c000890882db 0x62e206851082df 0x31f20c7c59f0839 0x167c0c541a59356)))) (q (q (q (w 0x7862cf8cf28317 0xb8e4658001118d 0x107664c80011a09 0x33a214c59f14a1) (w 0xb6413740cf8b36 0x7ec15f8da100ee 0x34ac22842bf8e46 0x2d6426882df0222)) (q (w 0x29c412e83d51b42 0x114c1f183df17c2 0x2f6c0058011002a 0x1c8c0fd81e1019e) (w 0xb64556811084bb 0x7ec3918b5909a2 0xdf44c983d088a3 0xafc228823712b6))) (q (q (w 0x2f8412e827d050e 0x5422983e307be 0x784067800b0022 0x8de0fd872317b6) (w 0x144428b85a1026d 0x8dc22488390da2 0x97639180cf14e2 0x10ec200863d1b41)) (q (w 0x15ac15fcd4b086a 0x2a3c008818f0b3e 0x1c8c0678a7104ba 0x14640f5813684bb) (w 0x1146007845303c2 0x2a3c008859f057d 0x29c412e84c707c6 0x1c8c067823708a2))))) (q (q (q (q (w 0x8ec1378da084bb 0xfcc1c0837d078a 0x10402684351962 0x10543918bdb0962) (w 0xe063568c2a857f 0x18c6d044518e16 0x15bc2288471086a 0xafc20a84b10e46)) (q (w 0x31fc196880c857f 0xafc2218809041e 0x34245ed81f5021a 0x8dc391825d0ade) (w 0x33c00a800b04bb 0x1409b42bf8e46 0x145c29985aa88a3 0x19d438d44d18a26))) (q (q (w 0x127405545338b1e 0x20a412b882a893b 0x177c1aa866f0106 0x15f212bc6550d86) (w 0x14be27984ef0a5e 0x203a2b0c0731079 0x1cc03688370252 0x19760aa814f13a6)) (q (w 0x5ae378837102d5 0xa1e140828705d1 0xe1c1bc836d1b31 0x1afc28842e99b42) (w 0xf8c28843718d66 0x323c00b438787c2 0x14e42a485510f9e 0x19962528c28802f)))) (q (q (q (w 0xd341b08a430621 0x17c4310467185f6 0x7d41bf83d08be3 0x3a64c780e88d0b) (w 0x1a2e10882150c39 0xb8e23f82bb05c5 0x370234cc7a10edd 0xa2c107821304fe)) (q (w 0x298c19787b28517 0x3c00480130fa6 0x446f46a58da2 0x3c10983130516) (w 0xa2e35288cb041e 0xa2c40683290fa5 0x4c004800f11c2 0x84c61a428b90ae))) (q (q (w 0x18fc05746a5841e 0x1ba627188e1015f 0x95a376c56917b1 0x28fc3da47158c4e) (w 0x13141a688e50e8a 0x188c02587b3047e 0x296c46588db0ed2 0x84c1078c35118e)) (q (w 0x22ec2f188e10e4a 0x2442b828b0dd2 0x1ed238ec013001e 0x35843fa8ceb1276) (w 0x2ea440b8a95139e 0x233c05787b30cde 0x238443c84c50e3a 0x231c2f188e50d8a))))))) (q (q (q (q (q (q (w 0x4c37488bb186a 0x83c00780090426 0x2be1458857050a 0x84e1a6835b0989) (w 0x19ac10a820f16cd 0x1264345428b8bf6 0x1b3c14282150c2a 0x83c13f828a8933)) (q (w 0x184416b428b842a 0xb5e3bc82d6898b 0x1eca2f1c39b1921 0x185631d86118666) (w 0x18cc345c6cf0119 0x85410880af11ae 0x339430546e9850a 0x14f4662460d8c1a))) (q (q (w 0x4c0048a768a7b 0x18e4145471d801e 0x6cc03a82ea8e67 0x31ac3fa473584e6) (w 0x1d0656288c70002 0x239439986550f69 0x1c7400780090026 0x83c13f87348e8f)) (q (w 0x1d0213fc2850422 0x83c00780090026 0x235a39ac639042a 0x6cc164808315f2) (w 0x6ce2c5871d0c7e 0x1c7424cc6330931 0x1d1c0d988ca8e83 0x18fc6ce8c1d11ca)))) (q (q (q (w 0x2400986110e3a 0x6ce38e86e9001e 0xcdc45b863f04fd 0x2400981b30fa6) (w 0x6ce38e86e9001e 0xebc0d9862304fd 0x18a43a088d684ff 0x24009827f0f66)) (q (w 0x1cd213fc1b3001e 0x235a19bc7330e42 0xcdc3da86250d16 0x6cc311827f117e) (w 0x3c00480130e3a 0x6ce14282150422 0x233c10acd9b1b41 0x15b4279427f8366))) (q (q (w 0xcde6a78da0850b 0x3682345c1eb171d 0x175a145c28b0c76 0x276434746e988d2) (w 0x1954312866f0dca 0x22dc31f82708e3b 0x84c38e82c905a2 0x9fc3e98211041e)) (q (w 0x240098499100e 0x234a108c8e5001e 0x6cc46782110516 0x6ce0d988cf05c6) (w 0x321a108c55f0bad 0x6cc53b42138ada 0x2600780130012 0x36820d9c6d114ed))))) (q (q (q (q (w 0x4bc2d5883914c6 0x327c1f183e10a2e 0x113c22484430662 0x144213fc1b30012) (w 0x241f183e10366 0xe8444b427f84fe 0x6cc28b428b89ea 0xa2c00483e307c2)) (q (w 0x185c16086828517 0xccc40442e38c3a 0x1b7c31f86108933 0x29dc0d9828b1012) (w 0xa2e3d0860c8367 0x112413f8b9d18b5 0x18460048443089e 0x185e4cf8ca30fb9))) (q (q (w 0x1b7c1ed86151915 0x1b94196880d002e 0x20a44db8ca30fba 0x145c44b88090c2e) (w 0x13d41f183e107be 0x1b440d9827f18b6 0x110c22486111ae6 0x16ac0cd8009089e)) (q (w 0x2422784490c22 0x5e00486d1070e 0x1b4400b8583070d 0x333200bca770012) (w 0x18e44c341b38c66 0x10e403a84b884ff 0xcd43e946118866 0x184403b8d9b1012)))) (q (q (q (w 0x1ecc41c863f0872 0x113c1f083df0656 0xcd600484430892 0x1ed43e786250541) (w 0x366c09c84eb0fa6 0x10cc30885cd100e 0xf7c3d389f515f2 0x5c64c83e307c2)) (q (w 0x110c224844f0c7e 0x29dc19a880d0012 0x201c319861c8543 0x18461f2823d047e) (w 0x24ec40386cf0365 0x1b941ed8817152a 0x1ed415087b307c2 0x113c379883904fe))) (q (q (w 0x241ef84430892 0x1fec3da461587ca 0xf7c22186f304fe 0x316a30bc3e50012) (w 0x201c30b82d11732 0xf841f281b30c22 0x15246b982a10f66 0xf7c1f184eb0f9e)) (q (w 0x2422784430892 0xdaa0d9c6150a72 0x99416582cd088e 0x24ec3fd8a3f0cde) (w 0x1b3c40385df047e 0x1ecc19a87a70366 0x9fc3da86c30542 0x326425e83e50de6)))))) (q (q (q (q (q (w 0x13ac3e78557002e 0x110c224844f0a72 0x185400483df07c6 0x2ff424c41b394ee) (w 0xf7c0d987dd083a 0x1124227801707c6 0xcd440680090886 0x319a00bc2a10f66)) (q (w 0x166c63341b38b3e 0xcd642a89868543 0x3fc27743e58866 0x3b407e87f4883b) (w 0x113e4e78cee8887 0x16e032805b0fe9 0x19602f806b0fe9 0xc1435186a916e1))) (q (q (w 0x1b6224cc6c50e7e 0x1ac435b84710862 0x10c627684f31396 0x18464fa863f0c31) (w 0xda42a2855914b1 0xcc063455986ae 0x18562d28a96818f 0x10663698419173d)) (q (w 0x334a0bcc53102f1 0xbc10446178996 0x18662cd8a968413 0x1072319c0510875) (w 0x3ec142441d87f2 0x10f42588ad2850b 0x13b2354c3fb0d82 0x3682265c4cb01ea)))) (q (q (q (w 0x24b2360c15300be 0x295c194847f042a 0x24d2367c4d308fe 0x274c0aa84ed004e) (w 0x9e0f8856d050a 0x13b45ac85cf13e9 0xca452b8a630d62 0xa166d084d308fe)) (q (w 0x1b3c277842f17ed 0x27943b486dd0d62 0x16bc23f8285125a 0x1b3e6568770850b) (w 0x1b66220844b0af9 0x1cce486863910bd 0x282a39ac58b1955 0x124c25c43398672))) (q (q (w 0x29c4206800a8e7f 0x1d1e5af890e8e83 0x14e42a88a4309d9 0x20946cb475b89a6) (w 0x18c437c471d8e3a 0xf541e9834d0726 0x1b0c32a871d0592 0x95c48746318dca)) (q (w 0x28bc1fb827e8df3 0x241c13fc6b10d5e 0x1b4448489110096 0x25c473863b0dbe) (w 0x155238ec3370e3e 0xeec41486e50c0a 0x240438f8917072e 0x27ac44d45558e4a))))) (q (q (q (q (w 0x102a3aec115024a 0x89c348828f0562 0x17ec08882d502d2 0x6bc41e85250a6e) (w 0x12dc58c8ad316b2 0x17242e885cd0956 0x101421d84670942 0x1a9c17986130806)) (q (w 0x19bc48188bb064e 0x1dc3ae882d1626 0x20ac3f6809711ce 0xe5c1dd88310f7e) (w 0x1b1425e8555122e 0x1c7418f827f120e 0x1abc35886d11212 0x239c31d86df0d5a))) (q (q (w 0x245c3928901012e 0x5a63a383370e3e 0x87a05bc0b70c35 0x27441ed42f3842e) (w 0xeea19bc6e51342 0x3ec013452596d6 0x155633a8a0e804f 0x2032309c9f51b41)) (q (w 0x130230dc1310256 0x24ec473471d84ca 0x245c487826500ee 0x184c39289010e3e) (w 0x9d23a3c169121a 0x365c47382c90c7e 0x8f43a38397047e 0x2414312826513be)))) (q (q (q (w 0x240438f8917121e 0x184c0b4890d0e4a 0x164419b416997a6 0x1d1e19789008c27) (w 0x2d6441e81f70e51 0x198447384a913ea 0x19542c586e504ae 0x24240b4890b0de6)) (q (w 0x1d765e9890f0c4a 0x9d413982e10475 0x35bc061823d0406 0x13bc5a5839707f2) (w 0x18fc39086b11202 0x27d403b8a6316b2 0x17945e9890f02d2 0x1c843a3476d922e))) (q (q (w 0x226c0f289008eeb 0x10bc1d08397032e 0x13bc5c28423085a 0x1b7421886e10d62) (w 0x242c2c585e50eea 0x23da211c66f02d2 0x162c21188e70eda 0x108e0b4890b122e)) (q (w 0x243a217c3971add 0x226a211c42317a6 0x298c4734431825e 0x1dd667889168edb) (w 0x1dac65786eb170d 0x1dba3b5c7a50f42 0xcbc3b6428b8516 0x245c269816f0da2))))))))) (q (q (q (q (q (q (q (q (w 0x86610c845e8edf 0x1b443b78ca31201 0x5be48b84d302de 0x355434b82190409) (w 0x11f4332882d170e 0x1fdc3f7839f0736 0x24ec6b781ad0fc2 0x2434430848d0bbe)) (q (w 0x2414629823f0b16 0x1ac448486230c72 0x328c3ba86e10d5a 0x239c48889030e42) (w 0x243c48b847f1216 0x1d1c0b7890717a6 0x86623081ad91ce 0x183a1cdc9f90359))) (q (q (w 0x10bc211823d01fe 0x216c03b815f121a 0x27d439089010662 0x243c1cd890b0b16) (w 0x18fc10c890915f2 0x245c0b78907035a 0x164421888d482df 0x4cc1c341ad8b06)) (q (w 0x42a10cc41f026a 0xb7c11d4387800a 0x19e17280668737 0x24321cfc549120d) (w 0x26dc4e783db0c5a 0x17e2211c7d70faa 0x6b62c58909035a 0x5c53080ef073d)))) (q (q (q (w 0x158403084a905a6 0x7944f787ff029e 0xe7e31586550d86 0x226c2c883dd0df1) (w 0x2434315816f073e 0x360c483439f99d6 0x164419b85390a92 0x10c6097861b1136)) (q (w 0x2434218839f0ed9 0xe7e0b78ceb0da2 0x154425484230b7d 0x7bc0fb887d107a) (w 0x10c60b786e50372 0x1b1428e84bd0cf1 0x3ac483887d0a92 0x18406b801701de))) (q (q (w 0x54c3ff814f0ac2 0x5bc3728422891b 0x21f45de80c28847 0x16fc0e381d11136) (w 0x30c44d45f98952 0x241c52180ff0382 0x1b1428e89fe8187 0xfc4622460f8b16)) (q (w 0x11c21a80bf0172 0x16fc00b84a1009e 0x241c06180fb01fe 0x6bc0aa80d70c1e) (w 0x108c2fc883d0ac2 0x162c218848d022a 0x30e0b7839f1212 0x290c68d875d1219))))) (q (q (q (q (w 0x14e42a48551120e 0x30e0b7839f0186 0x16e425083db0e65 0xe7e0b786e50846) (w 0x1954211c62518f9 0x13ac1f383f7121a 0x1a6c25d839f0a72 0x1f1c28385030806)) (q (w 0x20a441589ab136e 0x241c5e9890f170e 0x216c290816f0dca 0x245410a890b0186) (w 0x50e0a18b52873f 0xe7c2a484bd0c1e 0x30c42d852102de 0x47c48a82151216))) (q (q (w 0x85448580c310b6 0x95c47340c3922a 0x3074531890f0c46 0x2434368816f17a6) (w 0x2454061890919d6 0x18fc14488e68187 0xf7436f890f120a 0x243432a86c30da2)) (q (w 0x6b212bc16f19d6 0xf6c2a4890714c6 0x33ac368890d04ae 0x1b94061858b1212) (w 0x245410a890b02de 0x6b63b5860c8187 0x267a12bca95139e 0x1644539439f958e)))) (q (q (q (w 0x1236368861e8863 0x27ba2b0c4a91569 0x70c2e045b9825e 0x100c30545f98b22) (w 0x18bc160861c8c17 0x1a0c36984130bc2 0x1b456142c18cfe 0x18762208c4a8c37)) (q (w 0xe6e13a839b04e5 0x1fe230fc597066d 0x7bc0aa41a5834a 0x19e6529868c8c5b) (w 0x324c46a80c907c1 0x341c3467f891a 0x13ac6d48536870f 0xabc33f8a6c8df3))) (q (q (w 0xb14341467f898e 0x18940d2868e858b 0x45a341c66f034b 0x4da08bc343053e) (w 0xd5c52c4343899e 0x14f6361853c8e67 0xf7a00dc01b07d9 0x5a1f6c5fd166e)) (q (w 0x17fa1f6c3ed046a 0x1c421fec23507fa 0x40c00b475d8ae6 0x4432410381e2) (w 0xb445e6476b90c6 0x2574000896a85a3 0x3bc07f84488edb 0x7f60fe84288edf)))))) (q (q (q (q (q (w 0x8d418882f7002d 0x15a441c4429862e 0xedc69e47758abe 0xc2e004830a8eef) (w 0x2b21dbc3b70c8d 0x1b1c08e40ad8c7a 0x5ae1d1816a823b 0x1b9a150c4cd0541)) (q (w 0x1b4c10c44cd8d8a 0x2b6056815e8433 0x2020afc06f0d51 0x11042bf4081837a) (w 0x15fe0058016837b 0x191e2c883a10435 0x20ac09f87c70a05 0x162c3378b871416))) (q (q (w 0xca445e413f8a42 0x1f5c50c84dd003a 0x12f40bb8cd716a6 0x5a0bbc5490a3a) (w 0x54c0d78c0f025a 0x26d449288ab03ca 0x1dc50886df1a02 0x2ac4141888a8a07)) (q (w 0x36c390890f1316 0x36e43585af124a 0x404354c329121d 0x1b0c4e346e796b2) (w 0x14e44c5897b0a06 0x27cc3088737069a 0x1ac435780770b02 0x298c36889650d66)))) (q (q (q (w 0x1ce44bd46118d52 0x28c44588ab0d53 0x173c0f881e7050a 0x1ac40dc861112e2) (w 0x1b9c53186d112ca 0x140c4e880da8c23 0x1c846cd898b12e2 0x1b444b28611124a)) (q (w 0x18fc43589f514c6 0x4ac098880a81b7 0x17843178a228a07 0x3cc69146118da6) (w 0x16843748b8e8dcf 0x1cde03988d08dd3 0x2d32108c59d0421 0xbc437477983f6))) (q (q (w 0x3245df804f0fba 0x47c43941498292 0x1e2c3b388fe8f17 0x1e2e4b68a9112da) (w 0x9c23c6c3311259 0x117c34782170592 0x16bc327445f851a 0x16a42018b348c9f)) (q (w 0x1744459825f1a52 0x12f431f8c510ece 0x193c439828512be 0x262c2d7878b13ca) (w 0x27d44b688ff15f2 0x27d447f425f91fe 0x4e419489168b53 0x2d643bc804a8c9f))))) (q (q (q (q (w 0x193c4c181490c4a 0x18fc4c8828512be 0xcc443941499316 0x16a44f28bd30292) (w 0x23fc2d7896d04be 0x36ba0a4c8ff08c2 0x54c0cb850d092e 0x12dc03985d90bb6)) (q (w 0x1ce5f2874503f2 0x176c29681bd0b59 0x25c0a441978bb2 0x13242af80a28293) (w 0x97e6e48892837b 0x24b2142c1491329 0x138c48b4497865e 0x262c5af8994896f))) (q (q (w 0x23fc31586291306 0x26545e9898a8b53 0x176e03688ae8b5b 0x2dfc6b7831d1345) (w 0xa144bc851d1306 0x23fc2d6823f0b52 0x27bc47a814e8c9f 0x1abc091849703ca)) (q (w 0x21cc47f86390dbe 0x193c25b89951652 0x192a091ca91022a 0x1fbc47f823f0b52) (w 0x268c3e5882f0f92 0x25e428e85ad0246 0xa144bc858b050a 0x152c0d38aea8247)))) (q (q (q (w 0x7dc44988b3109e 0x12f40dc81ef03ca 0x69e14289790a3a 0x26544c8851d0345) (w 0x68e14289790246 0x1f544d98db91345 0x14740d3858b0b82 0x69e091828512f2)) (q (w 0x1ca225bc1af0e79 0x27d44398285034e 0x22ca0d3c9950246 0x7b40f18893013a) (w 0xa144bc851d097a 0x6bc0188672813b 0x10f404e8b5918a2 0x12a442780710876))) (q (q (w 0x68c31181a70942 0x48c439828512f2 0x24b4172884e8063 0x22cc13a81c9038e) (w 0x2ef425b8501009a 0x213a04ec0770372 0x744017892d00ce 0x274449811103a6)) (q (w 0x18fc5ac8c51035e 0x21cc01881b900ee 0x25e44ca812305f6 0x27d2018c4d3050a) (w 0xcb401840678e52 0x262c31289828063 0x239403b8bd31a4a 0x3c406b825e813b))))))) (q (q (q (q (q (q (w 0x2a84124801701d2 0x8a436486251316 0x349413a82771306 0x342c427807505ca) (w 0x47c6be89b30faa 0x23942c5809d10e6 0x5bc14289790a3a 0xc40258623132a)) (q (w 0x2652018c9910246 0xc4394812313ea 0x98c0334031850a 0xc44af809d8292) (w 0x19bc4c540e9932a 0xe843118b8d17a6 0x302460f84a90dbe 0x23fc4ca836f0792))) (q (q (w 0x7dc42781fb12f2 0x22cc2c681e51166 0xc44af80e903ca 0x1f72078c1fb12f2) (w 0x3c449f83ab13a6 0x3a6074803112be 0x3c6098812b0fb9 0x48e264855f13e5)) (q (w 0x54447b893f0bb5 0x125c47f41a38202 0x27a41b78994834f 0x3a44b68b9701e2) (w 0x3a60d18101034e 0x276074809d1329 0xc44b684611329 0x5d2074c09d12be)))) (q (q (q (w 0x4c454f41a38a6a 0x1d4c2ed8152834f 0x2744af803112da 0x97c1d580f084bf) (w 0x2744af803112da 0x19bc1ee898a81e3 0x15843ec8b130d26 0x302444984a90a96)) (q (w 0x7dc0f78ca7109e 0x257c018896d03ca 0x125c4ca814912f2 0x25b44ca8c1d0c46) (w 0x23fc04e895f0062 0x32ea04ec0f101d2 0x104421d40e98d36 0xd3410b879081e3))) (q (q (w 0x97e32a83110626 0x1d1a142c0fb02a9 0x7dc55b43dd8186 0x12de3a889c4892f) (w 0x5a280c4171991 0x54c5de81af009e 0x1e8c2668c7a8a6b 0x115e22b877114b2)) (q (w 0x133632a853d1849 0x30c480816903ad 0x2d6418c815082d3 0xf7403388e683af) (w 0x30c0b781690de6 0x5a600e83768187 0x1312061c0c31229 0x5be3468693052e))))) (q (q (q (q (w 0x1fd214bc4530e81 0x2c3444b814f01da 0x7940cd88a50e5e 0x2fc23680908633) (w 0xde408b82c31282 0xb421a4117931e 0x1f6c2df84a10172 0xe644b28cef105e)) (q (w 0x1dfc023804f17a6 0x152c45281c102a6 0x3e444289610632 0x3f43fa810112a2) (w 0xe4c076805b03ee 0xf541728da0805b 0x232c08b802d0e4a 0x16c0fb80fd01f2))) (q (q (w 0x12845d5402d81da 0x70419b843112c6 0x125c452877f009e 0x2744b085510632) (w 0xb44f687210e4a 0x221446581f700b6 0x3b407e87f501f2 0xdf439083d0805b)) (q (w 0x7041d0838a80b7 0xb0e4c780c2822f 0x1e0218cc37d0185 0x253421d437788ba) (w 0xa840d9801086fb 0xa8600e84b68367 0xdfa1eec54b12bd 0x123c5c343a5874a)))) (q (q (q (w 0x123e077801688db 0x2af4262c129002d 0x25b4018895e8b53 0x50e0a189fe8b5b) (w 0x30522edc54909c1 0x1a841c5464b8dca 0x30a1c5c58b16a6 0x18400b464f865a)) (q (w 0x2922339c649029a 0x69c00b468d8ad2 0x5a34dc3ab0ea6 0xeac2d4473d93a6) (w 0x1d460f2869a8e8f 0x34923b3c48716d1 0x10c21a477980ee 0x18f40af404380a2))) (q (q (w 0x10342cf849e82bf 0xae01587868f03 0x13b426580c707c5 0x1e1e04e887287c7) (w 0x220a117c22f1ac5 0x25e23c5c5490aa2 0x44b047918292 0x141e57b85068f3f)) (q (w 0x1b9e08286e7002d 0x3582015c5230055 0x444247a38b6a 0xec13547a79106) (w 0x162c3988d611346 0x207c634403b8a3a 0x1a1e362868684d7 0x1cc636286c312a9)))))) (q (q (q (q (q (w 0x1b0c4d589b708ed 0x27a406144778caa 0x30c0838cb88f53 0x1ed6262814e8f67) (w 0x87426e801d0075 0x20744d989cf0f76 0xca4061401d902e 0x1524362801c8077)) (q (w 0x162c28e8687097a 0x1ee63b48960803b 0x162c46083b502ed 0x5de2a486c500fa) (w 0x5a1dacaaf15d1 0x1e7c4a947bd8262 0x1f0e19789208f3f 0x107a295c52b002d))) (q (q (w 0x1d9c06147c58f7a 0x1f14095841e8ecf 0x1f260978c6c8f8b 0xdec3a98beb0e79) (w 0x1f360f78aa901f2 0x2ba208bc591022d 0x2a9a3e7c549003a 0xc4406147d39512)) (q (w 0x2c3439787b48fbb 0x190c66847b583c6 0x155c06f8ace8c87 0x12ac547855c81bf) (w 0x2c1c4455d8962 0x1f8e29087348713 0x315408480c716e5 0x54008857e818f)))) (q (q (q (w 0x17ac3f386aa8aff 0x2474000891e8bd7 0x6ee0dd87388ff3 0x2ba23fec54514b1) (w 0x156637288410ab2 0x6421c4c0110711 0x15fa0c8c5850a7e 0x1ba22b9c5630ae6)) (q (w 0x12c42bf458583d6 0x12de00f84b68dd3 0x189427f86350ab1 0x31a2404c6e50cde) (w 0x203e1aa880d93a2 0x155c48e827f14c5 0x26dc63486fb1246 0x21fc1aa83671052))) (q (q (w 0x30c363803b124a 0x5243728d9b17a6 0x1fb424185589023 0x20ac31a8661136e) (w 0x18942ef86551052 0x21fc491866f06aa 0x1b9403e8925124e 0x31443208dae904b)) (q (w 0x1dc1d589f31a52 0x118409c863f17a6 0x219241bca630d62 0x21b443488511012) (w 0x20a44db833100fa 0x1b9451d882b0fda 0xfd4634897a9073 0x20a44db88371072))))) (q (q (q (q (w 0x17142e588251476 0x27d409c84610b92 0x160c5e986e51022 0x34a22e2c1491b36) (w 0x30a2e5c0770a6a 0x88422b481197be 0x1984211811d1286 0x195426080850c6a)) (q (w 0x1fb44d5866f00fa 0x1b1c4168b131056 0x20a44db86e50722 0x172421d411d86aa) (w 0x27d403b8a870a6a 0x366c31f85af10ba 0x472110c5c5065a 0x85c57f411d8c4a))) (q (q (w 0x19544078085069a 0x4e436f89230d86 0x20a44d582210186 0x160c5e9892506aa) (w 0x8866cd863f0292 0x10bc04286fd1b2d 0x26ac1cb86c30caa 0x160c1c8c3551052)) (q (w 0x4e429d83410c7e 0xca45e980c31022 0x8862e281490442 0x8821a0c32d10c9) (w 0x7ec318422193ee 0xf9c4d644578e4a 0x1dc69484390942 0x164c223845e8b8b)))) (q (q (q (w 0x1b0c2ef83910ace 0x13fc31a89df047a 0x20a44d582650c4a 0x19bc447882d1626) (w 0x1714132c8650dca 0x189438e8403091a 0x18fc2ef86c30caa 0x23621c8c66f00fa)) (q (w 0x30c35889f30b9e 0x21a44fa832914c6 0x8845e980db0722 0x36c13f8bae81b7) (w 0x22d43c840db8de6 0x36e31f85af01b6 0x4e4230826510d1 0x1f431f83290186))) (q (q (w 0x22d40a48bd310d6 0x100c2e242658c7e 0x177c32a86250e3a 0x1e4c44443918cde) (w 0x26dc398839112aa 0x30c40888290272 0x18fc3378329111e 0x1d1a1c8c1490dca)) (q (w 0x2f5445589eb03ce 0x2044230888b12ca 0xca403b8bd30186 0x524132839112ae) (w 0x18fc5e980db116a 0x6140ce889c81b7 0x2efa0c2c1b903ce 0x4440af89231b0e)))))))) (q (q (q (q (q (q (w 0xeec0c28b59035e 0x1d7c54a89cf06aa 0xd9c37d8823102e 0x249443f855701ca) (w 0x1b944fb807717a6 0x27946cd891d0d8a 0xbec2d7863f0dc2 0x57e30283268223)) (q (w 0x1eac3df8b130d26 0x20c4414882d0592 0x2f0c1d08275097a 0x22745f8891f05de) (w 0x16a400b811519d6 0x31440d78bbf0942 0x14d42e58b59177a 0x2494337811103e2))) (q (q (w 0x1b14372807717a6 0x1b844f28d9b123a 0x247a088c5af0c7e 0x4e423089230ae2) (w 0x249448e81110186 0x4466cd892717a6 0x178c1bb82931ab5 0x108c042868f06aa)) (q (w 0x26ac4db87f7105a 0x13043f58a950fde 0x189431a85c50806 0x248c2ef86c30caa) (w 0x1b7c60e827f123e 0x27dc4f286e50222 0x249c42e86e10cde 0x16bc5e980db124a)))) (q (q (q (w 0x36e03e8d9b0c7e 0x44633f855f0e81 0x14520c2c3e709c9 0xe20cec4cf0266) (w 0x2408842658a3e 0x446263848d145e 0x3c62bf8a8f01e1 0x19bc32a86c30349)) (q (w 0xb2419889251246 0x26b2149c05104ea 0x195431286c30bbe 0xcc449289230cde) (w 0x18c149843b0942 0x13ac26583e7002e 0x10c00b42939236 0x13a407a85e308be))) (q (q (w 0x97c4e787e51626 0x18d440b881d103e 0xf6c2c986c30bbe 0x2094491866f0c4a) (w 0x1f43728925123e 0x11f419885391236 0x15b42af85cd0afe 0x9fc58f8a2f0526)) (q (w 0x44436f86b10d66 0x5246cd863f17a6 0x247a021c9f513ee 0x27d4312826508c2) (w 0x366c4938bd3124a 0x248c09c8b1e8223 0x10c198891d0222 0x10e1108d9b01b6))))) (q (q (q (q (w 0x2bfc1f987050fd1 0x44611587590bf6 0x1abc4fa863f0c9e 0x18fc0884139975e) (w 0x4465d786af13ea 0x1fe448f8b030b59 0x30a110c921123a 0x23b4502425f9606)) (q (w 0x1eac0af8b7484cb 0x20a416484a10f7e 0x165c683843b1062 0x2fc402783a11832) (w 0x16a408a880b114e 0x19bc1328c51035e 0x219c4b882ef00ee 0x10c5e984bd04be))) (q (q (w 0x1b945d7831f0c7e 0x16fa0afc0c30d8e 0x1284422825f838e 0x341c21d87db05ca) (w 0x26d45f8804f105e 0x16a444b80170efe 0x1dc31f8c51035e 0x9fe254843084cb)) (q (w 0x7940fb88a5108a 0x1ee42a482650372 0x33ac31f815f10ca 0x97a0afcbaf063e) (w 0x1a4442183050dea 0x9cc16482e5042e 0x10ec5f884a11a0e 0x2d6429a80d705e2)))) (q (q (q (w 0x220c3b981ef1556 0x26dc58987db1562 0x20a4416882f0e86 0x3584177858b1062) (w 0x20644a8895300ee 0x16b4363815f10c6 0x44406182210e42 0x33ac5d7831f0272)) (q (w 0x18fc0218bd313ea 0x205c25282568223 0x195431283db13b6 0x4e637285df0cde) (w 0x1fe2033c04300cd 0x19e31f8067183a 0x25820afc3bf0271 0x8864b889730ae2))) (q (q (w 0xac4b3815f12c9 0x207441089cf0f76 0x8842a483db102e 0x11842d6807d0dca) (w 0x10c5e986c9065a 0xae03389f50e42 0x15342d886790359 0x177c1aa83bf0272)) (q (w 0x4e632a86e50c4a 0x12da0afc46112a1 0x26dc21180850a7a 0x20a425284a31356) (w 0x19540af8d610f46 0x254c4af86250e62 0x24bc4ab89591032 0x4440218bd30056)))))) (q (q (q (q (w 0xae03389f50e42 0x148c25e813f0d0d 0x258a09fc6e50a92 0x25ec09f822188c2) (w 0x25bc390898317a6 0xac4aa89f50086 0x75a015c0670222 0x12f42c5868701ae)) (q (w 0x152403b846112c6 0x75e4fa87211306 0x21a40eb851d0441 0x4e6337813883af) (w 0x2f4c230896712ca 0x1bdc40b89cf00fa 0xe2110c6e50caa 0x358443b8c810d12))) (q (q (w 0x1f6c110858b0a3a 0x1bdc40b8821139e 0x27d437286550a92 0x30742d640398d92) (w 0x44431f81d70072 0xac03389f50e42 0x10f41f384228073 0x198441484a11356)) (q (w 0x1954372862506aa 0x85c1648d6c83af 0x26ac58980850d1e 0x8863128829105a) (w 0x9cc164823d0ff5 0x95e03b863f1ada 0xb2454a8b4304e9 0x85c042821f0fc2)))) (q (q (w 0x1cc432a807704ae 0x25bc433866f0c4a 0x18fc5e9897113ca 0x57c2c581d684bf) (w 0x257c431873100ee 0x97c01c895712aa 0x19c4fa87210056 0x18fc0218bd30222)) (w 0x14cc33281ac8057 0x19046d28cca8073 0x2f4c6b682750452 0x33c0770c7e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,1842008532686258180),(4,163),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,9798992004),(13,1459212463857246217),(14,1715940184015167573),(16,124521868339641412000743429),(19,1013427025019642009),(21,136903426121792),(22,616558824216727207667691561046),(24,138546787311701),(28,34897455415694465272689880874883252403447223828542),(29,1474625),(30,1376296),(33,16711950505),(37,6235476935654773530676),(41,8560158547195238596744),(45,9335174003719872618656),(50,7895967656007152246870),(51,616563056231998736949027610777),(52,959381083127947397),(57,1153058408905253009),(62,67),(64,386578382959305066761281567924922548912145),(65,4612172464368661545008),(66,13134604257418516668452),(67,7674638256169058181253),(70,9076843046387410387110),(74,389300641935207681905832873525591345864708),(75,1843241),(76,389300641935232441916208542080267184160785),(78,138550613057660),(81,125908847075538),(82,6862963503626974257287),(84,4058720593764307058719),(86,76473118411317473239703705),(87,10939588632),(88,58337681405932862709162129),(91,4501501006575768682537),(97,1474612),(98,9445872501804106473676),(99,120960574726277),(101,702645111263600673),(102,1022571721747150195846537592895),(103,1153060607929049303),(104,2251609936497299083896645445173292),(105,1720443782971269151),(108,15089819494548301324294),(109,136904298536984),(111,309521886043736398337828691993),(112,210014908694575),(113,1139547059999383758),(116,12618099920905955893270),(120,8560302679977849061511),(129,99516339626118),(130,120960574529669),(135,954862087519273109),(137,1071984270166769830),(139,4501442453732426244125),(142,4612163456619516772405),(144,1139536611954204808),(145,1013430326977274009),(147,1139548711078764750),(156,7748189988667519389510740730363970),(159,4612149942521160179737),(160,959372834039341206),(161,19275773565373370295657770284702965782),(164,138555177050236),(176,14905446628856040898589),(179,1139531116677685405),(180,3689691126248151072774),(181,9334921798841399500947),(182,89620802142363),(183,61146719133637255188899671666298519568),(187,4612122915425703436316),(188,995397782834733202),(191,1008889885388103765),(192,9335165016312028504233),(194,102765963206876661428142100),(195,76473782489603825087250604),(196,837758051981418645),(197,1108009217821393103),(199,1153045214430683343),(200,29319808829440770737152022),(202,76472417250365396982382740),(203,5192920848324600974852965203689628),(204,1139538264443338957),(206,1108007568553533587),(209,1004404982089482395),(210,35062907538965853551231024),(211,118208238657671),(212,77378373745324965554774164),(215,87971199082632),(217,9076811512392852275335),(219,3791296842547965806306443742599900221635870724),(221,4612140929820588744729),(222,125909182669013),(229,8264843959344669401113),(235,70122715615050273139761246),(240,1153045214095073440),(254,9445746393866841890961),(258,32039854985043497655459884),(259,16644374581),(260,761199057473577093),(261,15906668685),(262,1612345848116297775),(264,9445746396066267529375),(265,1013428127954018461),(266,16711950529),(268,8523395679379462021252),(269,33249039131139350811099168),(270,1540282755513507859),(271,35062907538965853551067172),(272,7768779423420914996631371923644517),(273,10773132750418941878276),(279,846776247359053957),(280,1860043827621642278),(283,1139534415212847257),(284,1026915284316102788),(285,1026919682631049348),(290,144296673199048180279921125094338419023878),(294,9076838540037728886919),(295,93093376058321316285399060),(296,126455515512999),(297,126455716831366),(299,75261868009182039871643749),(302,9335065929423644672132),(305,8265100717857529208985),(307,17614238568165740544017971682778382365),(309,233104854523964),(316,8412530547010913353876),(317,1769972931565568044),(319,4612122918170925457425),(321,959372834844680345),(322,959354692097482888),(323,102816216842384),(324,115154464458373869058433065),(325,487302628465918862921509093492559708536876),(326,32946955232168386186657838),(327,102266259734690),(331,981902930092851399),(332,31133418919791602167971862),(333,8560316187473632854087),(336,262470492258846274375257702421),(341,76170886956420411942215844),(343,120960574963845),(346,8818557098109563429024),(347,35365138944324966537691168),(349,139104932864215),(351,9335065929424517562561),(352,131407009210574),(353,869298643609600052),(354,16040706239),(359,1139510222534189209),(360,105562780344361),(363,123615026459538941398024208),(366,563006585048645692),(369,9076843046387410649286),(371,130302598054029),(372,9445746381770468901023),(377,49872470199183893624299568),(382,140754200477925),(383,76472970819349933955915945),(384,130857387729111),(385,139100368904339),(387,124807187701924),(388,36876037950912123319763014),(389,1139536611954204825),(396,139101174472756),(401,123158187999285),(410,9298203974172413665476),(411,563005485067501599),(412,272376128562311580642758098966),(415,959375034069352613),(416,117657945423925),(417,7933050298088102748294),(419,4612122884635418083345),(420,37783211921961261162004511),(423,9150625488841889611800),(424,14020088509751603241019),(426,210015110357086),(430,9113718510237695410329),(431,14020088513050674995245),(434,107603142224867673034735684),(437,262462633392378466706752110620),(439,9445854479156642119833),(440,122060220711091),(442,1139514621721690274),(446,111229735585606127431041128),(447,869298643609600157),(448,138003139313814),(450,139102919499972),(451,810733705035423879),(452,981900731069595794),(453,29319845722928920169545750),(454,117660629778457),(455,16644571161),(458,16644374680),(460,12819210398),(461,574473094121388434720839237764),(462,13134644787616005259300),(463,37782400143611083771740192),(466,7121303503895436451997),(467,8523409190178344132761),(468,9445872497405590012092),(469,99516540985477),(472,720660063086321799),(474,196271214993500),(475,9335174021312259989657),(477,210015110357054),(478,127008022667411),(479,1720442134777831503),(492,9445746396615620960409),(493,1711436586065633372),(494,9298113844446847803421),(495,887298196832829572),(496,896305396087570564),(497,66498779207022258014027910),(498,9298203974172413575364),(501,1585320401054195729),(502,574473397570477072627467960454),(503,126035128930331057606770765),(506,9298194926832661831741),(510,8707894651364148945029),(511,8707894651364685815941),(512,1026937276964839556),(516,1153060609539449013),(517,37782953658532082238308398),(524,1040455223410835663),(525,999917328669073543),(526,117112082473093),(527,8523395679379461947524),(528,1035945575865442438),(532,1031427680908771462),(533,9076847541189870796937),(535,463926293265129510),(536,4612122918174146691103),(539,6641530511650326749316),(543,15053020595190753755202),(545,7896021699202881994838),(547,522478036491845691),(548,932334193106534532),(550,106390084249006641569308697),(551,227056064118846),(552,711652314142883973),(553,119860593524899),(554,1044962118283944007),(555,75263934175122684535169125),(557,8412530547011919970436),(560,16711868585),(562,12986944725439058542621),(563,127557107761288),(566,14094924818162213699654),(569,56494340006368608151984496294695583748),(570,851279296895164548),(571,15385147564608570753092),(572,139102516584605),(575,139104932864213),(577,13208337187768711651407),(578,2535603292888878138225495933952025),(579,887312492832915590),(580,1044949475913834641),(581,959374485387387033),(583,959350843269759108),(587,106113140965521),(588,309512818362206001125912772628),(590,1004398385019617423),(607,139104932602037),(608,196819494412358),(610,716156463525970052),(613,120960574726291),(614,1010273924621897149609019056194),(616,74357203016031898994720918),(621,2515281262251981731506388558430236),(623,12544222866020157857817),(625,1376309),(627,1842030525603495980),(632,12986944728738331992093),(639,13208337187768913027151),(640,1044962121102794887),(641,8265109703064537825376),(642,210013633863767),(643,240188780772721991279255486486),(649,122060220711062),(652,123709488226454),(653,74357129229057803179778183),(658,196271215009854),(659,1031441426616230041),(660,1040449725516685447),(661,7932820611757925081220),(663,76170591736445543856177300),(665,210013231112254),(666,896304297314295944),(669,125354526933057),(672,1044962121035686024),(673,15385134050510079934517),(675,13577299091390355341329),(682,2535576055185145854442073225543724),(684,940872212699916616159216386077),(685,74961075454363176883257360),(686,8302016733900568805522),(688,12986944728738600034321),(691,108202919607636519708975187),(697,139103053717710),(701,1135030266232471708),(703,14631420108),(704,959370086871089305),(706,9445746393866707673247),(708,7711234475950516715568),(724,720663361822580868),(726,138552828133500),(729,8301904120816382148741),(730,1724939137671037008),(732,968380033428299912),(733,1031448573777354916),(746,990909030104015001),(749,841837009926003066741801500692),(750,1117016417612955807),(753,25636487227),(755,8560325195776425787526),(757,2474741206379452507225104495181874),(759,15237474531177019400254),(760,40878446666613352337510265832453161008),(762,9445872513349582291125),(764,12986944725439259861017),(773,13208765033582005379170),(774,886463599641382996314285588558),(775,37782510945686461540909076),(776,127008962699430),(777,563005485268828191),(778,1108005919286091926),(779,117111143178387),(780,1108009218089869462),(781,950348592085876873),(782,123160269267102),(783,563005484933242911),(790,869281050014154888),(792,9445602248436692607077),(793,1044949473967538311),(794,4501501007125659033647),(800,8560316187478397616260),(801,1044958823239434373),(802,9113547359708362563741),(803,4058720593763836887071),(804,720662262310944901),(805,4612208495364099522620),(806,9298271529816292950212),(808,8301994206003068993669),(813,136350045757463),(814,720660062951161872),(815,37783433336941040001228877),(816,4501491999926404235344),(818,13577299091390624178253),(819,138554371768492),(820,130307430383788),(821,138554371571884),(824,54710461067571678857928765),(825,5903665252851260752018),(831,9187478468785342161058),(832,16040902830),(833,4280131070491999371312),(834,77379554359468629844836509),(835,4612122915975593631764),(837,9445746393866908999839),(838,123709353992340),(844,1472735356159115308),(845,118209648001177),(850,117110136397977),(852,569521331455138393736838635549),(853,15643388477438490722354),(864,1013397887357468807),(871,262472608284849956900372332588),(874,233653133942854),(876,1135030266232430748),(883,120960574529670),(884,123709689569486),(886,1153045213960839328),(892,41542878107970445532528149560772698246),(895,77682819007702244307476644),(897,720660063086346375),(906,563006585048907817),(919,815239503753126021),(920,125358553669749),(921,20771337592410081520240228793716146205),(922,309520072249196622820569219104),(923,959366237170901137),(924,4612140929820655869981),(925,14056855885013754445856),(926,720660062952112260),(927,1008928926104912016),(928,981902929958592674),(929,3547445),(930,17181909221),(932,9998612718994336612418),(933,3547409),(934,4422080338314117699579800034803847),(935,1751958533056086060),(936,968380034904744089),(937,968373436425642131),(939,3547417),(940,1112516666678870180),(941,64383048216109430539526196),(942,9335178530960543686844),(943,3547421),(944,3547423),(946,262460819671553603842240454660),(947,7933059321779763331124),(948,136904768757953),(949,1139528367697231896),(950,139104865665236),(951,7859245309593845407878),(952,1819512527466643500),(954,1117016417478811854),(955,9335174003719268466836),(956,8449478080004202184857),(958,33249297399070480698712081),(959,117658348167263),(960,8781663607213365256334),(961,20771540433842114880613154476613959702),(962,3383607),(963,138550612819992),(964,87971199090833),(965,954848891298914397),(966,138551351017497),(967,7084265880767993774144),(968,138555176222816),(973,3547457),(974,3252549),(975,1139533865390080096),(976,3252551),(979,1139528367697264668),(980,9482513769126442344500),(981,15385134060406556999730),(982,15532708012996233412658),(983,14610298737421724516418),(984,9335178524913900683425),(985,959372834509135924),(986,815238953997336721),(989,3449173),(990,968358042658816132),(991,3547447),(992,13577299093589848334373),(993,123158187999273),(994,8523395679379461972100),(995,3449175),(996,968387732626989209),(997,3514711),(998,968380034904727705),(999,563005485268787285),(1000,12986944727638819995665),(1001,9076843046387410665607),(1005,3514721),(1006,103366039601204),(1009,309520072249196622269001236505),(1010,3449189),(1011,3481957),(1014,3449191),(1015,3481959),(1018,963850593599782998),(1020,1139528367697559616),(1021,563006585048530982),(1022,20771337599837721755952508793843449885),(1023,87971199107205),(1024,103366240968851),(1026,15237560107816880586802),(1027,1035908187637710950),(1028,7708202052238606130003864191516701),(1029,1008886589873487968),(1030,210564866154556),(1031,563006585048907836),(1033,869299742987010207),(1034,9335065928322052685958),(1036,126458065182804),(1037,8412530547011919970441),(1043,29319845722928921511714845),(1050,31133308135730623310725137),(1068,1013430876867518624),(1079,8560325171035266678918),(1085,869282149525799060),(1088,1914090322020597840),(1099,689133764974657566),(1100,70126147096801536703266948),(1104,703187724824897537175839735820),(1121,4612122919272450531357),(1122,233103378071614),(1124,197370525311070),(1126,125359158239381),(1137,8117436686676624883865),(1147,92919001432212),(1148,1004416529646256264),(1149,68916889154720540321357977),(1164,7933032305682778628231),(1172,1013398437112299536),(1176,12986944727638819938321),(1180,1117009262330716185),(1181,196819494412329),(1183,117110136438931),(1186,103366241173637),(1187,125908377288852),(1189,114852565098911130903347229),(1210,16644243509),(1215,9445602257235269116061),(1227,103366958043227526810714191),(1232,210015110283295),(1234,210013029818430),(1237,3416421),(1238,287235338559212775893325447236),(1240,869294245831483545),(1241,3383639),(1242,210015110307871),(1243,3416445),(1244,3121505),(1245,62871263855893024783581320),(1246,125908847091925),(1247,309521885785522518650746675232),(1252,138003474981012),(1254,15975173135897138036753),(1255,3383679),(1256,3137917),(1257,87971199090823),(1258,1013430327111630998),(1259,117112082702469),(1261,309521886338983395354844299344),(1263,13208364209916567396390),(1264,12885336089),(1266,1157562001754161216),(1269,1013397337601654920),(1270,77378373754332164943773841),(1271,869282149525799048),(1272,13208364209916567396422),(1273,990909030104211609),(1274,17181909161),(1280,1116981224716894238),(1281,9076847541187790422153),(1282,869283249036984350),(1283,5645379301272462032926),(1284,77380587498732848208527522),(1285,36876296218843253006073888),(1286,36876037964426220803850272),(1287,2535563671855448907461402672087084),(1289,7932847631706153353351),(1290,2231322579063310946033274303594518),(1291,136905708314793),(1292,3416405),(1294,3137895),(1295,1062975421309026473),(1298,130307430326444),(1300,869296994543485073),(1301,115465033841591145481297942),(1303,123709354033357),(1305,210015110414398),(1307,9445602259984048185489),(1308,122060220342407),(1311,563006585048629286),(1313,689132662241525788),(1315,869296994543542434),(1319,990910129817165977),(1322,1116976830227316788),(1324,262470492037476332793191841836),(1325,17181909207),(1326,196271215009886),(1327,117110606307475),(1329,16712122537),(1330,968383332164452484),(1332,9445872513898734166197),(1333,7748722302883969331622784384090132),(1334,120960709206164),(1335,95668787273879),(1338,1031448024155627655),(1339,136349240836228),(1342,1139546507558756505),(1343,4612208492615790461008),(1344,3514709),(1345,9297843613625530097688),(1351,123709689569415),(1354,3383655),(1355,1108007568822427798),(1362,15237433991633413062678),(1364,869294244422164616),(1368,1711436584387518493),(1372,117659019165749),(1374,87971601784967),(1375,1035945576267300947),(1376,720662262310830213),(1378,1044961022799683748),(1383,309521886043754414385807376404),(1386,4612208487667383910460),(1388,2535603292888472287334577115463712),(1391,67102467322050530428240014),(1392,105563317149720),(1393,14130642861308592717904),(1394,124826092403235885767188519),(1395,103366241001619),(1396,208915598712924),(1397,102762273731957281459183645),(1399,1108003719927685270),(1402,959372835650085017),(1407,135802303979684),(1408,38552257109160265760026323714493317205),(1410,869283245211238424),(1414,87421443252359),(1416,14020088509750529646652),(1417,3481969),(1421,117658348609669),(1424,1139547611433074881),(1426,864776896871931929),(1430,117659019165721),(1433,1040445876421034153),(1436,4612208486567536721951),(1437,75564874335441879278280861),(1438,117112082899092),(1442,1711436585126035516),(1443,117660630450262),(1444,126035128867289459990429732),(1445,1139527817807241369),(1447,138549740404789),(1450,1108007568553975958),(1452,92919471218836),(1453,11806208975238779371537),(1454,12618126940854452674630),(1456,117659019165761),(1457,35062427860559644097486873),(1465,116010624778388),(1466,4612181471567312191536),(1467,210015110283329),(1468,9445872497404247711892),(1469,1153060604975915181),(1472,37782178872765186920652825),(1473,37782178872765186920652820),(1475,210014909030494),(1477,2150128559605231334346751075393563),(1478,4058752122259763609648),(1480,124806717800596),(1483,968391031027835033),(1486,136904298913985),(1488,127008694296791),(1489,1108003719121903763),(1495,16712122597),(1496,9445872512250003554485),(1498,968391028141875336),(1499,125908376821907),(1501,13208620918393929523298),(1502,87971467567237),(1503,8560316187477793742984),(1505,210015110225951),(1509,4612154449419322048543),(1513,2040039),(1514,4612077878328575647773),(1517,1153060607928934560),(1523,114362497957957),(1525,103366240837765),(1526,16644243497),(1528,91819959591047),(1529,562998337772101663),(1531,1013416029299310728),(1532,16644571177),(1533,1035914782559625239),(1534,959382182505652377),(1535,37783211899442163177742365),(1536,11806208974137388687377),(1537,37782990615075573182365727),(1538,684626311486185496),(1539,1108003720128938134),(1541,4612077878328240087065),(1542,1026899886588960809),(1545,37782141889192951520952351),(1547,7896021713497137275014),(1549,125355601207437),(1550,16712007895),(1551,135802303979668),(1552,869298093987987519),(1553,136348636086288),(1554,15053020599039849799746),(1558,1116972981131706408),(1560,968373436358566035),(1563,37782510954696409776373792),(1565,136354743525417),(1566,12986944727089064181789),(1568,130307430523052),(1572,210014103674911),(1574,936862535100989575),(1575,990909030104211613),(1576,92919471218838),(1580,13208985767694482341989),(1582,74961075454362628134158481),(1584,122060220391559),(1585,115758115495227372037423126),(1586,13134644787616139747396),(1588,208915598712892),(1591,14020088509750529450013),(1592,1117010915759415428),(1594,127008492937426),(1601,107598678058758090038738980),(1603,990910129817165981),(1604,108312969494662),(1606,127008023158934),(1608,210014103388219),(1611,127556637491281),(1613,115465033810065948089704470),(1617,139104933036225),(1618,1044962121573073032),(1620,74357129229057800495366290),(1622,14942340134597927993410),(1623,14610298741271156064322),(1630,7859209291242790887558),(1631,13614134027244725207072),(1632,267426484136043858984283013152),(1633,118211795656837),(1637,8560316187477793636484),(1639,8560298169780749336712),(1640,127557309087877),(1643,2352999702804366491168061698342932),(1644,8744801651410431770822),(1645,74357535088955371967389858),(1649,16040730798),(1651,102762421323925919113617413),(1652,74357498236005669179801735),(1653,16711983319),(1655,210013633888318),(1656,139104932782273),(1659,37783211994028203599167568),(1660,16040730801),(1661,122060220457095),(1663,1013398437381013534),(1668,139102651064525),(1669,12986944728738331566097),(1670,1013398437112578076),(1671,1112516666679009444),(1672,1044962120297414791),(1673,138003609215111),(1675,123709487833223),(1676,125908376780947),(1677,125908847075476),(1678,1031445275242569881),(1679,968373436022988947),(1682,8449478080004202184840),(1683,9335178524913699397813),(1686,16040706225),(1695,136353803935839),(1696,1720443784045273175),(1699,67707446875820790908059784),(1700,9335065929424987136153),(1701,122060220211335),(1702,8264857501485405077600),(1703,140754200338601),(1705,9187523500931043066009),(1709,262472003526792244406432153644),(1710,125908511531156),(1711,210013633912863),(1712,1720443784515035223),(1713,846776246755074181),(1716,1116979029519540358),(1719,463926293265104934),(1723,995408230879887496),(1727,8707908163811694452869),(1729,120960574496901),(1734,959370086870941849),(1735,999917328065093785),(1736,106113543643271),(1739,563006585048645680),(1741,136904298733737),(1742,139104932602025),(1743,720663361822556307),(1744,1843368),(1745,959354691829022867),(1752,7932820615056929751176),(1755,6494042136800291659911),(1761,1116978479696093205),(1767,1116980129031184516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693879 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195c3f78cad1189 0x85c201821f0982 0xd341888aff177e 0x74c03382c90772) (w 0x1dac03b8a7d0f4e 0x30c36f86b30662 0x1f42f2863f0652 0x44b386c90cde)) (q (w 0x1dfa088c79b072e 0xa74175842f161a 0x2bfc15882410886 0xee41a681610622) (w 0x19c3d382c903a6 0x1acc198876b14fa 0x17941d7863f0dbe 0x44401d839712ce))) (q (q (w 0xe201dc0010f36 0xec3f988031062 0x42308967072e 0x10c4fa872900fa) (w 0x177c337802b075e 0x152426e40398c4a 0x1b7a01dc4bd0a3a 0xfdc31c84ef0d62)) (q (w 0x4462018be680cf 0x30a0afc2a31afd 0x131c0c5416186f6 0x111406241ad8da2) (w 0x97e5718354818b 0xdec17a83a31675 0xa4e06b868684cb 0x30a175c36f0185)))) (q (q (q (w 0x189463242f19b1a 0x4e44e88ae88623 0x158c06241398d86 0xc7e3378646818b) (w 0xce21b7c6a11415 0x162c290811f039a 0xdde097887a8673 0x1f221bdc9450185)) (q (w 0x4cc2894391881a 0xe8e20689188267 0x17b21dccba10c85 0x30a1f9c6590f82) (w 0x41c06142138426 0x3e607c80c2820f 0x116a17bc2f70185 0x31c5b986df0bee))) (q (q (w 0x13b435f86b109e6 0xd544e88ab0818f 0x89611280c28847 0x30a187c30f0185) (w 0xdb406143138626 0xde61bc80c286db 0x30a080c1010185 0xc5c0614315862a)) (q (w 0x42e17d810a862f 0x30a076c0ed0185 0x3f406140f581ea 0x42608480c281fb) (w 0x30a114c2290185 0xdcc06142f585ea 0x8ae11580c286e7 0x8ea11ac2350185))))) (q (q (q (q (w 0xc34061423b85f6 0x11164f980c2861b 0x30a22dcaa90185 0x2fac061445f8bea) (w 0x128e5fe80c2891b 0x30a25bcb970185 0xdd4061453d96f6 0x15364f680c286eb)) (q (w 0x30a183c3070185 0x30c406145719722 0x16c65d880c28b27 0x30a2e2cc170185) (w 0x24fc06145c99036 0x173e4eb80c28b97 0x30a2f6ca370185 0x321c06143ab8756))) (q (q (w 0x181666d80c28beb 0x30a323cd1d0185 0x6a40614487890e 0x193e53480c28353) (w 0x30a32bcd270185 0x1ddc06146599a3e 0x1a266a480c28cf3 0x30a13cc2790185)) (q (w 0xbec44c469191c6 0x1bf666180c28deb 0x30a382ca4f0185 0x354c061471d983e) (w 0x98e13180c28e8f 0x30a3a9c7530185 0x32f4061472f8e5e 0x43e17d810e8ed7)))) (q (q (q (w 0x30a3b9caf50185 0x23ec061477795fe 0x1e8e4d880c28f27 0x30a3d3cd250185) (w 0x2de406147b995ce 0xc2e18580c28f83 0x30a167c2cf0185 0xedc061447988f2)) (q (w 0xc0e18180c2876f 0x30a2c0c5810185 0x102406141818302 0xd761ae80c28813) (w 0x30a090c1210185 0xffc061448b8916 0xbfe17f80c287ff 0x30a338c6710185))) (q (q (w 0x1a9406142e985d2 0x10de17d84368d4b 0x11d2265c4cb0185 0x185c061447585f6) (w 0x1f2652f80c28c2f 0x30a1fec3fd0185 0xbec1cd43ed87da 0x40e08180c28737)) (q (w 0x30a17dc2fb070d 0x48c06143878852 0x10a639b80c28247 0x30a04ec09d0185) (w 0x358c061473796e6 0x1a6e34d80c28fd3 0x30a3c3c7870185 0x110c06147518ea2)))))) (q (q (q (q (q (w 0xb601680c28887 0x30a02dc05b0185 0xf8c061422f845e 0x1fae40080c287c7) (w 0x30a3bcc7790185 0x1f3406144bf897e 0x1ed63da80c28f9b 0x30a3f9cc4f0185)) (q (w 0x31c061426584ca 0x25745e989568187 0x20065ac8da0818f 0x200e2ef866f0c19) (w 0x15962b285750afd 0x19bc1aa85e30d9d 0x1b3e6a789628aeb 0x2046063800112c9))) (q (q (w 0x1a602e806914ed 0x5d2374c4ab0dd1 0x1aec4a345318a62 0x10f4022876b07da) (w 0x156a1f6c6170866 0x8c2219c4a10952 0x1cec55842318b16 0x1b1437d455b8aa2)) (q (w 0x11d42ff476b86c2 0x13ac27986bb01fe 0x235c33f898888eb 0x262240dcba10b36) (w 0x209626381ad0832 0x28bc412881b0afd 0x131c517481b898e 0x4c37c8014904b)))) (q (q (q (w 0x10dc08585190a26 0x209426386ad055e 0x2d5415784368027 0x345c2c184c70026) (w 0x1bf42658016886f 0xc4221bcd17086e 0x24ac12e89950a4a 0x21c445883a10662)) (q (w 0xf9c004867f1302 0x131c37e84eb0996 0x10dc2c1881b137a 0x2d5406481368a4b) (w 0x10dc29282fb0026 0xa5c28b42fb8b06 0x62c0d981370c32 0x114c2cd8536852f))) (q (q (w 0x4dc1ef851902da 0x4209bc2970d5a 0x4620a851913aa 0x26044ca86c303ad) (w 0x29741ce416d885a 0xc3c10b8981132a 0x5b421d8623085b 0xa041a28a250e22)) (q (w 0x10b20b6c3e702e2 0x1d340ff825d0792 0x188c340827d057a 0x3c40c788590f02) (w 0x5b429b857f0dd2 0x442878041008e 0x42c1f38137082a 0x1acc36882af09d6))))) (q (q (q (q (w 0x26f426382970d5a 0xbec412881b0c06 0x166c0098a968083 0x132c0648519002a) (w 0x5a009c825001a 0x42a09bcd170dfa 0x4c0208137055e 0x6cc00b4013898e)) (q (w 0xf7c09880108083 0x360c07780af09d6 0x209440d84c7027a 0x84c36889748023) (w 0x3cc02080110026 0x131c0088013020a 0x4626384ed104a 0x26044ca83b50621))) (q (q (w 0x357427783e71312 0x6b428c84190192 0x15ac29c84c7002a 0x4e00885690abe) (w 0x200c2f183f30d31 0x2a544e787e51626 0x18d440b881d103e 0x177c3128ae90d86)) (q (w 0x1e200ac6e50cde 0x352c01180690ede 0x251c1f284350c7a 0x265400a898107ee) (w 0x2426384f5131a 0x62c357898908fa 0x1d040d6859f0832 0x131c004857f0dd2)))) (q (q (q (w 0x15a42af856b0a72 0x442008c0130022 0x23bc4f8831100ee 0xa242508a950fca) (w 0x2ba44ed8817103a 0x1b9431286031032 0x6042d840138caa 0xc64390863f0db6)) (q (w 0x12fc4ae401592ba 0x31bc00f87648083 0x19544db8b4908ee 0xb9c1fe808e80d3) (w 0x15c40f781f706f2 0x1b41fd8317006a 0xc2047c2350756 0xb0418040318002))) (q (q (w 0x4160fc872e8193 0x252a085c6b30625 0x35ba088c6c506ce 0x224209bc5910742) (w 0x4c40a6416d8f26 0x1afc4a3414d80c2 0x14ba0d6c1010fba 0x5445fb804f1aee)) (q (w 0x23c4a387f50c36 0xc641fb8647176e 0x232c08081ad02c2 0x42c36e41ad923e) (w 0x36e06d8da08217 0x1ca40d9c96b027a 0x7fe4b589f50de6 0x259401c830b12c5))))))) (q (q (q (q (q (q (w 0x25ac0d9896117a6 0x25b448f832909a6 0x1c1c2c0403983fe 0x1acc1948213888a) (w 0x254453189f50d62 0x25ac0ff896d0072 0x7042ad4039923e 0xa5e531896a83ff)) (q (w 0xe215ec5490271 0x1b3a173c96b1b3a 0xb9c4b680390c62 0xbee4b58bd312ca) (w 0x4b4032820910dd 0x66c6288129112e 0x25ac17d86d717a6 0x2c6c3ff4209852e))) (q (q (w 0x3ac46188848617 0x53c02f80650886 0x55c1a3406582a6 0xf1c172834b108a) (w 0x2fc413a80530782 0x45403b81af0fea 0x1dfc1d0830b00ca 0xbec36b8209114a)) (q (w 0x6cc4b082e712da 0xa5c35986ad0072 0x154413f405392d6 0x194173896c80cb) (w 0x7944428845114a 0x14c0dc81ef03ee 0xe60d989610072 0x19bc25482d31719)))) (q (q (q (w 0x6cc4b080538c52 0x2f4c4b2803911e2 0x7dc5a3406592d6 0xe41d08065108a) (w 0x1960d989610b22 0x247c104c03916c1 0x19603288a503ca 0x152452180c312a1)) (q (w 0x6cc4b085390aa2 0xa3a061c96b0072 0xf5429e82b9050e 0x1c8402d8319005a) (w 0x19401c88cb0cf2 0x16e4b58209123e 0x12a45ba8abd0efd 0x2114337862905a6))) (q (q (w 0x2f4c4b28443005a 0xe447881b312c2 0x25ac104891f00ca 0xe1a016c05b12da) (w 0x259c15e896313a6 0x25845e989651266 0x25ac01680650366 0x2542016c05b12da)) (q (w 0xb6016806505e2 0x1b840aa86390b91 0x15d2032c6dd0d66 0x33dc34784a5059a) (w 0xefc2c385e30816 0x207c4e78b1306aa 0x24cc4b386fb102e 0x1b9406181b312c2))))) (q (q (q (q (w 0x18a4337805b12da 0x2f4c4b2803911e2 0x6b44b140c392d6 0x30c36286c312a2) (w 0xb41a682c30562 0x247c465805b12da 0xe455c402d8412 0x1c24335402d805a)) (q (w 0x16e07c81548073 0x251a061c1d10fa1 0xab401a41ad81f6 0x138a01ac2330bfe) (w 0xe418a42098a4e 0xd4104823507fe 0x10443b783e11a36 0x10d435d86bf0882))) (q (q (w 0xfdc5db80090c36 0x13c0808150806b 0x18bc26380350842 0x186c1fb8435087a) (w 0x149c2718bb70012 0xe631c8206806b 0x81e1fb80ff0dea 0x346a104c4690af9)) (q (w 0xd42ae8209040e 0x81e0048bb70992 0x89c119c46b0cd5 0x1aec1fb85bb143e) (w 0x18b44954227806a 0x81c07d80670652 0x89c5db80090c36 0x2e248800a840f)))) (q (q (q (w 0xe22113c53f04cd 0x287c21c846b0922 0x132435d83f70c7a 0xd45db80090c36) (w 0x1bd40cc800a84cf 0x1d72005c6bb0872 0xe242b9846b08ea 0x1c420ccc4c90d6e)) (q (w 0x32fc349428788ea 0xb4c14bc66f0b16 0x2624426889103a2 0xab601688fd12ee) (w 0xa1c15cc5390aee 0x8c2143c4c70d6e 0xb4c34a87f7047e 0x23f44bb8989109a))) (q (q (w 0x12b41438653005a 0x188c31c862f0332 0x131c1fb82070016 0xd42ae84a10c36) (w 0x99c5db84c90012 0x24ac0ec82968017 0x128415c82090f46 0x26244bb802d0a72)) (q (w 0x18bc47e884d05a6 0x12b424884390c46 0x40423480670712 0x1574133800b0c8e) (w 0x1324263861b006a 0x2edc1fb80090d7e 0x2a3c626857e8017 0x28c1fb81bd0ad2)))))) (q (q (q (q (q (w 0x10745db801700c2 0x12b462640358016 0x6663178d1080cf 0x10d42b9852d0411) (w 0x4c420a83a30a26 0x2d413a41bd80c2 0x13c02884b902a6 0x149c21c86d908d2)) (q (w 0x6f4030863d015a 0x10745db8017006a 0xfdc00581ad0146 0x22c43bf81fe815b) (w 0xbf44bb8891132a 0x2ebc24b8b0d0e5a 0x13c2b984b90c9a 0x6f425184270922))) (q (q (w 0x10745db8017006a 0x11a425083f7035a 0x10e2051c00b0146 0x18425180a30072) (w 0x2c20e8bb7002e 0x10f2051c0ad07ee 0x18405680a30072 0xfdc2518bb7002e)) (q (w 0x3462005c00b083a 0x174033403981e6 0x26cc4e78a2a80cf 0x2c31e83948147) (w 0x2c5f68c2c815b 0x3cc196861681e7 0x2b4562802501e7 0x2b6005887107ee)))) (q (q (q (w 0x1aec4a3802301e5 0x2c43883f7015a 0x2b600589748047 0x2c00487a70729) (w 0x2c438838f0046 0x162c64d4023815a 0x1daa056c9b3139e 0x1e9430640f38aae)) (q (w 0x324438b827b0d3e 0x109c23d8740835b 0x7665ea8030837b 0x9920bbc1770061) (w 0xd9438841ff8de2 0x15fa103c6e30d3e 0x15ac00583d9018a 0x82639181fb17b6))) (q (q (w 0x1db2000c0010365 0x104195803d0086 0x21c2000c0010412 0x972000c001042a) (w 0x1f0435c8ba306f6 0x171c3d8850f0a1a 0x21c20d9c3190e46 0x60008237173a)) (q (w 0x1ab435b85c70a21 0x3682104c70d0e26 0x11c425884131666 0x6cc1c0864e842b) (w 0x15bc2e98001065a 0x6ce3918bdb0962 0x26044c486c90109 0x1c6441489ab12ba))))) (q (q (q (q (w 0xc3c1e782170726 0x1bc12e80d5021e 0x44000813d0e46 0x287438c40d58086) (w 0x28044c083a118b2 0x291c06a843d0c46 0x1b8c378870102ea 0x194c06785af0d72)) (q (w 0x7d423886630b0a 0x160c1d7800917b6 0x6cc285850d042a 0x1c8c258856f0ba6) (w 0xcb432b40438086 0x36842b780010086 0x19a41cc83ce8087 0x3421a807904da))) (q (q (w 0x1a2c0fe825d0802 0x3364391818f0e12 0x4415f84ab081a 0x3560038450819f) (w 0x10ea087c32d0301 0x43c03c84350be6 0x33c00684cf0316 0x7f434580d504ba)) (q (w 0xafc20684ab0a32 0x409e87230086 0x10e1968318801b 0x1c8c20681e10412) (w 0x1c4a03cc00d0002 0x1e415f856f0086 0x360008723001a 0x1db4204832d0001)))) (q (q (q (w 0x3682006c00d0e46 0xc641d483f705fe 0xcb4006856b0e46 0x2cb443240018002) (w 0x10e18c87dc801b 0x8a418b407985ee 0x3561988864819f 0x1c3a087c8c90981)) (q (w 0x34a0bac70d1882 0x151a069cc6913a2 0x224a0c0c833180a 0x127a0c7c78b07ba) (w 0xb406a40a7814e 0x1104225857881ab 0x36016800c8367 0x247a0f0c36f19ad))) (q (q (w 0xc641c640d581aa 0x16c4115877683fb 0xb443286dd03fa 0x16d438b400d801a) (w 0x3439080d483fb 0x3560168340801b 0x318c38c400d801a 0x140c20a8c068413)) (q (w 0x172c2e7801107be 0x1a943b9800b06ba 0x85601684c7096e 0x5841b685310cb1) (w 0x1c14352848707be 0x9760808377096e 0x14b438e83190af9 0x7ec0228d4b180e)))))))) (q (q (q (q (q (q (q (w 0x4c44e981510282 0x1c1425b846f0202 0xf2452d897684cf 0x9b607e8155062e) (w 0x2f4c4b8866f016d 0xe844b786e512ee 0x33c44bb40b7807a 0x9b411480b7013a)) (q (w 0x2de07e8377114e 0x2da136c2770079 0xb403680fd011e 0x2dc2d98da0816f) (w 0x1d4c00b40b781fa 0xf243a9427783f6 0x202c4bb8a5b0fd6 0x2de01680b704ee))) (q (q (w 0x26dc5748ceb12dd 0x28141d083bb1052 0x1f344438557034e 0x2f4c678879112e2) (w 0x10ec2fb840084ef 0x144c00284930746 0xe8a13dc0610262 0xe8c6a342878802)) (q (w 0x105400281210802 0x9dc4bb412180c2 0x85401680b712a6 0x9de35e87dc842b) (w 0x1b02115c22b0079 0x2dc098821503f6 0x2bc46b40b7805a 0x3b417b8312842b)))) (q (q (q (w 0x8be1bc822e852f 0x1e215cc1e51b61 0x8d43f4407981da 0x4041338766846b) (w 0x7bc0d48690857f 0x1c9c0c780f902c2 0x23da0d4c5390b5e 0x144a173c0cf0f7a)) (q (w 0x5c53281210c3a 0x7dc17380fd028e 0x24131869b03ca 0x1582090c0790632) (w 0x21342c88ae91372 0x260404e81a91122 0x4843e681f71162 0x1a6c03b85b90f4e))) (q (q (w 0x242d7826308c2 0x33a2090c02d016e 0x262436985e10c5e 0xe8451c805314ca) (w 0x164434d81f7109a 0x1e453b88e11162 0xf405b8751046a 0x14e01689810242)) (q (w 0x7dc458827f1099 0x152434d81b903ca 0x51e15f895d013a 0x6a60d3875314ed) (w 0x2dc0168053028d 0x8c362895c80a7 0x26d441489b70df6 0x51e37281e51162))))) (q (q (q (q (w 0x6a212ec26704b9 0x5844488551028e 0x51e1a68319013a 0x14c0a380fd011d) (w 0x14e05b802d1302 0x23e1bb89b51161 0x154437d8817139e 0x3f41a681611122)) (q (w 0xda404c41478dca 0x213437d84a70742 0x1d844db87db0b7e 0x6e40fb8891022a) (w 0x5444188829105e 0x164404783ab08b6 0x257415c85491162 0x1b0c0a382bf091a))) (q (q (w 0x2dc016807d0dca 0x2ca047c0fd131a 0x25412c825b00fe 0x1efc3b0874b064e) (w 0x152c25485bf0fbe 0x7dc4488115109a 0x1a6c22d81510372 0x10c176898d00fa)) (q (w 0x164418c82bf12ba 0x123415c88b10742 0x3f4047809d0632 0xf405b802d0032) (w 0x238453285168033 0xc3a03fca770262 0xc5c076807f0d7e 0x94203fc02d0eee)))) (q (q (q (w 0x2ac2688a130da6 0x29942dc861d04f6 0x3b453b81311472 0x97447080b70b5e) (w 0x6411c827d005a 0x23e09080530bca 0x256095813114ed 0xb404a808f02a1)) (q (w 0x14c090801900fe 0x14e42a5816c811f 0xddc0d185148133 0x7940c440ab8e3a) (w 0x29dc26786590156 0x23c0d4806103de 0x25403f82390502 0x14c2f2802d0032))) (q (q (w 0x7940d4407f8242 0x205c4e789b51162 0xc6404e86e50df6 0x264364807f069a) (w 0xb400c825d12ba 0x2dc09080530bca 0x1fc0fb81a880ff 0x48401680530032)) (q (w 0x1d4c397852a8033 0x280c0a8405383ee 0x1fe60e86d10fba 0x144c268861d050d) (w 0x5c0988ceb14ca 0x1a6c0f283c90fd6 0x85436885af04ba 0x23e52d813d17a6)))))) (q (q (q (q (q (w 0x143430e873f0869 0xdc429b81bc8133 0x199c60d81710132 0x1fc35c86bf05ea) (w 0xdec11a87e9091a 0x4f45e98215183a 0xddc117800700a6 0x1ea425b857b01fa)) (q (w 0x1e52d87cd19e2 0x23c00383c90d35 0xb4090801914b6 0xec2003c0b70b5e) (w 0xec018401983ee 0x14e16c8db68077 0x79447087270a99 0xeac53b407f8632))) (q (q (w 0x257413185cb157a 0x1cd2047c1e50b5e 0x74404786c50a3a 0x22442a8834d000e) (w 0x23e18c899502c2 0x204c047807f1099 0x1fe2d788e106f2 0x1cf2047c12d0e05)) (q (w 0x2660f28d9f03ca 0x79404c848d02a9 0x2ae35c87dc8133 0x22c42a4851d104d) (w 0x12f401889771122 0x21340fb84288167 0x15445a487d70ac2 0x30ec4bb80070b1a)))) (q (q (q (w 0x260432a8263007a 0x64c0bc8792816f 0x29bc2f882ac8243 0x10440a884a905a6) (w 0x38c030827d109a 0xcfc61d81f70a72 0x2c17884ed1912 0x22c42c583a10916)) (q (w 0x98c651803d12ee 0x9dc38e84f50082 0xc5c02186bf00f2 0x10604e80070062) (w 0x222c0e08baf0d51 0x2f2a03ccbd31156 0x18a445480e3847e 0x298c01e8baf0e2a))) (q (q (w 0x1c2c5871d00f2 0x257400580b680f3 0x1e445888910166 0x1e618b8217000e) (w 0x25bc059ca170079 0x1fb41938809047e 0x20a441587bf136e 0xe844b882ed1062)) (q (w 0x1f7409285971342 0x25cc44388a717a6 0x1c03e807912ee 0x1cf2020c0410e3a) (w 0x1e63f581ef019e 0x7bc18b8c1b0241 0x2dc11a873c816f 0x1f743f582f500f2))))) (q (q (q (q (w 0x1f72020c04103de 0x13d44e9814f0b8a 0x26402081fb000e 0x23c1d580168083) (w 0x554012801680f3 0x154408b402593a6 0x23e37288b11122 0x31a04cc1fb1001)) (q (w 0x15843ea89cf170e 0x210c3c586e50b16 0x10c445840b79106 0x154425481d100fe) (w 0x22444268319013a 0x1c05b826305d6 0x1fe18c809d02c2 0x254c13182eb12ed))) (q (q (w 0x1944bb407f80fe 0x2c1440983d3148e 0x221c2ab8b39114e 0x5841a68007027a) (w 0x1b14004836d06f2 0xc6404e809900fe 0x7437d40658082 0x152400ec6c50dca)) (q (w 0xd34003807f00ca 0x10404c8319013a 0x15243bf8ad480cb 0x229a03fc6c509ea) (w 0x1b1403f888717fe 0x33e31480e280ff 0x19603281f70f11 0x254a071c0231301)))) (q (q (q (w 0xb7403f896f0016 0x5841a68bd312e2 0x229c1d08319013a 0x2640208977000e) (w 0xc2c2e5801680ff 0x13d41e4826313a6 0x1040328099000e 0x743c480b68133)) (q (w 0x5841a680990f16 0x1941e48319013a 0x76003807f0082 0xf240a7812900f1) (w 0x76020801d00ca 0x16a2020c98d0095 0x1e9c6d0404b8756 0x22c4030861f1302))) (q (q (w 0x3b400b813d015e 0x1db404e855701fa 0x40400384f51122 0x2af400e8a5501f2) (w 0x3f4076801703f6 0x7ec55e4065803a 0x7407e80ed002e 0x303460188a880f3)) (q (w 0x27d40398745007a 0x188c03c81970942 0x1da40a4872508ae 0x7ec3378065076e) (w 0x7408080f909ea 0x14743434065800e 0x33c45388a300e7 0x2746c8810101ae))))))) (q (q (q (q (q (q (w 0x5c0328007097e 0x1e600e80fd01da 0x25da03fca550039 0x1fc039c03100e6) (w 0x1c00e80d700f2 0x10203cc03d00ca 0x40400383af0056 0xac4c04041803a)) (q (w 0x4041d780410c4a 0x2bc03c8779003a 0x63c0094041827a 0x1b0c07c806512a6) (w 0x4f4057877912aa 0x4040208015013a 0xf2009c079003a 0x28640c2401580be))) (q (q (w 0x2f0c4c088290332 0x7ec55e88b10c3e 0x26242ab806100e6 0x12f43628a771122) (w 0x3f406b80070062 0x4c00e80ed01f2 0x10400980c68083 0x1da2020c01d0202)) (q (w 0x183c4bd89710c72 0x36444558bfb0c3e 0x3f4076880701ae 0x13d4408809d0aae) (w 0x255c07c888b000e 0x74080804117a6 0xac27140078026 0x7637281108027)))) (q (q (q (w 0x16e2020c4e3000d 0x17e368812f0856 0x1b446788a63169d 0x16a44f74061800e) (w 0x8f409b88b303ca 0x1dc358841d0736 0x1c0208a630c7e 0x2f4c4c5800b1306)) (q (w 0x18603085ad0f22 0x18439089f50081 0x1c1d7801280c3 0xae015803c8027) (w 0xeec1a68b051841 0x28fc130858b0b2e 0x4f412b81d70442 0xb433780610d8e))) (q (q (w 0x10741cd823d183a 0x1dc31f8a630d62 0x19600380130016 0x1bdc44485390ba9) (w 0x358441489b71562 0x1c363806512de 0x2c33780610dca 0xb453186b11b36)) (q (w 0x196009863f183a 0x26dc55882831111 0x19544b78d611052 0x366c60e802d00ca) (w 0x184003800b0c7e 0x106020866f0026 0x197424b80ff0b51 0x22ac0f280131092))))) (q (q (q (q (w 0x15442b0406597a6 0x1cc06d897080e7 0x273c3ed89a100ca 0xd9c63488171042) (w 0x25ec0308007027a 0x2f4c02080130016 0x1b9c29c833680cb 0x3ec2d489d31156)) (q (w 0x222c0f78141177a 0x2c4bd806100ca 0x1865e980410026 0x165c4b88b9d0059) (w 0x3072032cbd30b22 0x162c01684c700be 0x19445580db12e2 0x4c5e9813d00c2))) (q (q (w 0x15445a240138082 0x8ec029404186ce 0x1c42029c00704fa 0xf202fc70b0792) (w 0x8f409b406184e6 0x64029849d1426 0x16e4458800b1302 0x144c0a981fb12ee)) (q (w 0x4c40078bb514ca 0x14a44c484e30026 0x5a007c013000e 0x73456c4019877a) (w 0x2f4c4b240538aa2 0x74c0e4887480cb 0x32c0e5886680e7 0x12f41b08b8280f3)))) (q (q (q (w 0x254c3cf8961013a 0x26617c816a80ff 0x13fa04ec5a70835 0x2fcc01840af8c4a) (w 0x32e6058030816f 0xf8a067c6c50bb5 0x1f3c0184111841e 0x50600487c48243)) (q (w 0x19c20a3cbd3069d 0x19ec31a416b86b6 0x5c61eb82a082db 0x81a0bcc1c51801) (w 0x189440141858d2e 0x64e16f803c8313 0xf20cbc2e10079 0xb6401e4199844a))) (q (q (w 0x6a6172803c8347 0xf20dec63b0079 0x18f401e41c58c7e 0x75e31b803c8397) (w 0xf2103c2610079 0x9a401e420f85b6 0x1c6038803c842b 0xf203ac0750079)) (q (w 0x1ac01e407780ee 0x18e031803c80d7 0xf2110c2290079 0x92401e4225848e) (w 0x8be125803c8453 0xf2116c22d0079 0x9c401e406f80de 0x91e137803c846b)))))) (q (q (q (q (q (w 0x8e201ec2750079 0x1b0c034423984aa 0x92611585fc80d3 0x2472125c0770871) (w 0x2612128c9230016 0x249212ac98d17a6 0x95e5e9886b0026 0x96641787f108d9)) (q (w 0xfe060803f0179 0x25ac4ae80b71161 0x2f60358650816f 0x3a12dc015002d) (w 0x334400b400f802a 0x178416084950fa6 0x104c36983010c5e 0x4b609684c484bb))) (q (q (w 0x44a130c1bd1839 0x80a131c417045e 0x99e0a8814f00e2 0x283a134c1c50dbd) (w 0xb341658481067a 0x13540d289ad0bd6 0xa245748c6909b2 0x1b9438a86550bbe)) (q (w 0x188c0e2896f0d8a 0x1b7436f8ceb13ca 0x2f4c36889710cde 0x24dc0bf897712c2) (w 0x15620bfc13d12e6 0x1654443821f0596 0xc3c4b08107042e 0x14e41a6867f0fba)))) (q (q (q (w 0xa242c18ae918d2 0x25cc46789370e2a 0x195434e82ed0cde 0xf454a8bba834b) (w 0x87c04282c90fc2 0xc3c00b821700c6 0x1a9c34e82ed0f92 0xc8416e426f8c4a)) (q (w 0x173c137834d147e 0x19bc0e286df0d62 0xcd20d2c1a50caa 0x18e45d783ed0d5e) (w 0x6944b7826f87ee 0x9ba0d2c6f3119e 0x1c52138c8cf0de6 0x307430281c50b06))) (q (q (w 0x13e43d542738da2 0x1b941aa810f1052 0x1aaa13ac5df0d86 0x9d427b84fb0daa) (w 0x1b0c2ef827312c2 0x9c437288cf12de 0x279420441a5834a 0x5fc4a981a512f2)) (q (w 0x25da0bfc9771242 0xcb40bf897117a6 0x69600a8a0682ff 0x3a138c077140d) (w 0x25da007c005098e 0x24840bf88670026 0xc5a139c32902ff 0x1e7a13ac0fd0442))))) (q (q (q (q (w 0x1b4437087290426 0x9a40e286b10d66 0x25dc0bf83af065e 0xcc40bf421384e6) (w 0x1ca4370417f90ce 0x5fe109817e84e7 0x221a109c0130645 0x5fc06b80f900fe)) (q (w 0x9ee035815480ff 0x94e136825300c1 0x58c0b280a5002d 0x94a052c1b1036a) (w 0x13d400285e70066 0xce0e2807717a6 0x1dc66582130e8d 0x1e7c3944163838a))) (q (q (w 0x14421c816307ee 0x4c5e9806104a6 0x58e0e286e100ee 0x4c49083290455) (w 0x59627a803302c6 0x54414e823b00fd 0x1084028804f007a 0x24845e98ccb0c82)) (q (w 0x58c0e280770026 0x229c361834880ff 0x14e43838d4d12f2 0x16042228151069a) (w 0x1ac435983290202 0x5944b7807f0dbe 0x1b8403b80131242 0xce27a8033038a)))) (q (q (q (w 0x25dc01980130f85 0x1fe10b80608067 0x219a0b1c7e704d5 0x24720b2c0330662) (w 0x168c2bf41b18002 0x157c37441b58422 0x5a108c5d90bae 0x9b2109c01500d6)) (q (w 0x2582135c2a30552 0x27c2bf40338066 0x22e01f80bf0116 0x27e25a84af0afd) (w 0x151a13fc1ef1581 0x8f4123428185aa 0x105428d4283842e 0xc3c18b86bf0206))) (q (q (w 0x16e0f8805a850f 0x28644db8b11019d 0x1dc02d40cf8a92 0x79c02589ea8513) (w 0x18402882528097 0x6a403a826c8543 0xf4c0d186848547 0x73423241f583ea)) (q (w 0xce0198866855b 0x75c12583fb0031 0x66308822f0826 0x4a60aa81290425) (w 0x30215cc2f5061d 0x2260ee8089032e 0x65e0b08103070d 0x776491800710d1))))))))) (q (q (q (q (q (q (q (q (w 0x9b215fc23b048d 0x8b603781cb045a 0x2cf2160c0ff002d 0x2272169c4c70202) (w 0x1ce039887f0382 0x38e4c4862501c5 0x5a16cc5a50afd 0x5a0a6c14d0c92)) (q (w 0x2ef40d382db835e 0x152449641a780ee 0x7f216fc91d1242 0x1b4417e41fd8cde) (w 0x1b44195826885c3 0xb9e541886285cb 0xa3a175c1c50dc1 0x25d2050c0a10132))) (q (q (w 0x22405042e585ca 0x308c0d48c5d0866 0x77c25084a9109a 0x19dc2aa40898012) (w 0xabc007848e8143 0xabe4ae84c709da 0x69a176c06b0129 0xabc2a5889103de)) (q (w 0xca449582e50a72 0x84a157c32b12ee 0xb940aa814f0256 0x3c05e848e85e3) (w 0x25400a815285ef 0x155c44880f71ad2 0x7ec17882f712ba 0xb941578237132a)))) (q (q (q (w 0xe9a172c3291256 0x25c17242f18012 0x1b4413442af855e 0xabe19582af05cb) (w 0xa2a17bc099002d 0x18542bf428b841a 0xa3e004828e85f3 0x25fa17dc0091025)) (q (w 0x2416142fd8012 0xbfe004837e8587 0x2822180c00906e9 0x2451443138012) (w 0xc8e0048814862b 0x1d0219ec0090891 0x24058433f8012 0xd06004841e8163))) (q (q (w 0x862174c00905d1 0x2430d42198012 0xd1e00483a4868b 0x9a1a4c0090bd9) (w 0x2453240278012 0x29600480a4869f 0x9ba0fac00903e9 0x104c1dc40098012)) (q (w 0xd6e4e78d5e84df 0x3c5da841d002d 0x3e03b895d098e 0x92c1f383a114d5) (w 0xd6c4c4841303ae 0x1f5c3ea8a19139e 0x3c36682af0b7e 0x1dc2dc88b10b22))))) (q (q (q (q (w 0xa404a424b92ea 0x6a424b80c102aa 0x1284254884d03ee 0x3c072824b00ee) (w 0x1dc2dc88b10382 0x25d449589771122 0x363c458400f8656 0x3a014c5830b22)) (q (w 0x6a4123400f8652 0xc9c040823d109a 0x55408a80e5005e 0x2f403587ff12ba) (w 0x3842c185990282 0x263417783a11342 0xbc445881fb1292 0x273c411875f0f7e))) (q (q (w 0xabc37286fb102e 0x8dc4ca86c706ce 0xe84458402f92ea 0x273c2dc83bb0103) (w 0x74195881700ee 0xba070c92b12ea 0x26540708989012e 0x25744ba892b046e)) (q (w 0x224400783290022 0xbe17d83d0801f 0x54c0a780eb0425 0x254109827e81c3) (w 0x3c0f780e10256 0xca4195892b12ea 0x77c0c9802e801f 0x27419e402f85fa)))) (q (q (q (w 0x506194825681d7 0x3e19582e5001d 0x84e41f82d10a8d 0x7d6017834703e9) (w 0x96435087cb132d 0x8de2c58405021e 0x92e20285950611 0xabe22e84591359)) (q (w 0x1b942028595021d 0xabe23182ae85a3 0x96408787cb16b9 0xbc62ca840504b3) (w 0x8a411782f7051d 0x55407f8dce85ef 0x136a07fc1e513de 0x130c0cf8a5902b6))) (q (q (w 0x2a41f982410ec2 0x20c425287e10fee 0xa64056866f1ade 0x38c2ef8cef063e) (w 0xc44c689491312 0x4ea14cc3a10716 0x7dc24b8501035e 0xfac2e0884d0942)) (q (w 0xa640eb8aa50faa 0x25ac2c580231302 0x1dc07f88b10742 0x65218fc9950eda) (w 0x224407d81ef0706 0x67c05781571716 0x1d843f6866507e6 0x20ac12087e10fee)))))) (q (q (q (q (q (w 0x19bc6b785ef1062 0x262407185df19de 0x55e1d0898d1292 0x1c6c11e84550a11) (w 0x26cc4e78327134a 0xf1418941958f0a 0x2722189c3cb0346 0x8bc00b805f01de)) (q (w 0x51c01e823b0552 0x158429c8d830626 0x7bc0fb8891109a 0x1dc3b68023027a) (w 0x25d449589950b16 0x17e0eb800f12d6 0x35c117807f0609 0x6bc0aa830b14ee))) (q (q (w 0x6543bd87d500be 0x8c4c086cb03ae 0xe84177896b0b16 0x1db403b80ff1162) (w 0x25d4495800f132a 0x12ec5a5889080ff 0x265414c80a90382 0x5ba054c9890cde)) (q (w 0x13e42db81c7088e 0x2c4c26080a902ae 0x20ac41682410fda 0x177c677866f1ade) (w 0xe8403f898901c6 0x8c4c086cb131a 0x3fc458896b0b16 0x3c4ca876d00ee)))) (q (q (q (w 0x1fe19589751256 0xbf401781a305fd 0x38e0c9828e8153 0x154402084a90e75) (w 0x7bc0fb8891109a 0x21320a3c9750372 0x158403d84a10172 0x1d7c3ed88a10b7e)) (q (w 0x70402088231042 0x4ec44880470aa2 0x54c0d780d701f6 0x19542c6814702aa) (w 0x8c07f89811162 0x1ee007896b12ea 0x195415181cb1301 0x20840618041109a))) (q (q (w 0x126454087d7042e 0x1b1c0728aeb019e 0x3c4b5851d097a 0x1dc03d895d0a92) (w 0x1c9c054404192ea 0x224437985af0173 0x30e495807f0082 0x33e4ae851d016d)) (q (w 0x1dc03d80c312d6 0x25d403f892b001e 0x30e07f895c80ff 0x34fa03fc32b00fd) (w 0x368c53b40fb801e 0x3fc6c8806d1b9e 0x30c32d406d83ca 0x1dc007896b0062))))) (q (q (q (q (w 0xa4c0a540c392ea 0x2574448851d03de 0x3c4b5807b0082 0x30c4ba8077022a) (w 0x106195807f1256 0x24aa03dc2fb0149 0x26543b6897500da 0xcac054406d801e)) (q (w 0x1bcc49585af0e4e 0x10403683671122 0x17c0ca87d480db 0xe8418f815703ae) (w 0x1b445880fb05de 0x1db401189810d96 0x30c007896b132a 0x10ea02fc92b12ea))) (q (q (w 0x13c1318ccf092a 0x54c0d781d70276 0x71c18f805f02ae 0x22c407d85af109a) (w 0x2604365896b00da 0x3c4ca876d0046 0x24ac4ba80c300ee 0xe6402682be809f)) (q (w 0xc2c0d783cd0276 0x13c0fb81a9092e 0x1041a6892b00ee 0x1db4011897500da) (w 0x13e195800f132a 0x25ac03b8285019d 0x3c195892b03de 0x13c1b3889100da)))) (q (q (q (w 0x10619489750082 0x2622027c0ef0581 0x13c0aa405f83ae 0x13c0a7406d961a) (w 0x7ec0cd8dcf034a 0x1fe4958977017a 0xd44c0880d1785 0x3c4b5807f1162)) (q (w 0x44ca836712ea 0xd602089771256 0x18040af82330879 0x17a44c081cb045a) (w 0x13946e7821707ce 0x1eec03b8271060a 0x205c40e8743100a 0x2ce400e88b11046))) (q (q (w 0x1b1c4ba82ef0dca 0x3c4b584bd06ce 0x44ca855701ca 0x257402089771256) (w 0x25da00ec891006a 0x1ac13f4035804e 0x24ac0fd80e11b9e 0x74020897712ea)) (q (w 0x10ec67c803c80ff 0x26240eb8113014b 0x1f1c19385090c12 0x20a441587bf0a86) (w 0x2f0c1d085971062 0x44ca82ef0dca 0x14d44588125097a 0x1dc0aa8d6917e2))))))) (q (q (q (q (q (q (w 0xd403f896b12ba 0x24ac0fd800f003a 0xca44ba804112ee 0x760208977012e) (w 0xd64ca80011255 0x1b2020c32d0065 0x3c06a406d80e2 0x2f60a0801c80ff)) (q (w 0x2b4118832519dd 0x93c15040c3939e 0x1284276843b01ae 0x1f542de85c10a72) (w 0x1b2c31280c30ef6 0x21743fc807704a2 0x1b7c37086b10e42 0xbbc0188bd3001e))) (q (q (w 0x2f4194801d038a 0x21b40098926819f 0x8141208d6e81ab 0x13c42de8c3d044e) (w 0x189417880c30faa 0x1b84390885d04a2 0xd641a9836301aa 0x2f419581c5019e)) (q (w 0x30e018801d00fa 0xcac00981c504e5 0x742c580c310e6 0x8c418d85ee8187) (w 0xdf413640cf8c4a 0xc1410b80e58542 0xbbc067877b0fee 0x33e31286cb0cde)))) (q (q (q (w 0x20ac21d87ed0c15 0x22741018c49095a 0x5540a885730f1e 0x3302077c41d09da) (w 0xa3401e8c250592 0x141411e822709ce 0x273c118820d015e 0x3ee2ef8625152a)) (q (w 0xf9c01e80510871 0x85c11d8c83053a 0x3ec3f087f701ca 0x13c067835306c6) (w 0x18942ef80ef01ae 0x1dc128841d0d96 0x1c8442e87f90016 0x1b7c370866f0d62))) (q (q (w 0x1fc03e800f01aa 0xca400e81c517a6 0x21cc0098272809f 0x2f419581c5009e) (w 0x162c19680c30062 0x20fa027c07f003a 0x21743fc807300da 0x24b2028c1b90e42)) (q (w 0x1b82036c8730026 0x1b419581c500a2 0x13c0e681d303a2 0x248a027c01d001e) (w 0x1f8a028c8690026 0x1ce2a883670d8e 0x2f612b858b0845 0x4c48e407380e6))))) (q (q (q (q (w 0x1cc00e40c390c6 0x1ce03f804f0652 0x1cc0e681d30179 0x13e027807f003a) (w 0x2144009832910fd 0x104027832d003a 0xb44324041801e 0x273c06683ba809f)) (q (w 0x34c45540738cde 0x2f639282ea80ff 0x7405e89e101b5 0x25b2020c041012e) (w 0xcb4036400d801a 0x15fa036c2eb0e42 0x2d2a033c38500ce 0xcb442e82690d62))) (q (q (w 0x74020806d125a 0x33619680c280db 0x74006803100da 0x15fa036c32b001e) (w 0x1aec19a40cf895a 0x34e1fb843d09d6 0x382036c32900d9 0xbaa072c1db0252)) (q (w 0x18c00b40ef8e3e 0x10442b240fb80de 0x3ec06984390bce 0x7145e983f70072) (w 0x13c2c580328073 0x142069c32d001e 0xcb406a8257023a 0x10403686f30072)))) (q (q (q (w 0xca4069800f003a 0x4c42940398656 0x2f44f04013913a 0xe404b801d0072) (w 0x14406d803880a3 0x10141844039803a 0x12f42a98a0f1ab6 0x2ba40db40518dca)) (q (w 0x12942038a19136e 0x39c12f83091052 0x162c1258d6101ba 0x12f4372866f0d0e) (w 0x35412b85490a3a 0x3c02780390186 0xcc00e806d00fa 0x34e194800f065a))) (q (q (w 0xe601c80cd0039 0x1e3a066c72503e9 0x217407080e501ee 0x33667f8013019a) (w 0xc9c284860716e9 0xf43df87c70592 0x12845f888311056 0x19bc2cb8bc30742)) (q (w 0x6bc177843b002e 0x2ef403b81150a6a 0x21740668d0d01c2 0x247c49284bd065a) (w 0x2f4c00781c5017a 0x1b4020817b003a 0x34a007c03901a6 0x3e194800f012e)))))) (q (q (q (q (q (w 0x257a00ec52102fd 0x68c07140398362 0xe601c89528083 0x2e84036c6e91949) (w 0x12cc06740cd83ae 0x84437681b4819f 0x5c02e808a81a7 0x1760678315010e)) (q (w 0x862043c5a705b1 0x4cc00b408b8c86 0xfe419f85a7013a 0x29b427785630ae6) (w 0x104c045409d898e 0x22e2d081d71742 0x32412e84cf0315 0x75c03640c98da6))) (q (q (w 0xbe2036cba100ee 0x27206dc12f0722 0x68c147409d9a12 0x38663888b081bb) (w 0x8ac0de8d0f175d 0x41c740e3801e 0x38e07180228003 0x39600588730666)) (q (w 0x39418c872108bd 0x2c570800f0046 0x1ddc590400b81c6 0x2a072c00f0632) (w 0x17ea005c0e30666 0x3c3d940e3860e 0x164c075856481cf 0x3ae00784c70fe6)))) (q (q (q (w 0x3de007856d0fe5 0x8c00586f30011 0x1ac1294009801e 0x2d439f400b802e) (w 0xc0415c828e8047 0x9b4030853d044a 0xc0200ac00f002a 0x1ac13a80610452)) (q (w 0xa5c00a80170016 0x119c0114015801e 0x1841508cfb0876 0x1dc34d800b04da) (w 0x8ac14b80190396 0x21c42d7804f001e 0x19ca00cc3af17f2 0x4bc07c81db0b26))) (q (q (w 0x1c4954023801e 0x3c00c806b90e2 0x5dc0e98c368033 0x152428e858b072e) (w 0x9ac07140b58062 0x3c115826d053e 0x2405a895c81c7 0x66007806b0032)) (q (w 0x372035c00f03fd 0x18c17a826d01c6 0x8ac0b08197061e 0x172071c00f0396) (w 0x77c2c9816700d6 0xc1c580405d801e 0x265207fc00f062e 0x194c1a68319168a))))) (q (q (q (q (w 0xf9c1248601060e 0x1f5c50c89b709be 0xa8c2a5884d1262 0x257449c80e31122) (w 0x3c0e5822b0012 0x782089c019071e 0x2fb4089411d856e 0x13a00cc019027a)) (q (w 0xdcc15c4113816a 0xd3407f4133801e 0x8ac0de80fe8277 0x1bfc3bb40ff801e) (w 0x1b7c357832f0456 0x1e1c00786390dc2 0x50600780090186 0xebc2d787290e89))) (q (q (w 0x50437980090186 0x98402741418032 0x640a0832f0062 0x1ca41708112828f) (w 0x51c37983af0b5e 0x5a2089c0190282 0x1f1c203803b043a 0x20ac1848a1907de)) (q (w 0x162c34386c51052 0x12f428e86e51a82 0x1794675804f0062 0x640a0811304ae) (w 0x32089c3310077 0x63c19c41418062 0x33ac07189511106 0x20640de822b01ca)))) (q (q (q (w 0xccc0078bd30012 0x14a072c009123a 0xd3444288450952 0x247c07f80e30546) (w 0x8ac291813f0dca 0x5042a486c5037a 0x222a029c00f19d6 0x2afc1a681611702)) (q (w 0x1b9402980ff124a 0x2467581410a92 0x44c072852317a6 0xccc00780190076) (w 0x3c18740198076 0x14e00787dc8077 0x41a072c00f062d 0x3c0764107801e))) (q (q (w 0x3d600780f481db 0x42207ec00f01f9 0x3c1114109801e 0x51e00782f48227) (w 0xc620a5c00f0619 0x3c2224157801e 0x59e0078a5482bf 0x12da0b4c00f0585)) (q (w 0x3c180416f801e 0x5ee007830682ef 0x16c20c5c00f0b25 0x3c2e7418f801e) (w 0x65e00783aa832b 0x17d20d2c00f06f5 0x3c24341af801e 0x6d600782788363)))))))) (q (q (q (q (q (q (w 0x1c120dbc00f0df9 0x3c38e41c1801e 0x7460078752838f 0x1ee20edc00f0eed) (w 0x3c1b541e1801e 0x7be00782ce83cb 0xba20fac00f0605 0x3c23c41f7801e)) (q (w 0x7fe007858083f7 0x1d6a102c00f0995 0x3c3e4420d801e 0x86600787368423) (w 0x1a6a10ec00f0f0d 0x3c0884223801e 0x89e00787f28223 0x48a116c00f0d11))) (q (q (w 0x3c1324123801e 0x8ce00787b48463 0x3e211dc00f0691 0x3c08040f9801e) (w 0x58600781608203 0x1a2081c00f0205 0x3c0824069801e 0x42e007810a820b)) (q (w 0x1a115c00f0455 0x3c3f54007801e 0x10e00780428493 0x2aa125c00f04ed) (w 0x3c11040ab801e 0x66600781988443 0x9d2127c00f052d 0x3c1444251801e)))) (q (q (q (w 0x16e007805a84bb 0x12a12fc00f050d 0x3c0ee404b801e 0x3e00782d283bb) (w 0x93c0e58a750015 0x18c21d400b8456 0x76c1558758849f 0x5c076814e84cb)) (q (w 0x4b655e8197025a 0x25da0cbc16100a5 0x9ca135c01919d6 0xd3407f41bd837a) (w 0x38c44385570196 0x5fc4a98977037a 0x16b4372803312c2 0x2413580190f3e))) (q (q (w 0x6413580330666 0xd340bd85fa8033 0x33ac43840ff8ca6 0x6406480190016) (w 0x600089948017 0x67428984250eb1 0x94c03780fb18e2 0xe842c188b11a2e)) (q (w 0x72c00083bb06aa 0x98400589890456 0x3fc37b406f8032 0x1bc41489b70df6) (w 0x24ac07188910aae 0x437286c50662 0x8ac00481cb12ba 0x324005801904c2))))) (q (q (q (q (w 0x1e444ca40018032 0xb3416587708017 0x24745ce895c80df 0x24945ce89888193) (w 0x6404b800081ff 0x76c38f82aa8003 0x2cc37086af0eb2 0x8ac004895d0396)) (q (w 0x22c403b804a833b 0x1abc132404b90e2 0x2ce0e5822b0166 0x6f62d681410ed9) (w 0x2242032c06512d5 0x1c12e892b03b2 0x25ac0ce88710096 0x4ec0654253812e))) (q (q (w 0x38c37288910aae 0x24ac0de851f0396 0x25ac1298331033a 0x32e04b822b0012) (w 0x6740de86f30165 0x6400480970196 0xcbc06140018002 0x16c176814e8013)) (q (w 0x2d6a00cc0f903e2 0x273c0d6405b839e 0x318400b40b3952a 0x1acc0da40c3836e) (w 0x404007812f01b6 0x6dc075400f8002 0x3d404380c28197 0x5a043c09d1a12)))) (q (q (q (w 0x71a04ec0f50212 0x30e0a78aef031a 0x6c400b818d04f5 0x159406181310256) (w 0x5bc0e08101098e 0x99c0db80948187 0x21c408080c3001e 0x25ac4ae8331065e)) (q (w 0x3e40a6400f9256 0x2244458812f0316 0x30e0dc81d30392 0xe0426881b30e1d) (w 0x9240c78095069e 0x872071c00104a2 0xb540f7834d073e 0x1644426822104a2))) (q (q (w 0x54445881ed012a 0x30c03b8023034e 0x25dc43880f9072e 0x35bc4c4402397f2) (w 0x5412381d7047a 0x30e00080771302 0x52c110809504cd 0x38c0bb820f0186)) (q (w 0x66c19b8203043a 0x21c4111872b1302 0x19bc02f40c38002 0x12a41a78b8d1996) (w 0x213407680fd05aa 0x22c409781e302a2 0x1dc4bb83970186 0x17e00088710446)))))) (q (q (q (q (q (w 0x21343fb866f0501 0x104c0f18a951312 0x164401488b118b2 0x88c4bb898100be) (w 0x22c202fc00110e2 0xa423380c301b6 0x18944c486d30826 0x134c03b805f0c46)) (q (w 0x2fe443883971302 0x25dc01188910a96 0x24ac1988001001e 0xbec1e6400f92d6) (w 0x61a011c16103be 0x15ca014c00102ae 0x66401484e911f2 0x144c1c081c703b6))) (q (q (w 0x8441a780fb180e 0xb1a02fc1b702ae 0x16ac147849b0346 0xa437786f11a26) (w 0x64c0cc82468187 0x68c10083cc81b7 0xd2c274828f00ce 0x32a41b88d13038e)) (q (w 0x36c1a784c7000e 0x6dc00b805f009a 0x8442b1817301f6 0xa3a033c08702ae) (w 0x3940a38215058e 0x10ec21a88cd0086 0x15cc03384930936 0x11c1a780870186)))) (q (q (q (w 0x5c02f804d01b6 0x55c10880fb036e 0x88407240678002 0x30a071c0170187) (w 0x97a061c0170212 0x40c07140eb83b6 0x3b6083819681c7 0xf2061c2110185)) (q (w 0x38c11780db01ba 0x55c0c5806b01f6 0x88417b406b83ae 0x376136803d0332) (w 0x26402181a50219 0x2660ab8007028e 0x184a06ec1d701b9 0x32c0d788b10a72))) (q (q (w 0x382065c0011302 0x26244e78c8d136a 0x15441ed8139102e 0x26344a480cb1122) (w 0x6dc4ca86e51302 0x3c00388711272 0x32e000896b12ee 0x14e42a481af12b9)) (q (w 0x70c2c883a1186e 0x512070c00710e2 0x2a4458405780ae 0x1f6c49840a981c2) (w 0x8ec1ed884d1042 0x2a4448808f0aa2 0x1c43889810e4e 0x44bb89950dca))))) (q (q (q (q (w 0x21c44b580cb0666 0x1f52047c00f000e 0x75c2df8989089e 0xf0429c803d0866) (w 0x55c0ba87110786 0x1982054c0010726 0x213414689890952 0x2ec158824d0c46)) (q (w 0x124c0ae815b007a 0x82402083ad08fa 0x1b8c37881271a26 0x24405486ad0d6a) (w 0x1341c983990cd2 0x19c0238063022a 0x26044a480c300be 0x73468481b702ae))) (q (q (w 0x22c42c881fb1122 0x1c4388939010e 0x25ac199800112ee 0x3c047800710e2) (w 0x6a40f9803e8123 0x17e41f584a1109a 0x91201fc00710e2 0x6842998cef0566)) (q (w 0x1efc3b089cf064e 0xe8401f87df0faa 0x21c44c689490232 0x220201fc037000e) (w 0x26243ec86250cde 0x22c4044806b0b82 0x1c44329820b007e 0x7ec4ae89810a72)))) (q (q (w 0x1a8c0ab81f501c6 0x14ca01fc0010dc6 0x10421f80230102 0x13740a3819907d2) (w 0x28644e7804301ca 0x1f5c3ea80d701b2 0x252401f85bd19ae 0x1b240038871131a)) (w 0xdc0fd898112ba 0x1a840ab81f501c6 0x1fc0010dd6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,1842008532686258180),(3,1581209),(4,1121512861085278232),(5,16912449632),(6,136903559970902),(7,136354475802710),(8,15101255893),(9,1121483172929060888),(10,9445872503999371092008),(11,9798992004),(12,9150598488684133294120),(13,1459212463857246217),(14,123151275712537),(16,124521868339641412000743429),(17,869291496649777309),(18,743181909715222674),(19,123709353599129),(20,9335178522163846586540),(21,136903425261608),(22,14362550358),(23,9445602263832137539624),(24,8322211925),(25,123159664394264),(26,136354542354496),(28,954831297166606400),(29,12617924772),(30,1044931881714384936),(31,344406965753055014512145174491762673385504),(32,106115355779112),(37,1117016405330608152),(39,14362001432),(40,170158797820731854490010561390054348275756),(41,12617924756),(43,693273019548548698589418889223),(45,11806208975238779346961),(46,9335020881330461450385),(47,76472491149955874176548904),(48,1044926384022028328),(49,9195020328),(50,14362132566),(51,5132004291849094503723967400083496),(52,69288544843963920460381194407448477725),(53,76473081454767382541344808),(54,1040455223410368552),(55,1819512527466668073),(56,84122371432488),(57,124826203029659881677971526),(58,9731907624),(59,10268778536),(60,1008892088639037473),(61,549703714459905872631067492484),(62,67),(63,569500175253295145426553937980),(65,4612172464368661545008),(66,13134604257418516668452),(67,139102651064479),(68,626472620400377897218600476712),(69,1040455223410417704),(70,9076843046387410387110),(71,138555109933142),(72,136354474958934),(74,1117010915356762244),(75,1843241),(76,9335007370533458403484),(78,14295408774),(79,123709689569425),(80,309518561423967999809823391788),(81,15237506052526053187606),(82,8818588611209507962920),(83,71939277558301698171461791),(84,189339914821992799014199850973128198622146163531644960),(85,16845865108),(86,15237474528977929035798),(87,1612345298226176079),(88,7121298999747663880337),(89,68623626609927407822632903959007051820),(90,53332153114689),(91,1117010369560428632),(92,76171477229694628018757672),(94,136904298733608),(97,117110605922344),(98,1153060608130375893),(99,14227914836),(100,1013428127886114880),(102,1040455223410229288),(103,14631444625),(104,2251609936497299083896645445173292),(105,1153045213960470687),(106,136896378830872),(109,869289846979493928),(110,76473081355678844890185768),(111,309521886043736398337828691993),(113,846763051407425576),(114,12617810068),(115,117110941712541),(116,12618099920905955893270),(117,8191322746012025741469),(118,117110941827229),(119,139104932864040),(120,8560302679977849061511),(121,14020088513048594620445),(123,123709354033309),(125,9799016488),(126,10268876933),(127,1035951623782580288),(128,14295441557),(129,10537312390),(130,123705326968965),(131,14295474325),(133,140754199806100),(135,549495786166796358),(136,990909027084042374),(137,1315075283132653572),(139,4501442453732426244125),(142,272376128562311580642623881236),(144,55531847475285),(145,123709756711065),(147,1139548711078764750),(148,5903674260050582601768),(150,10738720921),(153,12550701213),(155,463926293466234911),(156,309517050156049052476931489858),(159,4612149942521160179737),(160,136903559970901),(161,19275773565373370295657770284702965782),(164,138555177050236),(171,16980123837),(175,120960574963865),(176,12953559197),(177,196271214993468),(178,123151745474625),(179,136349710721108),(180,12953559214),(181,6567730009708702474301),(182,549496336056885295),(184,32039855012066195602448405),(187,16980091054),(188,1441187618913247249),(189,15235252388),(191,15033172057),(192,911169813408342984602870423576),(194,881489780646695517812570234948),(196,13209336986886189269070),(197,118208171581587),(199,1153060609405518012),(200,29319808829440770737152022),(202,14295908485),(204,11611185192),(209,106114751782952),(212,106114751537192),(221,4612140929820588744729),(226,16712015912),(227,16577429652),(232,118208238657683),(235,15638257704),(236,391859901187743773),(237,16577429668),(238,125351036977176),(240,12617752723),(242,32038895677780574146494492),(250,16979828883),(251,140752589430943),(253,16980287645),(254,4501491999926404120638),(255,117110606282905),(258,14765695123),(259,97317987590184),(260,36875705765372818387845142),(262,7859258815443045720157),(265,911181902666539130894617673769),(266,128104984256552),(268,14161313940),(269,33249039131139350811099168),(270,16912449560),(271,35062907538965853551067172),(272,11074052136),(273,14429716633),(274,96218475716648),(275,120960574963869),(276,127005338427432),(278,1139534415213011097),(279,127004801294376),(280,1126006022265364637),(281,87421443276945),(282,1044931881714614312),(283,31435871794176437294653519),(284,1026915284114505769),(285,140750441668753),(292,12617719955),(293,15235252372),(295,1044949476047904808),(296,103364361756712),(298,876646),(299,136896043286552),(300,31435871794174788027211846),(301,689131016531509288),(302,123705595469864),(305,1071984270166253608),(308,16712122408),(311,1044962122244219013),(317,720660062952005672),(320,13577299091390355480593),(321,792708303892570149),(325,59485184138906111196473278014228480044),(333,8560316187473632854087),(342,12986944725439058518041),(343,35062907520950355328999501),(346,8818557098109563429024),(349,139104932864215),(350,309517050156049052476528828482),(354,16040706239),(360,563006585048850511),(363,123615026459538941398024208),(365,720660062146707588),(366,563006585048645692),(367,9298167936027263213632),(369,9076843046387410649286),(370,16711868456),(371,9298113859840010592280),(373,17181909032),(377,49872470199183893624299568),(381,106115691282591),(392,1603350193733673028),(401,1139534415078260870),(411,563005485067501599),(412,4058720595963329880089),(416,1040453574142902404),(417,7933050298088102748294),(418,116008745582729),(423,118210855846020),(424,14020088509751603241019),(426,210015110357086),(431,14020088513050674995245),(448,138003139313814),(455,16644571161),(460,12819210398),(462,13134644787616005259300),(477,210015110357054),(501,1585320401054195729),(505,911231467592125662563314450477),(506,9298194926832661831741),(535,463926293265129510),(537,74959894790674969426403409),(543,15053020595190753755202),(547,522478036491845691),(550,106390084249006641569308697),(569,56494340006368608151984496294695583748),(575,139104932864213),(577,13208337187768711651407),(578,2535603292888878138225495933952025),(580,1044949475913834641),(608,196819494412358),(614,1010273924621897149609019056194),(623,12544222866020157857817),(643,240188780772721991279255486486),(649,122060220711062),(669,125354526933057),(672,1044962121035686024),(691,108202919607636519708975187),(703,14631420108),(708,7711234475950516715568),(726,138552828133500),(750,1117016417612955807),(753,25636487227),(759,15237474531177019400254),(764,12986944725439259861017),(783,563005484933242911),(792,9445602248436692607077),(793,1044949473967538311),(802,9113547359708362563741),(805,4612208495364099522620),(815,37783433336941040001228877),(816,4501491999926404235344),(818,13577299091390624178253),(820,130307430383788),(833,4280131070491999371312),(838,123709353992340),(906,563006585048907817),(920,125358553669749),(921,20771337592410081520240228793716146205),(924,4612140929820655869981),(932,9998612718994336612418),(934,4422080338314117699579800034803847),(935,1751958533056086060),(939,3547417),(944,3547423),(954,1117016417478811854),(958,33249297399070480698712081),(961,20771540433842114880613154476613959702),(966,138551351017497),(973,3547457),(974,3252549),(976,3252551),(982,15532708012996233412658),(983,14610298737421724516418),(984,9335178524913900683425),(995,3449175),(1005,3514721),(1010,3449189),(1014,3449191),(1015,3481959),(1021,563006585048530982),(1022,20771337599837721755952508793843449885),(1023,87971199107205),(1031,563006585048907836),(1050,31133308135730623310725137),(1172,1013398437112299536),(1176,12986944727638819938321),(1181,196819494412329),(1237,3416421),(1243,3416445),(1245,62871263855893024783581320),(1247,309521885785522518650746675232),(1254,15975173135897138036753),(1255,3383679),(1256,3137917),(1263,13208364209916567396390),(1266,1157562001754161216),(1280,1116981224716894238),(1285,36876296218843253006073888),(1286,36876037964426220803850272),(1290,2231322579063310946033274303594518),(1292,3416405),(1303,123709354033357),(1305,210015110414398),(1311,563006585048629286),(1343,4612208492615790461008),(1354,3383655),(1383,309521886043754414385807376404),(1391,67102467322050530428240014),(1392,105563317149720),(1394,124826092403235885767188519),(1396,208915598712924),(1410,869283245211238424),(1414,87421443252359),(1417,3481969),(1424,1139547611433074881),(1426,864776896871931929),(1453,11806208975238779371537),(1457,35062427860559644097486873),(1467,210015110283329),(1475,210014909030494),(1486,136904298913985),(1489,1108003719121903763),(1505,210015110225951),(1513,2040039),(1545,37782141889192951520952351),(1550,16712007895),(1553,136348636086288),(1558,1116972981131706408),(1563,37782510954696409776373792),(1584,122060220391559),(1588,208915598712892),(1594,127008492937426),(1601,107598678058758090038738980),(1611,127556637491281),(1617,139104933036225),(1622,14942340134597927993410),(1623,14610298741271156064322),(1649,16040730798),(1651,102762421323925919113617413),(1655,210013633888318),(1668,139102651064525),(1669,12986944728738331566097),(1673,138003609215111),(1686,16040706225),(1696,1720443784045273175),(1701,122060220211335),(1719,463926293265104934),(1739,563006585048645680),(1761,1116978479696093205),(1767,1116980129031184516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2693879 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x754458805d1099 0x10e00388710386 0x4d403d819901d5 0x160c2c888b103be) (w 0x14021803f00bb 0x25dc0ab81f501c6 0x3c047896b0122 0x21340d489ba807f)) (q (w 0x17e41f580930942 0x20bc3b087db0342 0x4641d087191062 0x262203dc00710e2) (w 0x22c4044806b141a 0x14616804300f6 0x25dc0ab81f501c6 0x38c002803f00ba))) (q (q (w 0x2440ab896b12ee 0x16047800f03ea 0xf9c42680590041 0x10d43a6843f0006) (w 0x153c0ac817d139e 0x35c24982170a7e 0x82438c804108fa 0x2ac689803b022e)) (q (w 0x1b8c37786f1024e 0x11c33480a90d72 0x19c02f8399009a 0x25246848063082a) (w 0x164444881cd131a 0x55c061803712ee 0xe8400388710232 0x2d8a001c0011162)))) (q (q (q (w 0xc4ae86c90742 0x25dc4c088b10b22 0x4448800710e2 0x11cc18e80568007) (w 0x1d5c50c884d19ce 0x1f7c3eb86750162 0x2d8c2de811d0726 0x1c43881cd131a)) (q (w 0x42a589810d92 0xde06e89888043 0x32bc61187a10312 0x2a543eb82ad1262) (w 0x26344a487b71432 0x163c00388711302 0x15401b403b8002 0x1d5c54a81450312))) (q (q (w 0x21c44c087df0faa 0x145201bc001000e 0xbec0d582a703b6 0x7a405884330182) (w 0x24c4250884d1846 0x32bc3d080370b86 0x11cc1f484bb0236 0xec26f8ce709c2)) (q (w 0x21c40e6898d1292 0x152c4c086c9000e 0x842c785830082 0x370c000815712d6) (w 0xc043895d0132 0x23c003896b12ee 0x14448800f0122 0x3c00388710666))))) (q (q (q (q (w 0x2212002c2e50007 0x14e42a886b1044e 0xaf44a8813904d2 0x258c0328933001a) (w 0x144b0800112ce 0x3619780058006 0x3e003833310cd 0x22743fb81e30425)) (q (w 0x248c49d8137152a 0x4337823f065e 0x8419782568043 0x2b8460e86230446) (w 0x141998003000a 0x1fec656806e806f 0x8ec390821d0e2a 0x214c33281810bc6))) (q (q (w 0x1fbc09b87f7105a 0x24ec337823f152a 0x77412b80d50c4e 0x1c1d7833300fa) (w 0x1400180370002 0x3400789208007 0x2192001c0050006 0x14001802d0666)) (q (w 0x1600089808007 0x1ac40e3870702bd 0x3613481c50dc2 0x50a007c0b510c5) (w 0xcc448e82df097a 0xc2c5801d023e 0xb600087310de6 0x1ac415281950471)))) (q (q (q (w 0xcec1b480d0806f 0x26fc61b8a0b0a0e 0x7342a881910f06 0xee36186e50b16) (w 0x40c011819901c9 0x5743a4403f82c2 0x22c40d0819f0136 0x1994140884d0466)) (q (w 0x1d843f68b13015e 0x904418882b105a 0x19bc6b78cef0486 0xe5c03e858b0c4a) (w 0x15fa021c1d3131a 0x33c2a0848907e2 0x541108dcf0406 0x454021898903ae))) (q (q (w 0x24ac03b815502a2 0x3144388101000a 0x8740fd88910e56 0xcc419780010006) (w 0xc018895d1256 0x2ba435f820c802b 0x20a432589b702d6 0x162c4958b77072e)) (q (w 0x1432a86c309a6 0x54001838f10e2 0x25740908004802b 0x5600180150087) (w 0x21a4080832f0019 0x32023c0011246 0xb242c4400d8202 0x1d4201803d0876)))))) (q (q (q (q (q (w 0xa043f688330982 0x33bc11e87f71056 0x714337842f0bde 0x2f4c2c5800d10d6) (w 0x344354055872e 0x217202ccbd300af 0x189402a805d801a 0x5400e804700b2)) (q (w 0x4b400940558006 0x249411f8021026e 0x18ac5708021865e 0x7410e804700aa) (w 0x15600a8bd30006 0x71410d8075192d 0x100c00680791066 0x1df441587ed0982))) (q (q (w 0x162c312866f19de 0x15c1cb81fb0006 0x874023805d17a6 0x10ea006c055002a) (w 0x170410284a101f6 0x28543ea85390806 0x714592887f0672 0x177c312866f015a)) (q (w 0x1e34491892503f6 0x162c006811f0662 0x15400a8bd30006 0x18ac010400d8002) (w 0x2f4c10e8ae1008e 0x34199800d002a 0x863128258801b 0x1b740858037038d)))) (q (q (q (w 0x41758ae10202 0xdc19982ea806f 0x343798729002a 0x88414d84c0801b) (w 0x8f441580610fda 0x3c2178cef00ee 0x24742c583970662 0x50406381c512aa)) (q (w 0x3400184f5002a 0x50448e832f0002 0x3400a800309ea 0x1ca41758014801f) (w 0x248a01bc00f0de6 0xb40048121065e 0x3c00680150006 0x320a004c001006e))) (q (q (w 0x1fb407489df0506 0x6145c3882b0f8e 0x1f84312866f0b16 0x6c0a2400d815a) (w 0x1e740d4800d02e2 0x153c68587af109a 0x1d543ea80630a72 0x189411b80ad0672)) (q (w 0x30c269858b0cde 0x6444c6894902ae 0x7ec44881cd023e 0x1bc429c8028801b) (w 0x34b402083390882 0x98c01e80db0cda 0x262411781d700c6 0x22440ab80c3001a))))) (q (q (q (q (w 0x144ca801d03f6 0x24003800310e2 0x87439082ea800b 0x224c0e685c0801b) (w 0x1acc21d80ed0942 0x9a40e280750806 0x342c4c1884f0042 0x3e000858b001a)) (q (w 0x55c390818f04d1 0x2b43ea800f002b 0x3e000800d023e 0x2f4c00780151315) (w 0x14006801d0002 0x1619980090006 0x36004800710e2 0x55c390818f1945))) (q (q (w 0x340028001043a 0x1c43840058012 0x3ec0e1807a801b 0x58405c81e11162) (w 0x26344c0803b1122 0x7437286f30b16 0xc002800d023e 0xccc000800900fa)) (q (w 0x30a007c009001a 0x100c25081c5049e 0x18940878661069a 0x95c32a8715101e) (w 0x4372858b03ba 0x1acc0768888802b 0x2b43ea8269089a 0x545e9858b12f6)))) (q (q (q (w 0xb5a00dc001075e 0x205c25484cd052a 0x5b405686610106 0x222c010c80f0c4a) (w 0x1f4372858b111a 0x71c13440298caa 0x12140148161020e 0x162c00d86c30caa)) (q (w 0x5408f8bd30dca 0xebc00a8333075e 0x140078015003a 0x1600483af0006) (w 0x63c59083330389 0x218c0ab895d0e42 0xc27a80310b5a 0x40028009000e))) (q (q (w 0x21c46a08256801f 0xb9c5748817139e 0x1bcc00383af03ba 0x1402140158002) (w 0x4fc4bd401b8006 0x82014c00112aa 0x4844ac89570e2a 0x1b942c5811f00fa)) (q (w 0x6c5e980290caa 0x140078015003a 0x160018009075e 0x2600281650005) (w 0x27940ab818f0db9 0x25e44bb80091242 0x2b92007c001000a 0x28c4ef83bb09fa))))))) (q (q (q (q (q (q (w 0x5fc54a89cf00e6 0x177c00786c30dca 0x2f4c4b886250cde 0xcc08f896f12ee) (w 0x400184f5000a 0x221c2a28732802b 0xfcc157821701ce 0x1fdc5748c69010a)) (q (w 0x248400a88170fc2 0x25cc49b816d0012 0xb4432a86c30dca 0x19bc2ef800f0006) (w 0x25dc5e989710c4a 0x26000800512de 0x1fdc57483f300a1 0x5b400a88170fc2))) (q (q (w 0x25cc49b817f088e 0xc437286c9097a 0x25c4312866f0bbe 0x244a9897717a6) (w 0x4002896f0006 0x16094814e8007 0x260a987ff04b5 0x3e0f3812f03a2)) (q (w 0xd0a00ac09d0645 0x6e63a83411a96 0x6604b801910e1 0x160f381010009) (w 0x1e428800710fd 0x1ec2006c00d1255 0xd3c09885130702 0x25c1248251002e)))) (q (q (q (w 0x2c4c1f980b2802f 0x1e5c3cc85991356 0x2d6c41a82b10f2a 0x5dc33786250bbe) (w 0x5c4c4884d069a 0x2634111806d03f2 0x1b2404b800f1162 0x2604001822d12ba)) (q (w 0x3f413d40178002 0x260e88009012a 0x22c41cb81bf002d 0x3c00c821d1122) (w 0x208a00bc003012e 0x7e4634884d139a 0x22c40048361037e 0x5c1cb89811122))) (q (q (w 0xc04b8019001e 0x2602788710002 0xe5c1dd89d101e5 0x1b94444897b12aa) (w 0xecc16e400f8002 0x21ac00bc3971b2e 0x13c17280088033 0x282004c003012e)) (q (w 0x28cc1af8ae906a2 0x1e543cb89cf136e 0x7632a86c30dca 0x44a004c3310011) (w 0x38a010c74f0ec6 0xb8a014c1610316 0x6c5d1859f0496 0x104c066826f01f6))))) (q (q (q (q (w 0xc36981d70116 0x24172800c805b 0x26045ce89228067 0xb9449540378002) (w 0x44001403b8012 0xfcc2f1828a8087 0x22c46308028808f 0xeec1aa83a10b06)) (q (w 0x792014c003173a 0xfcc63484d7088e 0x26ac4db8b130622 0x22440148829105a) (w 0x19bc4c686c30aae 0xdc312816d0bbe 0x2e7402180c90dca 0x120c02340298006))) (q (q (w 0x2a544e787e51626 0x29fc40b881d103e 0x2634361802915d2 0x18942ef866f173a) (w 0xa60018009006e 0x22442c18557066d 0x9bc45881610036 0x22c066802d0192)) (q (w 0x2e7401b801103ae 0x7c01040118006 0x2c15d80348037 0x7e00180090b5e) (w 0xec014801101fd 0x2400f8033027a 0x25aa008c003012e 0x25c008891f017a)))) (q (q (q (w 0x3da004c0030012 0x187a008c0ed0d7e 0x7e00487390306 0x7e404f8071017d) (w 0x68416488470126 0x6fc0928c1302f2 0x222445483610b2e 0x240138123000a)) (q (w 0xeec41887610f36 0x25ec001847f0292 0x41cb898117a6 0x86000832f0a76) (w 0x75c42688351311 0x94078834d03f2 0x542cb81bf03fe 0x22c435f8219068a))) (q (q (w 0x140af868d040a 0x22441cb81670246 0x2423f81fb10e2 0x56001856b09a6) (w 0x8bc20b80a504c5 0x52012c06303ae 0x5c01040158662 0xc2d780150016)) (q (w 0x141fa807e8053 0x245e9886b004e 0xb600185af0016 0x22c444881bf0e71) (w 0x244388005004e 0x16bc00a800b0042 0xa401640278006 0xcc400a8021004e)))))) (q (q (q (q (q (w 0xd340b1839c802b 0x1b7c02982170c46 0x1ac435f821907ce 0x15b408380f709e6) (w 0x25c00a40218006 0x3bc4ae40158006 0xc2d780310016 0x97400140278012)) (q (w 0x12a016c8710053 0x2574016889103b2 0xb600a80090006 0x4001825d10d1) (w 0xcc01480188067 0xb400a8bd3004e 0x41458682da8033 0x2124435892900e2))) (q (q (w 0x740ec805b1156 0x9544ab888b07ea 0x240018397002e 0x3c5e980270de6) (w 0x9c0168bd30032 0x25c198801500fa 0x11fc01c400f8006 0x16bc018800b006a)) (q (w 0x87a005c0090006 0x5633786830036 0x20a432f87fd00d1 0xf341c983bb03fa) (w 0xda450080150592 0x16bc1a6801f06ae 0x24ac4c6807d0006 0x2416886550d86)))) (q (q (q (w 0x2604312816d0bbe 0x4007800b0dca 0x2a542b387ac802f 0x28fc40b881d0642) (w 0x6663482dd101e 0x19bc31285df002e 0x260436186e50012 0x5e000800f0016)) (q (w 0x26241a680250185 0x24ac0088891002e 0x8d200dc003001e 0x7604e81d70222) (w 0x1dd4207867d014d 0x1a3400e85dd0b9a 0xf1c04e82290006 0x34c01280c302d2))) (q (q (w 0x273c5e18a011162 0x262400d8c69102e 0x16bc0088891002e 0x244c0800b0006) (w 0x46000800f1256 0xa441c981e505b9 0xc0f58023079a 0x85c099401782c2)) (q (w 0x5c1648041043e 0x18942ef816d088e 0x195436186e50cde 0x338c15a40178016) (w 0x2b3c3108539058a 0x76c06d80d7008a 0x66411780e502f6 0x8c01f83cd04fa))))) (q (q (q (q (w 0x12f44c086550dca 0xc0f5800912ba 0x23200dc00102c2 0x4cc35a8215040e) (w 0x1041e082310c8a 0x5c4c4801b0346 0x37c4488161005e 0x257425e851f016e)) (q (w 0x26344c086550022 0x2427a800d1256 0x4007800b0dca 0x165c00f880e801b) (w 0x2c1431840118012 0x4c002885d0e4a 0x95c01080070022 0x2c00185af03ba))) (q (q (w 0x167456f40058002 0x134024822501e2 0x18c358803d145e 0xc00681c504d2) (w 0x76c16482f2800f 0x1b0c33780c3000e 0x3c00589230caa 0x1e000800d04d2)) (q (w 0x19bc37280190011 0x4e2ef86250d86 0x1b8401e85d10c65 0xb2400381c500c6) (w 0xd5c1b480c3002a 0x4444e8013069a 0x84312887f02da 0x248c49386c30caa)))) (q (q (w 0x34001800b0dca 0xc05e8001001e 0x6ec0044007801a 0x240fb88aa8013) (w 0x249401087251116 0x2c002800712f6 0xc0068bd3001e 0x3c006802b0002)) (w 0x3012e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h56 h60 h63 h64 h91 h100 h108 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693879 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3831,(R u1 Z9 1),(R u1 Z9 1)⟩,Z825,Z1763,(R Z2593 u122 122)⟩,⟨⟨Z262,Z3948,Z262,Z262⟩,(R u85 Z1062 85),(R u37 Z1960 37),(R (R Z2854 u120 120) u127 127)⟩,⟨⟨Z501,Z4035,Z501,Z501⟩,(R u28 Z1300 28),(R Z2191 u59 59),Z3193⟩,⟨⟨Z683,(R Z4145 u60 60),Z683,Z683⟩,Z1541,Z2381,Z3569⟩⟩,⟨⟨⟨Z61,Z3878,Z61,Z61⟩,Z903,Z1817,Z2646⟩,⟨⟨Z334,Z3968,Z334,Z334⟩,(R u85 Z1105 85),Z2011,(R u57 Z2924 57)⟩,⟨⟨Z525,Z4070,Z525,Z525⟩,(R u27 Z1352 27),Z2230,Z3303⟩,⟨Z749,(R u63 (R u27 Z1572 27) 63),Z2415,Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3905,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u27 Z954 27),(R u101 Z1889 101),Z2700⟩,⟨⟨Z405,Z3990,Z405,Z405⟩,(R u85 Z1168 85),(R u57 Z2074 57),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u28 Z571 28),Z4090,(R u28 Z571 28),(R u28 Z571 28)⟩,(R u21 Z1467 21),Z2335,Z3337⟩,⟨Z781,Z1641,(R Z2460 u64 64),Z3715⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3927,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1016,(R u37 Z1912 37),Z2771⟩,⟨⟨Z474,(R Z4012 u60 60),Z474,Z474⟩,Z1220,Z2140,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨(R Z644 u5 5),Z4124,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1516,Z2358,Z3467⟩,⟨Z807,(R u101 (R u65 Z1698 65) 101),(R u121 Z2516 121),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z842 1) 21),(R Z1787 u36 36),Z2610⟩,⟨⟨Z287,Z3953,Z287,Z287⟩,(R u85 Z1068 85),(R u37 Z1970 37),(R u56 Z2865 56)⟩,⟨⟨Z505,Z4040,Z505,Z505⟩,Z1320,(R Z2196 u59 59),Z3204⟩,⟨⟨Z698,(R Z4151 u60 60),Z698,Z698⟩,Z1545,Z2387,Z3579⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,Z923,(R u100 Z1851 100),(R u56 Z2654 56)⟩,⟨⟨(R Z349 u69 69),Z3973,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1109 85),(R u56 Z2031 56),(R u57 Z2928 57)⟩,⟨⟨Z539,Z4074,Z539,Z539⟩,(R u28 (R u27 Z1395 27) 28),(R u37 Z2296 37),(R (R Z3314 u120 120) u127 127)⟩,⟨Z764,(R (R Z1602 u91 91) u127 127),(R Z2429 u127 127),Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3911,(R u65 Z126 65),(R u65 Z126 65)⟩,Z969,(R u101 Z1894 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z434 65),Z3997,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1182,(R u121 Z2096 121),(R u57 Z2954 57)⟩,⟨⟨Z593,(R Z4097 u60 60),Z593,Z593⟩,(R u85 Z1488 85),Z2341,Z3384⟩,⟨Z787,Z1648,Z2469,Z3721⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3932,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1028,(R u101 Z1933 101),(R Z2802 u120 120)⟩,⟨⟨Z480,Z4019,Z480,Z480⟩,(R Z1231 u120 120),Z2161,(R u57 Z3112 57)⟩,⟨⟨Z654,Z4128,Z654,Z654⟩,Z1520,Z2366,Z3510⟩,⟨Z811,Z1729,Z2551,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z868 65) 85),(R u100 Z1798 100),(R Z2619 u59 59)⟩,⟨⟨(R Z298 u69 69),(R Z3958 u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1076,(R u101 Z1985 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z510,Z4044,Z510,Z510⟩,(R (R Z1337 u92 92) u122 122),(R Z2217 u108 108),(R Z3209 u122 122)⟩,⟨⟨Z716,Z4158,Z716,Z716⟩,Z1551,(R u63 Z2392 63),Z3598⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,Z927,(R u100 Z1863 100),Z2677⟩,⟨⟨Z366,(R Z3978 u60 60),Z366,Z366⟩,Z1129,(R u100 Z2048 100),(R u121 Z2937 121)⟩,⟨⟨Z547,Z4082,Z547,Z547⟩,(R u28 (R u27 Z1400 27) 28),(R u101 Z2311 101),Z3318⟩,⟨Z773,Z1608,Z2437,Z3666⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3918,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z984 u91 91),(R u101 Z1901 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z446 65),Z4001,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u56 Z1200 56),Z2112,(R u121 Z3028 121)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4114,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1504,Z2345,Z3410⟩,⟨Z792,(R Z1655 u92 92),Z2481,Z3746⟩⟩,⟨⟨⟨Z184,(R Z3937 u60 60),Z184,Z184⟩,(R Z1037 u92 92),(R u101 Z1937 101),(R u56 Z2812 56)⟩,⟨⟨Z491,Z4024,Z491,Z491⟩,(R u57 Z1245 57),(R Z2168 u122 122),(R u121 Z3138 121)⟩,⟨⟨(R Z665 u69 69),Z4134,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1530,Z2371,Z3524⟩,⟨Z816,(R u100 Z1749 100),Z2567,Z3791⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,Z35,Z35⟩,Z896,Z1808,Z2642⟩,⟨⟨Z309,Z3963,Z309,Z309⟩,(R u21 Z1085 21),(R u101 Z1996 101),(R u57 Z2916 57)⟩,⟨⟨(R u27 Z518 27),Z4065,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u28 (R u27 Z1343 27) 28),(R Z2221 u108 108),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z723,(R u63 Z1563 63),(R u63 Z2402 63),Z3617⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3899,(R u1 Z100 1),(R u1 Z100 1)⟩,Z932,(R (R u100 Z1868 100) u108 108),(R u100 Z2687 100)⟩,⟨⟨Z401,Z3983,Z401,Z401⟩,(R u85 Z1157 85),(R Z2061 u120 120),(R u121 Z2941 121)⟩,⟨⟨(R Z562 u91 91),Z4086,(R Z562 u91 91),(R Z562 u91 91)⟩,(R (R u28 Z1420 28) u60 60),Z2329,Z3329⟩,⟨Z777,(R Z1630 u64 64),(R Z2456 u64 64),Z3708⟩⟩,⟨⟨⟨Z152,Z3922,Z152,Z152⟩,(R u28 Z994 28),(R u37 Z1907 37),(R u56 Z2766 56)⟩,⟨⟨Z463,Z4006,Z463,Z463⟩,Z1213,Z2128,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z619,Z4118,Z619,Z619⟩,Z1512,Z2349,Z3446⟩,⟨Z797,(R u37 (R u1 Z1672 1) 37),(R Z2486 u108 108),Z3761⟩⟩,⟨⟨⟨Z188,Z3942,Z188,Z188⟩,(R u21 Z1046 21),(R u101 Z1941 101),(R u63 Z2823 63)⟩,⟨⟨Z497,Z4028,Z497,Z497⟩,(R u121 Z1280 121),Z2172,(R Z3180 u64 64)⟩,⟨⟨(R Z670 u69 69),Z4139,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1537,Z2377,Z3551⟩,⟨Z821,(R u100 Z1753 100),(R Z2588 u122 122),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3832,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z827,Z1765,Z2594⟩,⟨⟨Z267,Z3950,Z267,Z267⟩,(R u85 Z1064 85),(R u37 Z1961 37),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z502,Z4036,Z502,Z502⟩,(R u28 Z1302 28),(R Z2193 u59 59),Z3198⟩,⟨⟨Z687,Z4146,Z687,Z687⟩,Z1542,Z2382,Z3570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,Z904,(R u100 Z1847 100),Z2647⟩,⟨⟨Z335,Z3970,Z335,Z335⟩,(R u85 Z1106 85),(R u56 Z2019 56),(R u57 Z2925 57)⟩,⟨⟨(R u27 Z528 27),Z4071,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u27 Z1353 27),Z2236,Z3306⟩,⟨Z750,Z1582,Z2417,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3907,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u27 Z956 27),(R u101 Z1890 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z406,Z3992,Z406,Z406⟩,(R u85 Z1169 85),(R u57 Z2076 57),(R u57 Z2951 57)⟩,⟨⟨(R u28 Z577 28),Z4092,(R u28 Z577 28),(R u28 Z577 28)⟩,(R u85 Z1475 85),Z2336,Z3339⟩,⟨Z784,Z1642,(R Z2461 u64 64),Z3716⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3929,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1018,(R u37 Z1913 37),Z2796⟩,⟨⟨Z477,Z4013,Z477,Z477⟩,Z1222,Z2141,Z3105⟩,⟨⟨Z645,Z4125,Z645,Z645⟩,Z1517,Z2361,Z3488⟩,⟨Z808,(R u101 (R u65 Z1703 65) 101),Z2537,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3839,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z847 1) 21),(R Z1788 u36 36),(R Z2615 u59 59)⟩,⟨⟨Z288,Z3954,Z288,Z288⟩,(R u85 Z1069 85),(R u37 Z1971 37),(R u56 Z2866 56)⟩,⟨⟨Z506,Z4041,Z506,Z506⟩,Z1322,Z2207,(R Z3205 u122 122)⟩,⟨⟨Z700,Z4152,Z700,Z700⟩,Z1546,(R u63 Z2388 63),Z3583⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,Z924,(R u100 Z1854 100),(R u56 Z2660 56)⟩,⟨⟨(R Z350 u69 69),Z3974,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1111 85),(R u100 Z2042 100),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z542,(R Z4076 u60 60),Z542,Z542⟩,(R u28 (R u27 Z1396 27) 28),Z2299,(R (R Z3315 u120 120) u127 127)⟩,⟨Z767,(R (R Z1604 u91 91) u127 127),(R Z2432 u127 127),Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3913,(R u65 Z127 65),(R u65 Z127 65)⟩,Z972,(R u101 Z1895 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z437 65),Z3998,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u56 Z1189 56),(R u121 Z2100 121),(R u57 Z2955 57)⟩,⟨⟨(R Z612 u92 92),(R Z4098 u60 60),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1496,Z2342,Z3399⟩,⟨Z789,Z1652,Z2471,Z3722⟩⟩,⟨⟨⟨Z181,Z3933,Z181,Z181⟩,Z1031,(R u101 Z1934 101),(R Z2803 u120 120)⟩,⟨⟨Z486,Z4020,Z486,Z486⟩,(R Z1232 u120 120),(R (R Z2164 u108 108) u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z656,(R Z4130 u60 60),Z656,Z656⟩,Z1521,Z2367,Z3517⟩,⟨Z813,Z1732,Z2562,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z873 65) 85),(R u100 Z1799 100),(R Z2620 u59 59)⟩,⟨⟨Z300,Z3959,Z300,Z300⟩,(R u21 Z1077 21),(R u101 Z1986 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z511,Z4045,Z511,Z511⟩,(R (R Z1338 u92 92) u122 122),(R Z2218 u108 108),(R Z3210 u122 122)⟩,⟨⟨Z718,Z4159,Z718,Z718⟩,Z1553,(R u63 Z2394 63),Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3895,(R u65 Z71 65),(R u65 Z71 65)⟩,Z928,(R (R u100 Z1865 100) u108 108),(R u100 Z2681 100)⟩,⟨⟨Z379,Z3979,Z379,Z379⟩,(R u21 Z1141 21),(R u100 Z2050 100),(R u121 Z2938 121)⟩,⟨⟨Z551,Z4083,Z551,Z551⟩,(R u28 (R u27 Z1402 27) 28),(R u101 Z2313 101),Z3321⟩,⟨Z774,(R u28 Z1617 28),Z2446,Z3668⟩⟩,⟨⟨⟨Z139,Z3919,Z139,Z139⟩,(R Z988 u91 91),(R u101 (R Z1904 u69 69) 101),Z2753⟩,⟨⟨(R u65 Z447 65),Z4002,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u56 Z1201 56),Z2117,(R u121 Z3039 121)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4115,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1506,Z2346,Z3412⟩,⟨Z793,(R Z1657 u92 92),(R Z2482 u108 108),Z3756⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3938,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1039 u92 92),(R u101 Z1938 101),(R u56 Z2813 56)⟩,⟨⟨Z492,Z4025,Z492,Z492⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2169 u108 108) u122 122),Z3158⟩,⟨⟨(R Z666 u69 69),Z4135,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1532,Z2372,Z3525⟩,⟨Z817,(R u100 Z1750 100),Z2579,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,Z898,Z1809,Z2643⟩,⟨⟨(R Z323 u5 5),Z3964,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1102,(R u101 Z1998 101),(R u57 Z2917 57)⟩,⟨⟨(R u27 Z520 27),Z4066,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u28 (R u27 Z1346 27) 28),Z2222,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z724,(R u63 (R u27 Z1566 27) 63),Z2409,Z3619⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3900,(R u1 Z103 1),(R u1 Z103 1)⟩,Z934,(R (R u100 Z1869 100) u108 108),Z2688⟩,⟨⟨Z402,Z3984,Z402,Z402⟩,(R u85 Z1158 85),Z2064,(R u121 Z2942 121)⟩,⟨⟨(R Z564 u91 91),Z4087,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u21 Z1449 21),Z2330,Z3330⟩,⟨Z778,Z1634,Z2457,Z3710⟩⟩,⟨⟨⟨Z172,Z3923,Z172,Z172⟩,(R u28 Z997 28),(R u37 Z1908 37),(R u56 Z2767 56)⟩,⟨⟨Z466,Z4007,Z466,Z466⟩,Z1214,Z2135,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z621,Z4119,Z621,Z621⟩,Z1513,Z2353,Z3449⟩,⟨Z804,(R u37 (R u1 Z1677 1) 37),(R Z2487 u108 108),Z3762⟩⟩,⟨⟨⟨Z247,Z3943,Z247,Z247⟩,(R u21 (R Z1059 u5 5) 21),Z1957,(R u63 Z2824 63)⟩,⟨⟨Z498,Z4029,Z498,Z498⟩,Z1288,Z2175,(R Z3181 u64 64)⟩,⟨⟨Z671,Z4141,Z671,Z671⟩,Z1538,Z2378,Z3563⟩,⟨Z822,(R u100 Z1754 100),(R Z2589 u122 122),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,Z830,Z1782,Z2598⟩,⟨⟨(R Z270 u5 5),Z3951,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1065 85),(R u37 Z1962 37),(R u56 Z2860 56)⟩,⟨⟨Z503,Z4037,Z503,Z503⟩,Z1313,(R Z2194 u59 59),Z3199⟩,⟨⟨Z694,Z4148,Z694,Z694⟩,Z1543,Z2383,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,Z920,(R u100 Z1848 100),(R u56 Z2648 56)⟩,⟨⟨Z343,Z3971,Z343,Z343⟩,(R u85 Z1107 85),(R u56 Z2025 56),(R u57 Z2926 57)⟩,⟨⟨(R u27 Z531 27),Z4072,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u27 Z1358 27),Z2276,Z3309⟩,⟨Z751,Z1587,Z2421,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3908,(R u65 Z118 65),(R u65 Z118 65)⟩,Z959,(R u101 Z1891 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u1 Z408 1),Z3995,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1170 85),(R u57 Z2080 57),(R u57 Z2952 57)⟩,⟨⟨Z587,Z4093,Z587,Z587⟩,(R u85 Z1481 85),Z2339,Z3341⟩,⟨Z785,Z1646,Z2464,Z3718⟩⟩,⟨⟨⟨Z178,Z3930,Z178,Z178⟩,Z1022,(R u37 Z1915 37),Z2797⟩,⟨⟨Z478,Z4014,Z478,Z478⟩,Z1225,Z2142,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z647,Z4126,Z647,Z647⟩,Z1518,Z2362,Z3491⟩,⟨Z809,(R u101 (R u65 Z1704 65) 101),Z2541,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z849 1) 21),(R u100 Z1796 100),(R Z2616 u59 59)⟩,⟨⟨(R Z296 u69 69),Z3955,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1073 85),(R u37 Z1972 37),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z507,Z4042,Z507,Z507⟩,Z1331,Z2214,(R Z3206 u122 122)⟩,⟨⟨Z713,(R Z4156 u60 60),Z713,Z713⟩,Z1547,Z2389,Z3586⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,Z925,(R u100 Z1856 100),Z2675⟩,⟨⟨(R Z352 u69 69),Z3975,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1112 85),(R u100 Z2044 100),(R u121 Z2935 121)⟩,⟨⟨Z543,Z4077,Z543,Z543⟩,(R u28 (R u27 Z1397 27) 28),(R u101 Z2304 101),(R Z3316 u120 120)⟩,⟨Z771,(R (R Z1605 u91 91) u127 127),(R Z2434 u127 127),Z3663⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3915 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,Z981,(R u101 Z1896 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z441 65),Z3999,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u56 Z1195 56),(R u121 Z2102 121),(R u57 Z2956 57)⟩,⟨⟨(R Z613 u108 108),Z4099,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1500,Z2343,Z3405⟩,⟨Z790,(R Z1653 u92 92),Z2475,Z3724⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3934,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1034,(R u101 Z1935 101),Z2806⟩,⟨⟨Z488,Z4021,Z488,Z488⟩,Z1235,(R (R Z2166 u108 108) u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z657,Z4131,Z657,Z657⟩,Z1527,Z2368,Z3519⟩,⟨Z814,(R Z1734 u36 36),Z2563,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R u65 Z875 65) 85),(R u100 Z1800 100),Z2630⟩,⟨⟨Z305,Z3961,Z305,Z305⟩,(R u21 Z1078 21),(R u101 Z1987 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z512,(R Z4047 u60 60),Z512,Z512⟩,(R Z1339 u122 122),(R Z2219 u108 108),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z720,(R Z4165 u60 60),Z720,Z720⟩,(R u27 Z1559 27),(R u63 Z2399 63),Z3614⟩⟩,⟨⟨⟨Z87,Z3896,Z87,Z87⟩,Z929,(R (R u100 Z1866 100) u108 108),Z2682⟩,⟨⟨Z399,Z3981,Z399,Z399⟩,(R u21 Z1144 21),Z2052,(R u121 Z2939 121)⟩,⟨⟨Z556,Z4084,Z556,Z556⟩,(R u28 Z1406 28),(R u101 Z2317 101),Z3327⟩,⟨Z775,(R u28 Z1618 28),Z2450,Z3670⟩⟩,⟨⟨⟨Z141,Z3920,Z141,Z141⟩,Z989,Z1905,(R u56 Z2764 56)⟩,⟨⟨Z455,Z4003,Z455,Z455⟩,(R u56 Z1202 56),Z2118,(R (R Z3050 u91 91) u127 127)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4116,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1507,Z2347,Z3432⟩,⟨Z795,(R Z1658 u92 92),(R Z2483 u108 108),Z3758⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3940,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1040 u92 92),(R u101 Z1939 101),(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨Z495,Z4026,Z495,Z495⟩,(R u121 Z1268 121),Z2170,Z3178⟩,⟨⟨(R Z668 u69 69),Z4136,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1533,Z2373,Z3533⟩,⟨Z819,(R u100 Z1751 100),Z2580,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,Z899,Z1810,Z2644⟩,⟨⟨Z331,Z3966,Z331,Z331⟩,(R u85 Z1103 85),(R u101 Z1999 101),(R u57 Z2918 57)⟩,⟨⟨Z521,Z4068,Z521,Z521⟩,(R u28 (R u27 Z1347 27) 28),Z2224,(R u63 (R Z3237 u59 59) 63)⟩,⟨Z740,(R u63 Z1569 63),Z2412,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3901,(R u1 Z104 1),(R u1 Z104 1)⟩,Z936,(R (R u100 Z1870 100) u108 108),(R u100 Z2689 100)⟩,⟨⟨Z403,Z3987,Z403,Z403⟩,(R u85 Z1159 85),(R u57 Z2067 57),(R u121 Z2943 121)⟩,⟨⟨Z565,Z4088,Z565,Z565⟩,(R u21 Z1452 21),Z2332,Z3331⟩,⟨Z779,Z1636,(R Z2458 u64 64),Z3712⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3925,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u28 Z1007 28),(R u37 Z1910 37),(R u56 Z2768 56)⟩,⟨⟨Z469,Z4008,Z469,Z469⟩,Z1216,Z2138,(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z622,(R Z4121 u60 60),Z622,Z622⟩,Z1514,Z2354,Z3454⟩,⟨Z805,(R u37 (R u1 Z1678 1) 37),Z2488,Z3763⟩⟩,⟨⟨⟨Z258,Z3944,Z258,Z258⟩,(R u85 Z1060 85),Z1958,Z2851⟩,⟨⟨Z499,(R Z4031 u60 60),Z499,Z499⟩,Z1294,Z2181,(R Z3182 u64 64)⟩,⟨⟨Z680,Z4142,Z680,Z680⟩,Z1539,Z2379,Z3564⟩,⟨Z823,Z1757,(R Z2591 u122 122),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z836 1) 21),Z1785,Z2604⟩,⟨⟨Z284,Z3952,Z284,Z284⟩,(R u85 Z1066 85),(R u37 Z1969 37),(R u56 Z2862 56)⟩,⟨⟨Z504,Z4039,Z504,Z504⟩,Z1319,(R Z2195 u59 59),Z3200⟩,⟨⟨Z697,Z4149,Z697,Z697⟩,Z1544,(R u63 Z2385 63),Z3577⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,Z922,(R u100 Z1850 100),Z2651⟩,⟨⟨Z346,Z3972,Z346,Z346⟩,(R u85 Z1108 85),Z2026,(R u57 Z2927 57)⟩,⟨⟨(R u27 Z532 27),Z4073,(R u27 Z532 27),(R u27 Z532 27)⟩,(R (R u27 Z1367 27) u59 59),(R u37 Z2284 37),(R (R Z3311 u120 120) u127 127)⟩,⟨Z762,(R (R Z1601 u91 91) u127 127),Z2426,Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3910,(R u65 Z125 65),(R u65 Z125 65)⟩,Z968,(R u101 Z1892 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z429,Z3996,Z429,Z429⟩,Z1180,(R u121 Z2093 121),(R u57 Z2953 57)⟩,⟨⟨Z592,Z4094,Z592,Z592⟩,(R u85 Z1487 85),Z2340,Z3372⟩,⟨Z786,Z1647,Z2465,Z3719⟩⟩,⟨⟨⟨Z179,Z3931,Z179,Z179⟩,Z1027,(R u101 Z1932 101),(R Z2801 u120 120)⟩,⟨⟨Z479,Z4017,Z479,Z479⟩,(R Z1230 u120 120),Z2143,(R u57 Z3111 57)⟩,⟨⟨Z648,Z4127,Z648,Z648⟩,Z1519,Z2365,Z3506⟩,⟨Z810,Z1712,Z2547,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z862 65) 85),(R u100 Z1797 100),(R Z2618 u59 59)⟩,⟨⟨(R Z297 u69 69),Z3956,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1974 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z508,Z4043,Z508,Z508⟩,(R (R Z1336 u92 92) u122 122),Z2215,(R Z3207 u122 122)⟩,⟨⟨Z715,(R Z4157 u60 60),Z715,Z715⟩,Z1550,(R u63 Z2390 63),Z3587⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,Z926,(R u100 Z1860 100),(R u100 Z2676 100)⟩,⟨⟨Z353,Z3976,Z353,Z353⟩,Z1128,Z2046,(R u121 Z2936 121)⟩,⟨⟨Z545,Z4081,Z545,Z545⟩,(R u28 (R u27 Z1399 27) 28),(R u101 Z2307 101),Z3317⟩,⟨Z772,Z1606,Z2435,Z3665⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3916,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z983 u91 91),(R u101 Z1898 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z443 65),Z4000,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u56 Z1197 56),(R u121 Z2106 121),(R u121 Z3027 121)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4100,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1503,Z2344,Z3408⟩,⟨Z791,(R Z1654 u92 92),Z2477,Z3739⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3935,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1036 u92 92),(R u101 Z1936 101),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨Z489,Z4023,Z489,Z489⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2167 u108 108) u122 122),(R u121 Z3137 121)⟩,⟨⟨Z660,Z4133,Z660,Z660⟩,Z1529,Z2369,Z3521⟩,⟨Z815,(R Z1735 u36 36),Z2565,Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3873,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z883,(R u100 Z1801 100),Z2641⟩,⟨⟨Z308,Z3962,Z308,Z308⟩,(R u21 Z1080 21),(R u101 Z1995 101),(R u57 Z2915 57)⟩,⟨⟨Z516,Z4048,Z516,Z516⟩,(R (R Z1340 u92 92) u122 122),(R Z2220 u108 108),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z721,(R u63 (R u27 Z1560 27) 63),(R u63 Z2401 63),Z3615⟩⟩,⟨⟨⟨Z88,Z3897,Z88,Z88⟩,Z930,(R u100 Z1867 100),(R u100 Z2683 100)⟩,⟨⟨Z400,Z3982,Z400,Z400⟩,(R u85 Z1156 85),(R u100 Z2055 100),(R u121 Z2940 121)⟩,⟨⟨(R Z559 u91 91),Z4085,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u28 Z1411 28),Z2325,Z3328⟩,⟨Z776,(R u28 Z1623 28),Z2453,Z3707⟩⟩,⟨⟨⟨Z146,Z3921,Z146,Z146⟩,Z990,(R u37 Z1906 37),(R u56 Z2765 56)⟩,⟨⟨Z459,Z4004,Z459,Z459⟩,Z1203,Z2122,Z3083⟩,⟨⟨Z618,Z4117,Z618,Z618⟩,Z1510,Z2348,Z3439⟩,⟨Z796,(R u37 (R u1 Z1666 1) 37),(R Z2484 u108 108),Z3759⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3941,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1041 u92 92),(R u101 Z1940 101),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z496,Z4027,Z496,Z496⟩,(R u121 Z1271 121),Z2171,(R Z3179 u64 64)⟩,⟨⟨(R Z669 u69 69),(R Z4138 u60 60),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1536,Z2374,Z3545⟩,⟨Z820,(R u100 Z1752 100),Z2583,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,Z901,Z1811,Z2645⟩,⟨⟨Z333,Z3967,Z333,Z333⟩,(R u85 Z1104 85),Z2009,(R u57 Z2923 57)⟩,⟨⟨(R u27 Z522 27),Z4069,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u28 (R u27 Z1349 27) 28),Z2227,Z3302⟩,⟨Z747,(R u63 (R u27 Z1571 27) 63),Z2413,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3903,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u27 Z945 27),(R u37 (R Z1888 u5 5) 37),(R u100 Z2693 100)⟩,⟨⟨Z404,Z3988,Z404,Z404⟩,(R u85 Z1166 85),(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨⟨Z566,Z4089,Z566,Z566⟩,(R u21 Z1455 21),Z2333,Z3333⟩,⟨Z780,Z1640,(R Z2459 u64 64),Z3713⟩⟩,⟨⟨⟨Z175,Z3926,Z175,Z175⟩,Z1012,(R u37 Z1911 37),Z2770⟩,⟨⟨Z472,(R Z4011 u60 60),Z472,Z472⟩,Z1219,Z2139,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨(R Z643 u5 5),Z4122,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1515,Z2356,Z3458⟩,⟨Z806,(R u101 (R u65 Z1692 65) 101),(R u57 Z2490 57),Z3764⟩⟩,⟨⟨⟨Z261,Z3946,Z261,Z261⟩,(R u85 Z1061 85),(R u37 Z1959 37),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z500,Z4032,Z500,Z500⟩,(R u28 Z1299 28),Z2188,(R Z3184 u64 64)⟩,⟨⟨Z681,Z4143,Z681,Z681⟩,Z1540,Z2380,Z3566⟩,⟨Z824,Z1758,(R Z2592 u122 122),Z3830⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
