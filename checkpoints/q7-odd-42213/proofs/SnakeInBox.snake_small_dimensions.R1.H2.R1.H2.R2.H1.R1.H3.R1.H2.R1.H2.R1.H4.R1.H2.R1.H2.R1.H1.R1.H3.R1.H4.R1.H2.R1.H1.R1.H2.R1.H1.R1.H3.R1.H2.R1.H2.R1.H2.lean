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
private def s2690801 : Store4 := (node (node (node (node (node (lf 286727) (lf 15906218149) (lf 53332555767885) (lf 3408241)) (node (lf 25840603766799) (lf 139101174472861) (lf 1153045214564941984) (lf 12080873500)) (node (lf 87971199090824) (lf 127008023044231) (lf 909391) (lf 1597620)) (node (lf 1335331) (lf 123709085556881) (lf 210014908956734) (lf 1335331))) (node (node (lf 9463472261) (lf 1450033) (lf 139103322218709) (lf 3375485)) (node (lf 7674638256168252850316) (lf 106115691421857) (lf 1044961022799544484) (lf 13087522846)) (node (lf 51131384569883) (lf 1679555) (lf 1007715) (lf 1572971)) (node (lf 125905692565637) (lf 102762089264516544363790356) (lf 3162411) (lf 125905692565637))) (node (node (lf 10134610055) (lf 103366241173668) (lf 6510338135) (lf 10939924496)) (node (lf 117110136283283) (lf 565315) (lf 7047274597) (lf 1335363)) (node (lf 86441664369572614550765582) (lf 14832771277) (lf 1024117) (lf 16913031292)) (node (lf 92919941079177) (lf 12617996332616565440534) (lf 3195211) (lf 92919941079177))) (node (node (lf 10268778629) (lf 16845889723) (lf 1008928926708973774) (lf 1474712)) (node (lf 5838725143) (lf 15369543813) (lf 2056427) (lf 16912449571)) (node (lf 123705863954589) (lf 14966972615) (lf 16980598971) (lf 15772418144)) (node (lf 1532079) (lf 1794139) (lf 3440993) (lf 1532079)))) (node (node (node (lf 1204357) (lf 1433647) (lf 53332555702301) (lf 3359091)) (node (lf 113809185431687) (lf 7084401006900703232156) (lf 6913040483) (lf 116558702215196)) (node (lf 50029859676187) (lf 14027382921) (lf 131407344877774) (lf 15302295652)) (node (lf 811043) (lf 5839167571) (lf 3162371) (lf 811043))) (node (node (lf 10000375941) (lf 106114751783081) (lf 139103053717709) (lf 3506557)) (node (lf 10134659219) (lf 141300197744801) (lf 61029942616103) (lf 125354929586206)) (node (lf 88521223397525) (lf 1794255) (lf 13651140117477859147826) (lf 14228676692)) (node (lf 8412526040113556504708) (lf 102762974726248130400518164) (lf 3178801) (lf 8412526040113556504708))) (node (node (lf 13355901063) (lf 103366241058964) (lf 6376087639) (lf 13087408144)) (node (lf 99516071190661) (lf 1614019) (lf 15638257893) (lf 14362001443)) (node (lf 8191075032088930599054) (lf 14832738445) (lf 8389566549) (lf 126458065109076)) (node (lf 128104984289445) (lf 122609976533143) (lf 3375445) (lf 128104984289445))) (node (node (lf 11342585993) (lf 68723570745373) (lf 53332690051153) (lf 14228324436)) (node (lf 118208171548823) (lf 8412670172895966150788) (lf 7315693613) (lf 1376323)) (node (lf 106113677910161) (lf 14966972559) (lf 14020088513050675216444) (lf 138553766936676)) (node (lf 1053944579064430754) (lf 14832853147) (lf 3228003) (lf 1053944579064430754)))) (node (node (node (lf 1335431) (lf 11879702695) (lf 68725718491165) (lf 3408249)) (node (lf 113810124955783) (lf 4228341791) (lf 107598678076773038304280644) (lf 15771861020)) (node (lf 120407194820755) (lf 114362498449544) (lf 7315726417) (lf 16912908412)) (node (lf 1859747) (lf 14698586323) (lf 3547567) (lf 1859747))) (node (node (lf 13221798021) (lf 106114751733905) (lf 9298167940976811344076) (lf 3408255)) (node (lf 14161207443) (lf 141300197630113) (lf 13208337187768711561254) (lf 1376291)) (node (lf 121506572181645) (lf 1053962173398220994) (lf 2023603) (lf 15033983072)) (node (lf 10847144907794593103878) (lf 117112082825364) (lf 3359035) (lf 10847144907794593103878))) (node (node (lf 92918464454791) (lf 4228276247) (lf 6375989279) (lf 125353990062096)) (node (lf 117110136348821) (lf 1613893) (lf 1925227) (lf 15301640227)) (node (lf 8191210140077751713934) (lf 5436465223) (lf 206715971502168) (lf 123159664394326)) (node (lf 1044928033423917192) (lf 1108007568553951382) (lf 3359063) (lf 1044928033423917192))) (node (node (lf 42333143965709) (lf 139101174472891) (lf 12986944728738600452128) (lf 15436284006)) (node (lf 711652314142883974) (lf 14430101703) (lf 110016824868412175078228012) (lf 15033761888)) (node (lf 123705863938201) (lf 6510223437) (lf 139104127525053) (lf 16913358972)) (node (lf 7315267629) (lf 16846119067) (lf 3457381) (lf 7315267629)))) (node (node (node (lf 873787397950718084) (lf 16040452263) (lf 139103053766869) (lf 3506553)) (node (lf 114910844690577) (lf 106115691307167) (lf 125909316706469) (lf 11275583518)) (node (lf 981886983952629915) (lf 127557309071496) (lf 1657384043480219696) (lf 14362869846)) (node (lf 125905692598437) (lf 1744981) (lf 3522845) (lf 125905692598437))) (node (node (lf 9597689991) (lf 12550840499) (lf 9298154428528259072156) (lf 3539327)) (node (lf 86321931657363) (lf 9445602264933595480224) (lf 9076843046387410583718) (lf 1572899)) (node (lf 8117414157133615890572) (lf 6241755205) (lf 1859795) (lf 15436636262)) (node (lf 127005338427527) (lf 52232775721031) (lf 3227973) (lf 127005338427527))) (node (node (lf 11342520455) (lf 4228358203) (lf 123710025162911) (lf 10604445726)) (node (lf 7822230220957683957892) (lf 15369609413) (lf 1007723) (lf 876579)) (node (lf 53328528793617) (lf 7449862223) (lf 8389615675) (lf 138552827412566)) (node (lf 1433773) (lf 53332287348821) (lf 3539287) (lf 1433773))) (node (node (lf 774704907479523460) (lf 106115557138589) (lf 141302345490593) (lf 86871887822876)) (node (lf 720660063086346376) (lf 15503777927) (lf 1135037413930401964) (lf 1925288)) (node (lf 123708011454617) (lf 14027448465) (lf 1139548160517701820) (lf 123708011454617)) (node (lf 11879686285) (lf 68725987057755) (lf 3424615) (lf 11879686285))))) (node (node (node (node (lf 548871) (lf 12684992653) (lf 68725987057749) (lf 3441009)) (node (lf 43432789811215) (lf 103915996946589) (lf 1153045214564843680) (lf 12886179868)) (node (lf 1269787) (lf 8486466157489704943750) (lf 909359) (lf 14228553812)) (node (lf 303139) (lf 15101206673) (lf 210014103650366) (lf 303139))) (node (node (lf 10000343173) (lf 3288719377) (lf 123709890928797) (lf 3391869)) (node (lf 7674638256168252850312) (lf 141300197744829) (lf 1062975421309026468) (lf 116558836432926)) (node (lf 33537319477269) (lf 1794253) (lf 1007699) (lf 1925312)) (node (lf 125906229436549) (lf 102762974726248130400632852) (lf 3244331) (lf 125906229436549))) (node (node (lf 11208351879) (lf 103366241173652) (lf 53332690001951) (lf 11275468816)) (node (lf 86321931657349) (lf 581699) (lf 7047274597) (lf 1597603)) (node (lf 86441664369572064459407374) (lf 15906513101) (lf 958565) (lf 117661971955796)) (node (lf 128104447402149) (lf 122609976631447) (lf 3244363) (lf 128104447402149))) (node (node (lf 11342520453) (lf 9224227824150620029082) (lf 1008928926708908190) (lf 1573016)) (node (lf 87421443301523) (lf 125908377247941) (lf 1941613) (lf 16912769148)) (node (lf 88521357598865) (lf 16040714439) (lf 2072701) (lf 138553498501216)) (node (lf 1925295) (lf 14967087323) (lf 3490145) (lf 1925295)))) (node (node (node (lf 1335429) (lf 4228259887) (lf 68725987057693) (lf 3391859)) (node (lf 96217938927759) (lf 9298010295745849426076) (lf 106993846205060452603936802) (lf 117658213859356)) (node (lf 87421711769747) (lf 15638077637) (lf 131407344681134) (lf 15436513382)) (node (lf 1351843) (lf 6107603027) (lf 3187075) (lf 1351843))) (node (node (lf 11074117765) (lf 106114751783057) (lf 121510330736797) (lf 3539325)) (node (lf 10403094675) (lf 106115557105825) (lf 61029808365639) (lf 10604077086)) (node (lf 103914654638235) (lf 1925327) (lf 2056439) (lf 14362001475)) (node (lf 1368103) (lf 121510330671253) (lf 3359031) (lf 1368103))) (node (node (lf 13356032135) (lf 516135) (lf 6376087583) (lf 116557896908816)) (node (lf 117108257235077) (lf 1630403) (lf 128108608659625) (lf 14362632278)) (node (lf 8191210140627843104918) (lf 15906480269) (lf 7852564565) (lf 14227955796)) (node (lf 128104447385737) (lf 135804653068439) (lf 3391829) (lf 128104447385737))) (node (node (lf 11342651529) (lf 1423171021246398492) (lf 53332555800657) (lf 14362542166)) (node (lf 118207768879239) (lf 1630279) (lf 8389501005) (lf 1597608)) (node (lf 123708011454623) (lf 1712209) (lf 14020088509751603462204) (lf 15772467302)) (node (lf 1417261) (lf 14967070931) (lf 3375461) (lf 1417261)))) (node (node (node (lf 1597575) (lf 12819243183) (lf 123709890978005) (lf 3424633)) (node (lf 927828394321764486) (lf 516143) (lf 107598678076773038304280612) (lf 138548935098396)) (node (lf 120409073901723) (lf 1044949476048404616) (lf 1657385143260479568) (lf 1572931)) (node (lf 1351717) (lf 14295916691) (lf 3383707) (lf 1351717))) (node (node (lf 7231862348606289805445) (lf 797232803100295312) (lf 8265136760400524181660) (lf 3441023)) (node (lf 7748434236364146507923) (lf 869299194305052832) (lf 9076870068535266394310) (lf 1376419)) (node (lf 6936696433977169445004) (lf 1679437) (lf 2056419) (lf 15301640259)) (node (lf 96218610196615) (lf 990909030104334484) (lf 3391803) (lf 96218610196615))) (node (node (lf 9731907719) (lf 4228177943) (lf 123710025195735) (lf 15771762704)) (node (lf 117110136283269) (lf 55531042086981) (lf 893035) (lf 15302156388)) (node (lf 1318945) (lf 6376005711) (lf 2056315) (lf 125358687682646)) (node (lf 1044931881915957384) (lf 1108003719927611542) (lf 3408215) (lf 1044931881915957384))) (node (node (lf 86321394720901) (lf 103916399665309) (lf 12986944728738332016672) (lf 1245291)) (node (lf 963857191810515078) (lf 13893165191) (lf 139104127590605) (lf 15302197348)) (node (lf 123708011454621) (lf 5436448785) (lf 1153060609606910172) (lf 123708011454621)) (node (lf 7315365933) (lf 9224371956933029675162) (lf 3506533) (lf 7315365933)))) (node (node (node (lf 1089541) (lf 12819226767) (lf 121510733455517) (lf 3539321)) (node (lf 6493974569610265067656) (lf 105565935583406) (lf 130307497435301) (lf 12080889886)) (node (lf 981886983818403986) (lf 647235) (lf 1007733) (lf 15033958496)) (node (lf 99517145063557) (lf 51133264076869) (lf 3522847) (lf 99517145063557))) (node (node (lf 10134560903) (lf 12148170899) (lf 9298167940976408625308) (lf 10201726992)) (node (lf 99516071190675) (lf 1153027620231053472) (lf 9076870068535266164902) (lf 1573027)) (node (lf 1302559) (lf 7315497029) (lf 1859763) (lf 1925187)) (node (lf 783718705347707014) (lf 12617996333166656897094) (lf 3211591) (lf 783718705347707014))) (node (node (lf 84122371432581) (lf 94905178124558541550665754) (lf 123710025097375) (lf 1245219)) (node (lf 1237015) (lf 13758931077) (lf 1941739) (lf 1925155)) (node (lf 53328528777233) (lf 14027448519) (lf 1007707) (lf 125359358771296)) (node (lf 1417379) (lf 5973401685) (lf 3318163) (lf 1417379))) (node (node (lf 918828891648401540) (lf 139101174472885) (lf 123709890896033) (lf 10469269532)) (node (lf 87971199107220) (lf 127008023109831) (lf 1957999) (lf 16912810108)) (node (lf 7084274890716363292816) (lf 123709085573265) (lf 1153060608667254972) (lf 7084274890716363292816)) (node (lf 15906250925) (lf 53332555816989) (lf 3457383) (lf 15906250925))))) (node (node (node (node (lf 9518817198302440767492) (lf 15906349229) (lf 53332555767837) (lf 3457393)) (node (lf 9961593105863934074886) (lf 139100905971885) (lf 1153045214430625952) (lf 10469531676)) (node (lf 17044376608787) (lf 14027382981) (lf 7449927759) (lf 14362771542)) (node (lf 319523) (lf 1008921229322190992) (lf 141304224555201) (lf 319523))) (node (node (lf 11074084997) (lf 3288702993) (lf 139103322218701) (lf 3416479)) (node (lf 7674638256168252833928) (lf 106115691323553) (lf 1062977070777794724) (lf 117658348077086)) (node (lf 51131384602653) (lf 1925325) (lf 1007667) (lf 16913006716)) (node (lf 6641602578041397330052) (lf 102762974708232082422267924) (lf 3309867) (lf 6641602578041397330052))) (node (node (lf 13355835527) (lf 99517749035156) (lf 6510338127) (lf 12080775184)) (node (lf 99516339658901) (lf 680003) (lf 860263) (lf 14227767331)) (node (lf 88521357615255) (lf 14832738501) (lf 958549) (lf 123159530176596)) (node (lf 128104984289447) (lf 118211661586583) (lf 3293515) (lf 128104984289447))) (node (node (lf 92919001391241) (lf 1548349) (lf 1004422578034032798) (lf 1245251)) (node (lf 118207768879251) (lf 125907840311429) (lf 8389501029) (lf 1474728)) (node (lf 106113677910169) (lf 13893165199) (lf 14020088513050675347548) (lf 126459138850916)) (node (lf 1532067) (lf 14832853203) (lf 3514795) (lf 1532067)))) (node (node (node (lf 1597573) (lf 7449485359) (lf 68725718556749) (lf 3252619)) (node (lf 113811198713999) (lf 1564735) (lf 15504023779) (lf 123155772080156)) (node (lf 102815008792731) (lf 14027366537) (lf 7449976937) (lf 1474667)) (node (lf 1368227) (lf 5839151123) (lf 3326211) (lf 1368227))) (node (node (lf 11074183301) (lf 106114751766697) (lf 139103053717661) (lf 3359103)) (node (lf 10403111059) (lf 141300197728433) (lf 13208364209916567371846) (lf 15771877406)) (node (lf 103914654638229) (lf 1794243) (lf 2023651) (lf 14362894422)) (node (lf 6912598055) (lf 120960574963908) (lf 3506487) (lf 6912598055))) (node (node (lf 7305658333200028598407) (lf 516119) (lf 6376054863) (lf 117657408552976)) (node (lf 117110136316053) (lf 1728707) (lf 15638257833) (lf 15033172003)) (node (lf 8191210140627843104910) (lf 8707854109071898083468) (lf 16577781975) (lf 15772319828)) (node (lf 792726454291169416) (lf 1108007568553951430) (lf 3424597) (lf 792726454291169416))) (node (node (lf 1155085) (lf 106115557187765) (lf 12986944728738600517712) (lf 15033630816)) (node (lf 118208171532435) (lf 12027664488512300269574) (lf 8389500973) (lf 14228455508)) (node (lf 88521223381137) (lf 6510223439) (lf 141304224653533) (lf 138553901154406)) (node (lf 3288703013) (lf 14967070875) (lf 3391845) (lf 3288703013)))) (node (node (node (lf 1335443) (lf 16040468655) (lf 139103322218715) (lf 3449251)) (node (lf 927837191354310790) (lf 516127) (lf 107598678058756990325784612) (lf 10603487262)) (node (lf 837756402579759250) (lf 127556637982856) (lf 1657385143260479536) (lf 1597632)) (node (lf 1315075282931302404) (lf 14698602707) (lf 3244303) (lf 1315075282931302404))) (node (node (lf 4764917767) (lf 1466419) (lf 9298167940976811344028) (lf 3473791)) (node (lf 1220629) (lf 1153027620231151792) (lf 9076870068535266394278) (lf 1474595)) (node (lf 8117414157133615939732) (lf 5436448837) (lf 2056403) (lf 15302418532)) (node (lf 127005338443943) (lf 120960574849172) (lf 3178813) (lf 127005338443943))) (node (node (lf 92919001325703) (lf 1396149972701069334) (lf 123710025195679) (lf 138548129792016)) (node (lf 6641530511650192507012) (lf 11953940561512599404548) (lf 909419) (lf 15435874339)) (node (lf 18144022470673) (lf 7449747535) (lf 1024123) (lf 126458199326806)) (node (lf 1044931881915941000) (lf 1108007568553853078) (lf 3424599) (lf 1044931881915941000))) (node (node (lf 95118293082253) (lf 139100906021045) (lf 12986944727638820388896) (lf 1925272)) (node (lf 88520954929301) (lf 15503909063) (lf 139104127590573) (lf 15436415078)) (node (lf 106113677861009) (lf 6510223377) (lf 1153060609606910140) (lf 106113677861009)) (node (lf 11879686309) (lf 1810525) (lf 3359079) (lf 11879686309)))) (node (node (node (lf 4630683653) (lf 16040583343) (lf 139103053766813) (lf 3187075)) (node (lf 7674566190327676371080) (lf 105015844126878) (lf 1062977070778040516) (lf 12886196254)) (node (lf 981886983952621714) (lf 12175328519692063703106) (lf 958563) (lf 15302393956)) (node (lf 125906229469349) (lf 51132995510293) (lf 3178789) (lf 125906229469349))) (node (node (lf 11208302727) (lf 12550824083) (lf 1826911) (lf 86871082516496)) (node (lf 117108257235091) (lf 1153027620096835744) (lf 9076870067985174806694) (lf 548899)) (node (lf 86441664369572614550798358) (lf 7315628109) (lf 1728691) (lf 1925315)) (node (lf 1035923583015338118) (lf 12617996333166656897046) (lf 3227975) (lf 1035923583015338118))) (node (node (lf 9731907717) (lf 12685107355) (lf 122610245099679) (lf 1335448)) (node (lf 5838659603) (lf 15369674949) (lf 1958123) (lf 1335403)) (node (lf 88521357631641) (lf 14966989007) (lf 1007675) (lf 126458870415456)) (node (lf 1925293) (lf 6510288983) (lf 3375457) (lf 1925293))) (node (node (lf 918828892453732493) (lf 106115557073053) (lf 1153045214564942032) (lf 10940022812)) (node (lf 84122707067016) (lf 118211393151111) (lf 909415) (lf 1573044)) (node (lf 8264866511433774596240) (lf 15101206733) (lf 210014909087838) (lf 8264866511433774596240)) (node (lf 12684992677) (lf 68725718605909) (lf 3309933) (lf 12684992677))))) (node (node (node (node (lf 1106053) (lf 15906218125) (lf 68725987057741) (lf 3482023)) (node (lf 87420906365063) (lf 139100905971869) (lf 1859683) (lf 13087506460)) (node (lf 32437673631771) (lf 15638077639) (lf 131407143362735) (lf 15033860192)) (node (lf 417827) (lf 1728595) (lf 17249042656) (lf 417827))) (node (node (lf 13221568645) (lf 1369121227842879504) (lf 139103322218653) (lf 3441021)) (node (lf 1543675923) (lf 141300197744817) (lf 1892455) (lf 123155906297886)) (node (lf 85837127663781805736280076) (lf 1695939) (lf 811091) (lf 14227767363)) (node (lf 8412490009117514285188) (lf 102762974726246480931749908) (lf 3326251) (lf 8412490009117514285188))) (node (node (lf 11208417415) (lf 846776247694688404) (lf 6510338079) (lf 12886081552)) (node (lf 117108525703317) (lf 811075) (lf 860261) (lf 14228414548)) (node (lf 7010483411371519295630) (lf 15906480325) (lf 8389566565) (lf 125358553464916)) (node (lf 97318121808009) (lf 135804653068487) (lf 3342667) (lf 97318121808009))) (node (node (lf 10268844169) (lf 68723570860061) (lf 1843297) (lf 1597592)) (node (lf 87421443301511) (lf 125908377182341) (lf 7315693645) (lf 1573032)) (node (lf 123705863954585) (lf 16040845519) (lf 14020088513050675347516) (lf 15772450916)) (node (lf 1925307) (lf 16846135515) (lf 3539297) (lf 1925307)))) (node (node (node (lf 1204359) (lf 7449600047) (lf 68725718556701) (lf 3375481)) (node (lf 96217938911367) (lf 516155) (lf 1876069) (lf 125354795368476)) (node (lf 120407194837147) (lf 127557309087940) (lf 7449976913) (lf 1925300)) (node (lf 1466531) (lf 14430150867) (lf 3350935) (lf 1466531))) (node (node (lf 13221666949) (lf 106114751766673) (lf 139103053652125) (lf 3383707)) (node (lf 12013723795) (lf 141300197728417) (lf 13208364209916567371814) (lf 138549069316126)) (node (lf 121508719763613) (lf 1925339) (lf 2023635) (lf 15033172035)) (node (lf 6912532487) (lf 120960574963860) (lf 3522871) (lf 6912532487))) (node (node (lf 84122371432583) (lf 319511) (lf 6376054815) (lf 123154966773776)) (node (lf 99516339626117) (lf 1859779) (lf 15638241449) (lf 15033720928)) (node (lf 8191210140627843072142) (lf 1695823) (lf 860249) (lf 138552693194836)) (node (lf 1044931881915957412) (lf 999917328870719638) (lf 3490133) (lf 1044931881915957412))) (node (node (lf 24740957921293) (lf 106115557187741) (lf 12986944728738600517664) (lf 15302066276)) (node (lf 118208171532423) (lf 12027736546106338197510) (lf 68726792429645) (lf 14362673238)) (node (lf 106113677893785) (lf 5436465169) (lf 141304224522429) (lf 16912449643)) (node (lf 4094042157) (lf 14698569883) (lf 3424613) (lf 4094042157)))) (node (node (node (lf 1597587) (lf 12819226791) (lf 123709890977949) (lf 3473785)) (node (lf 114908697059465) (lf 106115691405471) (lf 107598678076773038304034852) (lf 10940039198)) (node (lf 981871590655615122) (lf 127557309087880) (lf 1657385142991847472) (lf 14228652116)) (node (lf 99517413531813) (lf 14430134419) (lf 3178773) (lf 99517413531813))) (node (node (lf 4765048839) (lf 483379) (lf 9298167940976811278492) (lf 3506559)) (node (lf 1243008891726479364) (lf 1153027620231151776) (lf 8781695141208057757862) (lf 1474723)) (node (lf 8117414157133615939724) (lf 6241787981) (lf 2056371) (lf 15435874371)) (node (lf 127004935774343) (lf 1761367) (lf 3547567) (lf 127004935774343))) (node (node (lf 10268778631) (lf 1531963) (lf 123710025162959) (lf 10470227996)) (node (lf 7822122132367603810436) (lf 14295867589) (lf 876643) (lf 15436374118)) (node (lf 53328528793629) (lf 7449731143) (lf 8389615707) (lf 15772336214)) (node (lf 10994736881380318609442) (lf 9076798001593970114710) (lf 3490135) (lf 10994736881380318609442))) (node (node (lf 112710479126669) (lf 106115557138605) (lf 123710025212065) (lf 16912679036)) (node (lf 720660063086346376) (lf 14430036103) (lf 1067481769849749676) (lf 1376363)) (node (lf 123705863905425) (lf 15101206735) (lf 1153060609606779068) (lf 123705863905425)) (node (lf 12685025453) (lf 53332555817045) (lf 3408231) (lf 12685025453)))) (node (node (node (lf 4630814725) (lf 8781505959783715618958) (lf 123709890928845) (lf 3219847)) (node (lf 7674638247921714299016) (lf 106115691421873) (lf 1062977070778040484) (lf 10603749406)) (node (lf 1286173) (lf 1695949) (lf 958547) (lf 15436611686)) (node (lf 125905424130181) (lf 102762974726248130400632900) (lf 3227943) (lf 125905424130181))) (node (node (lf 13355786375) (lf 103915996881045) (lf 6510338139) (lf 9663963152)) (node (lf 99516339626131) (lf 1597507) (lf 1908841) (lf 1597475)) (node (lf 86441664369572614550798350) (lf 14027432133) (lf 1126035161941164210) (lf 16912449603)) (node (lf 97318121824421) (lf 12617969311018801217558) (lf 3342663) (lf 97318121824421))) (node (node (lf 92919001325701) (lf 12819325083) (lf 122609976598687) (lf 1376408)) (node (lf 2080563207) (lf 14295801989) (lf 1925347) (lf 1925283)) (node (lf 106113677910173) (lf 16040730831) (lf 16980599003) (lf 15033262176)) (node (lf 1433763) (lf 6510288981) (lf 3408225) (lf 1433763))) (node (node (lf 918828892453707908) (lf 139101174472877) (lf 1013431976714698912) (lf 11275567132)) (node (lf 87971199107208) (lf 127007486173319) (lf 7449927727) (lf 1474627)) (node (lf 8265006124671624773776) (lf 14027432081) (lf 210014909087806) (lf 8265006124671624773776)) (node (lf 11611185293) (lf 68725718605853) (lf 3375473) (lf 11611185293))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dce3a183dd0e89 0x1dcc1ef83db0ea1 0x33c0cd82488ee7 0x1dde2aa85808eeb) (w 0xe241de4779852a 0x1df629185808ef7 0x17b23bfc4cd0625 0x1e0630085ed8c4a)) (q (w 0x17423c1c2790485 0x18bc2d547858c5e 0x1e1e22387788b57 0x177c311c6250c45) (w 0x1e2e23785650f13 0x12d23c6c4ef080e 0x15fa3c7c5310a76 0x2ac08a479189fa))) (q (q (w 0x14d41d741298252 0x18b23cac5730f27 0x1e6631087978c5e 0x155422785690b02) (w 0x38c07380188f37 0x1e7e07083be8f3b 0xf3e1e7852f07a9 0xec21eac45705e2)) (q (w 0x18023d0c0d305be 0x144c2b287a38c46 0x164c31685828f4b 0xa5c14c81e88f4f) (w 0x1eae0b280fe8f53 0x183a3d6c4890959 0xeba3d7c62d0c5e 0x18bc2e447b1819a)))) (q (q (q (w 0x59435347b38ba2 0x1ede07f87b582f2 0x18b43dcc62f0bb9 0xeec3d983a48f77) (w 0x1ef61c4854507b6 0x18262c986090a51 0x1c6a3dfc4c50a2d 0x59c34e47b78f6e)) (q (w 0x1ede07f87b702f2 0x172a3e0c2f70099 0x1f0e2ef85cb8c4a 0x17423e2c4cf0939) (w 0xbd425c47b98f72 0x178e2f285e28f8f 0xf4a3e4c63708e2 0x15542be47cb85ea))) (q (q (w 0x173630a85cc8f9b 0x16023e7c2d70759 0x1d9c0f447d1849a 0x1f4e0c58197033a) (w 0x19e23eac2f7079d 0x18bc31047d782de 0x51e0ae81468fb3 0x1f6e34080cd0d11)) (q (w 0xed23eec22d03d1 0xd2c2bc47df85ae 0x1bb406686e48fc3 0x1f9631785fe8fc7) (w 0x33407e47e78bea 0x16942ed85c48fd3 0x90a2d2c1d7063a 0x1fb606087eb8476))))) (q (q (q (q (w 0x9223f7c2f70031 0x9ec2bb47f1832e 0xe8428f83a88fe7 0x75c2c785a68743) (w 0x169e1c783ae8753 0x1de23fac56103d1 0x31c38147f78f76 0xc5a3edc7db018a)) (q (w 0x7a23fcc315067e 0x131c33747fb83ea 0x1ffe1f684628ffb 0x19da2e7c5e50b9d) (w 0x5e437e48018806 0xb2c3f748038e0e 0x1d140bc87168fdf 0x1d440bc8718900b))) (q (q (w 0x5c40b7871a900f 0x202e23c85769013 0x20360c5818d03a1 0x1842407c6150c25) (w 0x114c3ea48118b96 0x20560fd81e89027 0x160240bc62f0be9 0x14942c048198ab6)) (q (w 0x20762af83f29037 0x18b240fc53d0481 0x160c3df87e58fca 0x1f942bf482189fa) (w 0x13340db81d29047 0x209e4088550904b 0x13f42c985f50959 0x8b40cb81d49053)))) (q (q (q (w 0x20b63be83bc9057 0x17742c985d10c5a 0x74a417c3dd08e6 0x3cc0f480470452) (w 0x20ac40680af0472 0x5bc06281009063 0x1a5c35080189067 0x3a407580e50d43)) (q (w 0x1cb43ce86a4906b 0x1a8a41ac8350d96 0x1e7639486c70f3a 0xaf2417c441105d) (w 0x189a41bc16f0502 0x15542b448398c2a 0x20f60ad84709077 0xec241fc5550acd))) (q (q (w 0x30c080484185ce 0x211616e84a09087 0x1752423c4410775 0x13e22eac6330c2a) (w 0x212624e84a10402 0x13e40fd820103a9 0x9d414281e89097 0x1e263c4856884eb)) (q (w 0x18342e1484d88ea 0x164c2e88846909f 0x43c20e83f28b27 0x214e11c81e890a3) (w 0x14fa42ac4f30939 0x160211ec23d0ac2 0x163c2c648578f76 0x163e11d80b28b1b)))))) (q (q (q (q (q (w 0x11b20ddc18d0375 0x1e1c22386370bc6 0xe7c168849c90b3 0x175e2f285d690b7) (w 0x2fc3f545ad8b5a 0x21762aa85648bcb 0x11ba42fc4e50ac9 0x9f43d447898f12)) (q (w 0x21860af82bd0576 0x189a431c37508e5 0x15941d088658b9a 0x127c25084e305a2) (w 0x111c35243a18a92 0xcec2b248678882 0x16462c885ae90d3 0x1c222d7c1b503d1))) (q (q (w 0x168c0eb486b89ca 0x159443283a28b47 0x170e2e1831c90cb 0x922436c26d03d1) (w 0x9cc0f4486f8326 0x181c30242738506 0x8f61cb823c8507 0x4e2302c1fd0485)) (q (w 0x13d424f487180e6 0x162c2c4800490e7 0x162e20283a28b13 0x21d611082650565) (w 0x11ba43bc389108d 0x164c2ee4879880a 0x21ee0b482b28b27 0x1e6a43ec2e70941)))) (q (q (q (w 0x164c239479b852a 0x21fe22086ee8b27 0x3ea440c05b0139 0x1cc4404883816a) (w 0x221603581009103 0x16b612a85ad077d 0x17aa436c27710d9 0x3842d645eb8c5e)) (q (w 0x208c28a45ad852a 0x14dc0fa82409047 0x15f2443c1fb0aea 0x103c1d1488989fa) (w 0x41c08485a49117 0x18b62f5862c911b 0x1854319488f892a 0x224e41c85ee9123))) (q (q (w 0xf3244ac4570799 0xf4a44bc39508a6 0x14842b24899872e 0x1dec3d983a29137) (w 0x9ec3b8886c913b 0x9bc13e81e8913f 0x9f63ec85f484df 0x122427284af0ace)) (q (w 0x103c41d45f58a8e 0x145430a86028fb3 0x228627284af0bf2 0x17d2451c03d01fd) (w 0x2282452c55509fa 0x912450c48909fa 0x229e0648101004a 0x12b2454c44f0ef1))))) (q (q (q (q (w 0x13f428a48ab89fa 0x10941be8484915b 0x17be30a85ee915f 0x17ea448c8910bf1) (w 0x116424145fb8c0e 0x22ce03088429163 0x159a040c0811119 0x113c357488d89ca)) (q (w 0x181c2f848b58eb2 0x3fc01180fa8be3 0x22de06282488c0f 0x90a45cc2110575) (w 0x20e430948bb8a6e 0x15042aa85510ad2 0x20e63c2860e8c27 0x22f61ed840f0c25))) (q (q (w 0xef245fc7af0aa1 0xe24460c5511072 0x43413148c387b6 0x231e1688310918b) (w 0x1dda464c5d50ef5 0x9412448cb917e 0x20441d148cd8046 0x11c45148118aa2)) (q (w 0x233e27e87489147 0x174624a85eb0ba1 0x1fea2f5c0b50491 0x232445447fb8426) (w 0x12e2464c0e1089e 0x7d412448d1807e 0x1fea469c277057a 0xaf412182490472)))) (q (q (q (w 0x20e641c855091ab 0x230a46bc0cd0761 0x1e8c28c48d98a8a 0x113c46147a38aca) (w 0x236e29d82409187 0x14ec12248dd893e 0x23861c788d691bf 0x12471c3430909)) (q (w 0x114c1e740058b1a 0x1e8e2aa87a28b1b 0x402300c6010a25 0x22c0a748e580ce) (w 0x23a60d1824491cf 0x222a475c489095d 0x15141c483db104e 0x23be17c831691db))) (q (q (w 0x3ca302c6050489 0x3fa004c009000e 0x994437447988f2 0x23c624484b090df) (w 0x23ce27185530af1 0x195a2eac5d50779 0x22f61328279117a 0x9141d882dd034d)) (q (w 0x5ac3d482ba91eb 0x23e6448858291ef 0x222a2fcc6150bf1 0x18562a083db0712) (w 0x7a247dc421075d 0x232a47ec27f04e2 0xe2444e48cb8a82 0x166e2db859a913b))))))) (q (q (q (q (q (q (w 0xb5418e884f0b71 0x14dc26d857485ab 0x9ec15b824311aa 0x221c3fa85768b73) (w 0x3ce11d80f2909f 0x62c01581ff034d 0x142626e850883ff 0xba2181c2cb0605)) (q (w 0x6340de42e98592 0x142e26e850a837b 0x13e227bc4db09ed 0x62c0d344f989b6) (w 0x6960c581a4834f 0x1fea0d4c18b0351 0x3143c147fb8316 0x13c626984f08f07))) (q (q (w 0x6c246ac5310485 0xb0c17641b1830a 0xbbe16182ee85db 0x122a0cac1830329) (w 0x164412448b89ae 0x21de1ec8876904b 0x222a0b6c16d1101 0xa1444348818a92)) (q (w 0x212e26d884a850b 0x2292443c4c11141 0x1514461488b8982 0x1e362a3878c9143) (w 0x17d2432c54910c9 0x16840eb45f58982 0x16862d8825a83af 0xc7212dc5b304b5)))) (q (q (q (w 0x171418e45b18b82 0xc762e3831c8b67 0x14a2245c5e90915 0x18bc2d045298c16) (w 0x96e312825a8b43 0x1662294c6250a51 0x18740eb45998b6e 0x16c630f85b083af)) (q (w 0x16f22cfc60d0b3d 0x183424545b78c1a 0x16ce2ed85b28917 0x622dec73d0031) (w 0xb3400c4327864e 0xb261648018859b 0x622e0c6bf0031 0xb2c00c42bf857e))) (q (q (w 0xb3e16780188597 0x62190c3210031 0x1bac00c432d865a 0x171e39a80188b8b) (w 0x622edc7290031 0x1d0400c45e98e2a 0x183639680188c17 0x6230ec7390031)) (q (w 0x1cc400c461f8cce 0x18be38080188c4b 0x62324c6490031 0x5c19840198d0e) (w 0x199e3618330802f 0xcc2006c00d0661 0x1b7c33340138026 0x16f636f85bc8663))))) (q (q (q (q (w 0xafa2e0c1810b81 0x64416742bf8d82 0xb3e0c4848a8323 0x171a245c6b30b89) (w 0x1b1c2ed45c58da6 0x176e35d85e88b8f 0x18322f4c6e30c15 0x1b5c30e460b8d96)) (q (w 0x187632e861e8c1b 0x18ba30fc6cf0c49 0x190432446258d6e 0x6633e80188c5f) (w 0xed41c982df0599 0x69a320c421075e 0x19261228605004a 0x15da333c5471119))) (q (q (w 0x14d433ec4f7040a 0x1e541d783b5068e 0x4842b246878842 0x166c311813d0cce) (w 0xa5445486390c62 0x4862728555089e 0x20940e881f50351 0x91235fc1b7099a)) (q (w 0x1c2a361c19d0476 0x66c12246d389fa 0x1c0626387088dd7 0x1dea38ac4c70ed1) (w 0xf6c464472987b6 0x19f633e85728e5b 0x1cc62a085430ed1 0x1ec439ac3930591)))) (q (q (q (w 0x150c3844739876a 0x4862a381208e7b 0x20c09e80810281 0xb412040818282) (w 0x9240ff81388283 0x188c44d84928e83 0x13da3cac5470bda 0x7ec3fa488d8402)) (q (w 0x7a23fac57b0aee 0x2062117c22f0456 0x14dc2bc489b887e 0x230e29a83d2914b) (w 0x16041fa85530aed 0x135428a48c988da 0xe5442848ff89a6 0x2ca428c55f08ba))) (q (q (w 0x8ec480c39701da 0x13c2085c0bf0216 0x11ba278c5b30bfa 0x10fc23745b38f76) (w 0xe8a481c3f70bfb 0x17742e587970efa 0x17f2482c46f0bbe 0x111c2c145fd87f6)) (q (w 0xbcc1884907852a 0x242e06883ae9213 0x10a43e7490d885a 0x22ae24488aa921f) (w 0x3400980170bb5 0x144c479857c9223 0x1cc02e80a491e7 0x244e1b8847480e7)))))) (q (q (q (q (q (w 0x1b42148c2910b01 0x24560c181890926 0x4f248bc0ef0fa9 0x246631c813d8b36) (w 0x1cfc48dc4e50921 0x247616082c70e66 0x134c26c85670edd 0x1dbe2aa86668acf)) (q (w 0x9aa48fc74f0e8e 0x117c1e7426b8b6a 0x99c2ac85688b6b 0x151c272885c8ab3) (w 0x82c106857e9243 0xb14160839e8417 0x153417a83cc841b 0x135e26b84929247))) (q (q (w 0x1a4a2f8c5f10c2d 0x1242492c27b04f2 0x14dc2bb49278912 0x1602494c27b048e) (w 0xcf4248492b8aba 0x24be17a84b2925b 0x111423983550af9 0x135e26984d69263)) (q (w 0x1712499c0310591 0x24d600680170026 0x227a49bc38f0f95 0x24ca44fc27b0dc6) (w 0x1c8c48849338316 0x24e62ae857e9223 0x24ee1d88345086d 0xb2a49ec5fb0c2d)))) (q (q (q (w 0x16dc2e1493f802e 0x34009860a9283 0x23d24a1c757002e 0x1e8411d80c10c0a) (w 0x251e1c78922928b 0x1dda4a4c2f5062d 0x12407845b38b66 0x1e224a5c3d1079a)) (q (w 0x170a4a6c4470aaa 0x177221fc445087e 0x62c12047a78f4e 0x9e4124494f831e) (w 0xbc417b893e92a3 0x254e06082ca927f 0xc524aac38f0f41 0x6ea4abc7f905d2))) (q (q (w 0x256625c84b30432 0x256e18b87f90709 0xc3a4aec35d062d 0xec24afc317004e) (w 0x1f0c1d149618182 0x50412147c388de 0xb6c1bf83108283 0xe5c166405d80ba)) (q (w 0x11bc3dd857c85b7 0x258e17483108f77 0x142a238c36b08e1 0x834393496586be) (w 0x6c62cf81b092cf 0xb3201bc03705d9 0xd44256459f85ee 0x138c2b5435586aa))))) (q (q (q (q (w 0x1784407855092d3 0x10d24b6c46f12d7 0x1a6221ac43b0646 0x178c30c443b8886) (w 0x20b24b8c46f12df 0x1fa4b9c29501c2 0x8605080a30042 0x120a43cc3df10f1)) (q (w 0x15543d2497586ee 0x25e6272897789fa 0x4824bdc6230ccd 0x10404a412181c2) (w 0x1fa04ac3690436 0x7e401483490262 0x3fc04a809d0146 0x19c24184850202))) (q (q (w 0x155441140298706 0xe24408409589ca 0x15c245413187b6 0x7e607d80ff0176) (w 0x86e10982850465 0xa4372827b057a 0x402014c6e70b0a 0x208e03088118192)) (q (w 0x113c44e41f983f2 0x103c07586ef07b6 0x31405d867f0916 0x36c2a080b50fc6) (w 0x1f8e372882303f2 0x2514377872d0dd9 0x15c24580b101ca 0x208c0fc87e30202)))) (q (q (q (w 0x1acc01486fb0dca 0x16142dc40298d32 0x227439686fa913b 0x1bbc37289450dda) (w 0x122c05880e50dce 0x3ec080806100ae 0x1a62058c6990d66 0x1b92058c0b10fc6)) (q (w 0x1b9c2c282b704f6 0xa601480b10df6 0x7e407180e70915 0xa601486e51046) (w 0x1b9a058c4771015 0xed2014c02902f2 0x18442a847e38842 0x17cc2e783a69017))) (q (q (w 0x17ce2f6880a874f 0x2342405c0470375 0x15c07f489d807a 0x25f6030810091a3) (w 0x1ee623787b90779 0x13f41ba87c9120d 0x25fe02d81008f93 0x1e143cb87d10779)) (q (w 0x26061ba85188fa3 0x1e0a4c1c0570599 0xec466848b0476 0x5bc419827901f6) (w 0x1b943738985818a 0x39c02d848a930f 0x58c07d810101c6 0x58c07380fe9313)))))))) (q (q (q (q (q (q (q (w 0x3843dc4163809e 0x263627e85829317 0x17743c2879712e5 0x122a4b9c44308de) (w 0x58c4c480c90176 0x263e4b588789313 0x56c34c89890c85 0x3ac07f498982ae)) (q (w 0x264e07087289323 0x92424f826512d1 0x23a647481a30a76 0x111c07d81650d31) (w 0x32447449698176 0x122c0b2860691d3 0x25a622389690d32 0x99413d883b0df5))) (q (q (w 0x32446680fc9077 0x1fae05d87ea932b 0x188c41d89950916 0x10144b488790bbe) (w 0x3f24b4c5451312 0x5940fc499580ae 0xf7c48282950d32 0x25a44ca80b50a8a)) (q (w 0x1eaa0fcc4051312 0x21fc1e78699007e 0x25a40fc843d088e 0x21fc1c487b883f3) (w 0x1e3c37a49698dde 0x9540a081ab0952 0x154427d8525097e 0x203c41d89070b02)))) (q (q (q (w 0x17842c886230f2e 0x21e42f385df0bba 0x122c34c8447052a 0x25a407580e501d2) (w 0xf7c2a281f901b6 0x262437386ed080a 0x1bc437289870cfe 0x9ec37341f98052)) (q (w 0xa541ba882e8953 0x27a417c1750c86 0x1bbc417817f06f2 0x39c07580410d32) (w 0x15c07e810101b6 0x1bc40ff81a703ea 0x4c4c482dd0062 0x24cc20c84290cfe))) (q (q (w 0x8ec46b87b1121a 0x1be412182490a7a 0x7e406680290de2 0x27e37284a90dca) (w 0x122a254c8930ad5 0x3ec45381010076 0x14f41c98243055e 0x12640d3482f819a)) (q (w 0x126612286050a7e 0x11bc2ee87971151 0x1bbc34c83dd0886 0x15c07e80eb01ce) (w 0x3ec01d81008a7f 0x8ec29f848a9077 0x102c4c480cd0932 0xf9c37886fb0cfe))))) (q (q (q (q (w 0x261446b8345086e 0x20bc3d88029013e 0xf9e37281f90dce 0xc408082af0491) (w 0x20bc46b83e7004e 0x1b940fc80cd0dce 0x181401888f487cf 0x14bc29888d7048a)) (q (w 0x7e406686b307ce 0x261433f43e78dca 0x1e240ab84998dce 0x126229fc555088e) (w 0x1bec01486f10816 0x20224cc6e5013e 0x179c291859b0f1a 0x110c1ee846f0f72))) (q (q (w 0x1a64321828d0dde 0x5d415a80db01d6 0x3f433f815302ca 0x26140f588d303ea) (w 0x1b9c37981a700ae 0x235c3d082dd1266 0x90c124853d0476 0x33437b86e90d62)) (q (w 0x1bc437281f907ce 0x126404f86fb0052 0x1a641ee853e83eb 0x3f407580e70dde) (w 0x1e844a2848b00ae 0xa437880cd0d66 0x1bec37281f90a82 0x7d41328499013e)))) (q (q (q (w 0x54c21d87b8813f 0x3f408080db01ce 0x21fc3dc41f580ae 0x229c07e815301b6) (w 0xf740fa848b004a 0xe4c1c782450dde 0x126404f853d070e 0x1bc437281f9019a)) (q (w 0x18140d340258052 0x7d627287a2813f 0x21da15ac5dd08d9 0x123424f43e785d6) (w 0x12661c783d28877 0x197a29fc85708dd 0x151c48d45e7804a 0x1f9428946058912))) (q (q (w 0xeb2321c4fd1112 0xb741d6467f871e 0x1bce210857a8d33 0x1e2624484c10925) (w 0x1ccc26385f31239 0xadc12f87fa8f1b 0x155429447a3857a 0xeb401783ae8fcb)) (q (w 0x210e02f8842905f 0x215e20185490419 0x924121823b1265 0x224e0ac886290ff) (w 0x80415f81a309ed 0x229e12182490476 0x2ec469c0c9057d 0x1bfc13d8579114e)))))) (q (q (q (q (q (w 0x1cfc1f483f10646 0x15042b1878c914f 0x2ac36148f5914e 0x154425f88e9057e) (w 0x173c01286110c52 0x150442b84030b96 0x110c0ab87b88b9f 0x1ec4393462981c2)) (q (w 0x229c47a85cf10af 0x173e37f83ef07d2 0x1bfc2e783df10ad 0x3ea2e7c3e907de) (w 0x208c15f80ab015a 0x173c39781790dfe 0xb0c3cf45cf8cca 0x173c389479f858a))) (q (q (w 0x215e0ce82488b9f 0x45a09ec13d0bb1 0x11fa453c17102ce 0x24ba474c45706ee) (w 0x4f41e048f58a9a 0x12d209ec2c50586 0x1ecc10641bf837e 0x8362a283db0f3e)) (q (w 0xf0600b800d057d 0x836395820d0d3d 0x45a3d9c16501f5 0xf4a486c16f02ca) (w 0xa042bd491b8a9a 0x404056890c92d3 0x1ac07e498581fa 0x26160358984930f)))) (q (q (q (w 0x234a3e5c54d0f95 0x1e8c12448d38156 0x234e46989848f47 0x92411d819b057d) (w 0x234c37f49898486 0x173e38985cf004a 0x1caa469c2dd0761 0x173c3324995871e)) (q (w 0x384221813c8b9f 0x265e17883d2827b 0xadc15e82131029 0xefa40ac73b0d82) (w 0xec21dfc2c50586 0xeba4ccc3af068a 0x1f942e9493b9276 0x266e44286e88fcb))) (q (q (w 0x26761e6804907a1 0xf3a3eac0eb0fa9 0xf5a17ec0ef05fa 0x11c1e9499f81de) (w 0x12443c085129343 0x268e4b283168f03 0x3c45380e7029d 0x269e16e849c934b)) (q (w 0x1c9a4d4c05503a5 0x39c3d549ab8f7a 0x16b40d88594935b 0x564292808509fa) (w 0x4f42c081430a06 0x1a7c0708295120e 0x179c3328059135a 0x110438980030636))))) (q (q (q (q (w 0x175c31b85d90b36 0xf7416282c3108e 0x1a7a001c5cf0206 0xe3c4874085888e) (w 0x15841f8811a827b 0xfb448680fe8287 0x3c17b8057079e 0xaca0d8c71301d6)) (q (w 0x6c4395431b8f52 0xe2e780030cca 0x26141f783e9075d 0x1ccc13d88568363) (w 0xfbe2a085430e7e 0x1c4c2c287f30dfd 0x50c001872f0842 0x12020a1c5cf001e))) (q (q (w 0x26921f8c1790b0a 0x46c009825f0122 0x1a7c1f883e9084a 0x172421e87850f3e) (w 0x1cec16183a50f7a 0x199400782c1058a 0x1e8a048c54507b6 0x24405a86ff04f6)) (q (w 0x199439d858502f2 0x50c39787270e26 0xada048c0030b9e 0xa042bd881504be) (w 0x5c421387130b0a 0x246001872f0122 0x19920a1c5850e25 0x116408b40918122)))) (q (q (q (w 0x14d44ce425f87da 0x238c2bd45258a56 0x4c213825d0286 0x115c12f88a7023a) (w 0x3c39d83ed08b2 0x24439586650faa 0x246001872f0b9e 0x26aa0a1c459122d)) (q (w 0x1caa12fc0b5019a 0xfb606d80eb077e 0x5e408080cd0dfd 0x20cc37f459580ae) (w 0x39c10645ad80ae 0x1a1420780ff01d6 0x15c2ca87270b5a 0xb64188420d82f2))) (q (q (w 0x834332459586fa 0x1cbc048873f0e26 0x4d2001c5cf0006 0x1c4a048c17304f2) (w 0xed2106c66502f2 0x173e06685ad85ba 0x2ec11d83970165 0x204c00940b381ca)) (q (w 0x59c34f45d787aa 0xf022ecc79f0cca 0x85c15d43c18026 0x1cec1e0479f839e) (w 0x1ef61be83108783 0x3ac17b85950bad 0x133c374459580ae 0xfb405a80f88fab))))))) (q (q (q (q (q (q (w 0x172c3c283a50bb2 0xb0416286110c1e 0x3fc02381d08bb3 0x1f54014820d033a) (w 0x81c27c402980ae 0x204c46f84a29027 0x20563ea83189027 0x10541f948a786ee)) (q (w 0xcc25088130a66 0x114c15f80c90346 0xf0400180b3072a 0x204e3ea8029114e) (w 0x1284471c19d0dd1 0xc544098303091a 0x204e01488a70faa 0x204e409837d1029))) (q (q (w 0x2ec11d88e30489 0xa440982e1057e 0x204e1c988d28053 0xa6014806b0dd1) (w 0x199240ac48d0941 0x266c33240298052 0x116c23f48a7841a 0x238e229881c88b7)) (q (w 0x229e45380cd0cc9 0x15e407a812d01ad 0x3c292847f079e 0x4b623c857281af) (w 0x15c07583d30a56 0xd1c17b80d70cca 0xbc174834506fa 0x199206bc029114e)))) (q (q (q (w 0xbc06b82bf0176 0xbdc3de85d681af 0x2ec15f805701d6 0x35c23cc73b0192) (w 0x17642a840d78cca 0x150c263866507b6 0xd1409645d78e66 0xba41e78535068e)) (q (w 0x11e417b80eb01ae 0xafc02b85d70e56 0x1c9c33280bb0192 0xe9a06bc029114e) (w 0x35c39f891d081e 0x2d433280c50d0a 0x131c2a182c1058a 0x229c39380290e66))) (q (q (w 0x7e410688848053 0xa63328029114e 0xc5a06bc5850fe5 0x14d42b9412d80d6) (w 0x83619f8343075a 0xcfe2a682f50975 0x1192014c0290dfd 0x130445543a782ce)) (q (w 0x175e10284f888f3 0x19222ecc3970f95 0x20e41f6464980d6 0x6cc0e980fd097e) (w 0x65c02a81e90452 0xfbc12489890472 0x1bfc066827b0486 0x1cec36086e90e26))))) (q (q (q (q (w 0x3ac4c443ed8cca 0x1ac066827b01fa 0x199401287130dfe 0x1ef61ae8310804b) (w 0x20e607583cf00ae 0x229e07580e5057d 0xfb41ee80250e55 0x2102012c0290e5e)) (q (w 0x15c15f43ed8196 0x22ae1c9858e9083 0x243602a805f057d 0x36c33287e90dfd) (w 0x1fa4455890c8fd3 0x334374800301b6 0x11ba3f4c6650dfe 0x17740ab88ab8886))) (q (q (w 0x38c34287850d3e 0x163c3c183dd077e 0x2cc1c9823b0e56 0x334014872f0006) (w 0x12fc2e8458f8cca 0x1cac0e983dd077e 0xafc39982290366 0x66c0ce886d114e)) (q (w 0x1b0412282430326 0x1cbc16382c10e76 0x1746332890d0052 0xb141ee87e5077d) (w 0x1504014872f058e 0x255445343bf846a 0x15042e883bf0e56 0x163c06680250e7e)))) (q (q (q (w 0xfd438986ff0fd2 0x243407e86650dd2 0x1bfc06687e90b1e 0xfd433286e90e26) (w 0x594042846e804b 0x1c4c2ef866502a6 0xb141fa839f0b96 0x1c9c1ef85450582)) (q (w 0x216014872f004a 0x16e406488a701fd 0x2cc48687130d82 0x1e1416188470e56) (w 0x1ba400186ff0b92 0xb0416283f5073e 0x9439383df0a8a 0x21433280290e5e))) (q (q (w 0x1cdc0ce843a810b 0x15b426384c50e66 0x1ba42a88085097e 0xe7c2e586110dfe) (w 0x151416082c507ea 0x1cbc012872707be 0x215c3c640858052 0x21421a8279018a)) (q (w 0xf7c37487130dfe 0x1cbc01287270a8a 0x4d2012c6650052 0x742042c16f018a) (w 0x67439b83bf836e 0xafc1ef878d098a 0x2ec0648727121a 0x1cbc39f8541019a)))))) (q (q (q (q (q (w 0x10ee33284bf0052 0x215c2c7c4c70e65 0x1b0c48645d18876 0x10ec2c7819d03aa) (w 0x1b042e8886d0452 0x1c4c33284bf0e76 0x173c332443b8dd2 0x209c1cf458f804a)) (q (w 0xb0416283df0806 0x1746014872f0a82 0x94122853d0f61 0x12540c98665019a) (w 0xb0416386110bda 0x15042a8858f0e66 0x1cfc21d85d10e4e 0xf744ca87b08b1f))) (q (q (w 0x10ec2e887270b1e 0x9433280290e5e 0x97a21dc6ff0e7e 0x110433282c10586) (w 0x97e014872f0dfe 0x1ccc2c7c4c70aa1 0x183c12f885707de 0x1bfc13d88470f0a)) (q (w 0xb1416186e90e26 0xa439783dd0876 0xb1606685a684bf 0x3ac4c4827b0e25) (w 0x2cc374890d01fa 0x1cac37f843b0006 0x1c4a1f7c66504be 0x19940018287010a)))) (q (q (q (w 0x174637f843b004a 0xbdc4ab84bf0aa1 0x24341f780c9057e 0x259c2e586110dd2) (w 0xf7c2e88685080a 0x1bfc05982c50e4e 0x1cbc00187330a86 0x1cac01286650052)) (q (w 0xb7433f400384be 0x1cbc1ef872707df 0x97c39580250052 0xb1437f40298006) (w 0x9433285450e4e 0x12822e8c25f0e56 0x9ec0fc819d11b6 0x10ec33283ef0faa))) (q (q (w 0x9412f872b0006 0x183a012c6ff0e26 0x1cdc26285511052 0x9417088a70f96) (w 0x174433282c70586 0x97c39580030052 0x15c4ae83ce804b 0x229c15f893f0782)) (q (w 0x1cec36082e105b2 0xe5c33280030faa 0x97c3958025072a 0xc5403088408053) (w 0x127427983c105e2 0x14e41cb83950052 0x1cac00187d5004a 0xe332843b04be))))) (q (q (q (q (w 0x1b0a012c39507a1 0x2f440940298176 0x97e21083ac83f3 0x118a15fc0cd0489) (w 0x10f423f43c18646 0x11fe03580fe8877 0x171a2e8c64901f9 0xb6a324c0bb0192)) (q (w 0x15341e783d10602 0x199610a850a85b7 0x19fe0ce82390481 0xba2342c2290fb9) (w 0x24da34fc02f0756 0xa4c2d246c18a9a 0xa1c3414293851e 0x13942f984908d87))) (q (q (w 0x5c30e45f38a86 0x1ba633a800d0026 0x1cae20a839511c5 0x1cbe1bb837d0025) (w 0x1b12399c41f0f9d 0x34c375473791ae 0x1cfe49e84ae8dd7 0x1e3605d80c90b81)) (q (w 0x1cfe27e873f0aa1 0x1f3e21284f70ae9 0x1a1442782610cfe 0xaf415b82850452) (w 0x1ac435c827b02f2 0x21fa130c6db0302 0x6d40db82750f1a 0x12343eac1d10942)))) (q (q (q (w 0x9842c286b88fbb 0x1a140da81ce84c3 0x1b540ce867f03d2 0x60427a84c50d62) (w 0x1f9625f827b0db6 0xada130c2610cb5 0xa143d447e982ca 0x6040b282bd056e)) (q (w 0x234a413c27b0db6 0x3942e04829871e 0x1b04420c95501d6 0xf7c364865b0d8a) (w 0x3344c346c187ba 0x1ac432d83df0d8a 0x1b440668856909f 0x196c2a285430d8a))) (q (q (w 0x210436248a78d62 0xf741ef884f0d92 0x6743ee48418aa2 0x1ac436a86d100d6) (w 0x60425f84c5098e 0x6743ea47dd8db6 0x132436d818100d6 0x13f448347d5891a)) (q (w 0x18e42a886c10daa 0x1b342d585910c1e 0x9ec45387dd04c2 0x196c35c88270d2a) (w 0x36c14a82548b57 0x1b340c38185109e 0x1ae4413869504c2 0x24522d5c5ab0cb6))))))))) (q (q (q (q (q (q (q (q (w 0x13f428786d50faa 0xa5422389071192 0x17b441386950d62 0x178c30787970c22) (w 0x1b342d585510c32 0x229c32d87dd04c2 0x23722d5c6b904f6 0x214a360c19d099e)) (q (w 0x6041248243032e 0x123449747d58db6 0x6240c2873e8fbb 0x6dc3c687d48e7f) (w 0x21dc36447d5836a 0x3343c686c50602 0x1e3c25d824305d6 0x1b12413c2610d9a))) (q (q (w 0x33425b86c907ce 0x209c121852d0a9a 0x1ac43ea84cd0f1e 0xf9e13086cd0cb6) (w 0xf9a3c7c15b10c5 0x9ec307878509f6 0x1cfc36a85510d72 0x145c1ba863e87cf)) (q (w 0x18fe35882210462 0x1f542668197039d 0x6043d4865b0d62 0x241c34a827b0db6) (w 0xf9c31f860f0f2e 0x154430b82830d72 0x984366873f0daa 0xacc0b2865a8e7f)))) (q (q (q (w 0x241c34a863f0e7e 0xa0c35c827b07ce 0x154430786170f2e 0x229a1f3c2610d9a) (w 0xf9e35c83e704f6 0x1b0231fc0c90491 0x131c35886d10fca 0xf9e1f386b904f6)) (q (w 0x3f42b780eb10fd 0x238403582c5019a 0xf7c364865b0d8a 0xf9c35885ab07ba) (w 0x12ba130c2610d9a 0xe2429443e791f2 0x15be0c481870a92 0x15f22d5c0cd0201))) (q (q (w 0x170239fc5550882 0x3ec08080e500be 0x1fdc43c47d582f2 0x54c0bc867b0d9a) (w 0x255441188330d8a 0x10f434a85c100c2 0xf3407480eb01ca 0x98437082f50f96)) (q (w 0x4a2e0c6b90a9a 0x15c1e787f906ce 0x21b4121878d01d6 0x60425984b90432) (w 0x14f435c854d0db6 0xbd42e083950a72 0x170426686b08b83 0x17c62f889148b83))))) (q (q (q (q (w 0x22122e0c5c10cb5 0x1a560bc867b819a 0xf6c36686c50cb6 0x25123f2c6b907ba) (w 0xd1c42547f78726 0xc6a413c49f0942 0x17c42a8431b82ca 0x150436884c709ca)) (q (w 0x170436486b10fca 0x209a2e0c2610dc2 0x1ac2e0848d033a 0x98432d86b1099a) (w 0x17c6136867e8b83 0x133c0ea806b0cb5 0x1ae42f88685033a 0x60635886db0302))) (q (q (w 0x98437085411081 0x1b540c086d10986 0x1ac236dc65b0b82 0x1b4426185510fca) (w 0x15042e086d50302 0x1e323f2c2610dc2 0x5e407f810101d6 0x196c35c86db0d9a)) (q (w 0x1f52413c7e50d92 0x1b2441380550f1a 0x1ac436d86cd0fca 0x14a2358c6b90cb6) (w 0x16ec2d885570716 0xedc47086c505da 0x1b6435e8001030e 0xb4448a84ef0cb6)))) (q (q (q (w 0x60c30885ed092a 0xd5c13086e10a82 0x183c40b84b1095e 0x1b4426181890d62) (w 0x6142e086d50302 0x9842aa86e08003 0x15bc1c38736830b 0x436481850a52)) (q (w 0x18442f6849505a2 0x1b44261865b0d62 0x15042e086d50302 0x60c0c382610dc2) (w 0x13da000c6b50312 0x244a0c0c34b040e 0x110423641838802 0x61e1ae8484830b))) (q (q (w 0x17620c4c05f0201 0xb1c167426181ca 0xb3e1a2869e858f 0x23c21c5c0cd0c91) (w 0x130c47544b18986 0x8361a0820c89df 0x1fda042c2790109 0x1c35f456f802a)) (q (w 0x176606687388b83 0x1e7a278c4d309e1 0x131c2f946498452 0x196e2a0896c8be7) (w 0x12de25b852d0975 0x4c225dc0590b81 0xbc4ab41318a8a 0x2a444c45c1862a)))))) (q (q (q (q (q (w 0x6060c081388d3f 0x24d2358c3470af5 0xd0c27b46b58ece 0xf441b087fe8d73) (w 0x25bc23a436187a6 0x34c4a946bd8aa2 0x46a362c3af0d7f 0x46e0a7815102ba)) (q (w 0x172c2068869073d 0x165c05b414f8c46 0x25fa05bc0010b12 0x2ec07d41518192) (w 0x27c15f458981ca 0x5e4080409f819a 0x1bac29e87a08b2f 0xb2421b83b28d93))) (q (q (w 0x1aa2366c321065a 0x147c2a187531316 0x11bc2f0880f0aa2 0x113c14a882c8bc3) (w 0x1b563cb86d181c2 0x232a36cc60f0f0a 0x73236dc44f052a 0x15043cd46e18366)) (q (w 0x6c43b180b30ea2 0x90c1fa826504f6 0x334007823b0bb2 0x19ec0b286a70d9e) (w 0x18b42c141b18d92 0x122427e86eb892a 0x12fc16888250eba 0x64c2a183b10d0a)))) (q (q (q (w 0x1d6c29e82391062 0x1d8442b82430492 0x3ac3a8844f0d9e 0x19ec0b286a7052a) (w 0x187c066805501fa 0x1d6a39bc6c90362 0x1d8c0e6819d0242 0x54c39b827b0556)) (q (w 0x594353816f0d1a 0x3ac3a880470cf6 0x187c066805501fa 0x1e220d8c6c90362) (w 0x71c08044a98952 0x74a39cc2ab0e6f 0x1e36066873900d6 0x7a23cfc30312b5))) (q (q (w 0xcbc02a86850dc2 0x14f411d893b0d9a 0x9ec1368279031e 0x334124824504ee) (w 0xb3436646e18d92 0x7a40da879e8d9b 0x39449d832f0652 0x9ec13686cd0726)) (q (w 0x70c0cb818b0d92 0x11c08081751066 0x33437081c101fa 0x21fc47080f28387) (w 0x59402381c30486 0x3340e0810101fa 0xdd44bc41c18dc2 0x1d4c3ac87550c9a))))) (q (q (q (q (w 0x54c43385e107ba 0x70e398816502ea 0xdd427287950c01 0x13943ca46018c9a) (w 0x18041ee85510c22 0x209425f81c28c03 0x24ec19786851062 0x1ec41fa82390362)) (q (w 0x20ec0b2816f033a 0xb2402a80fd01d6 0x90c11d853d0762 0x334370818b0d92) (w 0x1d543e4864c8387 0x12fc2f083dd0d4a 0x219c15889a9104a 0x13dc07581c30aea))) (q (q (w 0x54c0ba816501fa 0xb241fa883b00aa 0x8ec4cc83b10f62 0x33412185370a7a) (w 0x6740c581b10d92 0x70e0e086e1032e 0x7a430084fb043d 0x1cc43a987570eb2)) (q (w 0x110c1ba863c8c03 0x18041ee85e10d7a 0xf7446044438e62 0x1a2c20587588bc3) (w 0x1ec41c388670bc2 0x104398844307ea 0x64c0c581b101d6 0x1ce413c826d032e)))) (q (q (q (w 0x54c25f819d04f6 0x404150816502ea 0x1e340e580fd01b6 0x33437081c10386) (w 0xca404984428bc3 0xfd41c980e51276 0xa842f085d90d9a 0x3f40a9817502ca)) (q (w 0x1e3425f81cb0202 0x9ec13682790e72 0x6740cb81c10386 0x6c4370818b0326) (w 0x18ba049c0cd0d92 0x194c009800d002e 0x61e0c384808363 0x144c28b81f109e1))) (q (q (w 0x11c02583ce8383 0xec01f83ce8387 0xcec27485a48397 0xa8600084950926) (w 0xcee2a682f5112d 0x110e003805312c5 0x179a278c5bf05dd 0x11342d245bf88fe)) (q (w 0x11ba2ecc0010892 0x1219bc473066e 0x404040058002 0xea600083a88103) (w 0x75a2d1c0010b45 0x42d241d78002 0x600082928b4b 0xf9a149c4c90fb9))))))) (q (q (q (q (q (q (w 0x178624484fd0982 0x187a300c05501fd 0x1d8400b800d0026 0x18f6002831c8c5f) (w 0x904466823b0c39 0x1b361ee88468d93 0xc421a2c3450d61 0x81409c46b18682)) (q (w 0x6342d746e1840e 0x70c0e587c0831b 0xd4c28945af81d6 0x183c3cb85010afa) (w 0x12e21a9c6170506 0x1ce62a681b70602 0x1f2053c0a7016d 0xbc08040b7840e))) (q (q (w 0xb7c06583b48f1b 0x250c26488f48f3f 0xcac19284dd07b6 0x15d23e4c4df065e) (w 0x269a3eac4db09c2 0x1f7626f84db0992 0x19d406687370491 0x14f446b47378df2)) (q (w 0x33441d824310fe 0x13740e481be8fcb 0x12c25941bf89be 0x12d626f84dd096a) (w 0x1c3c14f82a50e6d 0xc9405d86e88e6f 0xbba3fbc32f0656 0x1eaa177c5c30b6e)))) (q (q (q (w 0x16f433a80e700ae 0x504121829d0fee 0x1c3c14f81e703c6 0x31447686908fef) (w 0x6fc0d347ff816a 0x1ffc37441bf83ba 0xb1c24781bf0492 0x1124294814f0b86)) (q (w 0xcbc19583250712 0x1c253873b09a2 0x1e5c2bf83590c22 0x15542a285510c1e) (w 0x6fe25a84bf1196 0x6fc4a18301133d 0x78c465829d087a 0xcbc195832503ce))) (q (q (w 0x1d3425a84bf051a 0x1c3c29e82350e6e 0x138414f85750ee2 0x1fdc29884db054e) (w 0x250c07587ca837f 0xc940df83db0cea 0x1cdc3a6832f0656 0x19d20dfc7f70a7a)) (q (w 0x233440842359046 0xcac19286e9058f 0x6fc2de829f065e 0xa9438787f70476) (w 0xd66074829c837f 0x78c26187d30df1 0x1ffc3a644b583ce 0x71c0d344d1819a))))) (q (q (q (q (w 0x130c26882490202 0xcac19281dd0d6a 0x1f543b882c7065e 0xa7c0df876b054e) (w 0x2bc2de41a7854a 0x2be41d80fb0486 0x134425f84b5093d 0x137c26d81a7015e)) (q (w 0xa9c3ea8771058e 0x6fc3b582a5053e 0x3fc02a86f8815f 0x250c2c485bd01d6) (w 0xcac19282c7015e 0x2be14f82a5065e 0x69e07f80a90201 0x1af2057c0af0e1d))) (q (q (w 0x15543c841bf86ea 0x137c26d89a6838f 0x25627e8094853f 0xcac19280af0dd1) (w 0x101435e40af865e 0x9ec2ba42a582b6 0x13842a087710e1e 0x1f943a642c789b6)) (q (w 0x16f225ac3df0cea 0x14a60d380ff01d6 0x16f2276c4ed0b49 0x227c3ea4737817a) (w 0x27a39dc1e30ee2 0x32c2cb409f8f42 0x227c387479180c2 0x136c0f184e10aea)))) (q (q (q (w 0x15143a645758ee2 0x1c3c25a80930aa2 0xdd43df8603101e 0xab415885850c5e) (w 0x88426286750aea 0xcbc19582310362 0x1dc437c84fd064a 0x120c0b98438896b)) (q (w 0x1d84267829f08fa 0x13941b583750ece 0x222445687bf087a 0x183c30b87970506) (w 0x158c27e832f064a 0x210c145429f8aaa 0x5e429482b71046 0x19d44a1876100d6))) (q (q (w 0x79c0ee83db07be 0xa2e197832b064a 0xcac192867b0dd1 0x24a21cc70f065e) (w 0x19d438784838d2a 0xa7c2a8828b0e9a 0x6c42a084c50ac6 0xc94197832b0462)) (q (w 0x12d411080af0df2 0xf6c2948942815f 0x10e4387874d046a 0x1ac197832b064a) (w 0x6c605782b10df2 0xc64024802f0b79 0x221418b81a701fe 0xdac3b384cf00d6)))))) (q (q (q (q (q (w 0xa0c45687bf09ca 0x150427e85510c2e 0x1be411081b1098a 0x1ba405782b1096a) (w 0x2be197832b064a 0x13c20d8c4cd0465 0xc943744005800a 0x163a11ac32f0656)) (q (w 0x24c37c428b8a86 0x1dc4387874d0b0a 0x15442a082c70a8a 0x1f4c387429f846a) (w 0x136c24f81e703c6 0x12fc37c876709be 0x3da14fc28b053e 0x3741de42b18186))) (q (q (w 0x2ec06485bc81bb 0x124022811a858f 0x38c07d4045801e 0x208c16580bb0237) (w 0x1c3c11a81650dbe 0x1ac03382328657 0x7743c882cb034e 0x8d40bc81e30dbe)) (q (w 0x10e41ee87608873 0xf6c3a644398eae 0xa7a21cc7570872 0x1ab43ab84390db2) (w 0x2bc3b582f50656 0xcae057876b05f2 0x1fc11983830139 0x33406380410976)))) (q (q (q (w 0x1d840bc859701fe 0x774003805707ba 0x1f7411a832503c6 0x12da21cc0af0ed6) (w 0x1ac03381bb0362 0x5e43c885bd034e 0x13740ee83dd0ec2 0x1dac195823503c6)) (q (w 0x202a21cc439015e 0x12f425983d3038a 0x10e43ab854d071e 0x1dac26f81e309ba) (w 0x1be221cc32b015e 0x12d625e84b3038a 0x2bc3b584df09ba 0xfd43d844bb8656))) (q (q (w 0x227c2aa85410ad2 0x14bc298824304ca 0x184406686230976 0x78c21c829f0e1e) (w 0x1f6444f4439846a 0x15e43b844bb84ca 0x2d41d1861507ea 0x15141c484bb0486)) (q (w 0x15343c187570d22 0x136c0f184e10a62 0x1614219857889e3 0xc9427087710e76) (w 0x12d2270c4db065e 0x18442e5862309e2 0x137c26e829f0e1e 0xcac057876b046a))))) (q (q (q (q (w 0x1d5a11ac4390e9a 0x6ea14fc54d07b6 0x1d840d883830886 0x12cc0e283df0f92) (w 0x1d3411a829f097a 0x2bc3b5832b0872 0xc940f184dd03ba 0x2f407e40af89be)) (q (w 0x2bc39141b181ca 0x1d9c3e9849e815f 0x137c26d81e703c6 0x7161c7825e8377) (w 0xe7a0eec0cb0e6d 0x130404a423587ea 0x17c0cd81d0812b 0xc9607483ce853f))) (q (q (w 0x2682195c5310481 0xf6423744398096 0x172c42d44438806 0x16f40278528896b) (w 0x136e0ba858902a2 0x169226ec2790d21 0x1ab226fc4e909ce 0x6ec37c44f1888e)) (q (w 0x1114282857c8a53 0x163e2aa88888aeb 0x180e3b885850e75 0x19d20a7c389029d) (w 0x109c4b444d189a2 0x15416346158b0a 0x19ee33a80fb01fe 0x221234ac05f0b2d)))) (q (q (q (w 0x180c33a817909a2 0xb1c0c485bc89a3 0x1d5c33d858901d6 0x19d4391817909a2) (w 0xb1e3b0870f0bce 0xb1c25f84c70a51 0x31407d42c78e1e 0x222429084ae89a3)) (q (w 0x24c3a6452989fa 0x1be42dec72311b2 0x11042338675049a 0x36c07d4603858e) (w 0x138446c80c50db3 0x24c0b2889f0e9a 0x180c46586f90e46 0x119c33a81e30e1e))) (q (q (w 0x1386163844107ba 0x38437c85bd0e1d 0x19d422084e10d5a 0xac2270c2c708ce) (w 0x137415945bd80be 0xb1c057815302b6 0x194a26ec2c710c6 0x18642f184dd09b6)) (q (w 0x1d342a283df0aa2 0xb1c23386f90126 0x19d439184e10eae 0x5bc43c869089b7) (w 0x19ec163867502a6 0xb1c23380930e9a 0x18642f183590cea 0x1d342a283df0aa2)))))))) (q (q (q (q (q (q (q (w 0x78c26d86f90126 0xb1c233867503ce 0x1c3c39184e10eae 0x261c0ee867486b3) (w 0x1ab40b282b283bb 0x2bc0f184470976 0x19d42a28359058e 0xd6427882c6815f)) (q (w 0x1c8c0b7847e8977 0x1be226dc6750df2 0x59414e44dd8cf6 0x19d40f381e309ba) (w 0x15443088623015e 0x1a4416383df0a8a 0x2be387872309b6 0xa6a0eec1dd0ce9))) (q (q (w 0x77402a80450f56 0x1d341e784470d5a 0x79c0f186f9015e 0x1d5c1638675065e) (w 0x1161ac843d09c2 0x1d5c02280e90975 0x6ea022c67509c2 0x1be402284bf098e)) (q (w 0xd405340458e1e 0xb4c496839e815f 0x77613d86c28377 0x5ce0af81730d4d) (w 0x78e06282790e81 0x79e13d85850579 0x79a0f1c16f03c5 0x1574148429b82f2)))) (q (q (q (w 0xa76147892a8523 0xe7c1dd801d015d 0x184430785cb0f0a 0xe242a2855111b2) (w 0x1272057c00307b6 0x1140f442c78a66 0xcbe02287a883d3 0x9ca1acc04510c1)) (q (w 0x1144244273808a 0x136e022886c8977 0x1fea137c04504dd 0x11447b44dd808a) (w 0x13c602288fc89c3 0x3213ac04504e9 0x1143fa400d808a 0x8be022822e8c07))) (q (q (w 0x5a009c0450025 0x11449f4017808a 0x165602285948ca7 0x1a1233ac0450f45) (w 0x114397467b808a 0xc6e022831a8d0b 0x1962022c0450319 0x6363da866d02d6)) (q (w 0x1a460b781790d19 0xaca356c4030261 0x3431246c38442 0x1e54437856a8dbf) (w 0x9ae0eb826a8ad7 0x13da37cc0bb0bb5 0x4e42bc834b0dc2 0x1c3e266830e8dc3))))) (q (q (q (q (w 0x154430886230ad5 0x5ac33c456b89ca 0x1b7a0b9c1730d1a 0xaca36fc0170026) (w 0xaea391c32f0cf6 0x5943eb472f8cf6 0xc6c0cc81d48e6f 0x17c42b087ce8637)) (q (w 0x8a4142867b0c06 0x20520f3c27b03ce 0x5c4442473b8996 0x1d360b388848e83) (w 0x1d5e0c7818b0489 0x13da3b0c4890929 0x4e42bc807500ee 0x125e272849680eb))) (q (q (w 0x1d9e39b815d0d39 0x92429b819d00e9 0x110a03ac2870486 0x110e1ed854512d6) (w 0x178c237815301f5 0x15440988619016a 0x236406d83db0a8a 0x1a0c3b384d08ed7)) (q (w 0x5c00980188ecf 0x33c30e4771801a 0x1ae23cac657017e 0x1ac18a8311099e) (w 0x1e8e1c283108d73 0x110c05781230c25 0x2be22083db0806 0xacc31d815310c5)))) (q (q (q (w 0x23c0d9804d00a2 0x19ec0f4861d065e 0x8e411d81970336 0x19dc13d82430492) (w 0x198c4c98659015e 0x179c05a865d0cc2 0x178c22088d901b6 0x1e1442382eb0c32)) (q (w 0xe242a285510c1e 0x14dc3f0404d87b6 0x90c03a819700f6 0x1d63ba82490272) (w 0x19c44c682530a51 0x1e5402c8315099a 0x1964492815f00ea 0x198433186770cae))) (q (q (w 0xb441fa84051326 0x1341d283a30d5a 0x205c3cb884705d6 0x184430785cb0f0a) (w 0xe2422088d90aa2 0x1362f383db0a8a 0x64c42f839d092d 0x151442b82490cde)) (q (w 0x17b42aa88bd016a 0x15142a886110c46 0x198c2f3807587b6 0x534020814a815f) (w 0x4e608687228247 0x9e40488249032e 0x4e419781228123 0x71c41286708247)))))) (q (q (q (q (q (w 0x48c0f5822d0002 0x1dd404880bf0c3a 0x197432c865704f2 0x1342f381730cda) (w 0x1134224844f087a 0x183c3cb8555029e 0xfd41d282c111da 0x172c1c480af0746)) (q (w 0xf6c2a285510c22 0x4e409a40018cc6 0x600086608123 0x1ea057c0a90c49) (w 0x4cc15983490462 0x24609c832f0122 0x19dc0a5c58503cd 0x6340a6c66d0cba))) (q (q (w 0x179c026844f0002 0x2282000c6610cc6 0x5340c6814f81c2 0x179c0268075029b) (w 0x182425582ee80eb 0xb0401a835704a2 0x1e5c1d283bb0afa 0x10341fe85cb0f0a)) (q (w 0x4c446c86110c1e 0xe242aa88cb0aa2 0x1fca098c3db0a8a 0x5320b9c27b1176) (w 0x1342f380750262 0x633086630002 0x110422787b51109 0x1eda03ac0b5009b)))) (q (q (q (w 0x19e40a6c05501ce 0x31405d80c90032 0x113c22088ed009a 0x19ec0ea407580ea) (w 0x79e0ce85f1099e 0x113c353814d0c3d 0x13406480bb0882 0x22d40a685e883d7)) (q (w 0x113c3da83b70296 0x32405d80750882 0x253a026c1eb009a 0x1d402681df113e) (w 0x3da026c0010bce 0x1a7203ac05501ce 0x1104227871b0e9a 0x176c073847e83bf))) (q (q (w 0x59c0ef80bb0192 0x179c026871b0d3a 0x13622784410002 0x200c0efc8850bcd) (w 0x7ae02684410002 0xaf4128c22d065d 0x19ec27042538fd2 0x94c13f82710693)) (q (w 0x53431243578b0a 0x23b434080c30172 0xd5c38881eb016a 0x1c1c40186fd0d36) (w 0x1104227804d0d6e 0x264a026c0010bce 0x101430787370f0a 0xf6c2a2876b0aa2))))) (q (q (q (q (w 0x5340a787b4829b 0x7ae07088d8829b 0x536026814d0001 0x2ec06486010031) (w 0x101406d84d101f6 0x23621cec76b11b2 0x1340a683a58db2 0x36c07f43fd8002)) (q (w 0xe7430f805511b2 0x36c30085e8873b 0x110e4a7814a881b 0xe74221840d11b1) (w 0x6cc02a81cc873b 0x8fc37185e90cf6 0xe7413d826d113e 0x2d405d80c90262))) (q (q (w 0x42f3814d07fa 0x3843b3414d809a 0x1dac46c840501b6 0x7ac34e423f8e36) (w 0x1daa0f5c23f02ce 0x7ac000423f880a 0x11fa0a6c14d009a 0x179c0a688d901b6)) (q (w 0x1a020a6c04d0002 0x1bf4401816f047e 0x402683a503d7 0x1804312439d829a) (w 0x1a0406d80c30172 0x7ac383823f11b2 0x1341ce85e70002 0x53c34d423f829a)))) (q (q (q (w 0x4c4388823f06ae 0x1bf40f5839d016a 0x4026814d0d6e 0x59c1ab40018bce) (w 0x4c62818514809b 0x159c13286c311fd 0x1d7c390816b0296 0x15fc3558441051a)) (q (w 0x1e5c14186d10afa 0x183c30b86230f0a 0x136436e85510c22 0x1bdc1ed854509aa) (w 0x6000870d0002 0x9aa0a6c0c50e81 0x13f41f3414f83e6 0x8fe0cc887283d7))) (q (q (w 0x9e43ba87f10121 0x22da135c0c50123 0x21cc0f44357850e 0xe9626683be873b) (w 0x17020a5c1790295 0xe721dfc4cd05f2 0x84413a867f11b6 0x133c1cec1d103aa)) (q (w 0x9221f3c19d00d6 0x11f2139c0c504e6 0xc8c1a18485074e 0xe9e33e8573063e) (w 0xe760ce880d0739 0x1452098c20b0261 0x1641d2420b83da 0xc7c174877e874b))))))) (q (q (q (q (q (q (w 0x12dc10a866512ca 0x1640db882505f2 0x8e40cb81e8842b 0x175a1fec2430492) (w 0x6b4257440d85b2 0x13ac276444989fe 0x12ae0718624889b 0x1bf2150c5210541)) (q (w 0x1892268c6810502 0xcaa26ac8b3034e 0x109436f44d9833a 0xb8425244e1882a) (w 0x1282276c4cf033e 0x8440de44ff8a5a 0x8460ea81d1037b 0x48e11682ad0245))) (q (q (w 0x4da2b3c2210a2d 0x4de11682ad0272 0x21921b2c3650621 0xe242aa873f0a1e) (w 0x1e5c2ef846d0806 0xe241d185c90b96 0x11d22e4c4410806 0x103c32b447586ea)) (q (w 0x182612785e08c03 0xc8c20e807b026d 0x4e40a3836908c2 0x8b411882a70246) (w 0x5bc2de82810636 0x48e04581e880f7 0x9fc138832f0e5d 0x180a09bc16504a6)))) (q (q (q (w 0x4e641b82810452 0x13cc16c82c70ae5 0x38c07385da828f 0x3842ea890684a7) (w 0x94415b42c78882 0x180a128c16b057a 0x15c37c44618426 0x208c12980ff01f6)) (q (w 0x7f60fe81a48b7b 0x16e60b780c50b71 0xa82158c0610561 0x160c2c085030a02) (w 0x15c07b42918522 0xa86202862881ef 0x2406c84270271 0x4e6442847f034e))) (q (q (w 0x109e17081a30941 0x220a2eac0470971 0x19ec0e9467981b6 0x131c3ad467f901a) (w 0x1ab6035880c8d57 0x180c0ac83f51315 0x180e11882290c8a 0x180c41b82a10d01)) (q (w 0x180e09b869b0712 0x180c38388030271 0x4dc035869b089e 0x4e61db83990cc2) (w 0x8fc33d8045039d 0x180e24685f1033a 0x131c35482a10d1d 0x16e435582a18712))))) (q (q (q (q (w 0x180c3fe814b026e 0x197209cc4bf0272 0x179c09c86d98d5a 0x19fa09cc001097e) (w 0x9ec022866100d6 0x179c09c827f04e2 0x1d7209cc001097e 0x52c09b83e70542)) (q (w 0x1b5c38585b90dea 0x4e600081390ce2 0xa86170819f0e75 0x1b643fe86030cc1) (w 0x16e600084bf0bce 0x12d203dc0e700f5 0x4d42e983f50ada 0x3ec06d80ad0e52))) (q (q (w 0x2e62a283890172 0x12dc34d84fb058d 0x189417c81b700f6 0xe241db816f0172) (w 0x1c1c220848d00d6 0x1f0a03dc2a10b0a 0x19140ad87b90cf2 0xe240b2831b0462)) (q (w 0x1a6a05cc707080a 0x1a0420280b90c52 0x1c1c035844100f6 0x151425f83890e02) (w 0x131c2e2407b8b0a 0x50412182150176 0x11433f40b9897e 0x20ac05c8239042b)))) (q (q (q (w 0x16e403d860300d6 0x179c36c81390732 0x1c2a03dc001097e 0x2e6035876503ce) (w 0x12fc36c8671098e 0x74c0358660858f 0xab4138827b008a 0x179c163807b04fe)) (q (w 0x1ee09c8001097e 0x14a209cc06b0429 0x210ac8170f2e 0x1ab435942c7898a) (w 0x1ee163807a8637 0x1d9225ac4f70af1 0x1ec37e4529898a 0x16e616c88548adb))) (q (q (w 0x1b9c35d83e70cc5 0x174e263871d07cf 0x15b21dfc059077d 0x1ee03d80010ba6) (w 0x15b62b983430cf9 0x12e22e9c0c310e1 0xd2c05b467985fe 0xa4e2a68292816f)) (q (w 0x22b21a5c54110b9 0xc05346ad898a 0x161618004814f 0x125a36ec54310bd) (w 0x133409c44978a8e 0x1b9e22388928273 0xb521fec94f07f9 0xb0c17742c18582)))))) (q (q (q (q (w 0xb56269844c8587 0x180a177c4d309bd 0x152c0dd444d8996 0x2060aa80808377) (w 0xeba0aac5430ad5 0x34421682430a7a 0x9ec221442d850e 0x2460af80908887)) (q (w 0x552135c16f04d5 0x10541d34155898e 0x13f400244df8abe 0xddc00640058a02) (w 0x9d41fe456b86fa 0x116e1bb845a87fb 0x1ea301c2f90595 0x130c338407b87b6))) (q (q (w 0x131c29444c38cde 0x1bd6263868e8a53 0x12aa37bc4c50e15 0x157c33e44ab81ce) (w 0x24c429186cc8df3 0x1324422435186a2 0xd7405146cd891a 0xadc23082bc8e47)) (q (w 0x12340cf887c88c3 0x1cbe45786e88e53 0xcc400980170591 0x1b7a171c2e705c6) (w 0x37239bc4190852 0x161423040dd871a 0x132c24d8648871b 0xe4426f857304be)))) (q (q (q (w 0x61c27884650abe 0x161402683f1071a 0x1c1c21086fd1006 0x19841db85e70d6e) (w 0x14bc298809e809b 0x10641c883ac813f 0xfc636c86b2871b 0xeb2232c1970481)) (q (w 0x9ec120449b8a6a 0x4b2324c18b031e 0x9ec26c412d899a 0x4c16483ac89b3) (w 0x32c05e820d0662 0x1a1c24284df0a6a 0x8362108179074e 0x12f20c3c179030d))) (q (w 0x6e628381b905fe 0x1fcc0ce85370481 0xddc23e42ff84f6 0x10840c3820c874f) (w 0x41b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,67),(2,499938592508919812),(4,117658348609669),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,515044718053547161499015979150),(18,1108007568822427798),(20,1031423831812808851),(27,1468220762757849127),(34,1040433780048076967),(38,9335092949921024442455),(46,112713230590085),(57,7674638256169058181253),(58,6235720160275651002503),(61,16979255381),(64,389300641935232441916208542080267184160785),(66,8117436686676624883865),(72,58337349278957948676317332),(73,8265100717857529208985),(74,563006585048645680),(79,9113718510237695410329),(83,126113435359428612),(87,810730956054904964),(88,9335178524913900683425),(89,968373436022988947),(91,130302598054029),(92,69520355832251037168484452),(107,9335178524913699397813),(110,1540282755513507859),(121,7896021713497137275014),(123,720660063086346375),(133,968373436358566035),(141,720663361822556307),(144,4612140929820655869981),(145,6862963503626974273679),(148,837758051981418645),(150,1040445876420812953),(152,14094969864054427680815),(155,77380587377125211902304409),(156,8523265059048020844697),(158,139102651064525),(160,103366241173637),(161,123709487833223),(163,9445872504003733717197),(165,76472859994752709825937561),(166,1013409433303359641),(167,4021867623168180863004),(168,815239503753126021),(170,6678387956153964003416),(177,87421443252359),(182,7674552683927042113669),(185,9445872497404247711892),(192,71637267518359673010102420),(193,12986944725439595782176),(194,12986944727638820446288),(195,9445746396615620960409),(196,761196308224704645),(198,106113677393950),(200,124804368744580),(202,160531650748420),(210,810742502202318980),(211,87971199082632),(212,1026919682631049348),(216,968391028141875336),(220,9076838540037728886919),(221,7221379649562506723196548432937037),(222,126455716831366),(223,35062686128491324948873233),(224,61147003097275227364555517762478899266),(225,122060220457095),(226,1139534415213011140),(227,210015110357054),(229,122060220211335),(235,1751958533056086060),(238,139100905971740),(239,10738671764),(241,68916889154720540321357977),(243,8449478080004202184840),(244,102266259734690),(245,3837386691975584399398),(250,37783211976012155083948080),(252,125908376821907),(254,851279296895164548),(255,125355601207437),(261,13577299093589848334373),(262,633901773084934051233405608089),(264,8560325171035266678918),(266,1860043827621642278),(269,77380587368124610724036752),(279,869296994543485073),(282,102766848650590000463364164),(286,9335160511064610136211),(287,9335097462319832473769),(296,77379554359467529997664415),(297,864778549898436740),(301,126035017979635242799349786),(303,1139534415078768836),(304,127008022667411),(309,58337349278957948676317337),(311,869298643609600157),(313,6678505071188846551193),(314,1139514621721690274),(318,3121511),(321,3481969),(322,1153060604975915181),(325,25233760344),(328,4259926914285800568226618286384573345859665951),(329,130857387729111),(333,9335065917328211706009),(334,25636356155),(335,8560104494653659881605),(336,127008962322565),(338,287233524764582917936613924881),(344,720662262310944901),(346,15200554017583746711632),(351,959366238378950809),(352,32040223973969267557703684),(353,32040297760945562395926534),(354,990910129817165977),(355,6912925781),(356,887298196832829572),(357,896305396087570564),(358,950348591616016516),(359,125359158239381),(362,37782953658532082238308398),(365,8523395679379461947524),(369,1031444175731146949),(372,1026937276964839556),(374,1468220762757849094),(375,32946955232168386186657838),(382,999917328669073543),(383,77380587539282838114705577),(385,1035945575865442438),(397,15570591897),(398,15053020595190753755202),(400,923326993851793540),(402,999917328065093785),(403,932334193106534532),(405,135802303979684),(406,986377388634980484),(407,869299742987010207),(408,119860593524899),(411,12986944728738331992096),(413,127008694296791),(415,1071984270166909094),(418,1153060606586691772),(420,633893309312749000191349375135),(421,208915598770268),(424,7748752081749331651427074465980448),(425,1697924136976580687),(426,13208337187768711651407),(427,1139510222534189209),(428,9445602257235269116061),(432,74357203016034095333597334),(434,936862535101046920),(453,815235655193903188),(454,139102919499972),(462,9335097462316812542088),(464,38552257109160264874569080884609851412),(466,127004935749767),(467,1153045214564942031),(468,1842030525603495980),(479,8523422699328428482695),(480,1008928925903593630),(487,122060220711062),(490,123709488226454),(499,139103590416565),(502,1031441426750316677),(503,125908847091925),(504,1900707),(510,9334867748498441519252),(518,1135037413594800317),(531,1044961022799421573),(534,139102516584605),(538,1135030266232471708),(540,1108003719927357575),(541,1013430876397371487),(543,14610298741271156064322),(545,9335065917328211648672),(548,1612345848116297775),(550,76473081517817778801025186),(557,1013430876330262687),(560,77380587498735597725696160),(562,846776247694762153),(568,12987449133546267705376),(570,12986944727638819995665),(572,196819494412358),(575,92919471218838),(577,959372835650085017),(581,92368775725188),(587,13134644787616005259300),(588,1108003720128938134),(589,138003474981060),(596,309520072655074539185241554980),(597,810735354369990788),(600,1612345298226036774),(602,76473782489603825087250604),(603,1071984270166769830),(605,9298203974172413624516),(609,126459139260521),(616,139100905963548),(618,6641548528797749411974),(619,13134604256868827963428),(620,9335165016312028504233),(621,869298644079460514),(622,105015844151461),(624,1139534415615606964),(630,129757741392005),(631,1612349146651205670),(632,1139516821281816738),(635,130307430383788),(636,138554371571884),(639,1112516666678870180),(644,16040902862),(645,16040706222),(658,138003609215111),(660,15436906601),(671,36875816589985437895344160),(684,14020088509750529450013),(691,1657421977034227792),(693,123709689569413),(694,9445872513899271258321),(695,117110136438931),(698,1720442134777831503),(708,968373436425642131),(709,841834289141892124979079913492),(710,1013430327111630998),(711,210015110357086),(712,3547447),(713,240188780625143532341844033568),(714,1031448024155627655),(715,1013416029299310728),(716,3547421),(717,3547423),(719,7933050320628762165380),(720,124826092160020613624643610),(721,1783483730447679532),(722,262470492037476332793191841836),(723,120960709206164),(725,959366237170901128),(726,125908847075476),(727,999917325045055623),(728,14499618272979467206722),(729,37782510954696409776373792),(730,968387732626989206),(731,3252551),(732,1139538264443338957),(734,864790644996169881),(735,10738671766),(736,8560316187477793742984),(737,14610298737421724516418),(738,1026900988382969956),(739,954843394345042004),(740,37783211944479810531270676),(741,3416405),(742,3449173),(743,1031445275242569881),(744,8412530547010913353876),(745,66497856775238581711151237),(746,74357498236005667501695111),(747,138554371571901),(748,262472003526792244406432153644),(749,105562915258500),(752,463926293265104934),(753,3514721),(754,103366241001619),(755,168),(756,1134987379439861884),(757,103366241058837),(758,3416421),(759,3449189),(760,1031430430090764457),(761,563005485335904324),(762,37783433363963737478234150),(764,3449191),(765,3481959),(766,12986944727089064181789),(768,702645113142878293),(769,1040440926202380420),(770,13134644787616139747396),(771,87971199107205),(772,463926293265104919),(773,963850593599782998),(774,1035908187637710950),(777,563007134200692796),(778,1139540463197888669),(782,83572682702980),(783,1008886589873487968),(785,3416445),(786,98965845491844),(788,29319845722928921511714845),(790,3137893),(791,1008926177124515936),(798,262470492037476332790507159556),(799,846776246755074181),(800,9335065928322052685958),(801,4501491999926404235344),(804,139101174407331),(809,8043748802220791185540),(813,37782769222625340372484128),(818,16040706225),(819,1711436586065633340),(826,77378373745324965554774164),(828,74357498236005668105797767),(829,869296994543542434),(830,9445872513899271258316),(831,8560158547195238596744),(834,123709689569415),(840,869283249036984348),(842,8301904120816382148741),(844,125908847075538),(847,1108003719121903763),(848,711649014467035166),(853,125359358812256),(854,202317388111920),(856,995408230879887496),(858,1026940575633997924),(860,8744648511428230455449),(862,35062686128491324949266464),(863,7859209291242790887558),(864,1062975418758766761),(865,869299194304921649),(866,66498779337645340180627590),(868,6936791013417500614790),(870,127008962683044),(872,1720563080050171935),(873,15436513391),(874,1860174668498657311),(876,15570641059),(877,563007133932249119),(878,1711436586065633372),(879,119860593524916),(880,626473226154834526316784754836),(883,1585320401054195729),(884,119860593524888),(885,2353031892268034546526051921018916),(889,9445872506202488479932),(890,125354795409436),(891,15436513385),(892,9445872501804106473676),(896,15302295657),(903,1040445876421034153),(906,138553766936681),(913,67405252188283597323616392),(916,8560329707623531487365),(917,1139534415481462938),(918,68725315903519),(919,77380587521267340965839000),(920,16913301621),(921,123709354033357),(922,7859263343234412232836),(923,1139532216055480500),(924,8560329705974398263431),(926,15302295669),(927,1720443784515035223),(939,12148039828),(944,107598678058758090038738980),(951,208915598712892),(952,981897982155915292),(953,123159665344601),(954,846776247090651269),(955,210015110283326),(956,210015110283295),(957,12617996333166656921622),(958,210013029818430),(960,287235338559212775893325447236),(961,869294245831483545),(962,3383639),(963,210015110307871),(964,13134604257418516668452),(965,2535603292888878138225496202870816),(966,887297097790980229),(967,12986944728738331598865),(968,1013427027099984005),(969,138003474981012),(970,815235105438089244),(971,3383679),(972,3137917),(973,4612208486567536721951),(974,7822108621017824526366),(975,120960574496901),(976,117112082702469),(977,67707446875820790908059784),(978,309521886338983395354844299344),(979,194071185047614),(981,869282149525799048),(982,13208364209916567396422),(983,3137913),(984,990909030104211609),(985,869282149525799060),(986,869283249036984350),(989,36876296218843253006073888),(990,1004416529646256264),(992,7932847631706153353351),(994,1062975421309026473),(995,9076843046387410722982),(997,127008023134358),(998,210015110414430),(1000,15237560095721581633618),(1005,84122639433756),(1007,120960574922900),(1009,1139534415078654100),(1010,959370086870941849),(1011,3023207),(1013,103366240968851),(1014,117110606307475),(1015,968383332164452484),(1017,9445872513898734166197),(1020,127557107761288),(1022,15302066281),(1024,1134990675491397717),(1025,98966852280416),(1026,954851641957023828),(1027,963858841211764822),(1028,88521223381088),(1031,3449209),(1033,125908376780947),(1035,3383655),(1036,210013029883966),(1037,210013029646387),(1038,9335052421375286984858),(1039,116011094679716),(1040,463922444034883632),(1041,99516540985477),(1042,127005405552775),(1044,125908511531156),(1045,8560158544446727987336),(1047,120960574963845),(1049,869294244422164616),(1050,689133764974657566),(1051,9445872482559699689625),(1052,7933032305682778628231),(1053,87971199090823),(1054,106389051217826614903808017),(1055,1711436585663037500),(1058,1044961022799683748),(1061,9298226493818341236872),(1062,2535603292888472287334577115463712),(1064,1139531116677685405),(1067,1031427680908943508),(1068,4612122918174683955231),(1073,12986944728738331623441),(1075,117658348167263),(1077,125356406186093),(1082,869299192425062449),(1083,1540284404713824326),(1084,12986944728738130296861),(1085,7121298999746992791697),(1086,8560320698775009263749),(1087,887312492832915590),(1088,102763306749625409193877524),(1090,92919471218836),(1091,563006585048530982),(1092,210014909030494),(1093,563006585048629286),(1094,130307430383781),(1095,115758927341155737255051300),(1096,3137895),(1098,9076811512392852299974),(1099,1108009218089869510),(1101,210013231210558),(1102,9076843046387410083975),(1105,91819959591047),(1106,1139540462862303411),(1108,210015110225951),(1109,106389051208817217095598111),(1111,1153060607928934560),(1112,9445746393866908729503),(1113,87971467567237),(1116,9445602264932722991264),(1119,210564262199384),(1121,1130538760830238870),(1122,75564874335441879278280861),(1123,114362497957957),(1125,563007134334910526),(1126,103366240837765),(1127,126458065182804),(1128,87971199107207),(1129,125908377288852),(1130,135802303979668),(1131,959382182505652377),(1133,124807187701924),(1135,124806717800596),(1136,968391031027835033),(1138,87971199090833),(1139,67102393539577835217404049),(1140,1013430876867518624),(1143,1044962121102721159),(1145,7748791668936527646585113314836560),(1146,1071984270166999255),(1149,1139534415078768788),(1152,7932901679850289528979),(1153,12986944727089064615968),(1154,2352999702804366491168060356165652),(1155,210014103674911),(1156,936862535100989575),(1157,990909030104211613),(1159,139102516822221),(1160,119860593524928),(1163,122060220391559),(1164,115758115495227372037423126),(1165,1040449725517054102),(1167,14020660528483909926972),(1168,208915598712924),(1169,127008492937426),(1170,869298644079050780),(1171,107598678076773038438522948),(1172,77380587498735597255950484),(1177,108312969494662),(1180,210014103388219),(1181,76170591758968490734878868),(1184,12064648055249806393410),(1185,981902380337037398),(1187,127008492937429),(1188,1044962121573073032),(1189,74357129229057800495366290),(1190,309520072249196622818757050399),(1192,869294244891959444),(1194,118211795656837),(1195,8560316187477793636484),(1196,74357498236005667501834374),(1199,127557309087877),(1200,959382182505652371),(1207,3088737),(1208,13909281932424078098464),(1209,3579082729849721454623),(1210,1153045214564835488),(1211,37783211994028203599167568),(1212,37783211976013255199653968),(1213,1878069772278341692),(1214,87971199090821),(1216,13577290084191100600337),(1217,7785255666367503343748),(1219,92919001432212),(1222,210013633888318),(1223,287233524764609941183981158429),(1224,968361891083649159),(1227,1108003719927685270),(1228,117112082899092),(1230,1108007568553951367),(1233,1076487867579351176),(1236,8560081976655523029127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690801,get4 s2690801 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690801 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ec23284f70de5 0x1216210867d0a6e 0x260a26fc3310599 0x1e7c1d780f90726) (w 0x39c07182c88a0f 0x141e3cf8507076a 0x80e05082030041 0x8233ec0cd0769)) (q (w 0x9c4278822f011a 0x218c31d408d84fe 0x195c0ad863a8d0f 0x7760ee84d08de7) (w 0x15da268c0670631 0x6e4009449b8936 0xf741a884728373 0x178c30787970f0a))) (q (q (w 0xd416143518c32 0xed2161c3bb077a 0x133c18c4473818e 0x183a39dc2dd00d6) (w 0xef428f85510daa 0x1b561ee80e181c2 0x1cf42a180930e39 0x33412980fc8e83)) (q (w 0x1a7437e806b0f3e 0x69c073862484a7 0x1ac3cf81650f56 0x1b5412980930d36) (w 0x1e142f1846f07ea 0xf74233860f0c32 0xbac2c946d58bce 0x133c39d831506d6)))) (q (q (q (w 0x147c3a082dd00d6 0xf7423386d50aa2 0x39c34d45938bce 0x32c3ed862502ae) (w 0x221407f81a7019a 0x1ec2c9815300d6 0x14e42dc45938bce 0x164e22085928dab)) (q (w 0xa344c6877d0585 0x1a1c0b482310566 0x1e5c2f183370bfa 0xf74307861906a2) (w 0x19c219bc4410ce6 0x934127844d03d6 0x147c2a183bd0cde 0x196419b85510a3a))) (q (q (w 0x110432e83dd01c2 0x79a070c66104f6 0x15442a1866f00d2 0x1e142ee860f0d0e) (w 0x1984216865701c2 0xf74331865d0882 0xad2070c5930bce 0x19c42bc821507ea)) (q (w 0x6ac0db836b040e 0x21c0e680a30136 0x30429b861d00a2 0xff40cb846501a6) (w 0x19641598299065e 0x195c37981570462 0x1104330827b085a 0x179c1ee86630cba))))) (q (q (q (q (w 0x14607081530b26 0x21e26782dd0625 0x154204dc4cf0739 0x133c42240e18a86) (w 0x856262805083d7 0x7e416e86030629 0x1c04126c72900d6 0x1c2c02885e7097e)) (q (w 0x14425f85e70db2 0x1c7210ac2150cc2 0x1aec25f84c7049a 0x1b340c5824c8533) (w 0x19c4049871e849b 0xa660498298856b 0x1974331844d0ff9 0x14426282b50532))) (q (q (w 0x14610a84670bce 0x243a10ac4c50ce1 0xd6c18180130daa 0x1ac39d838d062a) (w 0x34166429985ba 0xc4e262871e856b 0x83219bc4c70e39 0x24c383420d8b0a)) (q (w 0x14433680510e36 0x64c37543518bce 0x14f416882bf052a 0x94c3d8867d089e) (w 0x150c24484fd0dfa 0x179c1db820d0e3a 0x83629483510842 0x121413d82d70935)))) (q (q (q (w 0x198c2c2866104a7 0x179c1a88421041a 0xe7632486b6841b 0x94e2c2842104a5) (w 0xa621dec0d30c39 0xedc2f3820d099e 0x198c2c282fe8533 0x108414c866107fb)) (q (w 0x83610685e706a2 0x179c38f814b0e15 0x19c436b80510eba 0x8c443d420d841a) (w 0x834028804c8533 0x15e44468246809b 0x19040dc827480a3 0x13dc1a283b28373))) (q (q (w 0x35c2bd82010a6a 0x10842c2827b1252 0x1aec0dc805081af 0x14f429c839105ae) (w 0x1f8c06b852f0a6a 0x2092028c42111f6 0x12dc18b83770cca 0x176c17c81b700b2)) (q (w 0x94c02880c101a6 0x1341a8820d099a 0xb9c25140518bce 0x6dc33c40d38346) (w 0xe4c1c882cd05c6 0x123447d87e30a5e 0x3343ab84cb0e52 0x35c21083fc81af)))))) (q (q (q (q (q (w 0x1441a885e7009a 0x75c2d4404d841a 0x35e40c829080a3 0x6e617a84cd0971) (w 0x452106c2171171 0x514056825d0256 0x1a642b640ad8aee 0x4561c884150abe)) (q (w 0x1ec10bc04d0cd1 0x62c0d1832c84a7 0xc14183802509fe 0x15b438c8143079e) (w 0x44423e816704a6 0x5840898289028a 0x15cc102848102d6 0x5162af84150aee))) (q (q (w 0x94c0a2872b0e31 0x1054240816b02ce 0x97409480fc828b 0x2b41e783090aee) (w 0x11f40a2855f0e56 0x119c40384150902 0x19aa056c4150902 0x1fcc330412980f6)) (q (w 0x11f41c1848102f6 0x5ec095857682f7 0x157c05681290e56 0x105403d81450902) (w 0x1c5c0268718815b 0x119c40286688257 0x105423e81150902 0x1ec38240ad815a)))) (q (q (q (w 0x1ec2e341158e06 0xbc41e64145809a 0x81622b83a682f7 0x5ea046c2810119) (w 0x115c4ba417b88ae 0x2b622980ac84a7 0x179c03582290399 0x8362c28179041a)) (q (w 0x8b406c86b90c29 0xaf42f388850886 0xb2412f865309e2 0x4c00b8331059a) (w 0x94c05688af001a 0x36212ec58502f2 0x22142218229106e 0xada144c1790b0a))) (q (q (w 0x69414d827b09ba 0x7640f0820d0512 0xb34164825f04ba 0x3400980170662) (w 0x16144578253015a 0x76630e81a582f2 0x179a0f0c5450e05 0xc5c174820d899e)) (q (w 0x115c21081cb0622 0x7643428013040a 0x9762c280ad0ca6 0x94c1ea816b01e1) (w 0x69412e80110662 0x179a12ec585015a 0xaac0d4825f839a 0xd1416c827f04f6))))) (q (q (q (q (w 0xdf401d80470622 0xee17b8585115e 0x15cc13fc52b1185 0xa4602c85e68513) (w 0x109414483470622 0xec17b837d0b0a 0xee0d2825d0c3a 0x97601d800701e1)) (q (w 0xf3c1e983eb08c5 0x1c1400087da8513 0xec41f28436857b 0x19c32242e3876a) (w 0x9dc136834885cf 0xf32128c5e704a2 0xf32184c5310a7a 0x1c621a2c2cb059a))) (q (q (w 0x4ae09583498002 0xd4603d804d0e89 0x456382804d0229 0xe0e17685b70b45) (w 0x176a1d3c2d909f1 0xece00a80110016 0xfae0c5818f057d 0xff62a283df0b15)) (q (w 0xfc218dc4bf0635 0x71a1f8c001097e 0xfc441a844d852a 0x63c0c582bf0d8e) (w 0x17121f8c00b0cba 0x133c20784818dba 0x1acc0a686d90032 0x203c2a883df0d9e)))) (q (q (q (w 0x5431886330c46 0x1b1c2a280110016 0x63c0c5865d057e 0x5e42df418b8aaa) (w 0x122a0c7c65d0766 0x1a5c15fc16508fe 0xfc40c786cf0f0e 0x4400583b30316)) (q (w 0x1adc32e831b002a 0x62e1d9839d0dc6 0x89a0c7c8bf0f99 0xa3c49c405180a2) (w 0xbb64a082ec844f 0xde25780370959 0x122a18dc4cd0915 0xecc0c586d70272))) (q (q (w 0x2c0f281db0cba 0xed200ac011002a 0x5ac45841db8846 0x71c2a6860c83cb) (w 0xedc14a8834873b 0xa5415f86a08767 0xc8419683271222 0x142a15fc3b3002a)) (q (w 0xece25c84b30432 0xda15fc2bf0c39 0x15341a243b58b6e 0x1ddc0e3843d0c1a) (w 0x542b486210f2e 0xfc62a08555057e 0xfd420783ad0b8d 0x9e42f4801907e2))))))) (q (q (q (q (q (q (w 0xb34164826504f6 0xc8419683271222 0x5343744019802a 0x12ec35a414d8bce) (w 0x1dc21f8c4bf098e 0xeb42e3840f029a 0xc9c16682c907ea 0x17a400a8321065a)) (q (w 0xcac0ce8480829b 0x71c31885e70c46 0xb2c1e6854d0c1a 0x6415f8015059a) (w 0x12060a685e90aaa 0x1ad4251819d0bcd 0x188c2b286dd09c6 0x120421e87770c62))) (q (q (w 0xb241968191029a 0xafc00a8321064e 0x5362f485410aaa 0xf7c37488e10b8d) (w 0xf343cb839c8903 0x232c2a8843d0c1e 0xb2c0a6862f0902 0x17a42a082bf059a)) (q (w 0xb24193832107e2 0x5360c88015065a 0xcb419381d91221 0x7660a680150642) (w 0x13ec2a6831b0965 0x6444c685830c1a 0xafe00a82bf0596 0x14c421984650969)))) (q (q (q (w 0x238413584d90a56 0x1a84374848b068a 0xb2415f843d088e 0x18bc0a680191222) (w 0xcb4190832703b2 0x15141c5414d802a 0x183426286e90aa2 0x120400c854d11aa)) (q (w 0xc9c19081d90c5e 0x203c00a832d0592 0x183200cc14d0c66 0x64425f84c50766) (w 0x9ae00a83270596 0x15142e388e10c39 0x120400c826b0aa2 0xc9c19081d90c5e))) (q (q (w 0x203c00a832d0592 0x66312814d0c66 0x42e388d70c39 0xb240c8814507e2) (w 0xcb400c8943059a 0x189400a8321064e 0x9a409885a48033 0x51620883ff04ce)) (q (w 0x26720a6c4571339 0x32c1d841d988a6 0x3941f6819084cf 0x14e429683d1133a) (w 0xd4c0a286668323 0x188c27285550696 0xa0c30787970c22 0x13c30541458c2e))))) (q (q (q (q (w 0x1174012404f80b6 0x9a63de83ce80b7 0x9ae1b18367079d 0x225215fc5d512b1) (w 0x472166c54d05f6 0xe4c4b0411d87d2 0xb601681888637 0x99a190c4530049)) (q (w 0x31c0ed426785be 0xc641be884a83b7 0xeba196c2e109da 0x175a1b1c3930182) (w 0x1542f3439d84f6 0xebc013873487a3 0x108c0ed883b0202 0xd741c2402782e2))) (q (q (w 0x194c178800c83b7 0x189411e804487db 0x1ce42a6823f0372 0x1b9437b848d0542) (w 0x1b7a0dcc4bf0e02 0x8f61f1835d0682 0x8fe1c0837b0dbd 0x15543bc87990db9)) (q (w 0x71a1f1c43d0703 0x4944bd43f18c5a 0x15543bc81210c62 0x9e063802687ff) (w 0x31e07580e50c49 0x5b2208c4470701 0x5b6030837906ca 0x16c421f855b1111)))) (q (q (q (w 0x168a1b2c5bb0b6e 0x3b41a243b5876a 0x6a21a2c2db01de 0x74416e81a9845a) (w 0x124023831503a6 0x1e4407f81a70c4a 0x119c330806b1006 0x81610286de887f)) (q (w 0x95c1b784e90705 0x19ec28b85150c8a 0x1c3435b82210462 0x1ab40f6878884af) (w 0x1c0a1b7c54309d2 0xe041fa84030f3e 0x3a4063869b088e 0x55c255869a8707))) (q (q (w 0x119638187db0196 0x1c2a240c4c1124d 0x121617582f508f2 0x1e5c1b2c365006d) (w 0x8f4187448b902e 0xf3a24dc94705ea 0x8f40318059015e 0x1bda02cc30f062a)) (q (w 0x12fc16e83ef0936 0x126e3cf80c6815f 0xf4a057c0af0e01 0x189406a8301018e) (w 0xc9434d40d58a9a 0x7aa192c1590cc2 0x1cf40f08191033e 0xf3c06386e50d7a)))))) (q (q (q (q (q (w 0x133c02c8828833f 0x1af439e81e105ba 0x16608a83f50bce 0x1c0c063838f04cd) (w 0x1641ef83cf0cc2 0x1c1c0dc8645064a 0x8f41b5837706f2 0x3fa0f5c35b022a)) (q (w 0x19140748149012e 0x54c0ab815b0d36 0x8f41fa836b0d7a 0x1a040f083e9022a) (w 0xf7c1a086df083a 0x138438387370e06 0x6e408a409783d6 0x25e33080970293))) (q (q (w 0x1dec00e8035014d 0x1e141d1839f0776 0x11b42ef85dd0b96 0x1bda053c3890882) (w 0x1c1434d80e90f96 0xfd41b580a710b2 0x1c1c1ef87110a82 0x10c41f28661023e)) (q (w 0x1c0c04b84350682 0x6e606c8884814f 0x1984035832d034e 0x1b7c3728701082e) (w 0x12fc04b834106ee 0x1b7a053c0a708f6 0x12ea0f5c3770676 0x12fc38082dd091a)))) (q (q (q (w 0x1bdc05380970682 0x18642f18184814f 0x1c1c133c3dd0aa2 0xdac36f83770747) (w 0x1c442a0834107ea 0x251c38280a7012e 0x104c1d143bb847a 0xdac4a387050776)) (q (w 0x29c2a0823d07ea 0x1c221d1c0970e22 0xf941e643bb89da 0x10c42a6823d05ea) (w 0x438281eb012e 0xd0405383a30e06 0x31c18383ce8747 0x20a40c880cb0976))) (q (q (w 0x6461a0823d05ba 0xdac0c889790e11 0x25c388854107ea 0x1c0c1d1870b014e) (w 0xf741ef86610e0a 0x104c1bb86de8323 0xfa60c887070682 0x1c242f382e10f89)) (q (w 0x14b44bb84e309ca 0x15042c683cd018e 0xeec2f343cd8e16 0x31c4bb84e309ca) (w 0x16fc1ddc70b0a82 0x1c0c00087050cc2 0x644383847b07d2 0x25c38883f506d6))))) (q (q (q (q (w 0x21aa0c8c3a3014e 0x188c1a584e3093a 0x9429685510c22 0x216438340258a82) (w 0xc1c1dd802487d3 0xdac35b83ed060a 0x1c441a0823d07ea 0x6441d180a7012e)) (q (w 0x1b7c1f283cc804b 0x941a0836b06ee 0x1c4405383a3047a 0x1a6c1f483f5012e) (w 0xdac01283cf01d2 0x25c388823d07ea 0x1762012c6610322 0x222427585170446))) (q (q (w 0x8fc36985590c8a 0x1c1c21184130d02 0xa0c1a581f3030a 0x185c31187970bc6) (w 0x1544308860f0c32 0x438185550c26 0x1c2c0c880250e0a 0x1c442a080a70746)) (q (w 0xdac38686ff012e 0xdd441e402587ea 0x8840e986e4812f 0xdac2f088210356) (w 0x117434d82950e16 0xb5c186830b0dbe 0xf3c21e835d075a 0xfbc24d87090f96)))) (q (q (q (w 0x1bf2053c38f004a 0x11e40c981cd04ae 0x17b42fc8283092a 0x18d40d581ad035e) (w 0x26342f086310c66 0x29c18882d10da6 0x1cf405783b700d6 0x646384870b0912)) (q (w 0x6b63308295078e 0x11b438181c50e0d 0x45419c833505a6 0x1c3a0e2c2d10e22) (w 0x1b9428c836b090a 0xb440e285a503da 0x140436982ef0922 0x1c3437f80d70a06))) (q (q (w 0x156c2908583053a 0x1c4408a82950b02 0x183c40b86110bda 0x185c14186190bc6) (w 0x1f2a0e2c7790aa2 0x117c36f41ed818e 0x7416041f388ba 0x3a40f988e68447)) (q (w 0x1af40ab869b0cc2 0x1c1c1c283df080a 0x13c415181dd0b0a 0x157c2bc8573055e) (w 0x45435b83290646 0x8f6012836b0dfa 0x185c14186d30381 0x1af42a8840107ee)))))))) (q (q (q (q (q (q (q (w 0x191438383df064a 0xd7c1bc83770526 0x1b7c1f6834f06ba 0x123c0a486b70dfe) (w 0xfbc0f0870306d6 0x8fe2b18115004a 0x15e41ef82a503b9 0xdfc29987070c8a)) (q (w 0x8f411f85b906fa 0x784381836b0292 0x8f608a802507de 0x95e27d82930da5) (w 0x185c3cb828311e6 0x1a6c22385510c1e 0x52434081dd10a2 0xfbc38183df03c2))) (q (q (w 0x1f2c36942a3822a 0x1a6c330851301d2 0x1af430b81570506 0x10140a481150aa2) (w 0x78438183df0546 0xb0608a839507de 0xb0438385850159 0x8f42718343047e)) (q (w 0x1bf408a836b004a 0x2b40a38204804b 0x7020a3c1150b0a 0x7cc19281831206) (w 0x1bfc1ba86e70d36 0x95c1ef848f0292 0x24ca0c1c563022a 0x127424f80ed01de)))) (q (q (q (w 0x14ac299853507ae 0xcbc36141c18af2 0x70427184f50a2a 0x1adc0f98169011a) (w 0x154430b8283022a 0x234483869a811b 0x191412b860f0f2e 0x185c141834f0306)) (q (w 0xf7c2a886190bc6 0x51c38381e10292 0x4541f787030dfa 0x1adc36f83ed004a) (w 0x1a433f408d822a 0x13f425780790356 0x7f40cc828104e2 0x129401585790e16))) (q (q (w 0xd342998487091a 0x205c27985b905b2 0x1c1c1ef85510c1e 0x7840a48703028e) (w 0x80a015c11507de 0x1e611581690116 0x1a6c0ab844710f1 0xa0427881dd00f2)) (q (w 0x154430c85e30d6e 0x7840a4870307be 0x1e637e811507de 0x207401081130245) (w 0x1a6c0f9885102d2 0x95c28a8221120e 0x1e42bc84e309ea 0xa0c30787970d6e))))) (q (q (q (q (w 0x1c0c1ef85510c2e 0x1bf41f781e10292 0x862af8115072a 0x19141ba82a50545) (w 0xf7c015808d0042 0x1c0c0f081470e0e 0x1bf40a4811507de 0x3a43d54021804a)) (q (w 0x191434d80670057 0x1af40ad81570cc2 0x4541fa86fd0292 0xf7c0f0841d0d02) (w 0x1e601084190e06 0xf7c1fe8223073d 0xbd424683b28117 0x95c01b870b0a9a))) (q (q (w 0xca40a48115076e 0x1c341f085b10b76 0x205c04585270dfe 0x183c1b8836d0b96) (w 0xf7c2a880790c22 0x1064340870303c2 0x52438683e1083a 0x1e601083f5091e)) (q (w 0x205c3cb83650e15 0x16e43078487091a 0x15141ef84330aa2 0xedc38686ff0732) (w 0x45412b84670292 0xc3a045c36d06e2 0x23609e82dd07da 0x56c33084d10c89)))) (q (q (q (w 0x10cc04582d90d7a 0x119c1fa8149023e 0x23438183df03c2 0x179a045c6b7022a) (w 0x191418b806980d2 0x1b7c1f6834f0306 0x178c0458681085e 0x154430b82830c32)) (q (w 0x7840a4870307be 0x1e435b8115011a 0x1982010c021004a 0x1e63838025834a) (w 0x8637e81150042 0x8601084cf0dc9 0x123426482190971 0x1424285854d05ea))) (q (q (w 0x23603089828117 0x4541cb86b701fe 0x8d2089c66102a6 0x18442e982d10b96) (w 0x38434081dd02da 0x1a6c02e81570dbe 0x191433080e9018e 0x44c1e283c3064a)) (q (w 0x1cf4384814902a6 0xf7c1ca83870042 0x17608a838f0e06 0xde418888b305d1) (w 0x164370411382de 0xf7c29a80210292 0x16608a838f0e06 0x30c17480c704d1)))))) (q (q (q (q (q (w 0x44c322837500b2 0xe5401086df07da 0xe5c046805d071e 0x5bc14086b7022a) (w 0x167c18840598dfa 0x6041a383430186 0x5bc02c842f0af2 0x14d437e80210502)) (q (w 0x1adc08a8397011a 0x44e06380fe80b3 0x67c1b5878d0621 0x44c07f83c50786) (w 0x23402e83df0292 0x1a0420286b7072e 0x4541c7870300b2 0x5d40df86448227))) (q (q (w 0x16434084050226 0x1bf4010873d0292 0x4541c7870307be 0x168202cc66100ba) (w 0x16403c405d846e 0x45202cc6fd022a 0x382012c6fd004a 0x1e61ef887912de)) (q (w 0x38430787970389 0x8439e87090292 0x3860128707088e 0xf3c1e981ad0dc9) (w 0x8408a81ed018e 0xf7c381844700b2 0x9438380e10cc2 0x18416f83108043)))) (q (q (q (w 0x1c0c08a80a70042 0x1c1c070866107be 0x2f43124021804a 0x1cdc3cf85a700b3) (w 0x198401082f105ee 0x45407083df0e06 0x1b92010c0250e0e 0x4540b280e908fe)) (q (w 0x1984010869b0dfa 0x9618f83c08043 0x228a070c1910dc9 0x1cb434d41139006) (w 0x1a040b788a28247 0x154421e8970828f 0x25cc38280af0b5e 0x2be01087110a82))) (q (q (w 0x10e421e80870359 0x1c141c785af014e 0x1c4420580af07ba 0x36402580430042) (w 0x54c0b2869b01fa 0x1540db81131146 0x47c0078007008e 0x1bdc2a84043828e)) (q (w 0x74c0d481d0810f 0x44e3ed8884815f 0x51e24684cb0e71 0x3fc08080c70579) (w 0x1c4425581228293 0x1c1408a847f0226 0x5bc0a48701028e 0x1bdc00380550d02))))) (q (q (q (q (w 0x1c340816f0292 0x9340dc411380aa 0x3c25f80af0dee 0x47c0218055000e) (w 0x22ac34d40af8226 0x221407f84ab08ca 0x102c2a886190bc6 0x41ee87110a82)) (q (w 0x1540038705022a 0xffa091c0af0226 0x113c1c04147889e 0x133c38481470293) (w 0x1c0c08a8711087e 0x12ac34d87050002 0x2644091870701fe 0x1c02a80af0226))) (q (q (w 0x150420581be815f 0xedc1ee81150e22 0x1e2c28687ba8247 0x1c442a0840b0aaa) (w 0xedc1ee8123022a 0x88414a8820822b 0x133c0c8412383a6 0xdd4091829505ee)) (q (w 0x3641c780d50e16 0x3f40078007023e 0x111c08a870501d6 0x5d432281650d36) (w 0x44c05781531006 0x246a021c0550086 0xa5407040af8602 0xb7416b81f30d36)))) (q (q (q (w 0x29c1e78311087a 0x198402b81ed01d6 0x29e1c7800705ee 0x20a407e83830e11) (w 0x18943c880cb0e0e 0x8438881b10dfa 0x35403586e481ab 0x1f34287846c81ab)) (q (w 0x29e05380d481b3 0x198206ac7e70a25 0x115c36f40e1814e 0x444480411388a6) (w 0x4562a0883e8223 0x255a08fc21d0a15 0x48e03582f5099a 0xb220a3c39701e1))) (q (q (w 0x620b6c4a110fa 0x128a0b6c16d0346 0x47a0c0c1a305ca 0x33c00c411f86ce) (w 0x4a433440bf817e 0x2f40658326819f 0x4a606083bc8197 0x1c420a7c259029d)) (q (w 0x171a0c1c7090be6 0x3143ba80750bca 0x8ec00c419182ba 0x67e12481a30486) (w 0x6a63bb820f0f99 0x52a094c0cd0251 0x59403a414b8c92 0x6b6267824c80eb))))))) (q (q (q (q (q (q (w 0xd120dcc39503b1 0xdf40f541c18a9a 0x53e269814e838b 0x5120ecc0630659) (w 0x135c06b4145898e 0x776150801881af 0x8520f5c7fd0001 0x7b62f88277008a)) (q (w 0x7540f6803d0d91 0x17c40ce867b039e 0x12fc32e866303d6 0xf633085e70002) (w 0x67418983a503b9 0x437e83370052 0x1c02014c03d0bce 0xefc2e082cb1046))) (q (q (w 0x1ac4428529034e 0x179c25f801502f2 0x69c021801883bb 0x77403581d903ce) (w 0xf40148179002a 0x12fc03d83990bce 0x13143b640298002 0x7660068018807b)) (q (w 0x77638b80290e31 0x7ae07280eb0c3d 0x153424684c90f8d 0x1ec026874883db) (w 0x19e03385aa83e7 0x7f637d804d0dd9 0x43e087841707e5 0x80e1c884130d31)))) (q (q (q (w 0x6742f8867b039d 0x83e0bc8724840b 0x1c4210cc0c90202 0x1ac38a86e303ce) (w 0x1c9433b80010df6 0x3ac07285e8843b 0x179c10788848447 0x1c92115c0cd0ec6)) (q (w 0x8ac23386fb0126 0x1dd411189868457 0x1d3c10e8759018a 0x83c3b142358456) (w 0x6743b48079041f 0xf3c21e847f02a6 0x88c05d85e905ee 0x8ac3a7821d0eb2))) (q (q (w 0x207c1e940798192 0x17a417b80790656 0x1d6406480bb0446 0x1a4c115874f043a) (w 0x66c1114235846a 0x1d6411a89870492 0x8d6115874f043a 0x1c941ba81750ca9)) (q (w 0xf7c0a985450d7a 0x1c9211ec22b0e9e 0x1d8c11e8405124a 0x261c08082230432) (w 0x8ac3a7821d0eb2 0x8f211ac23500d6 0x11fc0628693080a 0x1d3c10e87590446))))) (q (q (q (q (w 0x11fc10780c90456 0x8743ac80c90446 0xe9401e822b0e9e 0xf606480bb0bd2) (w 0x67403c84bf0b81 0x1a4c2f482f7007a 0x1ac06280c90176 0x8ac3a7821d0eb2)) (q (w 0x9cc04c817e807b 0xbd40da812d0556 0x84414f81d50492 0x88c10c84bf0336) (w 0x40411a80e901d6 0x1b8c035803d130e 0x8ac3a7821d0eb2 0x1e60ab8878807b))) (q (q (w 0x1bea107c0eb11a1 0x64c254403d807a 0x1394121824504ca 0xa6c10d82b68433) (w 0x86e0a5827b0b0a 0x1d4c167843b0701 0xdac36585e703ce 0xc4410d8759081e)) (q (w 0x201c07f88350092 0x1a2c38c836b0ea2 0x15c0668743018a 0x86e05d80c90c16) (w 0x1c120d4c4410351 0xf743308703014e 0x83c26a40a787be 0x55c330868105ce)))) (q (q (q (w 0xb440c1422382a6 0xb0c23985ad0a4e 0x102c1fc86810fb6 0x29c388870d07ea) (w 0xb0a0c1c36d06e2 0x60c2b285230aae 0x1c3428c837106da 0x188c00087110a82)) (q (w 0xa0c30787850c22 0x11c20c1c0a70c2e 0x53c2b442358bc6 0x53e2aa85410696) (w 0x29c39f87af010d 0x12aa11ec6d30a82 0x5943d581d5005a 0x1e1c34d866100d6))) (q (q (w 0x1c4437e86e50f2e 0x60a11fc7070042 0x884384870109ca 0x183c330823f035a) (w 0x8f426684a70882 0x1c1438380210e22 0x1c020c1c6e501c2 0x60c2a88661035a)) (q (w 0x29c0708705047a 0x1c442a087070dca 0x14440c241838042 0x29c31085dd0696) (w 0x60c38180010806 0x1f4438380210e22 0x155405383890882 0x1c4438381830e06)))))) (q (q (q (q (q (w 0x56411141858042 0x1a6c14a84470a7e 0x198403586fd0056 0x100c2aa86e5014e) (w 0x1c4438381830e06 0x29e0c287050042 0x1c4449082570e11 0x16444240218042)) (q (w 0x10c23388030f22 0x198437e80a70bce 0x29c38280290e06 0x3ec0c480c680b3) (w 0x29c23388030bce 0x31c2df41598cc2 0x29c33084671006 0x842bf40c780b2))) (q (q (w 0x184430786230f2e 0x71417a812c8043 0x15540f08021010e 0x5640618681081e) (w 0x69438880e10e06 0x17c015869b052a 0x198405385e7018e 0x1212010c6fd00b2)) (q (w 0x133c384892104fa 0x179c02f83190622 0x30c340840f005e 0x6943888159018e) (w 0x1c0c37e80a70cc2 0xf32015c05901c2 0x44c36f8307072a 0x7141be83770422)))) (q (q (q (w 0x842a7802b06d6 0x30c0168681081e 0x1c440ac80c700be 0x16407081a50e06) (w 0x179c02184671006 0x8633086fd014e 0x144c28b81f100a1 0xb619883ec8057)) (q (w 0xbe352886700f1 0x20d407d80bb0c15 0x10e352815102c6 0x56c0ab866b0c9a) (w 0xf7c2f1846f02a6 0x1463a8868b080a 0x10e0b2813b0085 0x16629f851b1209))) (q (q (w 0x79c10d81f50ea5 0x1b2c2f380570462 0x151405d80c90c16 0x1a2c0668743081e) (w 0x1e61108467018a 0x209441a844d0ea9 0x182c03c85e70b7e 0x1e60bc80bb0192)) (q (w 0x1d543a981b70409 0x12fc26284c70dde 0x1b042f340878d96 0x248427182650ea6) (w 0x18c4311834b0ad2 0x1a2c207855500f2 0x3343a18545018a 0x2ec064860b010e))))) (q (q (q (q (w 0x224027809c80f3 0x250c03f823306f6 0xa1421284150426 0xa6c2308443056e) (w 0x1e401e827b0b0a 0x32430580c50d96 0x82027c1790176 0x17c4010407989b6)) (q (w 0x21e13d802080ff 0x13404ec03d0ced 0x6e40a68012814f 0x8dc147825a8187) (w 0x10143a740c78aba 0x44e071801881c3 0x4b63ac821d0e9d 0x62087c455021d))) (q (q (w 0xac407c813b80ae 0x53620f87de81f3 0x208c2c4820f0031 0x56641d801882a3) (w 0x66c3d980750225 0x5940a840758492 0x2ec07289868227 0x60e1ef898e82c7)) (q (w 0x1a220c2c06b03cd 0x4b20c4c68b0052 0x60a053c759014e 0x3641a5412d8a8a) (w 0x186431187970bc6 0xf742a886110c1e 0x1a2206cc40b0a82 0x19a20c1c4030816)))) (q (q (q (w 0x8c19341ad87be 0x6e60f987548047 0x1d420e2c3510ea1 0x1e9c23741e180f6) (w 0x7ce07780ae83e3 0x1cfc3bd80350009 0x161ec844110ee 0x254201ac5490b91)) (q (w 0x120fac02101a2 0x173406e839f003a 0x188431387850f2e 0x761438190800b) (w 0xe2420185490009 0x1622083d9006a 0x1d1201ac0eb0031 0x3a42da40dd83c2))) (q (q (w 0x78600289208323 0x227447742118806 0x86e12180208427 0xad2111c56b12bd) (w 0x8ce1be83770d0a 0x762006c00d09bd 0x9aa0ecc0170026 0x1c6211bc2fb057e)) (q (w 0x3211ec71700f6 0x10a40ec400d8026 0x2ac164423f8832 0x2ae1d6882f07e6) (w 0x1dba121c37d03b1 0x122a126c58f0f32 0x1b743d2862106e2 0x122427e84e50982))))))))) (q (q (q (q (q (q (q (q (w 0x3541b242578aaa 0x15d412b840708d2 0x155426084890b1e 0x231a06ac4fd09ca) (w 0x9e4010425785d6 0x9a619186f884b7 0x9e411c82971189 0x9ce3f2802084e3)) (q (w 0x248213cc4c10c09 0x151c06a82818f32 0x9a620c826881ab 0x82142c0e90f65) (w 0x17ac01041418282 0x6461788190850f 0x20e2076c0ed079d 0xcec111428f85e2))) (q (q (w 0x13a41058492852f 0x34606880208417 0x8214dc8910f59 0x31401042198432) (w 0x8ee11d8020818b 0xa9c4c688250371 0x192a0dcc3b7051a 0xe2c0dc82990f1e)) (q (w 0x4dc00e80750d12 0x1e5c2f186d10d46 0xa2c30786190f0a 0x3743b987470882) (w 0x7f40a5818504f6 0x1b1c1db85630042 0x8200ec07b0cd2 0x9040104075832e)))) (q (q (q (w 0x4de122802081bb 0x820a5c26d0041 0x334010419784ee 0x6e61238020819b) (w 0x820fec2490041 0x30401040bb8176 0x32606480208183 0x820cdc19b0041)) (q (w 0x67401042398472 0x68e0d18020833b 0x82120c8330041 0x233401042459056) (w 0x92646b8020848f 0x82136c8e10041 0x236c010427584ea 0x9ee46f802084ef))) (q (q (w 0x82085c10b0041 0x15bc01040f381e6 0xa7e3d080208533 0x82150c8230041) (w 0x215c01042a38b9e 0xac643f8020854b 0x8215ac6750041 0x2cc01042bd8fe6)) (q (w 0xafe1c580208167 0x82160c5d10041 0x25540104085810a 0xb1616280208587) (w 0x8216bc8d50041 0x24c01042d98d8a 0xb962c480208127 0x82173c6bf0041))))) (q (q (q (q (w 0x1b2401042f18906 0xc16195802085f7 0x820f1c1e30041 0x1e0c010415582aa) (w 0x79e0f38020860f 0x82185c7950041 0x244010417382e6 0xc361ab80208123)) (q (w 0x82191c5bd0041 0xf9c0104325885a 0xcae21380208653 0x8217fc2ff0041) (w 0x26c010409f813e 0x34e06980208137 0x82128c2510041 0xd8c010432d87d6))) (q (q (w 0xcd61ce80208663 0x8218dc31b0041 0x60401043398fda 0x5b60b680208303) (w 0x82094c1290041 0x67c01040bf817e 0x19e0338020833f 0x82102c2050041)) (q (w 0x8ac010403d807a 0xd0e31f80208457 0x820a8c1510041 0x144010404f809e) (w 0x27604e802080a3 0x82089c1130041 0x29c01040438086 0xd163f58020814f)))) (q (q (q (w 0x820b1c1630041 0x242c0104185830a 0x8613880208697 0xda138c1790cd5) (w 0x221201bc48909fa 0x9c42f3866b009e 0x106c21581d8809f 0x13f41dc87ac84e3)) (q (w 0x64c24b424d849a 0x1b7431385ef026e 0xc6c11d83f505a2 0x204c33787fd0662) (w 0x3c32086770aaa 0xddc121400f8cba 0x5b429c88d28487 0xc3c18c803f05ce))) (q (q (w 0xb6444b403f8636 0xcec36b838f0186 0xf3c075867082db 0x14ac1d780ab05ee) (w 0xcec22986d702da 0x3d433840ab871e 0xf5447482cd075e 0x2ac0ec416d871e)) (q (w 0x2ae1c7873302da 0x620b6c38f0e65 0x50e0a182c30662 0xa5433b83f104f1) (w 0x198c01d866f0cb2 0xb0c1d6833105a2 0x50c05583ef071e 0xc8401683d28287)))))) (q (q (q (q (q (w 0xb60bd80c301e2 0xbdc1ea858d0025 0x62c1d682c901d6 0x2ac1c7879f017a) (w 0xe3c1d7814302da 0x2a4072800e8027 0x107c209801707aa 0x72c011400f8026)) (q (w 0xb7446980178622 0xeac00b4023871e 0x19bc10c8676802f 0x5401183090e62) (w 0xb7c00c80eb0ce2 0x115c16680170762 0x76412183ed07aa 0x10841fa838f002a))) (q (q (w 0x3c009841f0826 0x9e40358256801f 0x205c2f786ed0f5a 0x1e94310862706d6) (w 0x130425388cf1242 0x972009c4e50aaa 0x69416683d5072e 0x8e00e8742802f)) (q (w 0x1bb4091819b0685 0xa4c11b83b28157 0x2ac0c284c9091a 0x21c36382f50a9a) (w 0x202055c01d0e86 0x61419e87470c12 0x178c3768513012e 0x18dc112859b0506)))) (q (q (q (w 0x263441086390c6a 0x2ac3a488cf098a 0x111c344864b06ea 0x20140b78175052a) (w 0x1d0c08981510d46 0x1c9c3a586c7003a 0x20140c180d4803b 0xedc393874b02a2)) (q (w 0x2ae3a3806b0482 0x65c05b818100f9 0xcc13d816f02ea 0xa8403082e103fa) (w 0x8ec01640b78346 0x872016c5310a7a 0x22c14940bd80f6 0x3c618481368187))) (q (q (w 0x1d42089c04f0ee5 0x5b62018143809e 0x33410d853d11a5 0x12435882e28303) (w 0x182c04680fd0b2e 0xa8c0fc80b711a6 0x60412d808705ba 0x60638c86cb019a)) (q (w 0x13e2004c0090c0d 0x31408042198ae2 0x1b2c0c286ee843b 0x56c23a42378e32) (w 0x128c103803284af 0x8640dc41a18342 0x16b40d081a301a6 0xc7c17980cb0596))))) (q (q (q (q (w 0x23418885390a7a 0x32e16e81f9002a 0xc0c02480cd01f9 0xc64264838f0196) (w 0x5404682dd0622 0xd0421b404983f2 0xc1c133871a8197 0x13411580cb0a82)) (q (w 0x12fc0c083f506d6 0xd04006835b062a 0x23402482330546 0x5429e8391071e) (w 0x2422024c1f905ba 0xb74124408d86f2 0xe4400640498092 0x15042b2400d8726))) (q (q (w 0x236029808c8197 0x20a416180c10031 0x36622080d881a7 0x60622584510639) (w 0x13a010c5610041 0x9a40ec404f80f6 0x22bc2108049030e 0x13c00e858502f2)) (q (w 0x19ac02680ce809f 0x94c397404f809e 0xbac14d407b815a 0x10f4337827f0b06) (w 0x109423e82ff057a 0x2b40d283d50dd2 0x50401d40cf8b0a 0xf240b985370d3e)))) (q (q (q (w 0x161423b80b10796 0x2a401d4173810e 0x109401681410436 0x197c067817308fa) (w 0x196414a8087042a 0x2b412184fd03ca 0x161402781a500f6 0x21c2bd402d894e)) (q (w 0xd1c38785e68077 0x1ba41be84250076 0xb433882f5002e 0x694056807b02d6) (w 0x86a00bc585009e 0xee11d802d810e 0x812027c19b03f9 0x116265807f008a))) (q (q (w 0x1ee0c180e10d25 0x1fe2288083027d 0x1bba041c9190b01 0x119c08980a98126) (w 0x131c3a940ad8e32 0x188c49040cf846e 0x33c2a8861102da 0x8dc3a980ad0a86)) (q (w 0x2a6054874281c3 0x1932070c46701c2 0x5d434588670f1e 0x1d0a089c16f02ca) (w 0x1934089802f00ce 0x18642f186a50dce 0x1d4c2a180cf0aa2 0x35a017c0ad046e))))))) (q (q (q (q (q (q (w 0x1a2c1868193052a 0x17b400186a5005e 0x154430787970c22 0x1d4c2a180cf015a) (w 0xbe0708759046e 0x11b41ba80430c99 0x31404881e307ea 0x154430c85e30d96)) (q (w 0x1d4c2a180cf015a 0x1932017c02f046e 0x1443c7874300ce 0x44c233802f0d16) (w 0x33c2a886190bc6 0x2b411b87530a86 0xbc0218866805f 0x1af420280a88087))) (q (q (w 0x10c326837502b6 0x1d4c2a180cf08ce 0x1bba021c0ad046e 0x10c34580c50122) (w 0x50c365802f10ce 0x7ac17b8498805f 0xa6414f800f0592 0xcb41788049013e)) (q (w 0x10e017838f04da 0x6ac0da888b0eb9 0xaac01e85e7039a 0x7f4132808700f2) (w 0x324080800b0062 0x6bc31e400b8eb6 0x12c4082810908a2 0x1e5c3ae81270ef2)))) (q (q (q (w 0x188417a8599102e 0x3c417585690c56 0x103c2aa8333004a 0x65c036803d00fa) (w 0x7f40198265010e 0x1a9c3af801b0006 0x5d40a98241050a 0x3242a581010d22)) (q (w 0xc60cd85e68037 0x2c3a2875b0036 0x6e0ea85e68017 0x18406480b70015) (w 0x179a005c043005e 0x2e064800b0d2a 0xce0bc82e50031 0x2c01982e50c3d))) (q (q (w 0x1742d24051805e 0x1fc093807100de 0x18ac310859b0b32 0xf842aa82950ad2) (w 0x52c03c81190412 0x40c3af86cf04ca 0xe5c1b0405d82a6 0x193c207805d05ae)) (q (w 0x5943da869102ea 0x1d142a280511012 0x7ac059802d007a 0x187c05d823b0006) (w 0xbc021800b0066 0x114422585a48017 0x1d6c0c286f08067 0x163c31886231242))))) (q (q (q (q (w 0x4417b83cf087a 0x46348840f01d6 0x12f4028c1b70bcd 0xc04144853904d6) (w 0x443ae854d015e 0x463a2816501d6 0x26c174828f0f45 0x1e02b82f7000e)) (q (w 0xbdc1e780250bce 0x5940758011007a 0x10c017800b02ea 0x10e29d821a8023) (w 0x83a02bc19d0bcd 0x46005802f0022 0x3ac008817911a1 0x4da005c02f0016))) (q (q (w 0xea008c0bb0476 0x68c1a1403b8176 0xf7c055874880bb 0x14a421e865b00c3) (w 0x1fbc0f38123079e 0x3d400a84670126 0x1ac0b181530192 0x5bc15a808480cf)) (q (w 0x161c03d80c504b6 0x261a036c3f508ce 0xf3a037c04f006a 0x643f78007004a) (w 0x5d403780c901ea 0xec003c15102ca 0x119c049806d010e 0x24c0034025802a)))) (q (q (q (w 0x119c01d8087002a 0x14a40308612800f 0x9940cb814b0272 0x1ac0f3806700de) (w 0x1c01e816302a2 0x179c0498015004a 0x1e0058467005e 0x3da005c5ed0ec1)) (q (w 0x1104465402581ce 0x5940ac402f87ba 0x40201dc1650236 0xee0b2803b048e) (w 0x1d143a3807b02a9 0x18a40aa86a880c3 0x435586f500f6 0xedc3b980610712))) (q (q (w 0x4cc08e81e280c3 0x1c026801c80cf 0x7601e8007017a 0x184036c0930bcd) (w 0x76003801d0ac6 0x7600e82a50bcd 0xd140b7804f02b1 0x7f40ff8066809f)) (q (w 0x1740ac406182de 0xd1411c804f00c2 0x7600e816f0436 0x20ec07d80f30435) (w 0x740bc8007076e 0xa8400c401d8076 0x24c3a24025804a 0x1a9c396803b8bce)))))) (q (q (q (q (q (w 0x5e40ef404f800e 0x18619686c680bb 0x177c31185410ad1 0x60c2aa8441012e) (w 0x1b4033c6890c96 0xf412d8265000e 0x179a01dc03b010e 0x63419782bb0cf6)) (q (w 0x1a34207879b0d4e 0x65c12d8265000e 0xec2a480150296 0x74043803d00ba) (w 0x1554002856880db 0x1b420180058a92 0xf413280070076 0xee00e805d010e))) (q (q (w 0xee01d817511c9 0x74043804f0079 0xa6400c404f80ba 0xabc049883b0012) (w 0xec02e8007076e 0x23940334009803a 0x9940048183000a 0xabc043803d04b6)) (q (w 0x1c027801d0076 0x3ec0718024800b 0x1401d82af0013 0x1e742df4005803a) (w 0xa406487971152 0x494090401d819a 0x247c3a3879d0dba 0x179c02a81e70b7e)))) (q (q (q (w 0x62c064801d0c42 0x3141db818902f2 0x5c01e8555057e 0x1406680070052) (w 0x961638006803b 0x743a2807b0025 0x6143a38547018a 0x94011803d0316)) (q (w 0x140668007076e 0x177c12b40138bce 0x220411885cb0ca2 0x1a3c3ad89a9080a) (w 0x31405a8045036e 0xf6c0148389000a 0x179c02a8245017a 0x131c2f380b9000e))) (q (q (w 0x2ec06480150032 0x425f8013000a 0x6141df4001800e 0x3343a48061057e) (w 0x42f38013000a 0x160e885e68003 0x24e2003c2610031 0xa4334401384b2)) (q (w 0x8e22f82fc803b 0x63a012c2110179 0x4191403b8a82 0xde2608036807b) (w 0x179a022c22d0bcd 0x8a42f3404f80ea 0x17611885e680ab 0x179a030c4cb0bcd))))) (q (q (q (q (w 0x7242f34067899a 0x19603285e680db 0x179a035c06b0bcd 0x6cc2f3405f80be) (w 0x1c60da85e680df 0x179a03ac1990bcd 0x73c2f3406380c6 0x1f60e985e680f7)) (q (w 0xc5203fc0570941 0x12438b408580d6 0xe405040918e3a 0x85c33b4039814a) (w 0x84c4af80188127 0x1324246808b06be 0x22e17a854d0526 0x25e17c8051096d))) (q (q (w 0x3f407d806502fd 0x1c6c000866c80cb 0x27e01881fc8137 0x6f400240a18192) (w 0x5c38b40a58036 0x13d403a849e8153 0xf4402f801880eb 0x7ec100801a8157)) (q (w 0x2be1a48716815b 0x28c03b808903b1 0x5c410e40398072 0x1402580a480ef) (w 0x174034801a8097 0x1bcc0df863a80d3 0x21417080068113 0x7b402882f500ce)))) (q (q (q (w 0x96c05f819e800f 0x1c74000866e810b 0xe3c06689988147 0x2de09e86768167) (w 0x2e634181570d39 0x762067c061093d 0x69c00c40d788ba 0x38603588b3041e)) (q (w 0x1c5c38d84030e49 0x39e400866881c7 0x19a2078c3690e45 0x39405540f38c02) (w 0x11241da40ab81f6 0x16e02d81d881eb 0xcba07bc01503d1 0x541ac4101802a))) (q (q (w 0x1e600a80788207 0x9d2082c01504dd 0x541174109802a 0x46600a83268227) (w 0xb6a08dc01507d9 0x54283411d802a 0x49e00a82508247 0xfa099c0150381)) (q (w 0x54013403f802a 0x5600a87ee804f 0xada09bc2f5052d 0x40c0af80450202) (w 0x46601181188273 0x412067c48d019d 0x40e081813900aa 0x40a082c04501ed)))))))) (q (q (q (q (q (q (w 0x11427c41398b0e 0x76209fc01b093e 0x762046c38d011a 0xa4400c414186f2) (w 0x11142be406380c6 0x5c38c41438a02 0x2a6054874e8297 0x4120a5c14b0eb1)) (q (w 0x5c33b410580aa 0x56e089863a82b3 0x1d420b1c067067d 0x2a43a2414b8296) (w 0x5ae121894882cb 0x5020b6c0670676 0x134054414186fe 0x2a60e2814b0052))) (q (q (w 0x1cc00c80530071 0x35a01cc1410226 0x88c099405388be 0x3408781d880e7) (w 0x108c0a6845b0f26 0x3b400c400d82c2 0xb7c08d845f0046 0x169c1d88419047e)) (q (w 0xbd40394023871e 0x1ce22c80670676 0x139406a846b0c85 0xee27e85550076) (w 0x932049c0bd0125 0x356272811504fa 0x30c045839702f5 0x19c0b5408b8a9a)))) (q (q (q (w 0x16a061c33b00d6 0x8a02dc0e90322 0x12433b4023827a 0xbdc148831481af) (w 0x34e16e80d3041a 0x19aa076c05501ed 0x12406b804d01a6 0x43e11b866a81af)) (q (w 0xfa089c277093d 0xb7410682030486 0xc1444e82fa807f 0x1fc1a38335027e) (w 0x1862468061019e 0x884086898102b5 0xfe415c813505aa 0x34412d815f07ea))) (q (q (w 0xa741468657029e 0x3640d481430b0e 0x158c2338441005e 0x22a432c85550006) (w 0x158c030402f8002 0x19b2030c05701ae 0x18410a80d9007e 0x7d432b80d30cd6)) (q (w 0x35c024866300ae 0x42c08c8270807f 0xd2a024c38f0696 0x17c05240618846) (w 0x2640ed405f8032 0x12c0e183170ff2 0x54402f801b000a 0x44003820d00d6))))) (q (q (q (q (w 0x42c07c400780ae 0x12e07480c502ba 0x26633580010e31 0x1e04c8467000d) (w 0x123413282870741 0x2243798215109a 0x155442c86590206 0x119c04e858701ce)) (q (w 0xfc3348545035a 0x834034863b06ea 0x1bc00240cf80ae 0xcac031801901ee) (w 0x9dc11d823900ea 0x834067808701ba 0x1c03ac66300ae 0x7dc0568112800f))) (q (q (w 0xe9c056c0570036 0x15c035807f093e 0x2bc25f8313091a 0xfc1db8001047a) (w 0x3b2003c00700ea 0xa4411c801b015a 0x15c12d808501ba 0x8401c401b841a)) (q (w 0x1d60af810b10a2 0x44106859500bd 0x5c34e401180ae 0x96c10d405f8d5e) (w 0x1e003809a810b 0x1c04e80170651 0x138c1328112815b 0xbea057c0cb0ad2)))) (q (q (q (w 0x29403f849f081a 0x12bc32c8917090e 0x163c1258295087a 0x188440b8797038e) (w 0x198c00d80f3015e 0x15542b18057042a 0xfc3348549041a 0x4433884fd015a)) (q (w 0x46003808b000e 0x24200dc107018d 0xfc24786690002 0x44003810f0052) (w 0x461ef809a800f 0xfe38b80010cd1 0x15e16189170031 0x3a402d85310581))) (q (q (w 0x16e00380cd0166 0x4f4060805300ad 0x4bc16b40238046 0x25f2029c0fb132e) (w 0x3941588019025e 0xe3c138805301d6 0x14e13682c5019a 0x1ac03281b10069)) (q (w 0x334161805b00a6 0xd638b87190cc6 0x99404e80e31299 0x6401880a1061a) (w 0x1a740a980eb01ca 0x1ac02580e101fa 0xe6433180c50e36 0x1c008871d0a96)))))) (q (q (q (q (q (w 0xf405c404b806a 0x1c19b403d82a6 0x2ec064801480a7 0x1a7407480fd079e) (w 0x14c096843d088e 0x1a0c38d806b007a 0x1c6401a804b0cc6 0xfd41f18658806b)) (q (w 0xe3c1a58049133a 0xaca01ec325013a 0x12612d815f0202 0xce416b803d0031) (w 0x3440fa825b0062 0xc600380a30002 0xf600380010ff9 0x12e00380870969))) (q (q (w 0x12c1d587bd047d 0x9fc16b8305009e 0x540318499079e 0x14e16180870672) (w 0x3dc1b38055043d 0x157c2b0852508c6 0x13c12f405b8096 0x8944c04045808a)) (q (w 0x18ec14182ef0b4a 0x18d4083834f0412 0x20c23180f701e2 0x15ec15482a70b02) (w 0x154c2af85610a4a 0xfec204804b00b6 0x19cc051800307ea 0x19640ab8447010e)))) (q (q (q (w 0x19600380450002 0x23402a817d0565 0xb5c13183ab01ee 0x44a583090a4a) (w 0x11c0228015071e 0x18c161801900a6 0x21c19c8419022e 0x87c07b406b8046)) (q (w 0xb40fe823900da 0xd9c18b8311059e 0x16c11f806b06ba 0x11402080150046) (w 0xb0c00c8053008e 0x1c043833900c6 0x18dc11a831080b7 0xb5c2bc898d0756))) (q (q (w 0x251c4a585250ce2 0xb0c00c8015071e 0x8c32c84470672 0x19c4005863080d7) (w 0x37425e85810326 0x229416885330aa6 0x150c00083ad0096 0x2e00380870146)) (q (w 0x12244c68193111d 0xb44167867103fa 0xd7418b831100ce 0xf2c08f800b047e) (w 0x13dc032805b00d6 0x36c0238041008a 0xa540ab803d00a6 0x5400c8659088e))))) (q (q (w 0x2dc161802300c6 0x195c0518543071e 0x21c19c80010062 0x402005c007013a) (w 0x27c00c4023809e 0x10619c8129007b 0xea023c40b0821 0x7cc21e86710986)) (q (w 0xc19c804100ae 0xee003838f0ce6 0x6449d823b0221 0x1f02025c38f0252) (w 0xa44077806f011e 0x28c01d80790096 0xb0c00585630062 0x1dc0070002)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581209),(1,67),(2,127554490237064),(3,229),(4,87971601784980),(5,8265109736052705165409),(6,1013427024818315412),(7,15101255893),(8,15033114709),(9,210014103380027),(10,118210855846020),(11,16980385985),(12,9798992004),(13,1878034033922007069),(14,123709286449239),(16,1139516821147476125),(17,106115691225247),(18,55531847475285),(19,123709353599129),(20,15100207189),(21,911157118285257446600089124880),(22,139101174382740),(23,7748821414253829577741512206983255),(24,118211795755165),(25,262472003120918834389696479263),(26,15033958486),(27,13209336986886189269070),(28,65893578449967244066832529),(29,67707778957743763063840854),(30,103364026318982),(31,1736788),(32,14295728262),(33,15235252372),(34,106114483273864),(35,563005485268328477),(36,869291496649777309),(38,16980287575),(39,1417381),(40,15503515783),(42,12953460911),(44,240188780772721990179206987796),(46,12953460881),(47,123705662341150),(48,123709354033309),(49,1196169),(51,1908967),(52,127556302176401),(54,15637815461),(56,15503581351),(57,127008694263967),(58,9335020881330461450385),(59,123705595469960),(60,12953559214),(61,127555161342116),(62,127555161342088),(64,389300641935232441916208542080267184160785),(66,106114818744468),(67,16980123837),(68,386283236751368769643406393432),(73,10201563223),(74,563006585048645680),(75,130857454854279),(76,1753174),(77,1835104),(78,2064508),(80,12617719941),(81,1867876),(83,16913186940),(84,139102583226464),(85,968361891083747465),(88,9335178524913900683425),(94,8322211925),(95,10537312390),(97,127008694263961),(98,10537345173),(102,14295441557),(104,14295474325),(106,37782769249650786226069564),(110,12617924772),(115,1135023664531251293),(121,954848893111083101),(122,59485184138906111196473278014228480044),(128,106115691282591),(130,12953534641),(132,16980091054),(133,118208171581587),(142,1040453574142902404),(144,4612140929820655869981),(145,8117526747124434411668),(147,140752589430943),(149,139102583783528),(150,3837359668178192695325),(152,14094969864054427680815),(155,1044962122244219013),(156,1135030264352989341),(157,84122438541444),(162,13909408039811318038557),(163,7933050298088102748294),(164,563005484933242911),(168,14429716633),(170,666601471106318424),(172,123708011380860),(177,130857387614374),(178,116556554829908),(182,127008694263944),(192,15053020597939398524959),(198,106113677393950),(202,160531650748420),(221,7221379649562506723196548432937037),(227,210015110357054),(229,122060220211335),(235,1751958533056086060),(238,123709421158592),(240,4612140935322240999509),(248,33249039131141550371225632),(261,911231467592125662563314450477),(275,25636487227),(284,1532083),(299,12986944727638819971089),(301,12953559197),(303,96768164659336),(313,117110606135449),(316,1603350193733673028),(319,138003139313814),(320,210564866154588),(321,3481969),(325,25233760344),(328,1122439),(370,118208238657683),(374,262470492332633250670230126598),(389,83572884029468),(397,14295793811),(418,12617719955),(425,1697924136976580687),(426,13208337187768711651407),(439,1657520382855127085),(468,1842030525603495980),(473,9076843046387410649286),(487,122060220711062),(497,1004371443159105567),(548,1612345848116297775),(576,13134604257418516668484),(587,13134644787616005259300),(600,1612345298226036774),(609,126459139260521),(631,1612349146651205670),(691,1657421977034227792),(712,3547447),(717,3547423),(722,262470492037476332793191841836),(729,37782510954696409776373792),(731,3252551),(737,14610298737421724516418),(741,3416405),(753,3514721),(758,3416421),(759,3449189),(762,37783433363963737478234150),(764,3449191),(765,3481959),(771,87971199107205),(785,3416445),(847,1108003719121903763),(854,202317388111920),(877,563007133932249119),(951,208915598712892),(958,210013029818430),(960,287235338559212775893325447236),(964,13134604257418516668452),(971,3383679),(1011,3023207),(1022,15302066281),(1035,3383655),(1037,210013029646387),(1064,1139531116677685405),(1082,869299192425062449),(1091,563006585048530982),(1101,210013231210558),(1108,210015110225951),(1146,1071984270166999255),(1155,210014103674911),(1168,208915598712924),(1169,127008492937426),(1222,210013633888318),(1233,1076487867579351176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690801 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x28c01d80470cb1 0x2c00080310cae 0xd40008669000e 0xc605f803c8017) (w 0x19b201dc0d10109 0x2e01a80010016 0x427e81630ce1 0xbb4258403d89f6)) (q (w 0xc2c02140478a0a 0x19c4028806711ea 0x6ac12a80df008e 0x13ec29081bb007a) (w 0x226c2c0881b0efa 0x17b440b8797120e 0x184430785910b96 0xc2a285510c36))) (q (q (w 0xa5422386730146 0x1c000865704b6 0xf600380010ffa 0x13ec016853b11e9) (w 0x12fc26180b5013a 0x4b402c85b303e2 0x401e840502ae 0xb60038295088e)) (q (w 0xc2a281450aa1 0x432b86730146 0x27409c87fd000e 0xf600380110002) (w 0x8840d580450091 0x13f41ba851709de 0x8403180390c76 0x40af810b10a2)))) (q (q (q (w 0xaa010c0070146 0x95c11380f506aa 0x101427e844906de 0x19c424480210cae) (w 0xb432c86730146 0x205c30885ed0002 0x18642f1860f0f2e 0x15142a886170506)) (q (w 0x159c03e4021800e 0x19c04b805109f6 0x18c31d83750062 0x4043810b00ea) (w 0x1a401182b28057 0x1014044816900ba 0x84033802b0cae 0x15142a886170506))) (q (q (w 0x21c000802d0cb2 0xb432c803d0ffa 0xd4000800b0022 0xd4000866d000e) (w 0x1c38e400b8132 0x2c02687248023 0x8600580bd0e2e 0xfd4341815d0245)) (q (w 0x55439081450d3a 0xc14584c70db6 0x198c00883dd019a 0x42010c0210016) (w 0x2c0108717004a 0x4400080928023 0xa0c01740218016 0x183c30b86230f2e))))) (q (q (q (q (w 0xf7414584c70c22 0x4401080070146 0x39c0f040238016 0x158c00080a30cd2) (w 0x440118021000e 0x1da005c09b0016 0x460b880c50156 0xb9407f86070275)) (q (w 0x592010c16701d2 0x51a011c467001e 0x96491811d0396 0x202008c0110cc5) (w 0x334004402b849e 0x22a434e400982ce 0x4ac0ee809d0012 0xb61db800b0002))) (q (q (w 0xedc23380a9014d 0x1964000869c805f 0x195c00086828063 0x19cc0008720806b) (w 0x774000801c8073 0x9fc058401d876e 0x6400a80eb079e 0x1c7200ac3450142)) (q (w 0x5e0038769002e 0x660eb859d0329 0xeca01ec4fd09dd 0x9434f84570086) (w 0xbd40b6813700c6 0x2c2a6806700e6 0x82c11380f48087 0x17b440b87970506)))) (q (q (q (w 0x1844307861706a6 0x13f427285470aaa 0xda022c4c10912 0x8942db86ad0fce) (w 0x89c22885a50b86 0x13f43908713131a 0x7c00c4037852a 0x1e24240836f0033)) (q (w 0x18d42f6801b0506 0x1e0200fc5430c62 0x112c01b837305a6 0x150c263801f131a) (w 0xa5424484fd0e42 0x26341138032803f 0xaa019c29509fa 0x17e41d4803d0302))) (q (q (w 0x18c4319859b0036 0x13a427380330c72 0x9940848209003e 0x5dc00a82950c8e) (w 0x840a8803500be 0x1c4c00b86630022 0x2c01187250e42 0x2c0618662802b)) (q (w 0x56200ac0150e3e 0x5600a800b0002 0x1c7c2078281038d 0xa5400780c3007e) (w 0x4401080350d3a 0x1c7400a800b0cc6 0x1c0514011800e 0x221c0c68874800f)))))) (q (q (q (q (w 0xa3412582950bea 0x13f42aa800b08ce 0xfc1cd8550802f 0x1504005800f008a) (w 0x17b413c8039098a 0x71c31886231242 0x1c00a8011002e 0x3cc1f180248037)) (q (w 0x5b4018825b026e 0x3c039804300ce 0x19c400080150016 0x1c00d80110002) (w 0x4c40098018801f 0x17fc31a82790f12 0x205c2fd81ef0bda 0x17d401e88870bee))) (q (q (w 0x13942a0855509fa 0x3e00780988023 0x4e007802f0015 0x196432b80d10019) (w 0xfc01681451152 0x3c00580290072 0x1e5c26380030026 0x54c09040038c1e)) (q (w 0x9c139869d0d06 0x4c00786630012 0x14f4030400d8016 0x4940a440158076) (w 0x25200cc00f0242 0x25a00bc013002e 0x5c33882f91346 0xacc110805500da)))) (q (q (q (w 0xa44000804f0202 0x1440088670802f 0x8e4082825f0356 0xc40c6801701ba) (w 0xa4400a80350032 0x4c233800d0002 0x9940208007098e 0x5c00240018016)) (q (w 0x198c020829100a2 0x1600580670012 0x18c24b82d10635 0x1c403d807d0326) (w 0x19c0028079055a 0x198c338818d024e 0x17bc45480310012 0x35431086270f2e))) (w 0xc00085510ede 0x4c2a0800f08ce 0x7400384c70016 0x7800b0072))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h27 h28 h56 h60 h63 h64 h91 h100 h108 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u26 := (R u60 (R u28 (R u27 Z1398 27) 28) 60)
  have u32 := (R u60 (R u28 (R u27 Z1401 27) 28) 60)
  have u20 := (R u60 (R u28 (R u27 Z1403 27) 28) 60)
  have u12 := (R u60 (R u28 (R u27 Z1404 27) 28) 60)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u124 := (R u60 Z3052 60)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2690801 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1109 85),Z2340,Z3827⟩,⟨Z308,Z1542,(R Z2484 u108 108),(R Z3944 u26 26)⟩,⟨(R (R Z617 u92 92) u108 108),Z1811,(R u63 (R u56 Z2814 56) 63),(R Z4037 u26 26)⟩,⟨Z830,Z2052,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z830⟩⟩,⟨⟨(R u65 Z62 65),Z1182,Z2367,Z3873⟩,⟨Z403,Z1635,(R Z2591 u122 122),Z3968⟩,⟨Z681,(R u101 Z1890 101),(R u57 Z2923 57),(R Z4073 u32 32)⟩,⟨Z928,Z2139,Z3517,Z928⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1336 u92 92) u122 122),(R u63 Z2388 63),Z3899⟩,⟨Z495,(R u37 (R u1 Z1666 1) 37),(R u56 Z2648 56),Z3991⟩,⟨Z749,(R u101 Z1933 101),(R u60 (R u57 Z2947 57) 60),Z4100⟩,⟨Z1018,(R Z2196 u59 59),Z3663,Z1018⟩⟩,⟨⟨(R u100 Z182 100),(R u85 Z1488 85),(R Z2429 u127 127),(R (R Z3923 u12 12) u26 26)⟩,⟨(R u27 Z531 27),(R u100 Z1754 100),(R u101 (R u85 Z2746 85) 101),Z4013⟩,⟨Z807,(R u101 Z1995 101),(R u121 Z3138 121),Z4136⟩,⟨(R u85 Z1066 85),Z2276,Z3760,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1129,Z2344,Z3833⟩,⟨Z333,Z1547,(R u57 Z2490 57),Z3950⟩,⟨Z622,(R u100 Z1851 100),(R (R Z2853 u120 120) u127 127),(R Z4042 u26 26)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u57 Z2067 57),Z3317,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u65 Z66 65),Z1213,Z2372,Z3878⟩,⟨(R u65 Z434 65),Z1642,Z2601,Z3973⟩,⟨Z698,(R u101 Z1895 101),(R (R u57 Z2929 57) u59 59),Z4082⟩,⟨Z934,Z2143,Z3545,Z934⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1340 u92 92) u122 122),(R u63 Z2394 63),Z3905⟩,⟨Z499,(R u101 (R u65 Z1692 65) 101),(R u100 Z2676 100),Z3997⟩,⟨Z772,(R u101 Z1940 101),(R u57 Z2952 57),Z4117⟩,⟨Z1028,Z2214,Z3707,Z1028⟩⟩,⟨⟨(R u100 Z186 100),Z1520,Z2437,(R Z3929 u12 12)⟩,⟨Z545,Z1763,(R u56 Z2766 56),(R Z4020 u20 20)⟩,⟨Z811,(R u101 Z1999 101),(R Z3181 u64 64),Z4146⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2311 101),Z3769,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1156 85),Z2349,Z3859⟩,⟨Z344,(R u63 Z1569 63),Z2562,Z3956⟩,⟨Z657,(R (R u100 Z1866 100) u108 108),(R u56 Z2871 56),(R Z4048 u26 26)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2096 121),Z3339,(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1225,Z2376,Z3882⟩,⟨(R u65 Z447 65),Z1652,(R Z2618 u59 59),(R Z3981 u20 20)⟩,⟨Z715,(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121),Z4086⟩,⟨(R Z959 u20 20),(R (R Z2167 u108 108) u122 122),Z3589,(R Z959 u20 20)⟩⟩,⟨⟨Z173,(R u27 Z1353 27),(R u63 Z2402 63),Z3910⟩,⟨Z504,Z1712,Z2700,Z4001⟩,⟨Z776,(R u37 Z1959 37),(R (R u60 (R Z3073 u59 59) 60) u64 64),Z4124⟩,⟨(R Z1039 u92 92),(R Z2219 u108 108),Z3716,(R Z1039 u92 92)⟩⟩,⟨⟨Z262,Z1530,(R Z2459 u64 64),(R Z3933 u12 12)⟩,⟨(R Z559 u91 91),(R u100 Z1796 100),Z2778,(R Z4025 u20 20)⟩,⟨Z816,(R u56 Z2025 56),Z3204,Z4159⟩,⟨(R u21 Z1080 21),(R u101 Z2322 101),Z3780,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1168 85),Z2361,Z3863⟩,⟨Z399,Z1587,Z2577,(R Z3963 u20 20)⟩,⟨(R Z668 u69 69),(R (R u100 Z1870 100) u108 108),(R (R u56 Z2885 56) u64 64),(R Z4069 u32 32)⟩,⟨Z922,Z2117,Z3458,Z922⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1268 121),Z2380,Z3886⟩,⟨Z486,Z1656,Z2644,(R Z3987 u32 32)⟩,⟨Z723,(R u37 Z1910 37),(R u121 Z2942 121),Z4090⟩,⟨Z981,Z2175,Z3635,Z981⟩⟩,⟨⟨(R u100 Z177 100),(R u21 Z1449 21),Z2415,(R Z3919 u12 12)⟩,⟨Z510,(R u100 Z1750 100),(R u37 (R u21 Z2720 21) 37),Z4005⟩,⟨Z786,(R u37 Z1972 37),(R u57 Z3112 57),Z4131⟩,⟨(R u85 Z1060 85),Z2224,Z3724,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z294 u69 69),Z1538,Z2471,Z3940⟩,⟨(R Z613 u108 108),(R u100 Z1801 100),(R Z2803 u120 120),(R Z4029 u20 20)⟩,⟨Z822,(R u100 Z2044 100),(R Z3209 u122 122),Z822⟩,⟨(R u85 Z1105 85),Z2332,Z3787,(R u85 Z1105 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u85 Z1110 85),Z2341,Z3828⟩,⟨Z309,Z1543,(R Z2486 u108 108),(R Z3946 u32 32)⟩,⟨Z618,Z1817,(R u63 (R u56 Z2815 56) 63),(R Z4039 u26 26)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z2055 100),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z63 65),(R u56 Z1192 56),Z2368,Z3874⟩,⟨Z404,Z1636,(R Z2592 u122 122),Z3970⟩,⟨Z683,(R u101 Z1891 101),(R u57 Z2924 57),(R Z4074 u32 32)⟩,⟨Z929,Z2140,Z3521,Z929⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1337 u92 92) u122 122),Z2389,(R Z3900 u20 20)⟩,⟨Z496,(R u37 (R u1 Z1672 1) 37),(R u60 Z2649 60),Z3992⟩,⟨Z750,(R u101 Z1934 101),(R u60 (R u57 Z2948 57) 60),Z4114⟩,⟨Z1019,Z2209,Z3665,Z1019⟩⟩,⟨⟨(R u100 Z183 100),Z1496,(R Z2432 u127 127),(R (R Z3925 u12 12) u32 32)⟩,⟨Z539,Z1755,Z2753,Z4014⟩,⟨Z808,(R u101 Z1996 101),Z3158,Z4139⟩,⟨(R u85 Z1068 85),(R u101 Z2304 101),Z3762,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1131 21),Z2345,Z3835⟩,⟨Z334,Z1551,Z2511,Z3951⟩,⟨Z645,(R u100 Z1856 100),(R (R Z2856 u120 120) u127 127),(R Z4043 u26 26)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2070 57),Z3318,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1216,Z2373,Z3879⟩,⟨(R u65 Z437 65),Z1646,Z2606,Z3975⟩,⟨Z700,(R u101 Z1896 101),(R u121 Z2935 121),Z4083⟩,⟨Z936,Z2161,Z3572,Z936⟩⟩,⟨⟨(R u65 Z130 65),(R u28 (R u27 Z1346 27) 28),(R u63 Z2398 63),Z3907⟩,⟨Z500,(R u101 (R u65 Z1698 65) 101),Z2677,Z3998⟩,⟨Z773,(R u101 Z1941 101),(R u57 Z2954 57),Z4118⟩,⟨Z1031,Z2215,Z3708,Z1031⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z1521 u26 26) u32 32),Z2446,(R Z3930 u12 12)⟩,⟨Z547,Z1765,(R u56 Z2767 56),(R Z4021 u20 20)⟩,⟨Z813,Z2011,(R Z3184 u64 64),Z4149⟩,⟨Z1076,(R u101 Z2313 101),Z3775,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1157 85),Z2356,Z3860⟩,⟨(R Z348 u69 69),(R u63 (R u27 Z1571 27) 63),Z2563,Z3959⟩,⟨Z660,(R u100 Z1867 100),(R (R u56 Z2880 56) u64 64),(R Z4065 u32 32)⟩,⟨Z883,(R u121 Z2100 121),Z3341,Z883⟩⟩,⟨⟨Z87,(R Z1231 u120 120),Z2377,Z3883⟩,⟨Z455,(R Z1653 u92 92),Z2641,(R Z3982 u20 20)⟩,⟨Z718,Z1905,(R u121 Z2939 121),Z4087⟩,⟨Z968,(R Z2168 u122 122),Z3591,Z968⟩⟩,⟨⟨(R u100 Z174 100),(R u27 Z1358 27),Z2409,Z3913⟩,⟨Z505,Z1729,(R u37 (R u21 Z2710 21) 37),Z4002⟩,⟨Z777,(R u37 Z1960 37),Z3105,Z4125⟩,⟨(R Z1040 u92 92),(R Z2220 u108 108),Z3718,(R Z1040 u92 92)⟩⟩,⟨⟨Z284,Z1532,(R Z2460 u64 64),(R Z3934 u12 12)⟩,⟨(R Z564 u91 91),(R u100 Z1798 100),Z2796,(R Z4026 u20 20)⟩,⟨Z819,(R u56 Z2027 56),(R Z3205 u122 122),Z819⟩,⟨(R u21 Z1085 21),Z2325,Z3782,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1169 85),Z2362,Z3864⟩,⟨Z400,(R (R Z1601 u91 91) u127 127),Z2586,(R Z3964 u26 26)⟩,⟨(R Z669 u69 69),(R u37 Z1878 37),(R u57 Z2915 57),(R Z4070 u32 32)⟩,⟨Z923,Z2128,Z3467,Z923⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1271 121),Z2381,(R Z3895 u12 12)⟩,⟨Z488,(R Z1657 u92 92),Z2645,(R Z3988 u32 32)⟩,⟨Z724,(R u37 Z1911 37),(R u121 Z2943 121),Z4092⟩,⟨(R Z983 u91 91),(R Z2191 u59 59),Z3644,(R Z983 u91 91)⟩⟩,⟨⟨Z178,Z1470,Z2417,(R Z3920 u12 12)⟩,⟨Z512,(R u100 Z1751 100),(R u101 (R u85 Z2736 85) 101),Z4006⟩,⟨Z792,(R u101 Z1985 101),(R u63 (R u57 Z3117 57) 63),Z4133⟩,⟨(R u85 Z1061 85),(R u60 Z2226 60),Z3756,(R u85 Z1061 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1539,Z2476,Z3941⟩,⟨(R (R Z614 u92 92) u108 108),Z1808,Z2806,(R Z4032 u20 20)⟩,⟨Z824,Z2046,(R Z3210 u122 122),Z824⟩,⟨(R u85 Z1106 85),Z2333,Z3789,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1111 85),Z2342,Z3829⟩,⟨(R Z323 u5 5),Z1544,(R Z2487 u108 108),Z3947⟩,⟨Z619,(R u100 Z1845 100),(R u63 Z2823 63),(R Z4040 u26 26)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2061 u120 120),Z3306,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u56 Z1198 56),Z2369,Z3875⟩,⟨Z405,Z1640,(R Z2593 u122 122),Z3971⟩,⟨Z687,(R u101 Z1892 101),(R u57 Z2925 57),(R Z4077 u32 32)⟩,⟨Z930,Z2141,Z3524,Z930⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1338 u92 92) u122 122),(R u63 Z2390 63),(R Z3901 u26 26)⟩,⟨Z497,(R u37 (R u1 Z1677 1) 37),(R u60 (R u56 Z2652 56) 60),Z3995⟩,⟨Z751,(R u101 Z1936 101),(R u60 (R u57 Z2949 57) 60),Z4115⟩,⟨Z1022,Z2211,Z3668,Z1022⟩⟩,⟨⟨Z184,Z1500,(R Z2434 u127 127),(R Z3926 u12 12)⟩,⟨Z542,Z1757,(R u56 Z2764 56),(R (R Z4017 u20 20) u26 26)⟩,⟨Z809,(R u101 Z1997 101),(R Z3179 u64 64),Z4141⟩,⟨(R u85 Z1069 85),(R u101 Z2307 101),Z3763,(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1133 21),Z2346,Z3854⟩,⟨Z336,Z1553,(R u121 Z2516 121),Z3952⟩,⟨Z647,(R u100 Z1857 100),(R u56 Z2860 56),(R Z4044 u26 26)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u57 Z2080 57),Z3327,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1219,Z2374,Z3880⟩,⟨(R u65 Z443 65),Z1647,(R Z2615 u59 59),Z3976⟩,⟨Z709,(R u101 Z1898 101),(R u121 Z2936 121),Z4084⟩,⟨(R u27 Z954 27),(R (R Z2164 u108 108) u122 122),Z3578,(R u27 Z954 27)⟩⟩,⟨⟨Z139,(R u28 (R u27 Z1347 27) 28),(R u63 Z2399 63),Z3908⟩,⟨Z501,(R u101 (R u65 Z1703 65) 101),(R u100 Z2683 100),Z3999⟩,⟨Z774,Z1957,(R u121 Z3039 121),Z4119⟩,⟨(R Z1036 u92 92),(R Z2217 u108 108),Z3710,(R Z1036 u92 92)⟩⟩,⟨⟨Z247,Z1527,(R Z2456 u64 64),(R Z3931 u12 12)⟩,⟨Z551,(R Z1787 u36 36),(R u56 Z2768 56),(R Z4023 u20 20)⟩,⟨Z814,(R u56 Z2019 56),Z3198,Z4152⟩,⟨(R u21 Z1077 21),(R u101 Z2317 101),Z3776,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1159 85),Z2358,Z3861⟩,⟨(R Z352 u69 69),(R u63 (R u27 Z1572 27) 63),Z2565,Z3961⟩,⟨(R Z665 u69 69),(R (R u100 Z1868 100) u108 108),(R (R u56 Z2881 56) u64 64),(R Z4066 u32 32)⟩,⟨(R (R Z904 u20 20) u26 26),(R u121 Z2102 121),Z3385,(R (R Z904 u20 20) u26 26)⟩⟩,⟨⟨(R u1 Z103 1),Z1235,Z2378,Z3884⟩,⟨Z459,(R Z1654 u92 92),Z2642,(R Z3983 u26 26)⟩,⟨Z720,(R u37 Z1906 37),(R u121 Z2940 121),Z4088⟩,⟨Z969,(R (R Z2169 u108 108) u122 122),Z3598,Z969⟩⟩,⟨⟨Z175,(R (R u27 Z1367 27) u59 59),Z2412,Z3916⟩,⟨Z506,(R Z1735 u36 36),(R u37 (R u21 Z2716 21) 37),Z4003⟩,⟨Z779,(R u37 Z1961 37),(R u63 (R u57 Z3106 57) 63),Z4126⟩,⟨(R Z1041 u92 92),(R Z2221 u108 108),Z3719,(R Z1041 u92 92)⟩⟩,⟨⟨Z287,Z1533,(R Z2461 u64 64),(R Z3935 u12 12)⟩,⟨Z592,(R u100 Z1799 100),Z2797,(R Z4027 u20 20)⟩,⟨Z820,(R u56 Z2031 56),(R Z3206 u122 122),Z820⟩,⟨(R u85 Z1103 85),Z2329,Z3784,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1170 85),Z2365,Z3866⟩,⟨Z401,(R (R Z1605 u91 91) u127 127),(R Z2588 u122 122),(R Z3966 u32 32)⟩,⟨(R Z670 u69 69),(R u37 (R Z1888 u5 5) 37),(R u57 Z2916 57),(R Z4071 u32 32)⟩,⟨Z924,Z2135,Z3488,Z924⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1280 121),Z2382,Z3897⟩,⟨Z489,(R Z1658 u92 92),Z2646,Z3989⟩,⟨Z747,(R u37 Z1913 37),(R u121 Z2944 121),Z4094⟩,⟨(R Z988 u91 91),(R Z2193 u59 59),Z3645,(R Z988 u91 91)⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1481 85),Z2421,(R Z3921 u12 12)⟩,⟨(R u27 Z528 27),(R u100 Z1752 100),(R u101 (R u85 Z2742 85) 101),Z4007⟩,⟨Z804,(R u101 Z1986 101),(R u63 (R u57 Z3118 57) 63),Z4134⟩,⟨(R u85 Z1064 85),(R u60 Z2229 60),Z3758,(R u85 Z1064 85)⟩⟩,⟨⟨(R Z297 u69 69),Z1540,(R Z2482 u108 108),Z3942⟩,⟨(R (R Z615 u92 92) u108 108),Z1809,(R u63 (R u56 Z2811 56) 63),(R (R Z4035 u26 26) u32 32)⟩,⟨Z825,(R u100 Z2048 100),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z825⟩,⟨(R u85 Z1107 85),Z2335,Z3816,(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1112 85),Z2343,Z3830⟩,⟨Z331,Z1545,Z2488,Z3948⟩,⟨Z621,(R u100 Z1850 100),Z2851,(R Z4041 u26 26)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2064,(R (R (R Z3311 u120 120) u124 124) u127 127),(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1203 u20 20) u32 32),Z2371,Z3876⟩,⟨(R u1 Z408 1),Z1641,Z2594,Z3972⟩,⟨Z695,(R u101 Z1894 101),(R u57 Z2926 57),Z4081⟩,⟨Z932,Z2142,Z3525,Z932⟩⟩,⟨⟨(R u65 Z128 65),(R Z1339 u122 122),(R u63 Z2392 63),(R Z3903 u32 32)⟩,⟨Z498,(R u37 (R u1 Z1678 1) 37),(R u60 (R u56 Z2658 56) 60),Z3996⟩,⟨Z771,(R u101 Z1937 101),(R u57 Z2951 57),Z4116⟩,⟨Z1027,Z2213,Z3670,Z1027⟩⟩,⟨⟨(R u100 Z185 100),Z1510,Z2435,(R Z3927 u12 12)⟩,⟨Z543,Z1758,(R u56 Z2765 56),(R (R Z4019 u20 20) u32 32)⟩,⟨Z810,(R u101 Z1998 101),(R Z3180 u64 64),Z4143⟩,⟨(R u85 Z1073 85),(R u101 Z2310 101),Z3764,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1144 21),Z2348,Z3858⟩,⟨Z343,(R u63 (R u27 Z1566 27) 63),Z2541,Z3953⟩,⟨Z648,(R (R u100 Z1865 100) u108 108),(R u56 Z2862 56),(R Z4045 u26 26)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u121 Z2093 121),Z3328,(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1222,Z2375,Z3881⟩,⟨(R u65 Z446 65),Z1648,(R Z2616 u59 59),Z3979⟩,⟨Z713,(R u101 Z1901 101),(R u121 Z2937 121),Z4085⟩,⟨(R u27 Z956 27),(R (R Z2166 u108 108) u122 122),Z3579,(R u27 Z956 27)⟩⟩,⟨⟨Z172,(R u28 (R u27 Z1349 27) 28),(R u63 Z2401 63),Z3909⟩,⟨Z502,(R u101 (R u65 Z1704 65) 101),(R u100 Z2689 100),Z4000⟩,⟨Z775,Z1958,(R u60 (R u28 Z3072 28) 60),Z4122⟩,⟨(R Z1037 u92 92),(R Z2218 u108 108),Z3713,(R Z1037 u92 92)⟩⟩,⟨⟨Z261,Z1529,(R Z2458 u64 64),(R Z3932 u12 12)⟩,⟨Z556,(R Z1788 u36 36),Z2770,(R Z4024 u20 20)⟩,⟨Z815,(R u56 Z2021 56),Z3200,Z4158⟩,⟨(R u21 Z1078 21),(R u101 Z2320 101),Z3778,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1166 85),Z2359,Z3862⟩,⟨Z386,Z1582,Z2567,Z3962⟩,⟨(R Z666 u69 69),(R (R u100 Z1869 100) u108 108),(R (R u56 Z2884 56) u64 64),(R Z4068 u32 32)⟩,⟨Z920,(R u121 Z2106 121),Z3412,Z920⟩⟩,⟨⟨(R u1 Z104 1),(R u57 (R u27 Z1248 27) 57),Z2379,Z3885⟩,⟨(R (R Z480 u12 12) u26 26),(R Z1655 u92 92),Z2643,(R Z3984 u26 26)⟩,⟨Z721,(R u37 Z1907 37),(R u121 Z2941 121),Z4089⟩,⟨Z972,Z2170,Z3620,Z972⟩⟩,⟨⟨(R u100 Z176 100),Z1447,Z2413,(R Z3918 u12 12)⟩,⟨Z507,(R u100 Z1749 100),(R u37 (R u21 Z2719 21) 37),Z4004⟩,⟨Z781,(R u37 Z1970 37),(R u57 Z3111 57),Z4128⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2222,Z3722,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z288,Z1537,Z2465,(R Z3938 u12 12)⟩,⟨(R Z612 u92 92),(R u100 Z1800 100),(R Z2802 u120 120),(R Z4028 u20 20)⟩,⟨Z821,(R u100 Z2042 100),(R Z3207 u122 122),Z821⟩,⟨(R u85 Z1104 85),Z2330,Z3786,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1180,Z2366,Z3868⟩,⟨Z402,Z1634,(R Z2589 u122 122),Z3967⟩,⟨Z671,(R u101 Z1889 101),(R u57 Z2917 57),(R Z4072 u32 32)⟩,⟨Z925,Z2138,Z3501,Z925⟩⟩,⟨⟨(R u65 Z118 65),Z1331,(R u63 Z2385 63),Z3898⟩,⟨Z491,Z1659,Z2647,Z3990⟩,⟨Z748,(R u101 Z1932 101),(R (R u121 Z2945 121) u122 122),Z4099⟩,⟨Z1016,(R Z2194 u59 59),Z3651,Z1016⟩⟩,⟨⟨Z181,(R u85 Z1487 85),Z2426,(R (R Z3922 u12 12) u20 20)⟩,⟨(R u27 Z529 27),(R u100 Z1753 100),(R u101 (R u85 Z2745 85) 101),Z4008⟩,⟨Z806,(R u101 Z1987 101),(R u121 Z3137 121),Z4135⟩,⟨(R u85 Z1065 85),(R u60 Z2235 60),Z3759,(R u85 Z1065 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1541,(R Z2483 u108 108),(R Z3943 u20 20)⟩,⟨(R (R Z616 u92 92) u108 108),Z1810,(R u56 Z2813 56),(R Z4036 u26 26)⟩,⟨Z827,(R u100 Z2050 100),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z827⟩,⟨(R u85 Z1108 85),Z2339,Z3826,(R u85 Z1108 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
