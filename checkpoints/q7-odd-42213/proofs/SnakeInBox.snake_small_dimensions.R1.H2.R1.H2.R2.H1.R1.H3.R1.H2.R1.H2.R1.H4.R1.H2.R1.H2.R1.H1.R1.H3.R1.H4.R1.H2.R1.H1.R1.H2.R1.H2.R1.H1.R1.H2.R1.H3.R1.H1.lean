import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2695201 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326265) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 14228062292) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 141302345474257)) (node (node (lf 95118293082253) (lf 3359079) (lf 95118293082253) (lf 95118293082253)) (lf 3020201997) (lf 15906480269) (lf 2056427)) (node (node (lf 7822230218758660702340) (lf 105563317338136) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3557187603) (lf 12544200348022960848916) (lf 2007251)) (node (node (lf 1302559) (lf 1925283) (lf 1302559) (lf 1302559)) (lf 95507501207548606221221916) (lf 123709890977949) (lf 141304224686305))) (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 15772450916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1630279) (lf 107598678076773038304280644)) (node (node (lf 113810124972175) (lf 3391859) (lf 113810124972175) (lf 113810124972175)) (lf 4228259887) (lf 14027448463) (lf 139104396091565)) (node (node (lf 1761439) (lf 98966515908636) (lf 1761439) (lf 1761439)) (lf 103915996881045) (lf 1540282755446358086) (lf 8121131061)) (node (node (lf 53328528793629) (lf 15771959336) (lf 53328528793629) (lf 53328528793629)) (lf 139100905906333) (lf 9298167940976811344028) (lf 3482023))) (node (node (node (lf 2617368583) (lf 3375445) (lf 2617368583) (lf 2617368583)) (lf 2751782921) (lf 1477237857080344584) (lf 1612345847780524070)) (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (lf 12819226767) (lf 7584096337) (lf 132507191861423)) (node (node (lf 50029859676187) (lf 105563719991326) (lf 50029859676187) (lf 50029859676187)) (lf 3557105689) (lf 123159866671256) (lf 2056315)) (node (node (lf 53330676293649) (lf 12885450816) (lf 53330676293649) (lf 53330676293649)) (lf 12819325087) (lf 6376087583) (lf 3359007))) (node (node (node (lf 84122371432583) (lf 3277149) (lf 84122371432583) (lf 84122371432583)) (lf 10994736881380318609442) (lf 6241787981) (lf 66527500738601)) (node (node (lf 99516339626131) (lf 105562780467216) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849705) (lf 5839167571) (lf 9445818464107209818288)) (node (node (lf 33537319477275) (lf 12885426211) (lf 33537319477275) (lf 33537319477275)) (lf 12819341499) (lf 68725718605853) (lf 14020088509751603462204)) (node (node (lf 123708011454621) (lf 15301640259) (lf 123708011454621) (lf 123708011454621)) (lf 141300197728433) (lf 53332690051105) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3309885) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 14362173526) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5704818693) (lf 141302345441441)) (node (node (lf 918828891648401540) (lf 3506535) (lf 918828891648401540) (lf 918828891648401540)) (lf 12685025453) (lf 6376005711) (lf 62129722662957)) (node (node (lf 14429659283) (lf 117657945423896) (lf 14429659283) (lf 14429659283)) (lf 12148170899) (lf 12544308438262509764628) (lf 2023635)) (node (node (lf 52231030431771) (lf 1335416) (lf 52231030431771) (lf 52231030431771)) (lf 103916399665309) (lf 123709890928845) (lf 141304157569248))) (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 16107044971) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5839052807) (lf 130307766132901)) (node (node (lf 927837191354310790) (lf 3375481) (lf 927837191354310790) (lf 927837191354310790)) (lf 3154436111) (lf 16040845519) (lf 139104127393965)) (node (node (lf 1677893641) (lf 117658213859356) (lf 1677893641) (lf 1677893641)) (lf 1098981675319574676) (lf 1540282755446358086) (lf 7852564565)) (node (node (lf 35736342749201) (lf 105565196386356) (lf 35736342749201) (lf 35736342749201)) (lf 1564735) (lf 1826911) (lf 3375377))) (node (node (node (lf 11208302727) (lf 3490133) (lf 11208302727) (lf 11208302727)) (lf 7046832169) (lf 1695949) (lf 8121032805)) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 101553901350691461298487312) (lf 13577312605488510992464)) (node (node (lf 102815008792731) (lf 117658348077086) (lf 102815008792731) (lf 102815008792731)) (lf 8120705065) (lf 104576584825608357357961242) (lf 1007707)) (node (node (lf 123705863954589) (lf 123158187999296) (lf 123705863954589) (lf 123705863954589)) (lf 4362592317) (lf 6375989279) (lf 3227941))) (node (node (node (lf 92918464454789) (lf 3408225) (lf 92918464454789) (lf 92918464454789)) (lf 1925293) (lf 7315497029) (lf 7584161833)) (node (node (lf 99516339658901) (lf 123154966773776) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 5839151123) (lf 958563)) (node (node (lf 88521223397525) (lf 1335363) (lf 88521223397525) (lf 88521223397525)) (lf 1548349) (lf 68725987057741) (lf 9445872513900345131228)) (node (node (lf 123708011454609) (lf 16107044931) (lf 123708011454609) (lf 123708011454609)) (lf 1153027620231151776) (lf 1585320401457348640) (lf 3178801)))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 138552827412566) (lf 125905692598437) (lf 125905692598437)) (lf 97926681115943859833552900) (lf 9445746397716005126304)) (node (node (lf 17043571204103) (lf 3342701) (lf 17043571204103) (lf 17043571204103)) (lf 11611185293) (lf 7449731143) (lf 68726792429613)) (node (node (lf 1253511) (lf 15771828248) (lf 1253511) (lf 1253511)) (lf 3557187621) (lf 9003002018649834406084) (lf 2056371)) (node (node (lf 10805829787) (lf 105564391079976) (lf 10805829787) (lf 10805829787)) (lf 106115557138589) (lf 123709890863261) (lf 3187075))) (node (node (node (lf 13221601413) (lf 3244363) (lf 13221601413) (lf 13221601413)) (node (lf 96218610196615) (lf 16912449643) (lf 96218610196615) (lf 96218610196615)) (lf 117661100425350) (lf 8707908163813707907236)) (node (node (lf 7674566190327676371080) (lf 3473785) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 91277957943850287122137102) (lf 6510223439) (lf 1957999)) (node (node (lf 14563877013) (lf 15771861020) (lf 14563877013) (lf 14563877013)) (lf 1564851) (lf 9076798002144061571270) (lf 16980549861)) (node (node (lf 35736342732825) (lf 117659824472116) (lf 35736342732825) (lf 35736342732825)) (lf 4228341791) (lf 53332690001999) (lf 3424537))) (node (node (node (lf 1630343) (lf 3424599) (lf 1630343) (lf 1630343)) (lf 128104984289447) (lf 1695939) (lf 925801)) (node (node (lf 29139004497941) (lf 3506559) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446957) (lf 132506252353741) (lf 132507192107241)) (node (node (lf 120409073885339) (lf 15771877406) (lf 120409073885339) (lf 120409073885339)) (lf 1405189058732654616) (lf 14967070875) (lf 1135045110511911098)) (node (node (lf 106113677910161) (lf 131954281152576) (lf 106113677910161) (lf 106113677910161)) (lf 11806208975238779502624) (lf 123710025162959) (lf 3326247))) (node (node (node (lf 756688309476966532) (lf 3514795) (lf 756688309476966532) (lf 756688309476966532)) (lf 1532067) (lf 100344827939109294114897932) (lf 15638233256)) (node (node (lf 117110136316053) (lf 9664659472) (lf 117110136316053) (lf 117110136316053)) (lf 132503030833297) (lf 14698602707) (lf 1007667)) (node (node (lf 121508719763613) (lf 14362001443) (lf 121508719763613) (lf 121508719763613)) (lf 35738221977645) (lf 51132995575837) (lf 9335178535360133824700)) (node (node (lf 303139) (lf 16912449603) (lf 303139) (lf 303139)) (lf 1597507) (lf 123710025212121) (lf 3227955)))) (node (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 131956428636256) (lf 99517413499013) (lf 99517413499013)) (lf 1026937276964839618) (lf 1053967672365564066)) (node (node (lf 87420906365063) (lf 3441009) (lf 87420906365063) (lf 87420906365063)) (lf 15906218125) (lf 100949364644900102929432590) (lf 139104396091621)) (node (node (lf 14429708435) (lf 86871887822876) (lf 14429708435) (lf 14429708435)) (lf 3557072917) (lf 9003002017000365523092) (lf 2007157)) (node (node (lf 1318945) (lf 117659019165736) (lf 1318945) (lf 1318945)) (lf 139101174472861) (lf 139103053717661) (lf 3326211))) (node (node (node (lf 7231862348606289805445) (lf 3391821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1384489) (lf 16912449656) (lf 1384489) (lf 1384489)) (lf 7047094341) (lf 7449894983)) (node (node (lf 7674638256168252833928) (lf 3219847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 6510223437) (lf 7584210991)) (node (node (lf 972865490711117960) (lf 10603487262) (lf 972865490711117960) (lf 972865490711117960)) (lf 135252682358950) (lf 123709622493337) (lf 16443547829)) (node (node (lf 53330676293661) (lf 15772057652) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405471) (lf 53332689936415) (lf 3326235))) (node (node (node (lf 1677795333) (lf 3359067) (lf 1677795333) (lf 1677795333)) (lf 1044928033423917192) (lf 1925339) (lf 860201)) (node (node (lf 46732801187861) (lf 86871082516496) (lf 46732801187861) (lf 46732801187861)) (lf 91880723694654925561987088) (lf 1080987069898670284) (lf 141303419314353)) (node (node (lf 981871590655615122) (lf 11274616867) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228358203) (lf 68725987057755) (lf 14020088513050675347516)) (node (node (lf 106113677893785) (lf 14228676692) (lf 106113677893785) (lf 106113677893785)) (lf 106115691323553) (lf 1008928926708908190) (lf 3506473))) (node (node (node (lf 24740957921293) (lf 3424613) (lf 24740957921293) (lf 24740957921293)) (lf 3288703013) (lf 14832738501) (lf 1007723)) (node (node (lf 117110136283269) (lf 10200834072) (lf 117110136283269) (lf 117110136283269)) (lf 132504104607889) (lf 51132995625029) (lf 13651140117477859147826)) (node (node (lf 8117288054694580748428) (lf 15301640227) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311901) (lf 105181121531399715726917660) (lf 210014909087806)) (node (node (lf 1351843) (lf 125358553464916) (lf 1351843) (lf 1351843)) (lf 1614019) (lf 141302345490593) (lf 3522869))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391803) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 138552693194836) (lf 55528894341157) (lf 55528894341157)) (lf 5704884293) (lf 123709890896033)) (node (node (lf 112710479126669) (lf 3408231) (lf 112710479126669) (lf 112710479126669)) (lf 7315234853) (lf 8707854109071898083468) (lf 1941613)) (node (node (lf 7822230220957885309060) (lf 10201096216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11289668610479358230546) (lf 12544308438262509879316) (lf 2007219)) (node (node (lf 34636831121435) (lf 16107044899) (lf 34636831121435) (lf 34636831121435)) (lf 106115557187765) (lf 139103053766869) (lf 141304224686273))) (node (node (node (lf 4630814725) (lf 3375433) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 131956697071716) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 5839118407) (lf 107598678076773038304280612)) (node (node (lf 113811198713999) (lf 3506547) (lf 113811198713999) (lf 113811198713999)) (lf 3288719375) (lf 14966972615) (lf 132507057627309)) (node (node (lf 1761415) (lf 105563585773596) (lf 1761415) (lf 1761415)) (lf 134702322458773) (lf 188022797295698) (lf 8389566565)) (node (node (lf 18144022437905) (lf 131952670539816) (lf 18144022437905) (lf 18144022437905)) (lf 7084401006900703232156) (lf 9298167940976811278492) (lf 3514795))) (node (node (node (lf 4765048839) (lf 3391829) (lf 4765048839) (lf 4765048839)) (lf 3288670245) (lf 1477237857751449608) (lf 1612349146718060582)) (node (node (lf 14161191059) (lf 3506557) (lf 14161191059) (lf 14161191059)) (lf 16040583343) (lf 6510223377) (lf 131407344681134)) (node (node (lf 32437673615379) (lf 10603749406) (lf 32437673615379) (lf 32437673615379)) (lf 8120606761) (lf 1794139) (lf 1024123)) (node (node (lf 88521357631641) (lf 13087801408) (lf 88521357631641) (lf 88521357631641)) (lf 12819226783) (lf 6376054863) (lf 3440927))) (node (node (node (lf 92918464454791) (lf 3211615) (lf 92918464454791) (lf 92918464454791)) (lf 1433773) (lf 7315529805) (lf 7047258153)) (node (node (lf 117108525670547) (lf 13087408144) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783057) (lf 6107603027) (lf 9445818464106941382832)) (node (node (lf 51129237069845) (lf 12886237248) (lf 51129237069845) (lf 51129237069845)) (lf 12685107355) (lf 53332555767885) (lf 139105067180253)) (node (node (lf 106113677861009) (lf 15302418532) (lf 106113677861009) (lf 106113677861009)) (lf 141300197728417) (lf 53332689952801) (lf 3309867)))) (node (node (node (node (lf 1597573) (lf 3326269) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 15772336214) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 6778560517) (lf 9445746397716005191888)) (node (node (lf 918828892453732493) (lf 3178861) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879686285) (lf 7449747535) (lf 68727060930637)) (node (node (lf 10671562887) (lf 123155503644696) (lf 10671562887) (lf 10671562887)) (lf 1532083) (lf 121510599237781) (lf 2023603)) (node (node (lf 10551816850933027127310) (lf 16912449571) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 139100906021045) (lf 139103322218709) (lf 141304157438144))) (node (node (node (lf 13221568645) (lf 3490121) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 16108052592) (lf 1368103) (lf 1368103)) (lf 581639) (lf 130307497435301)) (node (node (lf 82209907429028706310520840) (lf 3408249) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 7449468967) (lf 16040714383) (lf 8855504637150434525356)) (node (node (lf 1261025489527668744) (lf 123155772080156) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1098977826827436180) (lf 14967054551) (lf 7852564533)) (node (node (lf 53328528793617) (lf 12080144436) (lf 53328528793617) (lf 53328528793617)) (lf 4362592315) (lf 53332690034775) (lf 3358995))) (node (node (node (lf 1171591) (lf 3539285) (lf 1171591) (lf 1171591)) (lf 89464347790445215167578120) (lf 1679555) (lf 860261)) (node (node (lf 46730922074131) (lf 3408255) (lf 46730922074131) (lf 46730922074131)) (lf 62125695688721) (lf 132506252353743) (lf 13577312605488510992432)) (node (node (lf 120407194837147) (lf 123155906297886) (lf 120407194837147) (lf 120407194837147)) (lf 8120705049) (lf 14967087323) (lf 1007675)) (node (node (lf 88521357598865) (lf 125357211287616) (lf 88521357598865) (lf 88521357598865)) (lf 35738356260897) (lf 105784551419033653416149022) (lf 3309861))) (node (node (node (lf 92919001325701) (lf 3440993) (lf 92919001325701) (lf 92919001325701)) (lf 1433763) (lf 5167947789) (lf 8121032745)) (node (node (lf 117108525703317) (lf 125353990062096) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833321) (lf 14430150867) (lf 958547)) (node (node (lf 103914654638235) (lf 1597603) (lf 103914654638235) (lf 103914654638235)) (lf 35738222026805) (lf 53332555702301) (lf 9445872513900345131196)) (node (node (lf 7084274890716363292816) (lf 16107724912) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9445602264933595480224) (lf 12986944728738600452128) (lf 3211569)))) (node (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 99517145063557) (lf 125359358771296) (lf 99517145063557) (lf 99517145063557)) (lf 125908377247941) (lf 9445746397715736690848)) (node (node (lf 25840603766799) (lf 3285391) (lf 25840603766799) (lf 25840603766799)) (lf 15906218149) (lf 5302181903) (lf 110016382146554406048989228)) (node (node (lf 14429659271) (lf 131951596797976) (lf 14429659271) (lf 14429659271)) (lf 29140480991253) (lf 8117540287063797563540) (lf 1859763)) (node (node (lf 10671579279) (lf 11274838056) (lf 10671579279) (lf 10671579279)) (lf 139101174472885) (lf 139103322218653) (lf 3227907))) (node (node (node (lf 11074183301) (lf 3260747) (lf 11074183301) (lf 11074183301)) (node (lf 11342766215) (lf 16913358972) (lf 11342766215) (lf 11342766215)) (lf 5436399685) (lf 9003056068993060733092)) (node (node (lf 7674638247921714299016) (lf 3506553) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702695) (lf 7583965263) (lf 925807)) (node (node (lf 10805780617) (lf 131951865233436) (lf 10805780617) (lf 10805780617)) (lf 1564839) (lf 123709622509781) (lf 16980549845)) (node (node (lf 53328528777241) (lf 123157382692916) (lf 53328528777241) (lf 53328528777241)) (lf 4228243487) (lf 6510338135) (lf 3473689))) (node (node (node (lf 1122313) (lf 3473751) (lf 1122313) (lf 1122313)) (lf 128104984289445) (lf 1794255) (lf 7584161833)) (node (node (lf 46731190542357) (lf 3539327) (lf 46731190542357) (lf 46731190542357)) (lf 35737416572945) (lf 123709085556881) (lf 132507057856721)) (node (node (lf 102815008776339) (lf 131951999451166) (lf 102815008776339) (lf 102815008776339)) (lf 1405189057927249944) (lf 9224371956933029675162) (lf 2072701)) (node (node (lf 123705863954577) (lf 12885884992) (lf 123705863954577) (lf 123705863954577)) (lf 106115691421873) (lf 123710025162911) (lf 3375401))) (node (node (node (lf 756688309946753158) (lf 3539297) (lf 756688309946753158) (lf 756688309946753158)) (lf 1925307) (lf 14027432133) (lf 893035)) (node (node (lf 99516339626117) (lf 138548129792016) (lf 99516339626117) (lf 99516339626117)) (lf 106114751733905) (lf 14698569875) (lf 811091)) (node (node (lf 121506572181645) (lf 14362632278) (lf 121506572181645) (lf 121506572181645)) (lf 35738221977629) (lf 68725718556701) (lf 9445872510601273245884)) (node (node (lf 319523) (lf 16913031292) (lf 319523) (lf 319523)) (lf 565315) (lf 141302345490653) (lf 3375413)))) (node (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 15033368672) (lf 125906229502117) (lf 125906229502117)) (lf 954875284410613892) (lf 1876069)) (node (node (lf 96216999387271) (lf 3457393) (lf 96216999387271) (lf 96216999387271)) (lf 8707709976289488437388) (lf 14027448519) (lf 132507057823949)) (node (node (lf 1761427) (lf 10469269532) (lf 1761427) (lf 1761427)) (lf 33538661720085) (lf 9003002018649834291348) (lf 8389599349)) (node (node (lf 18144022470681) (lf 123156577386536) (lf 18144022470681) (lf 18144022470681)) (lf 103915996946589) (lf 139103053652125) (lf 3350935))) (node (node (node (lf 1105927) (lf 3359055) (lf 1105927) (lf 1105927)) (lf 2751782949) (lf 5436383241) (lf 6644359207)) (node (node (lf 1812111379) (lf 3375485) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 7583965261) (lf 909391)) (node (node (lf 1269787) (lf 10940039198) (lf 1269787) (lf 1269787)) (lf 4362510377) (lf 123159866687700) (lf 16443416757)) (node (node (lf 35736342700049) (lf 131953475846196) (lf 35736342700049) (lf 35736342700049)) (lf 12953575599) (lf 6510338079) (lf 3391773))) (node (node (node (lf 1677860873) (lf 3391835) (lf 1677860873) (lf 1677860873)) (lf 1044931881915957384) (lf 1053962173398220994) (lf 66528037642341)) (node (node (lf 86321931657363) (lf 10939924496) (lf 86321931657363) (lf 86321931657363)) (lf 91882494582086001678942224) (lf 1008921229322190992) (lf 9445818464107210014928)) (node (node (lf 981886983818403986) (lf 11275624488) (lf 981886983818403986) (lf 981886983818403986)) (lf 4094124059) (lf 53332555816989) (lf 14020088513050675216444)) (node (node (lf 123705863938201) (lf 14362001475) (lf 123705863938201) (lf 123705863938201)) (lf 141300197744817) (lf 1004422578034032798) (lf 3522857))) (node (node (node (lf 42333143965709) (lf 3457381) (lf 42333143965709) (lf 42333143965709)) (lf 4094042157) (lf 15906480325) (lf 1941739)) (node (node (lf 6641530511650192507012) (lf 10939990040) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8855234388183685070992) (lf 51132995624981) (lf 2023669)) (node (node (lf 8117414157133615939732) (lf 15302156388) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810925) (lf 105181121517887267174711324) (lf 210014908956734)) (node (node (lf 1368227) (lf 14227955796) (lf 1368227) (lf 1368227)) (lf 1630403) (lf 123709890961617) (lf 3211577))))) (node (node (node (node (node (lf 1106053) (lf 3522875) (lf 1106053) (lf 1106053)) (node (lf 55528894275589) (lf 123159664394326) (lf 55528894275589) (lf 55528894275589)) (lf 6778626117) (lf 141302345474209)) (node (node (lf 112711552868493) (lf 3424615) (lf 112711552868493) (lf 112711552868493)) (lf 7315365933) (lf 1695823) (lf 68727060930661)) (node (node (lf 10671562899) (lf 13087473688) (lf 10671562899) (lf 10671562899)) (lf 1482931) (lf 12544308434414017740820) (lf 2056439)) (node (node (lf 34636831121423) (lf 16107462768) (lf 34636831121423) (lf 34636831121423)) (lf 106115557187741) (lf 121510733455517) (lf 141304224555201))) (node (node (node (lf 9463472261) (lf 3408201) (lf 9463472261) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 15301804132) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 647239) (lf 107598678058756990325784612)) (node (node (lf 113811198828687) (lf 3309941) (lf 113811198828687) (lf 113811198828687)) (lf 7449485359) (lf 16040714439) (lf 139104127590605)) (node (node (lf 963857191877623942) (lf 13087506460) (lf 963857191877623942) (lf 963857191877623942)) (lf 846776247694688404) (lf 188022327492678) (lf 8389566549)) (node (node (lf 35736342749209) (lf 11275272232) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808194401632412) (lf 9298154428528259072156) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3424597) (lf 9597689991) (lf 9597689991)) (lf 2751766537) (lf 1477237857751433224) (lf 1908841)) (node (node (lf 1269907) (lf 3539325) (lf 1269907) (lf 1269907)) (lf 16040452239) (lf 7583965201) (lf 1974385)) (node (node (lf 10404369013426366930962) (lf 13087522846) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8120606745) (lf 6376104027) (lf 8389615707)) (node (node (lf 88521357631633) (lf 116561118134336) (lf 88521357631633) (lf 88521357631633)) (lf 864796144299262110) (lf 52232641437727) (lf 3522847))) (node (node (node (lf 92919001325703) (lf 3318163) (lf 92919001325703) (lf 92919001325703)) (lf 1417379) (lf 5436448781) (lf 8121098345)) (node (node (lf 117110136283283) (lf 116557896908816) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607919) (lf 5704933395) (lf 9445818463007429755056)) (node (node (lf 85837127663781805736280084) (lf 548899) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819325083) (lf 68725987057749) (lf 141304224522429)) (node (node (lf 123705863905425) (lf 1597547) (lf 123705863905425) (lf 123705863905425)) (lf 869299194305052832) (lf 1585320401457348688) (lf 3326251)))) (node (node (node (node (lf 1204359) (lf 3211583) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 131955757547606) (lf 99517413531813) (lf 99517413531813)) (lf 55531042086981) (lf 8302034753247350751392)) (node (node (lf 918828892453707908) (lf 3195245) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906250925) (lf 5436465167) (lf 68727060930605)) (node (node (lf 1302681) (lf 125354526933016) (lf 1302681) (lf 1302681)) (lf 12550824083) (lf 119311307415701) (lf 2056419)) (node (node (lf 10551960982613844549658) (lf 16912769148) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 139100906021021) (lf 123709890928797) (lf 141303352131776))) (node (node (node (lf 10000375941) (lf 3162443) (lf 10000375941) (lf 10000375941)) (node (lf 10846892702916925472774) (lf 983147) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 5839118407) (lf 9003074085041039229124)) (node (node (lf 82209907429036952849055752) (lf 3424633) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449600047) (lf 8781650092566125265038) (lf 9298240007368015970476)) (node (node (lf 10805780629) (lf 125354795368476) (lf 10805780629) (lf 10805780629)) (lf 9002857884217955877012) (lf 14564384967) (lf 7852433461)) (node (node (lf 53330676293663) (lf 13087703092) (lf 53330676293663) (lf 53330676293663)) (lf 4362592303) (lf 6510338139) (lf 3375385))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (lf 97318121824421) (lf 1794253) (lf 7047258153)) (node (node (lf 29139004465171) (lf 3441023) (lf 29139004465171) (lf 29139004465171)) (lf 62125695672361) (lf 123709085573265) (lf 13577312605488242360368)) (node (node (lf 102814874558611) (lf 125354929586206) (lf 102814874558611) (lf 102814874558611)) (lf 8120508441) (lf 16846135515) (lf 16980599003)) (node (node (lf 106113677910169) (lf 12885778496) (lf 106113677910169) (lf 106113677910169)) (lf 4362592305) (lf 123710025195735) (lf 3227943))) (node (node (node (lf 92919001391241) (lf 3473761) (lf 92919001391241) (lf 92919001391241)) (lf 1532079) (lf 7315628109) (lf 132506789388457)) (node (node (lf 99516071190661) (lf 15771762704) (lf 99516071190661) (lf 99516071190661)) (lf 106114751766673) (lf 14698586323) (lf 1007715)) (node (node (lf 121506840682645) (lf 14227767331) (lf 121506840682645) (lf 121506840682645)) (lf 68723570860085) (lf 68725987057693) (lf 9445872513900345000124)) (node (node (lf 8264866511433774596240) (lf 983107) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1153027620231053472) (lf 1585320401457250336) (lf 3244337)))) (node (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 15033262176) (lf 125906229469349) (lf 125906229469349)) (lf 117111747289221) (lf 9445746396616225063072)) (node (node (lf 43432789811215) (lf 3375473) (lf 43432789811215) (lf 43432789811215)) (lf 12684992653) (lf 7449862223) (lf 110016824881924623630434348)) (node (node (lf 1761433) (lf 10201530392) (lf 1761433) (lf 1761433)) (lf 4094074917) (lf 9003002018649834406036) (lf 1728691)) (node (node (lf 12819095707) (lf 13087604776) (lf 12819095707) (lf 12819095707)) (lf 106115557073053) (lf 139103053717709) (lf 3252619))) (node (node (node (lf 13221666949) (lf 3293515) (lf 13221666949) (lf 13221666949)) (node (lf 11745419399) (lf 16107110512) (lf 11745419399) (lf 11745419399)) (lf 7047012421) (lf 9003074083391570215076)) (node (node (lf 7674638256168252850316) (lf 3539321) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819243183) (lf 5436465169) (lf 7584211023)) (node (node (lf 14563942553) (lf 10469965852) (lf 14563942553) (lf 14563942553)) (lf 2023615) (lf 119311441764505) (lf 16980549813)) (node (node (lf 35736342732817) (lf 125356405981236) (lf 35736342732817) (lf 35736342732817)) (lf 11732417495893935505438) (lf 53332690001951) (lf 3490073))) (node (node (node (lf 1677795335) (lf 3490135) (lf 1677795335) (lf 1677795335)) (lf 792726454291169416) (lf 1925327) (lf 991337)) (node (node (lf 46730922074117) (lf 83572547584016) (lf 46730922074117) (lf 46730922074117)) (lf 62125695639569) (lf 132505178579089) (lf 132507057660081)) (node (node (lf 120407194820755) (lf 10604183582) (lf 120407194820755) (lf 120407194820755)) (lf 1405189058732556312) (lf 1810525) (lf 68727732019293)) (node (node (lf 123708011454623) (lf 138551351017536) (lf 123708011454623) (lf 123708011454623)) (lf 106115691421857) (lf 122610245099679) (lf 3408169))) (node (node (node (lf 756688309946753156) (lf 3375461) (lf 756688309946753156) (lf 756688309946753156)) (lf 1053944579064430754) (lf 14832771277) (lf 909419)) (node (node (lf 117108525670533) (lf 85772107743256) (lf 117108525670533) (lf 117108525670533)) (lf 132504104607913) (lf 8043744303020015894674) (lf 811059)) (node (node (lf 121508719730829) (lf 15033172003) (lf 121508719730829) (lf 121508719730829)) (lf 68723839311925) (lf 68725718491165) (lf 7449862207)) (node (node (lf 417827) (lf 117661971955796) (lf 417827) (lf 417827)) (lf 581699) (lf 123710025212065) (lf 3424565)))) (node (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 138553498501216) (lf 125905692565637) (lf 125905692565637)) (lf 1026932878448541828) (lf 59930430971973)) (node (node (lf 113809185431687) (lf 3482023) (lf 113809185431687) (lf 113809185431687)) (lf 1433647) (lf 14966989007) (lf 132507057823917)) (node (node (lf 1302663) (lf 10940022812) (lf 1302663) (lf 1302663)) (lf 93091568025196665124454420) (lf 1761367) (lf 8121131109)) (node (node (lf 18144022470673) (lf 125355600674856) (lf 18144022470673) (lf 18144022470673)) (lf 139100905971885) (lf 9298167940976811344076) (lf 3416479))) (node (node (node (lf 1006706695) (lf 3490127) (lf 1006706695) (lf 1006706695)) (lf 22542605918217) (lf 7047094281) (lf 1612349146718289990)) (node (node (lf 10109185075051814354963) (lf 3391869) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 11745419407) (lf 5436448785) (lf 909359)) (node (node (lf 17044376608787) (lf 92369580261406) (lf 17044376608787) (lf 17044376608787)) (lf 4362510361) (lf 119311374647448) (lf 2023639)) (node (node (lf 53328528744465) (lf 12080578612) (lf 53328528744465) (lf 53328528744465)) (lf 12953575583) (lf 6376087639) (lf 3440925))) (node (node (node (lf 2751602697) (lf 3440987) (lf 2751602697) (lf 2751602697)) (lf 1044931881915941000) (lf 1679437) (lf 7584161893)) (node (node (lf 99516071190675) (lf 92368640737296) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783081) (lf 1080978823360118928) (lf 9445818464107210014896)) (node (node (lf 981886983952621714) (lf 12080021539) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228341811) (lf 68725718605909) (lf 14020088513050138345532)) (node (node (lf 106113677893777) (lf 14362894422) (lf 106113677893777) (lf 106113677893777)) (lf 141300197744801) (lf 1843297) (lf 3162411))) (node (node (node (lf 86321394720901) (lf 3506533) (lf 86321394720901) (lf 86321394720901)) (lf 7315267629) (lf 13758931085) (lf 1958123)) (node (node (lf 7822122132367603810436) (lf 92369177608216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1466419) (lf 51132995510293) (lf 2056437)) (node (node (lf 8117414157133615939724) (lf 1925155) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570810909) (lf 123709890978005) (lf 210014103650366)) (node (node (lf 1466531) (lf 15772319828) (lf 1466531) (lf 1466531)) (lf 1728707) (lf 141302345474265) (lf 3227961))))) (node (node (node (node (node (lf 1204357) (lf 3178813) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 125358687682646) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6778691653) (lf 141302345441489)) (node (node (lf 95118293049477) (lf 3457383) (lf 95118293049477) (lf 95118293049477)) (lf 11879686309) (lf 5436465223) (lf 62129722662989)) (node (node (lf 1253523) (lf 116558433779736) (lf 1253523) (lf 1253523)) (lf 12550840499) (lf 102762974726246480931749908) (lf 2023651)) (node (node (lf 52231030448159) (lf 983075) (lf 52231030448159) (lf 52231030448159)) (lf 139101174472891) (lf 139103053766813) (lf 141303419248833))) (node (node (node (lf 10000343173) (lf 3424585) (lf 10000343173) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 138553766936676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 712775) (lf 107598678076773038304034852)) (node (node (lf 927837190414786694) (lf 3252619) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228243495) (lf 13893165199) (lf 139104127590573)) (node (node (lf 1253401) (lf 116558702215196) (lf 1253401) (lf 1253401)) (lf 1098981675319574692) (lf 188022797295686) (lf 8389566517)) (node (node (lf 53328528793625) (lf 138549740404776) (lf 53328528793625) (lf 53328528793625)) (lf 9298010295745849426076) (lf 9298167940976408625308) (lf 3383707))) (node (node (node (lf 1122439) (lf 3473749) (lf 1122439) (lf 1122439)) (lf 3288670217) (lf 12175328519692063703106) (lf 7584161893)) (node (node (lf 1728659) (lf 3359103) (lf 1728659) (lf 1728659)) (lf 8781505959783715618958) (lf 62128917192721) (lf 62129856946257)) (node (node (lf 87421711769747) (lf 116558836432926) (lf 87421711769747) (lf 87421711769747)) (lf 4362412057) (lf 6241869851) (lf 8389615675)) (node (node (lf 106113677910173) (lf 117660629778496) (lf 106113677910173) (lf 106113677910173)) (lf 1581121) (lf 6376054815) (lf 3178789))) (node (node (node (lf 84122371432581) (lf 3375457) (lf 84122371432581) (lf 84122371432581)) (lf 1532077) (lf 6241755205) (lf 66528037642281)) (node (node (lf 86321931657349) (lf 117657408552976) (lf 86321931657349) (lf 86321931657349)) (lf 132503030849681) (lf 6107619411) (lf 1007733)) (node (node (lf 85837127663781805736230924) (lf 1597475) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9224227824150620029082) (lf 53332555767837) (lf 139104127525053)) (node (node (lf 123708011454617) (lf 1925315) (lf 123708011454617) (lf 123708011454617)) (lf 1153027620231151792) (lf 12986944728738600452128) (lf 3359023)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 95119098552453) (lf 14362280022) (lf 95119098552453) (lf 95119098552453)) (lf 55531042021381) (lf 9445746397716005191840)) (node (node (lf 1171471) (lf 3309933) (lf 1171471) (lf 1171471)) (lf 12684992677) (lf 6375989319) (lf 68726792429645)) (node (node (lf 14429708441) (lf 10201423896) (lf 14429708441) (lf 14429708441)) (lf 1482805) (lf 121510330671253) (lf 2056403)) (node (node (lf 10551960982613844549646) (lf 98967321215016) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 106115557138605) (lf 139103322218701) (lf 3162371))) (node (node (node (lf 11074117765) (lf 3195211) (lf 11074117765) (lf 11074117765)) (node (lf 11745435815) (lf 1925240) (lf 11745435815) (lf 11745435815)) (lf 113263053914246) (lf 9003074085041039229092)) (node (node (lf 6493974569610265067656) (lf 3449251) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449468943) (lf 1712209) (lf 9298226494919463764140)) (node (node (lf 10268876937) (lf 10469859356) (lf 10268876937) (lf 10268876937)) (lf 1098981675319459988) (lf 14430134471) (lf 112434676557187076642734132)) (node (node (lf 18143888220177) (lf 116560312827956) (lf 18143888220177) (lf 18143888220177)) (lf 4362592287) (lf 53332690034719) (lf 3408153))) (node (node (node (lf 1368199) (lf 3408215) (lf 1368199) (lf 1368199)) (lf 128104447402149) (lf 1925325) (lf 8121098345)) (node (node (lf 46732801122323) (lf 3473791) (lf 46732801122323) (lf 46732801122323)) (lf 35737416605713) (lf 132505178595473) (lf 13577312604388730732592)) (node (node (lf 120407060603027) (lf 10604077086) (lf 120407060603027) (lf 120407060603027)) (lf 1405189058732654632) (lf 14832853147) (lf 16980598971)) (node (node (lf 123705863954585) (lf 15772155968) (lf 123705863954585) (lf 123705863954585)) (lf 4362575921) (lf 123710025195679) (lf 3309863))) (node (node (node (lf 684626317392527492) (lf 3490145) (lf 684626317392527492) (lf 684626317392527492)) (lf 1925295) (lf 7315496973) (lf 16108036324)) (node (node (lf 117108257235077) (lf 131951059927056) (lf 117108257235077) (lf 117108257235077)) (lf 132504104607917) (lf 14295916691) (lf 1007699)) (node (node (lf 121506840682637) (lf 14228414548) (lf 121506840682637) (lf 121506840682637)) (lf 68723570860061) (lf 68725718556749) (lf 9445872513899808129212)) (node (node (lf 1335331) (lf 1597560) (lf 1335331) (lf 1335331)) (lf 1153027620096835744) (lf 1585320401323032608) (lf 3326257)))) (node (node (node (node (lf 873787397950718084) (lf 3506497) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130181) (lf 15772418144) (lf 125905424130181) (lf 125905424130181)) (lf 125908377182341) (lf 827491)) (node (node (lf 43433863536647) (lf 3408241) (lf 43433863536647) (lf 43433863536647)) (lf 15906349229) (lf 7449731087) (lf 110016824868412175078228012)) (node (node (lf 1302675) (lf 138548666662936) (lf 1302675) (lf 1302675)) (lf 4094074901) (lf 9002984002601856041108) (lf 9224480056518695862450)) (node (node (lf 8191210140627843104910) (lf 116559507521576) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139101174472877) (lf 121510330736797) (lf 3293443))) (node (node (node (lf 13221798021) (lf 3342667) (lf 13221798021) (lf 13221798021)) (node (lf 783718705347707014) (lf 138554572243056) (lf 783718705347707014) (lf 783718705347707014)) (lf 4765294601) (lf 9003074085041038983332)) (node (node (lf 7674638256168252850312) (lf 3187075) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702671) (lf 62128917192783) (lf 7584211023)) (node (node (lf 14563877001) (lf 138548935098396) (lf 14563877001) (lf 14563877001)) (lf 2023591) (lf 123709622509721) (lf 16443547861)) (node (node (lf 53328528777233) (lf 12080472116) (lf 53328528777233) (lf 53328528777233)) (lf 12953575611) (lf 6510338127) (lf 3522841))) (node (node (node (lf 1140924421) (lf 3539287) (lf 1140924421) (lf 1140924421)) (lf 1044931881915957412) (lf 1794243) (lf 8121032745)) (node (node (lf 46732801155093) (lf 85771570872336) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446929) (lf 132506252353681) (lf 141303419314385)) (node (node (lf 837756402579759250) (lf 138549069316126) (lf 837756402579759250) (lf 837756402579759250)) (lf 1531963) (lf 53332555817045) (lf 14020088513050675347548)) (node (node (lf 88521223381137) (lf 14227767363) (lf 88521223381137) (lf 88521223381137)) (lf 141300197744829) (lf 122609976598687) (lf 3457321))) (node (node (node (lf 1155085) (lf 3391845) (lf 1155085) (lf 1155085)) (lf 1417261) (lf 15906513101) (lf 876643)) (node (node (lf 117110136348821) (lf 86871619387416) (lf 117110136348821) (lf 117110136348821)) (lf 132503030800529) (lf 1744981) (lf 679987)) (node (node (lf 6936696433977169445004) (lf 15033720928) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723839311917) (lf 105180088500219139439820828) (lf 210014909087838)) (node (node (lf 811043) (lf 123159530176596) (lf 811043) (lf 811043)) (lf 680003) (lf 141302345490649) (lf 3506485)))) (node (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 15301697636) (lf 125906229436549) (lf 125906229436549)) (lf 1026937276495052932) (lf 59930162274341)) (node (node (lf 96217938927759) (lf 3506545) (lf 96217938927759) (lf 96217938927759)) (lf 3288719399) (lf 16040730831) (lf 139104396091597)) (node (node (lf 14429708423) (lf 92369446043676) (lf 14429708423) (lf 14429708423)) (lf 103915996995733) (lf 52232641470535) (lf 8121131093)) (node (node (lf 35736342749213) (lf 11275165736) (lf 35736342749213) (lf 35736342749213)) (lf 139100905971869) (lf 8265136760400524181660) (lf 3449251))) (node (node (node (lf 4764803079) (lf 3178833) (lf 4764803079) (lf 4764803079)) (lf 3288670247) (lf 1477237857751449668) (lf 1612349146718289958)) (node (node (lf 1220755) (lf 3416479) (lf 1220755) (lf 1220755)) (lf 16040452263) (lf 62128917192781) (lf 7449731119)) (node (node (lf 32437673631771) (lf 98966650126366) (lf 32437673631771) (lf 32437673631771)) (lf 8120705077) (lf 123159866687640) (lf 206716307144808)) (node (node (lf 53330676293657) (lf 138550545711156) (lf 53330676293657) (lf 53330676293657)) (lf 106115691307167) (lf 52232909938719) (lf 3522845))) (node (node (node (lf 2751668233) (lf 3178845) (lf 2751668233) (lf 2751668233)) (lf 368675) (lf 5436448837) (lf 8121032805)) (node (node (lf 117108257235091) (lf 98965710602256) (lf 117108257235091) (lf 117108257235091)) (lf 97318524493969) (lf 1728595) (lf 8892402629997261095088)) (node (node (lf 1286173) (lf 12080930868) (lf 1286173) (lf 1286173)) (lf 94905178124558541550665754) (lf 51133398294557) (lf 114852565098911132447113276)) (node (node (lf 123705863938193) (lf 15033983072) (lf 123705863938193) (lf 123705863938193)) (lf 106115557105825) (lf 53332690051153) (lf 3195179))) (node (node (node (lf 95117487743109) (lf 3539301) (lf 95117487743109) (lf 95117487743109)) (lf 4094009381) (lf 14832738445) (lf 1925347)) (node (node (lf 7822230220957885309074) (lf 98966247473176) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 3959857203) (lf 12544308438262509879364) (lf 2007267)) (node (node (lf 8117414157133615890572) (lf 1335403) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570745373) (lf 139103322218715) (lf 1720442135247568958)) (node (node (lf 1859747) (lf 131955623329876) (lf 1859747) (lf 1859747)) (lf 1859779) (lf 123709890961569) (lf 3309881))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a51dc4270a41 0xcba51ec06100ce 0xe6c192c3250e06 0xc9251fc0f30432) (w 0x1dea520c0f30426 0x13842914a438e86 0xa3c1488176948b 0x1d5c37784fe948f)) (q (w 0x1e8446088471493 0x189c43c887b0f3e 0x1e8634284070cba 0x26f2525c6ef0ef5) (w 0x293638c872d0652 0x225c527c8bf10ed 0x1dcc37e876e94a3 0x1dce1c883288edf))) (q (q (w 0x208c529c8c91099 0x110452bc52714ab 0x22f252cc4270cb2 0x29764348a5b917e) (w 0x15a452fc5e90eae 0x1bfc31b4a618d1e 0x1acc3bc46318c62 0x23404e80b28c6f)) (q (w 0xd420e4a6388b6 0x1da428885150d32 0x299627687330e9a 0x5a60b480c102ad) (w 0x5e40bf836302b9 0x29a652987ac94cf 0x144e28d87010a25 0x1ccc3b4870f0a29)))) (q (q (q (w 0x29ae27085028a37 0x29b606e80ed002d 0x22ec537c8c9118d 0x171c3ad877b14e3) (w 0x1bec1944a738e86 0x29de52d889694eb 0x1dfa53cc6c90eae 0x231c3be4a7b8dda)) (q (w 0x1a644da4a7d8f4e 0x27e253fc9bb137e 0x2a064ff8a030d32 0x1da2541c7351471) (w 0xefc13a4a858e0a 0x185c31e43bf8772 0x1eee45f87ba950f 0x2a2646388c91151))) (q (q (w 0x2042545c0f10a29 0x23244204a7d94fa 0x7544e94a8d909a 0x18f2547ca1b12aa) (w 0x22e44174a7b94f6 0x79c0e6894a9523 0x265c29c899a9527 0x2a5e4648866952b)) (q (w 0x2a6e2f68a99918e 0x214a54ec64f0d99 0x189254fc887113a 0x23343bf4aa18de6) (w 0x210a551c8850f3e 0x2a9e4348aa5917e 0x2132554c6990c59 0x2aae2908a97952e))))) (q (q (q (q (w 0x21ba556c7a70fe5 0x1d0c3bb486f90e2 0x2ac64578844955f 0x2ace29086ef0eed) (w 0x2a2a55acaa70bcd 0x288413a4ab78e76 0x2ae60fc820d042a 0x22ea55dc6491425)) (q (w 0x3c44934abd9192 0xba413a4abf9242 0x2b0e17a83ee9583 0x2b164cb80f1131d) (w 0x2802563c8c91129 0x1dba564c9bd01e2 0x1ccc5004acb8d32 0x1cd439989ae959b))) (q (q (w 0x2b4645f8896959f 0x2b4e4dd80f113fd 0x2b563f188651069 0x26f256bc261088e) (w 0xc241944ad98e6a 0x5a56ec0e515b7 0x125c5594adf81ca 0xbd41f344938926)) (q (w 0x2b8610683249567 0x1cd4571c3930ed9 0x1404375850895cb 0x9843cd87e48a03) (w 0x2b9e27585148fcb 0x2ba61cf87350ed9 0x26ba575c74f04e9 0x2afe55f80e901d6)))) (q (q (q (w 0x2bb62cc87330a29 0x9d2577c3050651 0x27bc00b4af1850e 0x1a7c3b74af39312) (w 0x22744234af58b36 0x18942828af790f6 0x244c32d890c95f3 0x2bf61cf832895f7)) (q (w 0x212257fc0f70e66 0x79c4d44b0190e2 0x79c4e24b039366 0x79c4e34b0593ee) (w 0x17e43b64b07940a 0x7e40fd82588bf3 0x2c2e45788ac9613 0x2202586caa51155))) (q (q (w 0x1d243bd4b0f9192 0x2c4e378877a9623 0x182a58ac74d0aa5 0x1a6436e4b178b1e) (w 0x1f8e3f182609633 0x2a74563cac7118d 0x1de258dc6b30efa 0x1c0c3b44b1d958e)) (q (w 0x13cc0a78552963f 0x13ce586873e829f 0x1b92590c2f507d9 0x1db2591c6a105d6) (w 0x292c2914b258e0a 0x7640748138964f 0x24ec4a280169653 0x43c08981091657)))))) (q (q (q (q (q (w 0xc1439a8afc965b 0x444083801695fb 0x7641cc83ee965f 0x2cce45788c09663) (w 0x1d6a56fc0f915bd 0x1d0c3ad4b358ada 0x2ce63a18758966f 0x2cee15d82b307c9)) (q (w 0x36e07380db002d 0x148259ec0e70271 0x2fc00b4b3f8b66 0x2d0e45788509683) (w 0x2d1e2908b45919a 0x21ac5a4c8af104d 0x17b45a6c4431697 0xec41d98260969f))) (q (q (w 0x2d4e453879296a3 0x1ab25aac0030fc2 0x2d5e31686330526 0x9d25acc7510e2d) (w 0x20c25adc38b073a 0x2d4e223800316a6 0x2d763ce88bd0eb5 0xcaa5afca5d0eb5)) (q (w 0x1bb43114b618432 0x1e9c4268b3e96c7 0x22fc4124b659082 0x161c2a94b679086) (w 0xda41e84b698296 0xe8413a4b6b8ee2 0x2a643bd438d871a 0xebc2dd85ed0743)))) (q (q (q (w 0x1e663cd879896db 0x22ea3cdc6f30c41 0x21c442a4b6f94a6 0x2b6e0708ada90ab) (w 0x2bf25b8c0e115f9 0xf2c5214b7381e6 0x22ec46685e90eb6 0x21443d3879f10ce)) (q (w 0x1d0c2708521109a 0x1d5a1e5c5650e4a 0x1bcc28247a78e86 0x159c06c850296eb) (w 0x13042f64b778e5a 0x2dee52e85ee96f3 0x17a25bec3b707d1 0x101c4e54aab9556))) (q (q (w 0x2e0655385e896ff 0x17a25c1c4c10bdd 0x2a5c2f44b8596be 0x2e263468758970f) (w 0x1eda5c5c8711055 0x131c2f647b78f4a 0x2e3e20384fe971b 0x23025c8c0d31241)) (q (w 0x1d5c2808b939562 0x18bc31986830802 0x1bbc2814b958e4a 0x23044248b978eb6) (w 0x1fd43fb879f0f46 0x1e543c980028f3f 0x1e56392879e8f27 0x1e7e2708b650a05))))) (q (q (q (q (w 0x1e8e15d82b307cd 0x1aba3fac4db0db5 0x1abe36e86e308ee 0x25223fbc4af0dc5) (w 0x26d25b2c5b30b76 0x11a43ab4b99880e 0x2e7606485009737 0x1f6a5cfc305064d)) (q (w 0xea43bc4ba18f4a 0x1e963d287f89747 0x9823fcc2f30171 0x1a0c3ab4b5596aa) (w 0x2e9e10d8b9e974b 0x140a3f0c7e104c1 0x18825d4c7571726 0x20c42234bab8dda))) (q (q (w 0x2eb61c182749063 0x18945d7c2010649 0xe6c1c482749763 0x13fc377875a8737) (w 0x2ece3ce8843117a 0x21b444dc89d1135 0x189c5278824976b 0xcc1944bb78882)) (q (w 0x2eee01480709773 0x20a25dec28f0651 0x2f063d98bbf913a 0x5fa5c8c0d71721) (w 0x210c2804bc380fa 0x1a9c3174bc58f3a 0x6fc0d98922978f 0x2f2e55287ae9793)))) (q (q (q (w 0x1e3e3c8878f0005 0xf923c8c3bd07c9 0x17a25e6c2c906d2 0x6cc2f44bcf8ace) (w 0xf2e2d983ca97a3 0xf925e9cbcb0a05 0xc2c1b34bd583a2 0x2dc45b9801697af)) (q (w 0x2f6e2d98aaa97b3 0x18ca5eec8b70f8d 0xdc00b4bdf882e 0x1c54277832d17c3) (w 0x2f8e56f85150a26 0x1a143ce88bd0ead 0x2a5c2f6479d8e46 0x105c2894a978a4e))) (q (q (w 0x2f9e2d9899897cb 0x13623aec7430eb9 0x75c05780b70106 0x1cb42b3879e97d3) (w 0x166428a4beb81b2 0xdf40d08b8497db 0x1a143ab4bef8e4e 0x1a341bd875897e3)) (q (w 0x2fd65a1852097e7 0x218e2238a9110c5 0x2eb2548c2bd015d 0xa3c1d24bf7871e) (w 0x13d606384f497f3 0x2fee319847b0c5d 0x21d25fec4eb0a2d 0xebc3bd4bff9192))))))) (q (q (q (q (q (q (w 0x2e4c3ad4c018b8e 0x3642b98a6b1807 0x2a2602c72706fa 0x2d845d64c07857a) (w 0xa1c1124b618652 0xca419383ef01e6 0x1b2a5d6c1e10722 0x1acc53d4b1d963a)) (q (w 0x86c5d680fc94f7 0xca45cf8033017e 0x2eb61828bf704ea 0x19fc4f384f50e2d) (w 0x149a27ac68108b2 0x18f2604c4270b8e 0x2fda605c5250de6 0x30361f683e905c6))) (q (q (w 0x303e069857314d5 0xc9a608c0bf01f9 0xa343b58711050e 0x3024534812a9827) (w 0x3056262844294d3 0x145c3d680c90255 0x296442684011192 0x17c0cd85c71812)) (q (w 0x56c0528196982f 0x16242be85f108b6 0x9b41c885170a32 0xcac5b08329006e) (w 0x2d8600b81d515be 0x15cc601cc030a05 0x1c9460dc7431833 0xda41c98a39183b)))) (q (q (q (w 0xcc53a4c1f81a6 0x308637d8305173e 0x307e1c88c1f1269 0x2d8450084e11842) (w 0x47437d8709002e 0x28bc1de8339022e 0x308e18289ef1312 0x22fc2e3884f0a45)) (q (w 0x15cc06985031086 0xe4451c89350e4a 0x1dda612c4e10726 0x30a63a18c278d66) (w 0x1e1c4668a39146a 0x21441f488af0f0a 0x171c07e852303c2 0xce453a8c21017e))) (q (q (w 0x15cc2814c2b860a 0x2a0c3c28bac985b 0x22bc4668a431472 0xeec2e3852310a2) (w 0x309461583a9076e 0x49c11c84f709c2 0x308c4aa8989145e 0x17c0954c2b93a6)) (q (w 0x30be42688c90f5a 0x50456b4c319812 0x2ffc4634c33827e 0x30de56386cc986b) (w 0x24d40cd80c91861 0x30c6182832901ee 0xd341a089bd0e76 0x308c61889549873))))) (q (q (q (q (w 0xd341a089bd0e76 0xadc15c84ac9863 0x17c42ff845b07da 0x14642c4857d0bfa) (w 0x4ac22180c9095e 0x100446487ad1046 0x302460b8a59109a 0x66c02f8659084e)) (q (w 0x30dc3bb42b98b8e 0x111c56a8b50895b 0x22bc46687768be3 0xce438482b894b3) (w 0xe445fb89350776 0x30ac500873b1862 0x26245178c2312aa 0x26f418289d313de))) (q (q (w 0x4aa56ac34d0682 0x101c2848bcb9796 0x2894500857300be 0x2a0c39c873b0192) (w 0x2e7c192819b0e32 0x9d451f8219126a 0xeec4aa8af317ee 0x48c090811b076e)) (q (w 0x2b54507873d0672 0x26244e989bd060a 0x2b561a68341145e 0x2912615c8af1199) (w 0xeec13a4c31985e 0x140924c37876e 0x1c0c19c4c3b800e 0x2d9e5b38444987b)))) (q (q (q (w 0x1d6461fcb3310f1 0x2ee65dc8b9e9883 0x101c500853317f9 0x1f5445f88770c4a) (w 0x185c326805f0496 0x87c01b8a250e46 0x28e411a811b15e6 0xca4100839317ee)) (q (w 0x28bc0fd822b0656 0x2f743ee4c43860a 0x101c130820b8416 0x92c280813f0502) (w 0x1f64421816702ca 0x22bc43888bf0f7a 0x4ac3d887b50f5e 0x2f760cd805f0cb2))) (q (q (w 0x311627885cd0a61 0x15cc0908bdd12a9 0x2fdc51c829d17bb 0x2e7c49a83690726) (w 0x3e401980f31402 0x28b40fd822b0032 0x310c0648987145e 0x2a842824c43937a)) (q (w 0x2bca623c729080e 0x312e0278c498236 0x7840bf4c439886 0x13fc0698555126a) (w 0x21dc31286f30a0a 0x1f5444e88bf108e 0x198c203824b0fae 0xc94100802f00be)))))) (q (q (q (q (q (w 0xa740698bdc8fab 0xda41c88bf7126a 0x28bc51681fb0456 0x1cec5008a83130e) (w 0x26f46218c4b0032 0x1e1c3d182368faf 0x2f760fd8685146a 0x1884626c6ed0ead)) (q (w 0x21c4460887d17ba 0x14044228849115e 0x24d42b98663080e 0x1f5c3ea80c901e6) (w 0x28945008c4b000a 0x1c6454187390e76 0x274c4de8a0f1886 0x8ac1a683410472))) (q (q (w 0x233452147d595aa 0x1f5e5228851115e 0x2116541873b1402 0x2fdc1de8c3912a9) (w 0x7ec1a089bd0576 0x28e2424c34d145e 0xfbc46687851486 0x30c44288199115e)) (q (w 0x3244248a01148a 0x21145cf8329050e 0x2fdc4aa82750b8e 0xea415d83bd076e) (w 0x26f41828a2f03f6 0x2ea2422c34d0682 0x1d0c424c0d30ae6 0x78451a89350d0a)))) (q (q (q (w 0x28941f383e50f0e 0x2a0c39c8225050e 0x2fc1948325149a 0x2f760938c3b024a) (w 0xd9c0a488491269 0x86451282750d0a 0xca419286fd0e72 0x2ea2424c725145e)) (q (w 0x1ce42b98a250d0a 0xcc0798b9f126a 0x1c943a188490192 0x1e143c38a39146a) (w 0x45c1f48b3b15e6 0xc140fd8bdd03aa 0x171c5474849809e 0x1c940698c1a97bb))) (q (q (w 0x138460f88489863 0xae2424c9d30a3a 0x754547812509de 0x28bc28e81270bba) (w 0x2bca60fc9d313de 0x144c28a803709de 0x25522fbc5f70be6 0x2bcc27781170572)) (q (w 0xe4449a8a2f17ee 0xc144f78adf0652 0x13b40ad4c398e76 0x1c61d8b61032e) (w 0x307c1f685f71872 0xe0c49a82b3057a 0xcac194839117ee 0x2124500873b15be))))) (q (q (q (q (w 0x7ec0938239009e 0x274c4f78a2f0a3a 0x2a34281415b860a 0x171c52245f7948a) (w 0x26f4422815a983f 0x2b541a6834113a6 0x1c9460747d58faa 0xe4c5198bf6908b)) (q (w 0xe141ca827495ab 0x303e0278236870b 0x57261cc7b70255 0xa2c0bb817f0b02) (w 0x4aa621c1e107de 0x1ca42824bd397a6 0x1d6455e8880989f 0x2af630b86850c7e))) (q (q (w 0x190c628ca9f0a49 0x2af63918abc98a7 0x99c1838225064d 0x315e0f083ee98ab) (w 0x2f062218bc10255 0x2fdc5d68adf0651 0xce41db83bb00a2 0x2bca5d6c30507f6)) (q (w 0x15cc49a80e101e6 0x312a62cc0c90a02 0x1ce45d6832b043e 0x316e1828989145e) (w 0x182c38b873b0b49 0xe44297852d0ea2 0x8dc13687a30726 0x182a297c30500a2)))) (q (q (q (w 0x2fdc6218c5d8b4a 0x14b456c873b04ea 0xef41db83bb0236 0x18642978339175a) (w 0x28bc18283fb18b6 0x3cc2d2452f9312 0x14b456c8af30c16 0x2b7c5178bad017e)) (q (w 0x16961fd898900a2 0xe4c1c8852d18b9 0x2b7c2d282370f46 0x114c251849b0a5e) (w 0x8e421784310892 0x1444c483fb024e 0x1a341058b508947 0x92c36587790d0a))) (q (q (w 0x643e98895119a 0x312c46488af12aa 0x190c44088850242 0xfec21084310d66) (w 0x1d0c0288987145a 0x31645d7420b8456 0x22743ec88470496 0x1104415882910e2)) (q (w 0x1cec5128a01080e 0x82a296c05f0e72 0x2bca105c66900be 0xca45cf80bf0066) (w 0x101c5db452f860a 0x1c6439c8a250d0a 0x1cec2968a010476 0x82c19c83d70a5e)))))))) (q (q (q (q (q (q (q (w 0x1e1c51c8a350cd2 0xd0402f84a30f0a 0xc140288421069a 0x128e148817e8417) (w 0x14b635d86bd15ad 0xdbc2d2c573166d 0x1f6637986408fa7 0x892105c20b0fa9)) (q (w 0x1442184829806e 0xfec105873d16a3 0xd341a089bd0faa 0x1f5652a84408417) (w 0x1b2c5d6c8af1131 0x82c4e94bb7910a 0x4344a0420b869a 0x312e26286cc9887))) (q (q (w 0x14a631e86f30a51 0x2ede3428bb70c7d 0x31663a186b31579 0x29ac62dca8d0a49) (w 0x15cc62ec4e1084e 0x185c3598bb698bf 0x4e4014832a976f 0x29443654c6181da)) (q (w 0x1acc31e4c638c46 0x319e203862498cb 0xfb41f783bb0709 0x9d41c28b7c98d3) (w 0x2df663482ef05ca 0x314a635c6b30d95 0x18f2629c4270d66 0x22bc43c4c6d8dda)))) (q (q (q (w 0x31be438887c90f3 0x318a57bcaf70c41 0x2edc39186850476 0x231a11dc6b30c2e) (w 0x30ac4424aad955a 0x1cb406c8c5c9857 0x12b63a184ac98c7 0x592443c89d110d)) (q (w 0x174c30941898312 0x31ce08a89b098e3 0x31d626585d10c25 0x8dc13a83b70671) (w 0x318a63bc2e505de 0x44411b4c638ae6 0xce40fd82b318f3 0x2440498b5498f7))) (q (q (w 0x6340c7813f027a 0x1a143ac4091833a 0x28442e389568127 0x2b4656886ce96ab) (w 0x233445788510a45 0x31fe376877a98fb 0x144a43dc89d10f5 0xd845fc489d8aaa)) (q (w 0x2b425fcc32b0652 0xc92568c8bd098a 0x2eb44134c8181d2 0x131422286cf1907) (w 0x9142224c8580ba 0x22bc43b88270c4e 0x1b3c44b8899117e 0x209e15983ec848b))))) (q (q (q (q (w 0x321e1c78bf7077e 0xfa41f782ed077d 0x322e04f82c69913 0x2fdc64383bf05c6) (w 0xca2643cc89071e 0xbbc13a4c8d8e22 0xfa41f783b70776 0x31a41728384991f)) (q (w 0x1d6c59988ac9923 0x1c6c3a18b338e7e 0x109c3ec85249927 0x14cc42688811212) (w 0x15cc45489071192 0x8ac32b8c930e7e 0x325638d83050672 0x23dc08e811716c1))) (q (q (w 0x213421385270b8e 0x15cc45489071192 0x242432b8c930e7e 0x325437d87090e7a) (w 0x23d41b48305120a 0x24445fb83bb0722 0xe4c48b871b11f6 0x2d8648a834311fe)) (q (w 0x149c64bca531151 0x171c64cc4270e7e 0x2b7c08e88f71937 0x241447d8515193b) (w 0x1bec38d834311fe 0x195c39e89090e12 0x32862aa8c92993f 0x327e32b8917193e)))) (q (q (q (w 0x1452651c5731925 0x327c4834ca59942 0x327e48b86571946 0x145428980c717c1) (w 0xcac5f0cca1018f 0x241447d873b15be 0x328c4834ca7922e 0x195c653cca71953)) (q (w 0xc1464f8339046a 0xeec1c888f506d2 0x245c47d891117ee 0x24541a188ff0726) (w 0x2a2439f4b6196c2 0x2f8c10f8c10993f 0x243439c8b9f0652 0x195c48b89130476))) (q (q (w 0x1e1c0f086050c12 0x8d43d18b3b0f0a 0x23fc182890511f6 0x325c29146058686) (w 0x32ae2708be38e7e 0x3f2656c71b1931 0xfa43b681e10b16 0x171c65689170f0a)) (q (w 0x5c32b811d11ee 0x308453a80bf1212 0xce437d87050e7a 0x241447d83bb0c0a) (w 0x18161a188ff060a 0x1db42c5859301f9 0x32be002800d0f0a 0xd9a658c3b704e9)))))) (q (q (q (q (q (w 0x171c6564cb38292 0x1cfa656c11d11ee 0x32b448b4cb59152 0x1cf41948909195e) (w 0x23fc18286fb0e0a 0x3262656c6570686 0x86c486871d0cae 0x9d41a188ff173e)) (q (w 0x32be47d86051222 0x241a65bcb451489 0x1cd439d89170fae 0x24242e38caf1973) (w 0xef41db812311ee 0xc1465683390752 0x290a656c34311fe 0x32ee2e38caf993e))) (q (q (w 0x29d265ec71d0cc2 0xc1419c8c211682 0x32e405f83289683 0x23dc28e85c7024a) (w 0x32fe455873e9973 0x1d5c660c8bd117e 0xbbc48986851987 0xa6c3418cc2998b)) (q (w 0x1d0c2b98661198a 0xb448b890d120e 0x1c6439a87390e76 0x86447a8b9f064a) (w 0x242408d8017147e 0xef41db82751972 0x23ec6568b410752 0x23fc1828911120a)))) (q (q (q (w 0x1892656c6050686 0xa41924cb98802 0x3245d74cc5804e 0x32163428c84998f) (w 0x32b23ecc7d90a41 0x24545b08605181e 0x82c11c88fb1202 0x1cfc58685028417)) (q (w 0x2cec11c8c788c0b 0xcdc5ac4b6183ce 0x279c1fe83ff08ae 0xe4c18f804f14da) (w 0x2d6218fcb610706 0x2d661fe83ff08ae 0x174472857311ad 0x22d440d87db0496))) (q (q (w 0x1f6e38d873f1926 0x2844607c71f1931 0x195c3ed8a0316aa 0xbc0148539015e) (w 0xaf45ac8b2f18c2 0x8ac0f3826f0566 0xcdc0868201060a 0x14e463047db822a)) (q (w 0x2fdc4f384f5165e 0x79c19b81150fb6 0xe0c1c8839306d2 0x13d6182832b060a) (w 0x3164512821f165d 0x28d4182832b0ca6 0x2fdc15983ed0f0e 0x13d451789ef1472))))) (q (q (q (q (w 0x2d841b48393063e 0x1daa18fc22b03ce 0x1dac51944f58d32 0xa1c13a86810cf6) (w 0x1f6e56a8b9f07de 0x2c6a5b0c6b313fd 0x28dc4798b55098a 0x31e6359863e9637)) (q (w 0x283218fc333063d 0x1e143c38a110476 0xa1c10d83ef140e 0xeec13a8bf7173e) (w 0x2842656ca0b076e 0xda41c989291946 0x4440988b410ee6 0x27743358305195a))) (q (q (w 0x79c5a0ca0f13ea 0x251a656c5390a6e 0x332e0868cc99936 0x32b42708a010cd6) (w 0x2132656c5390dd6 0x101c292862517fe 0x1c745ffc617084e 0x24b2665c71d1996)) (q (w 0x33364fc8a271946 0x27cc4928ca313b1 0x332c666821f165e 0x2892665c2010cae) (w 0x196410f872517fe 0x332c5008af31472 0x1dcc1b483930402 0x4c408383290656)))) (q (q (q (w 0xc1465685390222 0xad45784cad863e 0xca4197830715e3 0x20ac221432f87de) (w 0x22cc39f4ccb90e2 0x2d02667c82b10e2 0x79c29c8537195a 0x27745974b41863e)) (q (w 0x1e143ed4cad822a 0x1f6e1dd83b70ea6 0x246445f88431859 0x32bc39f85c71156) (w 0x251a668c71f09c2 0x279c5ac4cd39976 0xedc3ed8b2f066a 0x2d660f3830518c2))) (q (q (w 0x145a64bcc970e7d 0x303c4ec4cd581e2 0x25142e3865719aa 0x434597870907f2) (w 0x31846568b590672 0x12b25acc1e7060a 0x2b443ac4cd78d66 0x3314033836911e2)) (q (w 0x2ea42b9893495a3 0x1d5a66cc0c901d2 0x32aa66dc4ff1726 0x1c4c1934cdd8b8e) (w 0x213c60f4cdf8dfe 0x111260fc843117e 0x1c4c1954ce1898a 0x13ac66a4ce38dfe))))))) (q (q (q (q (q (q (w 0x1e640014ce58e76 0x59c03c8c328f33 0x18d2673c19d02ca 0x1742224ce9851a) (w 0x138460f8c2c99d7 0x33b61728bf6983f 0x33be1dd88270671 0x33146308bf70df6)) (q (w 0x33c61828139165e 0x27bc679c0ed165d 0x28943428ad099eb 0x1c6439c86690e86) (w 0x2cbc3c38c61146a 0x79c67a813919e2 0x2b464f78a2f060a 0x1a14192874319b1))) (q (q (w 0x323c1db8a3515e2 0x33bc5fb83e907de 0x336a66cca2f060a 0x12cc25d84470aba) (w 0x28d43428743048a 0x198c2038cd90f0e 0x1c6439c84e1144a 0x2d045008a0f0df6)) (q (w 0x20bc56885390a6e 0x27b41a887fb1172 0x79c093830f145a 0xcdc5ac4245878e) (w 0xedc57846638df6 0x2fdc1f483ef064a 0xc140f3866319de 0xc7e18f8b588cc7)))) (q (q (q (w 0x27644f1866119a1 0xea41de8b2f195a 0x32407480ed07d2 0x1cec39c866317ee) (w 0x91418f86fb19de 0x282a331c1e7060a 0x43408a895119ba 0x27f4510866115a3)) (q (w 0x1ce438d866316b3 0x198e122831f0e76 0x283447384071909 0x8ec4994c85940e) (w 0x33363a98ccd1946 0x336633386611445 0x33641b483911999 0x32b466e8944999b))) (q (q (w 0x1c6c6668cc5165e 0x27fa66dc10d19b2 0x336c67ac9f90476 0x276266dccd90272) (w 0x2cbc656894519ba 0x1c6c0768945821a 0x1e1c66c8cdb195b 0xc7c39c873b0cc6)) (q (w 0x3212331c24503ce 0x27d2642ccd919a2 0x3240748c8519a6 0x336413a832505da) (w 0xea41de83b715e2 0x2fdc1f483ef191e 0xc146778b590e36 0x2d6639c86fb0e36))))) (q (q (q (q (w 0x2c40ac8453180d 0x2cec13a82fb06ce 0x5fc61b83e50672 0xc141928219005e) (w 0x41c4a28ccd186f 0x8e40868111026e 0x32160988cd90e36 0x28aa666ccd919e9)) (q (w 0x33346428a210476 0x1e1c2fe860719b2 0x1bec37e873916b2 0x198c29c85371682) (w 0xfa211dc1e7048a 0x2a0c3c283930fb6 0x33cc67842459472 0xc7c39a89f31466))) (q (q (w 0x198e0f3823b048a 0xedc13a82ed1635 0xfbc64783a9077a 0x33bc5198ad507d2) (w 0x14dc5a086fb0e6a 0x8ec12283050cc6 0x32ac508466383ce 0x1f6e086811516aa)) (q (w 0xc7c38c873b1406 0x1e143c38a370cce 0x79c11d82450cc6 0x2c6e359877c863f) (w 0x2d0450187190fb5 0x28dc333831f0a72 0x91433187850f0e 0x9d211dc1e70476)))) (q (q (q (w 0xe0c1c783bb145e 0x4e218fc3ef07da 0x4440838a6d147a 0x28d416a88f10cc7) (w 0x79c18f878713de 0xeec5fb431f8592 0x1b225a0c3ef07da 0x22fc35b84b3112e)) (q (w 0x15bc2ae8877088e 0x101c34287a10c4e 0xbc05c44b38e4a 0x4c409b8b2f0656) (w 0x289439c87a1860a 0x27b44f78a2d0966 0x28d416a88f1048a 0x28045a087870c0e))) (q (q (w 0x20bc18f8539145e 0xc3c1a887fb1172 0xb240f383c7024e 0x91611d82490486) (w 0xc7e39d8ad113f9 0x2cba1a8cca313f9 0x1c6c18f84b398c2 0x2d041c989e71466)) (q (w 0xc7e18281e707de 0x23aa5accca31265 0x2d665ac82d518b2 0x2d644fc8c5913fd) (w 0x19c1b48391190b 0x32b409c8945198a 0x32b638d87390e76 0x3c41fe83f90a2d)))))) (q (q (q (q (q (w 0x32b46308945165e 0xc1411f81e70e36 0x924122831f0f0e 0x23ca656c23b0592) (w 0x27cc51b82d50cc6 0xc7c3c28787195a 0x8ec12482c903ce 0xd44519431f848a)) (q (w 0xda41c983911262 0x2d621a8c3ef1682 0x2fdc19c82bd016e 0x30dc1b4839107ae) (w 0xc14164823915a2 0x41c088810d0e36 0x4c439c86fd0df6 0x33244fa42bd826e))) (q (q (w 0xd444a2810d057a 0x321215ec71b0592 0xca41958369043e 0x2c15e87a10ee6) (w 0xb241828131128a 0x171c4a342bd8e36 0x1e1c11f82bc8f43 0x14dc1a886070bfa)) (q (w 0xb2412482450a72 0xaf618f81e70476 0xaf4501871f0fb5 0xc7c29c83510f0a) (w 0x92416481e7048a 0x454507423b8476 0x23244638c01048b 0x1d0c1d783d11022)))) (q (q (q (w 0x66415ec95513a6 0x76c49a8379039e 0x29ca18fc23b13a6 0x15cc3ad4351875e) (w 0x231e13683a48fb7 0x251639c821f0655 0x28f447881a90579 0x41c4aa8a6d0272)) (q (w 0x27bc4e9810d0222 0x331409c42bd86d2 0xaf40888b2f14da 0xaf611d89ef063e) (w 0x13fc0b1c1630319 0x22bc42087c30a0a 0x148c42688511192 0xc7e39484e1080e))) (q (q (w 0x162c0634a3d941e 0xebc2e38a3c818f 0xafc19c4a3d941e 0x289451e8a0096b3) (w 0x2cbc1958945018e 0x27bc0968111022a 0x73c4aa8199060a 0xf4251ec1db126a)) (q (w 0x274a53ec6b314fa 0x2a0c51c823b147a 0x4b41944a3d857a 0x1b346418442986f) (w 0x12ca641c4c50d66 0x27bc15e8a83147a 0x79433142bd860a 0x27bc15e82d311e2))))) (q (q (q (q (w 0x271215ec23b13a6 0x1cd439d89d51946 0x328c5f089c485a7 0x12ce1b489231386) (w 0x31c331ccab1389 0xb4c19584b313aa 0x1c7433089c306d2 0x248c18289451396)) (q (w 0x198a063c9c70b8e 0x171c06383290e76 0x272c38e8661138e 0x18fa063c305128a) (w 0x76c06342d38c2e 0x2cbc08a810d1282 0x8ec4e1811114da 0x2712063c2bd0692))) (q (q (w 0x31c630873b19ba 0x25144e586610e3a 0x2cbc4a08a6d138e 0x270c0868111022a) (w 0x8ec15e8349060a 0x13842798c2c818f 0x2ef419542bd8e3e 0x198e5d688ac8967)) (q (w 0x28f62e383af14f9 0x2eba536c4c51539 0x1c941a84bad86d2 0x30725d7c3790ae6) (w 0xde41a84bbd86f2 0x206c40c4be18ae6 0x307646983d11033 0xce2642c3af07a1)))) (q (q (q (w 0x33744a04cab8752 0x271c335871f021a 0x274c29c89c50a6e 0x2e211dc23b018e) (w 0x185c3204cad89ae 0xc7a666c4271993 0xebc49a8a25033e 0x25545ec89450b8e)) (q (w 0x4340888131165e 0x280451c89ef060a 0x2f6629b8a0f0a72 0x171c63ecc7d1801) (w 0x4344aa8cd38e86 0x283c66dc4e119b3 0xd245008bd90a6e 0x31e06385390476))) (q (q (w 0x9d42c582930edd 0xeec01980bf01fa 0xca419381e1076e 0x1cd41c98b4107ce) (w 0x329a11dc3050f0a 0x245c1828339009e 0x2f661dd89110476 0x1c246518ca5120d)) (q (w 0xe445fb88f517b2 0x245c182832906d2 0x23d25ecc9110476 0x32961b483911946) (w 0x23dc0ea83bd07ca 0x23d2653c71b19ba 0x15cc3c38c8f03c2 0x1bcc34284ff1226))))))))) (q (q (q (q (q (q (q (q (w 0x210c43b86250c4e 0x101c39f88ab117e 0x1cec4868907194a 0x245c38d8bd90e72) (w 0x2f6616489110476 0xce40278adf1951 0xe445fb88f50776 0x245c182890506d2)) (q (w 0x243256fc9110476 0xeec13a821b197a 0x23dc48483a9076e 0x13c08e81230672) (w 0x2b7c1938033002e 0x8ec48b8305120a 0x241a56fc0bf1222 0x1cf44848ca7193a))) (q (q (w 0x8ec48b871b120a 0x2c342844c9d9222 0x23d42b984070e7e 0x2424091801701e6) (w 0x1cec4868907194e 0x241464e8adf0e72 0x244411d89170e36 0xb245ec80bf0192)) (q (w 0x2c3638d8cba8a13 0x1e1c46a82d51225 0xb241f283e703d2 0x23d41dd8c9497b3) (w 0x24441b4839117ee 0x48c08d8016992b 0x9d466e82191212 0xedc1dd890711ee)))) (q (q (q (w 0xc945ec873b077a 0x1c6c18289050652 0xb24488823b122e 0x10042138440993b) (w 0x15cc48489070a32 0x1bec384873d0aaa 0xe4464a875b11ea 0x23043a18c9d06d2)) (q (w 0x21c441588ad115e 0x245c38d873f1166 0x327616489110476 0x101c22086390c49) (w 0x243448383a90ef2 0x325439c873b17b2 0x22bc466874315be 0x22ac45f8877115a))) (q (q (w 0x1cfc45988711056 0x244411d89170e36 0x20ae2848c9d0592 0x1a0c31a8ccd1219) (w 0xc8448387590a1a 0x24245ec8ca706d2 0x1bec383873d066a 0x23044408c9d1056)) (q (w 0x22b445488af1192 0x1c6c28487430e7e 0xb24488823b122e 0x90c123834d1202) (w 0x31c105823f0492 0x14363d7812a8a13 0x1c1e3ad88bd117e 0x56a415c50913a5))))) (q (q (q (q (w 0x27bc28e804f0862 0x305c500415b8776 0x1bec3848955184a 0xeec0ad83391846) (w 0xc14517893517ee 0x1aba218c9150722 0x316451a87870ce2 0x14b431f4877944a)) (q (w 0x9f423781410de6 0x1d7c0b381650a06 0x1ef444488430fa6 0x22bc43888bf1182) (w 0x4ac3d887b50f5e 0x91c39280d30ae6 0x28b41b4823f0492 0x28e43a1898713da))) (q (q (w 0xe4449a819b0726 0xcac01b85168ebf 0x1d7c50080f909d6 0x1ce443b475f860a) (w 0x255400b82bf0ebe 0x48c090811b0672 0x2fdc50783bb0e7a 0x28bc4f78a390862)) (q (w 0xe4c1b483050492 0x14244158915071e 0x31c10582c9047e 0x2d4415c44318472) (w 0x1c244aa8c251402 0x56c19c8c230df6 0x24d44f783050a3a 0x28bc5fb83bb0722)))) (q (q (q (w 0x34c2b9870682b7 0x2554500819b0e4a 0x56c50781210a66 0xda451c89350e86) (w 0x245421883910726 0x1424063820b048e 0x212419c415b9056 0x171c3eb42b9860a)) (q (w 0xae41d483bd12aa 0x1a3c61942b9922a 0x63c0c686230546 0x108c37987c310fa) (w 0x149c29188af10e2 0x4ac61787b10f6a 0x9dc10d8a250e46 0xedc1dd85c704ea))) (q (q (w 0xce44aa819b0752 0x3dc027811d126a 0xca4193852f0192 0x8e415c8a010e76) (w 0x27b45168915060a 0x28bc11d8a39130e 0xb5451a423b8592 0xf9c0f4878711e2)) (q (w 0x1ed215cc2c907ca 0x101c095862718de 0x66c016829b0d06 0x86449a832501a6) (w 0x1cec5128a01147e 0x255400b87190e72 0x48c090811b0a5e 0x2454164823b141e)))))) (q (q (q (q (q (w 0xedc1dd827513de 0xae419a8a2f0572 0x924121824702b6 0x20ac28480c70416) (w 0x82e2708c3082b7 0x8ee0ea83bf07d9 0x1df2121c04f0671 0x22bc44242479856)) (q (w 0xae626288d48493 0xd24218c3471229 0x25ea063c0c702b6 0x15cc3228661172a) (w 0x324078896f057a 0x7fc0fc81fd0656 0x25bc3308ca282b7 0x56c39c873b12f6))) (q (q (w 0xe444c6891d0e86 0x4544b983690726 0x19840868cd082b7 0x26344bd896f0752) (w 0x1cec06480e90672 0xc9437d87350e72 0x7f40fc815b173e 0x262408a897303f6)) (q (w 0x26220adc0c712c6 0x31c0ad88fb069a 0x56c1a4898882b7 0x162c28a40c7818e) (w 0x26bc29c80ef02b7 0x1c54284c5c7181e 0x1c1e086893f0672 0x24fc38387090a11)))) (q (q (q (w 0x26ec333810d165e 0xeec1f682e50566 0x1e141cb838704ea 0xd242ee8b031352) (w 0x31c1a189b9135a 0x43466e893e8a13 0x26fc33587078e36 0xd0c06385090ebf)) (q (w 0x26ec33387068f63 0xac65085128e0f 0x26b459780ef0272 0xda43dec9af0a72) (w 0x177458187b10cd6 0x31c28489bf0692 0xe1c13a45098686 0x33bc3af87b1872e))) (q (q (w 0xd242ee8b031352 0x1bec06383431372 0x26fa3afc5090e06 0x1d7c3c287870e0e) (w 0x31c1a483431352 0x26d433087bc8e0f 0x26bc5678737137e 0x177458185090e0e)) (q (w 0xda406383430692 0x1426063834318e6 0x1d043b587311731 0x210c2aa877b09fe) (w 0x22bc45f876f119a 0x32bc45688ab137e 0x1c1e38f84e10e7e 0x26fc3afc71b195d))))) (q (q (q (q (w 0x4e401585130b16 0x26bc597853901de 0x199c2e3828d0e0e 0xeec4dd893f04ea) (w 0x323c1d483bd076e 0x2c0c4d483ef07d2 0x26e44d683490bba 0x142628480c70686)) (q (w 0x24fa383c5c7127d 0x199c38d810d1936 0x1e143c389bf1376 0xd0c1a489a90a12) (w 0x31c1a18c73018e 0x208c21384428a13 0x2914262884d1192 0x12bc36747bd80a6))) (q (q (w 0x15543b486150d06 0x232442088950a06 0x13843968a45109a 0x24d40f380d90b8e) (w 0xcec4e98a390732 0x255451a80c7137a 0x80420080388fa7 0x2b418e844500ee)) (q (w 0x23243d487f31046 0x291402e84c5109a 0x6743de87d30262 0xb941718a3511e2) (w 0xbf438887030592 0xeec67780d907da 0x28e41cc87b1126a 0xcec4e981e7145e)))) (q (q (q (w 0x26f439689ef165e 0x4344aa85c7018e 0x30b23dec3690a12 0x20ae39687d381b2) (w 0x210e131826d074d 0x20ae5228a8d1055 0x309c51a484989c2 0x24d44578c91119a)) (q (w 0x1d0c522884910a2 0x274c0f38a2f0f7a 0x171c06389bd0676 0x1ef6284810d12aa) (w 0xfb417286531469 0x212451c48778776 0x21dc1c287b1126a 0x274c0f38a2f0f7a))) (q (q (w 0x171c06389bd0676 0x1ef6284810d12aa 0x2126464884114d5 0x24d406c80910f82) (w 0x28b43b785550b26 0x1f06396898713da 0x23c43e087d71471 0x9d413b82ed051a)) (q (w 0xfa41d483b70776 0x28bc2e387bd07de 0x26f419d89d303ce 0x640868955018e) (w 0x1ef628489ef165e 0x157434686b70be1 0x1d6452187770ade 0x22bc45d88cd166e))))))) (q (q (q (q (q (q (w 0x28b442688511192 0x1e1c51a898713da 0x29143c28a390e86 0x4344aa85c70e5a) (w 0x21342aa88488be3 0x4e40128a4502fe 0x27bc08880db165e 0x290c0c280ac8f83)) (q (w 0xb54262805d0156 0x22bc47887a9119a 0x214403b807d1192 0x17f4522817f109a) (w 0xc5c49a80db0f82 0x171c2f8836906fa 0x1e143c38a39146a 0x274c0f3872d0f7a))) (q (q (w 0x44406389bd0676 0x4344aa89ef165e 0xa5c13a40778a12 0x2ae1f686e1076e) (w 0xa241d3830b18ed 0x132c30984a90156 0xcec4e98a2f0472 0x2ae0638843137a)) (q (w 0x19a416a84c519ad 0x28bc0558c8e815b 0x31c4de833b13a6 0x171c0568a350f0e) (w 0x26f451c833b13a6 0x16242be845b018e 0x23c4289858b0b1a 0x3bc09c80670056)))) (q (q (q (w 0x255403b8a010a72 0x28bc0868111165e 0xcec4e981e713de 0x1de28480c7137a) (w 0x110a055c4e10bed 0x2914262805d14aa 0x28d44788653084e 0x28e43d882e505c6)) (q (w 0x26f419d89d3145e 0x317c4aa85c7018e 0xfb4086893501b2 0xcec4e981e707d2) (w 0x26f43968077066a 0x23c2056c0c70a12 0x194c21380531906 0xe1451a813905c6))) (q (q (w 0x28bc0568c9101b6 0xb241f4811113de 0xcec4e981e707da 0xcd428480c7137a) (w 0xac28b40ad80ee 0x1bec077813901b7 0x1f0449a41858e12 0x28e41b4837d062e)) (q (w 0x1cb405687850be2 0x25542e381851402 0x79c4f7810d165e 0x31c4de833b13a6) (w 0x12b2056c50900ee 0x17460a4185898a 0xb941718a3511e2 0x24d43e98a388be3))))) (q (q (q (q (w 0x21042f883850f62 0xfb442688c91046 0x28bc19a852507d2 0x138439684270cb2) (w 0x21442e38a58866b 0x17c6086852512aa 0x17de46685c717e9 0x28d43a186b30be1)) (q (w 0xcd43c287871472 0x14e4500842709c2 0x274c0f38077015a 0x142406389bd0676) (w 0x300203bc509048a 0x2b61d78743183a 0x24fa19ac81b0f89 0xd344de4509821a))) (q (q (w 0xd0448a45f191fe 0x17c62f887a98686 0x262203bc0c700ee 0x31c03b895f0686) (w 0x31e3a18c0080ef 0x1a8434c88290655 0x2a2c289851b0e2a 0x1ef607885390b16)) (q (w 0xcac259862b0d55 0x144c28d871508f6 0x3c429c858b1516 0x1f0433d851a8f83) (w 0x1ef407885390b16 0x2d046768c8e8f7b 0xe3c17783ee8f83 0x1f4e38686348f8b)))) (q (q (q (w 0xcbc388867b0ed5 0xcbe1c983e90652 0x8923ebc5c71485 0x301a414c02f0522) (w 0x7e4414404d809a 0x1d4634087509053 0x10ba361c67d0d85 0xffc30c442f87f6)) (q (w 0x10661fc84188c33 0x107220dc3f90835 0xfe420f441d87f2 0x8de0fd8236883f) (w 0x1ab2355c67b0d55 0x7e411246ad8cf6 0x8860fc8220844b 0x8a2113c1f9044d))) (q (q (w 0x7e4111422983f2 0x212629a8ce48447 0x1dca426c1f915e1 0x19cc34b477381d2) (w 0x1a5633986948d2f 0x29d2349c6730d25 0x7cc11648518e16 0xc0e0fa8302845b)) (q (w 0x81a208c3f30821 0x7c4104420783e2 0x21de3988bc68413 0x3352440c73717bd) (w 0x192c66648858e76 0x22be38f8a4c915b 0x30b245ec6fb1879 0xe7460949ef8e4a)))))) (q (q (q (q (q (w 0x29661388c54949b 0x2eda53ac1d11911 0x1c7c66e4a8b8c8e 0x299622b8a6495bf) (w 0x124a530c72314c1 0x15b45f744938b86 0x2c0e3928ba895e3 0x314a568c71f15a1)) (q (w 0x19d42964b2f8ca2 0x2d460e88c868a5b 0x320a55ec6471579 0x445314b958ca2) (w 0xe3cb800294c7 0x98205ec7ab0179 0x1f7c13047978fba 0xac63f382b084c3))) (q (q (w 0xd7a181c7f10605 0x20141af47ab9006 0x1f76416844686bf 0x111a3efc82f088d) (w 0x20d422347e79066 0x111e41b84468fe3 0x1262238c83908e1 0x20f424c48039076)) (q (w 0x201642c85488933 0x1522416c85b0a91 0x228437c454990ba 0x1be645186f8905f) (w 0x2f2397c8a50e5d 0x232415840bd9192 0x200e46488028563 0x1eaa402c8c91009)))) (q (q (q (w 0x22fc23847ab917e 0x20b645f882c88e3 0x1ed2417c8bf105d 0x21c424c47b590e2) (w 0x1efe40d87be8933 0x1e5a1afc81b06bd 0x22dc3ee4797916e 0x206e45c888c8fbb)) (q (w 0x1f7a130c8b904c1 0x229c3e447df9172 0x1f3645387cc8f93 0x207a3fec8a70ff9) (w 0x229c181481f914e 0x1f9e44987e68607 0xa410c8651041 0x21943f8400390ca))) (q (q (w 0x1ee640787b88fe3 0x202a3e8c80f0fa1 0x203c3f7480b901e 0x200640788008fdf) (w 0x5a407c9e7002d 0xff400b445188a2 0xfe61fc801687fb 0x5a419c967002d)) (q (w 0xfc400b483593ca 0xfee1fd801687e3 0x5a1ffc3ff002d 0x115c00b444b8896) (w 0x20de4ca801688af 0x5a41cc9e3002d 0x270c00b483b93b2 0x21664f98016907b))))) (q (q (q (q (w 0x5a42dc9eb002d 0x241400b485d93ba 0x21c64ef801690cb 0x5a446c9ad002d) (w 0x249400b489391c6 0x5600a845a802f 0x116a450c96b08b5 0x4422d400b8016)) (q (w 0x116e4c088a08023 0x1862407c981101d 0x7bc419461983fe 0x20d64bf88349067) (w 0xffa1f8c96907e1 0x256c41b43ff83fe 0x20e64bd8838906f 0x20f241dc96f1075))) (q (q (w 0x263442c483d92c6 0x216e4c2885a90b3 0x219242ec97310b9 0x25dc438486591f6) (w 0x22364af888c90e3 0x5a449c8db1125 0x1cd45264017923a 0x228e2268a649143)) (q (w 0x3262452c1ad16d9 0x1453148a78caa 0x22e63258bfe916f 0x22fe08881071079) (w 0xcac25980290449 0x4400a8af29193 0x188a46dca2f0016 0x41c1fc48e3949e)))) (q (q (q (w 0x41c57949058222 0x1c8c049491d8222 0x1aac14b876c8127 0x144c23d870f124b) (w 0x162c28d87330a2a 0x854184832a92cf 0x1c7c38e89f892d3 0x9f42348ad692d7)) (q (w 0x260631186250ce6 0x149c27484290f25 0x12f423849958a46 0x1a3c2ba840500f6) (w 0x26b635989ba88e3 0xc144e1c2130655 0x27e24eec73513b3 0x196c4ff49df8cbe))) (q (q (w 0xde449049e393f2 0x24943b449e586ea 0x1c6c38e8a26924b 0x27ae265860a93cf) (w 0x2adc4f9c4ef07f1 0x1c844da4a4d8a26 0x4f405e4a638e3a 0x41c41b40bd8602)) (q (w 0x198c36743018222 0x198e33284c50e7e 0xfa417182ed1961 0xeec1f64a6587de) (w 0x29943d882e316db 0x2ede20085189753 0xc9a5e3c4af0171 0x296652c83070066)))))))) (q (q (q (q (q (q (q (w 0xfa445082b504ea 0x5fa5ecc32f07de 0x188a5efc3251052 0x1c8c5278a5b189a) (w 0x13942718b5297df 0x2fd6069850096a7 0x13fc06486f31761 0x1aaa5d8c7290a02)) (q (w 0x293c5d84bff8526 0xa345754bb1954a 0x2f62575c76f0eda 0x8925ecc3930e6a) (w 0xc9c19480330526 0x301e3b7876d0e22 0xca2609c3c70f19 0x9d252cc30714b2))) (q (q (w 0xf9260bc2ed05c6 0x16b45884c1d8752 0x12dc25f84469847 0x12fe070883a896f) (w 0x1d342ea84f116d1 0x1fc4447869696d3 0x30b654c85e8984b 0x30be2ab85ad1846)) (q (w 0x13fa61ec12112a9 0x6641f44c4d8aae 0x31562d685e898a7 0x2a945378a4b0a05) (w 0x31662f4886910ce 0x315262fc74f0ed9 0x11f40464c558ab6 0x4400a883c98df)))) (q (q (q (w 0x158c56b4c738016 0x1dec2f286b70e96 0x319263bcc230efa 0xec43bd4c658c2e) (w 0x7dc31189789907 0x4844a04c8783e2 0x234c19a818c9913 0x325634286209923)) (q (w 0x19cc33c87591461 0x32963a18092993b 0x12da403c8070701 0x1d1c3ad4ca78fca) (w 0x1a143d34ca986de 0x48c6244caf8e46 0xa8415287789893 0xfdc1f984fe9977))) (q (q (w 0x1f744458694997b 0x1f7441f4ccd8ce6 0x322e1e18c8a907f 0x1f82668c6770c45) (w 0xb4a181c35d0606 0x2d4a1aec2a5053e 0x32f42818501081a 0x1cd41c98aee997b)) (q (w 0x335e30b862099ab 0x2e7a66ec4b11061 0x1db2672c7350726 0x1dda676c32d0e22) (w 0x1dea33cc6790cea 0x33ce1d58cf18e96 0xa8e15082a3031d 0x33b267ac46d0c41))))) (q (q (q (q (w 0x1cec5014ced8e6a 0x33e6275851899ef 0x1dda67dc05f0885 0x33f62db85ed0916) (w 0x1d62668c67319a1 0x1d6267fc69104f6 0xdc1fc4d019756 0x341626184449a07)) (q (w 0x20e2683c5bb0bd1 0x342600580150022 0x33da685c5bb0ebd 0x263456a4cf78e6a) (w 0xd641c04ad58726 0x343e2d4875e9a1b 0x344627580f70a31 0x31ca681c1f91a05))) (q (q (w 0x8043134c73939e 0x34561b48c929a27 0x19de33986770c41 0x168a68bc74b0ef1) (w 0x22c268cc51708f2 0x1ac45d14d1b910e 0x1fc444786929747 0x347e34186e49a3b)) (q (w 0x54005801110b9 0xeec1f34d219416 0x34961de83e69a47 0x349e2f68b4b0889) (w 0x17ba694c369166d 0x33cc56b4b4d969a 0x34ae27184fe99e7 0x1102696c74f0ee1)))) (q (q (q (w 0x3dc5774d2f8816 0x1882698c73b0722 0x11e420e4d33987e 0x39469ac5150a2e) (w 0x1d3c3b54d37800e 0x30b66168a429a73 0x2e1269dc5bb12ad 0x34fe2dd8d3d8e86)) (q (w 0x2c20e4d4186d2 0x16dc2d687f09a87 0x159c0698c589a8b 0x31362718c4c9a8f) (w 0x2fda6a4c49b09b1 0x29d45a88c0d0586 0x15942f44a7583a2 0x352e2b685e896a3))) (q (q (w 0x353617782e504e9 0x353e0fe81f9064d 0xfba6a8c16d01f9 0xda45d94d5383ba) (w 0x3e400b4d559762 0xe441924d5781ee 0x31de35c8c769ab3 0x2d26adc2f907dd)) (q (w 0x3946ab4d5d85ce 0x186633f86189aaf 0x17a46afcaa70a05 0x358e43785e89ac3) (w 0x2a662f48a990eed 0xca26b2c08302fd 0xcb26b3c0f70736 0x16c6824d698a1e)))))) (q (q (q (q (q (w 0x101434786209a0b 0x11ec20e4d6b8e46 0x2086410888e9adb 0x1c8c347840d1491) (w 0x18f2447ca5b154a 0x20f2243c48b090e 0x2dc05c809900fa 0x35be215822c8133)) (q (w 0x2d26aac7231aa9 0x17b26b8c0b7004a 0x8bc19c45b98b72 0x35d614182069ae7) (w 0x1cfa599c6ef1665 0x35e64358d779616 0x11342d04d7b8bd2 0x16d449e45a18b4e))) (q (q (w 0x35f632a873e8b4f 0xca26bfc86f1165 0x1bac6be4d8181e2 0x36160748afc9b07) (w 0x2d0c5858d831475 0x149a6c1c51d17ce 0x130c2f64d87884e 0x2f3a6c5c1bd1b13)) (q (w 0x1bbc51d4d8d8372 0x29e26c8c7771b1f 0x24a53cc6b30e86 0x2c726c9c8cb14b6) (w 0xcba58ec6850e86 0x2064642432f8e6a 0x265c2aa8ab6990b 0x1cf44cc8be106a2)))) (q (q (q (w 0x17e25f0c3790e12 0x1e043b445f98bea 0x1cd41828c369b2b 0x226c35986cc986f) (w 0x19941e888151b2f 0x268c1d782d7098a 0x24f40cc8781134a 0x26440f288dd039e)) (q (w 0x205661b836903ce 0x267418fc5c7063d 0xc0408a89451332 0xebc0cc8305025a) (w 0x264440a87bd132e 0x76c0f3893d123e 0x1ef639a895b039e 0x26440cf83af063d))) (q (q (w 0x335454a891f133a 0x31845b989451332 0xc0408a893d01da 0xc1439a87bd021a) (w 0x162c289431f8bba 0x205634c87688f7b 0x11343a6873109ba 0x127420385db133a)) (q (w 0x2a9430a860f0a0a 0x2914055884f0aaa 0x266449e85c709c2 0xbea61bc98f01b2) (w 0x1dbc1dd8d99851a 0xe642c983e9191e 0x79c3c28ba91662 0x30da6cdc9a112b6))))) (q (q (q (q (w 0x247c4c78721022a 0x228c26e4c37934a 0x127408a85db089a 0x265c2c586150c1e) (w 0x36643b74c37986e 0x199456f4d9987de 0x35345b64d9d9346 0x367e64783870f62)) (q (w 0x14dc54a89991b3a 0x366c086893d186e 0x26440f387851752 0xc7c4c789a5067e) (w 0xc7e2ee895b1342 0x266261bc8d10ef9 0x355465f4d9b822a 0xc026aac725080e))) (q (q (w 0x328a6cec305128a 0x26441bc89a50caa 0x269c0ed891f03ce 0x44411b4da1863e) (w 0xe941368be10672 0x1cec2598bf90652 0x1c6c4c78ac5060a 0x26440e7893d067e)) (q (w 0x269c0ed891f03ce 0x368454a8997063e 0x18da5f0c9a50bba 0xdc1124da194de) (w 0x3696086893c9b47 0x369e1828c610601 0xc026d4ca4f197d 0xaf448f4dab81de)))) (q (q (q (w 0xc0408a80e71332 0x36b6064831f134e 0x4346d7cadf1279 0x19544d24db19332) (w 0x36cc6d689a49b67 0x265a6d6cbe10272 0x2f8409c8dad1b56 0x2a546d889a49b5b)) (q (w 0x17746d98dad0a6e 0x36c620386269b5b 0x28ea5cac4271729 0x1c945f14db594a6) (w 0x24f44d285c709c2 0x366c18f89a7021a 0x1cec6d34db39b66 0x369e54a8997131e))) (q (q (w 0xec4649837b0fc1 0x1f5c2aa89950766 0xac49e85130b8e 0x4bc180810d0032) (w 0x294c4cf899312b2 0x1c6c39f88a914de 0x269c4cc8da70caa 0x265c6d68be1063e)) (q (w 0x26942ee8db3152a 0x29844ce412f822a 0x20c43998737134e 0x1bbc26f84e70a2e) (w 0x149c4ca85230846 0x15542f3886714a6 0x144c2da84c30356 0x19c015893d11ba))))))) (q (q (q (q (q (w 0xc0408689990032 0x267c4c98959022a 0x36ac09c812f1336 0x2a566da8866863f) (w 0x219c5f0ca531b0d 0x43c2dd893c9b4f 0x36ae5f3812f1336 0x17a26d6ca950bd9)) (q (w 0x36de2aa8db3952a 0x36226dcc6830c41 0x16ec39f88b310de 0x36f66bc85ec9b77) (w 0x2bc62dd874315e1 0x23740cc86551b75 0x36ee0e6893d03c6 0x2c2c6dfc6650e7d))) (q (q (w 0x370e2f6886b1b83 0x232a6ddc7211b75 0xdf4521874316ba 0x11ac0b34b5d8ada) (w 0xcfc6dd899088d7 0x4bc4cd831f134a 0x36ee2638dc2863f 0x148427f84350e7d)) (q (w 0x2c2c08a899909c2 0x219c4358aa514a6 0x159439685e910d2 0x4bc4cd8dab086b) (w 0x268a6e1c31f132e 0x13846cd4dc58cca 0x2f3c4348aa516ee 0x266c6d581d9123e)))) (q (q (q (w 0x36ee3968dba9b8f 0x268c6cfc7831b3d 0x269c6d58dc71b76 0x266c4ad89a11b86) (w 0x36ee18f8997025e 0x36f633284c11b79 0x36ac5d487831346 0x370e0f1895b1342)) (q (w 0x370c4d38be70869 0x266c6dd88dd022a 0xc7c4cb872d025e 0x10d60338138863f) (w 0x6ac48f88dd01ce 0xc04086893d0342 0x266c18f8dbb8332 0x2a5a18fc9a5025e))) (q (q (w 0x36d44204dc3884e 0x37261d78b1a9b8f 0xc7c4c8833f1349 0x291c39c8224863f) (w 0x20dc18480c50ee6 0xe440238cc5064a 0x291e07481d91652 0x24f427085b51b65)) (q (w 0x4540868dbb1332 0x36ec2b289a69b77 0x265c097899b15fa 0x372e18f898f01d2) (w 0x4140858067106d 0x2c6a6e6c1cb0272 0x36ea6e7c3af0b76 0x36ee4cd891f0ace))))) (q (q (q (w 0x37464358b0b1af9 0x265a6e9c6491339 0x36ee6e5812f1b76 0x17ba6e5cd79179d) (w 0x3245774dd59ba2 0x144c26f8db69baf 0xdc4cc8be7110a 0xc141958301022a)) (q (w 0xe7c4c8891f0372 0x3c4097899b0726 0xc7c4c78dbb0e76 0xa4c3158da29bb3) (w 0x1c4438a876b110a 0x3c46ec8329064a 0xc7c4c78dbb0e76 0x37660788aee9b47))) (q (q (w 0x263c6dd8ddb8e76 0xdc1804ddd863e 0x2adc28987150656 0x368c6ee87651bbf) (w 0x263c6dd873b01e2 0x11c09c4da3863e 0x2e143778db29bc3 0x379632a8c929bc7)) (w 0x6844c88a47123d 0x1d0c2dd8b85035a 0x148f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(38,113260906135695),(59,1843241),(72,389300641935207681905832887037490209366020),(73,14020088513050473963580),(76,34563822548854970544230584226231156800),(85,4280068014048962846740),(86,37782141889192951520952351),(94,124824616379946375282065427),(99,1720443782971269151),(109,73752444949314401467441285),(151,123706333667368),(167,9224371956933029240979),(173,76473561115161943271424148),(177,708130115659372099509044879381),(180,837758051981418645),(194,37783101322570959992258577),(196,5760439563852157033776580529463316),(259,10773132750418941878276),(260,10773348923201055662084),(261,4612077878328240087065),(272,810742502202318980),(273,1026919682631073957),(274,1026915284316102788),(275,1026919682362613892),(276,1026919682631049348),(278,1324083581899038726),(283,95668787273862),(285,633896030576466281221019943071),(289,135252682358919),(290,10268639318),(291,197369719930942),(292,3449191),(304,14499618255385133416482),(337,10551960975468025610271),(344,124825649438156246720233486),(348,684626315781480472),(350,37783396443445195127889940),(361,1612349146718314534),(384,92369245470760),(385,262462330828850641226625728530),(399,972869888756850728),(402,103366241058964),(407,77380587377131808972079252),(410,3547423),(424,37783211921961261162004511),(430,1612345847981678639),(431,130870721258093759498174490),(450,8633945525139679756445),(454,9335106447525364908189),(461,8633927506343123763357),(464,194071990353982),(479,8633945526239057166495),(485,4612122915425703477313),(504,80273342496835),(508,887298196832829572),(509,896305396087570564),(510,950348591616016516),(511,124804368744580),(520,11953940565911115702276),(524,125358554316997),(525,116561924366468),(526,125358017388676),(527,125358554259588),(535,13826056326),(536,83570937307177),(538,7969714099905478402181),(547,15053020595190753755202),(549,923326993851793540),(552,932334193106534532),(555,986377388634980484),(557,119860593524899),(565,703177750449056501326776868884),(568,15385147562957692182545),(579,1612345847780614223),(585,1720563079982997519),(588,129661352860747545828704270),(593,66497856833789775383339156),(598,37783101322570959992520752),(601,1098977826827509908),(603,123314603042287727034376258),(607,64079746868077093224218708),(633,187474853658728),(634,77380587633871627650638012),(640,1531274456545656852),(644,98966314582046),(646,1873515038850056200),(649,990910679573102740),(653,77380587570808037050065044),(660,108211478923908868393852998),(662,33551012250549086773936162),(663,1098981675319214200),(676,126941712488478997090025498),(720,1135030266232471708),(722,14020088509750059696157),(723,6198817630840223883304),(732,12986944721041146249247),(760,12080840745),(763,1724926491542208543),(764,76473782561664169179316385),(770,36574286156392577637171220),(780,1868003),(792,1062977070777794724),(795,210014909112382),(817,4464634545524141588497),(827,13134604256868827963460),(828,25636462686),(841,13429734148748914294828),(842,13429788193594314162220),(843,13429788191944442740780),(853,1080994217999302828),(854,1135039063399170220),(855,5192920853161189796119410466226348),(865,16040706222),(892,15790962430028167135282),(899,810734800721338420),(919,122106083114104110040383540),(936,138555311210682),(942,1711436585126035516),(943,563016480854884414),(951,1153060608667254972),(953,9002880402216092672153),(967,14351864145614343290884),(968,869298093987987615),(969,14647012050793696116740),(970,11400650838089163833364),(971,14352044302795457003554),(972,15089733908562725355524),(973,107598678076773038304157764),(974,15385147574504980783196),(975,35062427851553545898213396),(976,954849988797194324),(977,1153027620096827559),(978,3547445),(979,1711436585663037532),(980,10200981545),(981,126035017979635242799349786),(984,9335106449725394895010),(986,3514649),(987,3547417),(988,3350811),(989,3416349),(990,9335065929974743072916),(991,3547421),(992,77380144839928223009882272),(994,9445818439364506919072),(996,3252517),(998,3252519),(1000,3350823),(1001,9261364533069014925476),(1002,1544791851490902024),(1003,1720443782971244575),(1004,108211478896881772601589798),(1005,114852565098911130903347229),(1006,14352044320389790793794),(1007,14499618272979467206722),(1008,14610298719827390726178),(1009,14905446625006743552034),(1010,15089914065743839068194),(1011,14794766178158820032578),(1015,3350833),(1016,14942340130748496445506),(1018,5192893617573557357054497188839568),(1019,9445818464106941120593),(1020,62871263824369476659413128),(1022,3252537),(1024,3350841),(1025,124825649582289029129879566),(1026,124826092304153396034289690),(1027,117268165960611931365933084),(1029,3350845),(1031,129202415255684),(1034,77380587633871627650638044),(1036,3547457),(1037,3219821),(1039,3252549),(1040,2990405),(1043,9445602264932722991264),(1044,125355601207437),(1045,37782400242702921434046493),(1046,126035018123768025208995866),(1047,15385134060406556999730),(1048,14610298737421724516418),(1049,80273342496803),(1050,80273342496875),(1051,756685010740740136),(1052,1026900988382969956),(1053,954843394345042004),(1054,864771401797632064),(1055,12433582936723997425730),(1057,1135011022027219100),(1058,12544348967910376710169),(1060,968391031027835033),(1062,1053947328648847525),(1064,135802303979668),(1066,3514711),(1068,1134987379439861884),(1069,1080944183911415920),(1070,963850593599782998),(1073,12950091770787864870978),(1074,684627416702812184),(1079,3514721),(1080,1008886589873487968),(1083,9335097462319832473764),(1084,3449189),(1085,3481957),(1088,8560320698775009263749),(1090,7969952822025031950489),(1091,3481959),(1094,810728206269186100),(1095,15385147562958699274317),(1097,657604719426961424),(1101,3481969),(1102,972894630654935133),(1104,1153060604975915181),(1105,77380587593326035388268757),(1106,549492486222389279),(1107,66528238878807),(1110,196819360079910),(1111,846774596413595733),(1115,38884340957047103400135936313234882695),(1116,4280099536497441128484),(1118,16443228326),(1119,105563385004096),(1123,9298023808193663434908),(1124,73752887527039391577047177),(1133,119860593524856),(1137,126034796825896133218549796),(1154,108312768225412),(1166,10268737656),(1170,633901773896676373164203933900),(1186,1031423832416747653),(1203,633901773527669425848832401556),(1204,9003042531802073956499),(1205,125358553636981),(1216,32519705015408352836630375904680141983094006906914),(1226,119998505593084561080991748),(1238,131953475838004),(1249,9002826357370692731013),(1260,1098977826223325317),(1262,1139510222869659781),(1263,1026937271394050132),(1265,8855464092651978825812),(1266,810733703222796349),(1267,138553766912117),(1269,77380144799411771899838671),(1271,12544348966810663755796),(1273,7859263343234412232836),(1309,188022797295698),(1310,34155364430349063996833823),(1311,99517413433477),(1312,846776247090651269),(1313,210015110283326),(1314,188022797295701),(1315,294034042210919127002694011525051667775519),(1316,940937193163764747767149928516),(1317,210013029818430),(1318,4462664967282317123048100322132100),(1319,3416421),(1320,3023205),(1321,3383639),(1322,2810185),(1323,180875971715142),(1324,9003038032051945513128),(1325,3416445),(1326,3121505),(1327,309521886338974382107604516896),(1328,37783433323428041827393568),(1329,125356406153333),(1330,77379886400860856299815057),(1331,544759509646406076895413289100),(1332,3209877601057645953032),(1333,12544308438262644121620),(1334,13577348635934931157009),(1335,3383679),(1336,3137917),(1337,37783211921961260960677919),(1338,77379886400857008009109649),(1339,3121521),(1340,37783212016548400826384464),(1341,115465624150917801029713982),(1342,34155622684767196247621664),(1343,8744567407048492089396),(1344,8744711522236567945300),(1345,134702322122872),(1346,9445872512251077689564),(1347,1612349146718314566),(1348,3137913),(1349,563012082606669862),(1350,2810197),(1351,725145517147291678),(1352,53199193175658590463164552),(1353,869283249036984350),(1354,194070111248466),(1355,3579091736498750930976),(1356,4501501003276764282912),(1357,1724931989905735712),(1358,13577348635934931419184),(1359,2941271),(1360,107598678058756989319151652),(1361,1616859343818047550),(1362,3416405),(1363,2892117),(1364,76473561187228334476247236),(1365,29319919527919614859722784),(1366,3137845),(1367,210015110414430),(1368,3449173),(1369,9445818439365111021737),(1370,12581116359116990316576),(1371,8117540287063797440665),(1372,6863004042621361627236),(1373,1026943868463816800),(1374,37783433377478384651042854),(1375,689132662241525788),(1376,70729281728435107755532450),(1377,9445818439364976648352),(1378,6198795141428650868776),(1379,3137905),(1380,689132664657707060),(1381,9445872508951536042172),(1382,139104663568468),(1383,139104663273524),(1384,1058430033192616021),(1385,8855126288044705611828),(1386,869298644079460476),(1387,2150158270771006118241827568320546),(1388,139104663568436),(1389,1098981675319402643),(1390,1098995419684708499),(1391,544992735355641887),(1392,846776247359185044),(1393,77380587633871626241056949),(1394,9445872513898734166197),(1395,9003002018649968648340),(1396,9445872513898734067869),(1397,5192923329947815094563755007525026),(1398,9335025395928627650708),(1399,134153036538004),(1400,563003283292282909),(1401,80273342496888),(1402,9445872508949925167261),(1403,103065206253218178899132484),(1404,2353017036080758018233946767392788),(1405,8855464059666629992472),(1406,139100368904340),(1407,1139527815861256349),(1408,3514709),(1409,37783433354950489835978772),(1410,7822144650911939199040),(1411,7895931627206777421888),(1412,127554691555464),(1413,3449209),(1414,4612231011162743357471),(1415,3383655),(1416,210013029883966),(1417,210013029646387),(1418,9335052421375286984858),(1419,77380587521269540660576461),(1420,77380587593335931865440432),(1421,210014304976958),(1422,37783101322570960462135344),(1423,9445872513899808129203),(1424,9445818439365110866080),(1425,77380587593332631719485609),(1426,9445872512251077558460),(1427,1720563080452825150),(1428,7969862734086948462728),(1429,711649014467035166),(1430,118207768723486),(1431,62128246112294),(1432,9445872482559699689625),(1433,37783396497497736975376444),(1434,114852565098911131708653597),(1435,1711436585662906428),(1436,1711436585663037500),(1437,869298093920936096),(1438,7969714102104837128325),(1439,1540284404713799750),(1440,77379886400857008948658336),(1441,3449175),(1442,3137879),(1443,1724930340168548422),(1444,3449161),(1445,2892105),(1446,31435650392705809076453384),(1447,31435650401713008331194376),(1448,12987070831177568526368),(1449,2150145892881844370974053398265860),(1450,1135024764445753439),(1451,5111771407403575510474127448834244),(1452,1108016912724803759),(1453,9335106447525834768546),(1454,37783211944483107388170269),(1455,13023964333070359429180),(1456,131955623321684),(1457,107598936367221066481573924),(1458,117658348167263),(1459,1535784652907249672),(1460,1139531116677685405),(1461,53174251900070131614310201342227251232),(1462,1153027619291521184),(1463,3121495),(1464,139100368904339),(1465,139100368904325),(1466,12544308442110800461844),(1467,12544222866021097578525),(1468,1585329197751713824),(1469,1715924790516776992),(1470,77380144839928221734797469),(1471,1026926273861558336),(1472,1535780805556273184),(1473,1585329197751697440),(1474,309521886338924840862301519904),(1475,1544788004811014176),(1476,114852565098911132782395437),(1477,3514697),(1478,12987016787982039646225),(1479,12544308443210781990994),(1480,810733700538114069),(1481,3121493),(1482,508954589870039048),(1483,940937193163764738970586939412),(1484,1026919676791791668),(1485,114852565098911131373248581),(1486,1531305793096949828),(1487,134153036538020),(1488,3547433),(1489,210022761488506),(1490,14020592917858611003484),(1491,1099004215777730733),(1492,77380587561785990764036241),(1493,107598936367221066481573956),(1494,99515734925349),(1495,4612077878328575647773),(1496,1032498818955718821412696924228),(1497,126035128903311658865688636),(1498,3023201),(1499,9003002017000365129797),(1500,1098981675319574661),(1501,756695457309204614),(1502,4612068869480053448724),(1503,3481929),(1504,31435023104301719850483720),(1505,66497856775238581375606917),(1506,1878051627853185044),(1507,6493974569610130817105),(1508,864776896871931929),(1509,1535745066797269000),(1510,869299192425062449),(1511,12986944728738130296861),(1512,12986944728738600034329),(1513,287229897544375165541547147272),(1514,7121298999746992791697),(1515,1126004373065261210),(1516,5192923326925279062997258722361504),(1517,3579082729299630407712),(1518,5940392076472694267968),(1519,564567155771003225575670390932),(1520,27716730967),(1521,4464634540575400058962),(1522,8449599696438547349637),(1523,963862685744357416),(1524,4868332964280174423327107244474504),(1525,3579060210201176481821),(1526,76473561074627897155887252),(1527,126035128867289459990429732),(1528,114852565098911132782731356),(1529,114852565098911132782338093),(1530,12544200348022021005337),(1531,8633945525140149616802),(1532,623995531359238162279860240532),(1533,9003056068993060806820),(1534,9002984003701568995476),(1535,1080994217999302821),(1536,1720442133703827487),(1537,309521886338902317915691253780),(1538,4612235505416387600413),(1539,633901773675243375687850434728),(1540,22951944223),(1541,13209409048328719228998),(1542,633896029395861152452834492561),(1543,544992735825420373),(1544,954848893111279748),(1545,141303352131649),(1546,12101573076290661130248),(1547,8633945523490613641361),(1548,309521886338870791067555569684),(1549,37783211890433314655543316),(1550,869298093987987519),(1551,37783211899442161231568916),(1552,135802303979653),(1553,210013231210558),(1554,2515288693821595319438654726225964),(1555,210014909112414),(1556,210015110439006),(1557,3137895),(1558,4612122919274463871008),(1559,436899197338763296),(1560,4612068869479717904409),(1561,17613853160286055090968586459025743899),(1562,3137893),(1563,235302871089214),(1564,1950076232515354632),(1565,117658348617861),(1566,14429388830),(1567,3121509),(1568,13171538285660035973180),(1569,105563384447006),(1570,9076811514592278274246),(1571,107606942200102011332231188),(1572,14429487224),(1573,13577312605488242098193),(1574,12544308441011691626564),(1575,12544240880419607183380),(1576,197368176328774),(1577,1153027620231151649),(1578,1585320401255530525),(1579,9445746381770938777757),(1580,287231409033736142290602426388),(1581,187472571678790),(1582,522468140149022740),(1583,9445872510600199241915),(1584,73752444805181622010978437),(1585,562997787881807901),(1586,1612350795985756230),(1587,107598678058756990325923876),(1588,77379886400854259230048413),(1589,1657386792527921200),(1590,1612356293946572870),(1591,887303695062114436),(1592,77379554463065167451390111),(1593,981897982156210240),(1594,77380144799408473029337248),(1595,34897276676256323598667193628290602560344593629218),(1596,1612350795985731622),(1597,9076653866062714306713),(1598,4501428940184362688543),(1599,210013365452862),(1600,846776246755106969),(1601,1720442134173540383),(1602,15975173134796821102623),(1603,13135108664975164244003),(1604,118210385412126),(1605,8781442908838572581009),(1606,1130537659506532500),(1607,77380144839928223479644320),(1608,14130629332913497563162),(1609,563016480854868028),(1610,881451091183207301929778298948),(1611,188574365286504),(1612,544999333566333015),(1613,544999333566275615),(1614,1711506404651393084),(1615,210564597842024),(1616,995364245246640188),(1617,4612231011162609123357),(1618,1711436585461653564),(1619,18777495616067495222806125027235561506),(1620,14020088509750529450013),(1621,135251876954175),(1622,72846082459336082153635976),(1623,1711436585461653596),(1624,8633945526239191466146),(1625,75564874335441879278280861),(1626,226507516444776),(1627,210562785665109),(1628,107601666485341776270606372),(1629,210014908588079),(1630,462803294968600701273789431991982708801540),(1631,228706539700328),(1632,209465086214248),(1633,37783433413510480675012700),(1634,103366240837765),(1635,103366240018453),(1636,1612345847981850662),(1637,1932101420115869704),(1638,307042983687519092713074475052),(1639,180877783892072),(1640,13134604256868827963428),(1641,562997787680579615),(1642,139101174407316),(1643,13134604257418583777348),(1644,5645266702485080916033),(1645,5645266702485080940609),(1646,119687567288490562035482690),(1647,124807187701924),(1648,12101573076290526912520),(1649,124806717800596),(1650,139101174407332),(1651,25942836127355921462632720756362311845709443399697),(1652,73752924623199418436657316),(1653,12101532530699741241361),(1654,77380587498732848476881044),(1655,9445840957362442461344),(1656,210013029646395),(1657,519969070832907477834538448757599385255970),(1658,881448370657337264750505599044),(1659,134702322122836),(1660,9003002018100078477460),(1661,12101532530699875459097),(1662,14094897806459651350560),(1663,114852565098911131976998957),(1664,7708197100478817945883887129886780),(1665,108312969494662),(1666,12101532540045589946385),(1667,1585320401322639391),(1668,8634103167071704154212),(1669,4612231011163414446111),(1670,95507501216557454743404572),(1671,1004371444501381182),(1672,73752592532275842887622813),(1673,107600485893723258083909700),(1674,851249057170784348),(1675,210014103388219),(1676,41875631329832079799190747713813840020),(1677,3088743),(1678,2271899778577775274351287710793772),(1679,9445818460806795624557),(1680,981902380337037398),(1681,1153027620096835759),(1682,1153027620096835743),(1683,31435650401713008196976648),(1684,1711471770639171676),(1685,12544308438262912557124),(1686,9335151509363249086651),(1687,12101532542244747280389),(1688,117110941851805),(1689,115154464449364470646194244),(1690,73752887684684622807072900),(1691,73752887684684622807343251),(1692,9445872510601272983739),(1693,1134993975838253151),(1694,37783211944483109401493536),(1695,37783211944482007742152735),(1696,57126357185280545155973151),(1697,8634103167071704154309),(1698,14942340134597927993410),(1699,287231409033704604446813823001),(1700,1080987069898653895),(1701,12987070831177568092189),(1702,8892384591956164354210),(1703,134153036538019),(1704,66800973678358627643179140),(1705,9445602263833278390417),(1706,54708505568573133838581845),(1707,959366236432547868),(1708,869294244891959444),(1709,9445818439364976574609),(1710,72845455265533976401526924),(1711,13023923784178958221332),(1712,287231409033736142291944603668),(1713,1932097572764876832),(1714,66498484090639526938181777),(1715,604185469190841254758529122461),(1716,604181540181999570305777287332),(1717,13134644787616005505101),(1718,130307430326404),(1719,1324097326197047335),(1720,7674638256168252850309),(1721,1107989973884592297),(1722,10773389459995748507652),(1723,231455318769768),(1724,194071923425384),(1725,36574286156395327020302368),(1726,25233924212),(1727,3088737),(1728,9002970478057132277913),(1729,15532915181327804457000),(1730,139100368904345),(1731,22952001623),(1732,1585320401456857105),(1733,1585320401456799761),(1734,12986944728738130567197),(1735,188024743510103),(1736,1720563081526624343),(1737,14130768977492731273276),(1738,76473782561672966145056988),(1739,1914091971019407408),(1740,42540427909024748703890405990354649232),(1741,92369245093928),(1742,8449424029660774301736),(1743,9335137997463043195040),(1744,227057339342910),(1745,1139529464256077864),(1746,92369244717086),(1747,23690199127),(1748,196270946680936),(1749,756688856548106280),(1750,3579091736498885230624),(1751,50780714139934452911611944),(1752,107598678076773038304174116),(1753,3579091739247999860768),(1754,227055460081746),(1755,8153897781426362400800),(1756,107603142224867673034735684),(1757,972894079020113960),(1758,4464634545523403767840),(1759,206716307144817),(1760,231455318769777),(1761,436900846740570144),(1762,1080956277666684968),(1763,187473041481810),(1764,1720437186371264543),(1765,299616552193190518949847236637),(1766,65288193081355205168209960),(1767,1720437186572591135),(1768,23690420340),(1769,1026913082138239016),(1770,4464634536726975086624),(1771,134153036537877),(1772,1098995419684708505),(1773,117110606307481),(1774,972880884880580648),(1775,4949452702198146538173362431229992),(1776,972865490711117959),(1777,309520072249205632218847215648),(1778,68727597662268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695201,get4 s2695201 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695201 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130c2f2810f17cd 0x291c49e8dcd11ba 0x1d0c3ad88c310de 0x269c38d80f106d2) (w 0x263c6dd89a51b46 0x291e097899b063e 0x1cec07885551bbd 0xc7e18f898f1b76)) (q (w 0xc7e18f8a471bb9 0x892523cb7b0ec1 0x2a945bb4b7b8966 0x21bc63b877c9b47) (w 0x1cfc45488b314de 0x6ac6de4c778e3e 0x263c040872111ba 0x1ccc0758aef02fe))) (q (q (w 0x25643328c77132e 0x764260899f1326 0x9d413b83a90732 0x256c1dd89a1076e) (w 0x26941de893d0b76 0xbec03e83009b77 0xf94098817f0516 0x1462145c1d90732)) (q (w 0x14ec0ae8dcd89da 0x4340bf817b0062 0x4c40838301022a 0x7641cc828b04da) (w 0x377608a853a8517 0x266c6dd828b0e66 0x365c458428b8d8a 0x199438f8d978e7e)))) (q (q (q (w 0x13041f282c9134a 0x265c1cc81d91336 0x31da6ddc28b0b32 0x98263bc4c10cca) (w 0x31dc1aa87fb19e2 0x219c537877d0d72 0x9d42dd82770bca 0xef41dd83b7127a)) (q (w 0x16644cb8dbb0752 0x25644d0828b0aaa 0x49c4ad899f1326 0x266c26083c7063e) (w 0x2b1466a428b825e 0x6846d24355931e 0xd543908be71b7a 0x31de27b8535134a))) (q (q (w 0x3772678cd790bc9 0xa2c48f899b18ee 0x33c2145c12f063e 0x4344cc893d0b6a) (w 0x4bc4cd84c1022a 0x199414589a70e36 0x26544184c77934a 0xc0429380190846)) (q (w 0x169c4cf899312b2 0x1cfc4548a53021a 0x15a44cb85351332 0xc7c63b85650ab2) (w 0x269c38d812f1336 0xa2e4d286650516 0x23742618dd10bd9 0xd540cc81e30e42))))) (q (q (q (q (w 0x26944ad89a11b3e 0x1cec194435589ee 0x31de1b48de48b4f 0x269a678c71b114d) (w 0x266429d8cf106aa 0xc7c14589a3134a 0x36ac08a812f1336 0x2a52145c12f1336)) (q (w 0x2ee4180435589c2 0xcfc4c783050e6a 0x2a561458991134a 0x35e628283190c49) (w 0x28ec3598855186d 0x2a945278d78986f 0x1ca45c74d798e52 0x35e66bc884e971f))) (q (q (w 0xc7c09784f70a75 0x197c65a4da58a3a 0x26745298cb58e3a 0x2b145f38d9d0a46) (w 0x36944d2833f131e 0xa2c4c8812f1336 0x15546bd4da58a3a 0xdc4ce85190cbe)) (q (w 0xc1419583011b3a 0x2f9c48f81b90603 0xcfc4c78ac5073e 0x13844cb8733134a) (w 0x14746d286eb09be 0xa2c4c8812f1336 0x355254acd9b152a 0x137c6da4ac58cbe)))) (q (q (q (w 0x197c39f83011152 0x24f44ce873b035a 0x36744cc853b17ce 0x266c0988115021a) (w 0x1c6c19f898f134a 0x2a544d3831f134a 0x4be097828b1322 0x2692098cd030a31)) (q (w 0x4bc47e828b8696 0xc7e1618b588603 0x30b254ac11d1279 0x13046e14b598752) (w 0x3e407288369aab 0x36763778db49b37 0x36962f688a510ce 0x1a0c6d5c4af0dc1))) (q (q (w 0x2fd62038bf49b77 0x23f41a28d31131d 0x13c11b4ddd825e 0x265c6ee891e9bbf) (w 0x20da6eec5650ada 0x379619c80bf009e 0x15542f48d8310d5 0x1c1439e876d1332)) (q (w 0x264466a8c531bca 0xc1439a8bb90602 0x4bc47e8345131e 0x379e1d085e898a7) (w 0x1dac2aa8de98e82 0x69c149876f1bd7 0xeec1db893d04ea 0x256c4d083a9077a)))))) (q (q (q (q (q (w 0xc044c88ce518a6 0x23f41a2898f0e6a 0x1bbc5f14c53825e 0x360c46687770dce) (w 0x1cf44cc864f0d66 0x329a6c1c3051bca 0x1dec2f686b90e96 0x29bc437877d1846)) (q (w 0x196c39f88a91166 0x9dc10d899d0e3a 0xedc49e8275034e 0x360c1d483bd0776) (w 0x2ee462987831346 0x268439a8cd519ca 0x256c4cf899312b2 0x263c18283011322))) (q (q (w 0x264e09788fd068a 0x24f446881a71ac5 0x314e1d483bd1486 0xf9446e82f90f11) (w 0x17740cc81bd07d2 0x264c4d38ddd18a6 0x23f41808991134a 0x37442f44c53825e)) (q (w 0x1c6c6ee8c53194f 0xc044c88993134e 0x6cc5c24993934a 0x247c3a1871b1bba) (w 0xda41c98391134e 0x26941a2898f1326 0xc044c8812f11fa 0x264e02d812a8603)))) (q (q (q (w 0x3332629c6b70eed 0x124c4014d838506 0x200e54f863c8927 0x29bc6134dd18a4e) (w 0xfba6eec5ed10ce 0x32526f6c1dd182e 0x1b2264ac6170e46 0x1acc6138ac7958e)) (q (w 0x37c626085e49bdf 0x24f257cc40715f1 0xc045f385bb0242 0x74460b83e48603) (w 0x2ee46f28aee97cf 0x1d0c6614df3860a 0x1cd44d386850e32 0x269439c899d0cb6))) (q (q (w 0x171c09189989987 0xea41de893d0ebe 0x3cc0708de5106e 0x15cc48f81e117be) (w 0x266c32d8cc30aaa 0x267438186fb0602 0x265c39a89a70e72 0x2fd2661c9a50e76)) (q (w 0x1ce44ce88ab154a 0x323c0f0891f0ae6 0x268466189a30f0e 0x266c39d899712b6) (w 0x269c09788fd0602 0x197c39f4cc38e6a 0x267438c8cc31bcb 0x324a661c9a50e72))))) (q (q (q (q (w 0xe4448f85730c92 0x265c4d38cc306d2 0x1cec39a89a5133a 0x31dc4d34cc38e72) (w 0x16c5ca4df58726 0xb2446e89a31bef 0x75411d8a750f82 0x22a45298c09127a)) (q (w 0x256c4d086550e7e 0x1cf44cc83011336 0x1c6c1c7812f11fa 0x2b9a53ac393134e) (w 0x30244cc8ae78a66 0x366c49e88a914a6 0x195411a81d50e7e 0x265c53a833919de))) (q (q (w 0x266c6fa85550ae6 0xe4448f8cc30602 0x2fdc1dd83050e36 0xe4c4d3895b1342) (w 0x1454277883694eb 0x24f26facd9b128a 0x1cf408e89991812 0x338211ac2350672)) (q (w 0x2e446e8df980b6 0x14642008413011a 0x181c5dd883709de 0x366c6fa832b128a) (w 0x2e2c049899d046a 0x22cc4cb8a5b14a6 0x15542b988ab1152 0x266c3328c930e7e)))) (q (q (q (w 0xc1438d891f0602 0x268c3a1812f11fa 0x29d43c383e107c6 0xda466183011336) (w 0xe4c4d38391071e 0x256c4d08bf70776 0x294c5878c0a846b 0x8d611a89a487c7)) (q (w 0xc044cd81e11821 0x4bc57783051772 0x213246ec2351986 0xfa45a0891f876e) (w 0x2e7c4ad89a111ba 0x36c246eccc3046a 0x1a1439f88ab149e 0x9d410d899d0cb6))) (q (q (w 0x1c7c4ad89a10776 0x2a5441b4a758402 0x266432780bf15be 0x2e7c53a8df30e7a) (w 0x26941828bb915de 0x36ba53accc3046a 0x30432780fd0292 0x1c1439e83671332)) (q (w 0x268c53a83b71be6 0x23743c28787134e 0x26941828aef1772 0x330c180899b025e) (w 0x1b3246ec997046a 0x2e7a53ac60d095e 0xfa41f7891f923e 0x2d0611a8cc31342))))))) (q (q (q (q (q (q (w 0x1dba5ddc8230885 0x1442984c0b8b16 0x1cf429984eb00a3 0x266c2d485c71332) (w 0x197c3af8daf8602 0x26744d28c0b134e 0x366c13a821b0526 0x2e7c57783bb076e)) (q (w 0x330c4ad89a10752 0x75449e88dd046a 0x36c6180899b1682 0x1cf46d788a71331) (w 0x1c6c5778df31b36 0x75449e88dd1986 0x36c4180899b1682 0x162c5924b41846a))) (q (q (w 0x26945a089a71be6 0x330c180899b1b62 0x2a52592c8dd046a 0x22a453787770b8e) (w 0x266432786b30e7e 0x1d0c3c389a30e7a 0x366c3c289a70e36 0x266c59289a515de)) (q (w 0x237411a8cc30602 0x267432d875e952b 0x24f413a8daf0436 0xea41dd83bd076e) (w 0x2bbc6cd8a951be6 0x269c4d289a3173e 0x237459287850f0e 0x256c4d08cc3046a)))) (q (q (q (w 0x309a11ac3011336 0x316c2824301968a 0x7a45d448dd89c2 0x263c1a289a492b7) (w 0x8d609788fd046a 0x22ea54ac0f31289 0x1412592c75b1b42 0xa2c4c8479b8f36)) (q (w 0x4be09788fd046a 0x188a11ac4070a01 0x36ca145c6170c8e 0x348c6584b4189ce) (w 0xd944264b4587ce 0x14525d4c3ef07d2 0x2cf262dc511006a 0xc246814cb180d6))) (q (q (w 0x1464661c3250652 0x34c2b385009b37 0x36362d98d8c9b43 0x2ada6d7c1ab1719) (w 0x135c3084db18a72 0x8541924df38f02 0x37ee1cc876e9beb 0xc926fec3990ed9)) (q (w 0x16643b84ba99752 0x1ccc0ad4dff8e66 0x3806266861282b7 0x380e28a84790a2d) (w 0x17a268ccd190a29 0x1a643174e05835a 0x188452886c89c0f 0xfdc1fa8b3e94a3))))) (q (q (q (q (w 0x1ccc0758bec9c13 0xf925f6c4eb0a6a 0x6642f44e0b877e 0x69c2f44e0d8aaa) (w 0x205639888149c1f 0x38463c281e70c1d 0xfb2709c2f50dc9 0x34e270ac2570576)) (q (w 0x173458a4d398d32 0x2b8e3c28ae29c2f 0xfea27ac73109e9 0x1c3c3b44e1980a2) (w 0x11cc23b85111c37 0x73c2ed4e1d8e66 0x2e261bb8b889c3f 0x312a632c64718c9))) (q (q (w 0xa5c35642d785ae 0x2a6e54d877c9897 0x3886372849f0db9 0x19c2711c6c10db9) (w 0x16d42f44e258472 0x38a621785309c4f 0x38ae0ec80e902f5 0x25a639c80dd12d1)) (q (w 0x149452988a91af9 0x4544ed83f707ea 0x38be38f873e9c5b 0x26ac07783051289) (w 0x275e38f872113ae 0x4544ed8c970a49 0x38b264bc3f707ea 0x44408383f113ae)))) (q (q (q (w 0x1cc455443f193da 0xc4e189882e93af 0x1cfa554c54b0bb1 0x2782664ccc91a36) (w 0x38b64f683f10c92 0x27844f6871d192d 0x14421f8ce2d07e2 0xcaa64bc58b0e66)) (q (w 0x1762716c0f10e76 0x8547164e31889a 0x3c466a4e33860a 0x38de2aa87709c6b) (w 0x38e618287390655 0xd9a71dc71f1af9 0x85471c415382a6 0x5360a683669c7b))) (q (q (w 0x4400580151075 0x3b441d4e3f93fa 0xc1c1934e4181ba 0xb745604e43842a) (w 0x2ddc0d08b809583 0x8f42204e458ace 0x111a11ec8ad084e 0x297a723c46d0a8a)) (q (w 0x392639285650e86 0x248a725c0370441 0xaac1164e4d873e 0x1882727c63d0c82) (w 0x36a638e86851b52 0x39462b287431531 0x394e0e081ad11b1 0x39561cc87830edd)))))) (q (q (q (q (q (w 0x34b613a838d1a59 0x219272bc5651765 0x24440058011002a 0x15fc2788e169cb3) (w 0xa5c1b082749c2f 0x95272dc76d0ed2 0x952012c02f004a 0x2cd272ec033004e)) (q (w 0x1d6a59ac74306fa 0x6ac2f64e5f86f6 0x3b42594e618986 0x1c341cc876a9cc7) (w 0x215452246ff8dfe 0x22e627088b89ccb 0x109c4568a9f0a4d 0x15b41bc8b84953f))) (q (q (w 0x171c0f98a9e9ccf 0x3b44a24e6992f2 0x44408388331cd7 0x13846694e6d860a) (w 0x39c61dd8d729cdf 0x7dc0f984270c81 0x39d603b89589ce7 0x309a73bc11512e1)) (q (w 0x33c2544c73f1512 0x31e44c14e798b66 0xda465085189cf7 0x39f639d80f10652) (w 0x100473e840712d9 0x137c73689790c4a 0x1cfc4558a4f105e 0xc140fb81f103ea)))) (q (q (q (w 0x1d0c4c3871b0c8a 0x25643368e7a83eb 0x19140fb81f3069a 0x25e2417c8a9161e) (w 0x22ac527882f18ce 0x19140fb81f10e7e 0x20ca73fc9870e36 0x34dc28b812301f2)) (q (w 0x3e44e14e818e76 0x48c41949c38e76 0x39cc4b889c30236 0x22a4587834d12b2) (w 0x23e473f896d0e7e 0x1c6c322830503ea 0x8cc41941f5930e 0x7dc0f88c669cff))) (q (q (w 0x1cfc4558a4f18cf 0x36f2741c71d0c8a 0x6cc08e89390b76 0x39448d88f91066) (w 0x3a0c4b68aff1c6a 0x1cd41c98bb919aa 0x339410a89790e3a 0x261c18281f51316)) (q (w 0x260c3c18b449d07 0x339410682531d06 0x262c4be81ef0726 0x6c462a4e8383ea) (w 0x2124666891b11f2 0x11a44b8842515fe 0x39cc320896d0802 0x21bc6338c870c4a))))) (q (q (q (q (w 0x22a44598a4f161e 0x25e438e873f1156 0x7c40f986c50cda 0xc144b2825f03ee) (w 0x25840fa898b0c8a 0x23e212fc9871d06 0x19bc41782151c5a 0x97c4c386450e7e)) (q (w 0xd2c47c482f860a 0x25e410a8e2d12cb 0x261c182882f0e3a 0x31e2417ce8312c2) (w 0x2bfe39f88a9161e 0x260c417896d0e3e 0x261c0fb81f304be 0xd244ac425f8c8a))) (q (q (w 0x20ca417c98704be 0x335406e80ed0222 0x7d44c5882f12c2 0x97c4ac834d11f2) (w 0x94c5a2425f930e 0xe4c4be81ef041a 0x339412f89750f0a 0x25d473a81f51316)) (q (w 0x14cc74041f584be 0x10044b6897109d6 0x1c743128c67115a 0x7c40f9866d12f2) (w 0x25d4322898703ee 0x2c3c4558a4f04be 0x3b44ee482f9152 0x4440838832968b)))) (q (q (q (w 0x1cfc417866e98cf 0x191471e89790e3a 0x97c4ba807712b2 0x2c3c73d4c87930e) (w 0x1c7c39f88a9105e 0x256464380f112da 0x25841a5807711f2 0x191412f897503ea)) (q (w 0x7d64c381f703e6 0x97e4548b0f1ce5 0x270c4b6864915bd 0x43463389711272) (w 0x39b44bc8305022a 0xd2c4b0482f930e 0x84c013825892eb 0xc8448f897498cf))) (q (q (w 0x11c12c825b0646 0x25f41998c671066 0x20bc47c81f5130e 0x2fbc4554323817e) (w 0x193c4bc873f0d0a 0x2ee44c185730e72 0x33945fb82f51316 0x97438f834b12c2)) (q (w 0x3cc013896d1236 0x8bc41989c30426 0x2fc1918339009e 0xc140f8897d03de) (w 0x20bc47c81f5130e 0xbd457f898283e3 0x25e44b0871d0c92 0x96412d82150696)))))))) (q (q (q (q (q (q (q (w 0xcdc6338833008e 0x7d40fb81f3017e 0x261c41788f903e2 0x7ce12f873e83e3) (w 0x7de4bc86490e3a 0x97e4c3882f12c9 0xad4419821304ad 0x7d411783390236)) (q (w 0x7d6182873d0246 0xd9c19c80c51cfd 0x84c1068275076e 0xca419286fb0dfa) (w 0xc144be81ef17ee 0x7be12f896103e2 0x7bc0fa81f712e1 0x7be4c381f11c7a))) (q (q (w 0x4544b88e6d1cd1 0xd3447c810d1272 0x7be4c381ef12b2 0x7c62b381a118b1) (w 0x1daa0fac7150655 0xfa20fbc58f0d56 0x11a421f425f839a 0xcde07683248647)) (q (w 0x106a123c2470c7d 0x79c1f6482f88f6 0x1d0c2d987769067 0x247e2b28a6a9237) (w 0x390a49cc1cd1c15 0x7ca4acc7390706 0x69c71341f38caa 0x120414c86aa92c3)))) (q (q (q (w 0x25962d985e48903 0x18524b6c1e307d9 0x11842bd4971893a 0x261c39081f292eb) (w 0x7ce73b81ef12ba 0x23e24bcc06b0271 0x25744c381f3068a 0x1c8439f41ef83de)) (q (w 0x23e66158c2683e7 0x39021f8c3f11205 0x1cec688490381e2 0x25f632482d292bb) (w 0x38724c1c34507e1 0x1cc469c498788ea 0x29ae39a8ae29317 0x391a571c3911c55))) (q (q (w 0x1ce47214aff8ce6 0x228e2c188a2990f 0x34da05ec0cd0179 0x1c8c67f40cd8e76) (w 0x223e2b7888e999b 0x293259ac7271669 0x1c945d94a4d81e2 0x30963398c249767)) (q (w 0x13ca67fc73b1acd 0x1bac59944f38e36 0x301e39a8c069667 0x3852688c73b1b35) (w 0x1e144ad4d3785ba 0x34e632d8da892b7 0x262680c7231a01 0x6cc6a34099838a))))) (q (q (q (q (w 0x359e38d8d7a9a8f 0x1d26cdc5b31b49 0x40a039c073000a 0x4ba03ac0ff000e) (w 0x13bc06640ff8692 0x40e39488b8819b 0x2d7245cc5b3186d 0x8346724b5d8e4e)) (q (w 0x155c2b18446986f 0xe7c6468ae88aaf 0x2ba6399859901ee 0x5fa6d2c3130a09) (w 0x36a63b784818902 0x382e35082f10dc9 0x189230cc6190e2d 0x2c3c5df887b047a))) (q (q (w 0x13845c78841108e 0x1dba70ac7290c2e 0x1ac43fb447b88f6 0x109c27485248fef) (w 0x387629e860e89d3 0x18f2713c0ed117d 0x390630b8e2b884e 0x148421f84df176d)) (q (w 0x22cc5c588a914a6 0xd3471a890c9c87 0x34265108d089c8f 0x39a6350839d0edd) (w 0x1812214c4290a49 0x17ba302c6f30dd2 0x14926bfc73f1afe 0x3b421a4e6d884e)))) (q (q (q (w 0x1cec5bd8e2c886b 0xc144e14b7b81e2 0x14e40f381389ce7 0x39de2b68d3e9ceb) (w 0x146273dc4c31afd 0x112c22b83f90b46 0x96417a866e9cff 0xc2473f804f04aa)) (q (w 0x1cec19581fd0e2a 0x36f2740c3910726 0x197c5114e838342 0x41c73f4e858cca) (w 0xe441c9873b0222 0x39cc09b8e8103f2 0x4441fe4e8781e2 0x3a040fc8e8709de))) (q (q (w 0x3a0609b8e7301e2 0x28bc5058b6519e1 0x95416e8ac115aa 0x1c5473f810b009e) (w 0x25a410a832b03fa 0x3c439d81371d02 0xe0c1c985351ce6 0x1dc43c4404f8722)) (q (w 0x1cec0278aee99e3 0x8c412a404f81e2 0x44408388709d03 0x2d8e5b180929d0f) (w 0x13e0278e731d0d 0x1945608e8104e9 0xc2468c8e7f08b2 0xe0c1c881fd0e2a)))))) (q (q (q (q (q (w 0xc94195838f0726 0x13c73980f10e76 0x41c1fe8e7e809f 0x376c1c983910222) (w 0x1cec739804f03f2 0x54449404f81e2 0x346647680110016 0x18424b8c9710c1d)) (q (w 0x1b326edc4d10b22 0x314a73fc29f0556 0x14cc64b4c538dde 0x1b3413e8c249d03) (w 0x1a2456b4e878d92 0x7bc312862308d2 0x36462e38d909d13 0x2b5a745c5bf0a45))) (q (q (w 0x3a360f785bd0b86 0x3a3e26984cd0015 0x3a4649286a70ed1 0x3a4e2f684610bd1) (w 0x30ca048c1ef0121 0x7bc6734c3383de 0x14b60f7852c99cf 0x1e3a4c0c1ef1301)) (q (w 0x7bc5a9478f83de 0x1e660f7879896a7 0xa3c9c1ef0f25 0x7bc3f1400383de) (w 0x1f960f787e48fc7 0x1e5a3f0c1ef0fc1 0x7bc130479783de 0x26560f7899484c3)))) (q (q (q (w 0x33ca65ec1ef1979 0x7bc56b4cf383de 0x7be0f7830295af 0x2452181c4b115ad) (w 0x3a5e5078e95822a 0x1fcc5298e999476 0x3a6e1d785bb1496 0x3a7656b84050c41)) (q (w 0x17aa74fc1151419 0x101425c862108da 0x1aec35e820315ae 0x29f451a866d144a) (w 0x204c40b8a4f10de 0x17ae322867507a2 0x24d2409c5bb1cc1 0x141c0b38a0117da))) (q (q (w 0x28ec236846f141e 0x2a945278a530c42 0x21cc43488670f7e 0x289429684051026) (w 0x6b451a82db0cda 0x1bb43738c231496 0x290c51c891507e2 0x19d413087eb0c8a)) (q (w 0x1dec3a5877d054a 0x9e46e783af0b76 0x1bb4611877d0bd6 0x3a6c18e83f10e96) (w 0xcfc19e833b025e 0x16ec589877b0dce 0x2472237c3af035a 0x2454164825d00d6))))) (q (q (q (q (w 0x1b417b825c8a0f 0x1acc4098a3511e2 0x141c1e8881710de 0xc74100891508de) (w 0xcf419d812f1d36 0x1df458981ad067e 0xebc2dd877b0dce 0x141e3f3886088df)) (q (w 0x25d406781450319 0x1f743dc885f02c6 0x17b4749848b088e 0xcfc74c41458bd2) (w 0x16ec19e8a4b1686 0x21ac0a24163875e 0xcf41f881630f86 0x290c3be8675035a))) (q (q (w 0x16ec3bd874b1846 0x4ba0a2c46f075e 0x1f3c11641638676 0x2ec020c0410006) (w 0xc7205dc18d031e 0x41c42c446f85fe 0x1ee626188f28bd7 0x1f0e26184c111dd)) (q (w 0x1b7c04684ab0165 0x112439886991a5a 0x1d0c68f8758811b 0x205e51c878b0e4e) (w 0x1902046c08d0451 0x192c30b86250866 0x9244658a4f0e56 0x1b0c36f48ef919a)))) (q (q (q (w 0x84410b8699011a 0x8bc40b88ef144a 0x96c58482010456 0x23c451a806d04ba) (w 0x15542578e610982 0xc3c1e385e90bda 0x232c52d85bb0bba 0xf4416488d110de)) (q (w 0xcfc48a8a2f02c6 0x5144698819067a 0x28d2046c1ad075e 0x98240bc66d0982) (w 0xb6c3f580bb08de 0x188c312827d0816 0x130c30b88ef06ba 0x1e9419a85bb0982))) (q (q (w 0x9244658a4f11a6 0x1cac3228a2d119a 0x1eaa05dc817144a 0x98434a87470286) (w 0x1fb43c986211036 0xb6c21584330fd6 0x185c115835d0c82 0x12e4478806d04aa)) (q (w 0x9e410284c10986 0x1cac05d82010622 0x232c5278817144a 0x28b416488cd0492) (w 0x245404685ed0c8a 0xcf419d816307e2 0x206443783d1067e 0xebc0a288d311a2))))))) (q (q (q (q (q (q (w 0x91a046c1ad0b76 0x2ee30b86b30c8e 0x50e3f087cd0459 0x24720a2c4c10d99) (w 0x185c57c42059962 0x2c0088870848f 0x246a16dca17002a 0x111a188c5b3196e)) (q (w 0x161c72c435d8f32 0x6e46a5440b8b36 0x19061c28c5688df 0x1b9234ac1dd07d5) (w 0x11e423d47ab8d32 0x1dbc3a6859e88f7 0xa412b47e18ed6 0x1c4458f47eb84b6))) (q (q (w 0xae615c89128fdb 0x5fa40dc5f1025d 0x15da14cc299052e 0x2ba477c7dd10be) (w 0x25d60338c1700fe 0xa3614b828d07d5 0x1adc3bb84890d91 0x22c444d88a914de)) (q (w 0x98c13683a294fb 0x2be6201835c8747 0x2c7e39d80f90a31 0x285a5f6c5c70a45) (w 0xd0c4d04c5780ee 0x28ac17a89a09a3f 0x1a04398876a9a5b 0x1dbc5194d4b8cf6)))) (q (q (q (w 0x373e33d85550aca 0x22a453785b31485 0x3a6639083a90e7e 0x19ec34087330ed5) (w 0x282c74c82da9d37 0xd346ec89109d33 0x2212750c73b145e 0x37841948cc30e2a)) (q (w 0x203a661c73b01e2 0x2ee419487170186 0x24c2061c67f0d02 0xaf606480e9057a) (w 0x19ec34087350ed5 0x192455c89a09d47 0x3a96139826f0cae 0x1924752862f1441))) (q (q (w 0x19fc33d8645145e 0x3c415e89fc9d4b 0x282c5178aef057b 0x3a8c51981151d4a) (w 0x40a752c3db07a6 0x192415e83250402 0x1ce44fe8d09145e 0x4545058ea50e76)) (q (w 0x28cc22c8455089e 0x3a961ed83d31d46 0x3a9e0888107101d 0x28ba754c0bf0271) (w 0x2b7c5174eab8686 0x3bc12c89fd0c8a 0x268403581390066 0xccc4a88a0b1d56))))) (q (q (q (q (w 0x3a944dc83bd022a 0x51256fc3d91d4e 0x1cfc458889b0d66 0x1c842628d969d57) (w 0x3a645194d97945e 0x113c74d85350a72 0x254274cc45908aa 0x14842e38e9b877a)) (q (w 0x109c39f88a914a6 0x3a644fe872109c2 0x19f417c87f49d33 0x1fd633d8455089e) (w 0xb6c3fa8eab1455 0x1c8474c8d210a6e 0x116422a844f0592 0x3a944dc83d307b6))) (q (q (w 0x195c69647f595be 0x28bc3fa8adf8c9e 0xbd468f8a2e8feb 0x34b675289b91456) (w 0x347c1798d971a31 0x1fd43228d2d145e 0x113c1648ea51372 0x39623fac45908aa)) (q (w 0xd344d04d2d869a 0x3a663a186369b2f 0x3a8c752c3451371 0x1fd472c83d307b6) (w 0xf4e227845508b2 0x3a6451582f51b2d 0xea439f88a914de 0x115422c87f51cb2)))) (q (q (q (w 0xf4c519871b089e 0x1fd63598b1c87a7 0x14b21e9cadf07a5 0x2c763bc8a430b82) (w 0x35fa1e9c3d3145d 0xb6c49881b70ace 0x1c7c22c844f08aa 0x6646bf4eab93fa)) (q (w 0x373e38f83e91b9e 0xe44756c3431371 0x130c4fe8eab1b9e 0x1164227845505b6) (w 0x15b40db8d7e9b9f 0x3a846988ad51262 0x130c1a189b904de 0x2b543b54eab945e))) (q (q (w 0x26e4755871b1466 0x1a0416d8dcf0686 0x116422a844f04de 0x1daa6e7ca2f0cf6) (w 0x1c8451989b90726 0x3abe33d86810e36 0x26841e980771b9d 0x116422a82f91a32)) (q (w 0x373e5178adf089e 0x27f42b28dd70a01 0x1cfc4558aa51d56 0x18bc38d84011c96) (w 0xf8416d8a330c5a 0x373c3c387830db2 0x268433f867b04d2 0x116422a82f91a32)))))) (q (q (q (q (q (w 0x1b665178adf089e 0x28bc36c87391d59 0x167c67846d99342 0x1ce475083050ee6) (w 0xd0c1a689b91222 0x1a041f08077145e 0x268433d8459089e 0x2542678ca210db2)) (q (w 0xda42dd83e903a2 0x1acc3a18c930eee 0x22a453785651b9f 0x28bc4fe871f0e7e) (w 0xe642cf87689baf 0x375c5198d4b0e62 0x116422786810bba 0xf4c3298c570cf6))) (q (q (w 0x28ac137826905f6 0x33c44d08a210db2 0x352c1c98eac98af 0x177c6e74d4b9342) (w 0x29bc44d87770d9a 0x1acc32988a91162 0x1dc4d04dcf8e86 0xb6c6e7873e9baf)) (q (w 0x3abc6a58a331bae 0xb245178c570e6e 0xf4c22c8455089e 0x194c137826905f6) (w 0x268451086d91456 0x1a3456b46d999e2 0x268408a8d2c98af 0x113c22a84591a42)))) (q (q (q (w 0x352e2108c6499e3 0x24426e7cddf0671 0x33c45174dd7822a 0xcac15e8a3299e3) (w 0x27f26efc30519ca 0xda456a8ca31cfa 0x377c11280371842 0x1bec38487731262)) (q (w 0x9bc134830518f6 0x1b64326861b07a6 0x34b45178cf11342 0x268422c8455089e) (w 0x347c4dc43d3945e 0x3bc73a43d387a6 0xf4e1e98a2e8db3 0x1a043b58ad51d49))) (q (q (w 0x3086519867b04de 0x38da63dc7351d49 0x21bc39f85ef0e32 0x2a7444c889f1616) (w 0x1e1416d84c7037a 0x19ec34082c907c2 0x116422a82f31a32 0x28ac56f86b3089e)) (q (w 0x3aba44fc3d305ea 0x31ec6104cf18e32 0x4e244fca33113e 0x1ac4fe8c2181de) (w 0x29b263dcea715a2 0x33c439f88b11136 0x11541798d190592 0x2b7c359844f08b2))))) (q (q (q (q (w 0x29b61e982f51456 0x1c844fe8e351371 0x2264585873f0e3e 0x1e1416d84c7153a) (w 0x2b7c44f891114da 0x11541798d190592 0x28ac359844f08b2 0x28bc51983d305ea)) (q (w 0x13ac39e8716913f 0x29b6182867f0d02 0x370444c4adf8e76 0x28bc38d84c5153a) (w 0x11541798d190592 0x227c359844f08b2 0xf4e1e982f51456 0x106a44cc1e90c29))) (q (q (w 0x2b54751489f806a 0x4ba54eca3304de 0x169456a4d1980ee 0x167c3b845a586d2) (w 0x28cc54e87850e6a 0x19ec22c844f0d02 0x347e07f8a2e88b3 0x282a696c30516f5)) (q (w 0x2ae43174dc18b66 0x19ec139826f1442 0x13ac7404ddf8cfe 0x1ccc2758c5a9c6f) (w 0xcfc4dc4e4b8b16 0x26e438e8dde9d03 0x38aa750c33f0e7e 0x1acc31b8ea38dda)))) (q (q (q (w 0x23b417b8a2b0c9e 0x91a755ca6f161e 0x3c410089fd09c2 0x2e7c38e86490192) (w 0x26e44888ddf0652 0xf4c4e7833f0696 0x1cf4505870b0df6 0x434488424786d2)) (q (w 0xf440d481bb12a2 0x273c1648eab048e 0x282c45a881907a6 0xd2c48842478e7a) (w 0x2544755c10d0e17 0xf4c4e78247075e 0x26e43248dde848f 0xf4c4e7833f1d42))) (q (q (w 0x32e665c85189d5b 0x91c4544eaf8402 0x273a123c6fb1d5a 0xf12756c3d3067e) (w 0x273c139826f1d56 0xc1419c4eab87a6 0x3ab44dc82471d56 0x288439c8dde848f)) (q (w 0x9fc14286229bbf 0x3ab61568ad69d57 0x5f60be802d02f5 0x28ba3fac6470fe9) (w 0x3a41d24247848e 0x9cc13483270656 0x3ac61d7895084d3 0x273a714c0511c51))))))))) (q (q (q (q (q (q (q (q (w 0x91e12383d31a3e 0x1d5a3ecc4270fb1 0x9a268fc7450aba 0x26e448883050e72) (w 0x9a64e7833f0696 0x1c7c4dc8a6d13f9 0x375a536c7190e42 0x375e1e989cf0696)) (q (w 0x38b4759cad113f9 0x94c4dc8911060a 0x191407f833f0696 0xf4c4e78a2f048e) (w 0x94e0918236848f 0x1f665298b0f0fb1 0x3fc38c82511d41 0x91c1e989cf0e7e))) (q (q (w 0x944126862e9d43 0x19fe123867f0cf6 0x22b4510873701fe 0x22a458782470456) (w 0x19541e989cf1d42 0x174c7588a429d6b 0x392c2988a330b52 0x46c119880f085e)) (q (w 0xf4c4e784550e7a 0x91c299825309d6 0x3a844548a6f04de 0x94e75a8a0b0caa) (w 0x2daa758c7370cfd 0x1e2c2aa87750e66 0x70436d8d7f0bda 0xbdc47684db0986)))) (q (q (q (w 0x288416986b31456 0x19f434082511d62 0xb2433d8455089e 0x22d440c82470456) (w 0x22cc43788a9161e 0x3a845368253142e 0x282c32a83d3139e 0xf4c4e780ff1d6a)) (q (w 0x944126863084a7 0x113c002841b01fe 0x91c1e989cf0cf6 0x1cc4134425184a6) (w 0x94411b824d0cfe 0xf4c123826f1442 0x22b46eb8a0a846f 0x2c3c123822b046e))) (q (q (w 0x3a0211bcea11152 0x195c32489a11bbe 0xf4c4e782370c8a 0x91e32c8e14846f) (w 0x237211bc237145d 0x94e2038251884e 0x3552134c6b30621 0x80412b43118b66)) (q (w 0x393c00187ce87a7 0xf4e1e986228cff 0x24c246ec5590a59 0xea474c4a6d8722) (w 0x35562138c6496d7 0x6640d98a6d07dd 0x69c6ee4a6d846e 0x15b44984dd78b76))))) (q (q (q (q (w 0x1d0c6c987789d03 0xd6456b4d938d66 0x3ac62608dd69d43 0x1a1e344868715ad) (w 0x3ad63ab8b93171d 0x38aa5a3cb47184d 0x2d1c46686f30492 0x2d1e21386b3184e)) (q (w 0x28ba44ec4011139 0xe441f74eb7868a 0x35fc2b6893103ba 0x113c50b84db14da) (w 0x12bc678823708aa 0x26e2227ca9d145e 0x1b74322844f1d6e 0x8dc33d867d0dc2))) (q (q (w 0x3462227ca2b139e 0x101c51084558cda 0x109c5058adf13fa 0x22cc5c58443088a) (w 0x1b743228cf10e7e 0x23b402d8a2f095e 0x19ec33e86e109ae 0x343a476ca2b046e)) (q (w 0xcc1104a6d8752 0x113c4768ea48443 0x113e5178911139e 0x27f4476c5651589) (w 0x3a945178ddf15be 0x33c65178e791416 0x33c44d0834d145d 0x1e1c50b87831466)))) (q (q (q (w 0x282a4d0ca2b139e 0x33c65178e7915be 0x343e3128d750c41 0xda41c88e811925) (w 0x33c44fe4d75945e 0x288475b89b911da 0x285c3c18a330cda 0x26846cb8a2f0f0e)) (q (w 0x113c5178a2b139e 0x1e5c445444f9222 0x132641f84c89117 0x2444517834b089d) (w 0x20fe1d58d16889f 0x273c49883991bfd 0x19ec34081bf0366 0x28bc6cb89109343))) (q (q (w 0x1d1c1b6875899e3 0x1c2e3858a2e9b2f 0x273c3c28a9d1d49 0x285c4888a2f0e16) (w 0x1944227470b9466 0x113c38d8a889bbf 0x1c2c3a18a2f1bbe 0x185c2038d388e17)) (q (w 0x26864d089fc9513 0x34e6366827d0d91 0x1c742aa81991af5 0x2b5455c877107ca) (w 0x273c4dc873519ca 0x1a046ef834b068a 0x8dc33d827304de 0x2444517870b19e2)))))) (q (q (q (q (q (w 0x26826ffc3a91466 0x21bc52585e90a06 0x22a44598aa514de 0x155438e873f1156) (w 0x2b543b88ab90192 0x26e439a8ce519aa 0x377c1a58345139e 0x9bc3408a331bfe)) (q (w 0x1c2c678867b04e6 0x2f42139c911145e 0x27f469889310ada 0x1cfc459886f181e) (w 0x359a340ca2f0e36 0x25444fe81a70aca 0x1a04505812115be 0xd2c1a289cf1372))) (q (q (w 0x28bc38582731bbe 0x48c06142739222 0x1a0639e8735060a 0x285a385c5630bdd) (w 0x2b543c286811b82 0xd144e789b9153a 0x2444517826f0696 0x1b22340ca3304e6)) (q (w 0x296c345875708c2 0x2686458889b1156 0x9bc1c885a51261 0x9be51786810e36) (w 0x24c40f08b6b07c9 0x288434287570ae6 0x27f413780c30e72 0xc1456f873d0246)))) (q (q (q (w 0x28bc227871b046e 0x1f8a061c6810e86 0xfb21d5c3ad0756 0x39440745a5877a) (w 0x27f451089c31c7a 0xf941b4826f0126 0x22ac08e81d514b6 0x8dc2e3873f12a2)) (q (w 0x377c227871b19e2 0x1d0c1a289b9060a 0x28bc488834b139e 0x30a137c68104e6) (w 0x22ac4548a5b14de 0x26e4340871b0e7e 0xd2c4e78ddf068a 0x9ba061ca2f1222))) (q (q (w 0x30c50585c71d36 0x28bc488834b139e 0x34944a840c384e6 0x285c3c485bb1aea) (w 0x273c4dc8ddf0186 0x1a043a9834b068a 0x244422786c504e6 0x28ba061ca2f046e)) (q (w 0x30a137c0c3057a 0x164c6fd4273822a 0x3d45f242bd8f0a 0x3a9c4e189fc889f) (w 0xc140618a2f15a2 0x3aca407cd190d03 0x244651780c30a72 0x31ea4a8c37d1945))))) (q (q (q (q (w 0x273c0f38d191222 0x28bc40789b9067e 0x9cc505480f8186 0x203e4078a1684e7) (w 0x28ba488c4d70dc1 0x1162407c80f0caa 0x1cd41c98e350ee6 0x116618280c30ea6)) (q (w 0x8dc3af8d751839 0x18fa505c80f145e 0x1acc6138a178dda 0x2a761d48b269443) (w 0x28ca4fecbcf13f9 0x27f255cc6e10f06 0x22cc39d893110de 0x1cfc577819903b2))) (q (q (w 0x1c6c1378d751416 0x28bc06184591466 0x3fa137c80f0b66 0x28bc13789cf0d02) (w 0x309c3598ea284df 0x22a45378b0f0b66 0x26e440787210e7e 0x28ca22cca2f04de)) (q (w 0x8dc1f687831cf2 0x26e419f89cf101e 0x11645158a2f04de 0x12bc59a8ab88d03) (w 0x6640ec85ed1262 0x19f422c8a2b0d02 0x16cc06182370cf6 0x22ac52d833f139e)))) (q (q (q (w 0x1c8439f88b310de 0x28bc407826f1372 0x22a45298a6f153a 0x9bc4dc87210e7e) (w 0x30e40785b3145e 0x8de15382ad0c7d 0x2a82061c0c304e5 0x1954061426f880e)) (q (w 0x10a43cc40c3945e 0x103467a84fe84e7 0x10a62488aae881b 0x15e222cc5c30a42) (w 0x39322bcc7e710c2 0xcc07e467b8726 0x4ba33eccd519ca 0x1d043bb4681869a))) (q (q (w 0x1d1c3ac47e78ee2 0x203e3598e868e8f 0xfaa430c6c91451 0x335451349318592) (w 0x3a41c88bde9373 0xe4c3c283ee939f 0x27546c2892293fb 0x273e0ec89ce9417)) (q (w 0x344a505ca0b1201 0x28ae3b78ced0d06 0x28be0e781e511b1 0x27f2519c73915dd) (w 0x1d2c6414a9d83ce 0x2ae61a189b29543 0x23fa505ca0b1351 0xd643bd4ad199aa))))))) (q (q (q (q (q (q (w 0x15744184adf8e96 0x1e0c4e44b6b8ade 0x7ec19c4bd18f02 0x33944d94be583fa) (w 0x2162607ca1d1392 0x1c343164c7b8222 0x9d606182749907 0xefa45bc0c3116d)) (q (w 0x30c35743bf8186 0xe36061838c8d5f 0x2d5a1cdc0c30735 0x30c5fb4b578186) (w 0xe16061838497ef 0x1f02634c0c318d1 0x30c42647c18186 0x323e0618c8e909b))) (q (q (w 0x1ec211dc0c30475 0x30c5ad47b18186 0x30360618c0c96b7 0x2f62005c0c30015) (w 0x30c5324bd98186 0x2bae0618aea94cb 0x4260bc0c3182d 0x30c00a40118186)) (q (w 0x33b60618d42802b 0x3532678c0c319fd 0x30c6cf4cf58186 0x2df60618b7c99ff) (w 0x2ea25f3c0c317cd 0x30c4ad4ba98186 0x34960618dec92b7 0x2b026a1c0c31cb5)))) (q (q (q (w 0x30c7474ac18186 0x24e606189389a9b 0x25d2320c0c30c81 0x2fdc19240c38186) (w 0x242c0ea88f692eb 0x1e1c3e04a939526 0x35d6005888c9acf 0x1dca6cfc10d1231)) (q (w 0x28cc5094dc18e72 0x2fbc5d687609467 0x201e3cb88068ec3 0xe4c39a8d4f17b1) (w 0x2fbe17a85a4975b 0x1cfc4558a5b0ec1 0x1f1411d47618d0a 0x39b211dc78705ea))) (q (q (w 0x8bc5fb47c5951a 0x35d60088d74951b 0x19b412b4ddf802a 0x84434e86309bdb) (w 0x34dc5fb4dff8cda 0x1ac12e4d37842a 0x2b041f24e4d8836 0xe1c5604e5b877e)) (q (w 0x25643a781f69d03 0xb744508ac115d6 0x1cd41c989fd1586 0xfa41db8ac083ef) (w 0x2b045b648a187de 0x27f645083870f62 0x2db633686990c61 0x23fa312c6170c49))))) (q (q (q (q (w 0x3a3e5c888f501b2 0x9d274dc6850c4d 0x2162175c2e105d6 0x8545cf4ea5823a) (w 0xf0413a4ea78e72 0x185c72743c18786 0x7841cc88a09d67 0x169674085a49d6f)) (q (w 0x284a659c7031965 0x2192740c9b31c7a 0x3ae647a80e101e6 0x95275dc7451059) (w 0xedc13a4ebd808e 0x240456889169d7f 0x396e0a48e5a9d83 0x5ea761c11d1079))) (q (q (w 0xf941748ec59cb6 0x294c2708e6c9d8f 0x3b2638f873f1152 0xf9423f82f30111) (w 0x396c1df8ec502ee 0x7de3c281f69cb7 0x2632762c0bf0cf9 0x20f2765c1f919ca)) (q (w 0x3b364ee811d022e 0x22a4767ca531cd9 0x7542d288a09da3 0x32345724ed38f0a) (w 0x3ada646c7350726 0xb8412a4eb78f0a 0xfbc17483be9dab 0xeec75f425f84be)))) (q (q (q (w 0x1cd46a781f69d7f 0x8c403282549daf 0x96c33682289db3 0x102457c4edb84aa) (w 0xf0437d8d7295f3 0x290451f832b0736 0x1e6276ec3050426 0x219276fc0cb01aa)) (q (w 0x1de2770c11d022e 0x4344a64ee38d72 0x2d6c15a82549dcb 0x3ba61a588fe9dcf) (w 0x3bae48b8ed31201 0x2df2776c3451215 0x1e1c5904b7d8f0e 0x4344a54b21877a))) (q (q (w 0x3bc61a288649ddf 0x3baa779c6b90d95 0x1f542904eeb91f6 0x1cc464147d5884e) (w 0x320e40a866d0d32 0x23d277ac3451201 0x3ade48b88fb1d6e 0xbd477bc78307cd)) (q (w 0x36663d88d989df3 0xfaa77dc461087d 0xd144874efd99ea 0x31a416e83849dff) (w 0x3c060ec88a19142 0x2bca781c10d12a9 0x3b74782c11d022e 0x24d406989149dbb)))))) (q (q (q (q (q (w 0x3c265da86cc9e0f 0x32457e8e6f1471 0x3b744aa4f0b9d92 0x3c32787c9891e1b) (w 0x3b2406489891e16 0x2d146698a389e17 0x3c36086891d12aa 0x3c1a788cec909c2)) (q (w 0x3b242708f0b1e1a 0x3c1a785cec9137a 0x3244aa8edd021a 0x5340924edd8b8e) (w 0xce4117823304ea 0x21544688a430752 0x83448e8f05148a 0xc944288a410dfa))) (q (q (w 0xc1428e839115de 0x2fc20a6ccd51472 0x359c51a8b8f1726 0x28e471e8a2503ce) (w 0x6844aa4f1399aa 0x3c4c50d810d1b66 0x53449a8f070ae6 0x274c66a8a390e86)) (q (w 0x262476e80c909c2 0x3b761428806829b 0x5344de4f13855a 0x3c567388bf6829b) (w 0x5367648f0b0299 0x2bf451c8cd31e1d 0x2552785cec909c2 0x3c5e2e38f0f9e0a)))) (q (q (q (w 0x125c2a384670af1 0x63c0c685050efa 0x69419a8aa511a2 0x213c42a8cd3075e) (w 0x2ac522895510ae 0x3c5c4f684e11e0a 0x151e0af8ec90bba 0x2a94095843b0a09)) (q (w 0x215c4278d9b0f6e 0x13847828a4512aa 0x151c50d81bf0b66 0x3c2c07480f3122a) (w 0x357a21dcec9029a 0x151e2708d8d0ace 0xc9451c83691835 0x15e6782821313ba))) (q (q (w 0x1df424b86ed1301 0xf440c78c011542 0x206419a8a4f11a2 0x21541b48201053a) (w 0x2d6c2af8857109e 0x2ac52283290656 0xebc5d78a831472 0x6c42bc89550b8e)) (q (w 0x38f45128f11122a 0x26244f6830509c2 0x3b9a2bccec9126a 0xde460c48198642) (w 0x37dc47849818e86 0xbac5d7c2df146a 0xe2c1178e5d0592 0xc147828bb916b6))))) (q (q (q (q (w 0x2a0c78889151312 0x3b2427089811472 0xd724c0cec9126a 0x7c09e8497007a) (w 0x6340c785050efa 0xcd455288d10256 0x215c42788550f6e 0x2ac52285710abe)) (q (w 0x26044aa85c7075e 0x15e478889150362 0x534270843b126a 0x49201ecec913da) (w 0x44407e443b9d7a 0x141224bc0bf000a 0x15e64278aa5080e 0x3c144aa85c7148a))) (q (q (w 0x3a9c5128a4109c2 0x3b244e98ec90722 0xd9a4c0c03d029a 0x8cc13a8af3018a) (w 0x84c75f8339045e 0xc9442886fd041a 0x2c044618d2915de 0x335451c857313de)) (q (w 0x289260cc989060a 0x8ec7538a3517e2 0x230c50d8a8f1a52 0x27bc0558b010b66) (w 0x60451c87430ae6 0x2bcc0768c3b0cfa 0x147427b80bf092e 0x274c49a8c191312)))) (q (q (q (w 0x3c5211dc4e11d92 0x260411d4c19860a 0x2aa01ec14d007a 0x2c6a0a6c5b30aca) (w 0x17dc063423b996e 0xf9c5d186dc8bef 0x3b2401e89bc9303 0x19b41648bae807b)) (q (w 0x245407e8c671cba 0x8bc71e8f0d017e 0x26247538b5b073e 0x289410a8ce513a6) (w 0x6e46d94ba39472 0x1ca45d14baf8ace 0x13dc2708ec90e4a 0x306e10888769747))) (q (q (w 0x3b2401e8ba31379 0x2e8e53b8092807b 0x319e082810b15e5 0xe445208ae11cb5) (w 0x133426988da95c3 0x16d40d68db2996f 0xb84118825a9abf 0x396e36086e09bef)) (q (w 0x3af65ad876705c2 0x2e3a773c06515e5 0x20523e2c4e10f8a 0x1acc6364f0b8f02) (w 0x1a64336862e98db 0x32061cf8c809e1b 0x9d2788c6a704e9 0x79c0fb487790ee)))))))) (q (q (q (q (q (q (q (w 0x321c66f887683ef 0x96412e82b316b6 0x321e0ee83e490ef 0xc925d5cbab17e1) (w 0xc4278ac0e90736 0x387c3054f178372 0x112422684770c2a 0x2e3a70fc9250ed2)) (q (w 0x2a9e2b38d8d154e 0x21de10a8b0910ed 0x1b2a584ccbb1de5 0xd44174d8d84f2) (w 0x9d2417c6330c5e 0xca41928307041a 0x3c660d38db29de7 0x5262bc68b18ad))) (q (q (w 0x13fa78dc5810b22 0x16d478c4af795ee 0x3a263768e889e33 0x3c7649083991351) (w 0x3af278fc1e11141 0x3b2c4b14ebd8996 0x3c8e17a8a349e43 0x3c34035806507fd)) (q (w 0x8544b4866d10ee 0x37d466f882e9e4b 0x2bde2038af6905f 0x337e2c08f1b1ae9) (w 0x35d62bf858f1bbd 0x40c4278aa51b49 0x101c39684e11cda 0xcf448a4da58c2e)))) (q (q (q (w 0x188476788749e4f 0x13842038da50dda 0x37426d2c6850e5a 0xf26e8c5c3085a) (w 0x336c7934ecf867a 0x3ca67648a39007a 0x16cc59b8b6f1489 0x16d47024b6f8aca)) (q (w 0x3cae100828a9c0b 0x151a6bccd791475 0x10fa2a3c72d01b2 0x14c3ea4a5594aa) (w 0x3a9608b8ea48fab 0x25542e383011489 0x1e1c51a8743021a 0xc067648a1b13a6))) (q (q (w 0x656763819502f5 0xc026d2cda50079 0xf8412a43019e52 0x2cbc2aa822b032a) (w 0x289410b84e118ba 0x24d44c4872d1b4a 0x3c1401e8743180a 0xb2436643e19d92)) (q (w 0x22543068e5d095e 0xf8c2d485550456 0x2d1c2138c5d165e 0x2eea597c4e10d66) (w 0x1314359842707c6 0xf84029806911e2 0x28d43968f05165e 0x301449a81e10f0e))))) (q (q (q (q (w 0x35c764803d0e86 0x13dc28e853d122a 0x2b5a1f0cec9007a 0x2a841d98b2f8d6e) (w 0x23445f987d70eee 0x21542b7855d14b6 0x171c52280ab109e 0x2eee3a180d70e5a)) (q (w 0x28d45dd83e112a9 0x27b44e989150f0e 0xc04794803d1d92 0x15bc2ae8ad68603) (w 0xc047648a1a87c3 0x30c61be8c308603 0xc0676483011471 0x290c60ec3691839))) (q (q (w 0x215452d88d10eb6 0x291417a8199109e 0x1d0c2d987891b66 0x274c2ee872d09c2) (w 0x3ca401e8a390aca 0x1a4a180c3011d92 0x1b1c581488b9116 0x159427087431236)) (q (w 0x2a9453788690bca 0x159427085031082 0x28ec37688028d8f 0x16cc401cb47084e) (w 0x35c0a64b038d66 0x16cc363414d8e5a 0x6f426385ee8d8f 0x159c0d98b8098bb)))) (q (q (q (w 0x30d46144b8196ee 0x3b2466d8a38986b 0x3b3c764891513a6 0x24d266dcec913a6) (w 0x26242708b7d1056 0x3b245f789550b8e 0x301478089349057 0x301648a89890e86)) (q (w 0x23c45bb84c31569 0x6640ec81e3126a 0xf47648c04956b 0x336c7648a390602) (w 0x36962688614980b 0x20aa5f7c1d517dd 0x2ac2b9893503c2 0x3b245f789550b8e))) (q (q (w 0x36ea415c0d70e5a 0x246c3ab85e50d62 0x2c0446187430b66 0x21045378aa510d2) (w 0x159427080d70a06 0x1cb417a882b1436 0x28e41808ec9007a 0x20ae6028cdb1d92)) (q (w 0x30c449a89891141 0x75401e8ec909c2 0x301466d8a390602 0x27b45dd43019d92) (w 0xc044aa8a39146a 0x20ac01e8c051d92 0xc043638a1a8603 0x301406b882b146a)))))) (q (q (q (q (q (w 0x3b2451c803d0e5a 0x1b1e3598e408603 0x95a415c20315ad 0x1b0a450c1f903f6) (w 0xd545c6491b8996 0x1b1c6158b1a86ab 0x4344aa85c7075e 0x1e143c089d3146a)) (q (w 0x1b1e76483011436 0xf427086171af1 0x4344aa85b5080e 0x3b2448a8ec90d8e) (w 0x213c6d189348d8f 0x13846338a451962 0x171c1d7823a9603 0x274c51a810d12aa))) (q (q (w 0x8ee76487850f02 0x2e36764810d1229 0x158c468852d0fcd 0x28ec55588550aaa) (w 0xdac6178699084e 0xebc3c6836906e2 0x27b41e381ad011a 0x286c27085b30e62)) (q (w 0x274c0ec82048fcf 0x255472289350fce 0x286c27085b3171a 0x3b2448a823b0a76) (w 0x1102102c4f70a3a 0x814512401d803a 0xf476483010d8e 0x12341578cf2840b)))) (q (q (q (w 0xcd4468818f0efa 0x2914230885710aa 0x16cc2708d9b1abe 0x8ee1d781ad185e) (w 0x274c3c285b31435 0x3b24180833d055f 0x274a246c03d040a 0x286c3c286c7867a)) (q (w 0xf41028ec90602 0x1cb42708578971b 0xbcc3c84579948a 0x69c47889551777) (w 0x219c5bc8199037a 0xe6451a8a4514a6 0x24d419e89d30f06 0x2e345c0c4e11702))) (q (q (w 0xc0401e8205091a 0x171c78142059d92 0xf418c8102891b 0xf439682528207) (w 0x163c46d41038206 0xdc411d42538afe 0x70c4aa823b811a 0x70e2a3893513da)) (q (w 0xc660e685a504bd 0x151e764848d1229 0x1cc4785870d1e19 0x28d41d78a7a8b4b) (w 0x24d42c984270b4a 0x29ee7648a1b01b2 0x15542d28dc91469 0x291442a88d10156))))) (q (q (q (q (w 0x215444388d114f6 0x255410b8a4510a6 0x286c396810d123a 0xf42a38ec9122a) (w 0x3b241808103144a 0xe6416e8aea8a8f 0x79c4fe4a7b9662 0xc0450d854713a6)) (q (w 0x3b2448a82051312 0x1f925c6c5b30a8f 0x229413a84b7053a 0x1d043a78a350d4e) (w 0x27b43b68acb0ede 0x36dc5f7c7311312 0x30bc1b4837106d6 0x25540d6808d075e))) (q (q (w 0xc0401e84e1021a 0x151c0818a25040a 0x2e367648915171a 0x131c51a82f50f55) (w 0x21a42f384af102e 0x25544788aa50b6a 0x7340f18b770ace 0x3c044fe89350332)) (q (w 0x2e344e9898909c2 0x24540818a250a8e 0x8147648301007a 0x151e01e833d0207) (w 0x291442b87b71325 0x23c401e87ab81ae 0x8144fe819912b6 0x3b4c4aa85c70206)))) (q (q (q (w 0xc042a389d31312 0x205e7648a1b1d92 0x1a84522cebf07cd 0x28d43b78b7785ea) (w 0x23c405583550aaa 0x27f40cc839903ba 0x2aa1aac5b31312 0x16cc1aa89350ace)) (q (w 0x205c1aac0d70e5a 0x814081854713a6 0x40e180803d1d92 0x200a102c10d12a5) (w 0x2ed42f643018d66 0x3c344c248038d92 0xad4575481783f2 0x2e362e38eee95d7))) (q (q (w 0x305a5dac0771365 0x74453283ed070e 0xfcc57c4c05877a 0xce43d18dce87e7) (w 0xbf46558b128f47 0xf9c35083be95f3 0x159c49a4b138ed6 0x2ad655a81d91863)) (q (w 0x1dec35c86b71d11 0x2692655caa10efa 0x346450d4cb193fa 0x289432e8a3499b7) (w 0x357e16e83e699e7 0x35e64cd86611425 0x381a6cdc343025d 0x19844c74da38e62))))))) (q (q (q (w 0x199c4894db7936a 0x199c4c748fd91fa 0x32466a4dbb9376 0x2c3c5378a209c0f) (w 0x59c03d8ce69443 0x39164c48c8e99cf 0x79c50d85b31569 0x22e466d4ab589c2)) (q (w 0xfa472283a9146a 0x22e611c84e1156a 0x40c1f786511e45 0x28b455a88b9134a) (w 0x155470a48b9922a 0x8e430d8407180e 0x86c75f4e158cb2 0x33d438883e7064e))) (q (q (w 0x39164c4898b09ea 0x391451a8b0319b5 0x289432c823909c2 0x3c9451a4e159c2a) (w 0xf43258651144a 0x2b644de8e15134a 0x22e648a8a2d1172 0x8e42138beb19b5)) (q (w 0xb0c58c4ad9937a 0x19441f68a25146a 0x40c56086450c96 0x26f455a8ad9134a) (w 0xe641c987b1126a 0x245451688b9070e 0x8b99312 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1823994134176776196),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,12101532525202183069701),(18,792726454290980997),(30,6235476935654773530676),(32,19948973304261589441044484),(38,113260906135695),(39,8265100717857529208985),(40,9076798002144061571207),(57,92369178460297),(58,954862087519273109),(59,1843241),(70,436884902009806879),(72,47522051017481406482645614444041871364),(73,14020088513050473963580),(76,4219216619733235869011128433573952),(85,4280068014048962846740),(86,37782141889192951520952351),(93,508962289538809894),(94,15237379929192672763923),(97,3914965619491405717356738423931013),(99,1720443782971269151),(102,1026939476591943827),(109,73752444949314401467441285),(127,11275280449),(129,761166618121920597),(151,1376296),(152,604181237950603200797040853126),(161,32038674249289998237229062),(162,13577312605488242499632),(166,4612122915425703338009),(167,9224371956933029240979),(169,75564874335441879278280851),(173,9335065929974743187604),(177,11274821685),(180,837758051981418645),(190,8117414157133615939717),(194,37783101322570959992258577),(196,5760439563852157033776580529463316),(202,4462608014484280901110102620348564),(225,3265846792111625999699126570721333),(247,32038858743756181790359570),(248,287231409033704604446746714132),(249,206716307046453),(250,1098994319703179412),(251,76472859994752709825937561),(258,131951663906846),(259,10773132750418941878276),(260,10773348923201055662084),(261,4612077878328240087065),(272,810742502202318997),(273,1026919682631073957),(274,1026915284316102788),(275,1026919682362613892),(276,1026919682631049348),(278,1324083581899038726),(282,1531279404817883156),(283,1612345847780466735),(285,262472607989742584118135660575),(286,886464203882918355147369553957),(289,135252682358919),(290,10268639318),(291,3726656681889508130857),(292,3449191),(296,522465391235596308),(297,1139534415615606904),(303,633883637721648075729028767897),(304,1769972931565568044),(308,563012082338553941),(311,107598678058756989453492260),(313,123625283020400502434316292),(314,102266259734690),(325,13134604260167631282212),(326,9445800424966601416864),(332,8744747577974843482260),(337,10551960975468025610271),(343,9482765930569507987520),(344,124825649438156246720233486),(348,1080947483116970008),(350,1139540463197888669),(361,1612349146718314534),(363,13577312605488242237457),(365,1008926177124515936),(373,1085469776657326242),(384,508963938806456402),(385,2150175605558518084890695901233196),(392,62128917241888),(393,1032478869281591418403330236437),(396,77380587377125211902304409),(399,135255970693295),(401,12101555061892823228486),(402,103366241058964),(407,77380587377131808972079252),(410,3547423),(411,846776246755074181),(424,37783211921961261162004511),(426,42540427792642968513230063465847496729),(430,262470492037476332790507159556),(431,130870721258093759498174490),(450,869298643609600157),(454,1139514621251829917),(461,851279847053607069),(464,194071990353982),(465,864795044384989340),(469,1819512527936544812),(479,869299742987010207),(480,105014904504479),(485,4612122915425703477313),(489,59155351767262780600931854200850915426),(496,2535563671855448907461402672087084),(497,1860047126223577158),(504,548888),(505,32039855016569794759639046),(508,887298196832829572),(509,896305396087570564),(510,950348591616016516),(511,124804368744580),(517,9335047910074916995096),(518,7221379653189394876021174654615629),(520,11953940565911115702276),(524,125358554316997),(525,116561924366468),(526,125358017388676),(527,125358554259588),(532,1720443783441145927),(535,13826056326),(536,83570937307177),(538,7969808679346279424133),(541,529891535785952985963042111634),(547,15053020595190753755202),(549,923326993851793540),(551,8449599696438547423365),(552,932334193106534532),(554,132506789388513),(555,986377388634980484),(556,14094852772111974023247),(557,119860593524899),(565,703177750449056501326776868884),(567,12987070831177568362525),(568,15385147562957692182545),(573,1153060606586691772),(576,594282856124500891624589729940),(579,1612345847780614223),(582,84120693366871),(585,8377581055865370199753447348756550),(587,116558702747783),(588,129661352860747545828704270),(593,66497856833789775383339156),(598,37783101322570959992520752),(601,1098977826827509908),(603,123314603042287727034376258),(607,64079746868077093224218708),(612,2271892347914856037619194541916176),(628,22951944211),(633,187475122135144),(634,9445872513900143747260),(640,1531274456545656852),(643,12876304794493026664514),(644,98966314582046),(646,1873515038850056200),(649,990910679573102740),(653,77380587570808037050065044),(660,108211478923908868393852998),(662,4095582550115855319084),(663,1098981675319214200),(675,6235476935654773530689),(676,126941712488478997090025498),(683,123314344747336099095494722),(700,3726665689088762748948),(720,1135030266232471708),(722,76473450452716847795347620),(723,959370086871089300),(732,12986944721041146249247),(757,1134991227730559100),(760,12080840745),(763,4612077876679644028959),(764,76473782561664169179316385),(770,4464580494630958309396),(780,9224480056518830080178),(786,13134604255219358924836),(792,1062977070777794724),(795,210014909112382),(800,77379554359460933263442077),(817,4464634545524141588497),(827,13134604256868827963460),(828,25636462686),(829,1139514621720789020),(830,76472380379406792505098386),(831,7261360159256734792858595942776836),(832,11275280409),(835,2292182188181463838263381710028846),(841,13429734148748914294828),(842,77378373754336014173970577),(843,13429788191944442740780),(853,1080994217999302828),(854,1135039063399170220),(855,633901471333153050184327233708),(865,16040706222),(867,105561169764377),(876,8301994206003068993669),(892,15790962430028167135282),(895,9445872506202622533789),(899,810734800721338420),(901,12986944723789992796192),(919,122106083114104110040383540),(931,14020088509751603200059),(936,138555311210682),(942,1711436585126035516),(943,563016480854884414),(944,3671482606295977316798508206694492),(951,1153060608667254972),(953,9002880402216092672153),(967,1751936540138848260),(968,869298093987987615),(969,1787965337157812228),(970,11400650838089163833364),(971,1751958533056086060),(972,1842008532686258180),(973,7221379653189542463486212480466964),(974,15385147574504980783196),(975,35062427851553545898213396),(976,954849988797194324),(977,77380329122719726585659560),(978,3547445),(979,1711436585663037532),(980,10200981545),(981,28412966877247718599893009),(984,1139516821281816738),(986,3514649),(987,3547417),(988,1134986279256858705),(989,3416349),(990,9335065929974743072916),(991,3547421),(992,9445818439364506828960),(993,131951059804241),(994,55531511930965),(996,3252517),(998,3252519),(1000,3350823),(1001,9261364533069014925476),(1002,5054876302240549322820),(1003,1720443782971244575),(1004,1860043827017605158),(1005,114852565098911130903347229),(1006,14352044320389790793794),(1007,14499618272979467206722),(1008,5192923329947888899567644306800796),(1009,1819512527466643500),(1010,1842030525603495980),(1011,42706581381264388555865083195144183839),(1013,1044931881915957381),(1014,1153060608667254963),(1015,3350833),(1016,14942340130748496445506),(1018,563012082606784560),(1019,9445818460804647608401),(1020,62871263824369476659413128),(1022,3252537),(1024,3350841),(1025,279807698323500492044639010848),(1026,124826092304153396034289690),(1027,262462633392378466706752110620),(1029,3350845),(1031,61147003104702867600267799411873644610),(1033,193520556302353),(1034,9445872513900143747292),(1035,76473561133181836385869936),(1036,5131922579947303091869184766943368),(1037,12080971928),(1039,3252549),(1040,2990405),(1043,9445602264932722991264),(1044,125355601207437),(1045,17614319690372888063741565640496234533),(1046,126035018123768025208995866),(1047,604184865318366874889123864740),(1048,14610298737421724516418),(1049,9445746381771072995481),(1050,80273342496875),(1051,756685010740740136),(1052,1026900988382969956),(1053,954843394345042004),(1054,864771401797632064),(1055,210014103412795),(1057,1135011022027219100),(1058,12544348967910376710169),(1060,968391031027835033),(1062,105015844151461),(1064,135802303979668),(1066,3514711),(1068,1134987379439861884),(1069,1080944183911415920),(1070,963850593599782998),(1072,111230030337156604477898832),(1073,12950091770787864870978),(1074,684627416702812184),(1079,3514721),(1080,1008886589873487968),(1083,9335097462316812542088),(1084,3449189),(1085,3481957),(1088,8560320698775009263749),(1090,7969952822025031950489),(1091,3481959),(1093,277331515939669825596911108140),(1094,810728206269186100),(1095,1878069770868924493),(1097,657604719426961424),(1100,77379554481080115716956305),(1101,3481969),(1102,972894627433259077),(1103,116561924366485),(1104,127555161366691),(1105,9445872508950864920789),(1106,549492486222389279),(1107,66528238878807),(1110,196819360079910),(1111,846774596413595733),(1115,4422080338314117699579800034803847),(1116,77380587377098268833652760),(1118,16443228326),(1119,105563385004096),(1123,9298023808193663434908),(1124,73752887527039391577047177),(1133,119860593524856),(1134,309518561091926601535249137708),(1137,126034796825896133218549796),(1142,6678284371163511267413),(1143,2150173130585465956269840052797468),(1148,197370525392990),(1150,8855193843688987762712),(1153,815235655193903188),(1154,108312768225412),(1160,77380144857966263972266129),(1165,1085498916937015470),(1166,10268737656),(1167,102763306875732796166021140),(1170,633901773896676373164203933900),(1176,9445602264933595349041),(1180,58337607564905675761115289),(1186,1031423832416747653),(1192,4612231011162609066013),(1196,1031430430090764457),(1197,1139534413736198289),(1198,8117535783463230546077),(1200,12986944727638752878617),(1202,1585320401323090000),(1203,633901773527669425848832401556),(1204,1031423831812808851),(1205,125358553636981),(1206,9445602264932789985425),(1208,9445746396616225054880),(1210,7121258459652959781012),(1212,7969754636150751002757),(1214,1612355194434920486),(1216,7748514366741540756574026067214458),(1217,8120721461),(1219,9445872495206566863053),(1221,9445872508951535780027),(1225,1261025489527668753),(1226,14648255077280830210052),(1232,933444573054567718107344601165),(1238,131953475838004),(1244,8412584591855373484132),(1249,959366238378991749),(1255,68916889154720540321357977),(1259,9335137996365948010692),(1260,1098977826223325317),(1262,1139510222869659781),(1263,1026937271394050132),(1265,8855464092651978825812),(1266,810733703222796349),(1267,138553766912117),(1269,77380144799411771899838671),(1271,12544348966810663755796),(1273,7859263343234412232836),(1278,9445872482559229968544),(1285,7084108205846123741208),(1291,1612356293946572838),(1296,1860048775491076134),(1301,484604630923275869447128457227154668429380),(1303,1013398437112299536),(1305,8264988121267560022112),(1309,188022797295698),(1310,34155364430349063996833823),(1311,99517413433477),(1312,846776247090651269),(1313,210015110283326),(1314,9445602263833278513314),(1315,309520072655047512638869700640),(1316,940937193163764747767149928516),(1317,210013029818430),(1318,544758907138954726934582444164),(1319,3416421),(1320,2353039321721917269672125079879748),(1321,3383639),(1322,1544791852162007108),(1323,180875971715142),(1324,9003038032051945513128),(1325,3416445),(1326,3121505),(1327,309521886338974382107604516896),(1328,37783433323428041827393568),(1329,125356406153333),(1330,9445602263832338890897),(1331,544759509646406076895413289100),(1332,3209877601057645953032),(1333,9335178524913699397813),(1334,1004407728653672552),(1335,3383679),(1336,3137917),(1337,37783211921961260960677919),(1338,61149051897978828111922237476950573104),(1339,3121521),(1340,37783212016548400826384464),(1341,5192923329947298464122054833840281),(1342,13909394532861196697679),(1343,8744567407048492089396),(1344,8744711522236567945300),(1345,134702322122872),(1346,9445872512251077689564),(1347,1612349146718314566),(1348,563016481458921557),(1349,563012082606669862),(1350,7121294492298605027490),(1351,725145517147291678),(1352,53199193175658590463164552),(1353,869283245211238424),(1354,1031423832416821381),(1355,3579091736498750930976),(1356,4501501003276764282912),(1357,4058720597062372016160),(1358,9335065917328211706009),(1359,55531646148646),(1360,210013029621791),(1361,1616859343818047550),(1362,3416405),(1363,30528956005479588643217437),(1364,1008928926910234782),(1365,29319919527919614859722784),(1366,3137845),(1367,210015110414430),(1368,3449173),(1369,9445818439365111021737),(1371,8117540287063797440665),(1372,1008905280698449961),(1373,1026943868463816800),(1374,37783433377478384651042854),(1375,689132662241525788),(1376,869296994543542434),(1377,9445818439364976648352),(1378,6678284371163511226453),(1379,14130714927699797540944),(1380,689132664657707060),(1381,9445872508951536042172),(1382,139104663568468),(1383,139104663273524),(1384,9334921779597931872280),(1385,8855126288044705611828),(1386,869298644079460476),(1387,262470492037476332793191841836),(1389,1098981675319402643),(1390,1098995419684708499),(1391,210013029638203),(1392,477899565293223516106281689236),(1393,8117436686676624883865),(1394,9445872513898734166197),(1395,9003024538847128756372),(1396,1153060607123431581),(1397,633901773675207330947912835234),(1398,9335025395928627650708),(1399,134153036538004),(1400,563003283292282909),(1401,80273342496888),(1402,9445872508949925167261),(1403,287234733948715503540509515858),(1404,1720510308726587443),(1405,8855464059666629992472),(1406,139100368904340),(1407,15053034108739421585474),(1408,294032048206681036542771028242277249753141),(1409,508963939007782994),(1410,7822144650911939199040),(1411,7895931627206777421888),(1412,115465993126336620609208367),(1413,3449209),(1414,4612231011162743357471),(1415,3383655),(1416,210013029883966),(1417,42540427933790804815425656034757460127),(1418,9335052421375286984858),(1419,77380587521269540660576461),(1421,210014304976958),(1422,7748189990479801147633632612286495),(1423,8117526774614708363397),(1424,8892344059558377029791),(1425,77380587593332631719485609),(1426,37783433390990832196632636),(1427,1720563080452825150),(1428,7969862734086948462728),(1429,711649014467035166),(1430,118207768723486),(1431,2292187139941215088357867306467372),(1432,9445872482559699689625),(1433,4612231011163079073852),(1434,1711436584387518493),(1435,1711436585662906428),(1436,1711436585663037500),(1437,869298093920936096),(1438,7969714102104837128325),(1439,1540284404713799750),(1440,3579091739248268337184),(1441,3449175),(1442,1139510222869700741),(1443,549501283926261847),(1444,3449161),(1445,2892105),(1446,31435650392705809076453384),(1447,31435650401713008331194376),(1448,12987070831177568526368),(1449,262468981064678267941168398340),(1450,1135024764445753439),(1451,623995533130310267332200071364),(1452,7047219239443092963360),(1453,1139514621721690274),(1454,4612122919272450531357),(1455,13023964333070359429180),(1456,131955623321684),(1457,63145550647122476797166260155119534116),(1458,117658348167263),(1459,1535784652907249672),(1460,1139531116677685405),(1461,119688268305299409180672066),(1462,9335137994714465509540),(1463,4612208489316315996220),(1464,139100368904339),(1465,139100368904325),(1466,12544308442110800461844),(1467,633901773564603428798832386210),(1468,1585329197751713824),(1469,68916630846258663591714948),(1470,8892344059557907267741),(1471,1026926273861558336),(1472,42706581232680150921790768756312940569),(1473,1585329197751697440),(1474,309521886338924840862301519904),(1475,1544788004811014176),(1476,114852565098911132782436397),(1477,3514697),(1478,1008890435613745239),(1479,1531279404817883218),(1480,810733700538114069),(1481,3121493),(1482,508954589870039048),(1483,940937193163764738970586939412),(1484,1026919676791791668),(1485,114852565098911131373248581),(1486,1531305793096949828),(1487,134153036538020),(1488,3547433),(1489,13614260143428863828028),(1490,14020592917858611003484),(1491,1099004215777730733),(1492,77378373745324965554774164),(1493,63145550647122476797166260155119796292),(1494,77380587534764394274947232),(1495,29319919505400517211201565),(1496,1032498818955718821412696924228),(1497,15385147558010427047996),(1498,98962489376809),(1499,9003002017000365129797),(1500,1098981675319574661),(1501,7121289982101303845009),(1502,4612068869480053448724),(1503,3481929),(1504,31435023104301719850483720),(1505,66497856775238581375606917),(1506,1878051627853185044),(1507,6493974569610130817105),(1508,864776896871931929),(1509,1535745066797269000),(1510,869299192425062449),(1511,12986944728738130296861),(1512,1157564208629153856),(1513,287229897544375165541547147272),(1514,7121298999746992791697),(1515,1126004373065261210),(1516,633901773084789917900367741088),(1517,3579082729299630407712),(1518,5940392076472694267968),(1519,564567155771003225575670390932),(1520,27716730967),(1521,4464634540575400058962),(1522,16510337187),(1523,58337681405932862709162129),(1524,4868332964280174423327107244474504),(1526,188022327492639),(1527,23386847553297266497940222446833837899619116613663),(1528,114852565098911132782731356),(1529,114852565098911132782338093),(1530,12544240884268098887705),(1531,869298644079460514),(1532,623995531359238162279860240532),(1533,9003056068993060806820),(1534,9002984003701568995476),(1535,1080994217999302821),(1536,1720442133703827487),(1537,309521886338902317915691253780),(1538,9445872482558760181905),(1539,77380587534779238151790760),(1540,22951944223),(1541,9445872506202488479932),(1542,77378373754332164943773841),(1543,8264880003536931782708),(1544,954848893111279748),(1545,141303352131649),(1546,12101573076290661130248),(1547,869296994543485073),(1548,9076667382909178814626),(1549,9335097462319832473769),(1550,869291495843684413),(1551,37783211899442161231568916),(1552,7969952794534355206277),(1553,210013231210558),(1554,307042076661112988414421516332),(1555,210014909112414),(1556,210015110439006),(1557,3137895),(1558,4612122919274463871008),(1559,436899197338763296),(1560,702627519077785685),(1561,2150128559605231334346751075393563),(1562,196271215091806),(1563,1139516820744937641),(1564,1950076232515354632),(1565,117658348617861),(1566,14429388830),(1567,3121509),(1568,13171538285660035973180),(1569,105563384447006),(1570,9076811514592278274246),(1571,107606942200102011332231188),(1572,14429487224),(1573,1135039063399170237),(1574,12544308441011691626564),(1575,12544240880419607183380),(1576,197368176328774),(1577,1720437186371412047),(1578,1585320401255530525),(1579,2535581007852476998544656895000622),(1580,287231409033736142290602426388),(1581,9003002018649834406021),(1582,12987016787981905371153),(1583,9445872510600199241915),(1584,73752444805181622010978437),(1585,562997787881807901),(1586,196820165500998),(1587,87421443145848),(1588,9445602257235269124253),(1589,1657386792527921200),(1590,1612356294147899462),(1591,887303695062114436),(1592,77379554463065167451390111),(1593,981897982156210240),(1594,77380144799408473029337248),(1595,103912238424156),(1596,1612350795985731622),(1597,1134991228535865468),(1598,4501428940184362688543),(1599,210013365452862),(1600,1139510222534189209),(1601,77380587593330983257538729),(1602,15975173134796821102623),(1603,7121298999746992775313),(1604,118210385412126),(1605,8781442908838572581009),(1606,9445872497404247711892),(1607,9445818439364976591008),(1608,14130629332913497563162),(1609,563016480854868028),(1610,13134644792564009181252),(1611,9335065929974743187652),(1612,544999333566333015),(1613,544999333566275615),(1614,1711506404651393084),(1615,210564597842024),(1616,995364245246640188),(1617,4612231011162609123357),(1618,1711436585461653564),(1619,4464634536727109402656),(1620,14020088509750529450013),(1621,34897321281830441369981017766758135176786583257119),(1622,72846082459336082153635976),(1623,1711436585461653596),(1624,77380587377121363477069864),(1625,75566903486297736943493277),(1626,27649843301),(1627,1013429776952729720),(1628,484602636411945350640138360852266651238436),(1629,210014908588079),(1630,56494542842846765292210624021519187972),(1631,228706539700328),(1632,209465086214248),(1633,7969952809929397239961),(1634,103366240837765),(1635,103366240018453),(1636,4464634540575869681702),(1637,1932101420115869704),(1638,14020088513049668231213),(1639,180877783892072),(1640,13134604256868827963428),(1641,562997787680579615),(1642,139101174407316),(1643,13134604257418583777348),(1644,5645266702485080916033),(1646,119687567288490562035482690),(1647,68010231742057156204273716),(1648,12101573076290526912520),(1649,124806717800596),(1650,139101174407332),(1651,3166850113202627106908418604445470220431294481),(1652,73752924623199418436657316),(1653,12101532530699741241361),(1654,1026940575633998021),(1655,9445840957362442461344),(1656,7859128224801036189853),(1657,131956697137257),(1658,1085473625552068770),(1659,134702322122836),(1660,9003002018100078477460),(1661,12101532530699875459097),(1662,14094897806459651350560),(1663,1139543209829220512),(1664,940942028867007175288410374204),(1665,108312969494662),(1666,12101532540045589946385),(1667,1585320401322639391),(1668,1026940575633997924),(1669,4612231011163414446111),(1670,95507501216557454743404572),(1671,59156568563266547544185103954687098884),(1672,66498779337639292866560134),(1673,107600485893723258083909700),(1674,851249057170784348),(1675,210014103388219),(1676,1843368),(1677,3088743),(1678,2271899778577775274351287710793772),(1679,14020088509751603454037),(1680,981902380337037398),(1681,1153027620096835759),(1682,77378373745327714468077713),(1683,31435650401713008196976648),(1684,1711471770639171676),(1685,12544308438262912557124),(1686,8412674663849263308932),(1687,12101532542244747280389),(1688,117110941851805),(1689,115154464449364470646194244),(1690,73752887684684622807072900),(1691,5192871331931180512407868379775136),(1692,13577312605488242360365),(1693,1134993975838253151),(1694,37783211944483109401493536),(1695,37783211944482007742152735),(1696,57126357185280545155973151),(1697,633901773896676362166604251298),(1698,14942340134597927993410),(1699,35062427860559644097486873),(1700,1080987069898653895),(1701,196825936961637),(1702,1013429776952729733),(1703,134153036538019),(1704,66800973678358627643179140),(1705,9445602263833278390417),(1706,196820165501015),(1707,959366236432547868),(1708,869294244891959444),(1709,9445818439364976574609),(1710,72845455265533976401526924),(1711,9445602264933595472041),(1712,287231409033736142291944603668),(1713,1932097572764876832),(1714,66498484090639526938181777),(1715,8892344059559182352544),(1716,604181540181999570305777287332),(1717,13134644787616005505101),(1718,130307430326404),(1719,1324097326197047335),(1720,7674638256168252850309),(1721,1107989973884592297),(1722,9335065932723052249140),(1723,231455318769768),(1724,8412724196295184293984),(1725,36574286156395327020302368),(1726,25233924212),(1727,36574286156395326885986336),(1728,9002970478057132277913),(1729,307042983687519092713074475045),(1730,139100368904345),(1731,22952001623),(1732,1585320401456857105),(1733,1585320401456799761),(1734,111225344864161882049978405),(1735,188024743510103),(1736,1720563081526566943),(1737,563012082606784572),(1738,76473782561672966145056988),(1739,14020088509751603191861),(1740,42540427909024748703827352296633925776),(1741,11275280437),(1742,227057406296151),(1743,85772174868508),(1744,12544222866020157857817),(1745,9335137996365948010660),(1746,77380144799410672119685280),(1747,23690199127),(1748,5192923328738667914020240177209492),(1749,9445818464107209556049),(1750,3579091736498885230624),(1751,12987016787982039638033),(1752,8302025742199402438809),(1753,3579091739247999860768),(1754,227055460081746),(1755,8412526037911579992116),(1756,107603142224867673034735684),(1757,8855247895680609230900),(1758,4464634545523403767840),(1759,206716307144817),(1760,8449478080004806123673),(1761,436900846740570144),(1762,1080956277666684968),(1763,187473041481810),(1764,1720437186371264543),(1765,299616552193190518949847236637),(1766,9003002020299101733012),(1767,1107989973884584104),(1768,495453140192780367),(1769,1026913082138239016),(1770,4464634536726975086624),(1771,4501514514074706370585),(1772,1098995419684708505),(1773,77380144799411770892746909),(1774,4501514514075646296096),(1775,981897982156111924),(1776,972865490711117959),(1777,309520072249205632218847215648),(1778,206716307144805),(1779,4501442454832206561312),(1780,9260702425849270878240),(1781,42540427918933105754469532497816829984),(1782,8892362064611037724836),(1783,4501514520123631452240),(1784,1585329197751713884),(1785,76473450434700800018350225),(1786,1031427680908943508),(1787,8892375574860163776647),(1788,12101573076290526978065),(1789,9445872506202152771741),(1790,77380587633871626241056925),(1791,1085493417432424617),(1792,77379554490087314904318097),(1793,9002984002601856114836),(1794,12986944727638753157151),(1795,139101174407189),(1796,188022998622275),(1797,77380587593332631719485585),(1798,1585388575674605662),(1799,12986944728738600050713),(1800,76472860125378542650794137),(1801,77380144848956864553558185),(1803,1139534415481462938),(1804,4990022473165680938140083596443780),(1805,9445872510601273245907),(1806,633893310382813301946463813784),(1807,348491185633614272747026958075614581145753),(1808,9445818463007429746864),(1809,77380144848956864486310063),(1810,15638233129),(1811,864790644526325824),(1812,9076798002144061571278),(1813,1612349146718290007),(1814,959366238378950809),(1815,206716307046485),(1816,1008928925903593630),(1817,1031441424804290713),(1818,1139527816666587289),(1819,1139534415213011140),(1820,125906229428372),(1821,25233924181),(1822,125906229469332),(1823,981901280825409620),(1824,1612349146718314583),(1825,62644818754065449564341822666352230470),(1827,626466576509302722604189909033),(1828,4612172460519766794272),(1829,9335065929974877429893),(1830,574468258824014910867908100249),(1831,108209708009452894366793734),(1832,4612181467719021535264),(1833,711647912471830561),(1834,9335137998564367016093),(1835,126035128903314407644758076),(1836,981897982155882520),(1837,77380144848943670346776751),(1838,792726454291046533),(1839,114852565098911131373051949),(1840,1585320401456848913),(1841,9002826357370961207429),(1842,235851553103957),(1843,309521886338924840860489351197),(1844,9445872508950931742893),(1845,1031423832416788613),(1846,22951944274),(1847,562997787881906207),(1848,1107991623152033961),(1849,117110136447109),(1850,8301994206003069091976),(1851,37783211944464413677051933),(1852,68727597703255),(1853,36574286156395326885593105),(1854,4320673239638349344212589275455592),(1855,13577312602188096593959),(1856,8264902534729476866100),(1857,36574286196927723666137117),(1858,131956697145449),(1859,500916249433740747871160036878566971506754),(1861,1540281106178916383),(1862,262472003526792244406432153644),(1863,810733705034899477),(1864,633901773896676373163666931885),(1865,1585320401457225760),(1866,14429388824),(1867,8053768216),(1868,210015110438974),(1869,881451091183207301929778053156),(1870,32519705020853701596584455240803633361169395597356),(1871,131951663906902),(1872,2150158270771006118244577354039340),(1873,1612356293946572887),(1874,138549136490620),(1875,125906699329705),(1876,972865490711109768),(1877,107598678058756990325727277),(1878,2251609936497372893390938420232236),(1879,484602636411945350640765694272558122967138),(1880,549501283455983641),(1881,108209708009454543634235398),(1882,309521886338974384306493497426),(1883,68009198557727251195199512),(1884,6678405983748827086872),(1885,126035128804232467466305562),(1886,42540427911502140972838929594485907618),(1887,106115691282594),(1888,5608476799326570840088),(1889,864778549428518976),(1890,76472380379406792505098389),(1892,66527433515093),(1893,106115020120188),(1894,76471642455594051726114880),(1896,25300754514),(1897,9335065917327406284959),(1898,8892118866382667677832),(1899,76472859994756558921998496),(1900,6494042136800291659911),(1901,596741507091464576815783280772),(1902,269902967459890680502558244892),(1903,15089819494548301324294),(1904,87421376036888),(1905,1720442135448633391),(1906,125354594041886),(1907,6235688627930359955576),(1908,810731503931105332),(1909,68008313068975716863311896),(1910,1008889887535661109),(1912,5608467797629438206005),(1913,73751411787511295856885908),(1914,864774699459543093),(1915,9335137974922853712048),(1916,9335137974922853712041),(1917,12101532537847171039300),(1918,633898145016045481903791554720),(1919,83571004760117),(1921,10268639262),(1922,10671390840),(1923,702645112807268373),(1924,13023910283276955811888),(1925,9335178533710396661980),(1926,76473561187226685007012004),(1927,8859353118),(1928,9335119980315284979874),(1929,2251617368972795316747496375877660),(1930,6678505071188846551193),(1931,508960090045816861),(1932,3579082729299630088217),(1933,1013431426018943123),(1934,9334903780586948034588),(1935,9445746381769663594653),(1936,99516742074432),(1938,76473561187226681987113113),(1939,83570937307189),(1941,13134824938198975479909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695201 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28d450d86511605 0x138445c87830f0a 0x2ad632a8ec89173 0x1d3c5eb48b99172) (w 0x2c662d98bdc95b3 0x2aa5ebc3bd12a9 0x289460387290aaa 0x17c609385f08157)) (q (w 0x30dc75f4bdd9172 0x336e1df8efc97d7 0x228270ac04700dd 0x193c76448a185ea) (w 0x284c769894c9c8b 0x3b1e32789ba9d13 0x3b3e516864b0205 0x2a3c47885c70f55))) (q (q (w 0x286c4fe895b0332 0x26f45ee89a506aa 0xd5655a88b91312 0x286c2f88b811349) (w 0x1e1445c89bd055e 0x33d21aacab506aa 0x2c0c51a45f19316 0xf9c68c8a1b0be2)) (q (w 0x26241c9821b1d7e 0x2aa3d5cce50472 0x381c3d58bd91632 0xe4c27082390cb2) (w 0x20ba055c98906aa 0x192c51247ab842a 0x40c32287ab105f 0x1cd427b80ab134a)))) (q (q (q (w 0x2ae51683550726 0xd5627086690601 0xd544d286510205 0x2ac3c182af146a) (w 0x274a055cab5145a 0x2742055c0ab156a 0x1a8413a43558c9e 0x22e615986dc8f57)) (q (w 0x1b6a19dc33b0155 0xafc45c4b038d82 0x1d342c38770857f 0x26f419d89a49173) (w 0x2c6635c8b2e8677 0x1da2597c74f1e21 0x1dba5c0c6a50b36 0x2cbe1c6876d165e))) (q (q (w 0xe3413a86a90edd 0x2f0e0738bc28d53 0x39aa5ecc03118dd 0x14cc7254bdd860a) (w 0x1e9e38d87a698df 0x205a725c7311e19 0x1cc45c0481783fe 0x2d4e1fb8b529703)) (q (w 0x3a2a72fc7271cbd 0x193c6354e6b89ce 0x36fe38d8dbe98d7 0x3a6a5f9c72717e5) (w 0x7845be4e8b8e46 0x2fc63918bf096fb 0x3bca74dc5bb1b5d 0x1cc45974eef9a9e))))) (q (q (q (q (w 0x395e3928e56965f 0x3b32061c0090185 0x73412f4ecd99aa 0x315e3398c5684bf) (w 0x2dda343c6730d0d 0x25ec7444b778f06 0x2c6633a8b189d13 0x2d1a206c7290819)) (q (w 0x19441804b478ca2 0x3af63c08ebc8603 0x8f265ec7291979 0x71c0ca423d8c96) (w 0x1d8638e8760832b 0x35b2713ce271d99 0x14643158d11000a 0xca438887710e2a))) (q (q (w 0x3dc19287350b32 0x1cc440b462b873e 0x34463258e40902f 0x3c92720c3931dad) (w 0x101c1234ecd8e62 0x30e0f180c2848f 0x1d82570c1c715c1 0x101c62747618cb6)) (q (w 0x371e2708dc7189f 0x1db43b7874f0f55 0x2aa1c6c38d0f57 0x171c6e44ed7867a) (w 0x1d342bf8e1e9de7 0x26f476b89149dfb 0x15e44de4ed7821a 0x15e676b89550b8e)))) (q (q (q (w 0xdc42aa87e717dd 0x30bc62c836906d6 0x28b450d81ad011a 0x28941d785c70e5a) (w 0x2ac76b89550af2 0x1004641436b937a 0x2a9428185050aaa 0x13843c08a3b109e)) (q (w 0x289419d85c70e5a 0x26f476b89550af2 0xc0451a436b86d6 0x255427085c706d6) (w 0x10c4055436b9dae 0x36145d7893486e3 0x16cc1b5857989c2 0x30c45ed47e78156))) (q (q (w 0x28947538427073e 0x6fc2d984e11b8e 0xdac05587e7122a 0x286c3f38371134a) (w 0x151a3f3cd1906e3 0x34640558a2d0c96 0x3af41294baf86e2 0x262410a8ea70b4a)) (q (w 0xdac5d78a250fce 0x19442a3425386e2 0xdc40558a2d1a32 0x2bca129c253146a) (w 0x290456d8eef1bee 0x10c44d2436b873e 0x16cc2bc43718156 0x286c1b8833b0156)))))) (q (q (q (q (q (w 0x1cd41c58a588677 0xcee68c833a86e3 0x94c0648afd1e0d 0xdae39a836a8a8f) (w 0x25522bccb5b1ddd 0x16cc11d81c31602 0x14ec50d89ed145a 0x35c48a84f70a3a)) (q (w 0x70e19d80ab04a6 0xdac5b88a411dcd 0x2a9c49a423b873e 0x151c7668a250476) (w 0x2ac12980c909c2 0x28b419d81030c8a 0x2ae0e189bd1436 0x2ac0e1c6511469))) (q (q (w 0x2ae516833b0206 0x320c2d280371239 0x1e042c9864b144a 0x36449a8a2d0206) (w 0x35c48a833b0156 0x28b408181c304a6 0x2bf2055c9bd0676 0x8ee05582530192)) (q (w 0xcec7668ecf1449 0x2ac129823b1e0e 0x28b419d81030386 0x24f4330894c8157) (w 0x8ee32b899a8387 0x3712129c66b1ba5 0x2ad4055433b8cd6 0xdae39a85788157)))) (q (q (q (w 0x2bf22a3c6491219 0x9d22bcc8f51d72 0x169639a8b5b18be 0x4400a800b07fd) (w 0x261432d897a8fcf 0x2a9e19f8ee8927b 0x17b256dc06507f1 0x13bc5764afd9e12)) (q (w 0x6dc47a4aed81c6 0x30141f488d50732 0x2c060cc88fb077a 0x23d446a839914c9) (w 0x2c0447b81a10356 0x37ea580c8fb0332 0xcc2894baf8b32 0x12462488eac97b7))) (q (q (w 0x2fbe03e80f502fd 0x52c0c98d4d0161 0xfa457583ee8327 0x1fac149822895d7) (w 0x165446d4c2f84ae 0xad413a4c318b06 0x317e19f89c4856b 0x64e03e81c90325)) (q (w 0x16f427387490a91 0x1526239841c8393 0x353660085c71b1d 0x1b226e2c0e31119) (w 0x77c6f94dc78cca 0x4400a83f89ba7 0x37ce20b841308b6 0x33b400a83fd0a31))))) (q (q (q (q (w 0x33b622d80110016 0x377a363c3450d8d 0x2c26fbc5830b2a 0x33726fdc0310056) (w 0x337674985ed18aa 0x252a756c56b15ad 0x250275ec10d1a9a 0x3b3e2d48e110b8e)) (q (w 0x3b5e06f80ef10e1 0x325a04dc09b015d 0x5422d83fd07f2 0x228c26880110016) (w 0x14e42c5861512e2 0x1a8466d4ee78f02 0x336e3b6876f0e9e 0x396a774c41d192d))) (q (q (w 0x3bbe3d8876707be 0xf9c37286a11d7d 0x160c27685109e03 0x36ac2f34f098e66) (w 0x1b046d385550ece 0x2b6a6d5c5b31862 0x316c28a8edb01be 0x14c5344adb8a22)) (q (w 0x30ec0688edb14d3 0x2554187851d122a 0xdc2894f0d926a 0x4b448e8dab04aa) (w 0x27f41178f0d0266 0xe1c67a83970f62 0xe6449a81a11312 0xc3c40d413392aa)))) (q (q (q (w 0x295e52b84429b57 0x109c32c805d0986 0x33fc0f188f11e1b 0x262409989a51b56) (w 0x92468841338b66 0x19b43bf8a25119a 0x2c8e3708b230d62 0x2c8c2578da70bcd)) (q (w 0x15543a083a91d7e 0x1dbc3b5819907ce 0x1ccc17a8b7713fa 0x3c32591c5b31312) (w 0x78c47889a50b66 0x4cc5918dab19fe 0x73467f41339312 0x16640e38cda9647))) (q (q (w 0x1c5419c4cdb8e66 0x4d467f4da78e12 0x3c36187881b1312 0x2624788c13513f9) (w 0x177428e853f1e1a 0x137c3798cb89e1b 0x3c8e10683269973 0x3c8a6b4cd690c69)) (q (w 0x2acc58983bf0e22 0x23c2589c39305ea 0x19c47804f2580b6 0x39a410d8c31099e) (w 0x7b417c83e71d7e 0x2ba44c48ce50f82 0x3c062ee8e350726 0xcba45bc063116d))))))) (q (q (q (q (q (q (w 0x1462197c1cd01e2 0x2c00883fd01f6 0x1a946f9845b002a 0x35b42884f298e66) (w 0xce41158a9e9e5b 0x3cc638684f49e5f 0x37f639985991bf9 0x2054641874d1be5)) (q (w 0x1c445ff876a9907 0x79c7734bff864a 0x34443fb8cfa9e67 0x26d44c78671084e) (w 0x286a3fbc9bd1b6e 0x146267dc9b31b36 0x396a110c6350442 0x36de1c387b119ea))) (q (q (w 0xc146728bb90449 0xd344854e5b8726 0x13d43888d811e6b 0x28aa79bc7330726) (w 0x1c3c1c98733176e 0x1bac65c4a2b95ca 0x32e64bb8f10976f 0x185c3108db510e9)) (q (w 0x137c34184011576 0x32e428a851b0a26 0x171c3998a130e3a 0x32e64bb83191296) (w 0x3b623d5c7b10f55 0x32e476b80ef0452 0x25dc3d5826305ea 0x286c4d98eed0e66)))) (q (q (q (w 0x133c45b88709973 0x1a7c07280f905b6 0x1dbc646874d03da 0x13c5898ae51586) (w 0x98c65c8ae90726 0xbd44bb87330f56 0xb1c2508eee916f 0x27f41178ebf1566)) (q (w 0xb6c360826305ea 0x32e64bb85950b06 0x10fc20081350a2d 0x36d65f08823084e) (w 0x1b843588aa31a21 0x4b42e38db5095e 0x2ddc3b5870f0e82 0x2acc1d483191296))) (q (q (w 0xbd41f7873312ee 0x284c4bb8cb90f62 0x388c13a4aa39576 0x1c343a78c1b05d6) (w 0x1b8265cc66d0d32 0x385476d4db589a2 0x3b4c4ad822f1876 0x1eac711c26305ea)) (q (w 0x7f41c983269daf 0x294c6044ed983f2 0x146c34f8cec9db7 0x182a28dc8a30e66) (w 0x26a2676c5db09a2 0x146a776c3450696 0x3bbe2c5853901e2 0x73c4518ced18e5))))) (q (q (q (q (w 0x3bd42c585391dce 0x2402676c9a90a3a 0x29a412a4ef59dda 0x107428c80c90642) (w 0xc860cd8e73045e 0x154c0aa8e731d85 0x1db419089410b9e 0x1ccc226874d09da)) (q (w 0x16941708ae91246 0x5562c58e6912c6 0x1fb43708705063d 0x31cc34f84d11b2a) (w 0x1ccc777890102aa 0x39a44b185a505c2 0x10720aac58b19da 0x3c43de87151386))) (q (q (w 0xc862c585391b62 0x8bc3b6870f15b5 0x1ccc13182e10746 0x1ccc62d8ee88747) (w 0x350c79747bd8b16 0x1ef4384870f0e2a 0x73c0ed8ecf0746 0x162c39985391dce)) (q (w 0x112477a89cb12c6 0x270e65c8c828747 0x116c00883f90a21 0x1c3c07780df130e) (w 0x387c4b386151dfa 0x162c399853903ce 0x186030809a92cf 0x26e29c81e712e1)))) (q (q (q (w 0x2b9410a8711064d 0x2fc07d4a698726 0x162c04d896695b7 0x3c8c3558c0a92cf) (w 0x162c49287110726 0x1841fc49258e66 0x1ec45ec80df05c6 0x3a446fe851518b6)) (q (w 0x1d342768f090eda 0x18544c384dd11b6 0x1ccc29c81e70136 0x1372030c9890b16) (w 0x386c64b409b92b6 0x162c3998df31e52 0x4422d83fc81bf 0x2bb4227870f1702))) (q (q (w 0x162c6f980df192e 0x196432889a281bf 0x268e5278f2a889f 0x1692576c1e719fd) (w 0xb943d84b819cd2 0x302e1cc8cda97b3 0x2eb265cc1e319fd 0x3c45158bad9c1a)) (q (w 0x1c3c07c8f2c99b7 0x1ccc5728a2b0ede 0x1fdc47f4a2b8726 0x398446f82f91972) (w 0x350e4af89a9127e 0x34b466e80191329 0x336c50589410342 0x21bc2d98753024e)))))) (q (q (q (q (q (w 0x68447a4a0b9c12 0x28ac2aa85e912c2 0xd3429f890111ee 0x14746a18ae91416) (w 0x2c3c52988ab149e 0x19e4459886f1716 0x198439f88a914de 0x366c38e85b3025e)) (q (w 0x362c17c88de92c3 0x26a459188ff0fee 0x2eb451547f792be 0x28ae1a689009417) (w 0x1fdc086853f1416 0x2c3c4558a4f0a3a 0x22a4459886f1716 0x16cc09786610e7e))) (q (q (w 0x1fde4b08d9b0e3a 0x26cc4e48e351e69 0x366c3fb899b12c3 0x12e42b585ee8fef) (w 0x1fde07f87f69417 0x26764da8e471339 0x1fdc4ce80ff1395 0x3fc4e447f79b36)) (q (w 0x257c6db8dde933b 0x105c4824bad8726 0xe4c110881b12be 0x22fa110c733072e) (w 0x26a44808cdb97ba 0x1c3438782211a87 0x88634c88151596 0x195c213805d1699)))) (q (q (q (w 0x33fc65c819911be 0xe4c257881b12be 0x4bc6cd8699175a 0x17a41d483a0969b) (w 0x33fc67a819907ce 0x33d452243a192be 0xe846b48d4f0436 0x1c3438887410b66)) (q (w 0x1ccc5a684f51316 0x16542c185550d32 0x366c097834d0442 0x366c097834d1a86) (w 0x33ea110c0ff0fee 0x8844cd87f71e6e 0x1fde17382748743 0x88611083a11339))) (q (q (w 0x2432146c28d0d55 0xd3438e89b901e2 0xfdc29043a18e7e 0x19ec78e43f587ea) (w 0x25b6171896c8a43 0x131c16a89ad15f9 0x3afc3d8896d11be 0x206c4dd895f1b76)) (q (w 0xe5c09785b31b36 0x25b446f42d58726 0x257c75f81b70f62 0xb546cd881b0a42) (w 0xb5611083970726 0xc024b6cd9d184d 0x2744180cb470dde 0xb562d9822105aa))))) (q (q (q (q (w 0xc044dd8e351225 0x8846cd812f069a 0x353c4af42218b66 0x26a46ec89009317) (w 0x8844c88d9b069a 0x88607f873305aa 0x360216ac0f10a31 0x264639980f117fe)) (q (w 0x25824cec0f11465 0x8844cd8d9b0692 0x141e283857a8443 0x2f8a2bdc5b317c1) (w 0xdc58f871d09be 0xc147168b7b1396 0xca43b285b319b6 0x1ccc1a6890101e2))) (q (q (w 0x1e0c4d4812f060a 0x366c07f85dd0442 0xc024b0c12f0cd6 0x25844dd89b98b66) (w 0x38d43c64a339b36 0x177411089611466 0xc1438282428f1b 0x1e3418089128487)) (q (w 0x4bc1a685b312c2 0x25861d9877c8f1b 0x27f2519c2c10f61 0x6841024b478332) (w 0x1e0c70942059266 0x3ac1cc8194969b 0x205c49989530b32 0x2d1e3c18b46832b)))) (q (q (q (w 0x272a5bdce331351 0x229c531871d009e 0x28ea5d6c5dd0f1a 0x31f25ffc73f0dd6) (w 0x22a439f86e70dd6 0x2eb65d68c7d97c2 0x22a439f871d1dc9 0x2ffa5d6cbad17c2)) (q (w 0x219c4358a531616 0x367c315850897ff 0x377a66dc1b9067e 0x160c2ca8d7f0e42) (w 0x12bc24f8c830aaa 0x1e0c17a8b4d0dba 0x229a67dc6990cda 0x33ec4d48d438e42))) (q (q (w 0x353e5d6878d1d9a 0x32626b4cbe11151 0x36564dd8d818e42 0x36f426086eb1b59) (w 0x17740278d951b3b 0x1c845bd4d958f1a 0x353c6ca89d11b7a 0x2c9a5bdcbad0f1a)) (q (w 0x38f2593ca5314de 0x2dea6a7c9bb15a6 0x3b342844c7d98fa 0x36746a74509867e) (w 0x31f45bd833f0a12 0x14265d6878d0156 0x574025845317d1 0xf940628365111a)))))))) (q (q (q (q (q (q (q (w 0x2fbc03682f30f06 0x237c2cc8a7b02f6 0x37d44c589a91242 0x6840d58abf0a42) (w 0x6642ee87330302 0x2eb428481ad1a86 0x6521b2c0ab0f1a 0x205c5a3820502be)) (q (w 0x14243c68c430602 0xd9466d8365175a 0x19d443041958a12 0x7c20842058ce6) (w 0x65200fc443087e 0x1e0c58941958b66 0x14262d98d8086cb 0x2434430c71d114d))) (q (q (w 0x16cc47f83931d4e 0x14240ca878d1202 0x3b8447b4509867e 0x29bc5298e731a9a) (w 0x21dc20087d494f7 0x243410a866d16da 0x22a439f86eb0e3a 0x1e3428488ff17c2)) (q (w 0x1cfa0cac1951226 0xc040ca45098e3a 0x1bcc28f863c832b 0x6562d981948a3f) (w 0x298c64c47d5868a 0x25b243bc78d19f6 0xc444dd496d94de 0xd2c3ea89a910ee)))) (q (q (q (w 0x3be2188c5b3032a 0x37b23eac39317d6 0x229c38e89cb042a 0xe2c5ad82eb045e) (w 0xbae3a98f210faa 0xbac75388611395 0xc443a98f210faa 0x1a0c47142eb8f1a)) (q (w 0x90c39f87711156 0x288c42d871d0c2e 0x339475380e50402 0x27441c98cd517d6) (w 0x1ccc2f4855505d6 0x1d4c790878d1ce6 0x22a2175cbff0622 0xbaa188c73f12da))) (q (q (w 0x25b4433486196f2 0x6541a582eb10c2 0x85467242eb8b66 0x14861a2852090c3) (w 0xd1449f8bbb11bd 0x6643c68eed0a42 0x6f40d381b3037e 0x355a290c19505d6)) (q (w 0x18ac5778919023a 0x6cc0d385210cf6 0x1ccc0ca82eb037e 0x11dc239862c832b) (w 0x11ce327891285d7 0x65223bc6491395 0x165426d41958caa 0x32e436e849f1906))))) (q (q (q (q (w 0x1a6417a8783169a 0x18b2290c6c5102e 0x37cc005801107fe 0x228c4c3849f002a) (w 0xbd43c18b4d0dba 0x3ea24fc6990e66 0x3fc5e840c18182 0x19ee68c81950442)) (q (w 0x1e365378a531a99 0x21de0ca8ab91335 0xe84471cd1b1aa9 0x267479a43a19426) (w 0x21dc1c983a10c36 0x6544cd87531392 0x6541108a191826 0x325a110c67b0676))) (q (q (w 0x10fc51d840109be 0x185430784af0b52 0x109c2c581e70a72 0x88668c82208677) (w 0x22da1d0c78512cd 0x6544e48bd11546 0x21de471873e8cf7 0x2864509871d1576)) (q (w 0xf546b948b7832a 0x238e38a87090f62 0x654485867b116d 0xe8c676467b8442) (w 0x3bba1d1c19517a2 0x2f441d183210892 0x388a190cf33032a 0x1ccc47d87ab0a3a)))) (q (q (q (w 0x6545e887d50b16 0x884190890111f6 0x1c7443b43218cf6 0x22de4e889cb10ef) (w 0xc84742851d0742 0x21dc48943a18cf6 0x3a141d0867b921a 0x25dc3ea43218642)) (q (w 0xe841a289b28743 0x65419082211392 0x259e76c895e8743 0x49c28e87d51c45) (w 0xc841a289670f56 0xe842c587330442 0x229a4c3c19517a2 0xf0c16347758eea))) (q (q (w 0x30240aa8941014a 0x8ac1d18b8105c2 0x88468888ad0d62 0xe842c5819517a2) (w 0x22a45878a5312c6 0x272c38e84770e7e 0x21dc50c40a5930e 0x34420aac1951426)) (q (w 0x26121d0c71d0eea 0x35544dd43a39aaa 0x394121844a8eeb 0x2fac739892514d6) (w 0xe8c1a2877519aa 0x1c7439f88a9161e 0x5560aa87850b16 0x288c18085c71d11)))))) (q (q (q (q (q (w 0xc84110819502aa 0x3a1445b80a51d0a 0x29bc75e40a5814a 0x1c7439f88a914a6) (w 0x29448581951426 0x254a0aac1951576 0x3e443242439aaa 0x22a458783a08643)) (q (w 0xebc4a6871d0e7e 0xe8e3c688a88743 0x182c265812d0a35 0x1e042c58b270b52) (w 0x4b64548ee70a72 0x25ec73981111499 0x4b439f871d14c6 0x162c05282210742))) (q (q (w 0x4b677381cf0a72 0x22a453d833f11fd 0x4b4486871d0e7e 0x4b60aa80a50442) (w 0x2c3c3c6810d0485 0x55638e873f1152 0x288c18085c71dc9 0x294096867b02aa)) (q (w 0x164697412d8caa 0x109c274867e82ab 0x2941a5812c8487 0x162c4e18f0a814b) (w 0x1b2a096c6c5102e 0x19b429043a185a2 0x148635983e28a37 0x654213851b1432)))) (q (q (q (w 0x2724485873f1152 0x1c840528221032a 0x19ee5e8812c8a37 0x3b3a19dc7850675) (w 0xcec4e8896d021a 0x2e2c52985390b16 0x19ec39f88a91166 0xcee0ca8221014a)) (q (w 0x23dc33fc5c70621 0x23ec48089131da6 0x146c33d87210676 0xcee0ca8221014a) (w 0x2c3c5378ea30ef1 0x1e04096451b8d66 0x1dd621383e28cf7 0xcfc19d48178d66))) (q (q (w 0x26cc0788e808677 0x195419d861b1216 0x21de0ca8221014a 0x26144dd81f713a1) (w 0x22de6158e2a83ef 0x3b3c7088e271351 0xcec0fb83010b52 0x14e433d858b0caa)) (q (w 0x7de11080a510ee 0xb5c51783cd14e9 0x16a43598817112a 0x18da4b6c3010b8e) (w 0x1cfc37386e9116e 0x1acc4b6851b1152 0x2ac29c81f71a9e 0x19ec2c586550676))))) (q (q (q (q (w 0x7de11080a510ee 0x23da28dc78514d1 0x219418085c7023a 0x23fc71e8e7301ca) (w 0x21dc33d81f71226 0x29411086550676 0x26cc10a8c0e83ef 0xd2c0ca8753068a)) (q (w 0xc047698706832b 0xcee4b3851b1376 0x171c0728ec31281 0x26a41808e3d1ce6) (w 0x162c399833b13a2 0x7dc1a281950cf6 0x7dc1a58221014a 0x6563c189d2814b))) (q (q (w 0x65451a82af0601 0x3c34591813283ef 0x28d2099c0a51312 0x16cc09982218602) (w 0x7dc50d89bd13a6 0x15546b14133814a 0x4cc0b189bc855f 0x16cc5a74133814a)) (q (w 0x4ce099881a82c7 0x90e5298b0f0485 0x4ca19dc7970fd1 0xcbc78041339a32) (w 0xf42197c0a51312 0xea44088a9f047e 0x8fe3848f2f17c2 0x2d2425782410885)))) (q (q (q (w 0x219c43586db0fb2 0x30c43b385e90d82 0xda411f8b1f0aaa 0x2ee47168d0304ea) (w 0x1c0028e6306e2 0x6e42d98d2d060a 0x245449a832f13a6 0x286c4c48a250ce2)) (q (w 0x196457484270e66 0x9060528133134a 0x396c197c34713a5 0x12bc26188f11c16) (w 0x17c0d985b3169e 0x269433889350c9a 0x2943998a1b144a 0x9040998ae9084e))) (q (q (w 0x26442ca8c068483 0x3c5c4e943718726 0x29449a8a3506e2 0x6cc0b1437195d2) (w 0x13041b8891500be 0x286c4d28a35126a 0x113c5748427014a 0x14620b1c1330482)) (q (w 0xda43b281b9047e 0x38b41948935006e 0x1ccc0788d2d1b0a 0xc1405289a5144a) (w 0x286c4d285b30862 0x2940b181f70266 0x2c4465541339a32 0xb7c548825482c7))))))) (q (q (q (q (q (q (w 0x2403e82131e2a 0x16720fbc06d03ae 0x1304102423f8a9e 0x3e44a242059452) (w 0x13ac29985308483 0xc7e18f86e085bf 0x14c21b8c4070ced 0x15cc562444f8e02)) (q (w 0x39cc49789fb0a37 0x48c50f88351482 0x26dc4e68c191d4e 0x46c1a2834b1a32) (w 0x28c4516873d12fe 0x18de5048115121e 0xce4326c24d07cd 0x2fac67283930f0a))) (q (q (w 0xd2c4db89cd060a 0x25fc68c8a2d068a 0x45448786370e7a 0x2c2c6f246379412) (w 0x19de38e8671919a 0x3a9c2dd8a1f0cf2 0x27340908c19129e 0x25fc1a6834b133e)) (q (w 0x243c5048a2d0e7a 0x3bfc4db467b942a 0x282408a86370cf6 0x1a14724467b945a) (w 0x15b41be8b848db7 0x11a434946e98366 0x1a4e083883a88d3 0x209a383c6fd1965)))) (q (q (q (w 0x5ac0ab42bb8576 0x1f660c880c506c6 0x113422988a309b9 0x385a413ca010fd3) (w 0x209c0558a0f0322 0x15fc30781d30c16 0x209e1a589c483a7 0x21de05580a5120e)) (q (w 0x271c451c34b1211 0x15fc0c8860e916f 0x64470b88b68323 0x7540e781d310ee) (w 0x55a0c8c57f0c1e 0xd144d841d384e2 0x259e028842e925f 0x25b63b686fb1c51))) (q (q (w 0x25ee2788e170fb2 0x15fc3a684530c1e 0x95c5278d1292ff 0x38bc07f88ab045e) (w 0x1da434186d50da6 0x26c473487350b4a 0x281c32f8407067e 0x3c2c4bf8973138e)) (q (w 0x114c70881e509ba 0x183c305874d089a 0x1b5638f80ab0afe 0x13c470b816b12d9) (w 0x15fc3a6860f08a6 0x22de05588b682d7 0x64430781eb02d6 0x15fc30584d70daa))))) (q (q (q (q (w 0x114c4bd890882d7 0x15fc307874d0156 0x25fc49741eb8daa 0x1d340b58ae503d6) (w 0x22da0b5c0ab0afe 0x5ac26e81e912f6 0x1d3422684530daa 0x5ae2bf860f0c16)) (q (w 0x5ac055897f141d 0x7ae1d1873e82d7 0x27d4785896b13be 0x1fa426e8947138a) (w 0x11342298e1103ca 0x15fc305860f0e9a 0x1b564bf816b0322 0x3244e28c8d135d))) (q (q (w 0x1edc095834b068a 0x25ac4ef873f116a 0x241c4728f0b00b6 0x113422987e909ba) (w 0x271a3f4c57f0e9a 0x5a245bc9c5014a 0x56c4d885530716 0x15fc3a680a509da)) (q (w 0x25ee1a5890692db 0x1d34567876d12da 0x1b543f481e9116e 0x183c30581990322) (w 0x25b60b5897f0afe 0x154a4bfc345120d 0x13b40ad8c5b0182 0x25b4187897f0e66)))) (q (q (q (w 0x1d3436a87e903be 0x15fc30781990c16 0xd8c0b440c182d6 0x1d34276815b0aa6) (w 0x2b343b68a010afe 0x15fc307874d0182 0x26ba060c16b0322 0x5ae4838169868a)) (q (w 0x2ba0c8cae502d1 0x20544ff46d58152 0x24223f4c9df0cca 0x2940b5496d925e) (w 0x29ac43b416b92da 0x228c3a6857f02d6 0x1d340b58a6b116e 0x6444e2416b8afe))) (q (q (w 0x5ac29989070696 0x5ae060857f0e9a 0x11342298aed0135 0x177458289c50c22) (w 0x5ac29c857f12de 0x1c640f5409b8182 0x1c741808a808323 0x1da43c688a90e7e)) (q (w 0x1fa43a985c70322 0x7ae08689468323 0x14dc4fa809b0322 0x15fc3a6816b0a72) (w 0x434451409b8182 0x38720b5c09b0156 0x15fc0b589c703aa 0x43404d80ab09ee)))))) (q (q (q (q (q (w 0x2e643cd89b48137 0x26e090809a82d7 0x6460fe81ff0e2d 0x1fa648986b31b8d) (w 0x1aac13380c502ad 0x1db43b78b770e62 0x4c0e948778fb2 0xe4091845683a7)) (q (w 0x1db439884190446 0x55c13383630116 0xe60e9874d089a 0x22e35083970edd) (w 0x1d403980c50071 0x385c4ad874d15ca 0x15fc06085330a6e 0xe63c289fd0b9a))) (q (q (w 0x33d43508ebf07d5 0xeec00286d480e7 0x20460b8101004e 0x1374240828d0d56) (w 0x5443b6873100e6 0xe40a78399057a 0x2b9422684530242 0x14cc29b8e170e9a)) (q (w 0x15fc3c286110182 0x374c04440398b9a 0x74c1cc8da902fe 0x644080809b0e62) (w 0x99400980091312 0x15fc572844d0072 0x13c439e8e170e9a 0x173406085330a6e)))) (q (q (q (w 0x21dc68c40398f0a 0xe40ea81e103a6 0x1d3422687851c2e 0x1ccc29e40398afe) (w 0x154406087d90eda 0xe42bf874d0f0a 0x238c3b6407383ce 0x2ac4d8409b8e02)) (q (w 0xd145074101935e 0x25fc500414f9212 0x1ccc080814f0156 0x79c01c8ae50bf2) (w 0x1e1468c809b0aa6 0x1ce039857f0e9a 0x96c12a86290451 0x22f43b48e150137))) (q (q (w 0xf7c3d8822f1876 0x2b94039839707aa 0xe43c2874d0afe 0x34640f381e903aa) (w 0x257c1a2898880e7 0x28020e9c8fb02a3 0x74c0394223868a 0x1e143a6857f15ca)) (q (w 0x16c472407383ce 0x294055883a83a7 0xa364fe8d188453 0x1cc01c878512e6) (w 0x28d41648b948073 0x256c67f83ed11e2 0x1e144c4805f1d7e 0x2b343b6839700e6))))) (q (q (q (q (w 0x1e143a6857f0156 0x262465844198072 0x106603984190f0a 0x24545008f3300c1) (w 0xe405584190f0a 0x2944b7828c80c3 0x1cc01c80ab00c2 0x2ac4b740398f0a)) (q (w 0x2944de406192e6 0x1e141464073935e 0x120605289888833 0x1f5476b455192de) (w 0x884399858b0f0a 0x15fe052851d0266 0x2943c2812d0441 0x2a3c2e3857f1a32))) (q (q (w 0x106405285dd078e 0x2b041f3412d8aa2 0x15fe7628cd48443 0x4b42a8841903c2) (w 0x106411180728833 0x56a039c12d120e 0x13ac2998c6f01f6 0x11ec4b8845a825b)) (q (w 0x4b42c5839903c2 0x25cc4b785331c6e 0x3122111c7850026 0x386220cca0f18de) (w 0x37c2e882df0236 0x1cf4275853318de 0x2424430892e81bf 0x218420c822301be)))) (q (q (q (w 0x346403980390f0a 0x26c4039814e81bf 0x357c2d2441980e6 0x10641c98c3717d6) (w 0x3464039878512e6 0x11ec49244198b16 0x1d4c76583930faa 0x46c096445b8f0a)) (q (w 0x38dc22d82231e3e 0xe43c280df0832 0x280206fcd1900e6 0x46c33e416982d2) (w 0x241c78f81690447 0x346406f89f512de 0x882039c78500e6 0x2b0206fc30b0662))) (q (q (w 0x2f4a0b4c3e706ce 0x954029861909be 0xf6419986a70526 0x1db42aa81691d7e) (w 0x27f40cc873d0ed6 0xe47698f1f02b2 0xa6a110c78501be 0x14c41fd820f004a)) (q (w 0x17d42ff87630663 0x101c67044198e1e 0x28944788a3508b7 0x293c5df816b068a) (w 0x4ac3d787b3154a 0x30bc12a864500a6 0x1a0c353816b8526 0xccc20c876f0f56))))))))) (q (q (q (q (q (q (q (q (w 0x2b041f383bb1d7e 0x256c39e82210e9e 0x3c7c5c889fd0332 0x5aa110c1230f0a) (w 0x6644ad868316ee 0x1e1478f8b9113fa 0x17fc198416b8e62 0xccc0b5876f0bea)) (q (w 0x1c040b48ebf07b2 0x37c45782210dfa 0x46c0ac89fd0e7a 0xe476987851e3e) (w 0x129416340df8246 0x14c41fd800b094e 0x5ae2c785f50bfe 0x3c9402d834511bd))) (q (q (w 0x1fac32a8af28443 0x1bc12d42938c8a 0x1bc04d43318fd6 0x26e2038cd680df) (w 0x157c27c80bd07e5 0x12145e08ce70856 0x28d400584c519c2 0x26c512866d0d4a)) (q (w 0x2a3c49a88f10e5a 0x1bc71789ed137a 0x293c5df88b30662 0x1eb43d987b50f76) (w 0xa4c110812b0f5e 0xce40b587ed0d06 0x1ec4471829d045e 0xda41cb83d507be)))) (q (q (q (w 0x2e4408d812301be 0x256c0cc822300ea 0xf1c2ee8f1f13fa 0x18dc27b80390f0a) (w 0x1be39e80730156 0x1d4c0378f2102a1 0xf7c56c406f878e 0x243205ec3d91582)) (q (w 0xa6c02986a708b6 0x1fac01282550c8a 0x2ddc4898ccf041e 0x1fac01286450536) (w 0xccc107871f11f6 0x235448a83e71d7e 0x27f40ac80bd12b6 0x23ec09188650f0a))) (q (q (w 0xf1c77580730236 0x1d4c0378eb702be 0xae43f440df8072 0x1c7c39f88b11136) (w 0x62a0a8c7eb0c8a 0x157c6198ad70762 0xc7467382030ae2 0x21fc19a87a50f7e)) (q (w 0xb1c04d8485011e 0x1a7c368890d1cb2 0x191434181510cda 0xce43f587ed05fa) (w 0x238c14e822f02d6 0x37c1b483d50f62 0xfc439e80ab0c6e 0x3a3c47b89150e3e))))) (q (q (q (q (w 0x23fc4ad88d50332 0x1e144fe8159017a 0x46c47d812310ca 0x3bac03984f70446) (w 0x1bc75b815f078e 0x26c2037c0390ea6 0x25cc78f857f029e 0x1cc055878509ee)) (q (w 0xecc771406f80de 0x2f60378d18811f 0x281a06fc11512e5 0x5464cc8a0f0cc2) (w 0x265c576866713fd 0x5ae05e8a0112de 0x25c408681150bb5 0x79c01c87850c1e))) (q (q (w 0x2ac71f4039817a 0x198c473418b9a42 0x2ac3968a0f141a 0x27fc390867e8443) (w 0x28044fa816b128e 0x1c14677416b8202 0x88434187ed0ed2 0xe4c164810102d6)) (q (w 0xaec1f483ed117a 0x14dc6cc810d0776 0x2bb44fe895b0072 0x5ae05e81e70f0a) (w 0x5ac030c11500c1 0x14e401c416b817a 0xa3201cc0bd02d6 0x1e1401c858b00c2)))) (q (q (q (w 0x380201cc0bd03ce 0x1bec54240618ba2 0x3062e680c0817b 0x26ba0b5c6fb089d) (w 0x1df2110c71f0e42 0xfe2111c5b70d6e 0x54a146c1230236 0x14420a9c74f070e)) (q (w 0x2202149cdf30b12 0x2b9a15cc21f19c6 0x14c215dc73b01ee 0x1de2163c3fb07fa) (w 0x257400b42fd955a 0x15542b2856d1076 0xe1e76489c68663 0xe5e3f288910d2d))) (q (q (w 0xda41bc8abf0651 0xdcc0464419861e 0x116e1ba808c889f 0x95223dc30b19e9) (w 0x16f451d44a5841e 0x171c18044a789ce 0x15460ea8b2089f3 0x15fe05580a513ed)) (q (w 0x4064d880a50201 0x3bea2c7c11510b9 0x38b44af45a588ce 0x20ec0fc81fd067e) (w 0x218c2e545db9d92 0x7e40fe8e2c8b97 0x20f432a85da8bf3 0x23ec00780090026)))))) (q (q (q (q (q (w 0x109421f45db9312 0x176c06f4487890e 0x123c56b40df91f6 0x17fe20388388bb7) (w 0x10ba30cc42f05bd 0x171c59546298936 0x2bcc390810d114e 0x24009811512e6)) (q (w 0x163a31bc8fb001e 0x7e4716896f156a 0x2447d895f03fa 0x2cca331c013001e) (w 0x140a333c50306d2 0x324333467d9666 0x7e40fe832b1316 0x198a333c71f12be))) (q (q (w 0x1cd44c546378c6e 0x2622331c95f0726 0x327c55746378c6e 0x7fc0fc8bfa8cff) (w 0x24ea34bc62f0d5a 0x21742dd86ab8242 0x3c00980090b66 0x219c5378b1a8d5b)) (q (w 0x130435686d18bda 0x1ab61e380df037e 0x3c0fe8d570655 0xebc35546d583f2) (w 0x4c00489b910ba 0x2f92355c6ad001e 0x26e44b946ad8e7a 0x69c368470f8d5a)))) (q (q (q (w 0xea4260811510ca 0x1c3c1de8b2b0b76 0x3c00486ab12c6 0xc044b946d18026) (w 0xef459585bb0da2 0x3c00480130e1e 0x1a5a355c6ab12c6 0x7fe0ff81f904ca)) (q (w 0xcb219dc33b05b1 0x292234bc95f1aae 0x35da368c4030d16 0x17a454c886b0dce) (w 0x1d8e39e85308e1f 0xd143b4c66312c5 0xd2c41e476d8696 0x1eee18786628f6b))) (q (q (w 0x144a3f4c5a91851 0x11d430747eb8b1a 0x218e3a8819090c3 0x1acc3a18ba30d95) (w 0x1a5a43bc6850c8e 0x7f41b4837506f2 0x2bca34bc1f9001e 0xf1c06f887f8eda)) (q (w 0x1da40048013001e 0x7fc49e4769861e 0x13cc33341ff8c8a 0x2bcc18786c503fe) (w 0x3c00b896f0ae6 0x1da44c680090026 0x2ac45998b8e8ccf 0x24f4342875d1182))))) (q (q (q (q (w 0x15cc33387391072 0x263400b86c512de 0x4c0048af30ed2 0x183a333c369001e) (w 0x22462e688818afa 0x2f943a883d707aa 0x14cc138873d0322 0x173430c419189d6)) (q (w 0x1cec0c843d788a6 0xe9435589770cce 0x64613282710ed2 0x99639f88171151) (w 0x263438d819112e6 0x1da4362873b03fe 0x3c009800915e6 0x24f439c81fe874b))) (q (q (w 0x1cec1d2898a83ff 0x7fc1878ec91076 0x4c0048af30ed2 0x3f21d2c6c5001e) (w 0x4c4c583250e76 0x49c18781f90012 0x241d2885d0322 0x140230cc00f0026)) (q (w 0x32439c85730bfe 0x17e4192898b12de 0x22ac552861911f6 0x5c18781f90e7e) (w 0x1da40ff898d0e36 0xe9442e81910d8a 0x3c009800915e6 0xe961a58af28323)))) (q (q (q (w 0x20e22ffc71f0cf9 0xe9230cc739194a 0x199e00780130012 0x2418786191315) (w 0x6441c8800f0026 0x258c39f88ab14b6 0x2bcc4b7871f0cce 0x186600780130012)) (q (w 0xea4333ca6f1d31 0x262c39f88bd1152 0xc3c0fd861906d2 0x24579896f0e3e) (w 0x263230cc00f0026 0x2bcc30c867d8eda 0x186600780130012 0x4c004866515e5))) (q (q (w 0x3a46ac4751801e 0x1da60fc88fb01be 0x186415dc58d0575 0x1da435589770ea2) (w 0x1cec36a46198322 0x7fc764883b0d57 0x57c30c89730452 0x2457986c50322)) (q (w 0x18da0c8c00f0026 0x2bcc0c8888d068a 0x64600780130012 0x39620ffc34b10c9) (w 0x4845954619822a 0x1d4621986208dab 0x18623b4c56f0da1 0x115c228844b074a))))))) (q (q (q (q (q (q (w 0x354001476d8322 0x1cdc28b40038196 0xd1457948a38a66 0xb7c2f98510915f) (w 0x312c1f245f38a66 0x256410a8ac10c6a 0xb1c3048a891a12 0x22a45378aaf0b52)) (q (w 0x1b142f9883b0e7e 0xff41fd83f907fe 0x193c359873d0752 0x2bcc3c288590e36) (w 0x11443b68c731a32 0xfee0c8844b08ae 0x20ec2f9ca891071 0x21641fd873b0e72))) (q (q (w 0x1db46398af30f0a 0x644225845708a2 0x20ec2f9885887f7 0x2bcc39d87350e72) (w 0xce43268b9e8be7 0x17cc304c3051832 0x1db46398d1907f6 0x644225845708a2)) (q (w 0x3ac21fdc73d0752 0xc1459587170e82 0x21941fe83ff0242 0xfec16d873d022a) (w 0x64422b844b08a2 0x1d0c3ce88aa8be7 0x20e4742873f0aca 0x1ce4579883b10b2)))) (q (q (q (w 0x17cc38c873b0e6a 0x115c36283fb05b6 0xfee0c8844b08a2 0x223408a88af10c9) (w 0x16ec36a43fb87f6 0x193604f83848be7 0x1e761f4884d07dd 0x1c6c3a183fb1649)) (q (w 0x14cc28848e395e6 0xb6c41d873b124b 0x238c2aa83310ae6 0xe4c1c88859002e) (w 0x31cc1fe83f906d2 0x112c22b84510eda 0x2d5c68448e38322 0x24be36286450cb6))) (q (q (w 0x196c49787391a11 0x199e33388a8925f 0x1c6c497893d8e7e 0x11441fc83ff10b2) (w 0xfec0c8844b08ae 0xe4639492f95e6 0x112c22b84510eda 0x2c6a3b6c92f0322)) (q (w 0x1db416d85f307f6 0x64422b844b08a2 0xd34753883685b7 0x342441d884910ca) (w 0x193c39f85090e3e 0x11442258af311c6 0x2c2c0c8845707f2 0x186216dc2db119a))))) (q (q (q (q (w 0x2bcc16d888d068a 0x644225845108ae 0xfee2b285e485b7 0x15542b68d570a31) (w 0x1c9475a45f38e76 0x18d414784a28c33 0xc6c680428f8532 0x293c52d8c4f0c4e)) (q (w 0xa66203872d154a 0x38aa143c28719d1 0x147c73644a38d66 0x294c33286b3184e) (w 0x36fc4548a6f161e 0x8a442c851f8e86 0x114416d8d2115e6 0x8a60c884570896))) (q (q (w 0xdbc1bf8b0915ad 0x1faa3b6c5750ac2 0x1cec16a47eb8a72 0x20de2e6805085ab) (w 0x28e2292c6ef0a49 0x3732471c0ab0e4a 0xdfc3ac492f8e76 0x22624adc7e518ae)) (q (w 0x2bda44cc78709ae 0x257637786ed0dce 0xdbc1bf8b090fc9 0x29f43b6809292db) (w 0x296c34287430f4e 0x226c4548a6f1156 0x25743ab476d9162 0x374076885c92e3)))) (q (q (q (w 0x41c088885c930f 0x169e07885a69323 0x265e1928111130d 0x24c1178ed51419) (w 0x22ac4948a5b0736 0x197c5628e2f0ae6 0x2d145038a110e86 0x27d44b98bdd00d6)) (q (w 0x265c1b483051c5a 0x84c4c849979322 0x242419f89b1132e 0x21724cbc0ff0696) (w 0x300a4cdc06500d6 0x1e5418e86f10dee 0x198439f46f18e4a 0x293c13784fe8f2b))) (q (q (w 0x90a137c729154a 0x17ba121c05900aa 0x2f6a4cec4b90ad2 0x1284057499f806e) (w 0x27f60ee89c38172 0x2a5a171c2e30709 0x2a517c5b10962 0x29262cb858513fa)) (q (w 0x2bfa526c5891b49 0x5da534ce4f0fa2 0x572535c0bf018a 0x1a343ae4a758a9e) (w 0x15b473d4a7b86fe 0x1042540c1b70e36 0xbd412b445f88be 0x1fae07587ea950b)))))) (q (q (q (q (q (w 0x4e428a802b13e5 0x76c2c687eb1bc2 0x2a4608a8a1093e7 0x14cc28a8c5b15b5) (w 0x2a8e27887370afa 0x377a556c5b31a79 0x12762a5849d08ea 0x377a55cc57d1bbd)) (q (w 0x2a256cc4d3099a 0x257430c42c5858a 0x44c084888c8c33 0x2b96161827492bb) (w 0x24fa573c10f127d 0x2bde2dd8aed8242 0x21ca573cae711fd 0x1407d4b119872))) (q (q (w 0x2c4e0ee8d5a81f7 0x2c8626584d11bbd 0x183a592cb9317e9 0x2d1663a8ddb19be) (w 0x183c30a85cd1641 0x14e402d88fe968f 0x16a45c5860f0886 0x15f439f875f1166)) (q (w 0x135c590842711be 0x4044df871b095e 0xa5c5724b498a3a 0x1b8e1b086e50dc6) (w 0x195401e8b49135d 0xfb41f783a90dc6 0x26f44db895f05ea 0x1c6c49e4ae59a32)))) (q (q (q (w 0x2d2628e8101137e 0x65c02584a1014d 0x12b42d485c7127e 0xb741798ac106c6) (w 0x257c1f683e90592 0x3284308404b895e 0x29c2d48184814f 0xb24179836911be)) (q (w 0xea41f683e90096 0x26ec4d68ec71692 0x147408089bf15ca 0x229a025cd19137a) (w 0x61649f80a78b8e 0x26fc38d804b03aa 0x12e4de851d0202 0x1c6c76382651375))) (q (q (w 0x1e1c28e8101137e 0x2ae2025c9bd0096 0x14cc5a38c75149a 0x3b7c215844086c7) (w 0xf82572c4fd1573 0xc2c3d143e18762 0xc2e1ec83df0e7a 0x1a2463582790515)) (q (w 0x1d4454342798e3a 0x22ec4608b0f10f2 0x2d2c67543df8c2e 0x13846b047518bce) (w 0x17925a3c5650e4a 0x1c942b28b4996be 0x11ee23d83e69697 0xb3633482cd0d9d))))) (q (q (q (q (w 0x2992367c6f31a65 0x17c2171cc6905c6 0x377a2f8c2e50f62 0x2572149c7370526) (w 0xb124aecaa7082e 0x45408042c58956 0x2d3609081008957 0x2d5e02d8c391169)) (q (w 0x237c47f8e2f033a 0x12ac4d789211d1e 0x19542c58593099a 0x4540f68cfe833b) (w 0x1ddc4d489ad099e 0x26bc3738599114a 0x29bc5858e2f0e7e 0x16ec2f2886710d6))) (q (q (w 0x19542aa84af12be 0x4040ce89b30302 0x6745a6893e833b 0x26a40dc8d7e833b) (w 0x257c26d84d91972 0x24841108555095e 0x37dc23a8ddf0b0e 0x19540ce8d751366)) (q (w 0x15542578dd48957 0x23fc0d98df70442 0x24846ba89b30956 0x11d40ce8ddf0b0e) (w 0x12ae0d98d7e833b 0x65e1f2864d032d 0x257c40d82f3077a 0x24fc2678ddf0a9e)))) (q (q (q (w 0x6f40d3892111be 0x12740938eed0366 0x19546bf819908ea 0x12bc0ce89bf0e36) (w 0x16ec57344db8aaa 0x1cfc459886f0bca 0x6744df871b0caa 0x136e26d8555095e)) (q (w 0x1394215842507e5 0x16c28185010886 0x26bc08a88ff1d1e 0xd8c5a288df0a86) (w 0x17ec30184d71642 0x2e2c26d89b30c02 0x1cfc45588b3154a 0x12742aa84af136e))) (q (q (w 0x19540ce89bf0e36 0xea41f589a889b7 0x324c74c836913ca 0x29ec58c86cd0592) (w 0x26bc49086d11952 0x26ac2a1857d0b02 0x195438d8555095e 0x29bc4558a5b154a)) (q (w 0x36fc458889b1152 0x6744df84db1376 0x26a21f5c6030c02 0xb5c36683a91262) (w 0x324c4d68e9906d2 0x180c1f58ad911be 0x19542aa84af0c02 0x22c444d88a914de)))))))) (q (q (q (q (q (q (w 0x26fc26d89bb1b7e 0x13ac3b142d7833a 0x13646a484530b3a 0x136c23a849d05ae) (w 0x69c57642d7833a 0x114c2ce853511fe 0x17ec4d984d91afe 0x155425784db05ae)) (q (w 0x6744df871b08ea 0x15f459042d78caa 0x1b341658e8c87d7 0x32a446f8c270d16) (w 0x248456c89bb135a 0x26cc2c6857d07d6 0x226c3d3828512ca 0x22c452d8a6f10de))) (q (q (w 0x1cfc45588a91166 0x3b244d787431926 0x1c6c32a82d71362 0x26dc4d5819d137e) (w 0x6764de8555095e 0x18f2165c4f30bfd 0x175c6ef42d79632 0x46444643eb8baa)) (q (w 0x12763c185f088eb 0x136e2dd81a70bd9 0x1a52272c4491c61 0x2c2c71744f385f2) (w 0x150e32f85e910d6 0x153e2db84b10bc9 0x29bc3ab8f13155d 0x22ac454835914b6)))) (q (q (q (w 0x1d0c39f875f1926 0x3545a984fe8b0f 0x16761d4875e8b27 0x19b44ae849f1351) (w 0x17565c1849f9376 0x22f42b38cf9135d 0x340c0ee8ebf1242 0x9412a80b9041e)) (q (w 0x46c44680691cba 0x1eaa012c55512be 0x15b44df8783159e 0x175e2aa895f0ace) (w 0x33fc1f2859d137d 0x175c49081dd070a 0x257c40d8025045e 0x3c62012c2f9024e))) (q (q (w 0x24422cec56509c2 0x36a2ebc2f90f0e 0x16bc56b40db81de 0x78c17c80b88b5f) (w 0x17ee2dd8e828be3 0x35ea2ffc0f51b89 0x165c38c89210366 0x1b7a300c5551c06)) (q (w 0x298c17a8a7f0cda 0x206c776871b0e3a 0x1acc4358b0b0e7e 0x69c38785e9135a) (w 0xfac6ef893f0952 0x45447f84eb0c02 0x15542d489bd0caa 0x377a254c54b033a))))) (q (q (q (q (w 0x12a44d985d10b12 0x105414644a98a96 0x17342e88ddf0a97 0x180e254851312be) (w 0x105408fc11f08e9 0x189a23ac51309ca 0x2b5c348875904fe 0x17a45308cfd0ab2)) (q (w 0xfac49f81a70762 0x21bc55782ad08ea 0x22cc5278a5b14de 0x1cfc3af88ab1152) (w 0x26d43a186031366 0x1ccc39b8401137e 0x12a428a85130e32 0x13ac4db89ab0b52))) (q (q (w 0x26f432a811511fe 0x2b5c3488cd684ff 0xec467e85e90ab2 0x293c537886f0766) (w 0x22cc3a1875f14c2 0x26fc4da88ab1152 0x1ccc39b84010e7e 0x26ac28a85130e32)) (q (w 0x26f432a84eb136e 0x45447f81a70b76 0xa3620b828c87d7 0x1cfc38c8a630a2e) (w 0x11d632a84eb12be 0xd340d985d5131d 0x298c4df85991242 0x26f408a88ff0e36)))) (q (q (q (w 0x130424f44a98aaa 0x26fc2cc89210956 0x155408a88ff0caa 0x16ec08f893e893f) (w 0x19b436f86b1155e 0x3a82255c9b305ee 0x3a6434585ad0542 0x26ec4d68c29028a)) (q (w 0x1e9c34182850956 0x263c46f849f1926 0x105c1a68d050a9e 0x23fc32a89b71356) (w 0x155420089bd022a 0xa864d984a9033a 0x7440e289e51351 0x6642f485bb127e))) (q (q (w 0x2e417c8eec838b 0x237c0158031038a 0x324c2008d05083a 0x26d43a18bf11376) (w 0x37ec0e88eec838b 0x17a42dd893f0142 0x16646fb89210366 0x107446f81c5137e)) (q (w 0x15540ce82a11a0a 0x29bc4558a5b0caa 0x22cc4378b8b1152 0x26cc23a88b11136) (w 0x10044de811511fe 0x7141f58aec838b 0x6cc2c341c59366 0xfae2dd8e0e8543)))))) (q (q (q (q (q (w 0x144c2aa849f95da 0x11d4459886f038a 0x26f408a88ff1366 0x228c20b811e838b) (w 0x1e1c4dd8bf1136a 0x296c3a181d518e2 0x26fc38d873f1156 0x26f432a84eb02b6)) (q (w 0x257c14688a2823f 0x8dc3bc428d89d6 0x185c347852d15ae 0x26dc4d5828d136a) (w 0x22a45378b0f0e86 0x56c4df871b0e7e 0xa364de865509d6 0x1b8417a830b19e9))) (q (q (w 0x1ac44d6878706c6 0x24fc14685c1155e 0x26a43d38683023e 0xdbc1bf8a5b14de) (w 0x324c45588a913ca 0x1c6c32a895f0e7e 0x24844de815b137e 0x15f46ef84eb090a)) (q (w 0x7142aa819d0b1a 0x18340f48eec823f 0x10fc02d84af11be 0x1cfc4598b8b0882) (w 0x144c0b584010842 0x26fc38d811f0a2a 0x23fc27581c502b6 0x9fc4de8655022a)))) (q (q (q (w 0x257c2a58512823f 0x2bdc300415b823e 0x47c0ad85891366 0x195408a88ff09d6) (w 0x21bc24f411f937a 0x26fc38d873f1166 0x15542c485951366 0x26f432a811511fe)) (q (w 0x17a40df82a082b7 0x1c6c39f88b310de 0x7160f487f8833b 0x17fa13fc7871499) (w 0x1db439f428d8246 0x9fc185c9bb0543 0x23fc4db89ab1dda 0x26fc49089b50caa))) (q (q (w 0xa4c531828d025a 0x45422684eb0892 0x9fe4de811f017e 0x19544db89ab0615) (w 0x4b44df8921136a 0xa4c531828d017e 0x26f422684eb0892 0x1d62185c11f022a)) (q (w 0x3afc0b483691982 0x1a0c18587870d46 0xd432a895f0906 0x316c38186fd005a) (w 0x26fc3a1815b15b6 0x7540ac881b025a 0x9fc08a88ff1dda 0x11241498a63051a))))) (q (q (w 0x2fc4de844d09d6 0x1db46df4169823e 0x26dc4d584d11376 0x248409689bf02d2) (w 0x13ac14989b5051a 0x11244de8655022a 0x4b608f80bf089a 0x26fc0b4c56d0339)) (q (w 0x22344908c5b0e66 0x26cc57b81230bfe 0x26dc0ad80bf025a 0x195408a88ff09d6) (w 0x96c11f137a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14942245541958624911366),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,12101532525202183069701),(15,812186592599971418776158175302),(18,180357251281326635435971398464616649398883968591757337),(28,16980385985),(30,6235476935654773530676),(32,19948973304261589441044484),(37,8560302666232342700084),(38,113260906135695),(39,8265100717857529208985),(40,9076798002144061571207),(48,77379554463065167384281233),(55,1139534413736255640),(57,1139534413736116308),(58,954862087519273109),(59,1843241),(69,9445872508950931841197),(70,436884902009806879),(71,1720442135448510495),(72,47522051017481406482645614444041871364),(73,14020088513050473963580),(76,4219216619733235869011128433573952),(77,13134604257418583777365),(82,139102516093015),(83,66528238821407),(85,16979255381),(86,37782141889192951520952351),(93,508962289538809894),(94,1153060609405583580),(96,9445872500154771898583),(97,58337533764408135539343493),(99,1720443782971269151),(102,1026939476591943827),(109,73752444949314401802985605),(111,12886237208),(125,6641530511650192507015),(127,11275280449),(128,1139528365549494324),(129,761166618121920597),(143,7969961830872480120884),(150,7969961830874158104628),(151,1376296),(152,604181237950603200797040853126),(153,1139536064345866327),(161,32038674249289998237229062),(162,13577312605488242499632),(166,4612122915425703338009),(167,117657945423925),(168,1026938374059794518),(169,76471679389624492671361171),(170,12101532542244747419653),(177,4259926914285942550046510957856204478539399199),(180,2535600813986337444475781106606105),(181,1103503968993730758),(190,8117414157133615939717),(194,6641539501804801941556),(196,5760439563852157033776580529463316),(197,9335034403677772824780),(200,1335409),(201,68007944125088694094856325),(202,1157564208629350464),(203,36889991858555333887445759131617804433),(206,2535600813986337444475783791149081),(225,8412471989218493407262),(226,68009752068145200797679752),(228,1891562427138105370),(233,954842291477094409),(245,116558500888606),(247,32038858743756181790359570),(248,287231409033704604446746714132),(249,206716307046453),(250,1098994319703179412),(251,6678482549341814923397),(255,5608467797629438206017),(258,1657456611449176161),(259,10773132750418941878276),(260,10773348923201055662084),(261,4612077878328240087065),(272,116560313131125),(273,1720437186572705854),(274,1026915284316102788),(275,1026919682362613892),(276,80273342496881),(278,1324083581899038726),(282,1531279404817883156),(283,1612345847780466735),(285,1008898683628757088),(286,108210962374533060286029861),(287,9298167940976408625307),(288,1031441424804364421),(289,1022569908136987775326440595465),(290,10268639318),(291,454914145738465321),(292,3449191),(296,522465391235596308),(297,125355600846953),(303,77378373745318368619258009),(304,1769972931565568044),(306,544999334170394711),(308,563012082338553941),(311,126034354072506568653963300),(313,123625283020400502434316292),(314,102266259734690),(316,13578406986245611495469),(323,9003042556542897758381),(325,13134604260167631282212),(326,7933059317382320922676),(327,4949474988141426546028659145416852),(332,1032479775680835256241130979381),(336,2535600817008984075443578308411421),(337,10551960975468025610271),(343,1932165742687141920),(344,124825649438156246720233486),(346,860289795288826018),(348,8560320691626036068485),(349,1013428127954018461),(350,1139540463197888669),(351,9445818463007429484711),(354,131402243891334),(355,609133602681357510002217107588),(357,37783396443447943907213332),(358,13577312604387119833129),(361,1612349146718314534),(362,8117526774614708363417),(363,59485244981181348125899172907474960428),(365,968354193227153521),(367,9076811516241478590662),(369,9445602249538553487505),(373,9003056068993060839629),(382,169882734673982),(384,7584071767),(385,2150175605558518084890695901233196),(392,4464634545523873529943),(393,1032478869281591418403330236437),(396,77380587377125211902304409),(399,633899657944414607843815456943),(400,64381978300462753186365464),(401,12101555061892823228486),(402,103366241058964),(407,105561169666073),(408,4361203391989789400602839052197981),(410,3547423),(411,846776246755074181),(413,262462633281657466569179332624),(424,37783211921961261162004511),(426,1080969471806218304),(430,262470492037476332790507159556),(431,130870721258093759498174490),(434,626471413245598849251845357727),(437,9334867748498441519252),(440,13134604256868827963477),(450,869298643609600157),(451,7896071221203576725568),(454,633901773675301922482066571421),(459,307042076882518952194490089516),(461,851279847053607069),(464,111225344864161882050142253),(465,207263780839455),(466,657599221734055961),(469,1819512527936544812),(479,869299742987010207),(480,105014904504479),(485,4612122915425703477313),(489,59155351767262780600931854200850915426),(491,9076811514592211148934),(495,115154464458373869125541969),(496,20771337599839837449923813438516461599),(497,1860047126223577158),(501,1585320401322631193),(504,548888),(505,32039855016569794759639046),(506,188022797295683),(508,887298196832829572),(509,12987070831177568526416),(510,950348591616016516),(511,124804368744580),(517,9335047910074916995096),(518,881516070503235683983752314957),(520,11953940565911115702276),(524,604169449632333145829630550077),(525,116561924366468),(526,125358017388676),(527,125358554259588),(532,1720443783441145927),(535,13826056326),(536,83570937307177),(538,7969808679346279424133),(541,529891535785952985963042111634),(547,15053020595190753755202),(549,923326993851793540),(551,436884901539864605),(552,932334193106534532),(554,132506789388513),(555,986377388634980484),(556,14094852772111974023247),(557,563003284097769503),(559,11953940565911451246596),(564,13429734148748914237484),(565,703177750449056501326776868884),(567,12987070831177568362525),(568,15385147562957692182545),(569,1080947481573662744),(571,1026926276277772352),(573,77380144655278989490151586),(576,139102516437079),(579,13209345994634998440004),(582,84120693366871),(584,2251609936497299083896645445173292),(585,8377581055865370199753447348756550),(587,116558702747783),(588,129661352860747545828704270),(590,9335137994714264248482),(593,1612350795985731671),(594,6494033129601170997381),(595,22951977047),(598,37783101322570959992520752),(601,1098977826827509908),(603,123314603042287727034376258),(607,64079746868077093224218708),(612,2271892347914856037619194541916176),(621,1585320400517324825),(628,22951944211),(633,77380144655278989489971345),(634,9445872513900143747260),(636,7584014367),(640,1531274456545656852),(643,2515281262251981731506388558430236),(644,206716307046501),(646,1873515038850056200),(649,990910679573102740),(653,6678284371163511169053),(655,68727597834327),(656,1860048775491018822),(658,188024743452742),(660,108211478923908868393852998),(662,4095582550115855319084),(663,1098981675319214200),(673,36573732722546268940443680),(675,1026904286045216792),(676,125358352932996),(680,1085491218207809695),(683,123314344747336099095494722),(700,9334867736401463705624),(701,27716755543),(703,1139533859148005463),(707,20771641892935481852017450662402359324),(711,689131016330182742),(713,462803294968578416237203847415894313705478),(718,4612122915425703157785),(720,1135030266232471708),(722,1477237858623922246),(723,959370086871089305),(727,17614238573113873849913672600012554271),(732,12986944721041146249247),(741,2150173131189928875084353894891550),(747,8892402629996791210129),(749,2150170653798176453410861072367660),(757,1134991227730559100),(760,72845455346594921403482248),(761,527425932573040667241065750621),(763,4612077876679644028959),(764,117110136397977),(765,4464634545523403251741),(767,7859123709654858776628),(770,4464580494630958309396),(772,633899658054901407606692454562),(780,37782916828106975731163218),(786,13134604255219358924836),(788,14027382918),(789,139102516584605),(792,1062977070777794724),(795,1335320),(800,77379554359460933263442077),(817,139101174259764),(819,207266331369534),(824,210564597842021),(827,25703686245),(828,25636462686),(829,876630),(830,89618520154137),(831,4612231017761356972126),(832,11275280409),(835,279807395833728110513388732462),(841,954847242635739220),(843,9002970464309477908541),(852,633901772789696058665725083805),(853,117110136397852),(854,14429962403),(855,633901471333153050184327233708),(865,16040706222),(867,12885336089),(871,115154464449364470646071364),(874,968354193227153438),(876,8301994206003068993669),(877,37783101282034715055530016),(881,633898146454972586095898132642),(884,309521886338924840859684020249),(888,37782326446705681499455508),(892,15790962430028167135282),(895,9445872506202622533789),(899,9039760383413524357277),(901,12986944723789992796192),(903,36574064795466442505682976),(919,122106083114104110040383540),(931,14020088509751603200059),(936,2109610787560546410042549063647249),(942,1711436585126035516),(943,563016480854884414),(944,54709354136824269641654364),(948,114860497212373626771906637),(950,7646777942160676579838771293863965),(951,1153060608667254972),(953,9002880402216092672153),(954,227056533962839),(966,227054990139423),(967,1751936540138848260),(968,869298093987987615),(969,1787965337157812228),(970,1693419988130242601),(971,1751958533056086060),(972,1842008532686258180),(973,7221379653189542463486212480466964),(974,9445602263833949544608),(975,35062427851553545898213396),(976,954849988797194324),(977,77380329122719726585659560),(978,3547445),(979,1711436585998581852),(980,10200981545),(981,633901773675301922483341738146),(984,1139516821281816738),(986,7084207323526202335257),(987,3547417),(988,1134986279256858705),(989,139101174407331),(990,76472970819351584565772492),(991,3547421),(992,9445818439364506828960),(993,131951059804241),(994,55531511930965),(996,3252517),(998,3252519),(1000,3350823),(1001,9261364533069014925476),(1002,9335137974922249576610),(1003,1720443782971244575),(1004,12684894363),(1005,114852565098911130903347229),(1006,14352044320389790793794),(1007,14499618272979467206722),(1008,5192923329947888899567644306800796),(1009,1819512527466643500),(1010,1842030525603495980),(1011,124809201172684),(1012,210021687206001),(1013,1013427027301343385),(1014,1153060608667254963),(1015,3350833),(1016,14942340130748496445506),(1018,563012082606784560),(1019,8892168410377017901201),(1022,3252537),(1024,3350841),(1025,279807698323500492044639010848),(1026,124826092304153396034289690),(1027,262462633392378466706752110620),(1029,3350845),(1031,61147003104702867600267799411873644610),(1033,193520556302353),(1034,9445872513900143747292),(1035,227056735289431),(1036,5131922579947303091869184766943368),(1037,12080971928),(1039,3252549),(1040,2990405),(1043,954868682239672345),(1044,125355601207437),(1045,17614319690372888063741565640496234533),(1046,126035018123768025208995866),(1047,15301804137),(1048,14610298737421724516418),(1049,9445746381771072995481),(1050,80273342496875),(1051,74357239927539943622721671),(1052,1026900988382969956),(1053,954843394345042004),(1054,864771401797632064),(1055,210014103412795),(1057,1135011022027219100),(1058,12544348967910376710169),(1060,968391031027835033),(1062,105015844151461),(1064,135802303979668),(1066,3514711),(1068,1134987379439861884),(1069,1080944183911415920),(1070,963850593599782998),(1072,77379554490087315038904480),(1073,76171403532804073046098083),(1074,684627416702812184),(1079,3514721),(1080,1008886589873487968),(1083,563012082606768176),(1084,3449189),(1085,3481957),(1087,9334786668309637005337),(1088,77379554490088964776173728),(1090,7969952822025031950489),(1091,3481959),(1093,277331515939669825596911108140),(1094,810728206269186100),(1095,1878069770868924493),(1096,77379554476576516559511712),(1097,657604719426961424),(1100,8892344074404938391697),(1101,3481969),(1102,972894627433259077),(1103,116561924366485),(1104,1085495066498506915),(1107,66528238878807),(1110,196819360079910),(1111,657599221733957657),(1115,9335016377178527531072),(1116,9335151509363181977757),(1118,16443228326),(1119,105563385004096),(1123,9298023808193663434908),(1124,73752887527039391577047177),(1133,119860593524856),(1134,309518561091926601535249137708),(1137,65978550116437),(1142,6678284371163511267413),(1143,2150173130585465956269840052797468),(1148,197370525392990),(1150,8855193843688987762712),(1153,815235655193903188),(1154,108312768225412),(1165,1085498916937015470),(1166,10268737656),(1167,102763306875732796166021140),(1170,73752777022235678772707524),(1175,8117553797861740028052),(1180,58337607564905675761115289),(1182,4612231017761558298686),(1186,1031423832416747653),(1192,4612231011162609066013),(1196,1031430430090764457),(1197,37363872916020383205422857533858124810202204454941),(1200,1720435537103675423),(1203,74357129233564152391909575),(1204,1031423831812808851),(1205,125358553636981),(1206,556765430383690311989055024480703474016285),(1208,940872213068883037126799360085),(1210,7121258459652959781012),(1212,7969754636150751002757),(1213,954846692007116865),(1214,1612355194434920486),(1215,954846692007116853),(1216,7748514366741540756574026067214458),(1217,8120721461),(1219,7896021699202881994838),(1221,134153036390452),(1224,117658012909654),(1225,1261025489527668753),(1226,14648255077280830210052),(1227,117655865049153),(1229,7895967656007152246870),(1230,1585335794821341216),(1231,990910679572848773),(1232,933444573054567718107344601165),(1233,15385327715191540777061),(1238,131953475838004),(1244,7584096343),(1249,7637744768020833730696),(1255,68916889154720540321357977),(1259,9335137996365948010692),(1260,1098977826223325317),(1262,1139510222869659781),(1263,1026937271394050132),(1265,8855464092651978825812),(1267,138553766912117),(1269,77380144799411771899838671),(1271,12544348966810663755796),(1273,604182749218571692675985252500),(1278,62569032400989367489888392),(1285,1585320400316006429),(1291,1612356293946572838),(1296,1860048775491076134),(1301,864774699459543081),(1303,436896997912920096),(1305,9334921801041160978575),(1309,188022797295698),(1310,34155364430349063996833823),(1311,99517413433477),(1312,846776247090651269),(1313,210015110283326),(1314,9445602263833278513314),(1315,309520072655047512638869700640),(1316,4482939943200919493154118489407621),(1317,210013029818430),(1318,77380144799408472895103136),(1319,3416421),(1320,2353039321721917269672125079879748),(1321,3383639),(1322,1544791852162007108),(1323,3837346153530684653576),(1324,9003038032051945513128),(1325,3416445),(1326,3121505),(1327,309521886338974382107604516896),(1328,37783433323428041827393568),(1329,125356406153333),(1330,9445602263832338890897),(1331,544759509646406076895413289100),(1332,487302462271839712901214072402293907849222),(1333,846764701413171340),(1334,1004407728653672552),(1335,3383679),(1336,3137917),(1337,37783211921961260960677919),(1338,995397782834733202),(1339,3121521),(1340,37783212016548400826384464),(1341,14020088508101261893661),(1342,13909394532861196697679),(1344,4612231011163414175761),(1345,134702322122872),(1346,8892375584755768672420),(1347,1612349146718314566),(1348,563016481458921557),(1349,563012082606669862),(1350,7121294492298605027490),(1351,725145517147291678),(1352,138548733771862),(1353,869283245211238424),(1354,1031423832416821381),(1355,3579091736498750930976),(1356,4501501003276764282912),(1357,4058720597062372016160),(1358,9335065917328211706009),(1359,55531646148646),(1360,210013029621791),(1361,567044548150699784109613613208),(1362,3416405),(1363,98966248038465),(1364,1008928926910234782),(1365,29319919527919614859722784),(1366,37783211944482009554321440),(1367,210015110414430),(1368,3449173),(1369,9445818439365111021737),(1370,8120885333),(1371,8117540287063797440665),(1372,8296317647994511975608708990410760),(1373,1026943868463816800),(1374,37783433377478384651042854),(1375,689132662241525788),(1376,869296994543542434),(1377,9445818439364976648352),(1378,6678284371163511226453),(1379,14130714927699797540944),(1380,689132664657707060),(1381,9445872508951536042172),(1382,139104663568468),(1384,9334921779597931872280),(1385,8855126288044705611828),(1386,869298644079460476),(1387,262470492037476332793191841836),(1389,810733705035423876),(1390,1098995419684708499),(1391,210013029638203),(1392,58337349278957948676317332),(1393,8117436686676624883865),(1394,8296317647994807200075082008535048),(1396,1153060607123431581),(1397,633901773675207332047424340128),(1398,118209580007454),(1399,134153036538004),(1400,563003283292282909),(1401,80273342496888),(1402,9445872508949925167261),(1403,968372882441494580),(1404,1720510308726587443),(1405,8855464059666629992472),(1406,279807698175895012607363776544),(1407,15053034108739421585474),(1408,77380587377115861690359832),(1409,77380144848956864553672879),(1410,7822144650911939199040),(1411,7895931627206777421888),(1412,115465993126336620609208367),(1413,3449209),(1414,4612231011162743357471),(1415,3383655),(1416,1589788262325714952),(1417,9445818439364976550033),(1418,9335052421375286984858),(1419,77380587521269540660576461),(1421,210014304976958),(1422,7748189990479801147633632612286495),(1423,8117526774614708363397),(1425,9335137974920974426265),(1426,14056873898312282120217),(1427,227055460081726),(1428,7969862734086948462728),(1429,711649014467035166),(1430,118207768723486),(1431,77380587539282836839481501),(1432,9445872482559699689625),(1433,4612231011163079073852),(1434,1711436584387518493),(1435,1711436585662906428),(1436,1711436585663037500),(1437,869298093920936096),(1438,7969714102104837128325),(1439,1540284404713799750),(1440,3579091739248268337184),(1441,3449175),(1443,37782510954693660795731988),(1444,309521886338924840862301683772),(1445,37783433305411993446514748),(1447,31435650401713008331194376),(1448,12987070831177568526368),(1449,32039670540121858879045636),(1450,1135024764445753439),(1451,1697874653382606865),(1452,7047219239443092963360),(1453,1139514621721690274),(1454,4612122919272450531357),(1456,131955623321684),(1457,63145550647122476797166260155119534116),(1458,117658348167263),(1459,1535784652907249672),(1460,1139531116677685405),(1461,119688268305299409180672066),(1462,9335137994714465509540),(1463,4612208489316315996220),(1464,139100368904339),(1465,139100368904325),(1466,12544308442110800461844),(1467,76473450488728050480783522),(1470,1085491218207752349),(1471,1026926273861558336),(1472,77380587593326032837787810),(1474,309521886338924840862301519904),(1475,1544788004811014176),(1476,114852565098911132782436397),(1477,3514697),(1478,1008890435613745239),(1481,3121493),(1483,940937193163764738970586939412),(1485,114852565098911131373248581),(1486,1531305793096949828),(1487,134153036538020),(1488,3547433),(1490,14020592917858611003484),(1491,1099004215777730733),(1492,77378373745324965554774164),(1493,63145550647122476797166260155119796292),(1495,9445872506201683009693),(1496,1032498818955718821412696924228),(1497,15385147558010427047996),(1498,98962489376809),(1499,7221142000137944994869303342424100),(1500,1098981675319574661),(1502,4612068869480053448724),(1503,3481929),(1505,66497856775238581711151237),(1506,1878051627853185044),(1507,6493974569610130817105),(1508,864776896871931929),(1509,1535745066797269000),(1510,869299192425062449),(1511,12986944728738130296861),(1514,7121298999746992791697),(1515,106115690856478),(1516,9335137974922786513058),(1518,125906229338245),(1519,564567155771003225575670390932),(1520,27716730967),(1521,4464634540575400058962),(1523,58337681405932862709162129),(1526,188022327492639),(1527,66498779238544706290983045),(1529,14020088513050473570349),(1530,12544240884268098887705),(1531,869298644079460514),(1532,623995531359238162279860240532),(1534,9002984003701568995476),(1536,1720442133703827487),(1538,9445872482558760181905),(1539,77380587534779238151790760),(1540,22951944223),(1541,633901773564495342406030581917),(1542,77378373754332164943773841),(1544,954848893111279748),(1546,12101573076290661130248),(1547,869296994543485073),(1549,9335097462319832473769),(1550,869291495843684413),(1551,37783211899442161231568916),(1552,7969952794534355206277),(1553,210013231210558),(1554,307042076661112988414421516332),(1555,210014909112414),(1556,210015110439006),(1557,3137895),(1558,4612122919274463871008),(1560,1139532216055480440),(1561,2150128559605231334346751075393563),(1562,196271215091806),(1566,14429388830),(1567,3121509),(1568,13171538285660035973180),(1569,105563384447006),(1570,9076811514592278274246),(1571,107606942200102011332231188),(1572,14429487224),(1574,12544308441011691626564),(1575,1531279404348096532),(1576,197368176328774),(1577,1720437186371412047),(1578,1585320401255530525),(1579,309519165997544756919495245870),(1580,287231409033736142290602426388),(1581,9003002018649834406021),(1582,12987016787981905371153),(1583,954868682239672373),(1584,73752444805181622010978437),(1585,562997787881807901),(1586,196820165500998),(1587,87421443145848),(1588,9445602257235269124253),(1589,1657391190910009392),(1590,1612356294147899462),(1592,77379554463065167451390111),(1594,77380144799408473029337248),(1595,103912238424156),(1596,1612350795985731622),(1597,1134991228535865468),(1599,210013365452862),(1600,1139510222534189209),(1602,15975173134796821102623),(1603,7121298999746992775313),(1604,118210385412126),(1605,8781442908838572581009),(1607,9445818439364976591008),(1608,14130629332913497563162),(1609,563016480854868028),(1610,13134644792564009181252),(1613,544999333566275615),(1614,1711506404651393084),(1617,4612231011162609123357),(1618,1711436585461653564),(1619,4464634536727109402656),(1620,14020088509750529450013),(1622,72846082459336082153635976),(1623,1711436585461653596),(1626,27649843301),(1627,1013429776952729720),(1628,9335137974920974377105),(1629,210014908588079),(1630,6896281739058667973788143892611076),(1631,228706539700328),(1632,209465086214248),(1633,7969952809929397239961),(1634,103366240837765),(1635,103366240018453),(1636,4464634540575869681702),(1637,1932101420115869704),(1638,14020088513049668231213),(1640,13134604256868827963428),(1641,562997787680579615),(1642,139101174407316),(1643,13134604257418583777348),(1644,5645266702485080916033),(1646,980554900497293909559236362269),(1648,12101573076290526912520),(1650,139101174407332),(1653,12101532530699741241361),(1656,7859128224801036189853),(1657,131956697137257),(1658,1085473625552068770),(1659,134702322122836),(1660,9003002018100078477460),(1663,1139543209829220512),(1664,940942028867007175288410374204),(1665,108312969494662),(1667,1585320401322639391),(1669,4612231011163414446111),(1670,95507501216557454743404572),(1671,59156568563266547544185103954687098884),(1672,196819964174423),(1674,851249057170784348),(1675,210014103388219),(1676,1843368),(1678,2271899778577775274351287710793772),(1679,14020088509751603454037),(1680,981902380337037398),(1681,1153027620096835759),(1682,77378373745327714468077713),(1683,31435650401713008196976648),(1684,1711471770639171676),(1685,12544308438262912557124),(1686,8412674663849263308932),(1688,117110941851805),(1690,73752887684684622807072900),(1691,5192871331931180512407868379775136),(1692,13577312605488242360365),(1693,1134993975838253151),(1695,37783211944482007742152735),(1696,57126357185280545155973151),(1698,14942340134597927993410),(1699,35062427860559644097486873),(1701,196825936961637),(1702,1720563079982882847),(1704,66800973678358627643179140),(1705,9445602263833278390417),(1706,196820165501015),(1707,959366236432547868),(1708,869294244891959444),(1710,72845455265533976401526924),(1714,66498484090639526938181777),(1715,8892344059559182352544),(1716,25300811863),(1717,13134644787616005505101),(1718,130307430326404),(1719,1324097326197047335),(1720,7674638256168252850309),(1724,8412724196295184293984),(1726,25233924212),(1727,36574286156395326885986336),(1729,307042983687519092713074475045),(1730,139100368904345),(1731,22952001623),(1732,1585320401456857105),(1733,1585320401456799761),(1734,111225344864161882049978405),(1735,188024743510103),(1736,1720563081526566943),(1737,563012082606784572),(1739,14020088509751603191861),(1741,11275280437),(1744,12544222866020157857817),(1745,9335137996365948010660),(1747,14161526950),(1749,11275534389),(1751,12987016787982039638033),(1753,3579091739247999860768),(1754,77380144857966263972503728),(1755,5192923329041194462796328870584482),(1756,107603142224867673034735684),(1758,4464634545523403767840),(1759,206716575621233),(1760,8449478080004806123673),(1761,436900846740570144),(1763,13577348635934931648592),(1764,1720437186371264543),(1765,299616552193190518949847236637),(1767,1107989973884584104),(1768,495453140192780367),(1771,4501514514074706370585),(1774,4501514514075646296096),(1775,981897982156111924),(1776,972865490711117959),(1777,309520072249205632218847215648),(1778,206716307144805),(1779,4501442454832206561312),(1780,9260702425849270878240),(1781,42540427918933105754469532497816829984),(1783,4501514520123631452240),(1784,1585329197751713884),(1785,1031444175731146949),(1788,12101573076290526978065),(1790,9445872513898264404125),(1791,1085493417432424617),(1794,12986944727638753157151),(1795,139101174407189),(1808,9445818463007429746864),(1810,15638233129),(1813,1612349146718290007),(1814,959366238378950809),(1815,206716307046485),(1818,1139527816666587289),(1820,125906229428372),(1821,25233924181),(1822,125906229469332),(1823,981901280825409620),(1824,9335065917328211648672),(1825,62644818754065449564341822666352230470),(1826,66528037494869),(1828,4612172460519766794272),(1829,9335137994716478775460),(1830,574468258824014910867908100249),(1831,108209708009452894366793734),(1832,4612181467719021535264),(1833,711647912471830561),(1834,9335137998564367016093),(1835,15385147560759206117436),(1836,981897982155882520),(1838,792726454291046533),(1839,14020088513049064284205),(1840,1585320401456848913),(1842,235851553103957),(1843,309521886338924840860489351197),(1845,188022595969055),(1846,22951944274),(1847,562997787881906207),(1848,1107991623152033961),(1849,117110136447109),(1850,8301994206003069091976),(1851,37783211944464413677051933),(1852,68727597703255),(1854,4320673239638349344212589275455592),(1855,13577312602188096593959),(1858,131956697145449),(1859,500916249433740747871160036878566971506754),(1861,107599010140684363212816420),(1862,262472003526792244406432153644),(1863,810733705034899477),(1865,1585320401457225760),(1866,14429388824),(1867,8053768216),(1868,210015110438974),(1869,1585329197751197713),(1870,32519705020853701596584455240803633361169395597356),(1871,131951663906902),(1874,138549136490620),(1875,125906699329705),(1876,972865490711109768),(1877,107598678058756990325727277),(1878,17614238568165740544017971682778382365),(1879,484602636411945350640765694272558122967138),(1881,108209708009454543634235398),(1884,6678405983748827086872),(1885,126035128804232467466305562),(1887,106115691282594),(1888,5608476799326570840088),(1891,1080962874736451636),(1892,66527433515093),(1894,9335137994713458876569),(1896,25300754514),(1901,27716673567),(1902,269902967459890680502558244892),(1910,105565196853273),(1912,5608467797629438206005),(1913,1720437185901502495),(1915,9335137974922853712048),(1921,10268639262),(1922,10671390840),(1923,702645112807268373),(1927,8859353118),(1933,1013431426018943123),(1935,9445746381769663594653),(1937,9002857884217955950761),(1938,79172890468361),(1939,83570937307189),(1941,13134824938198975479909),(1943,9076653866057613426775),(1944,9445872508951536099516),(1946,1008889887535661097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695201 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x298c0adcb6d1359 0x1c3c4358b0b0e7e 0xcc288855507d6 0x48456d893f006a) (w 0x57c40d811f09d6 0x5a44df87330366 0x23fc4de865515ee 0x248213fc9b7022a)) (q (w 0x9fe08f827f051a 0x377a006c00d01f5 0x237a07dc5cd0ba2 0x1c6c0e2873f16ae) (w 0x26fc01680270936 0x1cc08d82c70a62 0x66c40d8eed0e7a 0x23fc27584f712be))) (q (q (w 0x3406489bd0caa 0x377c576811502be 0x9fc4d980fb023e 0x1e1c776400d825a) (w 0x237c0d7899280e7 0x1cc30541c589ae 0x1db43db89bb038a 0x1ef44df873f116a)) (q (w 0x15f455189b514c6 0x26dc4d5815f001a 0x195408a88ff09d6 0x3ec08f80c9137a) (w 0x36096827f1366 0x24842ff873d00a1 0x9fc4d980fb001a 0x36275811f025a)))) (q (q (q (w 0x1ddc20b821702b5 0x2c2c39f86e714c6 0x1954433886b14de 0x944dd4073937a) (w 0x136c1f584af0982 0x1cfa012c5bb1dda 0x1cc58589bf0e36 0x2234012807390d6)) (q (w 0x206c32a811b0246 0x16ec08a88ff137a 0x24fc00685331366 0x237c0398d8a804b) (w 0x223449f80250b76 0x206c08d81230242 0x26cc32a811511fe 0x3600689bd0a66))) (q (q (w 0x2ce2012c38507c9 0x105c67c40738e36 0x12c42dc411f8e6e 0x293c52d8d00825b) (w 0xc423e841a82b7 0x101c342879a8063 0x1ca0e2ca4f154a 0x319213fcc6b179a)) (q (w 0x2802146cdc91856 0x11c41d42938696 0x1a4a185c0bf004e 0x25ac6f243638222) (w 0xa2415a441793f2 0x208422f428986c2 0x8c141861f08d2 0xad60dc8e668507))))) (q (q (q (q (w 0x2612114c22910b5 0x2fdc5d341918322 0x2402210c7391d7e 0xcba22fc91501fe) (w 0x3cc114432f869a 0x2ac484446981c2 0x6a44a54475920e 0x37cc316447d91d2)) (q (w 0x26f476489b08937 0x1cdc24d449f935e 0x28040558a0e8937 0x138c2ae8eba8953) (w 0xc8607283208957 0x182272c3591db9 0x1cec4af406183d2 0xc0a298c69706ea))) (q (q (w 0x3a4c2f485ed0ab2 0x315c57287568607 0xecc1d884470256 0x26842e485c1030e) (w 0x296c3a18c291d32 0x2e2c4548a6f1156 0x13045da454b9166 0x164e2c985008a9f)) (q (w 0xaf435280fb0c21 0x343c4df89b50f0a 0xc3c987cb16d6 0x26dc74780cb01aa) (w 0x3ee2aa88ff1356 0x6408d812305b5 0x7a407d850516a6 0x164c4d984f7093e)))) (q (q (q (w 0x293c4db871f11fe 0x26fc6df88ab154a 0x153c4c78eed00de 0x10ac47f86650c76) (w 0x10cc25d84af084a 0x131446f84c11366 0x14143798c7881f7 0x22ac4548aa5161e)) (q (w 0x346403789bf1b7e 0x3bb44d9871f0cca 0x130421988ff01f6 0x3bb401c89be81f7) (w 0x3543c942bd9b7e 0x164c07d8b6b0196 0x26ac4db84bb0866 0x109421588ff0e3e))) (q (q (w 0x14042b78b5281ab 0x111402c81290a0a 0x22cc5c588ab154a 0x30a42a585ca81f7) (w 0x26dc281855d0d66 0x2a9445a87b71356 0xb6e4548a6f1156 0x3a64649868d1a19)) (q (w 0xc1f988091a3e 0xb6c06980cb09fa 0x10dc201840916a6 0x10ac21280d501f6) (w 0x3b2438f89ab136e 0x296c55283c70cca 0xaf44548a6f1156 0x346447f806f137e)))))) (q (q (q (q (q (w 0x118c19140039366 0x22ac52d85a50f4e 0x1c6c39f88b31716 0x294c746852680df) (w 0x290c1568aae81ab 0x15f42c488da81f7 0xb6e38f88e2857b 0x26420c8c8a10321)) (q (w 0x1cec56e4323822a 0xc86078832087e7 0x2f0a061c2670185 0xe3c791450583ae) (w 0x153e3dd87d48a97 0xdc215cc0f90571 0x1c9c6cb43718e52 0x54e1dc81528b73))) (q (q (w 0x10821dcc4f1106d 0x1c9468f44218776 0x17562cd86a889e3 0x302a2ffc7830f55) (w 0x1ca404d46018f06 0x142632d85088137 0x128a1cbc673072d 0xa2437144a38ca2)) (q (w 0x184638e87948c07 0x3742272c67309c9 0x1e0c6db46278d76 0x19362118a2e8c77) (w 0x2652137c40704dd 0x1c9c37443f587ea 0xf7e32583de8d27 0x90a34ac65b0ed9)))) (q (q (q (w 0x1ca44b8405f80be 0x58e66881628487 0x2e405882b70151 0x1a5e2a38ec8856f) (w 0x3afc1088e4d1bfd 0xfb41f7860309a2 0x2aba301c78705ea 0x2c11446a58d6e)) (q (w 0x51e0a581470d53 0x1e9a368c66b134d 0x1c6c62b895b0aee 0x1f7442f84470e86) (w 0x1b8e13188c68aef 0x1c2a374c0ab13f1 0x3afc19c44b98972 0x271455a89c68e07))) (q (q (w 0x14b4557470b93a6 0x174c4308c708e1f 0x1d8e26b8d5c8e33 0x2aba214c48f0851) (w 0x111a244c48b0912 0xab4321448b9016 0x2ad4508448f854e 0x190e29c85371406)) (q (w 0x5aa3b6c5cf1101 0x293c623416b92ce 0x16042a94777954a 0x2b0412b47858296) (w 0x26fa3c9c21512b2 0x1e5639089e7042a 0x9ba3cdc66d0f25 0x2ad451c47ab8ace))))) (q (q (q (q (w 0x1ef63738de68f77 0x27643eac10718f5 0x20263dd8cf70ff3 0x219c675889d0bcd) (w 0x202e4298a53177e 0x2adc20085550ea1 0x202c29184df110a 0x16d451c86d10f72)) (q (w 0x73450e88f312ae 0x6640f3813503c6 0x20244d387bb1406 0xc1463085ea8a47) (w 0x148c3dd8de119ee 0x36c38a8c608bd7 0x21bc1fa8cdc8ea3 0x22cc2da81a114a6))) (q (q (w 0x27c6f289571152 0x27c45188c17015e 0x295a1fac019131a 0x4344ab85b5084e) (w 0xfd447987b900ba 0xe0c0178a2713ce 0xca4195824115aa 0x1eec67b8a03060a)) (q (w 0x1b4429189a7126e 0x190c50e81371012 0xfd651c87d50bd6 0x2162291cad5173d) (w 0x28722f5c1130212 0x202454846439a32 0x190e07886430da3 0x3c409c87510fa9)))) (q (q (q (w 0x1b8c6e747518e76 0x5c438483f517f2 0x38b4681899f0a2e 0x41c0888bb91422) (w 0x1fe43ea8115060a 0x5c63a8873b01e2 0x3c406d802903e9 0x1cfc3ca80fe81b7)) (q (w 0x284432a857b1152 0x27541828e2d0a6a 0x3fe0b88a390c86 0x7d639d83050ee6) (w 0x28440fa83f501fd 0x3fe07881710a6a 0x3fc50187bb1521 0x1b4407685ea82e3))) (q (q (w 0x3fc50187bb1422 0x7d65b285e881ff 0x1404627846d16a5 0x15bc26443f5880e) (w 0x2b0425245358aba 0x161a252c3b71d7e 0x1ca2f5c5e90342 0x296c52786911d56)) (q (w 0x324c0b085868c87 0x2c2c2ac81c90bd2 0x5862d988b310de 0x144a0e4c42f1889) (w 0xbc43fb442f882a 0x5ae380816a85e3 0xebc0d685bb1bcd 0x1e9c272875a8b0f))))))) (q (q (q (q (q (q (w 0x2a9a368c7430e36 0x17b2371c9bd022a 0x2ad44d847018962 0x3622371c9bd0dc6) (w 0xebc58641c18382 0x26c408681848ea3 0x3408089bf0e36 0x2a9c4de86e3135e)) (q (w 0x3b446be4185937a 0x179423187568dc7 0x39e44df44638ad2 0x4064de851d0202) (w 0x204a3b9c6551379 0x1dcc39f88b310de 0x4044d8800d0442 0x19542f547b9937a))) (q (q (w 0x15944de8221136e 0x4044d8800d135e 0x35f22f5c5bb030a 0x4044d8800d0442) (w 0x33fc4dd47d5937a 0x45447f81a71b7a 0x21bc2f589bf0b76 0x8844af87d51166)) (q (w 0x26a408089b1001a 0x329a2f5c9bd030a 0x26c400682210b76 0x17ac0cc89bd0202) (w 0x17ac0ee89210ace 0x4044d8800d135e 0x1ee446f81851352 0x4044d8422195da)))) (q (q (q (w 0xec406a41018442 0x35ac53787d70c86 0x38ac15588ab149e 0x22a458788ad0c2e) (w 0x109c4da871b1afa 0x26fc4d589b70cda 0x24fc4de87730072 0x26a408089b30aa2)) (q (w 0x6144d4804b030a 0x26cc68c81011366 0x1a0c4c0404b8202 0x15cc3ad875706d2) (w 0x346417a8f1f1242 0x1e1c4de871b12be 0x26cc01c89bf0e86 0x26bc0c289a90202))) (q (q (w 0x296c02589b1001a 0x3564548a6f1156 0x19b447f8bf51369 0x22ac06a8aa5022a) (w 0x34644de871b1afa 0x257c5be89210ae6 0x4044d98039137e 0x344d781851352)) (q (w 0x26c2025c04b1362 0x22a400689ad0eea 0x1c6c0258ec70e7e 0x4044d98039137e) (w 0x364de81851352 0x3b1c0068115093d 0x110a06ac9bd0096 0x237c02d84c50006))))) (q (q (q (q (w 0x26a408089b303d2 0x12c76389bb030a 0x26bc71d88b31716 0x35447f89bd001a) (w 0x32a427182d68443 0x15cc4f7860514f6 0x2c3c4d589211d1e 0x2a9452d87691152)) (q (w 0x26f438d8e3b1156 0x1b442e483e085af 0x9fc3468121127e 0x30a474c83a9091e) (w 0x26ac4db82d702be 0x4044d98039137e 0x127c4dd81851352 0x22ac52d804b1d8e))) (q (q (w 0x226c4548a6f161e 0x344d78e3b1162 0xc11080d5137a 0x26ec0c289a90202) (w 0x344d789bd0096 0x1a34166400381aa 0x12e13e8396801b 0x1b24366827d0675)) (q (w 0x2424086894881ab 0x21bc2f481b30342 0x40650289290ace 0x61624e8a5919e9) (w 0x1cd41c98a9d1c82 0x1cd40c2422183ce 0x31620c2c2f50726 0x2d940cc83a91c0e)))) (q (q (q (w 0x88450283ef039a 0x1e0c1c9818507ce 0x38d44fa427f92e6 0x2b2c603427f84fe) (w 0xea43de827e859b 0xfbc0e68b650332 0x6141f38221140a 0x1e0c166855512e6)) (q (w 0x150c507427f8726 0x3b344fa8a070ace 0x7345b2827f009e 0x2cc41f789290332) (w 0x1e0c1108185140a 0x30b2110c9730726 0x15b40cc83a916ca 0x8840b883c7160e))) (q (q (w 0x2b0c12f81d91252 0x252212fc9731566 0x6640e68b071cee 0xe444948369078e) (w 0x5c412f8a0f0e36 0x34dc357427f8442 0x266a16bc38f05ea 0x13c73a8539019a)) (q (w 0x281c28d89f501e2 0xfb416182d70cda 0x2fdc4948a0f04fe 0x5c44b9825f0722) (w 0x283a12fc2f50442 0x5c402789f511da 0x97c3c38a050442 0x19b44cd825c84bf)))))) (q (q (q (q (q (w 0x97c5038969042a 0x2f74191425f85ea 0xb0e5fb800284ff 0x2e6a16bc3930005) (w 0x132c690433b88ce 0x293430786130afa 0x8bc072843a872f 0x38f47398ea505ba)) (q (w 0x1cec1a589d50a46 0x3fc48b879513ce 0x3fe052851d0e36 0x39cc7528b55114d) (w 0x3fe05280ff0a3a 0x245c4d3834d1471 0x14cc44843e182e2 0x127e2b38a028877))) (q (q (w 0x1ba2265c781162d 0x31b46134523814a 0x10be2c4842e8afb 0x36e39d813701b5) (w 0x280a2f5c3051c59 0xfba302ca110f76 0x8a2309c393030a 0x1b72071c0f501c6)) (q (w 0x2d1a346c6e51236 0x1bac6d946af8b66 0x1bbc6f346e9955a 0x1e12377c5b31b66) (w 0x2ac4ff45cf8b9e 0x16343074773814a 0x2a343c9460f83c2 0x1dce3b98a368eeb)))) (q (q (q (w 0x1e16091811b0451 0x343a3c9c22f1179 0x8a23caca4f0f96 0x11ec3d147b9820e) (w 0x1e8e52d807288f7 0x1f2e4948ab5124d 0x1f566908ab51c7d 0x34623e0c7c10005)) (q (w 0x60c25547f78aa2 0x2b7c2f484630e1e 0x29bc3a185bb0ebe 0xa14459886f1152) (w 0x1cfc4558a5b0f4e 0x2b5a0c1c5650e3e 0x34c400142858b72 0x153c1c982cc8957))) (q (q (w 0x19540ce42cd8f06 0x3a9a3fcc5b30a9f 0xecc56b47758eea 0xf82405c3b11013) (w 0x3fe508860501fe 0x245a1f0c71f1b95 0x118c387481382e2 0x58452d8a6f10de)) (q (w 0xdbc45588a91166 0x1c6c649873f06fe 0xcda0b0c56d0e86 0x307464942198432) (w 0x15b449343378ebe 0x15fc502470f8aca 0x148e2918a068aff 0xed240dc56911b9))))) (q (q (q (q (w 0x247a130c261101a 0x28121dac72701ae 0x2e1c293480d8156 0x90e5c982429043) (w 0x1866342865d0c31 0x1a142b9824317e9 0xe4c69f88128487 0x296c5b1439386d2)) (q (w 0x20de3428723149e 0x12fa42dca7502ed 0x5da25fc92701e6 0x296c5d5423f847e) (w 0x217e3428723149e 0x218600180f71ab1 0x1d162ac87451691 0xa62142cbf30509))) (q (q (w 0x1a1442f81c509f6 0x20344fb42998cba 0x1a14203815a89f7 0x20367558e9c82b7) (w 0x1aa242fc3790415 0x3c6c2c086a98022 0x5435445818b22 0x32bc36786188b23)) (q (w 0x137230cc6850e52 0x140a3817900fa 0x271405589c6828f 0x3a2c1b48cc682f3) (w 0x1ca4527815b038a 0x90a0adc65d080e 0x197430c41c58cba 0x156c5a04243880e)))) (q (q (q (w 0xbcc6a944dd8b56 0x30a45388ca48b57 0x13842b284fe8c33 0xbc61788d7089ff) (w 0x18ea1c8c3910005 0x37cc288463b899e 0x1aa666180028cbb 0xa323c6471929)) (q (w 0x2ee400145f38be6 0x15940c18c928d9f 0xfb45ec83e88307 0x1a246c6862290d7) (w 0x2dc6b880708d13 0xaee15d800280e3 0x1c0207bc0f70005 0x3a400148818b62))) (q (q (w 0xc26184800281d3 0x1b323e9c6fd0fa5 0x22a366c6b91976 0x23145cb408b8f06) (w 0x59a425c7251096 0x22162b9884b0f7e 0xa106c20d0005 0xcac0014327864e)) (q (w 0x223651f80028657 0xa194c3290005 0xe3c00143838706 0x3c60788002871f) (w 0xa196c32d0005 0x29040014325864a 0x3ce07980029123 0xa070c0e10005)))))))) (q (q (q (q (q (q (q (w 0x39400140dd81ba 0x3b6076800281cb 0xa07cc0f90005 0x1cec00147358e6a) (w 0x1ce639c80028e77 0xa109c2130005 0xc3c1d34305860a 0xc1e1838002874f)) (q (w 0xa1c4c3890005 0x854001438b8716 0x86e10d8002842b 0x89a10fc21f0005) (w 0xe7c0014227861e 0xe761ce8002873f 0xa44eca830005 0x2e7c00148a19652))) (q (q (w 0x22965b980029147 0xa1cdc39b0005 0x212400148c7998a 0x12ce25980029093) (w 0xa46ecb5b0005 0x2514001452f8a5e 0x238e606800291bf 0xa421c30f1085)) (q (w 0x2ec400148e993ba 0x2326464800291e7 0xa47fccf70005 0x3394001491199aa) (w 0x248657780029237 0xa066c0cd0005 0x355c001493199e2 0x25165ef8002927f)))) (q (q (q (w 0xa4accba90005 0x38d4001495b952a 0x240e481800292bb 0xa4afce7d0005) (w 0x38f4001496595c6 0x25a671c800292cf 0xa428c8510005 0x10d4001404f809e)) (q (w 0x25ae5628002886b 0x1d24b8cae90005 0x39cc0014075861e 0x261658f80029303) (w 0xa4c7cd2d0005 0x23b4001499197ba 0x26566c2800291db 0xa4cdc9cf0005))) (q (q (w 0x370400147618ec2 0x26a61878e8e934f 0xa4d5ceb90005 0x25d400148199032) (w 0x26b6753800292eb 0xa4d7cd670005 0x320400149b195c2 0x18ae31580029367)) (q (w 0xa4dacb710005 0x15e400145a78b4e 0xdae1b580028af3 0xa2a5c54b0005) (w 0x2e04001436586ca 0x7de0fb8002936f 0xa20cc4190005 0xcc400142b98572))))) (q (q (q (q (w 0x17e62fc80028663 0x2b6a355c6ab0005 0xb54001430f861e 0x1826304800285ab) (w 0xa1f9c3f30005 0x1084001492f925e 0xc8619080028843 0xa234c4690005)) (q (w 0x5c400142418482 0x26ee4ec800282e3 0xa28dc51b0005 0x17ac001427f84fe) (w 0x1dd63ba80028bd7 0xa409c8130005 0x88400146138c26 0x261e4c380028443))) (q (q (w 0xa12fc25f0005 0x86400140ff81fe 0x36e06d80028433 0xa25fc4bf0005) (w 0xb340014185830a 0xe4e1c98002859b 0xa3cdc79b0005 0x1034415400382b6)) (q (w 0x2a9438f865b02c6 0x1bb452588ab149e 0x1df435c86b70ef6 0x34520adc8a914de) (w 0x10363ba89ad0c8a 0x53c206896b140d 0x7843e585731a32 0x18144fa897303ce)))) (q (q (q (w 0x330465746b78072 0x25cc2068a071d0a 0xc455440d941a 0x26b45038e850e7e) (w 0x10342b987cb0722 0x1c7c4b989af141a 0x1adc01c860513ea 0x2c24142440d9a32)) (q (w 0x1d0c3428a7d09e2 0x22a453788ab14b6 0xb2a142c8b11136 0x1f2c1b4857301b2) (w 0x28343c38b7d191e 0x1cfc455888f050a 0x1c7c4ed89731412 0x1adc01c860513ea))) (q (q (w 0x180c68c44f18cbe 0x180c3328a0c8c07 0x53c35b89730c8a 0x17044054665881a) (w 0x4344a4877d8b92 0x2fcc3b48c291d32 0x1d0c0a789db1412 0x296c55280390c0a)) (q (w 0x1cfc4548a6f1156 0x10342788a070cca 0x180a332c9f50e3e 0x281c3328a0d0cda) (w 0x346435b897309e2 0xa12206c40d029e 0x10a42214285911e 0x45c42e44298912)))))) (q (q (q (q (q (w 0x15cc16544f1823a 0xfb453683968c07 0x53c17a81e70a72 0x28443c3840d1a32) (w 0x53e32a8a0d0072 0x32430b8eaf0655 0x15543cd812b140e 0xb0c3848c93045e)) (q (w 0x18243db8a4f06d2 0x3afc45a88ab1566 0xd344cc854b0e7e 0x7a448488e700b6) (w 0xc144d7819903ce 0x1c6c32a814f0e76 0x10344b980391422 0x34620a7ca0d0f0e))) (q (q (w 0x103429c80ef12f2 0xc8c50283c7160e 0x2ac4a340ef941e 0x1cdc32e4397814a) (w 0x27ca2a5c53309d6 0x322c4aa46098a72 0x1ac4600836b05c2 0x22b468881330456)) (q (w 0x1cbc51a88f10c36 0x156c3f884c10986 0x2aac44085ed1416 0x28b40dc846f02e2) (w 0x1bac373898913da 0x214c443842709ee 0x21544688a5310ce 0xdae4c8891c8267)))) (q (q (q (w 0x244451c8723144a 0x4ce50d813313a6 0x294c7828d4d12a9 0x454432446f94de) (w 0x28e461a8e8a8ab7 0x1d0c58e465d944a 0x1ade38e8de48ccb 0x2a02373c3491389)) (q (w 0x1eea397c9270cae 0xdf43ed47698156 0x1f2c49a479b8e4a 0x97e12f8a0c8f77) (w 0x219c27f84390bc9 0x28ec4278a53154a 0x1da42b282db09c2 0x248221cca2d0206))) (q (q (w 0x3c1c1da83910e72 0x1f2e0648769122a 0x248449a81a10725 0x49c1828739134e) (w 0x398403388f08727 0x24d40ec8139123a 0x3243e5839301b2 0x294c5528867123e)) (q (w 0x91c51d8a25109e 0x159429d8439134a 0x147427b85dd0b6a 0xb6e16d876909c2) (w 0x2df421cc4f91469 0x1f2e16d8a1b1312 0x1f2c49a8c630ed1 0x1f2c4d784388f97))))) (q (q (q (q (w 0xb6c50d81e71312 0x19143ba882e8873 0x34644c48a2d0206 0x2ad416d8a1b0f96) (w 0xb6e0f389ae8207 0x5fa3e5c1a11a0d 0xe56133839510b6 0x912038c4d700e1)) (q (w 0x1e0c43541038206 0x15942068a04848b 0x13bc69a47db89ee 0x113426c82b689df) (w 0x43403e8a6708a6 0x75c003800501ce 0x21ec31240e78646 0x202e074813889b3))) (q (q (w 0x126a415c997141d 0x160c2d187e70d32 0x86c31845a38b32 0x1a0422f421b8d3a) (w 0x1f9e072832a88bf 0x2372417c3691241 0x14a23b2c7651606 0x1ad42168a53161e)) (q (w 0xef45ea45298b62 0x216e2d981608d6b 0x1e620b5c6fb02d5 0x16ec550403f807e) (w 0x21ee2cb8d6490d7 0x16641cc81dd17dd 0x50e02181429103 0x371a1fdc4c107f5)))) (q (q (q (w 0x39fc50b488f8982 0x29bc58786b30d9a 0x247e458889b1152 0x25e62e085c9088d) (w 0xa7e65d829f142d 0x8fa42fc85f0ed1 0x8fe2d0803108f2 0xcb223ccb9d0659)) (q (w 0x36e43b8432d8192 0x283a2d0c7410dda 0x173446d46ed9b0e 0xdc61b88a1e9333) (w 0xca20a7c14f141d 0xc924d2c73505ae 0x241428949bd8426 0x267e2f580f1133e))) (q (q (w 0x211a47cc8f918c9 0x8d4203864b09b2 0x1e4c1cd44d98e52 0x3c1407988911376) (w 0xde430147939312 0x26fe28d89aa908f 0x3aca4e7cab5120d 0x19c406349d98f9e)) (q (w 0xc8448b811d11ee 0x1c74480833f014a 0x1a5c483873b0652 0x117c4d6890d060a) (w 0xb2a338c901067e 0x245c1bc85730a8e 0xc9447a87350192 0x84c44886cf120e))))))) (q (q (q (q (q (q (w 0x48c08d88651302 0x117c4d68671132e 0xb2e480833f060a 0x172445587f10f29) (w 0x1d7c39f8617080e 0xcac11788bd0752 0x157447a89ab0736 0xfc468a85730ade)) (q (w 0x1c741a4890f11f6 0x6418289970246 0x2194165833f0426 0x23dc08d845f0246) (w 0x19c648089970242 0x23a411782e11cb9 0x151c338891711ba 0x265c091811b10ca))) (q (q (w 0xcfc22f88fb0d2e 0x19c648682cb1202 0x1a5e08d812310c9 0xcfc4c080a5132e) (w 0x2c2c2a3873e8f2b 0x243438e80c7119a 0x27762a3875e9123 0x24243ca8891122d)) (q (w 0x219408b88f70d2e 0xcfc33889071302 0x23da4f2c90108be 0x24244f2811d1122) (w 0x26043ca89170d2e 0xcfc22f8671120e 0x11c12c46719202 0x321447b48918466)))) (q (q (q (w 0x245c0398121118a 0x273c5b681b5132e 0x1a0c16482f711aa 0xd4013863104ba) (w 0x224443283211356 0x259c10a866d017e 0x117c16583690ce2 0xce201ac901067e)) (q (w 0x8bc3c28e5d0512 0x1cf4301891711ba 0xda42398ec9132e 0xc1422f88fb135a) (w 0x26ac0648907006a 0xce205fc901067e 0x9c46e822f1032 0x23ec39a87850d9e))) (q (q (w 0x245a165c73d060a 0x3b244cb82cb108e 0x117c4d580bf15f6 0x241c01a8901067e) (w 0x2a2448b40bf8192 0x1a5c4b3890d11d2 0x3b244cb8123017e 0x11cc489845f120e)) (q (w 0x2fe480833f006a 0x1c7448b8837197d 0x24341b487950402 0xc144b383290656) (w 0x1cec01a84731226 0x117c480833f017e 0x2e241d58e988597 0x170c52d8a6f0fe2))))) (q (q (q (q (w 0x22ac45489a10b7a 0x1d0c38d873f0622 0x242405289170d66 0x2fc16583210246) (w 0xcfc01a891308e6 0x2fe480890f07e2 0x124a165c81f003d 0x294c24486bb0b86)) (q (w 0x1c0422343ab94de 0x1f9462a8a0b1a8a 0x16ec05d445f8fc6 0x3a6448b80391216) (w 0x1acc1698887119e 0x245439085fa8927 0x17fc3cac9130ce3 0x242a3f1c73111f6))) (q (q (w 0x13d2338c0390ce2 0x19c448987831bd2 0x1ec40d087e30aaa 0xe448585bb11f6) (w 0xa3c018817e89eb 0x1dbc3b883dd0e1a 0x572147c6a70e62 0x11cc6bf415d8236)) (q (w 0x20446a81ab098e 0x2454489815d02ee 0xe448583dd0f06 0x1084483872d11ee) (w 0x155435387311172 0xeec3d88475051e 0x23ec1de83b71d7e 0x21c20d87d282bb)))) (q (q (q (w 0x48c22840878522 0xe541ec829b043a 0x102c2cd811b010e 0x1dac1de8475051e) (w 0x1cc475f86a702ba 0x21e1dd88fb0f62 0x21c47a89a903e1 0x16ec1d489070e5a)) (q (w 0xef447b80391216 0x2352043c8fb0842 0x1c840408dbd0356 0xf74489891502fe) (w 0x23d42cc8baf0bfe 0x1ec41d4808709ea 0xe448585bb0776 0x1cc421083bd11ee))) (q (q (w 0x21e47d8ebf0d4e 0x1cfc3228c1b11f9 0x1d043bd88cd1616 0x8446d5415d8e1a) (w 0x5743b881730536 0xf6c3c189150e42 0x16ec1dd87b10752 0xef447b80391216)) (q (w 0x3afc35387310842 0xa1a0aec08711f6 0x17540b683ef113e 0x5745d786ff165e) (w 0x1cc41dd87b1076e 0x21c47d8ebf0d4e 0x18d4019830e82bb 0x1dac3b7870d0a1e)))))) (q (q (q (q (q (w 0x1d603a86a70e62 0x23d403a87830f29 0x3afc210808702ba 0x23ec3d883bd11ee) (w 0x1d601c890b0776 0x23d2043c02717f9 0x57648985990bf6 0x179428384050b41)) (q (w 0x21bc61182230ef6 0x22a44598a4f14de 0x13042fd86b71156 0xfc427b873302ba) (w 0x244c2dd8753121e 0x80448d415d8e3a 0x21ac611816302b6 0x22ac4548a4f14de))) (q (q (w 0x574483815b8a12 0x24544898afb0e3a 0xea448783f10f06 0x16ec1dd88fb0f62) (w 0xef447b80391216 0x56a0b1c075121a 0x243c1f8891315f6 0x242c48687290b76)) (q (w 0x2c042a1415b8072 0x16ec0ad808b0aaa 0x243448380391216 0xabc045415b922a) (w 0x197c6f2815d1166 0x242c2dd89150e3a 0x242c580890d0072 0x1d40b1815b0072)))) (q (q (q (w 0x3afc1dd83a90f62 0x1d61de88f711f6 0x23d4034809111a9 0x234c78f84a5066a) (w 0x243c1f88a431a32 0x9dc1de88f70752 0x1d448b88fb1d7e 0xbfc1af415b8032)) (q (w 0x1af46b58ad71866 0x29bc43c87790c2e 0x1d6c46288bb1182 0xac1be85130aaa) (w 0x2b0425289811cba 0xedc1d4890f07e2 0x3afc13b83bd11ee 0x245c391874311f6))) (q (q (w 0x243432f853300ea 0x170430788f51a32 0x21940ad85a90b92 0x14cc08d81230666) (w 0x1f5a0adc3bd11ee 0xea40ad89090cee 0x245c48683bd11ee 0x16ec4ee415b80ea)) (q (w 0xef447b815b1216 0x245403a89170752 0x293c1e98d1882b7 0x1a1424988cb0456) (w 0x1e1c489866f1d32 0x151c30b8d0b1216 0xea41ed89150e46 0x1d448b890d02b6))))) (q (q (q (q (w 0x1a320adc3bd11ee 0x33d434e8d190cda 0x24f20aec8fb0f0e 0x24540ae891308e6) (w 0x245c0ad84210e4e 0xedc47d8ebf00ea 0x342a0adc3a90776 0x56c48589150caa)) (q (w 0x245c1de88f70752 0x20446a415b80ea 0x8440d583850536 0x2d746cd8de711ea) (w 0x23ec67a869d122a 0x241c2b285bb0e86 0x21bc1fd890682bb 0x5744898b1b11a2))) (q (q (w 0xedc1dd83a90b76 0x56c1de88f71d7e 0x23ec2108075122e 0x2df43cd88f482bb) (w 0x23ec3bc88cb14b6 0x19b46cd41638e86 0x1a740b186b10dba 0x108448b878719ea)) (q (w 0xedc47d8ebf00ea 0x242c0ad89070752 0x199c6df415d82ba 0x1d448b815d1226) (w 0x146a0aec9150752 0x23ec5be88f50f36 0x197c71788ab14b6 0xa144554163920e)))) (q (q (q (w 0x5b648783f11c5e 0x83409189bf12e9 0x2bec0b68d1911f6 0x2ad448481631226) (w 0x24344838743122a 0x2454324818282c7 0x57448681631216 0x1d448b815b120e)) (q (w 0xeec1de8ebf11ee 0x4ba03ac8fb07e2 0x4b42d7415b935a 0x192c04d412d8606) (w 0x10fc00d803e8137 0x15541a8401b888a 0x1c3c24f8936807f 0x58e0db8a4682bb))) (q (q (w 0x283a0b6c23f02fd 0x39bc50041738602 0x7c629b8539141e 0x87647280ab11cd) (w 0x88e22484530b3d 0x1dea11fcac70ef1 0x97c0a842779922 0x9fc5038a0f0cb6)) (q (w 0x281c4768a0e82a3 0x20bc649425f84fe 0x27d4078873b02a2 0x24a2142ca0f04be) (w 0x9fc2aa856d1336 0x177412f89f5009e 0x17ec4a4425f850a 0x9fc503871d050b))))))))) (q (q (q (q (q (q (q (q (w 0x28441108a0d141e 0x2654494422184be 0x97c5088221050f 0x8042aa826e8443) (w 0x26c44d989f51336 0x22ac4b9862b01d2 0x281c38e81510e7e 0x97c5088a0f04fe)) (q (w 0x25744fa42218442 0x28442ee82210202 0x54439f88b304be 0x283c13f8a070e3a) (w 0x97c4ae8a108443 0xa3c3d589f4851f 0x1c740a8873f1156 0x804507827f140e))) (q (q (w 0x32f420788f2851f 0x261c4fa803b0ace 0xa3c19280c901e2 0x1cfc4558aa51412) (w 0x9fc503871d02a2 0x97c50882d7141e 0x284414382210b6e 0x4ba0a8c0ef04be)) (q (w 0x4540a8422184ba 0xe44651801682a3 0xc9212ec65506d2 0x22ac71d425f8722) (w 0x85610a812e850f 0xa3e3c382e507dd 0xcaa12fc0e904bd 0x862148c0dd0612)))) (q (q (q (w 0x159c3e54219871e 0xb963c18612855f 0x20ec59586550305 0x224c32a8a808607) (w 0x2d840a2435f802e 0x43c4a9439593fe 0xfa4183884c87a7 0x76412f89a707de)) (q (w 0xf6621a88f084bf 0x2bca1edc91102e1 0x36ca089c1090226 0x16cc27085650332) (w 0x2cfc21984fe87bb 0x22ec4608a531562 0x1c94270875b1696 0x319a1fdc7430b66))) (q (q (w 0xb0c04f838305e2 0x7344c488e30f12 0xae463342f185ae 0xfec50082f10dae) (w 0x177447888e30f12 0xda41df8151039a 0xe4449a856d1312 0x1ba21c1c2d71472)) (q (w 0x6dc2b683690b66 0x28e41c88151126a 0x1c8c5a441b785ae 0xe0c1788a25095e) (w 0x1d0c2b681b711e2 0xe3c51c8935077e 0x26241b482d70722 0x6de0a885b30bba))))) (q (q (q (q (w 0xca2178c9b91469 0x1d821c1c6fd0e22 0x27dc4fc89ff02ba 0xfec7428ec887f7) (w 0x24619a809087f7 0x28942d981a10db5 0x28d44aa89351402 0x24842d387391436)) (q (w 0x10161ed8151060a 0x24842d3873907f5 0x1d4c2028151060a 0x16ac04443db87b6) (w 0x5dc017882908fe 0x1e744ac826712ca 0x2260ec832504be 0x97e48883db0f12))) (q (q (w 0x99e4de81110f71 0x17f44a28305134d 0x20a2044c08903ce 0x8a41828a6b134e) (w 0x2244508de10052 0x97c0f3832504ce 0x4e401487b88113 0x97c0f383251bc2)) (q (w 0xadc229815887b7 0x181c13a82fb06ce 0x1c0c1f483e51676 0x41c11482191d7e) (w 0xc140f38111026e 0xf6c49087391052 0xc940fc838310a2 0x434133808904be)))) (q (q (q (w 0x21c41818af28113 0x1aa46f0810702b3 0x5c409383f1026e 0x43404481f905ca) (w 0x248210cc3250052 0x86409c853b0e76 0x280210cc1510a3a 0x2c1212fca1b07ba)) (q (w 0x94c76488e50e5e 0x41c0ac89bd025e 0x5c439c825f0222 0xc144d285a70652) (w 0x76409383f1078e 0x54410c81e3039a 0xc940fc808905b6 0x5662fc896e8113))) (q (q (w 0x8662d885c51295 0x390a0dbc1b71435 0x22a453785c30912 0x8ec3ba8aba84a7) (w 0x286c4bb8ec90c8a 0x289211dc15113ee 0x8ec3878151048e 0x2241c882d702e2)) (q (w 0x6dc4aa4247825e 0x5c411d870f0726 0x91c044839105ae 0x22416b81710e4a) (w 0x1bec4dd891c848f 0xb0c50082471ce2 0x91e18280891312 0x22416b8c7702e1)))))) (q (q (q (q (q (w 0xe4416b81710e1e 0x19ac764425f8112 0x8ec12f824684cf 0x109c16588308477) (w 0x24cc41b85290982 0x324c2b685690ab2 0x22cc52d8b8b193a 0xfc439f88ab1152)) (q (w 0x13dc1c88369024e 0x1c6c0a885eb0402 0x8ec32a82d702e2 0x43410c42478112) (w 0x7c721881d0fba 0x1cec27b812707e2 0x2e2c11d865502a2 0x9940a8401f9166))) (q (q (w 0x91c50c86550e36 0x86604482d702e2 0xb5c0b88da712bd 0x17e432a838f1d7e) (w 0x91e18280890476 0xdc123822b1991 0x1c6c2f5898f1426 0x13c32a82d702e2)) (q (w 0x544044823b084e 0x92c115824684bf 0x3474220827d0802 0x2e2c264807300ba) (w 0x94c00f8ba114b6 0x158445a88ab1166 0x324c037873f0aaa 0x24ac213825f0c36)))) (q (q (q (w 0xda409383f1142a 0x804097873b0722 0xb5c0b8871b0bd6 0x22411d804f0caa) (w 0x7e0a882190d8a 0x1cfc027c57b1151 0x1c6c32a801f00df 0x22416b817102a2)) (q (w 0x8662b68934803f 0x22416b874302e1 0x6dc3e58954848f 0x91c3ad88c310de) (w 0x7c10c8369126a 0x2241c882d702e2 0x2d940998b3e8433 0x24d428e86eb036e))) (q (q (w 0x22411d84270722 0x286c10c8151003e 0x123430c401f803e 0x26bc51a836b144a) (w 0x5c41b481511312 0x7c0f3808905ae 0x8a406d8e748267 0x5644d781070222)) (q (w 0x79c0a88133156a 0x171c30c41b7803e 0x4340db89f9128e 0x22416b817106d2) (w 0x2260a88133156a 0x7c04489671a31 0x5644d781b713fe 0x7c0f38133156a))))) (q (q (q (q (w 0x147c4ff401f82a2 0x3c401c89af02e2 0x2ad40f381270c6e 0x3c0a044c01f02a2) (w 0x2240a88ac90872 0x1a542844089803e 0x398459388668267 0xf9c4a388e50752)) (q (w 0xb940c281cd03c6 0x5840b882d70f06 0x19544dc85b315a6 0x18dc1f883c71592) (w 0x27dc4fd8abf024e 0x544044801f01e2 0x1c94387879e82b3 0x3a406484270ed2))) (q (q (w 0x5440ac801f01e2 0x7c55a8a1a803f 0x7e0a8808902b2 0x2a2032c065025d) (w 0xbb406180b90942 0x22603381e304c6 0x4ba054c0eb0c11 0xd6468b40c384b2)) (q (w 0x56643d841c82a3 0x11ea0b0c7251a7d 0x6de0458b771d7e 0x2caa0e6c0d30c05) (w 0x1eea10cc91903ee 0x25520fbc98103ee 0x8ee4a48947156a 0xd8a123c3d915e5)))) (q (q (q (w 0x44400b89050fd6 0x67c5954253820e 0x37607680dd002e 0x3b64a38ab51291) (w 0x14dc3dd819f0475 0x19c46c423b8a72 0x6d648c8b2b036a 0x6a400b806711ad)) (q (w 0x4e408381b5033e 0x3720dac1991bc2 0x8ec0da80f1092e 0x23c455a88e481bb) (w 0x43406e41b591ce 0x115c55a88da81bb 0x20ac129844b08a2 0xf1c09380df1322))) (q (q (w 0x8ee0838111022a 0x6644aa81a9048d 0xc8c55a8252848f 0x6d40d480ec84a7) (w 0x91c129806701b6 0x4540888107026e 0x57c1e3812701be 0x1d42076c10d01ba)) (q (w 0x265c55a894713be 0x454086899502e2 0x4e429c815f0476 0x374074819901da) (w 0x6a40f889548353 0x5c408680ed0272 0x66406e899501d2 0x3740d68a1a81bb))))))) (q (q (q (q (q (q (w 0x2caa074c10d12aa 0x11f2076c871035a 0x1d7c0b841a99ca6 0x15fc2e383af1af2) (w 0x67c0d68a0503ee 0x6a40748991022a 0x434088810701da 0x340c4af419f81ba)) (q (w 0x2f8c4a384df0bd6 0x8640b881c31d92 0x6e45b283970e3a 0x67c4a58949129a) (w 0x3b44c881a901d2 0x4540868111020e 0x5da06ec0dd060a 0x3a603e88c70326))) (q (q (w 0xf1c076c34b017d 0x286a0c9c0dd02ef 0x64c06e8915037e 0x134c2c08146833f) (w 0x1f46b88763099a 0x8a20a3c09f01e6 0x8bc159814700e2 0x1c604f8117023a)) (q (w 0x237c03e88c90161 0x3c1465b879301e6 0x22f46d387050b9e 0xf0c04f80710672) (w 0x3cc0744071860a 0x1c44c4839b1e0a 0x25540d2891480e3 0x3740cc80710163)))) (q (q (q (w 0x2452038c19f0326 0x23c2074c19301ba 0x64c03880e90376 0x24d40d8891480e3) (w 0x1c606e80710326 0x258a06ec66d13ad 0x64441e40e98696 0xfe40a3c6810696)) (q (w 0x11541fc863715e6 0xea435641938452 0x1e1c30585a90ebe 0x67e2c485330452) (w 0x67c0d2c0e901bd 0x20e41fc8af30cbe 0x64c2a4841f083a 0x174c1e28338833f))) (q (q (w 0x1e0405e80390996 0x14cc2c4819f131a 0x107c20e85491ada 0x7ec0fe82290326) (w 0x2f61fc827104d6 0x302449d855101d1 0x1c8c39f88a914a6 0x262468c86370cbe)) (q (w 0x104c24088591072 0x8a41fc80bd10ba 0x4bc1a6863681d3 0x8a43368af30327) (w 0x64468c419f87f2 0x3a420e819f07f2 0x26240d283f881d3 0x2622074c3f901d2))))) (q (q (q (q (w 0x2174074883b156a 0xfe205ec3f9017a 0x1cf443140e98cfa 0x13ac13883450e76) (w 0xfe420e844d0323 0x21740748753083e 0x23ea074c3f91312 0xfe442e80e9022a)) (q (w 0x67e31b83f881d3 0xd14355856d0ff1 0x2f443883f9106a 0x3a40528859033e) (w 0x3a61fc8989083e 0x19141fc81470c6d 0xcb20a3c3f91312 0x2a9472b850106d2))) (q (q (w 0x35c31b419f8aca 0x22ac552819f0a02 0x1c7c0fe85650e7e 0x26347258192833f) (w 0x340c1ff82290327 0x69657983f901d2 0x23ec0ec803102d9 0x32406b883d002e)) (q (w 0x14041b4837506fa 0x1ce44558aa51cae 0x1d4c2b2819f0e7e 0x100441d871f034a) (w 0x51c05e88711a06 0xc61fc80e915e6 0x1d720b6c56d0d55 0x18bc4b186830a62)))) (q (q (q (w 0x1cdc0fd866d150a 0x8a4457816d0d02 0xfe40188d0307fe 0x2bcc05e887101d2) (w 0x1cfc455863714b6 0x64c57983f9028e 0xfe468183ff0452 0x64a018caf301d2)) (q (w 0x3a457980310e36 0xffc1148d0307f2 0x2f61fa809a8063 0x2192074c1270c6d) (w 0x51e42c80e910fe 0xb1a0b6c3650d01 0x1cf448882cd0a16 0x8a41a2816d0bb2))) (q (q (w 0x1ccc0a3845708a2 0x2164052885d0072 0x112c22b845111b6 0x2942c7416d828e) (w 0x11440b68e5915e6 0x21640a3844b08ae 0x217405288da82db 0x112c22b8451022a)) (q (w 0x21920c9c859028e 0x20f40c9819f874a 0x37441c416d82da 0x8a4335865f025e) (w 0x5a06ec03107fe 0xbd45958b31055e 0xcfc41e87830632 0x8a471788b310de)))))) (q (q (q (q (q (w 0x216406e816d1076 0x112c22b83451cb2 0x3766cd814708a2 0xe40c9c33f1079) (w 0x236c42c80dd10e2 0x51c228844b08ae 0x51e009814681bb 0x12fa0a9c30d02a5)) (q (w 0x48427841a5927e 0x6b642287688353 0x2b420d8c3cb0ed1 0xed43b441b5803e) (w 0x70e35787688377 0x1da20c2c6630309 0x77417141f18416 0x7ee5a3876883ef))) (q (q (w 0x1c0a0fec59d0ed1 0x15b43e5420b860a 0x8ee339888a8433 0x222123c71b0cfd) (w 0xdd420c4005800a 0x94e01883308113 0x347212cc71d0c85 0x1f4524425f8ce6)) (q (w 0x9ae2c585a284c7 0x3992138c2a5053d 0xd140b4427d8b66 0xa7e2b2853482d3) (w 0xeaa159c7670ec9 0x193c18842b7885a 0x65e0e881968597 0xc4a14cc7270531)))) (q (q (q (w 0x185c3e2809b0eaa 0x2efc11e812f007a 0x186c1b88853110e 0x213c527862504a2) (w 0x1c9432584e11cda 0x140a01ec4070ed2 0x8f627087690e4a 0x4ba128c2e9025d)) (q (w 0x834097420f841e 0xb6e16e812e841b 0x4ba16ec2f3025d 0x19b409742e385ea) (w 0xba617b812e85cb 0x4ba126c24d025d 0x1b409742e185c2 0x1ae035812e80db))) (q (q (w 0x4ba034c069025d 0x84c097406380c6 0x8be117812e8427 0x4ba118c231025d) (w 0x85c09742118422 0x93e127812e842f 0x4ba119c233025d 0x954097425784ae)) (q (w 0x4be12d812e84ab 0x89a112c2390449 0x156c0c542278472 0x51c225845108ae) (w 0x62e42c812702da 0xb320ffcaf303fe 0x1e0c48887c11aa2 0x8a40c581ff107a))))) (q (q (q (q (w 0x51c06e816d10b2 0xb941a6855a81bb 0x18ca0a3c22915e6 0x4ba0b6c739042a) (w 0xd140b6418b85c6 0x51c01883ff069a 0x51e579811510ca 0x7fe1a4801f1079)) (q (w 0x8e6595810d10c9 0x96e17287370c65 0x764012cebf0049 0x22b45878cb485db) (w 0x8ac41c811510ba 0x22aa17ac21105e7 0xdf417bc73f0f46 0xcfc41e82ed002e))) (q (q (w 0x195424d816d0d06 0x1c6c17a822f05e6 0x114422b83ff01ba 0xc40fc824f049a) (w 0x153c72c424d95e6 0x20d43c585b3003e 0x114422b844b0ea6 0xff443885f315e6)) (q (w 0x93e01880dd03f2 0xf940e381d106bd 0x16ec1b48b2b077e 0x1e2c0ce8c9305c6) (w 0x3743a98229106a 0x83432f8af310e2 0x212441c8e59069a 0x17cc127885d028e)))) (q (q (q (w 0x115c22583fd0062 0x2bcc43881f908a2 0x5b441c41d181ba 0xfb41b083a6849f) (w 0x1fac0f3878707de 0xdf42b6816285db 0x3ac09b851682c7 0x21c42618163002e)) (q (w 0x4bc036889305da 0xff419f883d05c6 0x7e412682110d06 0x1cdc172825b0c5a) (w 0x1d4c1ff80310452 0x163a09bc0dd0e36 0x64a0b1c0dd1cf2 0x3720c9c22905c6))) (q (q (w 0x2caa0fcc3a9161a 0xfb42c781f9077a 0xcfc41e81e70f0e 0x197c0b188710326) (w 0xd0c11481371072 0x58e18285a6826f 0x93a0c9c13703fd 0xc439f86b70c8a)) (q (w 0x7e606e871b07fe 0x22cc4378e050471 0x1554438819303f2 0xff428b82d50a72) (w 0x212441e80df10ba 0x4dc39d801f01e2 0x5b206fc1270062 0xc6c11a413785ca)))))))) (q (q (q (q (q (q (w 0x1594552826f1cae 0x197c143816d880e 0x51e06e81471072 0x115c22881150fa9) (w 0x2bcc06f80e90896 0xfb2074cef101bf 0x3a4579419385c6 0xb1c2fa89ae81d3)) (q (w 0x1c5c288854d0322 0x8a439d84eb0a66 0x3743a983ff0062 0xc1439e834b107a) (w 0x3a406f886515e6 0x15cc5e585008323 0x224c00b805b01a6 0x20f406e81e903c2))) (q (q (w 0x64441d84070696 0x2bcc1a681371072 0xffc07480df10ca 0xfba0fcc2290062) (w 0x64441d81f904ba 0xd2c41e878705c6 0x219411480dd069a 0x64657980e901be)) (q (w 0x5c44983911625 0x2194114819b0346 0x64436a80e901be 0x67a00bc2290f0e) (w 0x5c3da419181be 0x5e57980df10ca 0xc9c10681d11489 0x8a4171873b1316)))) (q (q (q (w 0xd346a080e9060a 0x2cac0d38191107a 0x94c38d883b0242 0x5c43880dd01d2) (w 0x64606f886515e6 0xd3409b88ed1071 0xffc018822901ba 0x2bcc07480df10ca)) (q (w 0x5e0c8801710e2 0x302443887f71655 0x3744548a531cf2 0x21941a5883d0452) (w 0x5c42e8af301be 0x37657988390d6e 0x3a406e834d026d 0x2194114803107fe))) (q (q (w 0x32b2018caf301be 0x37603e82e903be 0x5a06fc34501fd 0xcfc4ea40178236) (w 0x2f621280bc826f 0x15f20c8c2e50dbd 0x26620cfc8d11112 0x104c31841d18ba2)) (q (w 0x13ac49241f98d36 0x1e1c17286e483ff 0x3c9460a423985c6 0x1a6c11c424d91e2) (w 0x28f44aa423989a2 0x11c12a8f050592 0x11405a424f8466 0xa9c0a140458172))))) (q (q (q (q (w 0x1acc74c863f0c7a 0xdb41bd8a6f161e 0x1ac36c42538ce6 0x3aa4088803084b7) (w 0x8bc040802484bb 0x9616e82550172 0x9be48b80a5120d 0xa1e12e80650061)) (q (w 0xc2153c20f04a9 0x17aa082c10b020a 0xba4110410b8426 0xbb662d830e858f) (w 0x21a12ecc2104b9 0x2e345f040878056 0x287438d873f1152 0xbce50d851d0afe))) (q (q (w 0xbca17ac21512d1 0x12179ca1b0caa 0xa2412b400580fe 0x1a4163407f8672) (w 0x2abc11b85da858f 0x185c2968779150e 0x80c31142378e86 0x310417dc7270d22)) (q (w 0xc0e393837b0d22 0x82a186c2e31661 0xc3e1c782c3045e 0x26c31284871b05) (w 0x80412a43118c2e 0x9d410682208627 0x34aa024c2310092 0x2c3c5c583110abe)))) (q (q (q (w 0x22a44598aa5149e 0x17444f542319156 0xc6e01c89c48633 0x95a196cf311b45) (w 0x2c01840498092 0x1b82005c0150022 0x722008c4d10d46 0x293400540158772)) (q (w 0xcc663a800a8393 0x14cc0ea87190eda 0x41c12d828683ab 0x72212dc53903ce) (w 0x7262998c750876 0x196032806b01d1 0x2fa074c20d1145 0xe740744287868a))) (q (q (w 0xe1c4e240e98e6a 0xd861798a0486bf 0x6e06784fd0035 0x1642067cb750c7d) (w 0x11405b8083013a 0x134c2668590813b 0x10ac2c94365813a 0x6960d2832486cf)) (q (w 0x33821b8c039122d 0x1c4c23c405780ae 0x1ce4318862f0802 0xe0e0ed880a86eb) (w 0xa26199828904a9 0x245a1c3c2dd190d 0x10321c7c8f512a2 0xd844854393956a)))))) (q (q (q (q (q (w 0xa662038298873b 0x2f1a193c307064d 0xe9636586c90592 0x2432096c99d0259) (w 0x241a1d5c9cb003e 0xed61a1834d003e 0x18e03180690451 0xc2114c5830015)) (q (w 0x260098009001e 0x316a007c0f5023d 0x46c45e80310a56 0x397c12f401389d6) (w 0xcfc49140f58f4e 0x20fc75643b98ace 0x2d84493827105a2 0x16dc1dc8395138a))) (q (q (w 0x8144548a6f161e 0x36f439f88b11136 0xb4639084c11afe 0x319402b842b0179) (w 0x34e474382d9080e 0x6c359891f028a 0x2a9425c85570fde 0x22a458788ab149e)) (q (w 0x226c459886f1716 0xb4a00dc4c11162 0x30943e88c651ade 0x223c69c856b15fe) (w 0xe545b0892704e2 0xb441e385b70036 0x2c3c2608dbd1afe 0x226c10288a914de)))) (q (q (q (w 0x6e390873f1162 0x23dc48b8b6911e9 0x35fc2dd85650ace 0x241c48984c11b7a) (w 0x23da02bc721022a 0x36f42dd80bd8242 0xf4a0a2c721022a 0x4240a342058b76)) (q (w 0xb7404e80b900fa 0x1b40eb833f13a2 0x8142f684af0f86 0x244c71788b310de) (w 0x6a04ec14513fe 0x36f46bf85450e1e 0x6e39083f10982 0x2844e882dd016d))) (q (q (w 0x254c19f806d0396 0x35fc3e584af0f86 0x27fc48989330ace 0x1cfc459886f0036) (w 0x1c8402b800b013a 0x45405e4057868a 0x254c0878912813b 0xcfc4e840a18b76)) (q (w 0x20c0eb80b905ba 0x17b425787c300da 0x38bc459886f0142 0x15c0a289ff1226) (w 0x1ec449c40a1868a 0x2e405b8085013e 0x1b40e589d105ba 0x12bc3e18953067e))))) (q (q (q (q (w 0x25446bf87cb146e 0x27fc48989330ace 0x1cfc459886f0036 0x2405080570e42) (w 0x43c4a0401b868a 0x1e0c18640578b76 0x2140908d3a810b 0x35fc2b2833f00ae)) (q (w 0x46404c40578e42 0x2504470806d05d2 0x2cb403e85f0810b 0x2cb204cc10f11b2) (w 0xcfc042809900d6 0x16ec02b84c3095e 0x15e00d85bb017a 0xea42038c7f0c41))) (q (q (w 0x2b2c2798683121a 0x245c3c183991caa 0xcfc08a890111aa 0x130c2588555053e) (w 0x15c33c85ed0bd2 0x293c1f8801b0d8a 0x21bc4548a6f1156 0x15e390873f1166)) (q (w 0x241a042c121128d 0xd1402b8099822a 0x23d4591891880af 0xcfc0ae85671246) (w 0x22cc43785bb0bde 0x236204fc0091c5e 0x322459180091972 0x2cd448c40a18012)))) (q (q (q (w 0x5b407a410992ae 0x38bc4558a5b0e86 0x42207ac5ad0b6e 0x22ac52d80a10242) (w 0x1e0c60240a18b76 0x245c47b890111aa 0x177c19f80f50142 0xfc4362809f0986)) (q (w 0x38bc459886f0972 0x2400d80570b76 0x91451983ee813f 0x2860f18783016e) (w 0x248c49b806d05d2 0x12c414f88f511ae 0x17a419f84af0986 0x27c33c85ed179e))) (q (q (w 0x22a44598a6f10de 0x6c36283f11c5e 0x27e1a2800900ae 0x251c62f80091645) (w 0x296c59a8a030b76 0x249c390873f1156 0xcfc05089c4816f 0x130c472806d05d2)) (q (w 0x21bc05b85ed095e 0x296c59a8a031166 0x249c390873f1156 0x6c04f897f0012) (w 0x1b80ae 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,15385147569556373020724),(2,7121222422059109458053),(4,163),(5,14631420108),(6,13577366650331427348521),(7,8449599695888791609477),(8,77380144857960215316136109),(9,67405731979299039317639302),(10,9076811514592278274254),(11,14429503620),(13,532378294425733587081711910944),(14,12101532525202183069701),(15,12953264180),(18,4219219091986647674909079161077800),(24,9798992004),(26,1085473073514094616),(28,16980385985),(30,6778708053),(31,66797763742192079183773727),(32,19948973304261589441044484),(34,7674638256168252833927),(36,574460399773021121163970379816),(37,37480722248663321169764398),(38,113260906135695),(39,25300836439),(40,9076798002144061571207),(47,124825428239378390542655497),(48,77379554463065167384551569),(49,1080944184649654312),(50,689131016530862120),(52,79723788017704),(53,84121834528808),(54,84122371432488),(55,544999333566357591),(56,4362502177),(57,1711436585998581820),(58,106115691118616),(59,1843241),(63,609136623999615735608856821800),(66,118211727753246),(67,9002984003701568512133),(68,73751042726502088359551037),(69,1139543211641413805),(70,436884902009806879),(71,1720442135448510495),(72,71946615440029235647253069176693202948),(73,14020088513050473963580),(76,118211727753240),(77,195720318328917),(78,14428651544),(82,139102516093015),(83,66528238821407),(84,9003024534995280830617),(85,16979255381),(86,37782141889192951520952351),(88,711652312061845537),(93,508962289538809894),(94,118207700779032),(95,105563317805080),(96,9445872500154771898583),(97,1044926384022028328),(99,1720443782971269151),(102,1026939476591665204),(103,7261944472396919591301604587126804),(106,500914421684389411279827512961182669799440),(109,959350842464444468),(110,72846082373759442292351016),(111,1135024762164027417),(112,86321663205428),(113,1080981019094589574),(114,117107988783156),(115,594278926820155492881434476630),(116,139099831173160),(118,105563317805121),(119,963876433397809238),(120,117108257234996),(121,86321663090740),(123,117108525670452),(124,117107988668468),(125,210015110283311),(127,1135024762164027444),(128,129665559258870089339551829),(129,869278848775790623),(130,10671562884),(132,114857250734057430752600094),(133,959350842195345448),(137,118207768723576),(143,8449599695888791535749),(150,58488567378209362081428228894615666719),(151,1044931881714384936),(152,604181237950603200797040853126),(153,37783396483988038208733213),(155,1135012667536121909),(161,32039153918680209994088487),(166,4612122915425703338009),(167,1013427576855461974),(168,210014103380027),(169,1139516821147476115),(170,12101532542244747419653),(172,4624916811635849741111543941177476),(173,125906698272808),(174,1135023664799686749),(176,37782510945685360351641631),(177,117110606078004),(180,309521583738566582577609809945),(181,1103503968993730766),(184,138548733771828),(185,117655798161502),(187,10201538625),(188,1139528367697559616),(190,8117414157133615939717),(193,37783396443450692686331935),(194,1139543209829343284),(196,5760439563852157033776580529463316),(197,8892375584755567099944),(200,72846562344935913623519272),(201,9445818439365110792232),(202,1157564208629350464),(203,4503172834296305406181793753940113),(206,2535600813986337444475783791149081),(207,1927602769901633606),(210,6936714435726596800540),(212,10671390806),(214,1531271707766267929),(216,436896998315573313),(218,1139516818529353752),(219,5192923330552536335366888453800098),(221,12544222867120810532889),(224,1585320401457127441),(225,436896998315261972),(226,4612194980716322463769),(228,9445818456958974992544),(230,37783396443444093938540569),(232,1013432526134935672),(233,954842291477094409),(234,77380144799407923139190943),(245,116558500888606),(247,32038858743756181790359570),(248,391859900852183065),(249,206716307046453),(250,12987471685079710531616),(251,1153027618351849617),(252,8892375604549931081892),(253,3579091736499086163988),(254,436896998315253785),(255,9003024538847128756420),(259,10773132750418941878276),(260,10773348923201055662084),(261,9076667373562323288116),(262,95118829191208),(263,95118829854760),(264,125905692565544),(265,90718635196456),(266,125905154768936),(267,125905155432488),(268,1585335794820964381),(269,8892375604548789968948),(270,1139528367697166352),(271,125905155432500),(272,1044931881580167208),(273,1008927826794635420),(274,1026915284114505769),(275,1026911433608568873),(276,1139532216055480524),(278,1324083581899038726),(279,11745419304),(280,513166414703746713126990546507001565298717),(281,11208286248),(282,1531279404817883156),(283,520010942143569022337934106782374604259372),(284,8892362091551488745512),(285,33853944789819433645621292),(286,1531274456680013844),(287,36876406957862187805835326),(288,1031441424602669108),(289,563012082607030357),(291,563016481257619550),(292,3449191),(294,99137230411186905348096025),(295,27251912365739710685320118627375317024),(296,106114751766568),(297,8376944685474137492908523840249896),(298,792724804889280552),(299,1044931881714614312),(300,126035128925836255146295341),(301,1013427027099983912),(302,972894628239057032),(303,277331515718263861816842534956),(304,32038895686787773401235486),(305,547233879785268492816664821893),(306,544999334170394711),(307,66526292647977),(308,563012082338553941),(309,626470506219354896532963442892),(311,5608368711287790272536),(313,123625283020400502434316292),(314,102266259734690),(315,4501428926437111619610),(316,13578406986245611495469),(318,235851754430549),(319,125904349741108),(321,4132561611055247695909),(322,529886093848652081032629764125),(323,105563317805109),(324,7047507506657447968808),(325,13134604260167631282212),(326,4169419075902467743775),(327,8892344059559652221088),(328,1098968479300739124),(329,116553870221337),(332,15385147569556373020725),(336,2535600817008984075443578308411421),(337,10551960975468025610271),(339,6494033127949890265128),(343,1585320400852869149),(344,124825649438156246720233486),(345,5132046386948660105942762339450932),(346,37783433390982036237852701),(347,227057540456527),(348,1044961021926613044),(349,1013428127953821748),(350,1013431426489106552),(351,9445818463007429484711),(353,869298643609600052),(354,131402243891334),(355,8892375568811239186472),(357,544999334170312791),(358,1139543211641413684),(361,1612349146718314534),(362,8117526774614708133940),(363,139101174472756),(365,106114751782952),(366,106114751537192),(367,9076811516241478590662),(368,132503030849576),(369,132504104607784),(370,132506789388328),(373,9003056068993060839629),(374,4949452702198146668771154488107061),(376,131949449191511),(377,123155570753623),(378,125904013918248),(379,4612231017761222754364),(381,107599010100150317097590829),(382,169882734673982),(384,7584071767),(385,37783433336941040000999469),(386,1466420),(387,12550823988),(388,12013690932),(389,116558232887380),(391,9076667382907902787624),(392,32705069114395362032969415778048509946471027081282),(393,792724803009445925),(396,77380144799410672119767247),(397,1139534415010627648),(399,633899657944414607843815456943),(400,959348643239198744),(401,10268737622),(402,103365100077108),(403,1098981675722113076),(404,1098981675118002228),(405,1098976176620339252),(406,77380587593332633128894628),(407,12885237785),(408,633898146196763218805878522016),(410,3547423),(411,477898053803740949862660423772),(413,14020088513050675093573),(424,37783211921961261162004511),(426,1080969471806218304),(430,262470492037476332790507159556),(431,7896161332229927927872),(432,123159664861280),(433,116558501281876),(434,4868335443787030466444542472159367),(435,56494542842844044950830547780462215193),(437,125904350019636),(440,1013416029232005144),(442,6896603643066257636832965005320244),(449,8302007697010741805108),(450,869298643609600157),(451,7121298999745717608488),(452,103916399468596),(453,139100906020916),(454,633901773675301922482066571421),(455,623968933515151820229897003032),(456,106115556941876),(457,8301998720050741059669),(459,1139497575264215070),(461,851275997957562420),(462,123159664394264),(463,139100905775156),(464,111225344864161882050142253),(465,207263780839455),(466,7464322918785112699623181562773608),(467,9298010295745312423989),(469,1026875694917255192),(474,954869231995486249),(480,105014904504479),(491,9076811514592211148934),(495,14056941462203841421393),(496,36573843403010710727557149),(497,1860047126223577158),(501,1585320401322631193),(504,548888),(505,117110606028852),(518,8301998720050741059670),(520,11953940565911115702276),(523,1693478818444943444),(528,1031430430359044148),(532,14094789721718331662344),(535,8302007727800557142149),(536,83570937307177),(541,9445746396066402181280),(547,15053020595190753755202),(551,436884901539864605),(556,14094852772111974023247),(557,563003284097769503),(559,7139670653092602846954268322431005),(561,940940819941250617650820399181),(564,1080950232232017972),(565,703177750449056501326776868884),(567,1860059221925224513),(568,15385147562957692182545),(569,1080947481573662744),(571,1026926276277772352),(579,13209345994634998440004),(581,11695713173775615361090),(583,1612345845901418543),(584,2251609936497299083896645445173292),(588,129661352860747545828704270),(590,9335137994714264248482),(593,196820165476439),(595,22951977047),(596,139102583947384),(597,117110941655092),(598,37783101322570959992520752),(601,1098976177224319028),(603,123314603042287727034376258),(620,454914145603846164),(621,1585320400517324825),(622,436899197472735261),(626,32945590051500394952376348),(628,22951944211),(631,73752887684684618646315140),(636,7584014367),(637,1139533865390080096),(640,1531274456545656852),(642,8117414155484079988869),(644,206716307120229),(646,1873515038850056200),(649,990910679573102740),(653,4612231009513341616157),(656,1860048775491018822),(657,1139536064412590180),(658,188024743452742),(662,4095582550115855319084),(663,1098981672164982836),(673,36573732722546268940443680),(675,1026904286045216792),(676,125358352932996),(677,69219305198682468769243342),(699,34712057847899295556631668690932042118410506027054),(700,9334737122111162384408),(701,27716755543),(702,14094924823110083133510),(703,1139533865389334624),(707,549492487027695647),(718,4612122915425703157785),(722,1477237858623922246),(732,1711436585125765173),(741,2150173131189928875084353894891550),(747,8892402629996791210129),(757,117108995465268),(760,72845455346594921403482248),(763,4612077876679644028959),(765,4464634545523403251741),(767,76473561187221734990135458),(768,76473450380641657678979229),(770,138552828133500),(776,206716307021865),(780,563012082607046716),(787,57181182025807),(788,14027382918),(789,139102516387892),(792,1062977070777794724),(797,626470506366829754536063942801),(800,77379554359460933263442077),(803,1603350194404761668),(806,53332153065504),(814,623990692999277234041215549476),(818,945823971750095858052651909151),(829,876630),(835,279807395833728110513388732462),(836,7464808182514804135206361469042733),(841,37783433305411991298613273),(843,118207701614616),(850,1720443784716337231),(858,869298093987979409),(859,25233924197),(865,16040706222),(867,12885336089),(870,115465993126336620340576303),(871,1098981675117879348),(872,7707625170970856638685789620125724),(881,66528238821458),(883,954868682239672361),(886,188030850629726),(887,436899747228794912),(888,37782326446705681499455508),(892,15790962430028167135282),(896,1585320401457242144),(899,9039760383413524357277),(901,117661972824128),(903,954848891298914397),(922,16980549684),(924,16443547700),(925,16443416628),(930,37783211944483109334548540),(931,14020088509751603200059),(943,563016480854884414),(948,8322211925),(953,1080932088410931287),(955,15385052987366054330388),(958,32040039443471537736613919),(962,16107888772),(966,227054990139423),(967,1751936540138848260),(968,869298093987987615),(971,1751958533056086060),(972,1842008532686258180),(976,954849988797194324),(978,3547445),(979,1711436585998581852),(980,10200981545),(984,1139516821281816738),(987,3547417),(989,117661972529180),(990,4316975014095111045152),(991,3547421),(996,3252517),(998,3252519),(1000,3350823),(1003,1720443782971244575),(1004,12684894363),(1005,64684652355611592850325589),(1006,14352044320389790793794),(1007,14499618272979467206722),(1008,5192923329947888899567644306800796),(1011,9002970472558433034292),(1012,210021687206001),(1014,1153060608667254963),(1016,14942340130748496445506),(1018,563012082606784560),(1019,132506252222623),(1022,3252537),(1024,3350841),(1025,279807698323500492044639010848),(1026,124826092304153396034289690),(1027,262462633392378466706752110620),(1028,2150158270771006118244577152696351),(1030,32519705020853701596584455240803633361169597022254),(1031,61147003104702867600267799411873644610),(1033,138546787024920),(1034,9445872513900143747292),(1035,227056735289431),(1037,37783027477041820805316652),(1039,3252549),(1040,3579091739247999762464),(1043,954868682239672345),(1045,14362001473),(1046,126035018123768025208995866),(1048,14610298737421724516418),(1049,9445746381771072995481),(1057,1135011021691519029),(1061,15938549880221713530900),(1066,3514711),(1069,20771641868176076345114081326856044573),(1071,391859901187727385),(1072,959372834509135924),(1077,210013230948383),(1079,3514721),(1083,563012082606768176),(1088,9335011874131072393349),(1090,37782068079683264107937804),(1091,3481959),(1094,95118292983860),(1100,8892344074404938391697),(1101,3481969),(1102,134698496884788),(1105,134153036398644),(1106,139098758094900),(1107,66528238878807),(1115,9335016377178527531072),(1118,16443228326),(1119,105563385004096),(1133,119860593524856),(1134,1139514621251829812),(1142,4612231009514147192884),(1143,2150173130585465956269840052797468),(1145,1032498816114906718314271637556),(1148,549501283724935238),(1151,134698496589876),(1153,689132665597231156),(1160,139101174136884),(1165,139101174267956),(1166,10268737656),(1167,1697919188905623599),(1175,8117553797861739757620),(1176,7859114711802325475380),(1192,4612231011162609066013),(1197,1031422181739896884),(1200,1720435537103675423),(1205,4612231009513811648564),(1206,556765430383690311989055024480703474016285),(1208,1153060607123234868),(1212,15053020597939398524959),(1213,954846692007116865),(1214,1612355194434920486),(1217,8120721461),(1218,8117526774614707970100),(1224,125904350126132),(1225,1261025489527668753),(1227,117655865049153),(1231,8117540287060575985716),(1232,933444573054567718107344601165),(1233,15385327715191540777061),(1239,8892344059557907267636),(1242,139098758209588),(1243,77380587593326032367927348),(1244,7584096343),(1249,7637744768020833730696),(1260,122114716118264213965963270),(1263,1026937271394050132),(1265,8855464092651978825812),(1278,62569032400989367489888392),(1285,1585320400316006429),(1296,1860048775491076134),(1301,864774699459543081),(1313,210015110283326),(1314,9445602263833278513314),(1319,3416421),(1320,2353039321721917269672125079879748),(1321,3383639),(1322,1544791852162007108),(1325,3416445),(1326,3121505),(1327,309521886338974382107604516896),(1328,37783433323428041827393568),(1330,9445602263832338890897),(1331,544759509646406076895413289100),(1332,487302462271839712901214072402293907849222),(1335,3383679),(1337,37783211921961260960677919),(1339,3121521),(1340,37783212016548400826384464),(1344,4612231011163414175761),(1348,563016481458921557),(1349,563012082606669862),(1351,725145517147291678),(1353,869283245211238424),(1355,3579091736498750930976),(1356,4501501003276764282912),(1357,4058720597062372016160),(1359,55531646148646),(1360,210013029621791),(1362,3416405),(1364,1008928926910234782),(1366,37783211944482009554321440),(1367,210015110414430),(1368,3449173),(1370,8120885333),(1372,8296317647994511975608708990410760),(1374,37783433377478384651042854),(1380,689132664657707060),(1382,139104663568468),(1387,262470492037476332793191841836),(1397,633901773675207332047424340128),(1400,563003283292282909),(1401,80273342496888),(1402,9445872508949925167261),(1404,1720510308726587443),(1406,279807698175895012607363776544),(1408,77380587377115861690359832),(1412,115465993126336620609208367),(1415,3383655),(1416,1589788262325714952),(1418,9335052421375286984858),(1426,14056873898312282120217),(1427,227055460081726),(1433,4612231011163079073852),(1434,1711436584387518493),(1435,1711436585662906428),(1438,7969714102104837128325),(1441,3449175),(1447,31435650401713008331194376),(1448,12987070831177568526368),(1452,7047219239443092963360),(1458,117658348167263),(1459,1535784652907249672),(1461,119688268305299409180672066),(1463,4612208489316315996220),(1470,1085491218207752349),(1471,1026926273861558336),(1474,309521886338924840862301519904),(1477,3514697),(1488,3547433),(1490,14020592917858611003484),(1495,9445872506201683009693),(1497,15385147558010427047996),(1499,7221142000137944994869303342424100),(1502,4612068869480053448724),(1506,1878051627853185044),(1508,864776896871931929),(1515,106115690856478),(1520,27716730967),(1523,58337681405932862709162129),(1526,188022327492639),(1527,66498779238544706290983045),(1529,14020088513050473570349),(1530,12544240884268098887705),(1536,1720442133703827487),(1538,9445872482558760181905),(1540,22951944223),(1544,954848893111279748),(1551,37783211899442161231568916),(1555,210014909112414),(1556,210015110439006),(1558,4612122919274463871008),(1560,1139532216055480440),(1561,2150128559605231334346751075393563),(1566,14429388830),(1567,3121509),(1569,105563384447006),(1572,14429487224),(1574,12544308441011691626564),(1576,197368176328774),(1577,1720437186371412047),(1578,1585320401255530525),(1579,309519165997544756919495245870),(1580,287231409033736142290602426388),(1581,9003002018649834406021),(1582,12987016787981905371153),(1588,9445602257235269124253),(1604,118210385412126),(1605,8781442908838572581009),(1609,563016480854868028),(1613,544999333566275615),(1617,4612231011162609123357),(1618,1711436585461653564),(1620,14020088509750529450013),(1623,1711436585461653596),(1627,1013429776952729720),(1628,9335137974920974377105),(1629,210014908588079),(1637,1932101420115869704),(1638,14020088513049668231213),(1641,562997787680579615),(1643,13134604257418583777348),(1644,5645266702485080916033),(1657,131956697137257),(1658,1085473625552068770),(1660,9003002018100078477460),(1663,1139543209829220512),(1669,4612231011163414446111),(1671,59156568563266547544185103954687098884),(1681,1153027620096835759),(1682,77378373745327714468077713),(1683,31435650401713008196976648),(1684,1711471770639171676),(1690,73752887684684622807072900),(1692,13577312605488242360365),(1695,37783211944482007742152735),(1698,14942340134597927993410),(1699,35062427860559644097486873),(1701,196825936961637),(1706,196820165501015),(1716,25300811863),(1718,130307430326404),(1726,25233924212),(1733,1585320401456799761),(1735,188024743510103),(1736,1720563081526566943),(1737,563012082606784572),(1744,12544222866020157857817),(1745,9335137996365948010660),(1747,14161526950),(1751,12987016787982039638033),(1753,3579091739247999860768),(1754,77380144857966263972503728),(1758,4464634545523403767840),(1761,436900846740570144),(1771,4501514514074706370585),(1774,4501514514075646296096),(1776,972865490711117959),(1777,309520072249205632218847215648),(1781,42540427918933105754469532497816829984),(1783,4501514520123631452240),(1784,1585329197751713884),(1788,12101573076290526978065),(1790,9445872513898264404125),(1808,9445818463007429746864),(1810,15638233129),(1826,66528037494869),(1828,4612172460519766794272),(1831,108209708009452894366793734),(1832,4612181467719021535264),(1840,1585320401456848913),(1845,188022595969055),(1851,37783211944464413677051933),(1852,68727597703255),(1855,13577312602188096593959),(1858,131956697145449),(1866,14429388824),(1867,8053768216),(1868,210015110438974),(1869,1585329197751197713),(1871,131951663906902),(1885,126035128804232467466305562),(1887,106115691282594),(1888,5608476799326570840088),(1892,66527433515093),(1901,27716673567),(1913,1720437185901502495),(1915,9335137974922853712048),(1921,10268639262),(1922,10671390840),(1923,702645112807268373),(1927,8859353118),(1938,79172890468361),(1939,83570937307189),(1941,13134824938198975479909),(1943,9076653866057613426775),(1946,1008889887535661097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695201 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1c46a81ab0179 0xe6402bc90100ea 0x27e4808565122e 0xda41cc8c93122d) (w 0x240404f805780ae 0xd1400d833f022a 0x203a04fc3450132 0x140411a89530806)) (q (w 0x250406c895119fe 0x2a944c189190212 0x22c444d88ab14b6 0x48400487210e7e) (w 0x16ec2d685b70332 0x6c19f85e10bc6 0x45447a40a1813e 0x33fc48940b78ace))) (q (q (w 0x130408a838f1202 0x66419f80b70bca 0x27c39f88b310de 0x2405087210036) (w 0x6cc09089188143 0x27c00d80a1034e 0x249c0d980988143 0x195400d809f0142)) (q (w 0x2660ec83e48037 0x2b5a00dc3430035 0x27e2dd886b0d4a 0x2a050ce7f0285) (w 0x1b7438686c105d6 0x134c00540b78dca 0x1f457940bd899a 0x18c0ef89c306ca)))) (q (q (q (w 0x2e4041800a81b3 0x18c0ef8cb701b2 0x20e08a8f2680c7 0x275206cc2ed0a29) (w 0x3d64e289c90aca 0x2de40a8699016d 0x4263288ccb033d 0x2bf43a583b30095)) (q (w 0x69c6eb8a9b1006 0x8fa025c5bb0d66 0x16c693410f8d66 0x8b40674119880e) (w 0x42048aa50492 0x1de410488cb119a 0xbfc1b683b1063a 0x172c56b87c90f9a))) (q (q (w 0x15743a1872d16d6 0xec417e40018ade 0x172c3a18ad70002 0x348a000c56f0aba) (w 0x375c51a40cf85b6 0x23c40db89550986 0x1d3c5758d25038e 0x2ebc6fe87050e82)) (q (w 0x274c1cc87330aaa 0x47a0a2c0090106 0x1554091878501c6 0x20c50d8145032a) (w 0x22040ee8158823f 0x33e42008d271e4a 0x16ec0d3812301c6 0x4844aa84c119e6))))) (q (q (q (q (w 0x5140ca8a35023e 0x274c50d85550732 0x2da071c7330106 0xb8c40a82e50e9a) (w 0x2de00481950bfe 0x12a08fc0230821 0x130409089550ca2 0x186c05b8a350097)) (q (w 0x1d4c04189d30aaa 0x24d450d856b0e66 0x8ac510414581c6 0x21ac34480a0828f) (w 0x1acc30b8a21033e 0x293c44d8a6f0b76 0x21a4433886d10de 0x1304090895509b6))) (q (q (w 0x286c5168a3519e6 0x1ea40a28a250e56 0x28c0594145922a 0x95446d86d3005e) (w 0x2c54034869f0316 0x4c0ab8af30fda 0x7b4091811b0672 0x33fc0908ebf045e)) (q (w 0x17fc171826d0e7a 0x38c0a281950116 0x20c4e985550f52 0x2439984eb122a) (w 0x1d4c30d804a8027 0x4c5008563122a 0x30f2025ca1b146a 0x51c18940a38b76)))) (q (q (q (w 0x219c02982dd0eee 0x17b469388f110d2 0x33cc26084070232 0x69c06b8a25146a) (w 0x12c051812112aa 0x286c0098a01122a 0x12e3d4808313a6 0x22c1cc82e31489)) (q (w 0x12c0ca87a90012 0x28042b389350aaa 0x20c4e98a1b0026 0x69c2638ddc8027) (w 0x7dc4aa88f10b76 0x24d404189d30242 0x2451a87430ada 0x245400987891472))) (q (q (w 0x3c624404b9436 0x8bc36b818a801f 0x1f403483850172 0xb8c0ee81f717de) (w 0xc0c11b40538012 0x1d0c30b864b1542 0x362c4338a6f161e 0x27b4516805311e2)) (q (w 0x289409089551892 0x28e4500800f1436 0x20c4e985550146 0x15b449a85590ad2) (w 0x1ea450d8a390aca 0x4e48a80130096 0x13ac2aa8c5b1891 0x24d42b98a010a66)))))) (q (q (q (q (q (w 0x20c4e980391472 0x17442a5404b8026 0x14431440b98b9a 0x1834275873d05be) (w 0x92028c1e10a66 0x96004821700d2 0x1f403486b30749 0x280439b804a81c7)) (q (w 0xe451c89350ae6 0x12e009808313a6 0x280439e8d4b05bd 0x24c45d8b0f0ae6) (w 0x24d41be804b144a 0x274c01c8a390e86 0x186208cc0130106 0x12c51281190b52))) (q (q (w 0x28e451a893506fa 0x4c04189d30072 0x30a436680008097 0x296c537889b17e6) (w 0x4ac3d787ad0f66 0x635980d70e86 0x42e484250211 0x28b44788f250346)) (q (w 0x52000c65113da 0x9403184cd0c0e 0x5600381e10e7a 0x647884c50001) (w 0x416e801503ed 0xe451c85dd0a3a 0x186c51a808313a6 0x2804000cc490012)))) (q (q (q (w 0x4844aa855500a2 0x312200ac08313a6 0x225c6fc88f101c6 0x33cc2038299104a) (w 0x15540288a0103c2 0xe451c8a250d0a 0x5451a808313a6 0x174c0008954802b)) (q (w 0x542aa80b91402 0xc54219865c8003 0x1d0c30c88f91bde 0x33cc51c8a250d0a) (w 0x16a40008039146a 0x274c48a804b002a 0x63d480130106 0xf9a00ac4eb01b1))) (q (q (w 0x3140ab87d9076e 0x236c00a86fd0aa6 0x724305831909a2 0x2804275853303aa) (w 0x28e42aa89350ae6 0xb8c00987870072 0x56000808313a6 0x54012c00916f9)) (q (w 0x404189d30026 0x14b452782fa802b 0xe9c09583570f5e 0x1ac40088ebf07ce) (w 0x2430b845d0f0e 0xea445e81fe8023 0xb4c3bf84010456 0x293c5878a6f0c42))))) (q (q (q (q (w 0x4ac30b87af0f5a 0x1a0c3a187270022 0x1054217802d0906 0xb8c4f6864b1892) (w 0x8e451284d10b52 0x66c2b080d103a2 0x3c9400a85d312aa 0x15cc50085331132)) (q (w 0x274c01c8a39126a 0x4c2aa80010106 0x274c0008025122a 0x4543d480130106) (w 0x4603581128003 0x28844358d390141 0x28b432886b3033e 0x226c53785bb0982))) (q (q (w 0xfac433886d10de 0x286c000812112aa 0x30c2009c915146a 0x2dc17286991c42) (w 0x1ccc1e3819505c6 0x30c43b3863a802b 0x954019803719f2 0x1ccc17187b1045e)) (q (w 0xb60048c4900d2 0xf9c75f8333054d 0xb8c6248069005a 0xb600483c7032a) (w 0x5ac37084d50fc1 0x1a8411186c31552 0x3afc1dd83d50116 0x136451240338012)))) (q (q (q (w 0x4bc12a82e50402 0x1ec4624822f00d2 0x28042a0803307ce 0x65409081ed005a) (w 0x2467f82e3078e 0x4845788954805b 0x34450d802d1472 0x40098915126a)) (q (w 0xa6c1078c48805b 0x3afc04586a102de 0xe640ca8cff07ce 0xb400982e3078e) (w 0x161400540138012 0x2c442f640338b2e 0x4844aa81a70b76 0x12e4788f250986))) (q (q (w 0x25542dd8b59070d 0x34fc1b4804b0242 0x4844aa81a70e4e 0x469f83170002) (w 0x4844aa81a70e4e 0x245401680131472 0x4e48a86c71436 0x1d5c271840304bd)) (q (w 0x2a9452d85030a02 0x4e3d48012805b 0x66c74c8189184d 0x1efc537812112aa) (w 0x1d0c3ad88c51176 0x34451a87270002 0xe451c837d122a 0x1852025c9350026))))))) (q (q (q (q (q (q (w 0x18421d82bd196e 0x142030c1e90a66 0x28d401c8a390fd2 0x32bc45d8a6f0b1a) (w 0x28e4000800f144a 0x4c2c68a350072 0x1bcc129400f8096 0x2a9452d85030eae)) (q (w 0x1d0c39387af0f5a 0x18f2028c7b71096 0x61c379812b086e 0x1de461385030a02) (w 0x23045878a6f1562 0x4aa031c6b31176 0x35c4788f250346 0x204108829a8107))) (q (q (w 0x20c16e83871d7e 0x1d6c3ab83690d06 0x2554328805100c6 0x1d0c1218a250242) (w 0xe451c87270002 0x35c0258a350026 0x24544e9800f1402 0x9d2007c7a90012)) (q (w 0x241cd404b8012 0x18e00482c280a3 0x31a2041c0090709 0x243d8408b8012) (w 0x2de00488dc8143 0x24c205cc00914c9 0x2467a40c58012 0x38e0048cfe81b3)))) (q (q (q (w 0x1902084c00917cd 0x2475f41138012 0x4be00483c08233 0x30120a2c009135d) (w 0x241c641478012 0x56600485fe82af 0x18020b5c0091971 0x244db416d8012)) (q (w 0x61e00481f682df 0x10820c4c009032d 0x2424e418b8012 0x67e004820a832f) (w 0xaca054c0090151 0x244cf41a38012 0x7260048288836f 0xc3a024c0090091))) (q (q (w 0x2403f41cb8012 0x85c04382208013 0x8da03fc2e50e6e 0x28b403f8a250c96) (w 0x1ec624853313da 0x1e1c03088f100f2 0x22ec5378b0f05c6 0x5940a0813f02ce)) (q (w 0x1d6c46287bf0336 0x28e4393837d0e86 0x448a80d10072 0x9449a87f712aa) (w 0x18600989d3001e 0x32ec04b86bf0561 0x1e3c3ee822b0766 0xb943e382570f2e))))) (q (q (q (q (w 0x8414082090806 0x1bc42808a250402 0x4f40308a0117ea 0x5940b3813f0282) (w 0x2ac43fb89550336 0x22ec46087bf14de 0x28b4000875b118a 0x344171872713da)) (q (w 0x9449a837d122a 0xe451c8743001e 0x175a000c01313a6 0xa5c02280b5058a) (w 0xfb41de8119052a 0x1e1c26b81e90172 0xcf43d48000801f 0x1402000c115122a))) (q (q (w 0xf7c53c401396ce 0x863428caf0d66 0x4022c2f1141d 0x283c27c8a8e80c3) (w 0x47c00e407b8002 0x3144251401d8412 0x7418e86f50dee 0x3441be87c9103e)) (q (w 0x2fcc2d288ef1062 0x170c45d87f31046 0x109c18088170a8a 0x283c51689ed0ca2) (w 0x28e43a187270002 0x13dc30d8a1b0072 0x2f40a58188803b 0xb740d6860d126a)))) (q (q (q (w 0x9341de8a010a7a 0x208c4208955003a 0xc0440b85a90b8e 0x15545078651084e) (w 0x18450d89150002 0x2c24406401d946a 0x225446780930b72 0x170c44388bb10ea)) (q (w 0x355430b88170a8a 0x1a143a187270602 0x3c940d7812a80ff 0x33cc03f408791e2) (w 0x28e403d801d144a 0x27b40308a1b0072 0x274c5078a35145a 0x26e450d401d8002))) (q (q (w 0x1ee0008a0f0072 0x5f200ec7a90039 0x9440258f050292 0x1fe1de808307ca) (w 0x24e233846114a1 0x1d0c21685c311f1 0x24e2368092812f 0x7648a833d0039)) (q (w 0x28d451c807b13a5 0x98203dc915067a 0x29bc7358a4301f6 0x22ea05ac5bd14a6) (w 0x1d0c393875b0a42 0x450784270ca2 0x315c25d810e8173 0x2f63a18ad704c2)))))) (q (q (q (q (q (w 0x286c2c687a900fd 0xc042e389551372 0x1fe14e8001141e 0x2c3c537848f1d31) (w 0x280406b823d1082 0xdec49a80bd00fe 0x2a3c05c837d06da 0x109c2de85c30b8e)) (q (w 0x27b418086511372 0x24540008a0f145a 0x28d403d801d13a6 0x23c200ec915067a) (w 0x283c54b84c3028e 0x16cc01c8a1b0002 0x5b450d89350366 0x450781950072))) (q (q (w 0x1ee4e9801d122a 0xf94041822f1915 0xea417c81c70f52 0x2abc52188f10d62) (w 0x24d443388d11b16 0x1bb43498a5310aa 0x24544e9801d0b66 0x109c03d8a390e86)) (q (w 0x286a03dc001141e 0x274c00e807b0fee 0x1da40a6891480f7 0x64a03fc001141e) (w 0x286c54787870682 0x1ec50083bd00fe 0x24540c089d3003a 0x1fe17c83e480f7)))) (q (q (q (w 0x28943f8843d13b1 0x282c3268a9709ba 0x109c51689ed002a 0x1194258835c802b) (w 0x59c2f38141027a 0x28e41be856d02ca 0x4ac02a8059002a 0x7451689ed01a2)) (q (w 0x16d448a81a713a6 0x4507807b12aa 0x16640678156802b 0x15656681950732) (w 0x1a0c34881911449 0x206c257837b0eb2 0x2a5c3a1886b0d62 0x28e439381f5155e))) (q (q (w 0xb8c00a893500aa 0x69c4e9801d13da 0x1ec4aa85b5122a 0x28040008a0f084e) (w 0x219c46881bb0f52 0x1efc5528a5b110e 0x214c52988550f6e 0x24543768857109e)) (q (w 0x283c03d89550b6a 0x3b6c3d640158002 0x3c49a80d1010e 0x283c03d8955004a) (w 0x5450d89150002 0x1ea400e89d305c6 0x247200ac915067a 0x130c6e1401d8a0a))))) (q (q (q (q (w 0x38c0b5819911e2 0x450785b3002a 0x1564e98a3900c2 0x15b459a8a5d1be1) (w 0x294c6c7875a80b3 0x37c4434886714b6 0x22ec52986ec80f7 0x450785b3166a)) (q (w 0x21e08680148107 0x398447880531239 0x16d43768a5310ce 0x27f205cca0f12aa) (w 0xea4478809902ea 0xcc5568a730356 0x283c17180b90aaa 0x6ac6e140b992aa))) (q (q (w 0x280205ec5b50986 0x23c403680b90206 0x25540418935017a 0x540008a0f010e) (w 0x1544e980610e4e 0x2fcc53b800c8173 0x219c537809e801b 0x23c42568e9b0d72)) (q (w 0x22c0c389550592 0x24d42b481d9021a 0x16403d8745001a 0x27b43c485b30e86) (w 0x1c9c3a98015145a 0x13042ee8001141e 0x1544e98a350cd2 0x100452a400d8172)))) (q (q (q (w 0x146421386590dda 0x12bc276804d117a 0x299c05789fd0232 0x1f400282630be2) (w 0x3ac17c891d020e 0x24d450088f103b2 0x540418b6f017a 0x21c4aa85b50e4e)) (q (w 0x2472026c001141e 0x5405e88f100ce 0x21c4aa8001141e 0x15405c800d009a) (w 0x19645a7400d93a6 0x174261804d884e 0x5ac0cc88f100ab 0x16cc4e98a3901c6))) (q (q (w 0x5643508dea80b3 0x33c0cc83a90232 0x2b340ca80e307ce 0xb8c2d98a390ed2) (w 0x1448e407b93a6 0x23444378e6111e2 0xef408c8a4312aa 0xdf449a80990752)) (q (w 0x5402282e300f6 0x16cc006836913a6 0xf92002c001141e 0x11617c80810232) (w 0x16cc326880904ed 0x255402288f10356 0x5ec0bf813b021a 0x15642b48a0101d6)))))))) (q (q (q (q (q (q (q (w 0x28b44f685550aca 0x13203dc1d90e86 0x13602e84c30356 0x3ac0bf804511e2) (w 0x4344aa81031402 0xdf449a81d90b66 0xda4002806100b2 0x283c00a89d3001a)) (q (w 0x16cc026405d8002 0x186c253825e809b 0x1d5c341829b044e 0x296c5a1886f08c6) (w 0x290c46588cd11a2 0x27f41d4811900ce 0x23c417c804507ca 0x28040198485009a))) (q (q (w 0x17408689550206 0xdec49a81d900f6 0x1c9c3a1837d06da 0x1403086c500b2) (w 0x274c00a89ed0b66 0x4507800d06d2 0x142278f02800b 0x74478400d802a)) (q (w 0xda443385990382 0x116c046878d1472 0x6c4500810d12aa 0x283c2d98005084e) (w 0x3449a80150002 0x16fc0a08eba800b 0x760838064801b 0x21c4aa85c702e5)))) (q (q (q (w 0xce51a8001141e 0x28040c9810317ad 0x540f3825b0f0e 0xce01980051436) (w 0x1bb400c809110ad 0x20441e882cf123a 0x27b41d785c7164e 0x25540008a0f145a)) (q (w 0x7944788199021a 0x9740ed893506e6 0x540028a1b0a72 0x5400e803313a6) (w 0x274c66c8014803b 0x28043b484e10066 0x1dc0008a0f003a 0x12a2000c0051436))) (q (q (w 0xe44e940058b16 0x47401840159472 0x1c346d1401d822e 0x13540054033902a) (w 0x2ac18d84fa808b 0x1662778030809b 0x35202ec3450001 0x48447b8e9b10d6)) (q (w 0xcfc3598a6f121e 0x226c4dc891f1212 0x22a445988b110de 0x244c48581f30982) (w 0x186000805d08e6 0x18200dc01b0001 0x271a030c0010686 0xc6c50140658072))))) (q (q (q (q (w 0x18f40a1863e80cf 0x1960328a1080f7 0x1df203ec33f0001 0x3a644d088f717e6) (w 0xdc40908c290e86 0x18448486b3050e 0x296c487891307e2 0x1cfc4548a6f1156)) (q (w 0x402e84730e42 0x11cc390826480c3 0x184000805d1226 0x206172832c80c3) (w 0x31546a287010fe1 0x117a041c1b91416 0x28443588f5053a 0x2c041f388f70732))) (q (q (w 0x29bc43780750242 0x7cc48588a91166 0xfc448b83710f06 0x44848655121e) (w 0x18402e890105c6 0x4b440d8056810f 0x342c2dd83b3155e 0x23d409088f710d6)) (q (w 0x240448783f1166a 0x29bc4558a5b00ba 0x1cfc459886f1152 0x15e00086550e42) (w 0xc6400586c31b69 0x14cc1eb85550d06 0x241c4218c9300e6 0x23d41c783e706fa)))) (q (q (q (w 0x15c48580250f0e 0x1c8439f88ab14b6 0x18417180010caa 0x1d4091873d0ea6) (w 0x2424043805d1202 0x2e000833f00ba 0x1b7405086c104d5 0x1a6404081f90066)) (q (w 0x804101890d05ca 0x1843c182e300ba 0x954064813080af 0x2be40348555063a) (w 0x16ec0f6822f0bd2 0xc41b483990142 0x2c041f3809d0236 0x1cf409081930246))) (q (q (w 0x13ac399805700ea 0x6c3d28a6f10de 0x242c45a88a91166 0x245c1b8878303e6) (w 0x448486550e42 0x17448082e30016 0x185c181401b80c2 0x18c434182f680af)) (q (w 0xb9410b82210056 0x46c0188057121a 0x6c3a1837b0246 0x184390890105c6) (w 0x17400089090caa 0x2e000833f0016 0x242c54987870325 0x2f8403a857b0b8e)))))) (q (q (q (q (q (w 0x2c39f88a900c2 0x240400086550e42 0x2e000833f00ba 0x2a00dc5950451) (w 0x289a005c0010686 0x2582015ca130072 0x19450240578b76 0x18603389f680bb)) (q (w 0x17455a80a500cd 0x53c4e340678afe 0x1a3c66b4081940a 0x10344e340878676) (w 0x170c62984588117 0x2463b4826e811b 0x2cf204cc57508d5 0x276005832300d6))) (q (q (w 0x27e005825b1885 0x27600581d90139 0x2050c59901cd 0x171c6b440ab9cf2) (w 0x1c8464d809e815f 0x1954000833f0002 0x2c00080ab06c2 0x27e00080a5026e)) (q (w 0x27c12d806f06c1 0x4390800b0caa 0xc8c2aa8052813f 0x239c50682dd066e) (w 0x25245b28e611852 0x2cd449481d9021a 0x22cc52d8a6f10de 0x195439f88ab1152)))) (q (q (q (w 0x271c07780010e42 0x14e04f800b00fa 0x24a205cc10d0015 0x1b40508a0d0bf6) (w 0x2d9473088e702d6 0x22cc43780b91292 0x271c032805d0e7e 0x2844390865500fa)) (q (w 0x2c0008053013e 0x419f870a80a7 0xef43d0406580a6 0x1e1c171883317c2) (w 0x1cfc454881713fe 0x2ad403287210caa 0x400580ab06c2 0x1954037406d80a6))) (q (q (w 0xf1c036876900c2 0x4029872100ca 0x2744a8892880c3 0x271c4fa853b0caa) (w 0x14c030807d0116 0x398410e40658002 0x5e40058a0d02d6 0x8b43e884b680db)) (q (w 0x15c06a87490086 0x36bc613857d1442 0x2d94435806d0d66 0x21bc44d80b91292) (w 0x22cc4588b0f14de 0xfc4390873f1152 0x1814504800b024e 0x14c030807d00ba))))) (q (q (q (q (w 0x432a800100ca 0x14e2b882308087 0x2e02181150015 0x2e2c4548a6f0851) (w 0xd0c00540439166 0x29413f40018002 0xdaa005c00102e2 0x2e00580618002)) (q (w 0x1cf40e5406582ee 0xd3406f82151146 0x1ce448b806513aa 0xc2032c0010016) (w 0x48c17a824101ca 0x1e12036c001060a 0xb5c1f3406f81f2 0x403a8783032e))) (q (q (w 0x2760c583e680fb 0x2fc03e806f0369 0x1be00080650016 0x1be037834d00d9) (w 0xd3445b82151235 0x2940378909132e 0x400584f700ca 0x246c10f878480cb)) (q (w 0x124579406f8002 0x2dc1c580e505c2 0x56c17a82e50482 0x8544dc8a35060a) (w 0xb9401940498002 0xce00082150f02 0x255418282411e09 0xcc51a83010b8e)))) (q (q (q (w 0x3122019c0010b16 0x19404fc3050482 0x65c04e40a18002 0xd1c4e9819505ae) (w 0x24544dc8a350092 0x2845078a390016 0xca005c00100ca 0x283c0058a1b00ee)) (q (w 0x2e0328a390142 0xce000827f1211 0x3627385610019 0x2182024c3090fcd) (w 0x402440658002 0x2762ba87a68093 0x29a43ac40a18d16 0x14943798b33092a))) (q (q (w 0x109c371803b07c6 0x19541b48321114e 0x294c587815b05ea 0x1c6c45588a914b6) (w 0x1b401983f10016 0x2c38d8d7d0002 0x45412086968157 0x2e60008033060a)) (q (w 0x1dc1ce8e790015 0x2ae05580b90a3a 0x2e611980470185 0x3404783b10aed) (w 0x296c05087430fae 0x11c16d8254811f 0x8cc0ad821500c6 0x205c4e840478002))))))) (q (q (q (q (q (q (w 0x1cfc4548047138e 0x90401880b905ca 0x2c38d830500da 0xd3410a80490696) (w 0x1b600087390156 0x191415c80b90061 0xd3410a804900da 0x1b600087390156)) (q (w 0x4036836b1229 0x4036809e8143 0xb941278a34813f 0x1241b48af30172) (w 0xd1c038821502b6 0x28418282410e72 0x4036809f141e 0x11c0248af28157))) (q (q (w 0xc141208739042a 0x403680ab13a6 0x109c2d98820808f 0x1dc50d856d0366) (w 0x274c2558935008e 0x28404f8a0f0156 0x2e000800b00da 0x4484801f138d)) (q (w 0x15b41c881a4808f 0xdd2024c0010e1e 0x1c945528a5b174a 0xe24193406d8002) (w 0x7bc37c409f8002 0x9f41bb8639075a 0x6c46168e510196 0x1d0c2d981c3155a)))) (q (q (q (w 0x427081bf0e4a 0x2ae000832a8143 0xca205ec0011119 0x419240c38002) (w 0x33e00080f68197 0x3e2068c00101c9 0x41c040d58002 0x396000820681af)) (q (w 0xd3a073c00106a5 0x439a40eb8002 0x3de000873a81df 0xc1207cc0010e71) (w 0x418340fb8002 0x41e00082d68207 0x2272087c001073d 0x456441178002))) (q (q (w 0x47e00088a28237 0x142096c0011149 0x403140518002 0x4c600084b280c7) (w 0x14ba05bc001016d 0x447941378002 0x51e00088fe8277 0x246a0a4c0011221)) (q (w 0x4066414b8002 0x31600080c4819b 0x256a0a6c0010d9d 0x44b5414f8002) (w 0x566000897082af 0x26420b2c0011309 0x447641678002 0x5b60008ec082d7))))) (q (q (q (q (w 0x201a0a2c0010289 0x44da41718002 0x5d6000857882e7 0xaea0b7c00102dd) (w 0x4315417b8002 0x5fe00082d482fb 0x24ba0c3c00107e5 0x40c541898002)) (q (w 0x64600084e48317 0x6720c9c0011a1d 0x419041958002 0x66e000819e832f) (w 0x146a0cec0010da1 0x42f5419f8002 0x6ae0008812834b 0x36a07fc00101fd))) (q (q (w 0x40c240db8002 0x6b600082cc830b 0x12aa0d7c00110b5 0x407041b18002) (w 0x6d6000890281c3 0xe42078c00101e1 0x423441b98002 0xe00080028377)) (q (w 0x68a079c00101e5 0x410d41a38002 0x74600082148383 0x84a00fc001003d) (w 0x403841d58002 0x6de00081b680e3 0xa420ebc0010419 0x40ad41d98002)))) (q (q (q (w 0x77600082f482b7 0xe0a0b1c00102c5 0x407441df8002 0x72e00081ca81d3) (w 0xeaa085c0010215 0x34a403640018002 0x1b6392874314b6 0x3720f1c0f30061)) (q (w 0x6e4061406980d2 0x138c0a0882c81bb 0x7963a485c10abe 0x77a0f3c4a90c09) (w 0x1df2008c5370022 0x30a44d081cd06fe 0x29bc38f87431d32 0x2e20efc6b31152))) (q (q (w 0x241c0da81ed85ca 0x7740e8800b13fe 0x241728912836b 0x1da4019873d022a) (w 0x6ac05b822f036a 0x7be0ad81d101f6 0xb9405b822f0011 0x3ec51a8a3903e7)) (q (w 0x1cf41a5815b03a2 0xd2c0f341f583de 0x7be00581ef03ea 0x3e40b381d90061) (w 0x2fc48a41d983a2 0x7640fbc3c703eb 0x2ad401941f98246 0x28d40f681d883ff)))))) (q (q (q (q (q (w 0x7e40ff81d1122a 0x2c14941b5836a 0xd2c0da41ed836a 0x199403c88f0836b) (w 0x31244aa82c7075e 0x70402583570242 0x2ac428084010132 0x212c46088cb0f7e)) (q (w 0xda459b806d110a 0x1c9403881dd0192 0x14449a857313da 0x7441728009045e) (w 0x28d40ad873d01f6 0x12e0da81ed03de 0x3ec0a780e10061 0x2ef43dd406d83ba))) (q (q (w 0x138417280b900da 0x7440058a0f146a 0x12c0f781dd0192 0x95a025c1ed036a) (w 0x2661718063045e 0x2c4ff89c505ca 0x2e6025815b03a2 0x72c4e881f313a9)) (q (w 0x12c0ad81d101f6 0x18140a589c6836b 0x2c3b481b50e7a 0x6d605c804b03a2) (w 0x248c4e986550399 0x72c0ec806d1202 0x56c1b4873d0246 0x6d60da80b90096)))) (q (q (q (w 0x2c17280990e15 0x6d4025815b03a2 0x283455a8a348097 0x12e05c81b50096) (w 0x2c09181d912f5 0x5da04cc00b1402 0x72205cc12303b2 0xce46248177804e)) (q (w 0x2e451c80b7045e 0x7740ad81d101f6 0xebc61e40b98e7a 0x22ec5378e99036b) (w 0xd2c49a8573166e 0x26405c872503f2 0x56c1b4812300da 0x59c1b140998096))) (q (q (w 0xf1c50080ed0016 0xd2c0ff40b98016 0x7620e0c0b90132 0xda40e88167049e) (w 0x283c038804b02b6 0x6ea0e4c0990382 0x217c3dd814f049e 0x7740e880fb0016)) (q (w 0x12c362815b06d2 0x26450780b900e2 0x2660e081c9122a 0x8bc19c81770f09) (w 0x328a05cc73d01f6 0x2dc4ea89d306aa 0x1b44e289230172 0x2c39e81230396))))) (q (q (q (q (w 0x56c1b481dd03a2 0x1b604c804b0d8a 0x744005814b02f1 0x9520bbc06d0132) (w 0x18c16d822f0616 0x56c0e8800b138a 0x324a031c09903ba 0x271c50787db0c9e)) (q (w 0x39141348a1a82f3 0x56c1b481790377 0x5dc30280990096 0x12e031800b00da) (w 0x283c48a81f11269 0x1c2c1c9801f0372 0x56c1b4800b0096 0x12e031806d0132))) (q (q (w 0x18421840638692 0x112030c04b00c6 0x12a022c0b3099e 0x1ef462c406380ee) (w 0x3241b480c280db 0x12c13389148133 0x159404c8b848167 0x3ec07c85b30386)) (q (w 0x24d204cc7690e86 0x2620adcf07177a 0x241a04cc7690e4a 0x18400589c5003e) (w 0x7c0b388be82ef 0x60c0d5416780c2 0x242c03e865702f3 0x240447b8913122a)))) (q (q (q (w 0xfc4030804b02ce 0x5e203ec06302ee 0x2454485806f0ca6 0x12c0b3890111ee) (w 0x1b140bb83f100c2 0x12c019807700fa 0x274c32b835e80df 0x1474059801f00fb)) (q (w 0x5dc030804b0016 0xcc090806e8167 0xed450040338166 0x184025800b138a) (w 0x2ce1a6804a80df 0x41c51c815d02c1 0x312409b814f06d2 0x255450d81a70246))) (q (q (w 0x3e405989d3141e 0xcc03080fb0016 0x286a031c06300de 0x28044aa81e70b3a) (w 0x1474019800b0166 0x18e025807700c6 0x283a037c0b30065 0x1bc0318181187a)) (q (w 0x12c005807c8167 0x186059851d00c2 0x24d447881b900fd 0x2640cc81b3037a) (w 0x18c01987f71436 0x2804030818b0166 0x6ea019c00b00de 0x12c0198a3500ee))))))))) (q (q (q (q (q (q (q (q (w 0x1bc500851d03ce 0x2402005c0b30016 0x133c0d14033822a 0x61c0a680308097) (w 0x454076406181ee 0x1be0a6822480c7 0x1fe06880d50061 0x35404cc1d50155)) (q (w 0xd1c62480b381ee 0x18c5008115122a 0x5a068c82b01f6 0x3e607d81230166) (w 0x274c4e381151456 0x271a068c0d1138a 0x1bc04f41379056 0x4ea037c00b0206))) (q (q (w 0x4b4018409f86d2 0xab40c8410382e6 0x34fc7288e49185a 0x3d44ea81a70b76) (w 0x57c09081031282 0x3d609189c909ee 0x4ee005847707c1 0x248c09d85bb1911)) (q (w 0x272401980f51792 0xce068871f00c6 0xebc2dd85651859 0x48408189551472) (w 0x351a031c12300e2 0x18c49a81b50146 0x289450d87291d2a 0x2c068803313a6)))) (q (q (q (w 0x18e09681a88067 0x952019c033026d 0x3bda051c25103ae 0x32a068c10705c6) (w 0x72c03040f583aa 0x4b607d873d0246 0x3d209bc01f120e 0xca06ac03101aa)) (q (w 0x40c60840f5825a 0x3ec0918149029a 0x280c09dc107003e 0x3d6019814701ea) (w 0x53e09181d5002d 0x53c024865f0329 0x27ec4fc85bb0246 0x3d409680850016))) (q (q (w 0x372024c033026e 0x352042c0f7019e 0x4b44fb40d5830e 0x39da024c0330092) (w 0x65c030816d06d2 0x23dc47a81a10246 0x1c7407d81210362 0xf1c1a689070002)) (q (w 0x2c0248033003e 0xcc00f80491e6a 0x21a430e8bc48093 0x221206ec5e914be) (w 0x60a03cc37f00f2 0x23dc0a581ab0a8e 0x7c1f88121029e 0x3840f140f58016))))) (q (q (q (q (w 0x48c0a780cb01c3 0x5ac4ab41378372 0x8ea0b0c00b129a 0x36f41d9840306fe) (w 0x32a43a187570eb6 0x2a9452d8d471b42 0x150c434892d144e 0x5840d385bb07d6)) (q (w 0x1c7c27b813702ba 0x4ea07ac00b01ea 0x48427b80f501de 0x24aa07ac0330092) (w 0x32c50e80e1033e 0x48c0e5814f0296 0xcc07a8a130e7a 0x5d207ac00b0092))) (q (q (w 0x60c09181ab055e 0x22cc437812111ee 0xfc400086610c22 0x2c00f83c7069a) (w 0x7c02480f51e6a 0xda435a40498066 0x5a464988e716ca 0x2834171865f1502)) (q (w 0x11c1a68a09140e 0x4cc005856d078e 0x2c5048a0713b6 0x4741428a0c81eb) (w 0x3a406a811901a2 0x24a407a8a11020e 0xd34503871d0362 0x35600583c7008e)))) (q (q (q (w 0x27d4503816b0c09 0x1240198a0501aa 0x3a6c47340f58016 0x41c03183871292) (w 0x3a408c80d1141a 0x317408488e680c7 0x3f42b38b6502a6 0x21bc03189290202)) (q (w 0x34450685091166 0x524074814d0232 0x27d407a80ef020e 0x28141a680fb01aa) (w 0xf1c0248047140e 0x11e0058033003e 0x2c3c537836f046d 0x1a4406e893503ca))) (q (q (w 0x38443488671a7e 0x2d442b28e490192 0x72c50080cb14c2 0x4b40a781a70b76) (w 0x27b461e873d0246 0x1d0c00f8915145a 0x286c51c8a250e46 0x1afc24540498016)) (q (w 0x18e0b880d700ae 0x69c1d8835b0319 0x4a412540d18b76 0xa94155861d0c3e) (w 0xecc02b8c4d00da 0x29bc068817100c6 0x219c5d08335154a 0x34fc348887310d2)))))) (q (q (q (q (q (w 0x28042b28e4916a2 0x27b41e3815f0362 0x16ec5308723145a 0x289400f8915034e) (w 0x280202bc00b0e86 0x2a94091806117ea 0x86469f886906d2 0x69c02b89350ada)) (q (w 0x1c8c0248c3d01f6 0x283c50d8a251472 0xcc00f8047122a 0x192c18840498016) (w 0x3ec0a68c4880af 0x283c02480ef020e 0x2eca019c033008e 0x13c20b4047813e))) (q (q (w 0x6ac00580a50ed2 0x13e085891c8093 0x1da402489151402 0x15946d940498066) (w 0x16cc0278a0109c2 0x39e44e98071122a 0x37a024c0330092 0x1da4413851d014a)) (q (w 0x221c01d8e4e809f 0x20c42981250f9e 0x1bb406684270c96 0x11bc78288670a7e) (w 0x27b409385b30c2e 0x2cc4e98a25145a 0x12a40be893501f6 0x28e400580330a3a)))) (q (q (q (w 0x13e0198049009e 0x13c030ce790065 0x35b42a4831e80c7 0x14fc28a85130e12) (w 0xb841b48aad0aaa 0x2cc06780c50186 0x3ec019851d01ee 0x1594050406d8016)) (q (w 0xad449a806d1402 0x28d44e98723037e 0x1e2c0318a2d144a 0x49c02787530e86) (w 0x2c01985b30092 0x1141608f2e8093 0x3ec0bf81890e12 0x12c00d404585ce))) (q (q (w 0x15471288f1008a 0x2940b180b7144a 0xdc01780290016 0x1c40d28131044a) (w 0x274c48a811b01f6 0x16cc0d580a5146a 0xcc3b481470092 0x2944ea401b8016)) (q (w 0x6c1a3802993a6 0x280200dc0490066 0x1243b4801b0dce 0x4d4533401b8066) (w 0x15542898189021a 0x2ab40038037005e 0x6940988089044a 0xad449a80fb00e2))))) (q (q (q (q (w 0x289448a87230236 0x1d0c01985b30692 0x1e00580f709ee 0x389434182bf1b4d) (w 0x894039803702ca 0x69409880c506d2 0x6742aa80fb02c6 0xea4156892314b6)) (q (w 0x1d7c0d782471156 0x2404330861101e2 0x272c4e689d313a2 0x1242d983f1000e) (w 0x6c3a9878b0066 0x124197800b01ee 0x15942c38f02800f 0x1d0c1a48a01122a))) (q (q (w 0x6c003807d068e 0x1e02480330a3a 0x28e200dc0911229 0x1dcc51a402f81fe) (w 0xf9c1d486ee806f 0x6b40c281990aaa 0xbc083878301c6 0xcc003851d006e)) (q (w 0xd641bf8490808b 0x29846168a991042 0x6cc2b684dd1bc6 0x12639187430b66) (w 0x2452025c7151a69 0x12a027c01f1cf2 0x194067808503aa 0x24d2025c00b01ee)))) (q (q (q (w 0x28b451280498092 0x14fc025806113da 0x1c00f851d009e 0xd3400580450066) (w 0xcc0038045009e 0x28940d880488097 0x13c02589ed145a 0x2c0198007008a)) (q (w 0x241c32f8ec88093 0x7c1e389150002 0x6cc0fd404b8016 0x1ba027c9351e0e) (w 0xb8c06c82ef0e0e 0x13c0dc81c70f22 0x28040fe8955077a 0x1140258e79146a))) (q (q (w 0x7c01985b30092 0x1e01989b9000e 0x2c5128523144d 0x474604894a808b) (w 0x1c01980b30062 0x3341a68a5301f6 0x286c35b853f1152 0xcc179851d073a)) (q (w 0xc600580071426 0x27dc509803d0065 0x1e00580070062 0x177401580ed1395) (w 0x2c5038115000e 0x112018c00b144a 0x2432018c0310a3a 0xce0058a07022a))))))) (q (q (q (q (q (q (w 0x1e4016403d8696 0x4b44fc857301a6 0x22ac02d804300ee 0x7a4496873f11d6) (w 0x51401286550332 0x288c4f0803d1396 0xcc018871b0e86 0x28940058007140e)) (q (w 0x1ac08240258016 0xd444a6402d8272 0x4341bc80338aaa 0x14e4054892d036e) (w 0xc438d8001121a 0x1c55a89f901ee 0x7201ec00b004a 0x2532021c0fb0166))) (q (q (w 0xd2c4e587f7014e 0x288c003871b007a 0x289400580250062 0x1c7404340258016) (w 0x30419840318c92 0x43c0ed8af50f02 0x26a01ec7810a6e 0x1263918757187e)) (q (w 0x5a025c01f13a5 0x3bc07d8123029a 0x27140bd8922809f 0x16e07c89c480ab) (w 0x7840dc828f0225 0x24ca030c2e30f0e 0xf40fa406381c2 0xf603b80610356)))) (q (q (q (w 0x28e4032c1230205 0x1944ea406b8696 0x1dc030803d00d6 0x2fc0088914807b) (w 0xd9a008c11500ee 0x220c5588441090e 0x2ecc34788c1104a 0x101c39180490eb6)) (q (w 0x2ae428640498c2e 0x64c43e8a4f1716 0x1c8c5b584470f92 0x15bc2ae8617080e) (w 0x290c24c88d080cb 0x12d404a86bb084a 0xda402480650b92 0x1a406588f11e4a))) (q (q (w 0x312400c81d501e6 0x255450080b1075e 0x5ec0768a2d13da 0x4408a803d0e86) (w 0x46003807700c2 0x1f240c98019002d 0x1c8c30b848716d6 0x2e2c09189c1139a)) (q (w 0x22cc0ab8a4f161e 0x1cfc5bf88ab1152 0x1c8c00889d300aa 0x1dc0af8061007a) (w 0x2452008c00b000e 0xf1c08a8017806a 0xf602589148033 0x1e1c17181cb07cd))))) (q (q (q (q (w 0x1cf408a803500ea 0x1c03b8019007a 0x2dfc0298bf48033 0x1cfc4558aa51382) (w 0x2c012871d00b6 0x1dc491805b033e 0xd61a58025000e 0x7945fa857100ad)) (q (w 0x255c5018937080e 0x293c552802513e2 0x1edc0e9812a8093 0x12e38e873f116a) (w 0x12c0cf899311ad 0x1edc5878b8b0092 0x22d445588a91166 0x7a4065873f0192))) (q (q (w 0x4b40a781cb0332 0x1cf401a8039028a 0x1c03b80250e3a 0x2ac0138254806b) (w 0xb841178c4903aa 0x28e408b804f016e 0x2c943ad404981f6 0x280439483790ae6)) (q (w 0x1d0c49a89d301f2 0x12e00380770092 0x1fc40a084e31009 0x12f425a884112f2) (w 0x3c1c2b980130a02 0x20044788f25080e 0x3ac0f48a010ffe 0x12c1e38145025a)))) (q (q (q (w 0x255449a80490e86 0x49c01a8a2d13da 0x1dc01280110032 0x202008c121000e) (w 0x17740088a0f132e 0x192c0124011800e 0x3a7c008c0110027 0x67c03180ca8033)) (q (w 0x48c51b89ff0396 0xe4096814f0e7a 0x64489834b13a2 0x28340038077004a) (w 0x460088a350022 0x73c29c80f10059 0x1c2c08588be8033 0xba016c51d003e))) (q (q (w 0xbe28e85dd00ce 0xd61fb8bed1285 0x12633a8d91129d 0xde406180cf1269) (w 0x3c12025c0f706d2 0x47407080cb03aa 0x3c1445e809880a7 0x14c0708051045e)) (q (w 0x3c12028c0fb023a 0x146028812f017a 0x4e46f080db00b1 0x3dc29c80f1039e) (w 0x7c4a040538016 0x1a3c04e405591ee 0x185c12c823680af 0x14e4088805880c7)))))) (q (q (q (q (q (w 0x3dc1e3801701e2 0x2c03b80fb0166 0x63c09e804080b3 0x55442b8335031a) (w 0x192c21386ed153e 0x1e3441189ed0a3a 0x255414e85c7075e 0x564782816f126a)) (q (w 0x14740128781000a 0x1dc07d80b300e2 0x4400380590696 0x108c61988ee800b) (w 0x1d6415185270d1e 0x22ec66683351686 0x9dc46988cd09ce 0x334c3c68351015a))) (q (q (w 0x17742e383af018e 0x1c8c3a18011000e 0x28e40258f0f004a 0xd2c51689ed000a) (w 0x1dc27b80b300b2 0x1603880fb000e 0x28044a383a30d6d 0x440128769021a)) (q (w 0x29bc60081ea8083 0x2ad44ef873f1152 0x9439187430022 0x2dac023404b8016) (w 0x31c2fb88cb0846 0x28b41f889550026 0x442708025080e 0x39c50087fd021a)))) (q (q (q (w 0x1dc00b80410096 0x4e00283c7000e 0x56c669805112a9 0xd2c500876909c2) (w 0x440028013024e 0x28e2002c00700ee 0x4e01780290072 0x5c3fb8edb00a9)) (q (w 0xf435b88a9005a 0x1c008800500ee 0xc42964017804a 0x293c52d8259016a) (w 0x1d7c45588a90762 0x185c324873f048e 0x270401287230e86 0xa600885c7139a))) (q (q (w 0x155401d807f176d 0x32a413987990506 0x18c223836f0e8e 0x13a40aa84410886) (w 0x109c02f82b7094e 0x1c8c07b84f70c2e 0x2c3c5298a4f0cbe 0x22cc5c588a914de)) (q (w 0x1adc4558a5b00ae 0x2502016c0250022 0x1c03b80290086 0x2bc35b4029800a) (w 0x2462018c0250022 0xd40248031005a 0x29bc01480610fee 0x9435b88a914a6))))) (q (q (q (q (w 0xa600380770022 0x213c00684710fbd 0x185c32586ed0c4e 0x255400785c711e2) (w 0x1fdc17187fb126a 0x27b44e980eb00c2 0x4c00b8029145a 0x1dc008851d004a)) (q (w 0x251a006c005000e 0x3e0088ab50062 0x28044aa8f07183d 0x1fdc39187bb001e) (w 0x1c2c302801f00c2 0x942ee800d009a 0x1c03b80110a3a 0xfc4a94005800a))) (q (q (w 0x3ec02981b70112 0x9438e80370a72 0x28d455a89ff01ee 0x3b40028011000e) (w 0x360028a35078e 0x244c0d8802d1265 0x27fc00689d1003e 0x4451a8037156a)) (q (w 0x160028a2913d2 0x36415811503ed 0x143fa83cf1b25 0x75405c80aa801f) (w 0x3ec02780b71892 0x28e403b80050d8a 0x283c1a58117000e 0x2892008c00d0696)))) (q (q (q (w 0x2c1a581b5001e 0x5e1e688768027 0x141e783c90fe9 0x1400b800e803f) (w 0x4c503800f803e 0x36005800d0022 0x2c2ee802b1395 0x1e5c3e380e48023)) (q (w 0x14359897c8027 0x7e0058a24802f 0x32c07081c51269 0x4b40a781cb1402) (w 0x1cf474b812313a6 0x7e002800d003e 0x1e12009c0230025 0x1cf4027800903aa))) (q (q (w 0x2c3c00b822b01f6 0x1b1433786b71152 0x1c0088077000a 0x26005800d13aa) (w 0x66c05180270f09 0x8ac00b40238e7a 0x1cfc4548b0f0046 0x1cf40a781cb0196)) (q (w 0x1b1432d871d0012 0x340088077000a 0x1c0068015000e 0x1454489ca8013) (w 0x1c03b805b0012 0x1cfa008c00b001a 0x25344fc892d03be 0x1c6c00289e10002)))))))) (q (q (q (q (q (w 0x54400940018016 0x233c323828b1612 0x221c13d8a4f112a 0x5c5458883161e) (w 0x1c6c3a186b3157a 0x8ac00080050d0a 0x19ec06580e10046 0x48c0a781cb1d0a)) (q (w 0x4439e8121025a 0x1c03b800d0d8a 0x7c00580050012 0x600380770012) (w 0x271c0d882a11251 0x282439189db0116 0x17450380050cb6 0x1c00685dd0002))) (q (q (w 0x60008a0f0016 0x4341cb85c70595 0x1438e81ab0036 0xd2c000851d008a) (w 0x260008007005e 0x234047801d1299 0x22ac4548a5314de 0x22401981b6801b)) (q (w 0x27e407b85390032 0x2438d8001156a 0xf1c076800700ee 0x24007800b01f6) (w 0x24b4006873e801f 0x287c4e58e850362 0x1436285dd13c2 0x2438d8001156a)))) (q (q (q (w 0x1dc07d80b3001e 0x47a006c00b000e 0x296c65283691e56 0x196c39f88ab149e) (w 0x1407b800d0d0a 0x1ea006c0090e36 0x1acc30b827902a2 0x2c3c52789fb00ee)) (q (w 0x2c244558a5b194a 0x1a143a188b11136 0x1cfc4548a6f13f2 0x344f180090e36) (w 0x1c55a80050d8a 0x50a004c00b0002 0x4fc15486870742 0x226c0c6818f0282))) (q (q (w 0x234c467842d066a 0x1acc779828d0176 0x27b451680050ca2 0x5f449a8071144a) (w 0x255400a83af0b8e 0x280407d80b31e0a 0x240038a390ed2 0x1c03b800b0002)) (q (w 0x232c4d1811e801b 0x1d0c30c8c2706d2 0x1400686850e46 0x3e0058009144a) (w 0x111c477896d1949 0x16f452d8895119e 0x220c58788870126 0x185c6aa8021001e))))) (q (w 0x1c2ee86b3012e 0x1d0c4f68a2d0002 0x289400686850e46 0x2400286c519e6) (w 0x1e27b80f70016 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,86),(1,1878069771674361941),(2,112),(3,213),(4,121),(5,229),(6,124),(1706,196820165501015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2695201 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (w 0x280400188831aa9 0x245128001000e 0x58005001a 0x0) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h44 h51 h63 h64 h75 h91 h100 h115 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695201 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3587,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,(R Z4121 u124 124),Z883,Z883⟩,Z1712,Z2475⟩,⟨⟨Z287,Z3784,Z287,Z287⟩,(R u21 Z1082 21),(R u101 Z1941 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z509,Z3925,Z509,Z509⟩,(R u57 Z1245 57),(R Z2139 u44 44),(R u121 Z2933 121)⟩,⟨⟨Z724,Z4008,Z724,Z724⟩,Z1521,Z2359,Z3304⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z930,Z4143,Z930,Z930⟩,Z1765,Z2562⟩,⟨⟨Z335,Z3835,Z335,Z335⟩,(R u21 Z1131 21),(R u101 Z1988 101),Z2794⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z3944,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,Z1331,(R (R Z2191 u44 44) u59 59),(R u57 Z2950 57)⟩,⟨⟨Z781,Z4029,Z781,Z781⟩,Z1546,Z2378,Z3335⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3707,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u28 Z997 28),(R (R u36 Z1842 36) u44 44),(R (R u51 Z2618 51) u59 59)⟩,⟨⟨(R u65 Z437 65),Z3876,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1169 85),(R u36 Z2028 36),Z2842⟩,⟨⟨Z622,Z3966,Z622,Z622⟩,(R u28 Z1408 28),(R (R Z2275 u100 100) u124 124),Z3105⟩,⟨⟨Z797,Z4065,Z797,Z797⟩,(R u91 Z1591 91),(R u63 Z2398 63),Z3460⟩⟩,⟨⟨⟨Z172,Z3746,Z172,Z172⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1907 37),Z2662⟩,⟨⟨Z491,Z3903,Z491,Z491⟩,Z1215,(R u57 Z2067 57),Z2909⟩,⟨⟨Z674,Z3987,Z674,Z674⟩,(R u85 Z1475 85),Z2339,(R Z3184 u64 64)⟩,⟨⟨Z819,Z4087,Z819,Z819⟩,Z1647,Z2439,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3603,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z906,Z4127,Z906,Z906⟩,(R u36 Z1727 36),Z2480⟩,⟨⟨(R Z296 u69 69),Z3791,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1104 85),(R u37 Z1960 37),Z2766⟩,⟨⟨(R u75 Z542 75),Z3930,(R u75 Z542 75),(R u75 Z542 75)⟩,(R u121 Z1271 121),(R Z2143 u44 44),(R u121 Z2937 121)⟩,⟨⟨Z740,(R Z4012 u124 124),Z740,Z740⟩,Z1532,Z2366,(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,Z4154,Z934,Z934⟩,(R u36 Z1774 36),Z2580⟩,⟨⟨(R Z352 u69 69),Z3858,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1141 21),(R u101 Z1998 101),Z2799⟩,⟨⟨(R u28 Z579 28),Z3951,(R u28 Z579 28),(R u28 Z579 28)⟩,(R Z1337 u92 92),(R (R Z2196 u11 11) u59 59),(R u57 Z2954 57)⟩,⟨⟨Z785,Z4035,Z785,Z785⟩,Z1553,Z2382,Z3392⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3713,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u28 Z1007 28),(R u101 Z1889 101),(R u51 Z2649 51)⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,Z1182,Z2035,(R Z2880 u64 64)⟩,⟨⟨Z647,Z3971,Z647,Z647⟩,(R u28 Z1412 28),Z2299,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z807,Z4070,Z807,Z807⟩,(R u28 Z1607 28),(R u63 Z2402 63),Z3491⟩⟩,⟨⟨⟨Z179,Z3759,Z179,Z179⟩,(R u85 Z1064 85),(R u37 Z1911 37),(R u36 Z2666 36)⟩,⟨⟨Z497,Z3909,Z497,Z497⟩,Z1219,(R u57 Z2080 57),(R u57 Z2916 57)⟩,⟨⟨Z698,Z3991,Z698,Z698⟩,Z1500,Z2343,Z3205⟩,⟨⟨Z823,Z4095,Z823,Z823⟩,(R Z1655 u92 92),(R (R Z2458 u44 44) u64 64),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,Z4131,Z922,Z922⟩,Z1737,Z2485⟩,⟨⟨Z305,Z3817,Z305,Z305⟩,(R u85 Z1108 85),(R u37 Z1970 37),Z2771⟩,⟨⟨(R u91 (R u75 Z546 75) 91),Z3935,(R u91 (R u75 Z546 75) 91),(R u91 (R u75 Z546 75) 91)⟩,(R u28 Z1290 28),Z2164,(R u121 Z2941 121)⟩,⟨⟨(R u75 Z751 75),Z4019,(R u75 Z751 75),(R u75 Z751 75)⟩,Z1538,Z2370,Z3318⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z968,Z4158,Z968,Z968⟩,(R (R Z1815 u100 100) u115 115),Z2590⟩,⟨⟨Z401,Z3862,Z401,Z401⟩,Z1154,(R u36 Z2016 36),Z2806⟩,⟨⟨(R u75 Z595 75),Z3956,(R u75 Z595 75),(R u75 Z595 75)⟩,(R u91 (R u75 Z1379 75) 91),Z2217,(R u121 Z2977 121)⟩,⟨⟨Z789,Z4040,Z789,Z789⟩,(R u63 Z1569 63),Z2387,Z3434⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3719,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1022,(R u101 Z1894 101),(R u51 (R u36 Z2653 36) 51)⟩,⟨⟨Z471,Z3885,Z471,Z471⟩,Z1197,Z2051,Z2886⟩,⟨⟨Z654,Z3976,Z654,Z654⟩,(R u28 (R Z1417 u27 27) 28),(R u101 Z2317 101),(R Z3155 u127 127)⟩,⟨⟨Z811,Z4075,Z811,Z811⟩,(R Z1630 u64 64),Z2413,Z3506⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3763,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1069 85),Z1931,(R (R (R Z2697 u100 100) u115 115) u124 124)⟩,⟨⟨Z501,(R Z3915 u124 124),Z501,Z501⟩,Z1224,(R u121 Z2102 121),(R u57 Z2925 57)⟩,⟨⟨Z713,Z3997,Z713,Z713⟩,Z1511,Z2347,Z3209⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4099,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1659,Z2462,Z3557⟩⟩⟩,⟨⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨Z926,Z4137,Z926,Z926⟩,(R Z1759 u100 100),(R Z2537 u115 115)⟩,⟨⟨Z331,Z3828,Z331,Z331⟩,(R u85 Z1112 85),Z1983,Z2790⟩,⟨⟨(R u75 Z551 75),Z3940,(R u75 Z551 75),(R u75 Z551 75)⟩,(R u28 Z1302 28),Z2168,Z2946⟩,⟨⟨Z777,Z4024,Z777,Z777⟩,Z1542,Z2374,Z3327⟩⟩,⟨⟨⟨Z87,Z3672,Z87,Z87⟩,⟨Z989,(R Z4165 u124 124),Z989,Z989⟩,(R u36 Z1830 36),(R u51 Z2606 51)⟩,⟨⟨Z405,Z3868,Z405,Z405⟩,(R u85 Z1159 85),(R u36 Z2022 36),(R u63 Z2815 63)⟩,⟨⟨(R Z617 u92 92),Z3961,(R Z617 u92 92),(R Z617 u92 92)⟩,(R (R u91 Z1389 91) u92 92),Z2262,(R u121 Z2981 121)⟩,⟨⟨Z793,Z4045,Z793,Z793⟩,Z1582,Z2391,Z3449⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3733,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z1039 u92 92),(R u101 Z1901 101),(R u51 (R u36 Z2657 36) 51)⟩,⟨⟨Z478,Z3897,Z478,Z478⟩,Z1203,(R Z2058 u100 100),Z2903⟩,⟨⟨(R Z666 u69 69),Z3981,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u21 Z1449 21),Z2332,(R Z3180 u64 64)⟩,⟨⟨Z815,Z4082,Z815,Z815⟩,Z1640,(R Z2432 u127 127),Z3514⟩⟩,⟨⟨⟨Z261,Z3778,Z261,Z261⟩,(R u21 Z1077 21),(R u101 Z1936 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z505,Z3920,Z505,Z505⟩,Z1228,Z2122,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z719,Z4001,Z719,Z719⟩,Z1516,Z2353,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4116,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u101 (R u65 Z1692 65) 101),Z2471,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3591,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z901,Z4122,Z901,Z901⟩,(R u36 Z1723 36),Z2476⟩,⟨⟨Z288,Z3786,Z288,Z288⟩,(R u21 Z1083 21),Z1957,Z2753⟩,⟨⟨Z511,Z3926,Z511,Z511⟩,(R Z1256 u27 27),(R Z2140 u44 44),(R u121 Z2934 121)⟩,⟨⟨Z727,Z4009,Z727,Z727⟩,Z1527,Z2361,Z3305⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z931,Z4144,Z931,Z931⟩,(R u36 Z1770 36),Z2563⟩,⟨⟨Z336,Z3840,Z336,Z336⟩,(R u21 Z1132 21),(R u101 Z1995 101),Z2795⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z3946,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,Z1334,(R (R (R Z2193 u11 11) u44 44) u59 59),(R u57 Z2951 57)⟩,⟨⟨Z782,Z4030,Z782,Z782⟩,Z1547,Z2379,Z3337⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u28 Z1000 28),(R (R u36 Z1843 36) u44 44),(R (R u51 Z2619 51) u59 59)⟩,⟨⟨(R u65 Z441 65),Z3878,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1170 85),(R u36 Z2029 36),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z630,Z3967,Z630,Z630⟩,(R u28 Z1409 28),Z2276,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z804,Z4066,Z804,Z804⟩,(R u91 Z1596 91),(R u63 Z2399 63),Z3463⟩⟩,⟨⟨⟨Z173,Z3752,Z173,Z173⟩,(R u85 Z1060 85),(R u37 Z1908 37),(R u36 Z2663 36)⟩,⟨⟨Z492,Z3905,Z492,Z492⟩,Z1216,(R u57 Z2070 57),Z2910⟩,⟨⟨Z678,Z3988,Z678,Z678⟩,(R u85 Z1481 85),Z2340,Z3192⟩,⟨⟨Z820,Z4088,Z820,Z820⟩,Z1648,Z2444,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3604,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,Z4128,Z908,Z908⟩,(R u36 Z1728 36),Z2482⟩,⟨⟨(R Z297 u69 69),Z3810,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1105 85),(R u37 Z1961 37),Z2767⟩,⟨⟨(R u75 Z543 75),Z3931,(R u75 Z543 75),(R u75 Z543 75)⟩,(R u121 (R u91 Z1274 91) 121),Z2156,(R u121 Z2938 121)⟩,⟨⟨(R Z745 u11 11),Z4013,(R Z745 u11 11),(R Z745 u11 11)⟩,Z1533,Z2367,(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3658,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,Z4155,Z936,Z936⟩,(R u51 (R u36 Z1775 36) 51),Z2586⟩,⟨⟨Z376,Z3859,Z376,Z376⟩,(R u21 Z1142 21),(R u101 Z2000 101),Z2802⟩,⟨⟨(R (R Z587 u11 11) u44 44),Z3952,(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,(R Z1338 u92 92),(R u75 Z2203 75),(R u57 Z2955 57)⟩,⟨⟨Z786,Z4036,Z786,Z786⟩,(R u63 Z1557 63),Z2383,Z3401⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3715,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1012,(R u101 Z1890 101),(R u51 (R u36 Z2650 36) 51)⟩,⟨⟨Z463,Z3882,Z463,Z463⟩,Z1192,Z2045,(R Z2881 u64 64)⟩,⟨⟨Z648,Z3972,Z648,Z648⟩,(R u28 Z1413 28),(R u101 Z2304 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z808,Z4071,Z808,Z808⟩,Z1609,Z2404,Z3495⟩⟩,⟨⟨⟨Z181,Z3760,Z181,Z181⟩,(R u85 Z1065 85),(R u37 Z1912 37),(R u36 Z2667 36)⟩,⟨⟨Z498,Z3910,Z498,Z498⟩,Z1221,(R u121 Z2093 121),(R u57 Z2917 57)⟩,⟨⟨Z700,Z3992,Z700,Z700⟩,Z1501,Z2344,Z3206⟩,⟨⟨Z824,Z4096,Z824,Z824⟩,Z1656,(R Z2459 u64 64),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z923,Z4133,Z923,Z923⟩,Z1755,Z2486⟩,⟨⟨Z308,Z3823,Z308,Z308⟩,(R u85 Z1109 85),(R u37 Z1971 37),Z2776⟩,⟨⟨(R u75 Z547 75),Z3936,(R u75 Z547 75),(R u75 Z547 75)⟩,Z1296,Z2165,(R u121 Z2943 121)⟩,⟨⟨(R u75 Z761 75),Z4020,(R u75 Z761 75),(R u75 Z761 75)⟩,Z1539,Z2371,Z3321⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3666,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z970 91),Z4159,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u36 Z1819 36),Z2591⟩,⟨⟨Z402,Z3863,Z402,Z402⟩,(R u85 Z1156 85),(R u36 Z2017 36),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨(R u75 Z596 75),Z3957,(R u75 Z596 75),(R u75 Z596 75)⟩,(R u91 (R u75 Z1384 75) 91),Z2250,(R u121 Z2978 121)⟩,⟨⟨Z790,Z4041,Z790,Z790⟩,(R u63 Z1573 63),(R u63 Z2388 63),Z3436⟩⟩,⟨⟨⟨Z141,Z3721,Z141,Z141⟩,Z1028,(R u101 Z1895 101),(R u51 Z2654 51)⟩,⟨⟨Z472,Z3886,Z472,Z472⟩,Z1199,Z2052,Z2897⟩,⟨⟨Z656,Z3977,Z656,Z656⟩,(R u28 (R Z1418 u27 27) 28),Z2325,Z3158⟩,⟨⟨Z812,(R Z4076 u124 124),Z812,Z812⟩,Z1634,Z2415,Z3508⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3764,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1073 85),(R u101 Z1932 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z502,Z3916,Z502,Z502⟩,Z1225,(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨⟨Z715,Z3998,Z715,Z715⟩,Z1512,Z2348,Z3210⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4100,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),Z2464,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,(R Z4138 u124 124),Z927,Z927⟩,(R Z1760 u100 100),Z2541⟩,⟨⟨Z332,Z3829,Z332,Z332⟩,Z1128,(R u101 Z1985 101),Z2791⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z3941,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,Z1305,Z2169,(R u57 Z2947 57)⟩,⟨⟨Z778,Z4025,Z778,Z778⟩,Z1543,Z2375,Z3328⟩⟩,⟨⟨⟨Z88,Z3680,Z88,Z88⟩,(R u28 Z991 28),(R u36 Z1831 36),(R u51 Z2610 51)⟩,⟨⟨(R u1 Z411 1),Z3873,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1166 85),(R u36 Z2023 36),(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨Z618,Z3962,Z618,Z618⟩,(R u28 Z1405 28),(R (R Z2270 u100 100) u124 124),(R u121 Z2982 121)⟩,⟨⟨Z794,Z4046,Z794,Z794⟩,(R u91 Z1584 91),(R u63 Z2392 63),Z3452⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3735,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1040 u92 92),(R u101 (R Z1904 u69 69) 101),Z2658⟩,⟨⟨Z486,Z3899,Z486,Z486⟩,Z1205,(R Z2059 u100 100),Z2906⟩,⟨⟨(R Z669 u69 69),Z3982,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1455 21),Z2333,(R Z3181 u64 64)⟩,⟨⟨Z816,Z4083,Z816,Z816⟩,Z1641,(R Z2434 u127 127),Z3515⟩⟩,⟨⟨⟨Z262,Z3780,Z262,Z262⟩,(R u21 Z1078 21),(R u101 Z1937 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z506,Z3921,Z506,Z506⟩,Z1231,Z2124,(R u121 Z2930 121)⟩,⟨⟨Z720,Z4002,Z720,Z720⟩,Z1518,Z2354,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4118,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 (R u65 Z1698 65) 101),Z2472,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z903,Z4124,Z903,Z903⟩,(R u36 Z1724 36),Z2477⟩,⟨⟨Z289,Z3787,Z289,Z289⟩,(R u21 Z1085 21),Z1958,Z2764⟩,⟨⟨(R u75 Z539 75),Z3927,(R u75 Z539 75),(R u75 Z539 75)⟩,(R u121 (R u91 Z1265 91) 121),(R Z2141 u44 44),(R u121 Z2935 121)⟩,⟨⟨Z732,Z4010,Z732,Z732⟩,Z1529,Z2362,Z3306⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3653,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,(R Z4145 u124 124),Z932,Z932⟩,(R u51 (R u36 Z1771 36) 51),Z2565⟩,⟨⟨Z346,Z3848,Z346,Z346⟩,(R u21 Z1133 21),(R u101 Z1996 101),Z2796⟩,⟨⟨(R u75 Z560 75),Z3948,(R u75 Z560 75),(R u75 Z560 75)⟩,(R Z1335 u92 92),(R (R (R Z2194 u11 11) u44 44) u59 59),(R u57 Z2952 57)⟩,⟨⟨Z783,(R Z4031 u124 124),Z783,Z783⟩,Z1550,Z2380,Z3339⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u28 Z1003 28),(R (R u36 Z1844 36) u44 44),Z2647⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3879,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u85 Z1171 85),(R u36 Z2030 36),Z2859⟩,⟨⟨(R Z643 u5 5),Z3968,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u28 Z1410 28),(R u37 Z2278 37),(R u57 Z3111 57)⟩,⟨⟨Z805,Z4068,Z805,Z805⟩,(R Z1603 u127 127),Z2400,Z3467⟩⟩,⟨⟨⟨Z175,Z3756,Z175,Z175⟩,(R u85 Z1061 85),(R u37 Z1909 37),(R u36 Z2664 36)⟩,⟨⟨Z495,Z3907,Z495,Z495⟩,Z1217,(R u57 Z2074 57),Z2911⟩,⟨⟨Z694,Z3989,Z694,Z694⟩,(R u85 Z1487 85),Z2341,Z3200⟩,⟨⟨Z821,Z4093,Z821,Z821⟩,(R Z1653 u92 92),(R (R Z2456 u44 44) u64 64),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3608,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,Z4129,Z920,Z920⟩,Z1729,Z2483⟩,⟨⟨(R Z298 u69 69),Z3811,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1106 85),(R u37 Z1962 37),Z2768⟩,⟨⟨(R u91 (R u75 Z544 75) 91),Z3932,(R u91 (R u75 Z544 75) 91),(R u91 (R u75 Z544 75) 91)⟩,(R u121 Z1280 121),Z2158,(R u121 Z2939 121)⟩,⟨⟨(R Z747 u11 11),Z4014,(R Z747 u11 11),(R Z747 u11 11)⟩,Z1536,Z2368,(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z957 u27 27),(R Z4156 u124 124),(R Z957 u27 27),(R Z957 u27 27)⟩,(R u51 Z1782 51),Z2588⟩,⟨⟨Z379,Z3860,Z379,Z379⟩,(R u21 Z1144 21),Z2009,Z2803⟩,⟨⟨(R u75 Z592 75),Z3953,(R u75 Z592 75),(R u75 Z592 75)⟩,Z1339,(R u75 Z2205 75),(R u57 Z2956 57)⟩,⟨⟨Z787,Z4037,Z787,Z787⟩,(R u63 Z1562 63),(R u63 Z2385 63),Z3432⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1016,(R u101 Z1891 101),(R u51 Z2651 51)⟩,⟨⟨Z465,Z3883,Z465,Z465⟩,Z1195,Z2046,(R Z2884 u64 64)⟩,⟨⟨Z650,Z3973,Z650,Z650⟩,(R u28 Z1414 28),(R u101 Z2310 101),(R u121 Z3137 121)⟩,⟨⟨Z809,Z4073,Z809,Z809⟩,(R u28 Z1611 28),Z2409,Z3501⟩⟩,⟨⟨⟨Z184,Z3761,Z184,Z184⟩,(R u85 Z1066 85),(R u37 Z1913 37),Z2686⟩,⟨⟨Z499,Z3913,Z499,Z499⟩,Z1222,(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨⟨Z710,Z3995,Z710,Z710⟩,Z1507,Z2345,Z3207⟩,⟨⟨Z825,(R Z4097 u124 124),Z825,Z825⟩,(R Z1657 u92 92),(R (R Z2460 u44 44) u64 64),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,Z4135,Z924,Z924⟩,Z1756,Z2487⟩,⟨⟨Z309,Z3826,Z309,Z309⟩,(R u85 Z1110 85),(R u37 Z1972 37),Z2777⟩,⟨⟨(R u91 (R u75 Z548 75) 91),(R Z3937 u124 124),(R u91 (R u75 Z548 75) 91),(R u91 (R u75 Z548 75) 91)⟩,(R u28 Z1299 28),Z2166,(R u121 Z2944 121)⟩,⟨⟨(R u75 Z762 75),Z4021,(R u75 Z762 75),(R u75 Z762 75)⟩,Z1540,Z2372,Z3322⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z979 91),(R Z4162 u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u36 Z1821 36),Z2592⟩,⟨⟨Z403,Z3864,Z403,Z403⟩,(R u85 Z1157 85),(R u36 Z2018 36),(R u51 Z2812 51)⟩,⟨⟨(R u75 Z598 75),(R Z3958 u124 124),(R u75 Z598 75),(R u75 Z598 75)⟩,(R u91 (R u75 Z1386 75) 91),Z2253,(R u121 Z2979 121)⟩,⟨⟨Z791,Z4042,Z791,Z791⟩,(R Z1574 u27 27),Z2389,Z3437⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3722,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z1036 u92 92),(R u101 Z1896 101),(R u51 (R u36 Z2655 36) 51)⟩,⟨⟨Z474,Z3895,Z474,Z474⟩,Z1201,Z2053,Z2901⟩,⟨⟨Z657,(R Z3978 u124 124),Z657,Z657⟩,(R u28 (R Z1419 u27 27) 28),Z2329,Z3166⟩,⟨⟨Z813,Z4077,Z813,Z813⟩,Z1635,Z2421,Z3509⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3775,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1933 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z503,Z3918,Z503,Z503⟩,Z1226,Z2112,(R u57 Z2927 57)⟩,⟨⟨Z717,Z3999,Z717,Z717⟩,Z1513,Z2349,(R u63 Z3231 63)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4114,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u37 (R u1 Z1672 1) 37),Z2465,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z928,Z4139,Z928,Z928⟩,(R Z1761 u100 100),Z2553⟩,⟨⟨Z333,Z3830,Z333,Z333⟩,Z1129,(R u101 Z1986 101),Z2792⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z3942,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,Z1313,Z2170,(R u57 Z2948 57)⟩,⟨⟨Z779,Z4026,Z779,Z779⟩,Z1544,Z2376,Z3331⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,(R u1 Z89 1),(R u1 Z89 1)⟩,Z992,(R u36 Z1837 36),(R (R u51 Z2615 51) u59 59)⟩,⟨⟨(R Z429 u11 11),Z3874,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u85 Z1167 85),(R u36 Z2024 36),(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨Z619,Z3963,Z619,Z619⟩,(R u28 Z1406 28),(R (R Z2273 u100 100) u124 124),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z795,(R Z4047 u124 124),Z795,Z795⟩,(R u91 Z1585 91),(R u63 Z2394 63),Z3454⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3737,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1041 u92 92),Z1905,(R u36 Z2659 36)⟩,⟨⟨Z488,Z3900,Z488,Z488⟩,Z1213,(R Z2060 u100 100),Z2907⟩,⟨⟨(R Z670 u69 69),Z3983,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1458 21),Z2335,(R Z3182 u64 64)⟩,⟨⟨Z817,Z4084,Z817,Z817⟩,Z1642,Z2435,Z3517⟩⟩,⟨⟨⟨Z284,Z3782,Z284,Z284⟩,(R u21 Z1080 21),(R u101 Z1938 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z507,Z3922,Z507,Z507⟩,Z1235,Z2135,(R u121 Z2931 121)⟩,⟨⟨Z721,Z4006,Z721,Z721⟩,Z1519,Z2356,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4119,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u101 (R u65 Z1703 65) 101),Z2473,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3598,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z904,Z4125,Z904,Z904⟩,(R u36 Z1726 36),Z2478⟩,⟨⟨Z290,Z3789,Z290,Z290⟩,(R u85 Z1103 85),(R u37 Z1959 37),Z2765⟩,⟨⟨(R u91 (R u75 Z541 75) 91),Z3929,(R u91 (R u75 Z541 75) 91),(R u91 (R u75 Z541 75) 91)⟩,(R u121 Z1268 121),Z2142,(R u121 Z2936 121)⟩,⟨⟨Z734,(R Z4011 u124 124),Z734,Z734⟩,Z1530,Z2365,Z3310⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z933,Z4146,Z933,Z933⟩,(R u51 (R u36 Z1773 36) 51),Z2567⟩,⟨⟨(R Z349 u69 69),Z3854,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1140 21),(R u101 Z1997 101),Z2797⟩,⟨⟨Z565,Z3950,Z565,Z565⟩,(R Z1336 u92 92),(R (R (R Z2195 u11 11) u44 44) u59 59),(R u57 Z2953 57)⟩,⟨⟨Z784,Z4032,Z784,Z784⟩,Z1551,Z2381,Z3341⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3712,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u28 Z1006 28),(R u37 (R Z1888 u5 5) 37),(R u51 Z2648 51)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3880,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1180,Z2031,Z2862⟩,⟨⟨Z645,Z3970,Z645,Z645⟩,(R u28 Z1411 28),(R u37 Z2285 37),(R u57 Z3112 57)⟩,⟨⟨Z806,Z4069,Z806,Z806⟩,Z1606,(R u63 Z2401 63),Z3488⟩⟩,⟨⟨⟨Z178,Z3758,Z178,Z178⟩,(R u85 Z1062 85),(R u37 Z1910 37),Z2665⟩,⟨⟨Z496,Z3908,Z496,Z496⟩,Z1218,(R u57 Z2076 57),(R u57 Z2915 57)⟩,⟨⟨Z697,Z3990,Z697,Z697⟩,Z1496,Z2342,Z3204⟩,⟨⟨Z822,Z4094,Z822,Z822⟩,(R Z1654 u92 92),(R Z2457 u44 44),Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,(R Z4130 u124 124),Z921,Z921⟩,Z1732,Z2484⟩,⟨⟨Z300,Z3816,Z300,Z300⟩,(R u85 Z1107 85),(R u37 Z1969 37),Z2770⟩,⟨⟨(R u75 Z545 75),Z3934,(R u75 Z545 75),(R u75 Z545 75)⟩,Z1288,Z2161,(R u121 Z2940 121)⟩,⟨⟨(R Z749 u11 11),Z4017,(R Z749 u11 11),(R Z749 u11 11)⟩,Z1537,Z2369,Z3317⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z967 91),(R Z4157 u124 124),(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R Z1814 u100 100) u115 115),Z2589⟩,⟨⟨Z400,Z3861,Z400,Z400⟩,(R u21 Z1145 21),Z2011,Z2804⟩,⟨⟨(R u75 Z593 75),Z3955,(R u75 Z593 75),(R u75 Z593 75)⟩,(R Z1340 u92 92),(R u75 Z2211 75),Z2972⟩,⟨⟨Z788,Z4039,Z788,Z788⟩,(R u63 Z1563 63),Z2386,Z3433⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3718,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1019,(R u101 Z1892 101),(R u51 Z2652 51)⟩,⟨⟨Z469,Z3884,Z469,Z469⟩,Z1196,Z2047,(R Z2885 u64 64)⟩,⟨⟨Z651,Z3975,Z651,Z651⟩,(R u28 (R Z1416 u27 27) 28),(R u101 Z2311 101),(R u121 Z3138 121)⟩,⟨⟨Z810,Z4074,Z810,Z810⟩,(R u28 Z1617 28),Z2412,Z3505⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3762,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1068 85),(R u37 Z1915 37),(R (R (R Z2694 u100 100) u115 115) u124 124)⟩,⟨⟨Z500,Z3914,Z500,Z500⟩,Z1223,(R u121 Z2100 121),(R u57 Z2924 57)⟩,⟨⟨Z712,Z3996,Z712,Z712⟩,Z1510,Z2346,Z3208⟩,⟨⟨Z830,(R Z4098 u124 124),Z830,Z830⟩,(R Z1658 u92 92),(R (R Z2461 u44 44) u64 64),Z3551⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3618,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,Z4136,Z925,Z925⟩,Z1758,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z319,Z3827,Z319,Z319⟩,(R u85 Z1111 85),(R u37 Z1974 37),Z2778⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z3938,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,(R u28 Z1300 28),Z2167,(R u121 Z2945 121)⟩,⟨⟨Z774,Z4023,Z774,Z774⟩,Z1541,Z2373,Z3325⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z985 u115 115),Z4163,(R Z985 u115 115),(R Z985 u115 115)⟩,(R u36 Z1822 36),Z2593⟩,⟨⟨Z404,Z3866,Z404,Z404⟩,(R u85 Z1158 85),Z2019,(R u63 Z2814 63)⟩,⟨⟨(R u75 Z600 75),Z3959,(R u75 Z600 75),(R u75 Z600 75)⟩,(R u91 (R u75 Z1387 75) 91),Z2256,(R u121 Z2980 121)⟩,⟨⟨Z792,Z4044,Z792,Z792⟩,(R u91 Z1580 91),(R u63 Z2390 63),Z3439⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3724,(R u36 Z154 36),(R u36 Z154 36)⟩,(R Z1037 u92 92),(R u101 Z1898 101),(R u51 Z2656 51)⟩,⟨⟨Z475,Z3896,Z475,Z475⟩,Z1202,Z2057,Z2902⟩,⟨⟨(R Z665 u69 69),Z3979,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1447,Z2330,(R Z3179 u64 64)⟩,⟨⟨Z814,Z4081,Z814,Z814⟩,Z1636,Z2426,Z3512⟩⟩,⟨⟨⟨Z247,Z3776,Z247,Z247⟩,Z1076,(R u101 Z1934 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z504,Z3919,Z504,Z504⟩,Z1227,Z2117,(R u57 Z2928 57)⟩,⟨⟨Z718,Z4000,Z718,Z718⟩,Z1515,Z2351,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4115,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 (R u1 Z1677 1) 37),Z2467,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z929,Z4142,Z929,Z929⟩,(R Z1762 u100 100),Z2560⟩,⟨⟨Z334,Z3831,Z334,Z334⟩,(R u21 Z1130 21),(R u101 Z1987 101),Z2793⟩,⟨⟨(R u75 Z556 75),Z3943,(R u75 Z556 75),(R u75 Z556 75)⟩,Z1320,Z2181,(R u57 Z2949 57)⟩,⟨⟨Z780,Z4028,Z780,Z780⟩,Z1545,Z2377,Z3333⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3689,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u28 Z994 28),(R (R u36 Z1839 36) u44 44),(R (R u51 Z2616 51) u59 59)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3875,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u85 Z1168 85),Z2025,(R u63 Z2826 63)⟩,⟨⟨Z621,Z3964,Z621,Z621⟩,(R u28 Z1407 28),(R (R Z2274 u100 100) u124 124),(R (R (R Z3073 u44 44) u59 59) u64 64)⟩,⟨⟨Z796,Z4048,Z796,Z796⟩,Z1587,Z2395,Z3458⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3742,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1045 21),(R u37 Z1906 37),(R u36 Z2661 36)⟩,⟨⟨Z489,Z3901,Z489,Z489⟩,Z1214,Z2064,Z2908⟩,⟨⟨Z671,Z3984,Z671,Z671⟩,Z1470,Z2336,Z3183⟩,⟨⟨Z818,Z4086,Z818,Z818⟩,Z1646,Z2437,Z3519⟩⟩,⟨⟨⟨Z285,Z3783,Z285,Z285⟩,(R u21 Z1081 21),(R u101 Z1940 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z508,Z3923,Z508,Z508⟩,(R u57 Z1242 57),(R Z2138 u44 44),(R u121 Z2932 121)⟩,⟨⟨Z723,Z4007,Z723,Z723⟩,Z1520,Z2358,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4120,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 (R u65 Z1704 65) 101),Z2474,Z3586⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
