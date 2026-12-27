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
private def s2550303 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 4362592315) (lf 3227907) (lf 14362001492)) (node (lf 10671562899) (lf 5436465167) (lf 3391829) (lf 10671562899)) (node (lf 106113677893777) (lf 53332690034775) (lf 85771570872336) (lf 106113677893777)) (node (lf 8707709976289488437388) (lf 68726792429613) (lf 12886237248) (lf 8707709976289488437388))) (node (node (lf 2617319431) (lf 11806208975238779502624) (lf 3490073) (lf 131956428636256)) (node (lf 1677893641) (lf 132506252353743) (lf 3440993) (lf 1677893641)) (node (lf 55528894275589) (lf 1843297) (lf 10939990040) (lf 55528894275589)) (node (lf 62126769446957) (lf 62129722499121) (lf 11274715176) (lf 62126769446957))) (node (node (lf 92919001325703) (lf 5704818693) (lf 3195179) (lf 92919001325703)) (node (lf 1302559) (lf 12544200348022960848916) (lf 3539303) (lf 1302559)) (node (lf 2751782921) (lf 13134550210374361710628) (lf 92369446043676) (lf 2751782921)) (node (lf 132504104607889) (lf 811059) (lf 14362001460) (lf 132504104607889))) (node (node (lf 82209907429036952849072136) (lf 1679555) (lf 3506497) (lf 82209907429036952849072136)) (node (lf 35736342700049) (lf 1810525) (lf 3219847) (lf 35736342700049)) (node (lf 1532079) (lf 7584161833) (lf 10603626526) (lf 1532079)) (node (lf 171528109228056) (lf 1711436586065690684) (lf 12885917760) (lf 171528109228056)))) (node (node (node (lf 1597573) (lf 11732417495893935505438) (lf 3350935) (lf 1925204)) (node (lf 1302681) (lf 14966989007) (lf 3539285) (lf 1302681)) (node (lf 123705863905425) (lf 53332690001951) (lf 9664102416) (lf 123705863905425)) (node (lf 4228243495) (lf 132507057627309) (lf 14362001443) (lf 4228243495))) (node (node (lf 1122439) (lf 1153027620231151776) (lf 3326235) (lf 16107044964)) (node (lf 17044376608787) (lf 1008921229322190992) (lf 3539297) (lf 17044376608787)) (node (lf 1368103) (lf 12986944728738600452128) (lf 10201096216) (lf 1368103)) (node (lf 62126769446929) (lf 13577312604388730732592) (lf 11274977320) (lf 62126769446929))) (node (node (lf 92919001391241) (lf 712775) (lf 3326251) (lf 92919001391241)) (node (lf 1318945) (lf 188022797295698) (lf 3285391) (lf 1318945)) (node (lf 7046832169) (lf 1612349146718289958) (lf 13087506460) (lf 7046832169)) (node (lf 4094074917) (lf 2105561) (lf 1925172) (lf 4094074917))) (node (node (lf 7674638256168252850312) (lf 1925327) (lf 3408201) (lf 7674638256168252850312)) (node (lf 87046200935750735069642768) (lf 68725718605853) (lf 3441021) (lf 87046200935750735069642768)) (node (lf 1053944579064430754) (lf 893035) (lf 117658348077086) (lf 1053944579064430754)) (node (lf 68723570860085) (lf 1711436585126035516) (lf 14362894422) (lf 68723570860085)))) (node (node (node (lf 1597587) (lf 12953575583) (lf 3514795) (lf 14362116182)) (node (lf 1761433) (lf 1712209) (lf 3473751) (lf 1761433)) (node (lf 319523) (lf 6376054863) (lf 117657408552976) (lf 319523)) (node (lf 11879702671) (lf 7584211023) (lf 819235) (lf 11879702671))) (node (node (lf 1630343) (lf 565315) (lf 3440927) (lf 1015915)) (node (lf 1286173) (lf 6107619411) (lf 3457381) (lf 1286173)) (node (lf 11745435815) (lf 8302034753247350751392) (lf 123155503644696) (lf 11745435815)) (node (lf 132504104607919) (lf 8892402629997261095088) (lf 11275165736) (lf 132504104607919))) (node (node (lf 112709673787525) (lf 113263053914246) (lf 3506485) (lf 112709673787525)) (node (lf 18144022437905) (lf 14967054551) (lf 3457393) (lf 18144022437905)) (node (lf 792726454291169416) (lf 7584161893) (lf 10469802012) (lf 792726454291169416)) (node (lf 11363464594523139899412) (lf 8389615707) (lf 13087801408) (lf 11363464594523139899412))) (node (node (lf 46732801122323) (lf 6241787981) (lf 3162443) (lf 46732801122323)) (node (lf 106113677910169) (lf 68725987057741) (lf 3359103) (lf 106113677910169)) (node (lf 3288702989) (lf 1941739) (lf 15771877406) (lf 3288702989)) (node (lf 68723839311901) (lf 210014103650366) (lf 1597540) (lf 68723839311901)))) (node (node (node (lf 10000343173) (lf 864796144299262110) (lf 3375377) (lf 14362312790)) (node (lf 1761439) (lf 7583965261) (lf 3211615) (lf 1761439)) (node (lf 1368227) (lf 123710025195735) (lf 9664692240) (lf 1368227)) (node (lf 16040583343) (lf 131407344681134) (lf 16107044899) (lf 16040583343))) (node (node (lf 1677860873) (lf 1630403) (lf 3227943) (lf 1677860873)) (node (lf 85837127663781805736230924) (lf 1531274456545771588) (lf 3408231) (lf 85837127663781805736230924)) (node (lf 26940786663461) (lf 827491) (lf 131951596797976) (lf 26940786663461)) (node (lf 132504104607917) (lf 1007715) (lf 12885426228) (lf 132504104607917))) (node (node (lf 25840603766799) (lf 1477237857751449608) (lf 3211583) (lf 25840603766799)) (node (lf 53328528793617) (lf 15101272217) (lf 3506547) (lf 53328528793617)) (node (lf 1044931881915941000) (lf 7584161833) (lf 10469998620) (lf 1044931881915941000)) (node (lf 4362510361) (lf 68727732019293) (lf 12885721152) (lf 4362510361))) (node (node (lf 46732801187861) (lf 7315496973) (lf 3293515) (lf 46732801187861)) (node (lf 123708011454623) (lf 68725718491165) (lf 3473791) (lf 123708011454623)) (node (lf 7315234829) (lf 62129722662989) (lf 11275624488) (lf 7315234829)) (node (lf 106115557187741) (lf 17248821441) (lf 16107044931) (lf 106115557187741))))) (node (node (node (node (lf 1106053) (lf 4362592303) (lf 3252619) (lf 15033172052)) (node (lf 1253523) (lf 6375989319) (lf 3424597) (lf 1253523)) (node (lf 123705863938193) (lf 6510338139) (lf 86871082516496) (lf 123705863938193)) (node (lf 3288719399) (lf 110016382146554406048989228) (lf 1335363) (lf 3288719399))) (node (node (lf 4764852231) (lf 106115691323553) (lf 3522841) (lf 15033401440)) (node (lf 1261025489527668744) (lf 123709085573265) (lf 3473761) (lf 1261025489527668744)) (node (lf 88255274378863047984037892) (lf 1585320401457348688) (lf 92369177608216) (lf 88255274378863047984037892)) (node (lf 35737416572945) (lf 13577312605488510992464) (lf 105564391079976) (lf 35737416572945))) (node (node (lf 84122371432581) (lf 55531042086981) (lf 3244331) (lf 84122371432581)) (node (lf 10551960982613844549658) (lf 1531274456545656852) (lf 3178861) (lf 10551960982613844549658)) (node (lf 3288670245) (lf 13134568224772871192612) (lf 10469408796) (lf 3288670245)) (node (lf 3557187621) (lf 679987) (lf 15033172020) (lf 3557187621))) (node (node (lf 82209907429036952849055752) (lf 1925325) (lf 3522881) (lf 82209907429036952849055752)) (node (lf 53328528744465) (lf 53332555817045) (lf 3375485) (lf 53328528744465)) (node (lf 1925295) (lf 16175145129) (lf 105563719991326) (lf 1925295)) (node (lf 4228358203) (lf 1711436586065559612) (lf 688195) (lf 4228358203)))) (node (node (node (lf 1335431) (lf 12953575611) (lf 3416479) (lf 16107044948)) (node (lf 14429708441) (lf 16040730831) (lf 3359063) (lf 14429708441)) (node (lf 123708011454617) (lf 6510338127) (lf 105562780467216) (lf 123708011454617)) (node (lf 7449468967) (lf 1957999) (lf 14362632278) (lf 7449468967))) (node (node (lf 11208302727) (lf 1153027620231053472) (lf 3522845) (lf 1015908)) (node (lf 32437673631771) (lf 5839167571) (lf 3375461) (lf 32437673631771)) (node (lf 3154452519) (lf 1585320401457250336) (lf 13087473688) (lf 3154452519)) (node (lf 106114751783081) (lf 132506789224625) (lf 117659019165736) (lf 106114751783081))) (node (node (lf 1155085) (lf 5839052807) (lf 3375413) (lf 1155085)) (node (lf 18144022470681) (lf 188022327492678) (lf 3375473) (lf 18144022470681)) (node (lf 89464347790445215167578120) (lf 1612345847780524070) (lf 10469670940) (lf 89464347790445215167578120)) (node (lf 4094074901) (lf 1908953) (lf 16107044916) (lf 4094074901))) (node (node (lf 7674638256168252833928) (lf 1794243) (lf 3424585) (lf 7674638256168252833928)) (node (lf 106113677910173) (lf 53332555767885) (lf 3473789) (lf 106113677910173)) (node (lf 1417261) (lf 909419) (lf 123155906297886) (lf 1417261)) (node (lf 35738221977629) (lf 210014909087838) (lf 15033172035) (lf 35738221977629)))) (node (node (node (lf 873787397950718084) (lf 106115691307167) (lf 3547567) (lf 14362173526)) (node (lf 1302675) (lf 6510223439) (lf 3490135) (lf 1302675)) (node (lf 417827) (lf 6376054815) (lf 123154966773776) (lf 417827)) (node (lf 12819226791) (lf 7584210991) (lf 1335396) (lf 12819226791))) (node (node (lf 1122313) (lf 581699) (lf 3522847) (lf 1925244)) (node (lf 51129237069845) (lf 5839151123) (lf 3506533) (lf 51129237069845)) (node (lf 11342766215) (lf 9445746397716005191840) (lf 10201366552) (lf 11342766215)) (node (lf 106114751766697) (lf 9445818464107209818288) (lf 15771959336) (lf 106114751766697))) (node (node (lf 112710479126669) (lf 5436399685) (lf 3522869) (lf 112710479126669)) (node (lf 35736342749209) (lf 122060287959238) (lf 3482023) (lf 35736342749209)) (node (lf 1044931881915957412) (lf 860261) (lf 10469859356) (lf 1044931881915957412)) (node (lf 1564839) (lf 8389615675) (lf 12885590080) (lf 1564839))) (node (node (lf 46731190542357) (lf 6241755205) (lf 3195211) (lf 46731190542357)) (node (lf 123705863954585) (lf 68725987057693) (lf 3383707) (lf 123705863954585)) (node (lf 7315267629) (lf 1958123) (lf 131951999451166) (lf 7315267629)) (node (lf 68723570810925) (lf 1720442135247568958) (lf 1925187) (lf 68723570810925)))) (node (node (node (lf 11074084997) (lf 1581121) (lf 3440913) (lf 15033204832)) (node (lf 1761415) (lf 7584096337) (lf 3318163) (lf 1761415)) (node (lf 1351717) (lf 123710025162959) (lf 85772107743256) (lf 1351717)) (node (lf 16040452239) (lf 1974385) (lf 16107462768) (lf 16040452239))) (node (node (lf 2751602697) (lf 5704884293) (lf 3309863) (lf 2751602697)) (node (lf 6936696433977169445004) (lf 12544200348022960848916) (lf 3424615) (lf 6936696433977169445004)) (node (lf 2751782949) (lf 55531981545509) (lf 10201563160) (lf 2751782949)) (node (lf 106114751733905) (lf 1007699) (lf 548916) (lf 106114751733905))) (node (node (lf 43432789811215) (lf 1477237857751433224) (lf 3350935) (lf 43432789811215)) (node (lf 53330676293663) (lf 123159866687640) (lf 3252619) (lf 53330676293663)) (node (lf 10994736881380318609442) (lf 860201) (lf 10603487262) (lf 10994736881380318609442)) (node (lf 3557105689) (lf 68727732019261) (lf 12885778496) (lf 3557105689))) (node (node (lf 86321931657363) (lf 100344827939109294114897932) (lf 3342667) (lf 86321931657363)) (node (lf 88521223381137) (lf 105181121517887267174711324) (lf 3506559) (lf 88521223381137)) (node (lf 15906218149) (lf 68727060930637) (lf 426019) (lf 15906218149)) (node (lf 106115557073053) (lf 141303419248833) (lf 16107724912) (lf 106115557073053))))) (node (node (node (node (lf 1204357) (lf 4362592287) (lf 3293443) (lf 819284)) (node (lf 14429659283) (lf 7449731143) (lf 3473749) (lf 14429659283)) (node (lf 123708011454621) (lf 53332690034719) (lf 10939924496) (lf 123708011454621)) (node (lf 4228259887) (lf 110016824881924623630434348) (lf 688163) (lf 4228259887))) (node (node (lf 4765048839) (lf 141300197744817) (lf 3277083) (lf 876644)) (node (lf 10268876937) (lf 123709085556881) (lf 3490145) (lf 10268876937)) (node (lf 95119098552453) (lf 12986944728738600452128) (lf 10200973336) (lf 95119098552453)) (node (lf 62126769446953) (lf 13577312605488510992432) (lf 11274838056) (lf 62126769446953))) (node (node (lf 92918464454789) (lf 1630279) (lf 3260715) (lf 92918464454789)) (node (lf 10551960982613844549646) (lf 1761367) (lf 3309933) (lf 10551960982613844549646)) (node (lf 2751766537) (lf 13134568226422339960868) (lf 105563585773596) (lf 2751766537)) (node (lf 3557187605) (lf 1666398938913718322) (lf 819252) (lf 3557187605))) (node (node (lf 7674566190327676371080) (lf 1695939) (lf 3547567) (lf 7674566190327676371080)) (node (lf 53330676293657) (lf 68725987057755) (lf 3391869) (lf 53330676293657)) (node (lf 1532067) (lf 16108036264) (lf 13087522846) (lf 1532067)) (node (lf 1548349) (lf 14020088513050138345532) (lf 1597524) (lf 1548349)))) (node (node (node (lf 1597575) (lf 106115691405471) (lf 3449251) (lf 1015892)) (node (lf 1253511) (lf 16040845519) (lf 3408215) (lf 1253511)) (node (lf 123708011454609) (lf 6510338079) (lf 13087408144) (lf 123708011454609)) (node (lf 7449600047) (lf 925807) (lf 15033172003) (lf 7449600047))) (node (node (lf 11208351879) (lf 1153027620096835744) (lf 3359007) (lf 16107044971)) (node (lf 50029859676187) (lf 6107603027) (lf 3391845) (lf 50029859676187)) (node (lf 2751782919) (lf 1585320401323032608) (lf 10201235480) (lf 2751782919)) (node (lf 132503030849705) (lf 9445818464107210014928) (lf 123156577386536) (lf 132503030849705))) (node (node (lf 9887797121270329483268) (lf 581639) (lf 3424565) (lf 9887797121270329483268)) (node (lf 18144022470673) (lf 188022797295686) (lf 3408241) (lf 18144022470673)) (node (lf 97318121824393) (lf 1612349146718060582) (lf 117658213859356) (lf 97318121824393)) (node (lf 3557072917) (lf 17181769944) (lf 1015860) (lf 3557072917))) (node (node (lf 1220755) (lf 1925339) (lf 3457353) (lf 1220755)) (node (lf 123705863954589) (lf 68725987057749) (lf 3506557) (lf 123705863954589)) (node (lf 3288703013) (lf 876643) (lf 10604019742) (lf 3288703013)) (node (lf 68723839311925) (lf 210014909087806) (lf 15033983072) (lf 68723839311925)))) (node (node (node (lf 1089541) (lf 12819325087) (lf 3383707) (lf 15772336214)) (node (lf 1761427) (lf 7583965263) (lf 3178845) (lf 1761427)) (node (lf 811043) (lf 6375989279) (lf 15771762704) (lf 811043)) (node (lf 11745419407) (lf 909391) (lf 1335403) (lf 11745419407))) (node (node (lf 1677795335) (lf 680003) (lf 3326241) (lf 16107143280)) (node (lf 51129237069837) (lf 51132995624981) (lf 3539301) (lf 51129237069837)) (node (lf 783718705347707014) (lf 9445746397715736690848) (lf 10201423896) (lf 783718705347707014)) (node (lf 132503030833321) (lf 9445818464106941382832) (lf 131952670539816) (lf 132503030833321))) (node (node (lf 95118293049477) (lf 1477237857751449668) (lf 3211577) (lf 95118293049477)) (node (lf 53328528793625) (lf 15101272279) (lf 3359091) (lf 53328528793625)) (node (lf 1044928033423917192) (lf 7047258153) (lf 15771861020) (lf 1044928033423917192)) (node (lf 1556646) (lf 1007707) (lf 117660629778496) (lf 1556646))) (node (node (lf 29138736029701) (lf 7315497029) (lf 3244363) (lf 29138736029701)) (node (lf 106113677910161) (lf 68725718556749) (lf 3408255) (lf 106113677910161)) (node (lf 4094009381) (lf 1941613) (lf 10604216350) (lf 4094009381)) (node (lf 68723570810909) (lf 17248952545) (lf 1597547) (lf 68723570810909)))) (node (node (node (lf 10000375941) (lf 35738356260913) (lf 3408153) (lf 15033262176)) (node (lf 963857191877623942) (lf 6510223377) (lf 3375457) (lf 963857191877623942)) (node (lf 55528894308389) (lf 123710025162911) (lf 86871619387416) (lf 55528894308389)) (node (lf 1450033) (lf 62129856946257) (lf 1015843) (lf 1450033))) (node (node (lf 2751668233) (lf 6778626117) (lf 3375401) (lf 2751668233)) (node (lf 8117288054694580748428) (lf 1531274456545771540) (lf 3457383) (lf 8117288054694580748428)) (node (lf 22542605918217) (lf 13134568226422340206660) (lf 86871887822876) (lf 22542605918217)) (node (lf 132504104607913) (lf 1007667) (lf 1597492) (lf 132504104607913))) (node (node (lf 927837191354310790) (lf 12175328519692063703106) (lf 3375425) (lf 927837191354310790)) (node (lf 18143888220177) (lf 6376104027) (lf 3449251) (lf 18143888220177)) (node (lf 1433773) (lf 7584161893) (lf 10940039198) (lf 1433773)) (node (lf 4362412057) (lf 68726792364093) (lf 15772155968) (lf 4362412057))) (node (node (lf 86321931657349) (lf 5436465223) (lf 3391821) (lf 86321931657349)) (node (lf 106113677893785) (lf 121510666272924) (lf 3539327) (lf 106113677893785)) (node (lf 12684992653) (lf 68727060930605) (lf 1335348) (lf 12684992653)) (node (lf 103916332482716) (lf 141303352131776) (lf 1015875) (lf 103916332482716))))) (node (node (node (node (lf 1335429) (lf 4228341791) (lf 3326211) (lf 876628)) (node (lf 10671562887) (lf 14027448519) (lf 3490133) (lf 10671562887)) (node (lf 106113677861009) (lf 6510338135) (lf 92368640737296) (lf 106113677861009)) (node (lf 7449485359) (lf 110016824868412175078228012) (lf 1335380) (lf 7449485359))) (node (node (lf 9597689991) (lf 1153027620231151792) (lf 3293467) (lf 1925220)) (node (lf 972865490711117960) (lf 132506252353681) (lf 3514795) (lf 972865490711117960)) (node (lf 94569074278532) (lf 1585320401457348640) (lf 105563317338136) (lf 94569074278532)) (node (lf 62125695639569) (lf 13577312605488242360368) (lf 13087604776) (lf 62125695639569))) (node (node (lf 92919001325701) (lf 647239) (lf 3309867) (lf 92919001325701)) (node (lf 12819095707) (lf 1540282755446358086) (lf 3342701) (lf 12819095707)) (node (lf 3288670217) (lf 1612349146718289990) (lf 10469531676) (lf 3288670217)) (node (lf 29140480991253) (lf 2105577) (lf 876596) (lf 29140480991253))) (node (node (lf 7674638256168252850316) (lf 1794255) (lf 3375433) (lf 7674638256168252850316)) (node (lf 53330676293649) (lf 68725718605909) (lf 3416479) (lf 53330676293649)) (node (lf 1925307) (lf 1925227) (lf 10603888670) (lf 1925307)) (node (lf 68723839311931) (lf 14020088513050138345532) (lf 14362001475) (lf 68723839311931)))) (node (node (node (lf 1335443) (lf 12953575599) (lf 3482023) (lf 123159664394326)) (node (lf 14429659271) (lf 16040714383) (lf 3424599) (lf 14429659271)) (node (lf 303139) (lf 6376087639) (lf 9664364560) (lf 303139)) (node (lf 11879702695) (lf 7584211023) (lf 15033720928) (lf 11879702695))) (node (node (lf 1368199) (lf 1597507) (lf 3408159) (lf 16108052592)) (node (lf 10404369013426366930962) (lf 5704933395) (lf 3424613) (lf 10404369013426366930962)) (node (lf 10846892702916925472774) (lf 9445746397716005191888) (lf 117657945423896) (lf 10846892702916925472774)) (node (lf 106114751783057) (lf 9445818464107210014896) (lf 11275108392) (lf 106114751783057))) (node (node (lf 86321394720901) (lf 5839118407) (lf 3473717) (lf 86321394720901)) (node (lf 53328528793629) (lf 1540282755446358086) (lf 3441009) (lf 53328528793629)) (node (lf 128104984289447) (lf 1908841) (lf 123155772080156) (lf 128104984289447)) (node (lf 33538661720085) (lf 1024123) (lf 12885450816) (lf 33538661720085))) (node (node (lf 1220629) (lf 1053962173398220994) (lf 3490121) (lf 1220629)) (node (lf 88521357598865) (lf 53332555767837) (lf 3539325) (lf 88521357598865)) (node (lf 4094042157) (lf 1007723) (lf 10604077086) (lf 4094042157)) (node (lf 68723839311917) (lf 210014908956734) (lf 819267) (lf 68723839311917)))) (node (node (node (lf 2483134469) (lf 12819226783) (lf 3178765) (lf 131955757547606)) (node (lf 1302663) (lf 6510223437) (lf 3277149) (lf 1302663)) (node (lf 1351843) (lf 105784551419033653416149022) (lf 131951059927056) (lf 1351843)) (node (lf 16040452263) (lf 909359) (lf 1925283) (lf 16040452263))) (node (node (lf 1677795333) (lf 811075) (lf 3227941) (lf 1677795333)) (node (lf 85837127663781805736280084) (lf 51132995510293) (lf 3359079) (lf 85837127663781805736280084)) (node (lf 1384489) (lf 9445746396616225063072) (lf 15771828248) (lf 1384489)) (node (lf 106114751766673) (lf 9445818463007429755056) (lf 11275305000) (lf 106114751766673))) (node (node (lf 17043571204103) (lf 1477237857080344584) (lf 3178813) (lf 17043571204103)) (node (lf 35736342749201) (lf 14564384921) (lf 3391859) (lf 35736342749201)) (node (lf 1044931881915957384) (lf 925801) (lf 131951865233436) (lf 1044931881915957384)) (node (lf 4362510377) (lf 1007675) (lf 123158187999296) (lf 4362510377))) (node (node (lf 46732801155093) (lf 7315628109) (lf 3260747) (lf 46732801155093)) (node (lf 123705863954577) (lf 68725718556701) (lf 3441023) (lf 123705863954577)) (node (lf 7315365933) (lf 68727060930661) (lf 11274616867) (lf 7315365933)) (node (lf 95507501207548606221221916) (lf 17248952513) (lf 1925315) (lf 95507501207548606221221916)))) (node (node (node (lf 11074183301) (lf 35738356260897) (lf 3473689) (lf 15772418144)) (node (lf 1253401) (lf 7583965201) (lf 3408225) (lf 1253401)) (node (lf 55528894341157) (lf 1004422578034032798) (lf 10200834072) (lf 55528894341157)) (node (lf 62126769446959) (lf 62129856716849) (lf 1335420) (lf 62126769446959))) (node (node (lf 84122371432583) (lf 6778691653) (lf 3162411) (lf 84122371432583)) (node (lf 8117414157133615890572) (lf 1531270608053633044) (lf 3506535) (lf 8117414157133615890572)) (node (lf 3288670247) (lf 13134568226422340206628) (lf 10940022812) (lf 3288670247)) (node (lf 132503030800529) (lf 811091) (lf 688180) (lf 132503030800529))) (node (node (lf 44531361898505) (lf 1695949) (lf 3408193) (lf 44531361898505)) (node (lf 53328528777241) (lf 14967087323) (lf 3187075) (lf 53328528777241)) (node (lf 1433763) (lf 7047258153) (lf 92369580261406) (lf 1433763)) (node (lf 171528109326376) (lf 1711436586065690716) (lf 131954281152576) (lf 171528109326376))) (node (node (lf 83572884127876) (lf 7449747535) (lf 3375445) (lf 83572884127876)) (node (lf 123705863938201) (lf 1826911) (lf 83572547584016) (lf 123705863938201)) (node (lf 15906349229) (lf 68726792429645) (lf 12885426211) (lf 15906349229)) (node (lf 1564735) (lf 3195139) (lf 1597564) (lf 1564735))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a31bc249058d 0xfba01fc03f0086 0xaac1644639879e 0xf7c1dd82b88c77) (w 0x103c27484850c7b 0xd1425784b1081a 0x103e1bb823f06ba 0x12b231fc3bb07dd)) (q (w 0x190e266864189ce 0x122a322c3090599 0xb34233864789e6 0x1926124835b04ae) (w 0x127c325c4e709c9 0x193e19383df0c9b 0xfb2328c37f05e2 0xaac15e4653871a))) (q (q (w 0x195e27984f08cab 0xf8c1f7865989c6 0x19761e783130cb7 0x197e04080870025) (w 0xf7c330c64b0999 0xfe42f046638746 0x3e42ba46658c46 0x5a2333c6230bc2)) (q (w 0xd1a106c20d0426 0x13cc23f42138672 0xb1c15d86698916 0x138423942bb8556) (w 0x19ae279849c88e7 0x13541e2466d89e2 0x134c24844d5882a 0xd02338c4bd0cdf)))) (q (q (q (w 0x139c2404673877e 0x122a33bc49f0ceb 0x1292335c2c70cd6 0xf3c1f544a5894e) (w 0x120e26e84828cf3 0x1204205849f0659 0x19f6279845c8cf7 0x5a233fc4f309c5)) (q (w 0x13cc26546818366 0x111c24d84788d07 0x1122342c15b04ba 0x11ec224c15b0812) (w 0x12c426984848d0f 0x1a2e1a082bf0d13 0xb0233ec67d09e1 0xb0a346c1d10786))) (q (q (w 0x129c243467b8cf6 0x170c08585b88d1f 0x180c08585d28d23 0x1a560de81588d27) (w 0xfba34bc4f3096d 0xef41f743d587aa 0x1a6e223815a8d33 0xcda34ec31904dd)) (q (w 0x1a0c278469f85c2 0x8aa341c3ed09e3 0x19f432946a1837a 0x1594009467d8442) (w 0x23c04285658aba 0x197c2b440858116 0x216042858b0bd2 0x22e04680830025))))) (q (q (q (q (w 0xf8a047c4dd09d1 0xf3c1f1465f85e6 0x1a9632c83e08d47 0x1a9e03e807b0025) (w 0xb1a354c07d014d 0x137424746ab860e 0xb1c357c4f70d5b 0x1ace26e846a8d63)) (q (w 0x136c20044a18942 0x1ade00084430d6b 0x97400086b508e9 0x102c27283e28d6b) (w 0x1aee32683e28d73 0x122c35546bd865a 0x1b0623f86bf882a 0x139c23446c38572))) (q (q (w 0x1b1e12a86c58902 0xfba364c11d0681 0xc3419586cb8cda 0x102420346cd840a) (w 0x105c26f8470880f 0xefc19e440984ba 0x120425682b9082f 0x129419146cf8816)) (q (w 0x191c27146d189f6 0x1b5625384928da7 0xc9c1f1821f0c71 0x103424e84e309ee) (w 0xb1c245848f082a 0x87e17683cf0556 0xcaa20ac3cf07bd 0xd7c1a046d78536)))) (q (q (q (w 0x82c11446d9823a 0x19ae33583268db7 0xcb236ec23f0bb1 0x1aec19346df8536) (w 0x1b861be83e08d77 0x108a371c4a708dd 0x7ec10644238826 0x1b96075822d0456)) (q (w 0x150a373c23f0571 0x120c27446e980e6 0xf8c1dd82bc8dd7 0x103420884e9090e) (w 0x2206c44d08a2 0xaf2201c4030802 0x89a208c2ab0d82 0xeb20c9c193031e))) (q (q (w 0xd7c12b43ad8552 0xed614883b4889b 0x121e183830d0ad1 0x1712226c03d0899) (w 0x9d41ef46c1847e 0xddc1fb85ca84eb 0xfb2376c5c50b72 0x104c22946ef83fe)) (q (w 0x114e35b815a8827 0x168235bc4a10659 0x110c0ad46f183b2 0xf7c37582bc8887) (w 0x1bd61dc833c8de7 0xf8a37bc47504b9 0x120427282b90776 0x134c268440b8816)))))) (q (q (q (q (q (w 0x952272c4a309a3 0xd7412a46f98942 0x190423446fb847e 0x1bfe269846c8dfb) (w 0x1dc3744701883e 0x1c0e33a841c8dd3 0x87a382c2ab0d55 0xc1c335421f860e)) (q (w 0x1c2618385aa8e0f 0x10421f2c3cf07c9 0x75c2ea470b85de 0x75c2d4470d8b56) (w 0x1e4385470f8ba6 0x1c1e06487068e17 0x1aea21ec4f30879 0xf7a388c1f5019e))) (q (q (w 0x7cc1f0471386ee 0x1ab4163471586fa 0x9742398498858f 0x1266233825488e7) (w 0x1c5e1f584f10749 0x8fc1f486eb0571 0x1c6e27984aa8e33 0x1c76189820507dd)) (q (w 0x195438fc6eb07c5 0x1c860fa807905ee 0xe920cac19500b9 0xb4c2e046838d06) (w 0x11341f9824905fe 0x1c8e23484f507e7 0x137423384f707e5 0xd2425b84bb09e6)))) (q (q (q (w 0x139c25683410276 0xce41ad81db0e46 0x1ba40fd818087e7 0x107c03180a30096) (w 0x34426e84d30836 0x96c284846b08da 0x46c1d98291054e 0x6e419e834106ea)) (q (w 0xc6c1c4869c8097 0xa442e083b305a6 0x11a4226825b0492 0xe2c02584ad09ce) (w 0xf2c1b281b907e6 0x172436085bd026e 0xd6c1fc85bf007a 0x17341e785c50672))) (q (q (w 0xc4c324404b83b6 0x12c1e682d50b82 0x83c1fc856102d2 0xf40ff82110416) (w 0x16fc36085c90b72 0x12e0ed81d50afa 0x12fc1a0813b0695 0xce423784a70966)) (q (w 0xd6c36085c504ae 0x92418982cc81a3 0xb2c1df83468277 0xe2638f82bc8303) (w 0x106e1e783f385ee 0xf3c20fc38d07d5 0x192617b82bc88df 0x1a761f584f1074d))))) (q (q (q (q (w 0x13da381c7030145 0xc04e471f89ba 0x1b1412d4005800a 0x1cc38182be813b) (w 0x23c25746c58196 0xd14381c3e1011f 0x7f608281fc8e47 0x5840c781930456)) (q (w 0xbc0e9813502ba 0x46409b85b907f2 0xb4a025c04b03b6 0x19cc15f47258632) (w 0x1cc20d4727847e 0x18ec33482bc8e53 0x7e40fd81688e57 0x1cbe36e82be8e5b))) (q (q (w 0xd241f0867f096d 0xb2a33fc33906ee 0x28a398c34d0ce2 0x19bc16547018e02) (w 0x139c25c446d88da 0x1cce17e832e8cdf 0x1a1239ac6fd04ad 0x16fa39bc395072e)) (q (w 0x9140ed803d01a2 0x11b412b404b8096 0x1ce615586dd08db 0xe94267c4dd099d) (w 0xa7c1d3473b8976 0xd1c1df82ce8e7b 0x1cec1a4473f8492 0xe3433f473b86ee)))) (q (q (q (w 0x19a4165467f879e 0xaac12486550e83 0x1e43a2c2f70e87 0xcc12487388e8f) (w 0x151407f86a7014e 0x2442ea808d0e8e 0x17442f085d30b72 0x12c29382d90b02)) (q (w 0xe3439d4739869e 0x190c1d2473b8672 0xce41bb833f0e93 0x17842dc85d9023a) (w 0xfd42ef838d06b2 0x149c39c82d9079a 0x5041a543598096 0x139c23484b904ae))) (q (q (w 0xce411f86d9095a 0x92429985250e73 0xb54297852d06b6 0x1d2e1fc83cd05b2) (w 0xd023a6c38d068d 0x1d461a7874f847e 0x1e40fa82f70d19 0x8b4107872c8d1b)) (q (w 0x1cb436d47538456 0x1d4c0dc81b102d2 0x1a3428d81050db7 0x14dc29083f9047e) (w 0xddc1c683a48eab 0x121422787550a72 0x12c427384d3099a 0xce408e8751095a))))))) (q (q (q (q (q (q (w 0x14ec299852d0a4a 0x1cc23a8c74b069e 0xf9a398c249071a 0x137425747558dd6) (w 0x1d5e25384b2895f 0x12ea344c6890679 0xf3c34e471f8e3e 0x8b40dc820c8d3b)) (q (w 0x134c25e47598452 0x12063378480897b 0x342337c0910b81 0x13cc2558341028a) (w 0x171419c86c1096e 0xd2c0a080d0828b 0x3462e28339028a 0x34606882490cdd))) (q (q (w 0x15320a2c2490e71 0xc6c19a47398122 0x185436d475b8542 0x51439c80910b16) (w 0x134c242844f0d1a 0x8fc08e86d90962 0xa4434f47398216 0x5040e282590caa)) (q (w 0x12fc26c834b078a 0x13cc253846708fe 0xf3c165848b0926 0x24430882ab0492) (w 0xd94085834f0e72 0x51430c4141826e 0x7520e2c62b0122 0x6e409a81690416)))) (q (q (q (w 0x1d1c2a844938362 0x184404684930ea6 0xce42c986270122 0xd3c06881c50282) (w 0xb641fc83650216 0x2d406140d1826e 0x137420c843100c6 0x334245848f09e6)) (q (w 0x10b4279841880c7 0x2ac02d80c300c2 0x111c23a815b04ba 0x1014200849b09b6) (w 0x334095812d0002 0x52c21e84b680b7 0xb3c159805b0696 0xa9c287803b00c6))) (q (q (w 0xbe417483370522 0x16142f1860705c2 0xa341cc405b8492 0x1972030c3350766) (w 0x152c0b4816b00b6 0x7fc105820f03ca 0xc4c115822d0ea6 0x2342b380150926)) (q (w 0x24430080890116 0x18343028339023a 0x161c2f286090b7e 0xd3c09b836501a2) (w 0xb641fc810b0e96 0x16e02583590ea2 0x4640c7808d0269 0x164229406383aa))))) (q (q (q (q (w 0x31405580a900ae 0xf8202bc0cd0186 0xddc391405986ee 0x6dc3a940a9847e) (w 0x113c34640ab82d2 0x123c16440b5890a 0x1512066c4f709ba 0x134c258412b8e42)) (q (w 0x1a9c09585d2825b 0x11aa095c5810ba2 0x63c1154141899e 0x8b40db820c8297) (w 0x82c0b4418f8452 0xa361c6860a838b 0xd22167c2490c2d 0x1c6c24542e9871a))) (q (q (w 0x92411f82cb0682 0x19841d442f98672 0xa7c12d435987be 0x101e20380008803) (w 0x106614f83cf06b1 0x8a2218c03b04b5 0x75221ec1e503fe 0xfc20a5c20f0296)) (q (w 0xfc0534447871a 0xa5426683a2807f 0x12b412e84e70722 0x103c1a282f505ce) (w 0x1972227c23f06ee 0xbdc1f14453840a 0x2ce05980c288d7 0x9620cbc19703a9)))) (q (q (q (w 0xa7c1c683a70282 0x122e19c834888eb 0x114e0f882f708a5 0x884231c46508c5) (w 0xa7c1d4448f89fa 0x92419c834a8927 0xc4c066871c894f 0x107405140cd879e)) (q (w 0x143c0d3860a883b 0x12c61558728895b 0xefc21087570681 0x108606586c50146) (w 0x192225bc4dd0975 0xaac39544bb80f2 0x13dc18982c6899f 0x173422985be858f))) (q (q (w 0x134e2dc85610a86 0x1c3c2a287470bc1 0x3cc09b84d303ae 0x1c72079c10b01fe) (w 0x123e10283cf091e 0x173404480cd0ac1 0x16e42df82ab09a7 0x17641a7814489b3)) (q (w 0x4dc26c81d70e1e 0x106a0a2c2d9079a 0xf3c054441b80f2 0xb6406883cc89b3) (w 0x119421944dd828a 0x130400a80570867 0xa9c253808b0a1e 0x17941e6834f00c2)))))) (q (q (q (q (q (w 0x16142f186070c12 0x15e16c83130c0a 0x182c1bb86a50c71 0x152c0b5817f00ae) (w 0x1d4c0b48313079e 0x182430685670c0a 0x84410581e509ba 0x4fc115822d03fe)) (q (w 0x86c0a5805b033a 0x158202bc0f3028a 0x134c2dc40618112 0x22e155805707f2) (w 0x2a422781e90d0d 0x4fc39840a9879e 0x75c02d85df0292 0xfd41fc82ab0116))) (q (q (w 0xfa045c5bf00ae 0x174404680830256 0x177c1e781a70a16 0x22c0eb805b0bc2) (w 0x3cc02b83f907ea 0x15e337803f85b2 0x4dc02b80910e19 0x3443004057807e)) (q (w 0x15c1fc83cd0122 0x108201fc2d9007e 0x15842a186e90d82 0x51c07c810500af) (w 0x16fc02581490286 0x22e2e281dd0b72 0x8ac3a9821100ad 0xfe42df85c50116)))) (q (q (q (w 0x6740a381430292 0x17240ee804b0b72 0x1b62025c03f0a4a 0x8fc19c80b5025a) (w 0x22e08280578a36 0x14cc045875300ad 0x6740a1852d0a76 0x149c02d853707f2)) (q (w 0xfc02581d703b6 0xf340688586807f 0x160429082d907f2 0xfc2be81d703b6) (w 0x12e1e7871c807f 0x65202bc23f0c55 0xdcc1cc402d805a 0x22e11c825080b7))) (q (q (w 0x49a068c1190269 0xda41c340f3822e 0x4ae1b48384824f 0x4ba09ac3690705) (w 0x43c091412f8222 0x4fe1a984a68247 0x1cea07ac0f5031d 0xd4433f414586a2)) (q (w 0x5261ae84d8828f 0x1cda0c7c2f30e21 0x404055419586d6 0x69e1ab84748157) (w 0x20eec4050001 0x10fc0ad400187fe 0xe0e220815a84a3 0x9720adc44502b5))))) (q (q (q (q (w 0x11dc12e438588e2 0xe6623c825c870f 0x9ea12ec47b04b9 0x135c1e2427b88fa) (w 0xffe279842c878b 0xf1213dc4e704f5 0x119421543c589ce 0x94626f8250880b)) (q (w 0x21c2c4df0709 0x13841c1400189c2 0x108626d84368707 0x56a215c4db0871) (w 0x13241c3415b8992 0x109e24d8426870f 0xe620eec49b03b9 0x116c21443998936))) (q (q (w 0x10b622d84348853 0x4a21ac5f70025 0x17d4009426584ca 0x8be1178012886f) (w 0x4a11cc2390025 0x9ac009426184c2 0x10e62d3801284d7 0x4a21fc5f10025)) (q (w 0x174400944418bca 0x113e2ff8012888b 0x4a22dc5fb0025 0x14ac00944658bd2) (w 0x11d62f6801288e3 0x4a23bc5bd0025 0x152400944798a1a 0x46008826e8027)))) (q (q (q (w 0x9ba004c00904dd 0x165c21a400d801a 0x10d62ca843684df 0x10e2117c583045d) (w 0x164c21f44378af2 0x10fe2c384408873 0x113a220c5810889 0x166c22d44458b3e)) (q (w 0x116e2c58464889f 0x11d2232c52108e1 0x15f423b44718b1e 0x11de282847888eb) (w 0x1b32009c53f0025 0xd4c17c447981b6 0x2a61ae80a885f3 0x11ee0d483770925))) (q (q (w 0x150a23ec38d0b95 0x10da249c1ed03e2 0x11d224dc08d0106 0x712253c08d0106) (w 0x8b411481af036e 0xabc15686b4838b 0x132603982c28983 0x5a2269c6b704b5)) (q (w 0xf520dbc1b7035e 0xc1419343d58606 0xe642628126860b 0x135e3368326824f) (w 0xaf2182c2e30609 0x127433a86570c7e 0x96a26cc327093e 0x4422041418282)))))))) (q (q (q (q (q (q (q (w 0x1aa26dc009001a 0xce43a6404f809e 0x137e10383ee89bb 0xcf2270c0990ac5) (w 0x8dc2f785fd06ee 0xbb419644e78462 0xdbc1f0863089e7 0xf3c02c450586d2)) (q (w 0x143630686050a17 0xf8a0fbc45703ed 0xddc20a445787a6 0x6140c383ec882b) (w 0x8d411882b8830b 0xe14261812a8a57 0x122a095c17306d2 0xcf22a2c1870306))) (q (q (w 0x9dc09545498672 0xe040b783e08b07 0x165e37a83e082df 0x10e22cdc29d04b5) (w 0x169e0048011001a 0xcf226dc5dd09b5 0xfb22dec36906da 0xe2c37745d187ae)) (q (w 0xe6426281348bcb 0x24006845a898b 0x96a2f4c6150022 0x17b619584a18942) (w 0x89a2f8c08f0679 0x18e22fac1e503fe 0xc342ba45f789ae 0xc341e786ba8bf7)))) (q (q (q (w 0x197617683268bff 0xaf2250c4a10645 0xc9a33fc3270cee 0x19b41f54687894a) (w 0x103a34fc3270d1b 0xe42cd440f85da 0x8f41bf833c8b37 0x9fc13e834686ff)) (q (w 0x1a9e0f683e08d4b 0xb3235ac3f70799 0xa7419546b78492 0xf3c33146c581c6) (w 0xf3c38b46cd871a 0x192c02c46d9871a 0xf3c34146ef89ea 0x13ec1f8468386ee))) (q (q (w 0x1c3e04885aa8e1b 0x15042db85a10e8e 0x194a388c5a901fe 0x6a433e47178cae) (w 0xfd42da83cf040a 0x12bc20b82c08cfb 0xfa61f484e90906 0x50614f814108f5)) (q (w 0xaac11f824908d9 0xf341a785a90b5e 0x10c28380d70cfa 0x16a2236c2d90066) (w 0x1bc03e85410e8a 0x16ac2af846d014e 0x7b424d80910112 0x1c442db82d90b42))))) (q (q (q (q (w 0x19f6170833288db 0x13ac16083bb07cd 0xcf4259812d0d1e 0xb641fc83cc87cf) (w 0x11b42d183650e37 0x1c8e1a7871a8e43 0x1d4c2a087450b55 0x29c2d4806f0122)) (q (w 0x16dc2bc85b305b2 0x168c39083fb0e22 0x1d0c387472b88da 0x1c6c1d5833705c2) (w 0x11b403785a307f6 0x1c44053872b0e42 0x69a1d5c2d90b52 0x191c31b47118492))) (q (q (w 0x1c412580008e43 0x19d437f82bf04ae 0x5431d848d0922 0x16bc11f849b0556) (w 0x15dc0f084550b42 0xc4c019809f0b4a 0x11b41d580890abe 0xe342da40018e1e)) (q (w 0x168c3918000802b 0x1272000c5a908da 0x92e19181e18e42 0xc9a1d5c6470d6d) (w 0x1ae427a41e183c2 0xbcc0fa8639079e 0x1ade14e832c88db 0x141c03e8043014d)))) (q (q (q (w 0x157c06780d90a82 0x126e064849b0112 0x16ac38482ab03c1 0x16dc24d82ed0122) (w 0x126e2d480010b5a 0x111a35cc72108fd 0x91c1a3470f840a 0xc34223438f871e)) (q (w 0x13941964723840a 0xa4053432d874e 0xaac176824a89cb 0x16ac2d487090e57) (w 0x16b414d85b705ae 0x11b2398c49b0002 0x8ac2d0854103fe 0x141c08381c10ea6))) (q (q (w 0x15e42d9872b053a 0x16a438485b707ee 0x1cc42da82d70b56 0x1cc600085ad0936) (w 0x1ae611f86b90571 0x1cde15f81cd0681 0x18dc1c686d50e19 0x19d432087368e1b)) (q (w 0x87a39cc48d0e6f 0x16ac2d4873b8492 0x168c2db849b05ae 0x600085ad0e62) (w 0x1b5a0cbc199032d 0x66639184fb094a 0x11e424e83bb0e41 0x1bc429144798656)))))) (q (q (q (q (q (w 0x8fc264449b8002 0x1b5e01780d08993 0x7e60fc81b70dc9 0x1a1a365c6cb064d) (w 0x18e42af84fb01aa 0x77a343c1ff0422 0x18e40c6838308aa 0x126c2d885770d3e)) (q (w 0x5dc193849d0cae 0x78c1e786bb0c9e 0xc9c24e86570c72 0x28a0efc3cf0d76) (w 0x40428384558072 0x1c8600085230452 0x108c39083f70029 0xc9c2a081e50952))) (q (q (w 0x4291869f0d0e 0x1aec0ef81f50396 0x16dc24d85a3079e 0x16a417685b6802b) (w 0x19c41a34015802a 0x107a0efc2cd0397 0x1a1e195849d0cae 0x6de08081b70459)) (q (w 0x107c278c4f10745 0xa6c1914721871a 0xf3c176868d0e47 0x16dc2da85a9071a) (w 0x1a3624d85a307ee 0x150434681f901e9 0x157c071850701be 0x4291801501aa)))) (q (q (q (w 0x126c2d185b30af2 0xd4c11f868a802b 0x2642af40e38672 0x5600a8709061a) (w 0x28626980a10cf5 0x100207ac3770cc5 0x1a5c0c041f98072 0x1cc05141818c8e)) (q (w 0x41428385410072 0x429180c9021a 0x962200c0150b5a 0xc4169449b88ce) (w 0xbdc0fa865a8063 0x1acc27b44d3879e 0xa7c1ae863904b6 0x1b6c28385b50072))) (q (q (w 0x150408281fb036e 0xfe42d4823f09a6 0x5a40ff80150b5a 0x168410785b30416) (w 0x6de2bc80010a46 0x16ba0fdc6af083d 0x19f20dbc5b7036e 0x13d421186cf0802)) (q (w 0x8fc1e6834f09fa 0x542d683f90b52 0x100433e82c289a7 0x13bc27484230906) (w 0x16b41fc85a900ee 0x429185a1002a 0xfb41c980a88803 0xddc02c84d30392))))) (q (q (q (q (w 0x5ac2d885a50aee 0x83c2d9820b02d2 0x8fc20083cf0af2 0x7fc2db85af0b52) (w 0x157c18985ab05aa 0x542d685a10422 0x1cca054c1b705fe 0x99c3ad82a1020a)) (q (w 0x2a42da808b04be 0x16ac16a82d30136 0xfe40db82ff0626 0x8442af80150b5a) (w 0x5ae34482be8153 0x5840c981fd0295 0x75401780d102ba 0x2a400a85ad07f2))) (q (q (w 0xaac3a082be802b 0x5437885a2805f 0x1322000c0010a46 0x1c5c271401585ee) (w 0x105c15f40a9879e 0x57611f82c28297 0x58619c8351067d 0xb9418082b103c1)) (q (w 0x6de1fc83328327 0x11c35441fd8216 0xac6176852a84cf 0x1ce03982ef0585) (w 0x1b220fec2d903f9 0x95a11bc2370462 0x7b402c43018dfe 0xcf432183a28803)))) (q (q (q (w 0x95437e84e6882f 0x8c411985ef06ba 0x134e06a83268993 0x1b82277c109014d) (w 0xd4426e41ef83de 0x141e0d4873c89bb 0xf32291c3630bf1 0x179a295c3f506c6)) (q (w 0x71c1e245418122 0x178c15885fc838f 0x8d411986bf08fe 0x148c2d242b18a82) (w 0xd3c2f7823709ce 0x29c0198256846f 0x8ce118823301fe 0x8d403c82f70581))) (q (q (w 0x1f411945238462 0x20c11785230a8e 0x12cc371868f011a 0x17f416c834f046e) (w 0x178c2dd82b10bd6 0x12bc1ae84e6845f 0x7b41e7805909d2 0x1c6c1fa85cf0bf2)) (q (w 0x17f42dd822f079a 0xac42f585ef05b2 0x1ec03e843e845f 0x8ce0d5868080f7) (w 0x4fc124813d04ad 0x9dc16e825c827b 0xbb41e7864e846f 0xd2c0c5812e84ef))))))) (q (q (q (q (q (q (w 0xf3c34f418b868e 0xd5c1c742b185da 0xe3e176840a8697 0x24006801108c9) (w 0x640a844e78a6e 0x7d432f4019803e 0x7cc1f14523879e 0x151e36a863a8a83)) (q (w 0xb3217cc2ab05f1 0x157e124813f0ce2 0x168e08a810f0e9d 0x44608a811105d1) (w 0xba61e7830707d5 0x15ea2d2c1d90af5 0xc4c2ad45ad83b6 0xf1424680890c76))) (q (q (w 0xaac08a8113079e 0xf6c1a143c58b0a 0x104c26a812d03a2 0xafc244847f090a) (w 0x15ec08a810f0226 0x1dc1558591047e 0x16141e2851f0af6 0xf6e2d18590878b)) (q (w 0xcda1e2c3c50b39 0x9c417d42898512 0x44634b811085f7 0x16942adc0910a3d) (w 0x16961e285890b47 0xedc06482910cf5 0xd0c0f28375045a 0x1214209812d03a2)))) (q (q (q (w 0x8fc03b815d0912 0x16442c6851f05da 0x161416a82d70b3a 0x44c0de8363079a) (w 0x16242bd8115021e 0x16942bf83f7078a 0x16242d6855a8227 0x44e0898577078a)) (q (w 0x4562c2834f07b5 0x166408a81110955 0x1632088c34f0226 0x43c1fc8115881e) (w 0x16442c281130b32 0xb5408a43db8b3a 0x16442ce83db079a 0x16641e28589021e))) (q (q (w 0x43e08885850226 0x162408785a30afd 0x11c053410f878a 0x44e145805a8223) (w 0x14a208ac71f083d 0xda411b422f845e 0xa2e1ae847a846f 0x502093c369024d)) (q (w 0xc1c23c414186ba 0xf6e183870c878b 0xb8e17182eb04b9 0xafa23cc3390d91) (w 0x27415c447b838e 0xd0228fc2ab047e 0x1a5c37f812d027a 0xaac373847f090a))))) (q (q (q (q (w 0xe2c1da45298672 0x92415982ca876b 0x15de12483468ab7 0x189c2d3457b8672) (w 0x86010812e8aff 0xcf22c2c2490595 0x16261df823d06f2 0x19d417a82750571)) (q (w 0x4423b42758c96 0x11de28a800d0012 0x49a144c2890665 0x49e1d183a702e6) (w 0x145615282a30011 0x16361958271064d 0x13020cac10f0329 0x43c20344c1821e))) (q (q (w 0x100e0878402880f 0x1a6a0eec10f03b9 0x43c2244591821e 0x110e08784428893) (w 0xe0a128c10f04a1 0x43c0ad4383821e 0x43e087868482b7 0xafa2ccc291076d)) (q (w 0x168e306859d80ae 0xe4422482e30651 0x61c1b581a1073e 0x114434785a28653) (w 0x81418686390c7e 0x43c11e833c873f 0x180416b852c847b 0x183417184d888a3)))) (q (q (q (w 0x8bc31c80db072a 0xdac0c3844903b2 0xc341f783d707e2 0xe7c0e8816d040a) (w 0x5b6102830d0d32 0x81418686390c19 0xb8c12182c089b3 0x18ac08f8449021e)) (q (w 0xdac31f8395072e 0xf5c1ea863907e2 0x19d41f781d9045e 0x5b426c822108be) (w 0x1a6406d839f03a2 0x125a0b6c205061a 0x30a121c2fb070e 0xbec03882c1815e))) (q (q (w 0xe1421484950166 0xcac2c6827f04ba 0x11741ff836b064e 0x2059c461094a) (w 0x9ec24f427f83ae 0x5c42c682970476 0x56c1c382e302e6 0x18aa0adc4250852)) (q (w 0xc9c15b85830686 0x10bc1ff8641093a 0xe540ad80af0186 0x1c403c818706d6) (w 0x18e418683f1045e 0xf541f783d70772 0x2be102830d01b6 0x164421984270581)))))) (q (q (q (q (q (w 0x2bc19481a10952 0xdac06d807900e2 0x8bc1f783d707aa 0xc3410283f1030e) (w 0x8bc05982210c1a 0x18e41f880db03b2 0xc341f783d707aa 0x5b40e6816d040a)) (q (w 0x2be0ec852e80e3 0x2ce308811d0b55 0xbb411f812b0679 0xd8c30540c3860a) (w 0xa6c31483390186 0xc9c195858d0526 0x129427a8641061a 0x764117822109f6))) (q (q (w 0x118c13f8363069e 0x36c102807109fa 0x14ec176852c8257 0x129419381d902b7) (w 0xc3406d807109f6 0x5c6041844482db 0xa4c1a983390185 0x190414d860d0c56)) (q (w 0x13d40ec8327045e 0x13ec252832b0b1a 0x13f42318221061a 0x30e06d820500e2) (w 0x9ee14e829b0a2d 0x55c034828f0059 0x143c1d8804901f6 0xdd41d0829d0c16)))) (q (q (q (w 0x63c17683e10a96 0xcac14880c3079e 0x8840ce827f064e 0x13d432584fb094a) (w 0x4ac0b680c1061a 0x81403884fd08c6 0x16c1d8402d81b6 0x110c215812e80d3)) (q (w 0x8fc39b84b880e3 0x11c2060c3390af6 0x187c0088009001a 0x3ee203825c8187) (w 0x6e0ab801b02a5 0x3ea095c7350679 0x6f42d940fb8476 0xbb4319412f8c5e))) (q (q (w 0x234041826e82db 0xb8e03680a68583 0x18242bf811d05f1 0xbee136826904c6) (w 0x155430487470c65 0x185417d85b304ce 0x88c16085c90122 0xbdc1bb83e68447)) (q (w 0xaac1ed42c183ea 0xb5c30480c30c2a 0x9b4134826305b2 0x7041d642fb83fe) (w 0xdc4134826306e6 0x89416c82fb0c5e 0xa7428f42258446 0x185401d857f02da))))) (q (q (q (q (w 0xb6416b86090186 0x7040de84770b66 0x9b413482630c5e 0xbec112834f0446) (w 0xf3c32942238446 0xc161c68682844b 0x1722194c1ff033a 0x6f42d9834383b6)) (q (w 0x88c27383290c5e 0x18cc131826904da 0xd441aa812e8447 0x15c2097c6270446) (w 0xdf408742238132 0xdf636b81d48653 0x43a097c12f02c6 0xcfc0ba81e305ba))) (q (q (w 0x1641a5818907be 0xce40a2837706fe 0xd5c1e785f306ce 0x1a5c32b83ed0afe) (w 0x133426586410c96 0xd5c14f869d074e 0xe34136826904c6 0x6ec23b819d079e)) (q (w 0x18cc131826d04d2 0x4be09781bd0c5e 0x189a0a2c03f0001 0x5dc19f426d847e) (w 0x7642e4417582ea 0xd4418243858bba 0xe1e0978384860b 0x75410cc0890431)))) (q (q (q (w 0xe1c29b816702c6 0x76429b4167825e 0xe7e0ff81d4870f 0xf7a1d6c23f08f1) (w 0x17221d8c3d105ce 0x88a1edc5dd04fe 0x5340684223840a 0xbdc2aa402b8056)) (q (w 0x9bc03e86330e86 0xf2405382e300de 0x4cc0b1802b0c2a 0x24406481670c12) (w 0x22424785708057 0x17740ce863303da 0x185401585c9025e 0x9b4361402b8122))) (q (q (w 0x18540b682ab0492 0xb6416b861f0c12 0x59c0a7802b079a 0x172409785dd070e) (w 0xae09785dd04fe 0x1722068c35b0a51 0x1c1c115402b8056 0xbec0b682ab0492)) (q (w 0xb5c30f86090c2a 0xac1d7862f0e36 0x4be1e6837106e6 0x5b40a6c29b0d99) (w 0x59e124802e82c7 0x187c16a8615047e 0xddc03b835102c6 0x18cc2e486270c12))))))))) (q (q (q (q (q (q (q (q (w 0xebc317812f0a6e 0xf341b883730056 0x5b41558718825f 0xb6416b861f0c2a) (w 0x7640f683770a6e 0x18cc2e486270c12 0xebc317812f0bba 0xf341b883730056)) (q (w 0xd5c07a8626825f 0x18bc1c683cf0536 0x187c30482ed07ee 0x3d6097863307f2) (w 0x7b401680890ae1 0x18cc07a85dd0b92 0x894094839e82c7 0x1642718657028e))) (q (q (w 0x17742e481ed079e 0x187c1fa862f01ea 0x189c097863302c6 0x62c0ee843a825f) (w 0x14dc07a838482c7 0xddc0a640f5825e 0x53612484dc825f 0x13dc35684b70e7d)) (q (w 0x1a1a0c5c30705d2 0xf8a0eec30d01aa 0x17240b683ad011e 0x189c2d9834f0c12) (w 0xaa4083822d03ca 0x9a41b883730766 0xf3c1fb802b04c6 0x3d41b181450c3e)))) (q (q (q (w 0x14da015c62f0c66 0xd8c2d9802b0686 0x302015c0f50c5e 0xfb2047c38d0556) (w 0x3061c683cf0dde 0x43a083c23f005d 0x6240b7829903c6 0xe8c02c83df05ba)) (q (w 0xd2c20f8225074a 0x195c26684eb0916 0x12ac320812d0d2e 0xf3c304823f067a) (w 0xce43198377071a 0xd3c2f983670c4e 0x194a015c02b01ea 0x13e402c83a5043a))) (q (q (w 0x1a5c25e864b0996 0xf3c1c683770972 0xcf412983a282db 0x13d427c864109a2) (w 0x15ec30a8223044a 0x18cc1bb816d09ba 0x189c3178339071a 0x3d41a785b306c6)) (q (w 0xf6a07ac02b0bba 0xae07a81370056 0x3d61ef86eb0dcd 0x15da0b7c6b1083d) (w 0x5bc27b83bf096e 0x876124838d083e 0x88e185839507d5 0xf82131c2510985))))) (q (q (q (q (w 0xe8a134c3d303d2 0x16420b9c3a702e6 0x8aa100c2030402 0xaac13a42038422) (w 0x9be15383b284db 0xd2213fc3b90691 0x19ca154c189031a 0xf4c1f042e3847e)) (q (w 0xd0e1d1862c85f7 0xd9e07581050ad5 0xbea09cc1390915 0xa141d141e783ce) (w 0xf5c26f427d84fa 0xf5c0f183ee850b 0xbd417386f686e3 0xe1608c81d486e7))) (q (q (w 0x8320b4c02b02d1 0xac372420d8056 0xe56015872c870f 0x2aa1d1c02b0ea5) (w 0xac3ac40ab8056 0x260158008874f 0x320e2c02b0389 0xac008400d8056)) (q (w 0xeb601586da8023 0x1452119c02b0465 0x42c2a7402b8056 0x2423a43d381fa) (w 0x7de12881f687af 0x80a128c0110889 0x4a424543db837a 0xfae334858487cf)))) (q (q (q (w 0x46008800d07ad 0x8b4114820b0465 0x2400682508467 0x14c403b85c28013) (w 0x94619c8340801b 0xd0629c80770b95 0x1ba428d80790a49 0xffe03b853287af)) (q (w 0x12405344258b8a 0x10a61bb8344884f 0x6b60d681b502d1 0x85e10b821502d1) (w 0x96a217c6c7057d 0x1b9c2b6425b8522 0xcee19d84d48877 0x5a2221c2a50011))) (q (q (w 0xc4c03041698416 0x8360d9820c88bf 0x3ea0b4c20f02d1 0xe4c1f640fb8482) (w 0x118e1fd83ac88c3 0x11e610883fb0d41 0x15aa24ac3fb0bc1 0xe4c1d244978112)) (q (w 0x199c24a83da8953 0xf6e19086350aea 0xe5224ac27104a9 0x8cc1d184c38356) (w 0x1d5226cc0fd09ab 0x137e25d82f703ea 0x13a42e284830dcd 0x2ec17081e50d46)))))) (q (q (q (q (q (w 0x85c0638055017a 0x25c049847503aa 0x1614338813e80ab 0x15405dc1290b8a) (w 0x156076857d0556 0x84c05ec6710b09 0x2340b840c78492 0x33402a856081db)) (q (w 0x4fe2e6806f0556 0x4fc2e1873b0b99 0x17342298060827f 0x4fe09f83d70a86) (w 0x84411584c30465 0x170c2b0836707f2 0x13520b8c3070626 0x7da10bc10507f2))) (q (q (w 0xf7c0f1818d02ee 0xbb431c867907c6 0x13ec2e68177879e 0x85c2e1854709da) (w 0x78e2dc80b102e2 0xb640858111094d 0x784067856083ef 0x7dc2e182ef0112)) (q (w 0x78c2a183d708be 0x1bc2be82ab0b72 0x7c41f9413f827e 0xe40a041e3879e) (w 0x1c7c1a64141847e 0xafa0f8c38d044a 0x11f406341f7847e 0xc1c17684ce818f)))) (q (q (q (w 0x158402a85c306cf 0x11f41f84055819a 0x1734155805487e7 0x6b40634055827e) (w 0x22410a807f0032 0x7542e280cd0ac2 0xaac036857d0b9a 0x6615580bb00aa)) (q (w 0x137202ac2c70095 0x78c2e6406d8902 0x4fc00c85430556 0x195c27681768033) (w 0xbb415e847f0d1e 0x85c0b885c30b9a 0x16e42be82ab0162 0x89c2f283ae80ff))) (q (q (w 0x172c0f281bd06c6 0xdd4376837707c6 0x1a3c379865709da 0xbdc32483cf08fe) (w 0xaac2dc85cd0b8a 0x4fc00c807f0a86 0x1fe33080588033 0x1b9a05dc0e70d6d)) (q (w 0xf32063c2ab07d6 0x1bd438940e787ea 0x10e4040856c827f 0xafa040c56d010e) (w 0xe7412a406d80da 0x5c61c6818a810f 0xca20bbc1850951 0x1a2415c418b86f6))))) (q (q (q (q (w 0x85616c852a835b 0x6b2113c10509a9 0x19d423d41ad847e 0xaac2c282f9091a) (w 0x64163c339047e 0x15ca194c3cf05f3 0xe761558089019a 0xadc38e80890875)) (q (w 0x195c15581cd0852 0x13a4257848309c6 0xaac0fb81ed00b2 0x7b402c84e90906) (w 0xade1e7839d0032 0xfd41cec1d90a71 0xcec15f43eb8032 0x120c0a481cd0386))) (q (q (w 0xf3c02c84e309d2 0x52600c81ed0556 0x70e1fa82b707d6 0xcee07f826701d9) (w 0xfae16c80790ab2 0x77a047c08f0031 0x14ea214c311049e 0x23c31a443b83b2)) (q (w 0x10e2047c1c307ea 0x3fc13384e50106 0x1e4212855105b2 0x99c04041c380de) (w 0x154416c80cd01fe 0x14ca040c2ab03c6 0x640e1808103b2 0x78e0ec8018819b)))) (q (q (q (w 0x23e04780cd0c55 0xc1c35186d30c75 0xf3c16340cd85da 0x7b406684258c36) (w 0x114e04780cd8032 0xaac11f87390c6d 0x117e183862b0672 0x6223dc2ab0d71)) (q (w 0x114c047862308be 0xa6c124842e811f 0x18ea217c2ab047e 0x8720fdc31303f6) (w 0xf3c0fd44538626 0x9240c0849a83f7 0xe440874481871a 0xf3c16385d88723))) (q (q (w 0x126e1fc808f0032 0x12a617a82e7021d 0x199424d84250031 0x98c09a4425811e) (w 0x8fc0f4818d04c7 0xf7c2a082e90c72 0x9b427d82b907c6 0x123436a86750c96)) (q (w 0xf3c17682ab0c76 0xff41cd8019060e 0x109404785e10642 0x145c0dd804e811f) (w 0x36414880470aae 0x15cc22780790192 0x20c26781e10e56 0xbb41558089011a))))))) (q (q (q (q (q (q (w 0xfdc00c8539060e 0x13e212808f02e2 0x92431b83b90395 0xe3418380d9843a) (w 0x7861fb86350397 0x782136c2ab0395 0x23c21282ab009e 0x78603b8366809f)) (q (w 0x13c0f0826d0c69 0x109400c808f07ee 0x31c1ec833c809f 0x190419c823f058e) (w 0x23e1558585091a 0x14ca078c0f10405 0xbe42ec426d8652 0xb64136801903b2))) (q (q (w 0x10ea136c3cf0a56 0x9b42f08019042a 0xadc0a4853884db 0x14cc0e180808293) (w 0x149a040c0190292 0x114a0a4c0810112 0x2042b185df079e 0x1b2040c26d0292)) (q (w 0x92402b82ab07d6 0x20431a853b0c56 0x78c036c26d0032 0x52619c816a8103) (w 0x177c2ec86dd06ee 0x1dc13682ab0102 0x15ea040c01900da 0x21c0b541e3871a)))) (q (q (q (w 0x1bfc19c82490af6 0xafc23f84850d2e 0x21e155862b00ae 0x2040b5c1d90bc1) (w 0x1762036c01900da 0x1b400c80cd011e 0x1b422f86228103 0x1662036c0810032)) (q (w 0x4640a9408186ea 0xa8402d408f822e 0x16e1d783b7032e 0x33630d82150a65) (w 0x19d425d84d90aa1 0x15b41848637091a 0x23c155853301e2 0x6406681bd06c6))) (q (q (w 0x23e194806d009e 0x70c10b87450aa1 0x1b4194861b0b26 0x5c431440cd8032) (w 0x23e066808f0652 0x6404781e10199 0x18ac05e81e2811f 0x2f615582150c6a)) (q (w 0x92438584d90ab1 0x14ec05e86230b3e 0x23c036804f0032 0x21c09d83da817b) (w 0x1dc23f86470436 0x23c03682ab0b3a 0x1b600c80bd00ee 0xd8c31a842f0c55))))) (q (q (q (q (w 0x188c16282db079a 0x2f404f807700da 0x13e047804f0032 0x14c2036c1e5017d) (w 0x2242b9408783b2 0x2f616c8334811f 0x8a205fc38d01b1 0x33607c822d041a)) (q (w 0x10c206cc03f0a61 0xc4c24b40f1853a 0x4ee0ed8000822f 0x177a07dc23101f5) (w 0x4dc09d417186ae 0x4ee1ab81ca826f 0xe420e1c74902c1 0xd742c441cb8726))) (q (q (w 0x78e11a84c083c3 0x118a0b6c35102d9 0x36c1e2420d820a 0x62e1b4818a8463) (w 0xb020e5c36b0395 0xd5c10e423580f2 0x2fe1ab80be843b 0x4f20e1c3510385)) (q (w 0xd4c2bd413d86a6 0x34611f80d084db 0xa862e383530031 0x3ca15bc1010745) (w 0x6e0a9801b02f6 0x5ee0ea81290abd 0x2fe10e83bb017d 0xc1c05f421d8bbe)))) (q (q (q (w 0xb06064822a857f 0xb1e1b4836b0685 0x58a159c2b30591 0x6020b1c2490ab6) (w 0x872164c38d0492 0x1a5c0b1421d860e 0xafc29c41638c8e 0x52611f814885d3)) (q (w 0xbe62e386a70bb5 0x572194c23f0b79 0x13a424185c700ee 0xd0e1b7836907be) (w 0x16c41ae852b0c59 0x1acc257844d0652 0x4140db4367847e 0xdae0f685c6836f))) (q (q (w 0xdac282836709d1 0xbdc2a981b70bb6 0xb54122834305c2 0x189416a82d30c62) (w 0x184c04885350c0e 0xd0e11f8234836f 0x154c303834f0c4a 0x176c1fc8217079a)) (q (w 0x18b41b6859503b2 0x18c42e381450a56 0x2440db82d10a6a 0x9dc31841b78c26) (w 0x15bc06a830d0c0e 0x6dc30e83690132 0x6de30980910a6a 0x1bdc05180750805)))))) (q (q (q (q (q (w 0xcac140802300be 0x143c06286450566 0x1ab425286510326 0x35405584230866) (w 0x152c27e84f709f6 0x82c23683ef0ace 0x181c0ff820f0422 0xf3c18385870bc6)) (q (w 0x17e0fa86ba8047 0x10fa026c2790099 0x10602380410106 0x584136811f0395) (w 0x12342488641097a 0xbec1dd83d10596 0xdfc124837707c2 0x143203ac4e30956))) (q (q (w 0x22a051c04b0cb2 0x8540a240ab8062 0x1b040a585c4818b 0x64e320854882c3) (w 0xcfa105c23f0a91 0x13dc32084b70272 0x11bc1c686d909ea 0xb3209cc3770672)) (q (w 0xb2107c4f70d5a 0xfdc1d6427983d6 0xace0f6802c8503 0xa4c14b82430cd5) (w 0x12c11883d50c7e 0x1b5427d80db040a 0x180c1248309059a 0x159c30385e305b2)))) (q (q (q (w 0x12e04886010112 0x143c06b81a3091d 0x99c05385a90086 0x2242b380910c02) (w 0x152c03d8083087e 0x12c30681ed011a 0xb4301404b8b7e 0x18340f6804b01fe)) (q (w 0x2242b385bf0a96 0xb406286028097 0x159c2df804b03d6 0x3f4140402d8112) (w 0x3140c786028097 0x18042df8313079e 0x152c04485670122 0x161c01685d30096))) (q (q (w 0xafc301402d8c1a 0xb415f860a80f7 0x18a06bc0910c02 0xfe438d822b029e) (w 0x74c06b86030d26 0x4940a840638ba6 0x4e40ce85a90082 0x5a41bb83130db2)) (q (w 0x18341a781d50c0a 0xb430585870e36 0x23421f80890ace 0x174c04886010106) (w 0xb4305807b00c6 0x28a020c0910c02 0x159c020860d03da 0x182c04880890c02))))) (q (q (q (q (w 0x1d2016c5bf005a 0x8a2031c3530672 0x14b203ac105072a 0x5ea03dc02d03b2) (w 0x1ec2e983f70046 0xafc305860d0b7e 0xc1c016852d0c0a 0x8c01f86028047)) (q (w 0xa341b1815480f7 0xce42af81df0252 0x174a051c24906a6 0x4960de80d783b2) (w 0xfe40a6816d0ba5 0x3320a7c3f50c16 0x5b403185d303ca 0x182c146814d0302))) (q (q (w 0x9241a985870bc6 0x35c07c847880c7 0x14b4306814f00c6 0x80a031c603005a) (w 0x7642e983f90376 0x120414f850f01ee 0xb140318004819b 0xd8c0ab4005805a)) (q (w 0x77c079828d036a 0xa42b383130146 0x1421f8133012e 0x181419c83530492) (w 0x16fc03d85a90046 0x159c1a980cc800b 0xa6016852d0626 0xa401b8035080d)))) (q (q (q (w 0x156c2c281e104ba 0x12fc18784ab0daa 0x5340ef84290302 0x181c2f1860b051a) (w 0xd4c19c802d0a5a 0x6c1d740298492 0xd8c094838b024a 0xa42af81df07ea)) (q (w 0x92404985670626 0xb429686050672 0x1ec2d480230c06 0x18141a980050b7e) (w 0x6e16a852a800b 0xe12011c3630d29 0x14840b2815f0432 0x18e13984948053))) (q (q (w 0x95203dc473062d 0x43a049c6a5048e 0xa1c04540978506 0x1c31c80ec8147) (w 0x1b5427d838503fe 0x2442c58249059a 0xd5409c40cd8a42 0x159418980cc81af)) (q (w 0x1c048858b0112 0x336290800f0016 0xc34076c0990ab9 0x3c003830708b6) (w 0x195c22340f38016 0x3cc07cc32b093a 0x86c01480e50536 0x116c10280ec8053)))))))) (q (q (q (q (q (q (q (w 0x2c0078007057e 0x35407c40298052 0x7fc14d809108ca 0xe141088565061a) (w 0x2c00380290b02 0x2fc2c540ed801e 0x8442b2830d01da 0x2c003800f070a)) (q (w 0x18f2014c0290b02 0x163a076c23b06f6 0x522079c029007e 0x1654155801900ee) (w 0xccc17f846e824b 0x1a3c08282c305c2 0x12ac259853f0cae 0x1dc19c820b046a))) (q (q (w 0x49422d82d508ea 0x8fc2cf837706ba 0xa42c783f90b0e 0x334007800b000e) (w 0x3c21c80f30af2 0xe92014c00b000e 0xd441c683cf00fe 0x12bc105407f86ee)) (q (w 0x7fc2e840f389d2 0x138c1c280710cae 0x1640c181a1004a 0xf3c0a3807f0426) (w 0xd442ca816d071a 0xa422081d703da 0x11d40058007001e 0x2c003800f0b3e)))) (q (q (q (w 0xb5416940298b26 0x4ce0148239024b 0x1594069809109cd 0x9941358133063a) (w 0x139a069c02904c2 0x30c07280db010a 0x984132826b01a6 0xf8a042c2c50052)) (q (w 0xc340cc40d385ce 0xcf2042c565010a 0x100423a413384a6 0x1c3c27a864b0872) (w 0x49417f8445079e 0x9ac2b280850186 0xa413082650472 0xbd407640858132))) (q (q (w 0xbb41a8812e81db 0x111421f8439025f 0x75425b83e6828f 0x10e4237835109ee) (w 0x8e409282ff088a 0x51c061838d03fe 0xa4135826104ca 0x5260ed8464828f)) (q (w 0xc3406a829b01f1 0x24404c84650aca 0x19d400a40f9828e 0x111c10b84f50026) (w 0x10e4232803f086e 0x111417f843f0122 0x8e407c80c3024a 0x9ac132808509b6))))) (q (q (q (q (w 0x4e0a3802904c2 0x4c2f48435009d 0xa4135826104ca 0x994061814506ae) (w 0x56014826b04c2 0x4c2f482ab0275 0xa4135826104ca 0x73c2cb4015802a)) (q (w 0x190432581f7068a 0x10fa014c23f0cea 0xe342bb4015802a 0x30e18d8030810b) (w 0x6b2018c3190061 0x116a07cc3bb0772 0xf92041c083011a 0xf0c1c4408d8c96))) (q (q (w 0x4ee20681d1077a 0x19d432082e30571 0xdc01a8162828f 0x5460d78394829f) (w 0x1fe03f843d0609 0x7940ff80a907c1 0x1fc0ce822d0456 0x133203fc3cf06ee)) (q (w 0xa8c008408d811a 0x7c2774157854a 0x6740d481590a12 0x66c02e401f808e) (w 0x6941cf868282bf 0x16e40b6848b0252 0xfd42e583510e36 0x58e2e282d9079a)))) (q (q (q (w 0x7c0aa811b0385 0x4a40b185a1008e 0xddc1a8816d0916 0xf341fa85cb08fa) (w 0x1c6c2dc85c505b2 0x74035401f8b9a 0x10c153801d814e 0x16840d185090212)) (q (w 0x4a60ce82d9042a 0x124c1f280f30b7d 0x1684284810904ce 0x172c1bb81a50352) (w 0x7c1a782d90252 0xfa2079c5c50b9a 0x1f42df84930d82 0x1422094c5c500de))) (q (q (w 0xb6405380430832 0x17141bb812901e6 0x7c1a785cd05c2 0x124c046828a8087) (w 0x10c08480ff0a12 0xb842e685c506ee 0x23606285ca8087 0x3e407a40438086)) (q (w 0x1a4403f85c481e7 0x10c2dc83f90642 0x10e06285cb0b9a 0x16e40b6814d0cdd) (w 0x17342e2804303fa 0x1424084801c8087 0x1b64148829f033a 0xf3c02182ff0e42)))))) (q (q (q (q (q (w 0xddc01f85a1008e 0x7c1a785c505b2 0x76253808d0b9a 0x170200fc0990ac1) (w 0x28c19a40438132 0xb5418d80c3024a 0x28e00d8144811b 0x150c14f82f70d99)) (q (w 0x1fc08681050a12 0xd3c05185cb06ee 0x16fc2e685c507f2 0x30e1fc82d5079a) (w 0x5142e282a10b7d 0x30e06185c1018b 0x84a07ac24d04ad 0x13a434b84af0266))) (q (q (w 0xfb207fc33909c6 0x7940ff840b09ea 0x4a61e7822d0456 0x4b41db83750415) (w 0x37c05084850522 0x170416b852500e6 0x16fc1a9823f0032 0xd8c1e685c70b8a)) (q (w 0x30c2e185cd05e6 0xac2039c3f7037a 0x149406a80a1076a 0xd4c23d85c105ae) (w 0xbb411f830d079a 0x15842e285bf0b9a 0x6f40398543070e 0x170c2be83f706c6)))) (q (q (q (w 0xc1c02140738186 0x170c021c30d0ac2 0xbb42df40a18186 0x13ec25283230267) (w 0xa6c2e683cf083e 0x170c03985cb0142 0x50c1ac40738186 0xd84176840f01f2)) (q (w 0x135a050c3770536 0xc3409483f10192 0x8440b485610372 0xdf4176857d03fe) (w 0x16fc11f80a10b96 0x170c2e681970b8a 0x3e61c585a10186 0xdd428481c10765))) (q (q (w 0x128413b8291053a 0x16fc176830d01aa 0x244292803d003e 0x171436080a10b96) (w 0x16fc06185c301f2 0x7e2d0835b0b9a 0x17142df82ed08f5 0x7c2e083070b9a)) (q (w 0x171200fc0c30b86 0x172c1b085cd0272 0x10c00f83f70b42 0x7e03980c30b86) (w 0x19fa021c307099d 0xe52039c64f0776 0x17c2050c3a70362 0x1b9c38980c3877e))))) (q (q (q (q (w 0x1714360837706ba 0xe8c0a881c481f3 0x4e6147815e8253 0xd601b80350805) (w 0x50e18582930645 0x5460e083fb04dd 0xddc0aac1930999 0x134a0afc3530516)) (q (w 0xc6c0084163861a 0xbcc02f41658632 0x5541d2405f879e 0x5820aac38d06a2) (w 0x190433a85c506ee 0x8fc1bb814a82c3 0x18020a5c6410cea 0xc1c1074005800a))) (q (q (w 0x54227416d8492 0x18e40c68678802b 0x1360bc804c82f7 0x212041c0910105) (w 0x8fc0a3408586ae 0x3fe1a980fe828f 0x1720a7c03d029d 0x17603580650322)) (q (w 0x19629d80770b99 0xbf20bcc36905f1 0x6341a6418184be 0x43411941898312) (w 0x7640f285190bc2 0x104c37181d103f2 0x38c25a84b30786 0x38e03b859f04a2)))) (q (q (q (w 0x63601c870103f1 0x63428c810d02d5 0x110a0b5c0770192 0xccc14483370632) (w 0xb0c15582e10c32 0xd407a418f83ee 0xabc04986f703c6 0x14402e4035855a)) (q (w 0x264392802b0012 0x161430c808d0116 0x4b41058379006a 0x121432386970dfe) (w 0x18c4022818f08fe 0xce41e383cb0bfa 0x18d40b580770c56 0x18341a7805706c6))) (q (q (w 0x1562001c0030b9a 0x38406e85e1044e 0x167c0018519031a 0x18d402b83c7069e) (w 0x18342e6807706c6 0x26c04a80128007 0xc30c83630c6a 0x38c090807702ce)) (q (w 0xf1c02b83630c6a 0x1734315860d069e 0x26048853a8007 0x13c30c40038006) (w 0x1834318834f0006 0x156416c833a8007 0x18342e6807900ca 0x2ac16940138b6e))))))) (q (q (q (q (q (w 0xd60b386188057 0x116306805705aa 0x15c04880350c19 0xd6009860d0a76) (w 0x1141e681d90cc9 0xd400185cd0642 0x7da001c0130b6e 0x424213401380ee)) (q (w 0xb7c0c0831e806b 0x11616c80bd066e 0x1c9a001c03f0005 0x18aa028c6750c82) (w 0xafc31a405d86a6 0x2560018623011b 0x12c2ac82ef01a1 0x16dc00186230b3e))) (q (q (w 0x2562f080950c56 0x25404dc1db0a75 0x173204ac5cd0b6e 0x2562db809503ae) (w 0x254318805d009d 0xab415780fa809f 0x5ea02ec2c3057a 0x22c3924095860e)) (q (w 0x28c2e040118022 0xc4008408b818a 0x460ab82a50546 0xf3c07c86eb0829) (w 0x4419840318b8a 0x12a2008c31d01ee 0x79c2308639062a 0x119c325865703de)))) (q (q (q (w 0x1c9412286fb08d2 0x16ec2e3829102ae 0x15841028377079e 0x142401882e10022) (w 0x7429285c50282 0xb5404585cb0b7e 0x16e42e680c50b82 0x1bc03640a3803e)) (q (w 0xd74325816100b2 0x13d41f9406d8b8a 0xbfc0b2805300da 0x158410280a30662) (w 0xbdc2a180110206 0x504284803105c2 0x149400f85b90b8a 0x22c2e582d5003a))) (q (q (w 0x17042df85cd079e 0xc343654011818a 0x4cc2e6401d81b6 0x72018c0110b86) (w 0x2642b0801d840a 0x16e400885c3079e 0xc62e68031003e 0x1972029c6c10b7d)) (q (w 0xaac18382b90cee 0x3942e685bf05da 0x442e1801f0b72 0x14e02980310b82) (w 0xf3c0b6871d00c1 0x170400f85b90b9a 0x149400885c30062 0x4d41d8401180a6))))) (q (q (q (q (w 0x7e22484c704ba 0x1832018c0890ad1 0x2841c3405385de 0x1864027860c80c3) (w 0x22e156819480db 0x152a050c269021d 0x822051c2ed05e6 0x14b2055c38308b2)) (q (w 0xc31140bd805a 0xddc1ae80f2818b 0x36e09b852681a3 0xddc320864b027d) (w 0x28638a80a081bb 0x386297871b0c1d 0x3740a582b50051 0x8f2014c35d06ee))) (q (q (w 0x51c23440dd82ea 0xf3c00e40e381e2 0x105406180d0803b 0x9f412a40c386ee) (w 0x3462668469052a 0x3962eb82d50ba9 0x30e11f835d0185 0x18607583f700c1)) (q (w 0x3ae23786590a15 0xe941d482710395 0xfe4085807e81e3 0x3d61b283cc81e7) (w 0x1a7a07bc6d108dd 0xa6c37c40f98776 0xd8c079861681f7 0x3840a286110c32)))) (q (q (q (w 0x11aa070c60f013e 0xaac20d40f383ea 0xc8407085d48207 0x57c11f860081c3) (w 0x180201ac0350a22 0xd403e854d0686 0x4430c86110672 0x51410a861706ae)) (q (w 0xd0a01ac0e105b2 0x20a070c3570672 0xacc0184035806a 0x18642ea80350c1e) (w 0x42e08d813a8213 0x942084c1090021 0x46c05a8121825a 0x185c011823f06a6))) (q (q (w 0x442011c10901c2 0x153407e84d90792 0x184404180470046 0x442c586010c32) (w 0x8c2a640478212 0x184404180a500fa 0x11c00886010c32 0x183c17686008047)) (w 0x47806a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1376296),(1,1843324),(2,1753172),(4,14429421592),(6,1008889885857849365),(8,52),(9,12544240880419607060505),(10,131951194325124),(12,6235476935654773530676),(13,132506252402857),(14,563003285909807135),(15,4237311747515620990144027865602393030737117228),(16,1324083581899038729),(17,117659086823510),(20,126035128889805807785902133),(21,122060287959246),(22,1253460),(23,391859901523591188),(24,117658012532766),(26,123709420675158),(31,1843241),(32,10268344384),(33,436899747228983316),(34,633893310087611323881144680601),(35,963854441286180950),(37,1085473623941292185),(38,1207024624592855044),(39,8322211925),(40,15385052987366054330388),(41,68176231243805),(42,4612077876679644028959),(43,8322195525),(44,14020088513050473963580),(45,9445818463007429894320),(46,102762605791365006471888902),(47,4612122919271846379549),(48,1085473623941308573),(49,1477237858623922246),(50,83571205906453),(52,72846488539933675269521582),(54,1753212),(56,32038674249289998237229062),(57,309517654397566402960363356180),(58,77379554359468629844836509),(61,2150173131189928875084353894891550),(63,9445602248436692688997),(64,9445818460804647592017),(66,196820165476439),(67,1008889885857685557),(69,33550827814639045165137964),(70,131949717626967),(71,131951663906846),(73,13209345994634998440004),(74,1720443783642538031),(75,2150170653798176453410861072367660),(77,83571205644329),(78,1535784652907249672),(80,4237311749177297981555786200275051154778791982),(81,85770296369245),(84,209465354625086),(85,32038895686787773401235486),(87,963853888912891957),(89,963862685005815845),(93,1585320401322909713),(94,688152),(95,7584071767),(96,563012082606784572),(97,563012082607030357),(98,1015904),(99,55531511930965),(102,1335320),(104,15348200035464847679556),(105,14020088513048997437500),(107,563012082607046697),(108,83569326497816),(109,864774695634247721),(110,3969679664935341329451999059053977205815590958),(113,2109620691987555080313718274555921),(114,977386678698819648),(115,132506722246872),(117,563012082607046716),(118,14021056788619625930829),(120,61146779985817826780784908513260732460),(121,14020088513048594522141),(122,140753596252328),(123,4612194978517903704144),(124,4058720597063177494560),(125,13023910279977951084612),(127,1715931938416271441),(129,4612077878328240283677),(131,454911396825055252),(133,49872802159499779833765908),(135,262470492037476332793191841836),(137,16040730798),(138,197370525392990),(139,1008890435613745239),(144,1914087023015657508),(145,10773348923201055662084),(146,123709958054086),(147,500916249433740747871160036878566971506754),(148,9445602249538553487505),(149,32644834507279762436161544),(150,3481957),(151,563012082607071317),(155,3557105689),(156,131402243891334),(157,37782326446705681499455508),(158,108210962374533060286029861),(161,193520556802127),(162,1843368),(163,15385052987366524493860),(164,5608467797629437648937),(166,196820165501015),(167,124825428239378390542655497),(168,8892402629996791210129),(170,508966138299318320),(173,83569394032664),(174,1531279404817883156),(177,1585320401322631193),(179,47834460618772),(180,106115691282594),(183,4501514512425909108806),(184,131954281095232),(185,13577312605488242360365),(187,115465993126336620609208367),(188,1711473419906662507),(194,210014908588079),(196,1612345845901418543),(197,309519165997544756919495245870),(202,4095582550115855319084),(211,508945244021202952),(219,876630),(226,9445602263832338890897),(227,126035018141776923609833493),(238,4501514514074706370585),(241,32039670540121858879045636),(248,4612194982364583542822),(253,563012081667448863),(256,1819512527936544812),(261,1603340847951945813),(262,1085491218207752349),(265,1612349146718314566),(270,1080969470195458112),(271,4612122915425703477313),(273,210014908981327),(274,210015110438974),(279,548888),(283,15053034108739421585474),(293,3579091739247999860816),(296,1603338648727093284),(301,1477295583722504200),(304,923326993851793540),(305,277331515939669825596911108140),(306,932334193106534532),(308,1711436585125765173),(309,986377388634980484),(310,196819964174423),(314,15385147574503101579341),(316,436884901539864605),(317,131951059804241),(319,1612356293946572838),(322,210013029621791),(340,1612345847780466735),(345,563003284097769503),(347,9445602257235269099665),(349,28413151353713249686683668),(351,7584096343),(352,1153027620231053345),(355,1657456611449176144),(356,227056735289431),(359,131955757547591),(372,1080947479962902552),(384,1914087020935282696),(404,1603340298196131925),(406,279807698175895011507852148768),(416,1080947480969519125),(421,196820165476431),(440,210013029638203),(441,119688268305299409180672066),(447,13134644787616005505101),(455,15385147560759206117436),(460,14942340130748496445506),(462,1080947480969355317),(465,9445602257235269124253),(469,27716730967),(470,9445818439363231744157),(489,869283249036984348),(491,85772108210197),(498,1711436585126035516),(500,2535568626940742411793932019531796),(511,684602124646391829),(514,3547421),(516,9924825742699498405954),(520,3579082729299831734292),(522,1711436585461653596),(523,279807698323500494243930701892),(526,1873515038850056200),(528,3252517),(529,3547417),(533,3252519),(534,3350817),(540,80273342496868),(543,80273342496852),(544,864771401797632064),(546,80273342496892),(552,119302783664152),(554,1261025489527668753),(555,1711436584052031547),(557,963850593599782998),(562,684627416702812184),(567,210015110439006),(568,1008886589873487968),(571,981897982155816976),(573,454915245585653845),(577,3449173),(579,117658348167263),(581,1612349146718314534),(588,1855540226450571332),(594,3514721),(598,1080943081043664937),(599,3449189),(600,4612077878328240087065),(603,3449191),(606,3481959),(610,2271899778577775274351287710793772),(612,7583957059),(616,3481969),(620,9445602253386978402457),(622,196820165500998),(623,37783433354946641343717405),(624,118210385412126),(632,14130714927699797540944),(633,12987070831176964505632),(643,13577312605488242237457),(657,1711436584387518493),(672,14020088513049064284205),(674,1612345847981678639),(690,711649014467035166),(706,22951944274),(717,12101532540045589946385),(758,31435650401713008196976648),(762,1153027619290603581),(763,4612122919274463871008),(765,86869740888159),(767,4612122918172804513823),(800,3416421),(803,3383639),(805,3416445),(806,3121505),(810,1531274456680013844),(811,3383679),(822,3137889),(826,3416405),(828,210015110414430),(829,29319845709414273399390228),(831,29319919527918515347783700),(839,3514709),(843,3383655),(849,208915598639164),(851,14020088513050138124341),(853,1540284404713799750),(858,132506722173121),(862,37783433305410893599178784),(866,1585320401456799761),(869,4501442454832206561312),(870,4612194984565888745552),(874,3514711),(878,105558821085248),(879,1585329197751697440),(891,14610298737421724516418),(895,3481929),(896,1481701871268823048),(897,1607853794636169276),(898,1540284404713824326),(904,508954589870039048),(905,14020088513050473963612),(906,14020088513050473570349),(909,127558449897625),(913,1585329197751713884),(916,4612068869479717904409),(919,12544650707985697865748),(931,562997787881807901),(935,13134550210374361849892)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2550303,get4 s2550303 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2550303 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x183c023801d0061 0x4ea018c619006a 0x1e417781f50166 0x183c00886010c32) (w 0x185a023c023006a 0xc42ea858b0096 0x35a018c0470a9a 0x183c3088089090e)) (q (w 0x8c01885ab006a 0x78c00940238c32 0xc618682848027 0x962012c02500e1) (w 0x60c13f40218042 0xca43124035830a 0x1c608a84dc808f 0x8fc1a981210909))) (q (q (w 0xbdc20a407982ba 0x41427a851b0c96 0xaea03ec07f044a 0x6c29783130492) (w 0xbdc11f83d7028a 0x1f429c820d0a36 0x14cc296852107f2 0xf3c05487128037)) (q (w 0x33c1d6851a80fb 0x14841fb86cb0192 0xbb403e8539061a 0x14b4299801b0a62) (w 0x84428e853b079e 0xf44069401b83fe 0x1fe1a9820a80fb 0x14e05180530ab1)))) (q (q (q (w 0xfb2041c0f90cfd 0x8c05740a389e2 0x2a60ac8000814b 0x38a057c0910045) (w 0x1262059c35f047e 0xc4c2a8823f0756 0x224022853d0522 0x1c6c1a782c50492)) (q (w 0x12c26c80f4808b 0xb6404f80cd008a 0x67401d8710808b 0xe8c31080010a26) (w 0x153c02584d90252 0x27c06683d3008a 0x4a413d824a8077 0x27c06683070096))) (q (q (w 0x11601d82ed0556 0x12e183847b0aa1 0xbb402580fd0089 0xdc400f403b8076) (w 0xf8c2a08143012a 0x192c13a849d09f6 0x11ec24686470daa 0x9241e783070d56)) (q (w 0x8bc17682bf0c5a 0xfdc1558011013e 0x45c05f401f8076 0x7c1fc83f70c42) (w 0x7e00887470076 0x2ca01dc3cf01e5 0x7c0574045823a 0x7c02780ae803f))))) (q (q (q (q (w 0xafc011401f805a 0x12e10f804e805b 0x13a057c36f02f1 0x40409440b38962) (w 0x33e1b48262816b 0xd2069c3690989 0xf640e34035830e 0x6419c80c700fe)) (q (w 0x12f437f813d0002 0x9440b380470922 0xaac2c2848d0c82 0x6611f804f06a6) (w 0x2023c3630001 0x6ac00040c78366 0x3860de800081af 0x2071c1bf0001))) (q (q (w 0x4c400040498092 0x60a9800081e7 0x51c1c781cf02b9 0x3d611f82ed0cea) (w 0x3e602382d901cd 0x29c054806f0215 0x11dc071804901de 0x1a8c27684a50176)) (q (w 0x159400882ed03da 0x99400f8441003a 0x98421f82ed008e 0x11c404f80cd04d6) (w 0x76222801501f2 0xb5c22d82490095 0x3e4238843f003a 0x7600f8441002a)))) (q (q (q (w 0x7400f81d70881 0x1260a4801d8022 0xdd4132825b00d1 0x1bfc08c80f30066) (w 0x121400080a907d2 0x1e40ae811b0392 0xd4c11f847105da 0x110435a80e105aa)) (q (w 0x119403b844503b2 0x1240238439003a 0x10e200ac43f002a 0x119421f8077020e) (w 0x5422d8249003a 0x7602383cc802b 0xfa200ac0150021 0x19a019c2f7047e))) (q (q (w 0x92013c06b004e 0xd241128177040e 0x12e426684f5068e 0x3aa024c3cf071a) (w 0x2642b5406983ea 0x180c00c861a80d7 0x29e1ab81f080df 0x84c33c82a9012d)) (q (w 0xf3c19c819507da 0xe0408f833e812f 0x2a60f983810e06 0x2b400b84090099) (w 0x183a00bc0b70172 0xf74078404d80de 0xdec1f240ad85ce 0x1f61b9807d0dee)))))) (q (q (q (q (q (w 0x2de2ba80d50a75 0x41411580d700e9 0x176407a85e080eb 0xa611f80288173) (w 0x5205dc1e908ad 0x1e00780070016 0x1472005c0990ae5 0x159a007c30d0132)) (q (w 0x148c29e40158132 0x4dc27f40cd8aea 0xa6c07d832a81af 0x764044852c81c7) (w 0x22617682b30ace 0x2604481d90011 0x22616a804701cd 0x147429982050181))) (q (q (w 0x2640f6839d03b2 0x21c0eb80c50112 0x14c2004c0910012 0x76c0234087826e) (w 0x242e9852d0d6a 0x175c17685e08113 0x3be1fb801c8183 0x21e04d82ed010d)) (q (w 0x2404480c101de 0x26e0ed84508113 0x26a078c0c10ba5 0xc404b4087810e) (w 0x1b1424e86970cae 0x159c18680b50a1e 0xb9419c80a900c2 0xf3c1a9805305e2)))) (q (q (q (w 0x181c2f186030c0a 0xfdc16284510c1a 0xc6003800901e2 0x146401c87010b35) (w 0x15c05b8353016a 0x184032853b0c56 0x1c1fb805305da 0xedc079811280a7)) (q (w 0x46c1ba8001075e 0x1904028800180fe 0x3242898039083a 0x11c07083ad016a) (w 0x1c30d835307ee 0x31400682f70a9e 0x21c01880530a62 0x24162808901e2))) (q (q (w 0x127c33a80128063 0xcac123824d006e 0xd5c14d80e30bda 0xde1c680a28027) (w 0x14631a82ed0c15 0xc342fd82ed0acd 0x18604c80b680a7 0x18431580570025)) (q (w 0x6dc0ad860d05d6 0x77400a4013858a 0xf3c176829b002b 0x4e0ad80510026) (w 0x4e009809900a5 0x7a405685450049 0x3ac1a880710916 0x12dc26887150c36))))) (q (q (q (q (w 0x13d427b84f90c96 0xe342f5861d08de 0x1aa012c3cf0c42 0x12403d4053862a) (w 0x1874162802900a6 0xf3c05483770bd6 0x9430d833906a2 0x18840ed82f505ce)) (q (w 0x4c2988603018a 0xa1c01540138062 0x9616a8125065e 0x182c30280690a95) (w 0x11bc01484f48057 0xac17b85570aa2 0xe8c06381688057 0x41403a8031800e))) (q (q (w 0xc01282ff0056 0x1c170801307f2 0xae0018012804b 0x12e42a280ff0141) (w 0xa40aa80d1082e 0x176436e833906ee 0xe342e785db02e2 0xbd417383cf0bbe)) (q (w 0x24012802b0ba6 0x72004c013007e 0xb5400483f5007e 0x34a004c0910026) (w 0xb0c1ef82ad0476 0x4e33a864b057a 0xd1c1a5824d00b9 0x71200ec6970906)))) (q (q (q (w 0x1c0b44025800e 0x12600382b68057 0x1d2029c0070169 0x4e40a84007800e) (w 0x5f40bf802700ce 0x9411582110056 0x961fd82a7021a 0x9e111866d0285)) (q (w 0x192c05d80ed021d 0xc34041402b8cea 0x15b431480d5071a 0x20a02bc3ff0a66) (w 0x5202ec30d01aa 0x182c306829b079e 0xac09340158a5a 0x134401a82c702e6))) (q (q (w 0x8fc11d86970cae 0x1274251830b0606 0x20c33d832d093e 0xd5c1c6829b0dbe) (w 0x30c04c80568057 0xae03b802b00c2 0xac29d800f01ed 0x3e00a829b0992)) (q (w 0x127c11f81f30025 0x4e279867b0d7a 0x22a005c0d50015 0x17433f81e903e6) (w 0x2642b9830d0bfe 0x9c0058013052e 0x17e41a08635079e 0x2400a800f0a72))))))) (q (q (q (q (q (q (w 0x13a41df801c8017 0x7d401d872909c6 0x3e1ab838d00ee 0xb0a00ac0c30c35) (w 0x7642ef401d813a 0x180c006815c8057 0xd607f86cc801b 0xd201dc377082a)) (q (w 0xd61bb8415071a 0x15e0ec83570bb2 0x5606280150c05 0x1e0828031000d) (w 0xec302800f0aa1 0xd5c1c681b7000e 0x5402b82c507f2 0xd42994015818a))) (q (q (w 0x314004801506ae 0x115400b40158016 0x15cc2ab81f50196 0x17e41fc8099000e) (w 0x1fc1bf802b0c5a 0x1bfc09680930e9e 0x121421184050d2e 0x8fc161848908fe)) (q (w 0x1dc31483530672 0x5429c86210c16 0x5600580c50012 0x5400580d903b6) (w 0xa5c067400b8122 0x560f481f3072e 0x127c03f80810649 0x17ec2428675025a)))) (q (q (q (w 0x1dc04c815d016e 0xfdc29d862b0c1a 0x5e2f0804701c2 0x4c2ff801500e5) (w 0x354186805d004e 0x18142b683cf00ee 0x17da009c5330bde 0x35418685ff0bea)) (q (w 0x140c02480cc802b 0x11a4347859b09da 0x1dc11f80f502ba 0xc9a00ac0150ace) (w 0xc3400d849f0582 0x54228851d01ea 0xfdc04c801306a6 0xe6c16280e101de))) (q (q (w 0x127c0b184e08027 0x17641a985d30172 0x2c00b80130a4e 0x412840138012) (w 0xd4c11f8485025a 0xb5430d8603001a 0x11c07080ef07ee 0x39407385d68003)) (q (w 0x2416280130002 0x14ca000c00b008e 0x704024400d83b6 0x11403c80d707ae) (w 0x3408e81db0a5a 0x2c1fb80010012 0x2c0ed80d88017 0x600080db0002))))) (q (q (q (q (w 0x12bc16181cd04a1 0x7b435184e90906 0xd4c296823f0a76 0x400481d90a66) (w 0x5dc06e40018122 0x132c27c805904d2 0xc4425e84e30956 0x53419c82c905ba)) (q (w 0x261bb83cf017e 0x2e127831102dd 0x2ac0c58299006d 0x137a006c3cf021e) (w 0x193439140138556 0x186200ac2f30a46 0xbcc35e4017811a 0xafc2ab401b83ea))) (q (q (w 0x185c00a854c804f 0x5402f8026802b 0xa6c00d40158002 0x6e1e786170a9a) (w 0x400b8015060e 0x5e00d8618802b 0x5a00dc0df05d1 0x5e2a6852f01be)) (q (w 0x5c013801b0029 0x56000804d0002 0x9e404780010059 0x4011801f043a) (w 0x1bc0008023004e 0x5600080150046 0x5e299801f0bb1 0x3a00dc0410a59)))) (q (q (q (w 0x184c30c860105ee 0x12007c0010c2e 0xc0fa80010166 0x14ba001c015001e) (w 0x7c29c400f8046 0x40c05e401f8bbe 0xc00780c503ea 0xe00a83210002)) (q (w 0x15342a580190aa1 0x1b2001c0030002 0x4bc30840158002 0x400a860f0c02) (w 0x8c15f861a8047 0x180c01484b8804f 0x9c1c682bf04da 0x1042011c0150046))) (q (q (w 0x185c00f824900ee 0x1884028860b0002 0xb3c025401f8046 0x7c00086170c16) (w 0xa00fc0230c42 0x8e00f83f9000e 0x14c28784ad034d 0x8c1fc8249007a)) (q (w 0x4300801b0ba6 0x1a00dc01f0006 0x42ea802387f2 0x32013c01f0006) (w 0xf040c481d103d2 0x12f427d8085044a 0x48c2c284910daa 0xbc21087150482)))))) (q (q (q (q (w 0xb241b984e30896 0xaac1e780090016 0x173c03b824906ae 0x11fa004c2e70046) (w 0x1dc1ab86550592 0x342ed8008801b 0x6c013802303f6 0x260018015003e)) (q (w 0x6c0138019002d 0xfc00f40098012 0x405240098012 0x764004400d8012) (w 0x8200dc0bd002f 0x29c110819f0742 0x1f421583990402 0x10b407480af06ae))) (q (q (w 0x1c540318507046e 0x119c26586a30d4e 0xc3c164845d09c6 0x92405f80550016) (w 0x86c19080b106ae 0xf3c155822f03da 0x3400b801b071a 0xc00a801f0012)) (q (w 0x18a2001c01f007e 0x430b860b0032 0x430040038006 0xe4040801c8013) (w 0xd4c0fa803305ee 0x18442a68511047e 0x38416d8023004a 0x27c2ea83f701de)))) (q (q (q (w 0x2403b80010c32 0x76c0ec8003008e 0x1600080048013 0x8fc1a980390255) (w 0x154428082490672 0x9402d83750026 0x13c02383cf000e 0x3bc16d80e10012)) (q (w 0x1e0018001013e 0x1214124814f0601 0x1cbc19c835308fe 0x1c2e785d90dba) (w 0x2400280770556 0x30402185d6800f 0x1dc00383f507ee 0x7640048003000a))) (q (q (w 0x254067400783b6 0x13ec05d854107be 0x123436a864b04ea 0xc1cd8705079e) (w 0x3c02782ed0556 0x260028001000e 0x924004830708f5 0x1c007804f05da)) (q (w 0x14ca004c0050002 0x3c00280f90032 0x40038009009a 0x24026803f0006) (w 0x110002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h36 h44 h51 h63 h64 h75 h91 h100 h115 h122 h124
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2550303 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u63 Z1557 63),Z3321,(R Z4114 u106 106)⟩,⟨(R u75 Z539 75),(R u37 Z1962 37),Z3708,(R u75 Z539 75)⟩,⟨Z817,Z2383,Z3896,Z817⟩,⟨Z1128,Z2771,Z3988,Z1128⟩⟩,⟨⟨(R u1 Z91 1),(R Z1630 u64 64),Z3437,Z4137⟩,⟨(R u28 Z579 28),Z2045,Z3760,(R u28 Z579 28)⟩,⟨Z903,Z2435,Z3921,Z903⟩,⟨Z1197,Z2875,(R Z4017 u90 90),Z1197⟩⟩,⟨⟨Z175,(R u36 Z1727 36),Z3519,Z175⟩,⟨Z724,(R Z2142 u58 58),Z3792,Z724⟩,⟨(R u28 Z997 28),(R Z2565 u58 58),Z3943,(R u28 Z997 28)⟩,⟨Z1228,(R u57 Z2927 57),(R Z4040 u90 90),Z1228⟩⟩,⟨⟨Z378,(R u101 Z1890 101),Z3618,Z378⟩,⟨Z794,Z2329,Z3868,Z794⟩,⟨(R u85 Z1066 85),(R u36 Z2666 36),(R Z3964 u90 90),(R u85 Z1066 85)⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u60 60),(R (R Z3180 u58 58) u64 64),(R Z4077 u126 126),(R (R u28 (R Z1419 u27 27) 28) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1574 u27 27),Z3328,(R Z4119 u106 106)⟩,⟨(R u91 (R u75 Z544 75) 91),(R u101 Z1986 101),Z3715,(R u91 (R u75 Z544 75) 91)⟩,⟨Z821,Z2389,(R Z3901 u90 90),Z821⟩,⟨(R u21 Z1140 21),Z2795,Z3997,(R u21 Z1140 21)⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R Z1655 u92 92),Z3449,(R Z4144 u114 114)⟩,⟨Z619,(R Z2059 u100 100),Z3764,Z619⟩,⟨Z936,(R Z2459 u64 64),Z3926,Z936⟩,⟨Z1202,(R Z2885 u64 64),(R Z4023 u106 106),Z1202⟩⟩,⟨⟨Z184,(R u51 (R u36 Z1773 36) 51),Z3525,Z184⟩,⟨Z777,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3823,Z777⟩,⟨(R u28 Z1007 28),(R (R u51 Z2616 51) u59 59),Z3948,(R u28 Z1007 28)⟩,⟨(R u28 Z1299 28),(R u124 (R u122 Z3090 122) 124),(R Z4045 u90 90),(R u28 Z1299 28)⟩⟩,⟨⟨Z404,(R u101 Z1896 101),Z3653,Z404⟩,⟨Z799,Z2339,Z3876,Z799⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 (R u21 Z2710 21) 37),Z3971,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1507,(R (R Z3184 u58 58) u64 64),Z4084,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u91 Z1585 91),Z3337,(R Z4125 u114 114)⟩,⟨(R u91 (R u75 Z548 75) 91),Z2011,Z3721,(R u91 (R u75 Z548 75) 91)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u63 Z2399 63),Z3908,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1158 85),(R u63 Z2814 63),(R Z4001 u114 114),(R u85 Z1158 85)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R u37 (R u1 Z1666 1) 37),Z3463,(R Z4158 u126 126)⟩,⟨Z671,(R u57 Z2076 57),Z3780,Z671⟩,⟨(R u91 Z967 91),Z2483,Z3931,(R u91 Z967 91)⟩,⟨Z1217,Z2908,Z4028,Z1217⟩⟩,⟨⟨Z286,(R (R Z1814 u100 100) u115 115),Z3569,Z286⟩,⟨Z782,(R u75 Z2203 75),Z3829,Z782⟩,⟨(R Z1036 u92 92),(R u51 Z2648 51),(R Z3953 u114 114),(R Z1036 u92 92)⟩,⟨(R Z1313 u58 58),(R u57 Z3111 57),Z4066,(R Z1313 u58 58)⟩⟩,⟨⟨Z469,(R u37 Z1907 37),Z3661,Z469⟩,⟨Z809,Z2343,Z3880,Z809⟩,⟨(R u21 Z1079 21),(R u101 (R u85 Z2736 85) 101),Z3976,(R u21 Z1079 21)⟩,⟨Z1516,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4088 u114 114),Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1603 u127 127),Z3392,(R Z4131 u126 126)⟩,⟨(R u91 (R u75 Z557 75) 91),(R u36 Z2023 36),Z3752,(R u91 (R u75 Z557 75) 91)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2409,(R Z3916 u126 126),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1170 85),(R (R Z2858 u115 115) u127 127),Z4009,(R u85 Z1170 85)⟩⟩,⟨⟨(R u36 Z159 36),(R u101 (R u65 Z1698 65) 101),Z3501,(R u36 Z159 36)⟩,⟨Z697,(R (R Z2138 u44 44) u58 58),Z3786,Z697⟩,⟨Z990,(R u57 (R u51 Z2490 51) 57),Z3936,Z990⟩,⟨Z1223,(R u57 Z2923 57),(R Z4035 u90 90),Z1223⟩⟩,⟨⟨Z308,(R (R u36 Z1843 36) u44 44),Z3608,Z308⟩,⟨Z786,(R u124 Z2268 124),Z3840,Z786⟩,⟨(R Z1041 u92 92),(R u51 Z2654 51),(R Z3959 u126 126),(R Z1041 u92 92)⟩,⟨(R u28 Z1406 28),Z3166,(R Z4071 u114 114),(R u28 Z1406 28)⟩⟩,⟨⟨Z478,(R u37 Z1915 37),Z3668,Z478⟩,⟨Z813,Z2349,Z3884,Z813⟩,⟨(R u21 Z1086 21),Z2765,Z3982,(R u21 Z1086 21)⟩,⟨Z1529,(R u124 Z3309 124),Z4095,Z1529⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z1562 63),Z3322,(R Z4115 u106 106)⟩,⟨(R u91 (R u75 Z541 75) 91),(R u37 Z1969 37),Z3710,(R u91 (R u75 Z541 75) 91)⟩,⟨Z818,(R u63 Z2385 63),Z3897,Z818⟩,⟨(R u21 Z1130 21),Z2776,Z3991,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z101 1),Z1640,Z3439,(R Z4139 u126 126)⟩,⟨(R (R Z587 u11 11) u44 44),Z2046,Z3761,(R (R Z587 u11 11) u44 44)⟩,⟨Z906,(R (R Z2456 u44 44) u64 64),Z3922,Z906⟩,⟨Z1199,(R Z2880 u64 64),Z4019,Z1199⟩⟩,⟨⟨Z178,Z1729,Z3521,Z178⟩,⟨(R Z747 u11 11),(R (R Z2143 u44 44) u58 58),Z3810,(R Z747 u11 11)⟩,⟨(R u28 Z1000 28),(R Z2566 u58 58),(R Z3944 u90 90),(R u28 Z1000 28)⟩,⟨(R u28 Z1290 28),(R u57 Z2928 57),(R Z4041 u90 90),(R u28 Z1290 28)⟩⟩,⟨⟨Z379,(R u101 Z1892 101),Z3619,Z379⟩,⟨Z795,Z2330,Z3873,Z795⟩,⟨(R u85 Z1068 85),(R u124 Z2691 124),Z3966,(R u85 Z1068 85)⟩,⟨(R u21 Z1449 21),(R (R Z3181 u58 58) u64 64),(R Z4081 u106 106),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 Z1580 91),Z3331,(R Z4120 u106 106)⟩,⟨(R u75 Z545 75),(R u101 Z1987 101),Z3716,(R u75 Z545 75)⟩,⟨Z822,(R u63 Z2390 63),Z3903,Z822⟩,⟨(R u21 Z1142 21),Z2806,Z3998,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1657 u92 92),Z3458,(R (R Z4146 u114 114) u126 126)⟩,⟨Z621,(R u57 Z2067 57),Z3775,Z621⟩,⟨(R u51 Z943 51),(R (R Z2460 u44 44) u64 64),Z3927,(R u51 Z943 51)⟩,⟨Z1213,Z2904,Z4024,Z1213⟩⟩,⟨⟨Z247,(R u36 Z1774 36),Z3563,Z247⟩,⟨Z778,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3826,Z778⟩,⟨Z1012,(R (R u51 Z2618 51) u59 59),(R Z3950 u106 106),Z1012⟩,⟨(R u28 Z1300 28),(R u124 (R u122 Z3092 122) 124),(R Z4046 u90 90),(R u28 Z1300 28)⟩⟩,⟨⟨Z405,(R u101 Z1898 101),Z3654,Z405⟩,⟨Z806,Z2340,Z3877,Z806⟩,⟨Z1076,(R u37 (R u21 Z2716 21) 37),Z3972,Z1076⟩,⟨Z1512,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4085,Z1512⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1587,Z3339,Z4127⟩,⟨(R u91 (R u75 Z550 75) 91),(R u36 Z2016 36),Z3722,(R u91 (R u75 Z550 75) 91)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u63 Z2401 63),Z3909,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1166 85),(R u63 Z2815 63),(R Z4002 u114 114),(R u85 Z1166 85)⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1672 1) 37),Z3467,(R Z4159 u126 126)⟩,⟨Z678,(R u57 Z2080 57),Z3782,Z678⟩,⟨(R u91 Z970 91),Z2484,(R Z3932 u114 114),(R u91 Z970 91)⟩,⟨Z1219,Z2909,Z4029,Z1219⟩⟩,⟨⟨Z288,(R u36 Z1819 36),Z3570,Z288⟩,⟨Z783,(R (R Z2217 u105 105) u123 123),Z3830,Z783⟩,⟨(R Z1037 u92 92),(R u51 (R u36 Z2650 36) 51),Z3955,(R Z1037 u92 92)⟩,⟨(R u91 (R u75 Z1384 75) 91),(R u57 Z3112 57),(R Z4068 u106 106),(R u91 (R u75 Z1384 75) 91)⟩⟩,⟨⟨Z472,(R u37 Z1910 37),Z3663,Z472⟩,⟨Z810,Z2345,Z3881,Z810⟩,⟨(R u21 Z1080 21),(R u101 (R u85 Z2742 85) 101),Z3977,(R u21 Z1080 21)⟩,⟨Z1518,(R u63 (R Z3237 u59 59) 63),Z4092,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1606,Z3394,(R Z4133 u114 114)⟩,⟨(R u91 (R u75 Z558 75) 91),(R u36 Z2028 36),Z3756,(R u91 (R u75 Z558 75) 91)⟩,⟨Z883,Z2413,Z3918,Z883⟩,⟨(R u85 Z1171 85),Z2859,Z4010,(R u85 Z1171 85)⟩⟩,⟨⟨(R u36 Z160 36),(R u36 Z1723 36),Z3505,(R u36 Z160 36)⟩,⟨Z718,(R Z2139 u44 44),Z3787,Z718⟩,⟨(R u28 Z991 28),Z2551,(R Z3938 u126 126),(R u28 Z991 28)⟩,⟨Z1225,(R u57 Z2924 57),(R Z4036 u90 90),Z1225⟩⟩,⟨⟨Z309,(R (R u36 Z1844 36) u44 44),Z3613,Z309⟩,⟨Z787,(R (R Z2271 u100 100) u106 106),Z3854,Z787⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u51 (R u36 Z2657 36) 51),Z3961,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u28 Z1408 28),Z3167,Z4073,(R u28 Z1408 28)⟩⟩,⟨⟨Z486,Z1931,Z3670,Z486⟩,⟨Z814,Z2354,Z3885,Z814⟩,⟨(R u85 Z1109 85),Z2767,(R Z3983 u90 90),(R u85 Z1109 85)⟩,⟨Z1540,Z3310,Z4096,Z1540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z1563 63),Z3325,(R (R Z4116 u106 106) u114 114)⟩,⟨(R u75 Z542 75),(R u37 Z1970 37),Z3712,(R u75 Z542 75)⟩,⟨Z819,Z2386,Z3899,Z819⟩,⟨(R u21 Z1131 21),Z2777,(R Z3995 u106 106),(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1641,Z3446,(R Z4142 u114 114)⟩,⟨(R u75 Z593 75),Z2052,Z3762,(R u75 Z593 75)⟩,⟨Z921,(R Z2457 u44 44),(R Z3923 u90 90),Z921⟩,⟨Z1200,(R Z2881 u64 64),Z4020,Z1200⟩⟩,⟨⟨Z179,Z1765,Z3522,Z179⟩,⟨(R Z749 u11 11),Z2170,Z3816,(R Z749 u11 11)⟩,⟨(R u28 Z1003 28),(R Z2567 u58 58),Z3946,(R u28 Z1003 28)⟩,⟨(R u28 Z1291 28),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4042 u90 90) u114 114),(R u28 Z1291 28)⟩⟩,⟨⟨Z401,(R u101 Z1894 101),Z3620,Z401⟩,⟨Z796,Z2332,Z3874,Z796⟩,⟨(R u85 Z1069 85),(R (R (R Z2696 u100 100) u114 114) u115 115),Z3968,(R u85 Z1069 85)⟩,⟨Z1500,(R Z3182 u64 64),(R Z4082 u106 106),Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1582,Z3333,(R (R Z4122 u106 106) u126 126)⟩,⟨(R u91 (R u75 Z546 75) 91),(R u101 Z1998 101),Z3718,(R u91 (R u75 Z546 75) 91)⟩,⟨Z823,(R u63 Z2392 63),Z3905,Z823⟩,⟨(R u21 Z1144 21),(R u63 (R u51 Z2811 51) 63),Z3999,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1658 u92 92),Z3460,Z4154⟩,⟨Z622,(R u57 Z2070 57),Z3776,Z622⟩,⟨(R u51 Z946 51),(R (R Z2461 u44 44) u64 64),(R Z3929 u106 106),(R u51 Z946 51)⟩,⟨Z1215,Z2906,Z4025,Z1215⟩⟩,⟨⟨(R Z270 u5 5),(R u51 (R u36 Z1775 36) 51),Z3566,(R Z270 u5 5)⟩,⟨Z779,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3827,Z779⟩,⟨Z1021,(R (R u51 Z2619 51) u59 59),Z3951,Z1021⟩,⟨(R u28 Z1302 28),(R u124 (R (R Z3103 u92 92) u123 123) 124),(R (R Z4048 u90 90) u126 126),(R u28 Z1302 28)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R u101 Z1901 101),Z3656,(R u75 (R u65 Z434 65) 75)⟩,⟨Z807,Z2341,Z3878,Z807⟩,⟨(R u21 Z1077 21),(R u37 (R u21 Z2719 21) 37),(R Z3973 u114 114),(R u21 Z1077 21)⟩,⟨Z1513,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4086,Z1513⟩⟩⟩,⟨⟨⟨Z35,(R u91 Z1591 91),Z3341,Z4128⟩,⟨(R u91 (R u75 Z554 75) 91),(R u36 Z2017 36),Z3742,(R u91 (R u75 Z554 75) 91)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u63 Z2402 63),Z3913,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1167 85),(R u63 (R u51 Z2823 51) 63),Z4007,(R u85 Z1167 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u37 (R u1 Z1677 1) 37),Z3475,(R Z4163 u126 126)⟩,⟨Z680,Z2124,Z3783,Z680⟩,⟨(R Z985 u115 115),Z2486,Z3934,(R Z985 u115 115)⟩,⟨Z1221,Z2910,Z4030,Z1221⟩⟩,⟨⟨Z290,(R (R u36 Z1839 36) u44 44),Z3582,Z290⟩,⟨Z784,(R u124 Z2255 124),Z3833,Z784⟩,⟨(R Z1039 u92 92),(R u51 Z2651 51),Z3956,(R Z1039 u92 92)⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R u63 (R u57 Z3117 57) 63),Z4069,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123)⟩⟩,⟨⟨Z473,(R u37 Z1911 37),Z3665,Z473⟩,⟨Z811,Z2346,Z3882,Z811⟩,⟨(R u21 Z1081 21),Z2753,(R Z3979 u126 126),(R u21 Z1081 21)⟩,⟨Z1519,(R u124 Z3307 124),Z4093,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1608,Z3433,Z4135⟩,⟨(R u75 Z560 75),(R u36 Z2029 36),Z3758,(R u75 Z560 75)⟩,⟨Z898,Z2415,Z3919,Z898⟩,⟨Z1182,Z2862,(R Z4013 u126 126),Z1182⟩⟩,⟨⟨(R u36 Z161 36),(R u36 Z1724 36),Z3508,(R u36 Z161 36)⟩,⟨Z719,(R (R Z2140 u44 44) u58 58),Z3789,Z719⟩,⟨Z992,(R Z2562 u58 58),Z3940,Z992⟩,⟨Z1226,(R u57 Z2925 57),(R Z4037 u90 90),Z1226⟩⟩,⟨⟨(R Z352 u69 69),(R u37 (R Z1888 u5 5) 37),Z3614,(R Z352 u69 69)⟩,⟨Z788,(R u37 Z2278 37),Z3861,Z788⟩,⟨(R u85 Z1060 85),(R u36 Z2659 36),Z3962,(R u85 Z1060 85)⟩,⟨(R u28 Z1411 28),Z3178,Z4074,(R u28 Z1411 28)⟩⟩,⟨⟨Z496,(R u37 Z1959 37),Z3672,Z496⟩,⟨Z815,(R (R Z2380 u106 106) u126 126),Z3886,Z815⟩,⟨(R u85 Z1110 85),Z2768,(R Z3984 u90 90),(R u85 Z1110 85)⟩,⟨(R (R Z1551 u90 90) u126 126),(R (R Z3314 u126 126) u127 127),(R Z4099 u126 126),(R (R Z1551 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z1569 63),Z3327,(R Z4118 u106 106)⟩,⟨(R u75 Z543 75),(R u101 Z1985 101),Z3713,(R u75 Z543 75)⟩,⟨Z820,(R u63 Z2388 63),Z3900,Z820⟩,⟨(R u21 Z1133 21),Z2778,(R Z3996 u106 106),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1654 u92 92),Z3447,(R Z4143 u114 114)⟩,⟨(R Z617 u92 92),Z2057,Z3763,(R Z617 u92 92)⟩,⟨(R (R Z934 u90 90) u114 114),(R (R Z2458 u44 44) u64 64),Z3925,(R (R Z934 u90 90) u114 114)⟩,⟨Z1201,(R Z2884 u64 64),Z4021,Z1201⟩⟩,⟨⟨Z181,(R u51 (R u36 Z1771 36) 51),Z3524,Z181⟩,⟨(R u75 Z762 75),(R (R Z2191 u44 44) u59 59),Z3817,(R u75 Z762 75)⟩,⟨(R u28 Z1006 28),(R (R u51 Z2615 51) u59 59),Z3947,(R u28 Z1006 28)⟩,⟨Z1296,(R u124 (R u122 Z3089 122) 124),(R Z4044 u90 90),Z1296⟩⟩,⟨⟨Z403,(R u101 Z1895 101),Z3652,Z403⟩,⟨Z797,Z2335,Z3875,Z797⟩,⟨(R u85 Z1073 85),Z2700,(R Z3970 u106 106),(R u85 Z1073 85)⟩,⟨Z1504,(R Z3183 u58 58),Z4083,Z1504⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1584 91),Z3335,Z4124⟩,⟨(R u75 Z547 75),(R u101 Z2000 101),Z3719,(R u75 Z547 75)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u63 Z2394 63),(R Z3907 u106 106),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1156 85),(R u51 Z2812 51),Z4000,(R u85 Z1156 85)⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),Z1659,Z3462,Z4155⟩,⟨(R Z643 u5 5),(R u57 Z2074 57),Z3778,(R Z643 u5 5)⟩,⟨(R Z957 u27 27),Z2482,Z3930,(R Z957 u27 27)⟩,⟨Z1216,Z2907,(R Z4026 u114 114),Z1216⟩⟩,⟨⟨Z284,(R u51 Z1782 51),Z3568,Z284⟩,⟨Z781,(R (R Z2196 u11 11) u59 59),Z3828,Z781⟩,⟨Z1022,Z2647,Z3952,Z1022⟩,⟨Z1305,(R u63 (R u57 Z3106 57) 63),Z4065,Z1305⟩⟩,⟨⟨Z459,(R u101 (R Z1904 u69 69) 101),Z3658,Z459⟩,⟨Z808,Z2342,Z3879,Z808⟩,⟨(R u21 Z1078 21),(R u37 (R u21 Z2720 21) 37),Z3975,(R u21 Z1078 21)⟩,⟨Z1515,(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z4087 u114 114),Z1515⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u91 Z1596 91),Z3372,Z4129⟩,⟨(R u91 (R u75 Z555 75) 91),(R u36 Z2022 36),Z3746,(R u91 (R u75 Z555 75) 91)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2404,Z3914,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1168 85),(R u63 (R u51 Z2824 51) 63),Z4008,(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 Z156 36),(R u37 (R u1 Z1678 1) 37),Z3491,(R u36 Z156 36)⟩,⟨Z694,Z2135,Z3784,Z694⟩,⟨Z989,Z2487,Z3935,Z989⟩,⟨Z1222,Z2911,(R Z4032 u126 126),Z1222⟩⟩,⟨⟨Z305,(R (R u36 Z1842 36) u44 44),Z3598,Z305⟩,⟨Z785,(R u124 Z2259 124),Z3835,Z785⟩,⟨(R Z1040 u92 92),(R u51 (R u36 Z2653 36) 51),Z3957,(R Z1040 u92 92)⟩,⟨(R u28 Z1405 28),(R u63 (R u57 Z3118 57) 63),Z4070,(R u28 Z1405 28)⟩⟩,⟨⟨Z475,(R u37 Z1913 37),Z3666,Z475⟩,⟨Z812,Z2348,Z3883,Z812⟩,⟨(R u21 Z1085 21),Z2764,Z3981,(R u21 Z1085 21)⟩,⟨Z1521,(R u124 Z3308 124),Z4094,Z1521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1609,Z3436,Z4136⟩,⟨Z565,(R u36 Z2030 36),Z3759,Z565⟩,⟨Z901,(R Z2434 u127 127),Z3920,Z901⟩,⟨Z1191,Z2869,(R Z4014 u126 126),Z1191⟩⟩,⟨⟨Z172,(R u36 Z1726 36),Z3517,Z172⟩,⟨Z723,(R (R Z2141 u44 44) u58 58),Z3791,Z723⟩,⟨(R u28 Z994 28),(R Z2563 u58 58),Z3942,(R u28 Z994 28)⟩,⟨Z1227,(R u57 Z2926 57),(R (R Z4039 u90 90) u106 106),Z1227⟩⟩,⟨⟨Z360,(R u101 Z1889 101),Z3615,Z360⟩,⟨Z790,(R u101 Z2304 101),Z3866,Z790⟩,⟨(R u85 Z1065 85),(R u36 Z2663 36),Z3963,(R u85 Z1065 85)⟩,⟨(R (R u28 (R Z1416 u27 27) 28) u60 60),(R (R Z3179 u58 58) u64 64),Z4075,(R (R u28 (R Z1416 u27 27) 28) u60 60)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R u37 Z1961 37),Z3707,(R (R Z509 u90 90) u106 106)⟩,⟨Z816,Z2382,Z3895,Z816⟩,⟨(R u85 Z1111 85),Z2770,Z3987,(R u85 Z1111 85)⟩,⟨Z1553,Z3319,(R Z4100 u126 126),Z1553⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
