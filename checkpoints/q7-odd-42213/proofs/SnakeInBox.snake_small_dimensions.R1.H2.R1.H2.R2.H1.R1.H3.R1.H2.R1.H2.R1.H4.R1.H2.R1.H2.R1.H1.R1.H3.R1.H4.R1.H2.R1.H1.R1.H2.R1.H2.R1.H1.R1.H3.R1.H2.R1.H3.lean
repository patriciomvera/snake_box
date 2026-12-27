import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2668260 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11879686313) (lf 16040927399) (lf 123156577386536)) (node (lf 12013756563) (lf 1564831) (lf 2056371) (lf 136354475212896)) (node (lf 51131384602653) (lf 15906480325) (lf 3391773) (lf 51131384602653)) (node (lf 1324083581831888902) (lf 1008925627905638552) (lf 10200834072) (lf 1324083581831888902))) (node (node (lf 13221601413) (lf 103366241173652) (lf 15638241449) (lf 131953475846196)) (node (lf 99516071190661) (lf 565315) (lf 141303956185305) (lf 99516071190661)) (node (lf 122608365609119) (lf 16040714383) (lf 3457353) (lf 122608365609119)) (node (lf 792726454291169416) (lf 68725718556701) (lf 86871887822876) (lf 792726454291169416))) (node (node (lf 40134926016521) (lf 12819341499) (lf 68727060930661) (lf 16107724912)) (node (lf 47830836371463) (lf 954875284410613892) (lf 25636487230) (lf 47830836371463)) (node (lf 123705863954585) (lf 14430134419) (lf 3375457) (lf 123705863954585)) (node (lf 7315365933) (lf 6376054863) (lf 116558836432926) (lf 7315365933))) (node (node (lf 17043571204103) (lf 12685058221) (lf 16175194319) (lf 125358553464916)) (node (lf 118757994471560) (lf 1695949) (lf 3227907) (lf 118757994471560)) (node (lf 1859747) (lf 119311441748167) (lf 3359103) (lf 1859747)) (node (lf 12819226791) (lf 123709890961569) (lf 15301640227) (lf 12819226791)))) (node (node (node (lf 1597573) (lf 11879653521) (lf 130857454813350) (lf 131952670539816)) (node (lf 29139004497941) (lf 17248542909) (lf 137454121795762) (lf 131956697071716)) (node (lf 121506840682651) (lf 15906480269) (lf 3457321) (lf 121506840682651)) (node (lf 11342766215) (lf 16846135515) (lf 10201096216) (lf 11342766215))) (node (node (lf 1543626759) (lf 12752142502) (lf 136905372803301) (lf 1597512)) (node (lf 117108525670533) (lf 1728707) (lf 16980599003) (lf 117108525670533)) (node (lf 999903581552459918) (lf 62128917192777) (lf 3293515) (lf 999903581552459918)) (node (lf 1044931881915957384) (lf 123709890863261) (lf 13087506460) (lf 1044931881915957384))) (node (node (lf 92919001325703) (lf 16845889723) (lf 139104396091621) (lf 16913031292)) (node (lf 2214797335) (lf 47834058006599) (lf 141304224751857) (lf 2214797335)) (node (lf 10805813393) (lf 121510599237781) (lf 3490145) (lf 10805813393)) (node (lf 11611185293) (lf 122610245099679) (lf 11274616867) (lf 11611185293))) (node (node (lf 96216999387271) (lf 16980091053) (lf 13577312605488510992464) (lf 136353669906516)) (node (lf 50029859676187) (lf 1695939) (lf 3326211) (lf 50029859676187)) (node (lf 95119098552453) (lf 122060220809414) (lf 3506559) (lf 95119098552453)) (node (lf 16040583343) (lf 9445746397716005191840) (lf 1925283) (lf 16040583343)))) (node (node (node (lf 1597587) (lf 1482931) (lf 1908841) (lf 13087703092)) (node (lf 83418980840616371454885892) (lf 17248526497) (lf 991285) (lf 16643981419)) (node (lf 8117288054694580748428) (lf 14027448519) (lf 3260715) (lf 8117288054694580748428)) (node (lf 1368199) (lf 9224371956933029675162) (lf 117657945423896) (lf 1368199))) (node (node (lf 11208351879) (lf 12752142502) (lf 1117024664621449384) (lf 14362894422)) (node (lf 7822122132367603810436) (lf 55530505183301) (lf 68726792364093) (lf 7822122132367603810436)) (node (lf 53328528793629) (lf 132506252353741) (lf 3473749) (lf 53328528793629)) (node (lf 1532077) (lf 139103053652125) (lf 125354795368476) (lf 1532077))) (node (node (lf 756683911430455428) (lf 68723570810909) (lf 139104127590605) (lf 15301640264)) (node (lf 2214797321) (lf 963883583311200390) (lf 17249050865) (lf 2214797321)) (node (lf 15100813465) (lf 972894631594852500) (lf 3285391) (lf 15100813465)) (node (lf 8707709976289488437388) (lf 1843297) (lf 1597475) (lf 8707709976289488437388))) (node (node (lf 82209907429036952849072136) (lf 139100905971869) (lf 141303419363565) (lf 14362173526)) (node (lf 120407194820755) (lf 1925339) (lf 3244303) (lf 120407194820755)) (node (lf 125905424130181) (lf 136904298930391) (lf 92368640737296) (lf 125905424130181)) (node (lf 62125695688745) (lf 125909316706469) (lf 16912449571) (lf 62125695688745)))) (node (node (node (lf 9463472261) (lf 1466515) (lf 66528037642313) (lf 123157382692916)) (node (lf 117108525670547) (lf 1153025970829394080) (lf 827477) (lf 136355548954736)) (node (lf 1302559) (lf 14966972615) (lf 3244351) (lf 1302559)) (node (lf 97318121824421) (lf 68725987057749) (lf 15771828248) (lf 97318121824421))) (node (node (lf 40133852209157) (lf 8120508441) (lf 1958123) (lf 15302418532)) (node (lf 17044108140551) (lf 55530236715013) (lf 1153060609606779068) (lf 17044108140551)) (node (lf 53328528777233) (lf 14430150867) (lf 3490135) (lf 53328528777233)) (node (lf 1925307) (lf 6510338139) (lf 92369580261406) (lf 1925307))) (node (node (lf 112711552868493) (lf 16980091067) (lf 1957999) (lf 16643981384)) (node (lf 119307817394313) (lf 12101532526851584983048) (lf 17249018081) (lf 119307817394313)) (node (lf 319523) (lf 188022797295686) (lf 3252619) (lf 319523)) (node (lf 7449468943) (lf 1585320401457250336) (lf 14227767331) (lf 7449468943))) (node (node (lf 7674638256168252833928) (lf 1432179320012783646) (lf 9445818464107209818288) (lf 138552827412566)) (node (lf 981886983952629915) (lf 14832771277) (lf 3211543) (lf 981886983952629915)) (node (lf 8412490009117514285188) (lf 123709622493337) (lf 136349106503696) (lf 8412490009117514285188)) (node (lf 97318524493969) (lf 1044961022799544484) (lf 13087604776) (lf 97318524493969))))) (node (node (node (node (lf 1106053) (lf 132503030833321) (lf 15637995687) (lf 125355600674856)) (node (lf 945853788618653843) (lf 12819226783) (lf 1859795) (lf 138553498501216)) (node (lf 85837127537679366701088780) (lf 13758931085) (lf 3522845) (lf 85837127537679366701088780)) (node (lf 11745435815) (lf 1117015867454570648) (lf 10939990040) (lf 11745435815))) (node (node (lf 11074183301) (lf 99517749035156) (lf 16712081641) (lf 136351522422836)) (node (lf 117108257235077) (lf 581699) (lf 17181909224) (lf 117108257235077)) (node (lf 855771900802187406) (lf 1712209) (lf 3490121) (lf 855771900802187406)) (node (lf 1044931881915957412) (lf 139103322218715) (lf 10940022812) (lf 1044931881915957412))) (node (node (lf 40134926082057) (lf 12685107379) (lf 62129722662989) (lf 16643981379)) (node (lf 10256524826167014998022) (lf 1026932878448541828) (lf 25636356158) (lf 10256524826167014998022)) (node (lf 10805829777) (lf 8043744303020015894674) (lf 3408225) (lf 10805829777)) (node (lf 11879686309) (lf 6376054815) (lf 125354929586206) (lf 11879686309))) (node (node (lf 25840603766799) (lf 12685058205) (lf 16175194287) (lf 14227955796)) (node (lf 972865490711117960) (lf 1679555) (lf 3252619) (lf 972865490711117960)) (node (lf 1351717) (lf 122060287959250) (lf 3383707) (lf 1351717)) (node (lf 11745419407) (lf 123709890896033) (lf 15302156388) (lf 11745419407)))) (node (node (node (lf 1204359) (lf 16174686377) (lf 127558517047462) (lf 136350717116456)) (node (lf 46731190542357) (lf 12819243169) (lf 1024121) (lf 136354743648356)) (node (lf 121506840682645) (lf 1695823) (lf 3506473) (lf 121506840682645)) (node (lf 1384615) (lf 14832853147) (lf 13087473688) (lf 1384615))) (node (node (lf 2617368583) (lf 1556658) (lf 132506789388457) (lf 14227767363)) (node (lf 117110136348821) (lf 1859779) (lf 16980598971) (lf 117110136348821)) (node (lf 1318945) (lf 53331750363153) (lf 3342667) (lf 1318945)) (node (lf 1044931881915941000) (lf 139103322218653) (lf 10469572636) (lf 1044931881915941000))) (node (node (lf 84122371432581) (lf 1548349) (lf 132507057823949) (lf 14227767368)) (node (lf 1677910025) (lf 47833655336967) (lf 141304224751841) (lf 1677910025)) (node (lf 15100813469) (lf 121510330671253) (lf 3514795) (lf 15100813469)) (node (lf 15906218149) (lf 1008928926708973774) (lf 11275624488) (lf 15906218149))) (node (node (lf 96217938927759) (lf 16980091037) (lf 13577312605488510992432) (lf 138552693194836)) (node (lf 50029725442067) (lf 1794255) (lf 3350935) (lf 50029725442067)) (node (lf 125905692598437) (lf 123709622509781) (lf 83572547584016) (lf 125905692598437)) (node (lf 16040452239) (lf 9445746397716005126304) (lf 16107462768) (lf 16040452239)))) (node (node (node (lf 873787397950718084) (lf 12550840499) (lf 62129454227529) (lf 12080185396)) (node (lf 99516071190675) (lf 104466222547104) (lf 1024101) (lf 16644923512)) (node (lf 8117414157133615939732) (lf 14966989007) (lf 3309867) (lf 8117414157133615939732)) (node (lf 1384489) (lf 1810525) (lf 123155503644696) (lf 1384489))) (node (node (lf 13355835527) (lf 3557105689) (lf 893035) (lf 15033172035)) (node (lf 7822230220957683957892) (lf 42336097181701) (lf 141304224522429) (lf 7822230220957683957892)) (node (lf 53328528793625) (lf 123709085556881) (lf 3359063) (lf 53328528793625)) (node (lf 1532079) (lf 8265136760400524181660) (lf 136349911810076) (lf 1532079))) (node (node (lf 95117487743109) (lf 11658900734477227884572) (lf 139104127590573) (lf 876616)) (node (lf 10330320810210796666888) (lf 40136939708425) (lf 17249050849) (lf 10330320810210796666888)) (node (lf 15100813457) (lf 990909030104334484) (lf 3375473) (lf 15100813457)) (node (lf 7449485359) (lf 1585320401457348688) (lf 1335363) (lf 7449485359))) (node (node (lf 6493974569610265067656) (lf 139100905906333) (lf 132507057856721) (lf 15772336214)) (node (lf 120409073901723) (lf 1053962173398220994) (lf 3293455) (lf 120409073901723)) (node (lf 125906229502117) (lf 123709622509721) (lf 98965710602256) (lf 125906229502117)) (node (lf 62125695672361) (lf 130307497435301) (lf 16912769148) (lf 62125695672361)))) (node (node (node (lf 10000343173) (lf 1482805) (lf 62129453998121) (lf 125356405981236)) (node (lf 117110136283283) (lf 140750240481440) (lf 827445) (lf 138554572243056)) (node (lf 86441664369572614550798358) (lf 16040714439) (lf 3547567) (lf 86441664369572614550798358)) (node (lf 92919941079177) (lf 53332555767837) (lf 131951596797976) (lf 92919941079177))) (node (node (lf 40134925950981) (lf 1531963) (lf 1925347) (lf 1925187)) (node (lf 47830836387863) (lf 55531042021381) (lf 1139548160517701820) (lf 47830836387863)) (node (lf 53328528744465) (lf 14698586323) (lf 3539287) (lf 53328528744465)) (node (lf 1053944579064430754) (lf 6510338135) (lf 98966650126366) (lf 1053944579064430754))) (node (node (lf 95118293049477) (lf 103916399665309) (lf 7584211023) (lf 16912449608)) (node (lf 87971199090824) (lf 12101532530700077023240) (lf 17248952545) (lf 87971199090824)) (node (lf 1351843) (lf 188022797295638) (lf 3449251) (lf 1351843)) (node (lf 11879702695) (lf 1585320401323032608) (lf 14228414548) (lf 11879702695))) (node (node (lf 1543675923) (lf 1564859) (lf 9445818463007429755056) (lf 125359358771296)) (node (lf 981886983818403986) (lf 15906513101) (lf 3375385) (lf 981886983818403986)) (node (lf 8412526037914533249156) (lf 136903762026649) (lf 138548129792016) (lf 8412526037914533249156)) (node (lf 132503030849705) (lf 1062975421309026468) (lf 11274879016) (lf 132503030849705))))) (node (node (node (node (lf 1204357) (lf 11879686289) (lf 15235342503) (lf 11275165736)) (node (lf 1220629) (lf 12819226783) (lf 1859763) (lf 15301697636)) (node (lf 85837127663781805736280084) (lf 15906611405) (lf 3522847) (lf 85837127663781805736280084)) (node (lf 96218610196615) (lf 1558297154291458074) (lf 92369177608216) (lf 96218610196615))) (node (node (lf 13221666949) (lf 846776247694688404) (lf 16175145129) (lf 138550545711156)) (node (lf 117110136316053) (lf 1614019) (lf 17181909208) (lf 117110136316053)) (node (lf 999903581619609754) (lf 62127843434569) (lf 3195211) (lf 999903581619609754)) (node (lf 8560081976655523119240) (lf 139103053766869) (lf 92369446043676) (lf 8560081976655523119240))) (node (node (lf 84122371432583) (lf 12685107355) (lf 62129722662957) (lf 16644595832)) (node (lf 1253401) (lf 1026937276495052932) (lf 210014103650366) (lf 1253401)) (node (lf 15100813471) (lf 1744981) (lf 3440993) (lf 15100813471)) (node (lf 15906250925) (lf 123710025195735) (lf 136350046027806) (lf 15906250925))) (node (node (lf 9961593105863934074886) (lf 16980091061) (lf 1080995317913600174) (lf 15772319828)) (node (lf 17044376608787) (lf 1794253) (lf 3260675) (lf 17044376608787)) (node (lf 55528894308389) (lf 118761685926086) (lf 3441023) (lf 55528894308389)) (node (lf 16040452263) (lf 141302345441489) (lf 1925155) (lf 16040452263)))) (node (node (node (lf 1597575) (lf 16174686353) (lf 130857454583974) (lf 138549740404776)) (node (lf 29139004465157) (lf 17248542881) (lf 991333) (lf 138553766936676)) (node (lf 121506840682637) (lf 5302181903) (lf 3522857) (lf 121506840682637)) (node (lf 11342766215) (lf 16846151899) (lf 10201137176) (lf 11342766215))) (node (node (lf 11208302727) (lf 1458342) (lf 136904835899561) (lf 14228676692)) (node (lf 117110136283269) (lf 1613893) (lf 1135045110511911098) (lf 117110136283269)) (node (lf 18144022470681) (lf 62127843385361) (lf 3359055) (lf 18144022470681)) (node (lf 10994736881380318609442) (lf 139103053717709) (lf 116558702215196) (lf 10994736881380318609442))) (node (node (lf 92919001325701) (lf 68723570860085) (lf 132507057823917) (lf 14362001480)) (node (lf 2214797333) (lf 14430101703) (lf 17249050873) (lf 2214797333)) (node (lf 10805780625) (lf 990910679573217476) (lf 3539297) (lf 10805780625)) (node (lf 15906349229) (lf 1008928926708908190) (lf 12080021539) (lf 15906349229))) (node (node (lf 927837190414786694) (lf 103915996946589) (lf 13577312605488242360368) (lf 123159664394326)) (node (lf 87421711769747) (lf 1925327) (lf 3547567) (lf 87421711769747)) (node (lf 99517145063557) (lf 136903762043093) (lf 85771570872336) (lf 99517145063557)) (node (lf 8781505959783715618958) (lf 9445746396616225063072) (lf 16643981347) (lf 8781505959783715618958)))) (node (node (node (lf 4630618117) (lf 12148170899) (lf 62129454227497) (lf 116560312827956)) (node (lf 117108257235091) (lf 140750240579760) (lf 1024085) (lf 16912449643)) (node (lf 8117414157133615939724) (lf 16040730831) (lf 3277117) (lf 8117414157133615939724)) (node (lf 3288670217) (lf 68725987057755) (lf 125354526933016) (lf 3288670217))) (node (node (lf 13356032135) (lf 8120606761) (lf 909419) (lf 15033983072)) (node (lf 17044108140563) (lf 55531042054213) (lf 1153060609606910172) (lf 17044108140563)) (node (lf 53328528793617) (lf 1080987069898670284) (lf 3424599) (lf 53328528793617)) (node (lf 1925295) (lf 9298167940976811278492) (lf 138548935098396) (lf 1925295))) (node (node (lf 95118293082253) (lf 12685107381) (lf 8855504637150434525356) (lf 1925192)) (node (lf 119307817394325) (lf 12101532530700077023300) (lf 141303956250849) (lf 119307817394325)) (node (lf 8264866511433774596240) (lf 990910679573102740) (lf 3457393) (lf 8264866511433774596240)) (node (lf 3154436111) (lf 12986944728738600452128) (lf 1597603) (lf 3154436111))) (node (node (lf 7674638256168252850316) (lf 1564735) (lf 9445818464107210014896) (lf 131955757547606)) (node (lf 120409073868947) (lf 6241755205) (lf 3522833) (lf 120409073868947)) (node (lf 125905692565637) (lf 136903762043033) (lf 9664266256) (lf 125905692565637)) (node (lf 62125695639569) (lf 1062977070778040516) (lf 98967321215016) (lf 62125695639569)))) (node (node (node (lf 11074084997) (lf 3557072917) (lf 16175145189) (lf 12080472116)) (node (lf 99516339658901) (lf 140750106263712) (lf 696373) (lf 138555109113976)) (node (lf 86441664369572614550798350) (lf 13893165199) (lf 3375433) (lf 86441664369572614550798350)) (node (lf 97318121808009) (lf 68725987057741) (lf 136349643374616) (lf 97318121808009))) (node (node (lf 22541666230281) (lf 4228358203) (lf 2056427) (lf 1925315)) (node (lf 47830433718279) (lf 125908377247941) (lf 1153060608667254972) (lf 47830433718279)) (node (lf 10805829789) (lf 14295916691) (lf 3359067) (lf 10805829789)) (node (lf 1417261) (lf 6510338127) (lf 13087522846) (lf 1417261))) (node (node (lf 918828891648401540) (lf 139100906021045) (lf 7584210991) (lf 117661971955796)) (node (lf 118757994471572) (lf 12101532530700077006856) (lf 1157563659344281824) (lf 118757994471572)) (node (lf 1368227) (lf 188022327394326) (lf 3219847) (lf 1368227)) (node (lf 12819243183) (lf 123710025212065) (lf 14362632278) (lf 12819243183))) (node (node (lf 12013707411) (lf 12819325087) (lf 2056419) (lf 15033262176)) (node (lf 981886983952621714) (lf 14027432077) (lf 3473689) (lf 981886983952621714)) (node (lf 8412526040113556504708) (lf 136904298930329) (lf 85772107743256) (lf 8412526040113556504708)) (node (lf 11879702673) (lf 1062977070777794724) (lf 116559507521576) (lf 11879702673))))) (node (node (node (node (lf 1335429) (lf 16174686381) (lf 130857454813382) (lf 15771959336)) (node (lf 29139004465171) (lf 12819341473) (lf 1728691) (lf 15772450916)) (node (lf 85837127663781805736230924) (lf 14832738445) (lf 3309863) (lf 85837127663781805736230924)) (node (lf 11745435815) (lf 14967087323) (lf 98966247473176) (lf 11745435815))) (node (node (lf 13221798021) (lf 103366241058964) (lf 16712016041) (lf 589891)) (node (lf 99516339626117) (lf 1630403) (lf 16712007896) (lf 99516339626117)) (node (lf 999903581619609742) (lf 62127843418185) (lf 3244363) (lf 999903581619609742)) (node (lf 1044928033423917192) (lf 139103322218709) (lf 98966515908636) (lf 1044928033423917192))) (node (node (lf 92918464454791) (lf 16845873339) (lf 62129722466349) (lf 16912449603)) (node (lf 1677910037) (lf 1630279) (lf 210014103650366) (lf 1677910037)) (node (lf 10805813401) (lf 1531274456545656852) (lf 3473761) (lf 10805813401)) (node (lf 12684992677) (lf 123710025162959) (lf 138549069316126) (lf 12684992677))) (node (node (lf 9961593105864873598982) (lf 12684992669) (lf 1974385) (lf 131955623329876)) (node (lf 32437673631771) (lf 1925325) (lf 3293443) (lf 32437673631771)) (node (lf 99517413531813) (lf 122060287959238) (lf 3473791) (lf 99517413531813)) (node (lf 12819226767) (lf 9445746397716005191888) (lf 1335403) (lf 12819226767)))) (node (node (node (lf 1335443) (lf 8855234388183685070992) (lf 130857051930790) (lf 12080144436)) (node (lf 46732801187861) (lf 12685025441) (lf 991317) (lf 16107044971)) (node (lf 6936696433977169445004) (lf 100949364644900102929432590) (lf 3244331) (lf 6936696433977169445004)) (node (lf 1433767) (lf 14967070875) (lf 116558433779736) (lf 1433767))) (node (node (lf 13355786375) (lf 1556646) (lf 136905372803241) (lf 14362001475)) (node (lf 6641530511650192507012) (lf 46734412161093) (lf 2072701) (lf 6641530511650192507012)) (node (lf 18144022470673) (lf 132505178595473) (lf 3391829) (lf 18144022470673)) (node (lf 1433773) (lf 139103053717661) (lf 117658213859356) (lf 1433773))) (node (node (lf 92919001391241) (lf 68723570810925) (lf 139104396091565) (lf 15033172040)) (node (lf 1677893641) (lf 14430036103) (lf 141304224686305) (lf 1677893641)) (node (lf 123705863905425) (lf 990910679573217428) (lf 3211631) (lf 123705863905425)) (node (lf 15906218125) (lf 1004422578034032798) (lf 12080930868) (lf 15906218125))) (node (node (lf 927837191354310790) (lf 139100905971885) (lf 13577312604388730732592) (lf 125358687682646)) (node (lf 102815008792731) (lf 1794243) (lf 3383707) (lf 102815008792731)) (node (lf 125906229469349) (lf 119311441764505) (lf 86871082516496) (lf 125906229469349)) (node (lf 1450033) (lf 1876195) (lf 16644333688) (lf 1450033)))) (node (node (node (lf 4630683653) (lf 1532083) (lf 57731139051561) (lf 117659824472116)) (node (lf 99516339626131) (lf 140750240579744) (lf 1024053) (lf 16913358972)) (node (lf 8117414157133615890572) (lf 14027448463) (lf 3211583) (lf 8117414157133615890572)) (node (lf 89464347790445215167578120) (lf 53332555816989) (lf 10201423896) (lf 89464347790445215167578120))) (node (node (lf 1122313) (lf 8120606745) (lf 1941739) (lf 15301640259)) (node (lf 47830433718291) (lf 46734143692805) (lf 1153060609606910140) (lf 47830433718291)) (node (lf 53328528777241) (lf 1080978823360118928) (lf 3473751) (lf 53328528777241)) (node (lf 1532067) (lf 1826911) (lf 10940039198) (lf 1532067))) (node (node (lf 112710479126669) (lf 12685107357) (lf 9298240007368015970476) (lf 16107044936)) (node (lf 119307280490633) (lf 12101424440460528091144) (lf 17249018097) (lf 119307280490633)) (node (lf 1335331) (lf 1761367) (lf 3482023) (lf 1335331)) (node (lf 7449600047) (lf 1585320401457348640) (lf 1335368) (lf 7449600047))) (node (node (lf 7674638256168252850312) (lf 4228341791) (lf 8892402629997261095088) (lf 136353804124246)) (node (lf 837756402579759250) (lf 14027432133) (lf 3277077) (lf 837756402579759250)) (node (lf 6641602578041397330052) (lf 136904298930389) (lf 116557896908816) (lf 6641602578041397330052)) (node (lf 11879702697) (lf 1062977070778040484) (lf 11274838056) (lf 11879702697)))) (node (node (node (lf 13221568645) (lf 103366241173668) (lf 16712016101) (lf 15772057652)) (node (lf 117108525703317) (lf 1597507) (lf 2039929) (lf 117108525703317)) (node (lf 86441664369572614550765582) (lf 14966972559) (lf 3424585) (lf 86441664369572614550765582)) (node (lf 128104447385737) (lf 68725987057693) (lf 138548666662936) (lf 128104447385737))) (node (node (lf 40133852274697) (lf 4228341787) (lf 1941613) (lf 16107044931)) (node (lf 47830836371475) (lf 125908377182341) (lf 25636487262) (lf 47830836371475)) (node (lf 10805829785) (lf 14698602707) (lf 3318163) (lf 10805829785)) (node (lf 4094042157) (lf 6510338079) (lf 10603790366) (lf 4094042157))) (node (node (lf 918828892453707908) (lf 139100906021021) (lf 13503521126143666798638) (lf 123159530176596)) (node (lf 118757524668552) (lf 12175328519692063703106) (lf 3195139) (lf 118757524668552)) (node (lf 1466531) (lf 1540282755446259734) (lf 3416479) (lf 1466531)) (node (lf 16040468655) (lf 141302345490593) (lf 15033720928) (lf 16040468655))) (node (node (lf 14161191059) (lf 1564847) (lf 2056403) (lf 15772418144)) (node (lf 1286173) (lf 14832738501) (lf 3522841) (lf 1286173)) (node (lf 1368103) (lf 1117015867454570708) (lf 86871619387416) (lf 1368103)) (node (lf 16174686383) (lf 15638225063) (lf 117659019165736) (lf 16174686383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7e022804b0025 0x172350c2110455 0x98c11046a38606 0x1a9e2b185328d4b) (w 0x7ac03646a98a3a 0x1ab624284088d57 0xd3c22480250585 0xcec25484b5069a)) (q (w 0x24c05080128d5f 0x1ace2b185608d63 0x3ee10c821701f5 0x9f613e82830375) (w 0xa0e32c837d0c9d 0x14062a1855f0a01 0x1502327c0a5069d 0x1ade2b086b58ac6))) (q (q (w 0x155c29b46b987b2 0x14be2af852e8d77 0x157e1ea83470a86 0x152235ac6b50a65) (w 0x1a1c0dd45498a96 0x1af60ad816702de 0x16b2061c4f90185 0x6ea27cc5a7014a)) (q (w 0x14041ed46bf8402 0x2942fa41038206 0x158c2a945018bfa 0x1b0e22484bc8d83) (w 0x14a2362c481096d 0x6b416f85130a7e 0x26c10a82208a53 0x1b2604d80128d8f)))) (q (q (q (w 0xa52365c30d06b1 0x99425c46cd8416 0x1b4613884b88d9f 0x1852369c4ab0375) (w 0x13e627c809d013e 0x88236ac3af069d 0x70c0dd46d78422 0x17bc32280128db3)) (q (w 0x1b7613882208db7 0x165236fc183045d 0x54430c46e18882 0xf7e1ef84b88dc7) (w 0x1b960ad815d034d 0xe42373c4870459 0x144c0d646e98952 0x1b0636085608a27))) (q (q (w 0x4a375c18d0351 0x8b22dbc5b70b7a 0x1b722dec15d02be 0x9ac14e46dd8422) (w 0x2b436446ed828e 0x1bbe20184a68d93 0x1bc60f081db0525 0x48c18c838f0795)) (q (w 0xeec1ac438f824e 0x4ac03b856a8de7 0x1bde2ad85348deb 0x151428fc55b0a3d) (w 0xf6437dc2db0df3 0xdc02086f48dfb 0x14742a082db07b2 0x1bd6020856a806f))))) (q (q (q (q (w 0x147401b82db040a 0x143c2ac84e08dff 0x14cc1ac45598002 0x6ec37f870189de) (w 0x1664163822b042e 0xfd437047038776 0x7bc22b82ad08de 0x154c01b86ff05aa)) (q (w 0xca423385990a3a 0x1c0a01bc41b0b3e 0x13bc2b084c304ea 0x574163841b006e) (w 0x115a01bc3290776 0x154e1fa83f90396 0x115c0e281cb0355 0x1b86256848888af))) (q (q (w 0x63c01b818b0b09 0xc4425182e1099a 0x163415382d1063a 0x16442018035080a) (w 0x6ea01bc6ef06da 0x166a377c25d04de 0x100c251803709ae 0x1bfe1088222806f)) (q (w 0x13bc381c5330de5 0x1c1e1c084a68e0b 0x6ea384c18f0375 0x130a12fc25f04e6) (w 0x13ac27442738d6e 0x13ae10a808289d3 0x88405380970025 0x163c24a859e8e17)))) (q (q (q (w 0x14e201bc4cd006e 0x25c36e45398a96 0x1c3e13a84c28e1b 0x1b72388c2170375) (w 0x100c25146dd814e 0xf6201bc0370e27 0xca41ed47158652 0x1c6635a83d68e2f)) (q (w 0x142e285854b0a45 0x9f227fc4ed09fd 0x4f414e829b04ce 0x8cc0c585fc8a47) (w 0x1384000454b8c2a 0xad430d44e189c6 0x1c4411544e38c26 0xb12388c15d031e))) (q (q (w 0x84410f471b804e 0x85c12484888e3b 0x63c0ae81bb0e22 0x13b6276850c8e3f) (w 0x1882286c1870375 0x110630d844109ae 0x1c86194841b05b5 0xade15d82b70ca1)) (q (w 0x1c7215dc5590359 0x1c7c144855982e6 0x1be41ed471f8d42 0x1c9619482d48e47) (w 0x17ea287c50f0359 0x105c34447278316 0x1cae14086a08e53 0xb7a396c2890d41)))))) (q (q (q (q (q (w 0x9540dd45278a4e 0x9b412d81ba8e5f 0x9b62ab855484b7 0x104c16a45558a8e) (w 0x8c1104731856a 0x1cd60e382208e67 0x148239bc4cd0945 0x100c39b47398aae)) (q (w 0x1cf622983f68e77 0x1a3239fc4d70945 0x129c1b0871f0932 0x183411986250946) (w 0x1a5c20284030316 0x1d0e14082928e83 0xdc24a873b0e81 0x84412d870a8e83))) (q (q (w 0x13f42ab85088e17 0x1d1e13a86a08e8b 0x1c2e0ae818f0e15 0xd1420183d10e0d) (w 0x1c6437947078e82 0x15041eb47198776 0x1d2615f83f88e83 0x1cba3a5c36d094d)) (q (w 0x71c1b682d105da 0x84437f84a70442 0x57415386c9031e 0x1d023a6c403006a) (w 0x16b42778137073e 0xb1c153870b0e06 0xeec3328037006a 0x1c1c39d874d0cd6)))) (q (q (q (w 0x1c7c249866089df 0x1994202865d06c2 0x19ac3898403094e 0x13bc383874d0e76) (w 0xdc383854b06c3 0x152e076811289df 0xe3a03ac20500e9 0x1ad41ec438f8502)) (q (w 0xd52381c3bb06be 0xeec2ff4707857e 0xcf410c84888e17 0x104c2a9861a8e27) (w 0x147416b82db055a 0x1c0c29980d10ac6 0xeec17082ed06be 0x3ea068c6210652))) (q (q (w 0xe3c1158129027a 0x2ec2dd81298502 0x185c30984d701a2 0xf442028403058e) (w 0xbac1b0873b006e 0x346166831d0632 0xbac0c581290b71 0x4a6166831d0632)) (q (w 0x4a216bc3d10176 0x182419483d90266 0x14cc2b185410316 0xf4416382d706be) (w 0x1c9c166870b0bfe 0x34411984d70316 0xde20184a3006e 0xdc153874b05a1))))) (q (q (q (q (w 0xde01a840309de 0x1bfc11081c70e5d 0x1ac410880d1831e 0x1a3415685528253) (w 0x106c28e873105aa 0x14cc34d85630652 0x196c30686f309ae 0x128c266866b0cf2)) (q (w 0xa9c16382d105c2 0xdd425342d5806a 0xdc0c582d505af 0x129a16ac403080a) (w 0xb5c168431d86f6 0xa9c18e82d505da 0xb5601b8403006a 0xce41b14361892e))) (q (q (w 0x1b60f1806c871f 0xb5e01b840305ad 0xb54202c4950c29 0x100c01b831d06c2) (w 0xd86130872e85ab 0xb44176815d0251 0xb5c153803705aa 0x9543844037806a)) (q (w 0x1b04235412984c2 0xb5622e81f1097e 0xd4216bc50b05b1 0x78c03742ed8672) (w 0x29c0e1817883c7 0x98c110821f053a 0xa042dd446b8296 0x1292277c0bb045e)))) (q (q (q (w 0x70c10f450b86e2 0x14ce0e284b70902 0x154e07380e90a51 0x188c360c2110459) (w 0x1c261bb84a48e07 0x1354251471f89b2 0xfbc20544d58846 0x15408b4727883e)) (q (w 0x1cee24c86148e5f 0x186c26c84a506ee 0x8cc393822d0422 0x1d0626c850a8e4f) (w 0x8e411987270e05 0x1c9e3a086168e07 0x14c433c83a1068d 0x14241f08557097a))) (q (q (w 0x65c14e85af056a 0x70c042846b0cde 0x8840e5817302c6 0x9ec1b081bb0e3a) (w 0x193402186a103c2 0x19cc1bb84110cba 0x136428584a50946 0x8440ae817f0326)) (q (w 0x14c6399871c8743 0xe8439345af8422 0x342326c7030466 0x346108869302ba) (w 0x57401181290e39 0x4a631180d10d26 0x452399c34106c9 0x3f4179814b0752))))))) (q (q (q (q (q (q (w 0xce419f83c70162 0x2c6399836506ce 0x2c41b584990cd1 0x1c740b981c90d16) (w 0xa0413d83610376 0x1a4c0ae86a103c2 0x31406881290c8a 0x100423d40b18c46)) (q (w 0x2c433b40d188f2 0x1c0c11c82330c9a 0x156c2b284c28163 0xf0c1ad80fd8a6a) (w 0x9d414085c50176 0x188c3508239022b 0x4a605882390466 0xf6021803d0ae9))) (q (q (w 0x18f4244807f0685 0x1bfc1b0843d05e2 0xd820e4c2110e3a 0x171a1d4c2650d2e) (w 0xf8406984bd0176 0x1a8414e82810256 0x16bc0bc81c30396 0x129404584950752)) (q (w 0x12642d8440189b2 0x14242ab84fd0802 0x10440bf8043032e 0x58c108841f08d6) (w 0x128c0c983ff0392 0x13642528377031e 0x34a200c15d06ae 0xf405d81970e8a)))) (q (q (q (w 0xa0409581530b7e 0x5e40e186a1053a 0x16ac1b0808b0b5e 0x10440bf84010caa) (w 0x58c108841f08d6 0x128c0c983ff0392 0x13642528377031e 0x1702200c15d06ae)) (q (w 0xa0409580d30176 0x155c350829d09fa 0x5e404285090386 0x10c2d78221032e) (w 0x1004332864b06c2 0xffc20f81c902c6 0x5740bf8193031e 0x128c208821106ae))) (q (q (w 0x72626c84a506ee 0x107c1bb873b0c35 0xffe26c84a3094a 0x100612b82670375) (w 0x11ae11981c907fd 0x2c638180b10252 0x6c41098179043d 0x1b040e483a08253)) (q (w 0x148435d835c8393 0xad416b819686bb 0x19a40b9868b082e 0x9ec0b186c90376) (w 0xd84350821f0442 0x1b040bf8035031e 0x1a4c10882a7058e 0xb5e02181c90bde))))) (q (q (q (q (w 0x11921d0c0350459 0x8e416b44fd8636 0x8e405881c90cb2 0xad41ae82d88393) (w 0xddc277861b0c2a 0x12942358411083e 0x2c416387270946 0x8cc0e4862309b2)) (q (w 0x72430980430472 0xfbc20440b18466 0xa7413f84008393 0x18c15d42d78536) (w 0x47c07380e500c2 0x103a030c12f0236 0x8b2031c459058e 0x142072c3650806))) (q (q (w 0x374116802d0036 0x136425240e781c2 0x372097c37d023f 0x129a00dc0e10036) (w 0x24c34f42bb883e 0x53e0a780e101ba 0xa5c14e820504f9 0x7b603581ec85b3)) (q (w 0x8821aec7470985 0x11ae25c84038902 0x163c277c4990b29 0x12942518377083e) (w 0x81c0dd450989b2 0xa5c14e827b04fe 0x14d60c782288a43 0x1426058812f0a11)))) (q (q (q (w 0x155e13f82110a69 0x160c2cc855b86c2 0x15d62ce82350b0e 0x161a2d5c27f0a69) (w 0x6ea2dfc2350aae 0x19560b9864d84f6 0x165234fc2110451 0x6ec38e8173091a)) (q (w 0x1c0e1f083628d77 0xd9c03f83a10025 0x166435d407f86c6 0x161c13d859d0b06) (w 0x16742ba85bf046a 0x167411a85870d42 0x1ac2058c5090162 0xbbc37045758322))) (q (q (w 0x1b5a2dfc2a90556 0x1a4c1b086450aea 0x112425b46bb83c2 0x10dc25b86968dc3) (w 0xa740e181bb087a 0x3820e1c3a90e3a 0x1ac41a1802d06e6 0xbc421d863d0912)) (q (w 0x122c0e14343887a 0x24c1a1463d82a2 0x16fc2ba4343814a 0x134c14486d70686) (w 0x1aec108827b0c7a 0x1b040a886a103c2 0xd0e0ee86d88513 0xa7411082270426)))))) (q (q (q (q (q (w 0x12bc26981c28aeb 0xd420e1c27f04f6 0x7c1fc45bf814a 0x1aee242821e8c7b) (w 0x236cc3390b7d 0x10416e44e989d2 0x1d160ff83608e4f 0xa5a144c5090511)) (q (w 0x1a7426982650386 0x1d360c8822c8387 0x9fc0dd84a50d25 0xa7414d825504c2) (w 0x7d40a785788e9f 0x136426d86450d32 0x1d3e0f781510e9e 0xa7414d827f06c1))) (q (q (w 0x19a424a81c28ea3 0x5443a7837d06f2 0x122c34b41c38512 0x1d3e14e875104ca) (w 0x122c0e1475382a2 0x7d40a7857a8eab 0x136c3aa86490d36 0xa240f7875309a6)) (q (w 0x1cb4110414f8386 0xc4116472d8422 0x1cb406b86b100ee 0x192434d81f50af6) (w 0x134c26d83e50eaa 0x8440e1814f0e9e 0x35e14481ef02a2 0x6ea0a7c1e50451)))) (q (q (q (w 0x70e137825d0aae 0x8ba12ec7350445 0x70c110428983b6 0xf8c068822c87cb) (w 0x7d40e5859b097a 0x9ec13f856b0376 0x1d4410f829502a6 0x16640f784d304ca)) (q (w 0x122c2cf40d18422 0x15ac0fa859a87c7 0x8e406883e28d63 0x1a6a068c0d70162) (w 0x199a2bdc57b03ea 0x1a622bbc57703ea 0x54c26d857903ea 0x136e0f78293052a))) (q (q (w 0x136a396c6930ab5 0x12643454115822a 0x6ec10f81730e6b 0x9fc108869304f6) (w 0xe8436444db89b6 0xdac19c822106ca 0x45433b84db0cd2 0x1cb4322859d0422)) (q (w 0xea424a8664822b 0x12542bd44db86c2 0x15dc0bc81cb097a 0x54c1f084d5083e) (w 0x136c2d7821f053a 0x47c251855706ee 0x64c108811509b2 0x34406b80b103de))))) (q (q (q (q (w 0xe9c1a740b18b7a 0x9fc144829a81a3 0x9a412c81bb01af 0x187c1e886e309a6) (w 0x189208ac0b1046a 0x2c408a811f8916 0x1c441174115846a 0x9a412c81ba8513)) (q (w 0xd94017801286ef 0x47a26dc4870432 0xde40738481096e 0x8140e2848f0c2a) (w 0xa5c13d827f0376 0xf443718193053a 0x45405882350c3e 0x39c269811e81cf))) (q (q (w 0xfea073c0b1046a 0x71425b411587de 0x16419980748aef 0x6ec17981e300a2) (w 0x9fc01683c5078e 0x8b403f828104f6 0x38400d84db0456 0x101a02cc37301ba)) (q (w 0x454345407587de 0x45624b869c80ff 0x188c34980d706ee 0x78e07380b102a2) (w 0xeac059800b00a1 0x7140c984bd074e 0xa5c13d81bb040a 0x78c14e869301ae)))) (q (q (q (w 0x54407080dd0036 0x188c08a80e70162 0x1fa005c0e70162 0x147416e82ad056a) (w 0xcb426185610ac6 0xa0c334841b0082 0x7142bc800b06f2 0x17140dd83c3040a)) (q (w 0xa0413d83430d32 0xa7414b852104ea 0x35c34983d103c6 0x452005c0e702a2) (w 0x2c4311800b09a6 0x16433b400b81ce 0x1a4c32281510016 0x1412005c0e70326))) (q (q (w 0x4bc00540598a36 0x161c11c86228017 0x8d4119859c80ff 0xffc03fc07f0167) (w 0x1fa073c0b10016 0x1ac400580b109aa 0x2c403f850902a6 0x78e00580e70466)) (q (w 0x9fc1bb84970b3d 0x16640f1829b053a 0x1fc26c850903de 0x39c00582330162) (w 0x17bc09785828017 0x2c2e782350466 0x1d14290400b8162 0x10dc25b40b18ea2)))))))) (q (q (q (q (q (q (q (w 0xa5c11085750902 0xc8435540e784ca 0xa0e01086a283c7 0x12b2018c03100d9) (w 0xa9c168406d887a 0xb0615282c085a3 0xb12161c2a50585 0x10e423242c5854a)) (q (w 0xcce21b84548643 0x5da0bcc15b02f1 0x56c0bd417782b6 0x5f60ad817c82f7) (w 0x1b621b9c2a50e35 0x56c1a143ab86de 0xffe21c84fc8687 0x60222ac09d0d49))) (q (q (w 0x10d422f415982b2 0x117e13785328303 0x4a222bc43708ad 0x50c16c4129836e) (w 0x119617786ae85b3 0x2256c3c10d95 0x137c00044d589ce 0x6272800089b7)) (q (w 0xb7a0d6c5110359 0x14ac16f44df8a4a 0xc3e296830e85bf 0xc3a1c2c53d0709) (w 0x158c1c2430f8ac6 0x139628d8502870b 0x136a273c51b09e9 0x157426f44db8aba)))) (q (q (q (w 0x62a8800089bf 0x13ca0d6c5510359 0x14fc26a44f38a7e 0xba6174801289ab) (w 0x4a154c2a90025 0x174400942a5854a 0xa7e14f801289eb 0x4a153c2a70025)) (q (w 0xb8c00942ab8556 0xbbe177801285c7 0x4a27ec5f90025 0x18a400945038c72) (w 0x142631680128a0b 0x4a288c6490025 0x18c4009451b8c82 0x14ae2c580128a4b))) (q (q (w 0x4a296c6350025 0x16a400945338c22 0x4600882f28027 0xbca29ec5d505e5) (w 0x3417940098012 0xbce2f4853c801b 0xa7a27ac15709e9 0x584155429f8ba6)) (q (w 0x13f62e584fc8557 0x1412281c5e30a05 0x176c28445058bae 0x14462f985108a13) (w 0x149228dc5eb0a35 0x160c29545258bba 0x14b62ef852c8a57 0x4a299c5cf0a65))))) (q (q (q (q (w 0xb9423240138b46 0x97400e817888cb 0x4436d453d8446 0x14fe3498009001a) (w 0x12e22a8c18b0815 0x88a2aec333039a 0x88a2b0c16f042a 0x624154416d82da)) (q (w 0x157425a41898dce 0x1234248861a8abb 0x7f4102864c8ac7 0xa6a2bac29d052e) (w 0xddc0fe857b84fe 0x79c039458b8aea 0x8c10f45a383ba 0x6ec094c1290426))) (q (q (w 0xa7414b845f03ba 0xca416e40e781ce 0x174639182dc8b53 0xc142eac1cb0665) (w 0x12e40e286d28baf 0xdb425245e3897a 0x39e13280e68bd3 0x88401181cb02f1)) (q (w 0x12f425c8481043e 0x84c09482208bd7 0x8140fe81ba8253 0xee61dc84c28bf3) (w 0x17bc34985f90af1 0x18a635b83d68c23 0x1712316c2810455 0x12ac25c46318e56)))) (q (q (q (w 0x600084f68c6b 0x130a27bc30300bd 0x84161427784ee 0xa140f643038606) (w 0x6000809083db 0x1c72048c2650dad 0x1ec000428584ca 0x1ee01382a48003)) (q (w 0x24008800d0a05 0x9942f983a88c73 0x1ee0ad807a8753 0x19061a882ff0769) (w 0x1916231818f0811 0x44004800d0a49 0xa0414a45258ce6 0x193637c82dc8c93))) (q (q (w 0x1bec1ed467387b2 0x4a6123812887b7 0xd3c1a882ff0585 0x1a8e002809b048f) (w 0x130a352c4ab096d 0x2416146298c52 0x1aae1a7835105fe 0x1bfa357c41b0e51)) (q (w 0x7fc0dd46c9815a 0x56c10f46cb840e 0xb3c1b246d382be 0x12042eb84b68db3) (w 0x193632683d28baf 0x26c05580ad0025 0x1be61a082a88dc7 0x1ade1eb86b7097d)))))) (q (q (q (q (q (w 0x96e055825b0441 0xb0a112c34b0449 0x60c114434b8602 0x1c461ba84a48df7) (w 0xf6238dc0a50441 0x1292391c13b0656 0xf741ef47298996 0x15d422f820e87bb)) (q (w 0x994058875101ae 0x5442e5860709a6 0xf7e1be872881af 0x15ea396c4490969) (w 0x148412c83770d96 0x1d16248860a8a43 0x35e06b85f507be 0x18323a7c02702f1))) (q (q (w 0xa5a3a8c0d7092a 0x122c30647538502 0x1c7c30580d70eab 0x183206bc7510bfa) (w 0x37a3a8c4cd092e 0x16e2016c22d005a 0x1ad41ad4757877e 0x12923acc3d70d6b)) (q (w 0x133425247518ea2 0x1d323aec60d0eb7 0x1d443a2475f8902 0x148626885208e8b) (w 0x3723a8c49d0bf9 0x27604e8761828e 0x17f23b1c48f0bf9 0x182c3ae8765892a)))) (q (q (q (w 0x181c0e1475d8ec6 0x70e3a285f50b96 0x16fc0e583f30e9d 0x89c2408487096e) (w 0x1d7405281c30442 0x1b5a0e1c7450bea 0x17d43ae874f814a 0xb403d47678e8a)) (q (w 0xd54243833d0446 0x70c3b384b30c9e 0x1d142fa875d014a 0x88414880dc805b) (w 0x5e20e1c0a5090e 0x88c12e848907e2 0xa4411344b38422 0x12cc00f802701c6))) (q (q (w 0x193c17f83b50712 0x35c04e81c30b7e 0x1d142fa875d014a 0xb43aa409d805a) (w 0xb604e84a50c16 0x276111825d02f1 0x8aa0e1c4530975 0x172c30385f9042e)) (q (w 0x12ea148c1470526 0x12041078389838a 0x1b5c24885f4841f 0x9ac24785fd013e) (w 0x13342f182d68967 0x181c13f84b30c16 0x12ce13581470b96 0xa4c148820f0455))))) (q (q (q (q (w 0x8ba107c14704d6 0x51c135820f0de2 0x182a107c4670966 0xa5c2668291891e) (w 0xebc2fe826b028e 0x9cc1e944b3841e 0x9d414085b9077e 0xca410783930966)) (q (w 0x83e06b86010bf6 0xefc098827307b1 0xca413a82810b72 0x17d428080908967) (w 0xdec280c60b0922 0x12742fa464f868a 0x12cc32785fd0d42 0x17ec016820f0b4a))) (q (q (w 0x1d92107c0d70c02 0x83c306802d06f6 0x193e245860a8967 0x83e107860d0966) (w 0xcac30182b50abd 0x10a42fa839b011e 0x128c04885a50ae2 0x4ac06a8147029a)) (q (w 0x1c2c24a860d0a42 0xdd41bd84d70bfa 0x1404047c5cb0c0e 0x182c1bf8755068a) (w 0x17ec1078609011e 0xdfe06b8601005a 0x23c305836f0ec5 0x17ec107837f0c12)))) (q (q (q (w 0xb606b8601005a 0x128a047c6a706b5 0xdc20440d78846 0x132406b420f880e) (w 0xdfe1f783f681af 0xfd2214c4290945 0x53a259c41f07de 0xce41b2414f83d2)) (q (w 0x95c2fc85228993 0x148e1c986288a03 0x6ec0b9848d0c05 0xa14350827f04f6) (w 0x8dc2fa85cb0c0e 0x182c3aa802d0b0a 0x107c1f7820e8abf 0x1d1622c86030de3))) (q (q (w 0x1ada3aec4590de1 0x1d162af84930e8a 0x13343b1c41f0945 0xd1c067864c8ecb) (w 0x31c3ac4347856a 0x75c11f82788ecf 0x149c1dc83850d6e 0x2f416484e10a32)) (q (w 0x34c1ed80bb016e 0x1504359854d09fe 0xb4c1af41d787ae 0xae415881d70196) (w 0x1d9c1eb85410d4e 0x1934065875883af 0x17f42f485ff03ae 0x17ec3048329068e))))))) (q (q (q (q (q (q (w 0x180c25184110846 0x1d1430684cd0eca 0x17241eb85430a5e 0xb42c286050bee) (w 0x13342f441d78abe 0x1334249860c847f 0x17f2169c55f0bd2 0xd6c2ff82d30932)) (q (w 0x19cc2a080cb0d4e 0xb42c2832907b2 0x32c21186088197 0x13a2169c55f0822) (w 0xb7c1ad80b7017a 0x12f40e2829485bf 0x169413a826b0512 0xe4c30383970772))) (q (q (w 0xb24256830e868f 0x1832187c6a708b6 0xc3c16f8395068e 0xf642a086a70d66) (w 0x17fc21186090652 0x18142fb85c90bd2 0xbd42af802d0b0a 0xad42fe82b903ae)) (q (w 0xc3c16f434785a6 0xf642ff85410d4e 0xd341ca83290672 0x135c250860d0c12) (w 0xae42fe8347099a 0xb4c15682f5056a 0x161430285f70b92 0x75c1c9855f005a)))) (q (q (q (w 0xc3c1ce82de856b 0x104c06583950572 0x135c30686090652 0x172435384a3099a) (w 0xb42c286050bee 0x32e15a81d70abe 0xf64194873f0c11 0xad42af80cb0a82)) (q (w 0xe6439b860c8197 0x32c2ff874b0bfa 0x32e0eb855f056a 0x1acc0ebc75d097d) (w 0x182419483d90a82 0x32c301876309ae 0x180a065c5fb0abe 0x157c266860d0926))) (q (q (w 0x159437b835a856b 0x1d2c2ff84bf05a7 0x161406580c9083e 0x157c15a875d005a) (w 0x133430684950bfa 0x140416c42b58abe 0x15c409b85a5056a 0x32c09985b90276)) (q (w 0x181c2e5802d0b0a 0x50c2fc82928197 0xefc39585b8856b 0xbd6140875685b3) (w 0x8bc243803706d1 0xbd438583478456 0x17d217ac0cb076e 0xbd4305823705b2))))) (q (q (q (q (w 0x32e01685850196 0xb662e586070ab5 0x169401f808b01a5 0x4ac0a9814b0ae2) (w 0x32c300802d0b0a 0x13ec1e1808e8117 0x18040a2808b0b72 0xd0c05d829d0196)) (q (w 0x1a84140827b0b72 0x142c2ff85fb0e3a 0xb42c2860709b2 0xa4416c80cb0c02) (w 0x147416d408b8bfa 0xbd61d384bc8523 0x72c38f860b0eaa 0x1c7413f827b0376))) (q (q (w 0x22c16c85cb0c0e 0x22e35080cb0c02 0x134c26c864f0c19 0x22e06586010116) (w 0x1d420a9c1530b15 0x8dc30584d90e12 0xb42c2808b0bea 0x8b2016c0cb0c02)) (q (w 0x941a7408b8316 0x85403d40cb869a 0x1ee1a982270442 0x1cc4262875d0c6d) (w 0x49a16cc7390ad2 0x106439241eb83d6 0x89a1a1c2a10546 0x1c1428e435f82de)))) (q (q (q (w 0x12860e5817687b7 0x12e2256c26b0979 0xebc25d44e984d6 0x140613484b689f7) (w 0x142e1b1831906c9 0x1d6a28cc36d06c5 0x13c06d452f86f6 0xd3c17f83508a87)) (q (w 0x157e320834e8ab7 0x1c922b2c4930c6d 0x1462150c2a10546 0xa8c37945198672) (w 0x162e02481a88ae3 0x11ea2d2c27d0525 0x112435245b98416 0x17a61f783f88b97))) (q (q (w 0x12d22fdc3c50dd1 0xbec1a685ff88fe 0x5041e7460985ee 0xa7e04a829e8283) (w 0x14dc29c832905b1 0xdec1ac86270c56 0x131216cc3bb0546 0x28c14f43cf8d72)) (q (w 0x14e619f8362853f 0x8b22b0c0930ac1 0x12841fa46418432 0x69a250c48307f2) (w 0x123c315464f8316 0x1ade248860e8d4b 0x183c10880a507c9 0x18ac24584910c8e)))))) (q (q (q (q (q (w 0x190c31d85d3091e 0x9d416c43e58576 0x72c23882890c7e 0x18cc31784a3041e) (w 0xdd420f84b307f2 0xfbc1f2863b06fa 0x1bcc1dd80fc85b3 0xdbc35240fd8546)) (q (w 0x190c1f280fd0c5e 0xde435240fd85b2 0xa2413a80fd0c66 0xb6432183e50c76) (w 0xfbc1fa83f90396 0x1bcc354834281fb 0xde41b786330c5e 0x18fc31386a50546))) (q (q (w 0xb6432180fd083a 0x135c31f40fd87ca 0x104c1ed82a085b3 0x3f431386370546) (w 0xf6e1bd84a48687 0xc741f2c4990c55 0x18fc24686430846 0xd0e07e86370686)) (q (w 0xd0c317836f05d9 0x12ce1c383cc894b 0x8bc070834d0242 0x129414f8035005e) (w 0xce41b183650632 0xd0c31783d106de 0x48601b8364806b 0xd407e83e50c6d)))) (q (q (q (w 0x4be0978632806b 0x12343214035806a 0xd607e8637006a 0x22a07ec3a70699) (w 0x294111429f8422 0x7c01280de8687 0xf9617283cc804b 0xaec252c48b0c85)) (q (w 0x1a941bd84a48d4b 0x5bc1a144a58aca 0x29404843438422 0x129432386b70acb) (w 0x1a9429786428d4b 0xc72252c4a50c8e 0xaec16246a5884e 0x129401a86a9804a))) (q (q (w 0x191c06b863e8d6f 0xdf431984950542 0x15c409742a18d6e 0x1294150862a825f) (w 0x189c09785370e72 0x18bc1ba86a8825f 0x4be2528035025e 0x7c150c64f0bed)) (q (w 0x18dc1628373082e 0x4bc3138411006a 0x106c15042c5894a 0x9c1fb84710c7e) (w 0xa861f78411003e 0x8bc10b81e90375 0x174c0c5816b045a 0x106c16c43738c76))))) (q (q (q (q (w 0xc041fb83730bee 0xfbc25182a10582 0x18cc31382c50de2 0x4bc20886b706fa) (w 0x190a01ac4a5006a 0x12943158035091e 0x240088508806b 0x1422097c665001a)) (q (w 0x1be2150c0930142 0xb061b38363059e 0x84e0b78213043d 0x5da162c1f70d7d) (w 0xfbc2a842d9804e 0x844055822286cf 0x34008852a86e7 0x13aa238c5990012))) (q (q (w 0x17ea252c33d0136 0xf62275c3a3067e 0xd9a29bc32b026a 0x12642ec43678842) (w 0x8842d784f50136 0x55c2f285570dde 0x8b40c885e10422 0x1bbc10f86550422)) (q (w 0x8442f281570aae 0x124c2f044f58d42 0x17940ab83608ae3 0x5cc2b845d38aae) (w 0x55c350827b0376 0x174c10f85e50aae 0x55e27a85f10422 0x5b227ac37b0b7d)))) (q (q (q (w 0x63c0e4416d815a 0x12fe1dd84be8393 0x17322b8c13f0b49 0xb422d2c157092e) (w 0x1d822dfc4090636 0x16fc2a845d386f6 0x1796211873e8bc3 0x172621382330b91)) (q (w 0x17322fbc18b045d 0xd9a2fdc157093a 0x13642514627858e 0x73c199462f884e) (w 0xeec1e943098612 0x109c25146338652 0x169439b85f08c77 0x17ec29785d88c7f))) (q (q (w 0x16022d2c5a50be2 0x55c2e685a50b92 0xc4c1f645818c7e 0x55c24885cc8627) (w 0x128a0abc5810bda 0x8ba217c4d7085e 0xd42c4458184fe 0xa8605282a0806b)) (q (w 0x11922c4c2f90c11 0x134c0a94465874a 0xc3e1e0830e82a7 0xc3a1e0c33d0d45) (w 0x59c142430f864a 0x9c420186d08b4b 0x1632201c3af0156 0x45a01ec03d0dea))))))))) (q (q (q (q (q (q (q (q (w 0xc0425e43098612 0x14f402482a88b93 0x14f60ad8487003a 0x173611c85650b29) (w 0x18e22ecc3bb06b5 0x9bc25e45ed8d0e 0x8440b645f1889e 0xde40a880e282db)) (q (w 0x18261da83528bf7 0x18e617182ef054a 0x1a4a31fc2c306a5 0xd841d486478916) (w 0x36c14781a1030a 0x57c24386390092 0x2942b0816f0446 0x98c132837b02da))) (q (q (w 0xa3c0c681a08c9f 0x85431c804901b6 0x294111815f090e 0x1956131826502da) (w 0x9941bd86470d2d 0x18e40c2822e8c8f 0xd8413182650312 0x19540ad816d0c8e)) (q (w 0x62605280db050e 0x3e4172838b0c7d 0x62407cc33d094a 0x5b405280db027e) (w 0x626327826304aa 0x56c052853d0c71 0x14f616186088717 0x7aa304c26509b9)))) (q (q (q (w 0x18240f5c4770796 0xb8414d830505f2 0xbdc0f584dc85f3 0xb8417c83530602) (w 0x3c413e829b0a7a 0xe2c19e84a501f2 0x62406c819f0092 0x56c3238361058a)) (q (w 0x954131864f0caa 0x5b4052826104ca 0x29436b837b06de 0x3c60c281a081b3) (w 0x5b40d4858b0715 0x3e60b7826304ca 0x38e147819d01c5 0x38c0b783c101f1))) (q (q (w 0x6ea071c0a501b2 0xbc402482c501e2 0x121c10a855f0c72 0x99412a826302be) (w 0x294113822304c2 0x37a078c0d902da 0x36405280f10336 0x38c0cf80de81f3)) (q (w 0x36407880f90e9e 0x4e42d040a5814a 0x4d42b640d98ade 0xfa206cc0d90262) (w 0xdac07e40df8626 0x157422984b481c7 0x3e6241835281e3 0x154a030c15700c1))))) (q (q (q (q (w 0x55c26d416d82ae 0x6260ab84e0830b 0x144a0cdc15709a9 0x55c287419d82ae) (w 0x6b60ab81ac833f 0x20f5c1570a51 0x55c16f400182ae 0x16741b7867682af)) (q (w 0xdb41bd8590842b 0x62c0164215842a 0x19741ba858e8447 0x98e356822c84ab) (w 0xa608d80290239 0x129a08dc19b0339 0x85412a42df884e 0x10842044255893e))) (q (q (w 0x1a6217bc3ef0316 0x1ca217cc6590652 0xca4236431386e2 0x24006852c8717) (w 0xd8a1e5c67f0022 0xbfc2e443e98682 0x6a400e81a285ff 0x120e24084b488ef)) (q (w 0x45a03fc07f0059 0x14320e6c1cf039a 0x14c03941cf82ba 0x30a252c04b0bf2) (w 0xb3c20540c3830a 0x74c0c044d5831a 0x74e24986968303 0x1a4a017c02f05a1)))) (q (q (q (w 0x10f425b42d18922 0x8e430344db886e 0x1a5c1d484da89c3 0x28c2fd43a9836a) (w 0xfdc16c83f48a1b 0x143e005802c85b3 0x12ea06ec09501b9 0x1a5c1d484d30766)) (q (w 0x10dc17882e7087a 0x38e19c80e28a27 0x14a61d383390195 0x10e426c820f0cfd) (w 0xeca107c4a30876 0xbc417383db06fa 0xb9c119859885cf 0x12d4135875b0c3e))) (q (q (w 0x10f434b83a909b6 0x83c2138607086e 0x83c20f86870926 0xb9c26681d285cf) (w 0x74e107841f0d0e 0x83e222844303d5 0x1662173c04305b9 0xbc60e9869309c2)) (q (w 0x1af21bec45d033d 0x8dc30f8285091a 0xbc40dc81b50d2e 0x122c2cc81d30d26) (w 0xa6a0dac1d30d26 0x2a438341b98502 0x159422a85128153 0x8440da84af04ca)))))) (q (q (q (q (q (w 0xb460e982d0836b 0x1a4c24581b50d2d 0x6d6168861f03a6 0xf4a0e0c1c108dd) (w 0xa042fb41d38652 0xbc61b7838e85a3 0xe3e05380970a05 0x14521d4c4690d1d)) (q (w 0x11ba0d6c253035a 0x64420542538d62 0xf4e38782968767 0x6ea1edc70f0455) (w 0x8b413d827f02ba 0x103a21bc1b50456 0x2442c3443988c6 0x8f611e84c28877))) (q (q (w 0x10f60f981f1033d 0xfd2231c47d07e9 0x6ea234c3ef083a 0x6d413e41bb836a) (w 0xa260da828884fb 0xd8212fc1b504bd 0x6d42004361836a 0xb5e0da82d68803)) (q (w 0xdda058c1b50161 0x6d43774377836a 0x260da800889b3 0x15d2073c1b501cd) (w 0x6d42f144db836a 0x144e0da85f889c3 0x42006c1b50019 0x6d43554011836a)))) (q (q (q (w 0x96e0da825a8a2b 0x1482296c1b50d95 0x6d415a4521836a 0x54e0da8152856b) (w 0x15c2162c1b50589 0x6d4252453d836a 0x6d60da81ce894b 0x39a0e7c0090a65)) (q (w 0x157e13285538da6 0x73e008800d039d 0x15b60b5844d07ed 0x15be13e82c50525) (w 0x6aa2b8c2590589 0xb1229ec53d02d6 0x15d614e829704f6 0x9641bb82c50af5))) (q (q (w 0x10842f4457b8aea 0x166622984b68b17 0x7ee0fd82030375 0x15d22d0c16f0e39) (w 0x6e22e4c14b04d6 0x3400941b98ae2 0x6ea009c0090022 0x12142a8427b84f6)) (q (w 0x10ec2cf45718116 0x3be077856e8877 0x82402e41138226 0x44c0878293060e) (w 0x17ca02ec0ef04fa 0x15d2077c15b050a 0x43e26981450372 0x99423541138b76))))) (q (q (q (q (w 0xc1e26985c88373 0xbda13dc27f04f5 0x14aa235c36707fe 0x57c045456f846e) (w 0x178e21285708b93 0x1cb4215844908c5 0x11dc0be81a288c7 0x82c268829482fb)) (q (w 0x17a611b859688ef 0x15d416b81f70801 0x56c37f85ce8aeb 0x109c2df840a8bef) (w 0x10261ff84088b7f 0x184a2aac55508d9 0x10da2fcc3d90652 0x1d6a2fdc21104ba))) (q (q (w 0x133431d46078702 0xbe01781a88c13 0xffc18d81bb0406 0x109c356855103d2) (w 0x8b410b8485045e 0x188c2e783570407 0x187e0c5848f053e 0xd5c101c18b0405)) (q (w 0x5ae0b5873c8c73 0xa4618782c90521 0x18ee224842b07ed 0x84c35d873d0375) (w 0x69c0d581db09b2 0xfb40a083e6834f 0x12d417082e505f6 0x1b940d341418aba)))) (q (q (q (w 0x7e40d141a782de 0x9ac2d341ab830e 0x7e60a5857483b7 0x18ec02680490555) (w 0x5bc2b0842b034e 0xc6c0fd802e834f 0x22c2f182170d5a 0x17cc31c402f8316)) (q (w 0xc6e24e861e8427 0xf9e0c5858108d5 0xd5c2b0c5c90405 0x56c0ae81a28aeb) (w 0x134c1dd86808b03 0x171410487428b93 0x4ac09d81330af2 0x34c01f86588bc7))) (q (q (w 0xfe1ad853b09fe 0x113c29dc27b0529 0x774270461f8416 0xcae195872683bb) (w 0xe121edc48107b5 0x104390463981d2 0x18fe24c861a8c77 0x6e411385d70441)) (q (w 0x107c25184230c7e 0x107c31f41b98946 0x128c0dc842384ca 0x39c1f085ea8373) (w 0x128c1c0841f04ca 0x161c2c183570eb6 0x107c2a9863e81cf 0x128c06a84230946))))))) (q (q (q (q (q (q (w 0xd140dc80e70eb6 0x356266849d0636 0x144a073c2330059 0x50c26d829b04b2) (w 0x143c30341438502 0x31418d8357068a 0xe1c0e740d581aa 0xa54227827c8373)) (q (w 0x4fc3a9431b896e 0x108e13d828887c3 0xe6c2d9455384d2 0x1504359835c8baf) (w 0x18fe1bb829886bb 0xb20fbc1f70529 0x16040174647846a 0x1b9416281a88b03))) (q (q (w 0x193e1058580858b 0x19561f7816b0845 0x8bc0f7817f032d 0x77c0e441ef8526) (w 0x77e204840a8393 0x1694204c27b0451 0x9ea332c2110316 0x60c0be467f8b4a)) (q (w 0x35424e862282fb 0x172c2964687891e 0x5cc13d86a08d27 0x1a1c39a82850bde) (w 0x8a206ac48f01aa 0x7ee0fd82430482 0x191425e844f0375 0x90625c847d0956)))) (q (q (q (w 0xa22121c41d06fd 0xec425a437f84fa 0x8427b43b188a2 0x12ae1b585288043) (w 0x1292061c0350185 0x10cc1074007800e 0x1296268861e841f 0xba148c3250521)) (q (w 0x4f402e402f884a 0x1ec001834a80bb 0x12ec243835307e6 0x89c1d782210902) (w 0x1c2203dc2710156 0x53400340ab8996 0x4f606b8620800f 0xb62017c357005d))) (q (q (w 0x71e1f78243038e 0x116411882750989 0xb1c205840d090a 0xeec35386b30de6) (w 0x136431a81ba8487 0xb6623e84b884e3 0xf62192c1e908d5 0xcf436a43f38aaa)) (q (w 0x50c2b9440d8132 0x4ee099813b0b76 0x1c41c581d900cd 0x50c278857303ea) (w 0x2ec05b85bb0312 0x13fc273826d01a6 0xb242a685470572 0x1bf41ec86730596))))) (q (q (q (q (w 0x10c20a85cf0c1e 0x1334309813b0652 0x4f430d85cf0776 0x2ac30c40b78466) (w 0x35405b80e70c2a 0x15f205bc02d0eca 0xa5c2b5826b0272 0x4ac2c182810286)) (q (w 0x15ac13584da8277 0x15fc09881350afa 0x4ee2c1812b0276 0x56403384f30a0d) (w 0x65c01581d5061a 0xf435880710c76 0x160c2bf81430ad6 0x4ec2cd83290836))) (q (q (w 0xf61d784ac8057 0x9dc0b68385041d 0xeb4238830b08ba 0x165c01a8393074a) (w 0x15f422184450d66 0x3542c7843f007a 0x83c1cb810480cf 0x1174125827702da)) (q (w 0x15f403384bd061e 0x10fc2228443007a 0x165c01a83f308de 0x153427280d50b1e) (w 0x151c13685410d66 0x19e19483bb07b2 0x6740cd80bf06b5 0x19cc16582b904ee)))) (q (q (q (w 0x6540f881f30dfa 0x1acc28f802b00ce 0x151427684e70d4e 0x4ec1ec854d0a82) (w 0x107c2ca81650776 0x166c2c9841b0652 0x35c055858d0946 0x16142cb858f099a)) (q (w 0x35405b80350b0e 0xa640fe84e080cf 0x19e033807e80e3 0x6ea05bc3bb07b5) (w 0x16f41bf4105831e 0xa5c0ee829c8287 0x65624f807e82b3 0x7561d283ad0a7d))) (q (q (w 0xeec0ecc6b507b1 0x7ce0c585e083bb 0x83e10584a508f5 0xbe214cc3290cb1) (w 0x17bc0ee8323041e 0xfbc0f9420f8c12 0x554162817d008e 0x9a412c8377051e)) (q (w 0x62c2bd820f04d6 0x182416886810bde 0xa640ee417d86ae 0x1a040be84d10d32) (w 0x126c345417d8c12 0x4cc0be842103bb 0x1a0416885c50176 0x1b7a0bec6090c46)))))) (q (q (q (q (q (w 0xfa0f9c377050e 0x15e405d83c3025a 0x43c0a985b30b8a 0x18242f7817d060e) (w 0x5c43a4403f80ce 0xa9c2a8410f87de 0xc9417b412d8556 0x83e35385d882fb)) (q (w 0x158a12cc4210ac5 0x19c2de82590caa 0x161a01fc03f051f 0x15842ce42998922) (w 0xd5c033803f051e 0x19e04c854a807f 0x8c2147c0ab0b1d 0xb16359870f0902))) (q (q (w 0xb2624184730d59 0xbcc00680110549 0x154215ec2bf057a 0xb6c15682c701f2) (w 0x9ec03840f985ba 0x9ac08b81cd0506 0x1c40a5838280e3 0x12e423f83530daa)) (q (w 0x16cc13583af007a 0xd5c11b85ef0cd2 0xfc044808501aa 0x150438a865880e3) (w 0x178c2e280bb011e 0x9ac073868105a2 0x8dc2d985c90d32 0x22403884d309a2)))) (q (q (q (w 0x44c30c4071807e 0x2262e783bb0786 0x1064196825901f1 0xe9c0a986130ae6) (w 0x17e430c40f98b9e 0x23c28e854101f2 0x185404280c7019e 0x1fc066808901aa)) (q (w 0x1c43108623007e 0x1fc2e7802e8113 0x1824017c0710112 0x195c20a865080e3) (w 0x1c407340898d5e 0xeec19481d880e3 0x5c20d82e6819b 0x2f42b080010bea))) (q (q (w 0xf642a2851f019a 0xeec30783570652 0x133413581588003 0xebc30980010256) (w 0x2ac30c85cf0b4e 0x83a000c0d50c2a 0xca41ec8541018e 0x186400081370776)) (q (w 0x184c06a86150156 0x1c401f802f027a 0x11b4223837c8003 0x149c21e832708de) (w 0x624060835a802f 0x16740008298805f 0x12442ce40718002 0x10fc0a48252817b))))) (q (q (q (q (w 0x166c135803d07a6 0x3361cb8638818f 0x234043802f002e 0xac06382770afa) (w 0x1acc187851f04da 0x151c27684e70d4e 0xf642a685410a8a 0x161420d84cd0276)) (q (w 0x161c01a821d0aea 0x164c19483bb0b2e 0x3542c780710156 0x1634000859b007e) (w 0xae03880d70002 0xd6262806306b1 0x12040be84d30281 0xde41d3808b045e))) (q (q (w 0xd5c01fc50f0316 0x124434040638056 0xfc30c406380c6 0xfe015835700c6) (w 0x1602031c06900e5 0x10940c5824103f6 0x3f2034c4cf074e 0x4417982a9054a)) (q (w 0x1194198800d0012 0xde41d383ed01be 0xac038c151099e 0x10943274087807e) (w 0x21c3408647018f 0x143a043c03f06ae 0x21c2e7861900d2 0xac2978357007e)))) (q (q (q (w 0xa740f0837680d3 0xcec1a640878536 0x4fc29040cf874a 0x112420e81c681f3) (w 0x5061ab80c68227 0x153c03080bf0309 0xb6c0c082b90596 0x147c0cb84c70656)) (q (w 0x59427680590d66 0x15342a0854502fe 0x1041ea840f0d16 0xc8c1888411083a) (w 0x118423c84750cb2 0xe4c0ea847d0616 0x6f422784bd096e 0x17bc14a827504f6))) (q (q (w 0x190c34883bb0262 0x9fc144406188ce 0x17bc2a9418186ee 0x81c1458288830b) (w 0x5342d9857900c2 0x6142f78521028e 0x31c30540618b8a 0x9c2030c35700c2)) (q (w 0x9942f882d90872 0x6160b3821e818f 0x6120e3c22507f5 0x1b3418d827d0902) (w 0x5e20f0c2650416 0x11e20fdc45f0d26 0x754227832f08c2 0xe8414a80c704f6)))))))) (q (q (q (q (q (q (q (w 0x55436d820d0322 0x844058809b015a 0x17bc1e885650122 0x7ea048c2650806) (w 0xa1410886490a62 0xd4a058c26503c2 0x2400682a9015e 0x114415e82f30022)) (q (w 0x7861d784e8818f 0x1cb423184a90579 0x12042ea84b683f7 0xeb41a48221044e) (w 0x81e3ad82650bd6 0x83630c86470d01 0x844142853102f1 0x8e42c9421d84ca))) (q (q (w 0x1b84240871b044b 0x99410f422784ca 0x18a0adc15b02be 0x54406f4045808a) (w 0xccc17a406386f2 0x15742408265030a 0x1141524185874e 0xddc010809503fa)) (q (w 0x3c40f0834f0196 0x12a419d80cf0972 0xfb42c483370a7e 0xe9c1bc815100c6) (w 0x13c403240218bde 0x31c2ff80fc808b 0xaa2031c3a7057a 0x11fc1d8800d05e6)))) (q (q (q (w 0x18c07e840d0152 0xdda031c3a7057a 0x534290406583fe 0x18642b282248153) (w 0x186c2e68602818f 0x1862067c647091a 0x3c632385930aca 0x1b0c2418269086d)) (q (w 0x99408940fd8892 0xf5c13a82728227 0x1484296812b052a 0x14b429d41e18b9e) (w 0x7840e386d302e6 0x172c23e84810776 0xe4c22481130dc2 0x3f6067864701fa))) (q (q (w 0x33c24f82270419 0xd6207ec0fd0c02 0x9940ed41138546 0x191c2e78180838f) (w 0x166a0c0c26504d2 0xa220edc6210aca 0x130c13a80b70b32 0xca41ec85410d66)) (q (w 0x8e40ed86130776 0x64411441db8aca 0x844295817304f6 0x10ec04d80ad050a) (w 0x76c03fc07f0b06 0x12bc323802d0472 0x60406780fd093e 0xf841d780d8815b))))) (q (q (q (q (w 0x366095815909b6 0x4ec06c86d30b9d 0x2b4323802d0472 0x191c06340ad8302) (w 0xd4a056c0ad0c02 0x45c27d847f0606 0xebc04f81470612 0x2fc01740c784d6)) (q (w 0x85c15a402f86b6 0xae42d440fd8456 0xa0407e413b8076 0x9dc017801681fb) (w 0xf4426880ac802f 0xafc0ba83fa815b 0x1c4c22981910a66 0x9d405b8289045e))) (q (q (w 0xf642a086b30986 0x191c31083290776 0x3f2056c3ef015a 0x16ec05bc37f04d2) (w 0x173c09c81310ae6 0x13ec3af805081fb 0x64211845300aa 0x13e41d7811701b6)) (q (w 0x4ac07e81c70b4e 0x35432385cf015a 0x159432380cf0c26 0x127c25780cf00fe) (w 0x66323802d0472 0xdda03fc4d10b71 0x2b629e81a9030e 0xf4400c80a50ac5)))) (q (q (q (w 0xeb424881ce819f 0x11d418a81fb074a 0x10ac268820b00fe 0x33c00c81a70892) (w 0x3f6248862080ff 0xf642a086270e01 0xf4405280fd0652 0x1fe03f80cf0032)) (q (w 0x71c1af85430ae5 0x4ac098813509f2 0x13c10480ac81fb 0x1742d340ad8842) (w 0x15cc09c84f9038e 0x1084087816b015a 0x3f42dd85cf07de 0x64248834301aa))) (q (q (w 0x184a02ec0cf00fe 0x17400c83d1014a 0x10d41d4405d8922 0xeec02e407f8866) (w 0x2b610d802a80bb 0x11da02ec05d0055 0xa12067c2650cfe 0xa7c00c40fd82de)) (q (w 0x28c250401980ba 0xddc14386fa80bb 0x56c2e74159890e 0x8e400c80f082b7) (w 0xfa078c0190c02 0x127c2c98141014a 0x201fc0f10032 0x3c401f80c50cca)))))) (q (q (q (q (q (w 0x1a2000c0190bbe 0x143c00040198032 0x86c0ad86648003 0x414f8018807f) (w 0x660c5869e8003 0xac31180f900c1 0x242030c0010bde 0x42f780610162)) (q (w 0x15040c882c480c3 0x72c1ec86db096e 0x874142812b0a62 0x157c1e082110776) (w 0xd5c015838304ca 0x1a0403086990652 0x5a034c0010cb2 0x147c136813b019a))) (q (q (w 0x151c35386b3061e 0x17141ec85410a8a 0x1a4432183e101b2 0xeec19484170bde) (w 0x31c2d985530002 0x182c34585ef00d2 0x196434080610d32 0x1d1c1dc40618002)) (q (w 0x150435386b302ae 0xa441ec82b10572 0x167402181370ce6 0xeec03d85b30aca) (w 0x1a2c20b86910c86 0x1a0434c83290c16 0xb2c06140698002 0xe1438c80e901d6)))) (q (q (q (w 0x171203dc3bb072e 0x4fc03d8017802e 0x31434886430256 0xc3c35986a70776) (w 0x7bc020861080f7 0xee400b40918526 0x1ec04882750502 0xddc10784230362)) (q (w 0x147c136818f0276 0x1a9c359830f0486 0x15042a2854709da 0x17bc34886430a9a) (w 0x15e200bc3bb082e 0x4c409c85c5016e 0xca42f7801707b2 0x1a0406385b30776))) (q (q (w 0x188c0b2802b0d32 0x10c403480010d16 0x134400086590c16 0x14bc015401780c2) (w 0x18606b84cd040e 0x1fa00bc50f002e 0x1a52034c68f0652 0x159430e407b8916)) (q (w 0x1ec24784910cc6 0x1fe1ba875a80f7 0xdd415d84930d09 0x1a42048c07f0d2a) (w 0x1d203dc09100f6 0x122c348407588c2 0x24633886950e82 0x134c11481990529))))) (q (q (q (q (w 0x84433f828504ca 0xc4c34882370c3a 0x165c04885e70a1e 0x1812048c67100f6) (w 0x29610882390116 0x1814342817d0031 0x135c347841b0826 0x6620884a30ca6)) (q (w 0x6432985e500d1 0x9d4260856704da 0x29434884350d42 0x187200cc67d0b2e) (w 0x1ec04880190bd2 0x39c30e40698ce2 0x125439b8694814b 0x294213874b0cc6))) (q (q (w 0x12cc06540a58d22 0x6403480a48163 0x19c403d85970122 0xd5402e834c8033) (w 0x1a620d838a80bb 0x185a03dc1b701ed 0x8dc30a4091846e 0x57c0b08488814b)) (q (w 0x30e0f984b8816f 0x12e203dc00f00f5 0x31e25480f7048a 0x33613d85350375) (w 0x35e22782690979 0x31c07a8081019a 0x54c17282eb066e 0xf141d183eb09d6)))) (q (q (q (w 0x144c31f408189a6 0xb24118406b80d6 0x1ac19b803103c6 0xa0409383690066) (w 0xcfc17282eb01e6 0xc427480808063 0x134c1f584eb0952 0x12a405b83c50746)) (q (w 0x30c2874031867e 0xc40a2814b00f6 0xe8c25484d309d6 0x134c03d80c28063) (w 0x143c0a283a30952 0x1ae0ac84b88067 0x1ee30a80d50c2d 0x2062c882370ced))) (q (q (w 0x143c03583dd0721 0xcc1d184a909a6 0xce2de850f03e6 0x1422035c28f0b39) (w 0x143a05bc00101aa 0x134c2ee80c38af6 0xaa018c0330062 0x12a41d186cf018a)) (q (w 0x82063c03109a6 0x134c2ce866900e2 0x841ef806a8043 0x8601880d5018e) (w 0x8400085db0185 0x134c019803101aa 0x134c25483a309d2 0xac01f850e8043))))))) (q (q (q (q (q (q (w 0x12ac05780d08063 0xbca019c33906d6 0x9ac0a582ff01be 0xdac0718033074e) (w 0x134c00785dd0bb6 0xd8c1e38062801f 0x19dc031c33906d6 0x164407e809080d7)) (q (w 0x134c07e806b00c6 0x2ac28780310042 0x2ac018808080c7 0x9c2035c0310c2e) (w 0x9942d2867f03ee 0xc426985dd00d6 0x612035c3a70a1e 0x3bc13280cf05fe))) (q (q (w 0x42038c4d3095e 0x8ac1e3828705fe 0x15ec019821907d2 0x38c038800f03f2) (w 0x134c031806b06d6 0x3e28780310042 0xfc18980a50cd1 0x143c007865d0b1e)) (q (w 0x1c0c25c400f8062 0x120424381f307ba 0x86269857b0116 0x3bc2e782370bdd) (w 0x8618984af0042 0x3c189848f0b39 0x182404040218042 0x3c06a829f0c2e)))) (q (q (q (w 0x574082400f8042 0x143a010c3ef081e 0x354097400f801e 0x16f406140318a4a) (w 0x3e007815109a6 0xce1de845b0989 0xfe1a082190105 0x8442fd874d0541)) (q (w 0x107c24d866080c7 0x98a035c0630c2a 0x6bc0c7828903d2 0x18c24b861480e3) (w 0x18c39b866a80c7 0x124c335406380d6 0x19841e8860700d7 0x197a040c06306ae))) (q (q (w 0x197a041c0810016 0x20c2fe80810c5e 0x7e00f84568103 0x630b800100f5) (w 0x20e2de84270259 0x22e15482a706c9 0x102c20381e50641 0x2961b683508123)) (q (w 0x2be10883610441 0x1424395849d0a65 0xd941b4836d079a 0xba415482a707a2) (w 0xf2a061c5bd05de 0xbbc17480c30e82 0x1b6a061c5bd05c6 0x99428880c30916))))) (q (q (q (q (w 0x8e42d084fc818f 0x17b428483ab0a56 0x1b6c063848d091e 0xa9417482e30186) (w 0x14ca063c5bd05de 0x30c36d80c70922 0xe7c37183528187 0x2c27e40c78726)) (q (w 0x840bc40cd8106 0x96c12e81b3029e 0x84400986e306e6 0x5c20f80908027) (w 0x2ec31685b68043 0x2142a684ff01a6 0xed406383530e2e 0x3fc09b80210a22))) (q (q (w 0xaac23382110026 0x20c27e8043054e 0xa9415484f50a56 0xf2c06185250a0a) (w 0xbbc17182e9019a 0x107c09440138b7a 0x844244809100da 0xaa415382ab08ce)) (q (w 0x30c00980310106 0x16f417482e305de 0x86352802a8027 0x24420f849b0a05) (w 0x14cc15382ab08ce 0x4e2de82e90026 0x149405b848b0a21 0xbbc17182e90186)))) (q (q (q (w 0x4c36d80318b7a 0x20e02386ea80db 0x1ca03ac2cd00e9 0x10a2039c079062e) (w 0x7f4200409189ae 0x30e1e48538816f 0x292063c3390149 0x9e19c80270046)) (q (w 0x62c0dd82490461 0x29632282190e26 0xd941c383190579 0x392066c3390582) (w 0x107c18e40cf8432 0x18941ab807b0056 0xac01080608057 0x86312835700f6))) (q (q (w 0xae03883ff04c5 0x186213818b0ae2 0x1892038c6090c49 0x138a068c467027a) (w 0x106c19485d10eca 0x18941cd80d10c42 0x1c42fa86130086 0x1852038c5a7026e)) (q (w 0x185c3128071047e 0x1fc2c340718042 0x8430b862500e2 0x32c1a5803c80e3) (w 0xdb419c83af069a 0x185c038873b099a 0x1d8c30d86250042 0x1892010c625099a)))))) (q (q (q (w 0x1c601086190626 0x189403880ab00f5 0x143a010c0210c32 0xc0400f40718c5e) (w 0x7e0b883f707f2 0x1ee31184050041 0x185c03d836d05bd 0x188c03886190776)) (q (w 0x1fe249802080f7 0x186c21683ef003d 0x10bc01084af00fe 0x2ae24a8020803f) (w 0x1acc24981d70c35 0x34601086330a82 0xae401c841305b9 0x147c0eb81570c36))) (w 0x151435386b3061e 0xca430e860f0a82 0x840688395073a 0x73))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139528365549494324),(3,6862968002277859770501),(4,119860593524869),(5,1843241),(6,119860593524871),(7,2072801),(8,119860593524883),(9,1121476580557750385),(11,1139536064345866327),(12,876630),(13,118757994471557),(15,1121495274604240948),(16,136901278269492),(18,118760477499525),(19,1121514519010779269),(20,86441664369572614550798343),(21,131956966219942),(22,1376296),(23,119998505593084561080967172),(24,80273342496889),(25,1720437186572705854),(26,115465034364048285077528638),(27,136902553690209),(28,58657236079693292034048798136591613977),(30,1153060608667197597),(31,118207835963539),(34,14610172612438741082118),(44,3547423),(46,4706086071084070274140598082797721),(48,16712073385),(49,136903425990740),(50,1139543209560907938),(51,66498779238544706425299091),(52,111225344864155832655675433),(53,138552693006420),(54,80273342496881),(56,2040033),(57,7637744768020833730696),(58,1085495068914802895),(61,810740849713078324),(63,136901278081076),(64,1121521665768611924),(65,1044931881915785351),(67,9445872473213246914720),(68,131956697014313),(69,7969961802832651796612),(71,227055460081686),(72,16712081637),(78,8412530547011919970436),(82,596757224971978623600200794259),(84,1139543207748771985),(85,136901277950004),(86,139098422173749),(87,99517480583316),(88,554664543184246700757000372357),(89,136349642825769),(91,851277647225004177),(94,136349642825752),(97,120411020517535),(99,1121514519011033236),(101,990910679573217413),(102,567043339114199705039322497156),(103,1049457474863251603),(104,5050765683879142168314351440175156),(106,16979255381),(107,1153060609002799277),(110,972894628239057043),(115,11274723353),(124,1139543207748821145),(125,119858781192347),(129,240188175866838092727716053004),(135,1044961021926908037),(137,188022797295683),(138,138555109081141),(141,262463237744553761983627837444),(143,138550545686580),(144,9187451444438462947425),(157,812122821762991257833175326725),(161,1409183),(182,2150128559605231334346751075393563),(187,810742502202318980),(189,1026919682362613892),(196,1787965337157812228),(202,98967322034297),(205,1823994134176776196),(206,1819512527466643500),(207,1783483730447679532),(213,1044931332160127121),(214,37480611392548597035008028),(218,102266125492391),(220,8228243265655498244148),(224,111225344837124888237309997),(225,9335178527112722612397),(228,127558718202031),(230,8744747577974843482260),(231,981897982156111924),(233,12987016787982040137801),(234,9335169515514951745656),(235,1720511962221912158),(236,3579091736498750619670),(238,136354743648309),(239,1080991469085769894),(245,262470492037476332793191841836),(246,8781442908838572581009),(257,136903560339618),(265,1135044006637437015),(266,977398225181523992),(273,1368104),(286,210013029638203),(291,8412688192243149996164),(298,1121515609998917656),(302,99517749108884),(303,1139514621251829917),(310,3481969),(315,210013029621791),(317,12819202210),(328,4169432582853663203336),(336,815235655193903188),(339,896305396087570564),(341,124804368744580),(346,7010609527005029589137),(347,125350030385157),(349,16711983320),(350,1031444175731146949),(353,125358017388676),(361,210562785665046),(362,4169450606599027941417),(363,1153018272503038109),(367,16711876777),(374,972895731307806868),(375,986377388634980484),(376,122060220833945),(391,1860048774350102601),(398,136904768659609),(419,1121518367435898977),(430,23690911838),(432,103915996954786),(435,15369552041),(443,139100905914530),(452,9335178522162772713645),(455,8412530535465772695652),(473,127558517047431),(487,4058720597062372016160),(493,25637642334),(496,140750106124441),(497,138548666638360),(498,1008928925903593630),(499,16108003497),(512,103915527094429),(516,97868078956706),(529,1409186),(535,16712081577),(539,1458348),(544,77682671415708311308050484),(554,99517748977817),(564,132506990715076),(607,210014103674967),(612,118761685950662),(618,1044959372793684103),(621,1153024869572804753),(623,14499618272979467206722),(626,3547421),(630,3547433),(631,125354526810136),(636,689132662241525788),(637,9335178530960543547549),(639,3547417),(640,1153060609606910125),(645,118761685926095),(646,1013427024415490181),(647,1843368),(649,102266460979345),(650,68916815471344631917691028),(652,136904097587413),(653,1080944183911415920),(655,3449161),(656,139104395477152),(657,995348850271567904),(664,103366241173637),(665,810728206269186100),(667,12986944728737324982289),(671,1117012568181407864),(676,3514721),(683,1482927),(684,125906699329709),(685,972894631594926228),(689,15302295673),(694,8892375604550803234985),(695,5608467797629438206005),(699,9445872513896586551469),(709,125907236102308),(721,7047444454062500708488),(725,1458351),(727,12617949317),(734,163),(735,9187496479882229366918),(745,1121513415740956820),(747,9150287688079015387221),(754,2040049),(763,10939957300),(765,1482900),(776,1116994974048518160),(788,436900847075967008),(790,1458335),(792,136351589531678),(793,12987016787981905879113),(798,8560320698771720708229),(800,1360019),(806,257520848090887012944982867976),(825,257520848090832965900827885576),(848,1556661),(851,3383639),(857,3383679),(858,194070111248406),(864,1482918),(866,1153060608666992819),(867,117110606307475),(868,117110136406149),(875,12617949332),(876,118761685926023),(877,1116972980930379896),(878,139100368904325),(883,1728678),(886,1153060604640207001),(899,8449599696438547349637),(902,139100368904339),(904,140754200223897),(910,12617949348),(913,12986944728737324933137),(917,1482911),(919,66497856833787026402869393),(921,118761685827731),(933,136904768676053),(934,1458311),(941,16980582616),(945,17181909221)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2668260,get4 s2668260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2668260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x6ac16183f10b7d 0x95c2008057036a 0x19c1a9811104ce 0x4c19e809901da) (w 0x15cc2dd82090106 0xf64391812b0266 0xe4c1cf85a70072 0xc7430b858701a2)) (q (w 0x173c05586150e96 0x7c21383290042 0x1864217862100f6 0x186a009c62300e2) (w 0x186a00fc07f0ec6 0x63c0f640578926 0x8ec28982b50802 0x12fc261845904f2))) (q (q (w 0x110416a82d30502 0xe7c2d3841b0b9e 0x8426b862101a2 0xb4c0eb40678b76) (w 0x4cc064851700ce 0x1c8c1ec84df0ae6 0x161c02180390522 0x17d420d861d0c1e)) (q (w 0x3441ca839d0652 0x186400f84d70c42 0x174a01cc02100e2 0x18542d3803909f2) (w 0x840688399073e 0x135c31080710c32 0xb3c264401f803e 0xdb415d80568073)))) (q (q (q (w 0x7c30b80ab0c2a 0xa041a3401f8042 0x185c1df85bb076e 0x1c430c801f0776) (w 0x4e30986230026 0x7e16b80b709b5 0xd8c285844b0371 0x174051817707fa)) (q (w 0x15e19c836f06a2 0x1f41b1838d0911 0xd3c066835080bb 0x1761f7833900ba) (w 0x19e15e844b08d1 0x43c299856d0149 0x1402e407189aa 0x1ee11c85f4800b))) (q (q (w 0x28c01185870b16 0xe429982bf06a2 0xe619c85cf000a 0x161a03ec6d90a65) (w 0x17d403e80950472 0xfd41fd84210046 0xaf42ad834d060a 0xfbc19c8039039e)) (q (w 0x65201cc3390a16 0xe61f3803906de 0xfbc01c841d00e1 0xaf41a840718b9e) (w 0xce41b7809500ba 0x1ee038807a80bb 0xaf402e86d905dd 0x17619c85cf057e))))) (q (q (q (q (w 0x1074234844d00ad 0x15c1b7805c80af 0x1d4038807b0b0e 0xe62b18039083a) (w 0x15e1df813307b1 0x1d202ec2e107c9 0x408f4071883a 0xe601c80128003)) (q (w 0xb0a009c49f0025 0x2e40c4405d80ba 0x1b428d4075816a 0x1f616783b280f7) (w 0x155c13d83610ab1 0x20e2de86a100ff 0x25e04b80a700f5 0x26630a848f0c45))) (q (q (w 0x29633480d50ced 0x21a003c1b1000d 0x105c09d408782ba 0xbe089802e814f) (w 0x13ea004c00900f5 0x18b42e340ab84be 0x18342f98202816b 0x2dc1b882de816f)) (q (w 0x2d205bc00b0c1a 0x123c34e40b98176 0x196a05bc0b70177 0x150434d83d90652) (w 0x2dc341835b0d4e 0x32409980b48193 0x2ec01082110172 0x8cc05b86830776)))) (q (q (q (w 0xd741eb40b58c1a 0xe6c31685c70262 0x8410884550b6a 0x2dc34183bb0176) (w 0x179405a859f093a 0x84c05d40218176 0x143c1c040218042 0x2d60c98345018a)) (q (w 0x2d411c875b0ced 0x26205ac4930cf2 0xe400040998026 0x600986230132) (w 0x168c03b82fd00bd 0x2009c1af03fa 0x994000403986c2 0x1de36c807a80bf))) (q (q (w 0x26633c80210cd5 0x48a05bc0e70b35 0x26205cc125063e 0x266253831d06ea) (w 0x167a031c0630b1d 0xac1b340998132 0x2015c41f0316 0x32604180bb81ce)) (q (w 0x20c00084970131 0x3243b184cd083e 0x2015c0910056 0xb540f54091892e) (w 0x326030850e8133 0xce412380950115 0x9405180c68117 0xdec01586d90116)))))) (q (q (q (q (q (w 0x1d3403640258672 0x84405080930117 0x33624c8666818f 0x16bc3a6807b0136) (w 0x16f42d580af06c2 0x199a068c2110d12 0x24206cc0d5002e 0x18406c869b01a2)) (q (w 0x16f401240918056 0x33e0678076804b 0x3440008025016d 0x24433a802b00c2) (w 0x960158689019a 0x24611784870241 0x190205bc0610059 0x1b9a066c733006e))) (q (q (w 0x1de03b806d0322 0x121c388828d0455 0x1dc00d803706ca 0xa343884037819a) (w 0x1dc00d8037045e 0x33a01bc025019a 0x1d2c28c850b0162 0x13bc03140b18672)) (q (w 0x32401580370162 0x126412a40378232 0xdd4015859506ae 0x124c2ca4037806e) (w 0x366395857e81a3 0x36606c80c70bf5 0x1d6c09f84970b8d 0xdd406680770036)))) (q (q (q (w 0x9401b80d90002 0x18b414080908037 0x12042bb829480ef 0x1334316828106ee) (w 0x50c0d780d10b3e 0xac01b801b0afe 0x1cac05d401b8b7a 0x1d40fa8044806f)) (q (w 0xa60cb811d0052 0x13b402c816d01a6 0x116c15c82b109fe 0xf3c339854d08ba) (w 0xefc02b81630b5a 0x5fc38e8085012e 0x98412e874d04ea 0x2ec10886a10d82))) (q (q (w 0x18ac2de8423037a 0xdb432580430652 0x22433085c10266 0x1264022c03706da) (w 0xd5c00c80b70036 0x1d60158061004a 0x16c422e816d0051 0xf3c019816301a6)) (q (w 0x5fc38e8085071e 0x98412e874d04ea 0x6f410886a10d82 0x4cc02183bf0c6e) (w 0x153402c84ed09fe 0xca402b85410d66 0xadc15780bb0ca2 0xca402181330ce6))))) (q (q (q (q (w 0x1d432885c3077e 0x940308037008a 0x22400d83570032 0x16f421180b70056) (w 0x1d6c24a868c8033 0x1ac330401b8932 0x1dc3ad80b10036 0x6601580c90032)) (q (w 0xd8200dc0270d91 0x9e10885af0b56 0x18a014c06101cd 0x1a32019c0d5002e) (w 0x126c3378033092e 0x64030802b0052 0x27404d808a8053 0xce2de8211004e))) (q (q (w 0x27406380b50b21 0x19bc32e8211004e 0x35424a8020806f 0x16f401980370102) (w 0x640148001005a 0x6601280610056 0x1b404d84950101 0x16ac05780270e9a)) (q (w 0x8633685bd0422 0x1a0c06a80170cbd 0x33a010c66d0042 0xdb419c874b0036) (w 0x197c24c867a8037 0x19ea00dc0210036 0x9400d80010936 0x64064802b00c2)))) (q (q (q (w 0x3400440198bca 0x261d283ad0022 0x2006c2bd0699 0x19414b40118a62) (w 0x1a84000401b8536 0x9626880d68043 0x2013c1670001 0x24c000402984c2)) (q (w 0xce05080008057 0x5ea01bc2110001 0x9bc00040438436 0x15e38e8000808b) (w 0x202cc6dd0001 0x1b5c00040618c62 0x196150800080c7 0x2035c70d0001))) (q (q (w 0x1fc000406d8d8e 0x1de041800080eb 0x19a2000c6c10001 0x6433b407f8032) (w 0x20e05187068103 0x5a00dc4d10035 0x133405e4017809e 0x160c1bb84bd010b)) (q (w 0x164c1df81310a46 0x12742c74089801e 0xf2045c58300ea 0x22c044857d010a) (w 0xa042bf827f04ea 0x160c13d845300ea 0x64246859c807b 0x16741f1803d0b2a))))))) (q (q (q (q (q (q (w 0x175c03f403d8032 0x64400040758032 0xe2032c06500ff 0xdc03185f70b56) (w 0x126024802c80c7 0xcc247807f0db5 0x18c03280630056 0xc5c037402b8032)) (q (w 0x6bc102800700f2 0x202003c04b029a 0xce1db83bb05e2 0x19a025c44f0a01) (w 0x52400f406385c2 0x19601b8408803f 0x4a001c003000d 0x804016400783ce))) (q (q (w 0x19e0b4802c8027 0xb2013c0270059 0x1084016406f8416 0x206212802c80ff) (w 0xb2027c04f0059 0x11c016404d809a 0x2160c1802c808f 0xb2044c18d0059)) (q (w 0x68c016408b82e2 0x24e0d0802c8123 0xb204bc1a90059 0x64c021402d834a) (w 0x1460c980508087 0x26e15582230815 0x26a04ec2350055 0x16f4153807b0102)))) (q (q (q (w 0x6436d407b813a 0x26c2b7807b0137 0x276111822e80f7 0x1904018c0310135) (w 0x134286401d803a 0x9d424280348143 0x1a9c111822f045a 0x12401840358d66)) (q (w 0x5408340af81c2 0x2d615f82ec8163 0x25a05bc2230001 0xa04bc2230102) (w 0x1bc376400380a6 0xe4042806480a7 0x28405740298052 0xe61bc815101ba))) (q (q (w 0x126024804d00f5 0x2013c02700ad 0x11401340018112 0x1160df81c0804f) (w 0x1cc0e882fb0669 0x14a026c05500f2 0x16f407c405389a2 0x196042837680af)) (q (w 0x1ce14984810711 0x1a622e81f100d1 0x26a03cc4810975 0x1ee19c80950db2) (w 0x18e03880630a7d 0x724045863d0059 0xfbc03e81df0136 0x1902016c22300fe))))) (q (q (q (q (w 0x452016c02d0446 0x32c03d400f801e 0xb601681dc80e3 0xa5203dc49d0cd1) (w 0x16f4140822f00ca 0x196016806f09a2 0x2440aa80470039 0x1bc11180970a42)) (q (w 0xb403285bd0102 0x224116401d822a 0x74401f80670062 0x42c08681090d8a) (w 0xa5413d8025089e 0x1bc13584d10a42 0x4542de801d005a 0xdda00ec00f0166))) (q (q (w 0x16f405440258b7a 0xfe2de8422805b 0x1200fc5bd003d 0x16f405540058b7a) (w 0x6e2de801a808f 0x32014c5bd0051 0xce428580c30012 0x16002809a801b)) (q (w 0xd8c00483cd0106 0x85419c86d90a16 0x8540068357018a 0xd5c00e80c50cd2) (w 0x240388514801b 0x85419c850b0186 0xd32032c357018a 0x2403280cb00ba)))) (q (q (q (w 0x85400682f10a16 0x3141ab86690672 0x2608a849d003a 0x19a2006c0a30169) (w 0x2c00e849d0072 0x8c00340098012 0xa7406d8093004a 0x53402780870036)) (q (w 0x34002400780de 0x31410a86d900c6 0x240ee833906ae 0x1600c807b003a) (w 0x19da004c00f0d01 0x262006c005015a 0x3e1dd8395073a 0x3624b800d0d39))) (q (q (w 0x76200dc0350a81 0x1a74052800d0066 0x196419480050cee 0x4e42d9401d8d32) (w 0xa4c0e28611008e 0x8ac0d882690902 0xa04117803f031e 0x4ac002869d014a)) (q (w 0x15401f4023803a 0x27c13583af022e 0x4c409a85b30af2 0x7409580230b8a) (w 0x1434e80a5001a 0x15e435a8536803b 0x196402b802d0b8a 0x1433b83bb001a)))))) (q (q (q (q (q (w 0x7624b869d003a 0x15e42d981cb0099 0x4d409884bb0092 0x120410c83930256) (w 0x4c0e983d90b8a 0x1504140822d04d2 0xd4111809d007e 0xf4432c86990652)) (q (w 0x19dc006869d0776 0x6c29b4013800a 0x14c2e280070af2 0xeec00984d100ae) (w 0x19dc32c800d0d3a 0x1cba003c497000a 0x15e409885b3013e 0x15242e2853707b2))) (q (q (w 0x8ac2b48281051a 0x70c25e807907b6 0x4e134803308a6 0x4fc14080730455) (w 0x13200dc03f04d2 0xc00b85b30086 0x15e4308812b0262 0xf44006853707b2)) (q (w 0x196434c83290cee 0x9a40d88005014a 0x1a408d40038b8a 0x147c1368277014e) (w 0x15042a285470d66 0x171405f80c10006 0x190c009868b0036 0x29401983290d22)))) (q (q (q (w 0x19dc01f81bd001a 0xe32c8699000a 0xa0411580fb0171 0x2c43264013827e) (w 0x6740cd803b011a 0x2fc060813104ee 0x9b403480130b8a 0x15042a384e50d66)) (q (w 0xebc0e985b30a9a 0xc1c981d5074a 0x1a44321803f037a 0x1a6420d83290cee) (w 0x1405280330cb2 0x1c00e869d001a 0x12c01f4017892e 0x14dc2a086b307b6))) (q (q (w 0x15c01685c50af2 0x6e1dd869d09a2 0x19dc32c800d092e 0x3a00bc017000a) (w 0x4ac0ec400f8962 0xca400286770776 0x4040ec401d8cb2 0x1d32011c3290776)) (q (w 0x16c02a805100f2 0x45c01f80db039a 0x7401185b3013e 0x92c00683930006) (w 0x196434c8007002e 0x1433b869d014a 0x540b68102803b 0xec046864d0566))))) (q (q (q (q (w 0x4c2e28131005e 0x23c00181d5074a 0x1140cf81ad01fe 0xc3c136823d00d2) (w 0x15042a386a70d66 0x1a74052801d0c66 0x5c00686910c86 0x1c20d83290776)) (q (w 0x196400286770d32 0xa4400786288007 0xa5c020813504ea 0xf840a385790b8a) (w 0x93c26e85b3003e 0xc2578251049a 0x1a4432186990836 0x196400b824b001a))) (q (q (w 0x1433b83bb07a2 0x6c32c4003800e 0x19dc0068003092e 0x124400c8009000a) (w 0x82002c0770007 0xc01b40078006 0x36001805e8013 0x182007c00300b1)) (q (w 0xc00840138006 0x56001806a8023 0xaa00bc00300d9 0xc013401b8006) (w 0x60018000803b 0x2da00fc0030051 0x4401840038006 0x3c0184011802e)))) (q (q (q (w 0x7c008400f802a 0x10da000c0090002 0x43358009003a 0xf411540018916) (w 0x400d82390012 0x124c34e4001891e 0x1600280010d16 0x3e004874d001d)) (q (w 0x1d3400880750c51 0xefc0038275001e 0x3400980090266 0x4340859d000a) (w 0xa000c0190036 0x10016 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h63 h64 h75 h91 h96 h100 h115 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2668260 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1219 96),(R u115 Z2627 115),Z4025⟩,⟨(R u65 Z449 65),(R u96 (R u91 Z1585 91) 96),(R u121 Z2941 121),Z4138⟩,⟨Z687,(R u101 Z1937 101),Z3452,Z687⟩,⟨(R (R Z962 u27 27) u51 51),(R Z2271 u100 100),Z3920,(R (R Z962 u27 27) u51 51)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1337 u92 92) u122 122),(R u115 Z2677 115),Z4046⟩,⟨Z499,(R u37 (R u1 Z1666 1) 37),Z3095,Z499⟩,⟨Z760,(R u101 Z2000 101),Z3656,Z760⟩,⟨(R Z1036 u92 92),Z2348,Z3940,(R Z1036 u92 92)⟩⟩,⟨⟨Z160,(R u85 Z1475 85),Z2764,Z4096⟩,⟨Z530,(R Z1760 u100 100),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z530⟩,⟨Z810,(R u121 Z2106 121),Z3758,Z810⟩,⟨(R u21 Z1085 21),(R u63 Z2399 63),Z3970,(R u21 Z1085 21)⟩⟩,⟨⟨Z305,(R u96 Z1537 96),(R u115 Z2838 115),Z4116⟩,⟨(R (R Z616 u75 75) u92 92),(R u101 Z1889 101),Z3321,(R (R Z616 u75 75) u92 92)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2198,Z3880,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1166 85),Z2474,Z4001,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u96 Z1225 96),(R (R u115 Z2642 115) u123 123),Z4030⟩,⟨Z471,(R u96 Z1636 96),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4144⟩,⟨Z701,(R u101 Z1941 101),Z3512,Z701⟩,⟨(R u91 Z970 91),(R u101 Z2310 101),Z3926,(R u91 Z970 91)⟩⟩,⟨⟨(R u1 Z99 1),(R (R (R u91 Z1389 91) u92 92) u123 123),Z2684,(R Z4080 u100 100)⟩,⟨Z503,(R u101 (R u65 Z1703 65) 101),(R u121 Z3137 121),Z503⟩,⟨(R Z776 u75 75),Z2028,Z3668,(R Z776 u75 75)⟩,⟨(R Z1040 u92 92),Z2370,Z3948,(R Z1040 u92 92)⟩⟩,⟨⟨Z175,(R u85 Z1488 85),Z2790,Z4100⟩,⟨(R u28 Z571 28),Z1770,Z3301,(R u28 Z571 28)⟩,⟨(R u96 Z817 96),Z2156,Z3762,(R u96 Z817 96)⟩,⟨(R u85 Z1108 85),Z2421,Z3981,(R u85 Z1108 85)⟩⟩,⟨⟨Z332,(R u96 Z1541 96),(R Z2880 u64 64),Z4121⟩,⟨Z622,(R u101 Z1894 101),Z3327,Z622⟩,⟨Z921,(R (R Z2222 u75 75) u123 123),Z3885,Z921⟩,⟨(R u85 Z1170 85),Z2484,Z4008,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 (R u91 Z1265 91) 121),Z2647,Z4037⟩,⟨Z484,(R u96 Z1648 96),(R u58 (R u57 Z2950 57) 58),Z4156⟩,⟨Z719,(R u101 Z1985 101),Z3522,Z719⟩,⟨(R u115 (R u91 Z982 91) 115),Z2325,Z3930,(R u115 (R u91 Z982 91) 115)⟩⟩,⟨⟨(R u65 Z126 65),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R Z2699 u100 100),Z4084⟩,⟨Z507,Z1724,Z3178,Z507⟩,⟨Z781,Z2051,Z3712,Z781⟩,⟨(R u85 Z1062 85),Z2375,Z3953,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z190 u100 100),Z1519,Z2796,(R Z4106 u100 100)⟩,⟨(R u28 Z582 28),(R Z1813 u100 100),(R u96 Z3305 96),(R u28 Z582 28)⟩,⟨(R u96 Z822 96),(R Z2167 u122 122),Z3823,(R u96 Z822 96)⟩,⟨Z1128,Z2435,Z3990,Z1128⟩⟩,⟨⟨Z378,Z1545,Z2887,Z4127⟩,⟨Z657,(R u101 Z1901 101),Z3385,Z657⟩,⟨Z925,Z2255,Z3900,Z925⟩,⟨Z1189,Z2577,Z4013,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 (R u91 Z1277 91) 121),Z2664,Z4041⟩,⟨Z492,(R u96 Z1656 96),(R u58 (R u57 Z2954 57) 58),Z4162⟩,⟨Z724,(R u101 Z1995 101),Z3609,Z724⟩,⟨Z1016,Z2341,Z3935,Z1016⟩⟩,⟨⟨Z156,(R u28 Z1414 28),(R u101 (R u85 Z2742 85) 101),Z4088⟩,⟨Z517,Z1728,(R Z3207 u122 122),Z517⟩,⟨Z792,(R u121 Z2093 121),Z3722,Z792⟩,⟨(R u85 Z1073 85),(R u63 Z2385 63),Z3963,(R u85 Z1073 85)⟩⟩,⟨⟨Z289,(R u96 Z1530 96),Z2806,(R Z4111 u100 100)⟩,⟨Z609,(R Z1842 u44 44),(R u96 Z3309 96),Z609⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3854,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1145 21),(R (R Z2460 u44 44) u64 64),Z3995,(R u21 Z1145 21)⟩⟩,⟨⟨Z405,(R (R Z1574 u27 27) u32 32),Z2909,Z4131⟩,⟨(R Z668 u69 69),(R u101 Z1933 101),Z3424,(R Z668 u69 69)⟩,⟨Z932,Z2262,Z3915,Z932⟩,⟨Z1214,(R Z2591 u122 122),Z4021,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1221,(R u115 Z2630 115),Z4026⟩,⟨(R Z455 u75 75),(R u96 Z1587 96),(R u121 Z2942 121),Z4139⟩,⟨Z693,(R u101 Z1938 101),Z3458,Z693⟩,⟨(R u91 Z967 91),(R Z2274 u100 100),Z3921,(R u91 Z967 91)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1338 u92 92) u122 122),(R u115 Z2678 115),Z4047⟩,⟨Z500,(R u37 (R u1 Z1672 1) 37),(R (R (R Z3100 u92 92) u122 122) u123 123),Z500⟩,⟨(R Z771 u75 75),Z2011,Z3658,(R Z771 u75 75)⟩,⟨(R Z1037 u92 92),Z2358,Z3942,(R Z1037 u92 92)⟩⟩,⟨⟨Z161,(R u85 Z1478 85),Z2765,Z4097⟩,⟨(R Z533 u27 27),(R Z1761 u100 100),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z533 u27 27)⟩,⟨(R u96 Z811 96),Z2112,Z3759,(R u96 Z811 96)⟩,⟨(R u85 Z1103 85),(R u63 Z2401 63),Z3973,(R u85 Z1103 85)⟩⟩,⟨⟨Z308,(R u96 Z1538 96),(R u115 Z2839 115),Z4118⟩,⟨(R Z617 u92 92),(R u101 Z1890 101),Z3322,(R Z617 u92 92)⟩,⟨Z883,(R (R Z2219 u75 75) u123 123),Z3881,Z883⟩,⟨(R u85 Z1167 85),Z2476,Z4002,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1226 96),(R (R u115 Z2644 115) u123 123),Z4031⟩,⟨Z472,(R u96 Z1640 96),(R u58 (R u57 Z2947 57) 58),Z4145⟩,⟨Z710,Z1958,Z3514,Z710⟩,⟨(R u115 (R u91 Z971 91) 115),(R u101 Z2311 101),Z3927,(R u115 (R u91 Z971 91) 115)⟩⟩,⟨⟨(R u1 Z100 1),(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2686,Z4081⟩,⟨Z504,(R u101 (R u65 Z1704 65) 101),(R u121 Z3138 121),Z504⟩,⟨Z777,Z2029,Z3670,Z777⟩,⟨(R Z1041 u92 92),Z2371,(R Z3949 u100 100),(R Z1041 u92 92)⟩⟩,⟨⟨Z178,Z1500,Z2791,(R Z4103 u100 100)⟩,⟨(R u28 Z573 28),Z1774,Z3302,(R u28 Z573 28)⟩,⟨(R u96 Z819 96),Z2161,Z3763,(R u96 Z819 96)⟩,⟨(R u85 Z1109 85),(R Z2429 u127 127),Z3982,(R u85 Z1109 85)⟩⟩,⟨⟨Z334,(R u96 Z1542 96),(R Z2881 u64 64),Z4122⟩,⟨Z625,(R u101 Z1895 101),Z3328,Z625⟩,⟨Z922,Z2250,Z3895,Z922⟩,⟨(R u85 Z1171 85),Z2485,Z4010,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1268 121),Z2659,(R Z4038 u100 100)⟩,⟨Z488,(R u96 (R Z1653 u92 92) 96),(R u58 (R u57 Z2951 57) 58),Z4157⟩,⟨Z720,(R u101 Z1986 101),Z3524,Z720⟩,⟨Z989,Z2329,Z3931,Z989⟩⟩,⟨⟨(R u65 Z127 65),(R u28 Z1408 28),(R u37 (R u21 Z2710 21) 37),Z4085⟩,⟨Z510,Z1725,Z3200,Z510⟩,⟨Z784,Z2052,Z3716,Z784⟩,⟨(R u85 Z1066 85),Z2377,Z3958,(R u85 Z1066 85)⟩⟩,⟨⟨Z285,(R Z1524 u32 32),Z2797,(R Z4108 u100 100)⟩,⟨(R Z587 u44 44),Z1822,(R u96 Z3306 96),(R Z587 u44 44)⟩,⟨(R u96 Z823 96),(R Z2168 u122 122),Z3826,(R u96 Z823 96)⟩,⟨(R u21 Z1133 21),(R (R Z2456 u44 44) u64 64),Z3991,(R u21 Z1133 21)⟩⟩,⟨⟨Z400,Z1546,Z2897,Z4128⟩,⟨Z660,(R u101 (R Z1904 u69 69) 101),Z3388,Z660⟩,⟨Z927,Z2256,Z3901,Z927⟩,⟨Z1195,Z2586,Z4014,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1288,Z2666,Z4042⟩,⟨Z495,(R u96 (R Z1657 u92 92) 96),(R u58 (R u57 Z2955 57) 58),Z4163⟩,⟨Z747,(R u101 Z1996 101),Z3620,Z747⟩,⟨Z1018,Z2342,Z3936,Z1018⟩⟩,⟨⟨Z157,Z1447,(R u101 (R u85 Z2745 85) 101),Z4092⟩,⟨Z519,Z1732,(R Z3209 u122 122),Z519⟩,⟨Z795,(R u121 Z2096 121),Z3724,Z795⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u63 Z2388 63),Z3964,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z290,Z1532,(R u63 Z2814 63),(R Z4112 u100 100)⟩,⟨(R (R Z612 u75 75) u92 92),(R Z1843 u44 44),(R u96 Z3310 96),(R (R Z612 u75 75) u92 92)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3861,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1156 85),(R (R Z2461 u44 44) u64 64),Z3996,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z408 1),(R u96 (R u91 Z1580 91) 96),Z2911,Z4133⟩,⟨(R Z669 u69 69),(R u101 Z1934 101),Z3432,(R Z669 u69 69)⟩,⟨Z933,Z2265,Z3916,Z933⟩,⟨Z1215,(R Z2592 u122 122),(R Z4022 u100 100),Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1222 96),(R u115 Z2636 115),Z4028⟩,⟨Z459,(R u91 Z1596 91),(R u121 Z2943 121),Z4142⟩,⟨Z694,(R u101 Z1939 101),Z3467,Z694⟩,⟨Z968,(R (R Z2299 u41 41) u61 61),Z3922,Z968⟩⟩,⟨⟨(R u65 Z70 65),(R Z1339 u122 122),(R u115 Z2680 115),Z4048⟩,⟨Z501,(R u101 (R u65 Z1692 65) 101),(R (R (R Z3101 u92 92) u122 122) u123 123),Z501⟩,⟨(R Z773 u75 75),Z2017,Z3663,(R Z773 u75 75)⟩,⟨Z1038,Z2361,Z3943,Z1038⟩⟩,⟨⟨Z172,(R u85 Z1481 85),Z2766,Z4098⟩,⟨Z565,(R Z1762 u100 100),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z565⟩,⟨(R u96 Z813 96),Z2117,Z3760,(R u96 Z813 96)⟩,⟨(R u85 Z1106 85),Z2409,Z3978,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z323 u5 5),(R u96 Z1539 96),(R Z2856 u127 127),Z4119⟩,⟨Z619,(R u101 Z1891 101),Z3323,Z619⟩,⟨Z898,(R (R Z2220 u75 75) u123 123),Z3883,Z898⟩,⟨(R u85 Z1168 85),Z2478,Z4006,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1228 96),(R (R u115 Z2645 115) u123 123),Z4032⟩,⟨Z476,(R u96 Z1642 96),(R u58 (R u57 Z2948 57) 58),Z4146⟩,⟨Z712,(R u37 Z1971 37),Z3515,Z712⟩,⟨(R u115 Z972 115),(R u101 Z2316 101),(R Z3928 u100 100),(R u115 Z972 115)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2688,Z4082⟩,⟨Z505,Z1712,(R Z3155 u127 127),Z505⟩,⟨Z778,Z2030,Z3680,Z778⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2372,Z3950,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z181,Z1507,Z2792,(R Z4104 u100 100)⟩,⟨(R u28 Z577 28),(R u115 Z1808 115),(R u96 Z3303 96),(R u28 Z577 28)⟩,⟨(R u96 Z820 96),(R Z2164 u122 122),Z3764,(R u96 Z820 96)⟩,⟨(R u85 Z1111 85),(R Z2432 u127 127),Z3983,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1543,(R Z2884 u64 64),Z4124⟩,⟨Z645,(R u101 Z1896 101),Z3339,Z645⟩,⟨Z923,Z2252,Z3896,Z923⟩,⟨Z1180,Z2487,Z4011,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z1271 121),Z2660,Z4039⟩,⟨Z489,(R u96 (R Z1654 u92 92) 96),(R u58 (R u57 Z2952 57) 58),Z4158⟩,⟨Z721,(R u101 Z1987 101),Z3602,Z721⟩,⟨(R u28 Z1006 28),Z2332,Z3932,(R u28 Z1006 28)⟩⟩,⟨⟨(R u65 Z130 65),(R u28 Z1409 28),(R u37 (R u21 Z2716 21) 37),Z4086⟩,⟨Z513,Z1726,(R Z3205 u122 122),Z513⟩,⟨Z786,(R Z2058 u100 100),Z3719,Z786⟩,⟨(R u85 Z1068 85),Z2379,Z3959,(R u85 Z1068 85)⟩⟩,⟨⟨Z287,(R u96 Z1527 96),Z2802,(R Z4109 u100 100)⟩,⟨Z604,(R Z1839 u44 44),Z3307,Z604⟩,⟨Z825,(R Z2169 u122 122),Z3829,Z825⟩,⟨(R u21 Z1141 21),(R Z2457 u44 44),Z3992,(R u21 Z1141 21)⟩⟩,⟨⟨Z403,Z1553,Z2907,Z4129⟩,⟨Z663,(R u37 Z1910 37),Z3399,Z663⟩,⟨Z928,Z2259,(R Z3906 u100 100),Z928⟩,⟨Z1201,(R Z2588 u122 122),Z4017,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u28 Z1302 28),(R u115 Z2674 115),Z4044⟩,⟨Z497,(R u96 (R Z1658 u92 92) 96),(R u58 (R u57 Z2956 57) 58),Z4165⟩,⟨Z748,(R u101 Z1997 101),Z3652,Z748⟩,⟨Z1027,Z2343,Z3937,Z1027⟩⟩,⟨⟨Z158,(R u21 Z1449 21),(R u101 (R u85 Z2746 85) 101),Z4094⟩,⟨Z521,Z1755,(R Z3210 u122 122),Z521⟩,⟨(R u96 Z806 96),(R u121 Z2100 121),Z3733,(R u96 Z806 96)⟩,⟨Z1076,(R u63 Z2390 63),Z3968,Z1076⟩⟩,⟨⟨(R Z296 u69 69),Z1533,(R u63 Z2815 63),Z4114⟩,⟨(R (R Z614 u75 75) u92 92),(R Z1844 u44 44),(R Z3311 u127 127),(R (R Z614 u75 75) u92 92)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3868,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1157 85),Z2465,Z3998,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z440 65),(R u96 Z1582 96),(R u121 Z2939 121),Z4135⟩,⟨(R Z670 u69 69),(R u101 Z1935 101),Z3436,(R Z670 u69 69)⟩,⟨Z934,Z2268,Z3918,Z934⟩,⟨(R u96 Z1216 96),(R Z2593 u122 122),Z4023,(R u96 Z1216 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 Z1223 96),(R (R u115 Z2641 115) u123 123),Z4029⟩,⟨Z465,(R u96 Z1635 96),(R u121 Z2944 121),Z4143⟩,⟨Z697,(R u101 Z1940 101),Z3505,Z697⟩,⟨(R u115 Z969 115),(R u101 Z2304 101),Z3923,(R u115 Z969 115)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1340 u92 92) u122 122),(R u115 Z2682 115),(R Z4079 u100 100)⟩,⟨Z502,(R u101 (R u65 Z1698 65) 101),(R (R (R Z3102 u92 92) u122 122) u123 123),Z502⟩,⟨(R Z775 u75 75),Z2023,Z3665,(R Z775 u75 75)⟩,⟨(R Z1039 u92 92),Z2367,Z3944,(R Z1039 u92 92)⟩⟩,⟨⟨Z173,(R u85 Z1482 85),Z2769,Z4099⟩,⟨(R u28 Z568 28),Z1765,(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u28 Z568 28)⟩,⟨(R u96 Z815 96),(R (R Z2139 u41 41) u44 44),Z3761,(R u96 Z815 96)⟩,⟨(R u85 Z1107 85),Z2413,Z3979,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z326 u5 5),(R u96 Z1540 96),Z2859,Z4120⟩,⟨Z621,(R u101 Z1892 101),Z3325,Z621⟩,⟨Z920,(R (R Z2221 u75 75) u123 123),Z3884,Z920⟩,⟨(R u85 Z1169 85),Z2482,Z4007,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1231,(R (R u115 Z2646 115) u123 123),Z4036⟩,⟨Z478,(R u96 Z1646 96),(R u58 (R u57 Z2949 57) 58),Z4154⟩,⟨Z718,Z1983,Z3521,Z718⟩,⟨(R u115 (R u91 Z980 91) 115),(R u101 Z2317 101),Z3929,(R u115 (R u91 Z980 91) 115)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2691,Z4083⟩,⟨Z506,Z1723,Z3158,Z506⟩,⟨Z779,Z2047,Z3708,Z779⟩,⟨(R u85 Z1060 85),Z2374,Z3951,(R u85 Z1060 85)⟩⟩,⟨⟨Z184,Z1518,Z2794,(R Z4105 u100 100)⟩,⟨(R u28 Z579 28),(R u115 Z1811 115),Z3304,(R u28 Z579 28)⟩,⟨Z821,(R Z2166 u122 122),Z3820,Z821⟩,⟨(R u85 Z1112 85),(R Z2434 u127 127),Z3984,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1544,(R Z2885 u64 64),Z4125⟩,⟨Z647,(R u101 Z1898 101),Z3341,Z647⟩,⟨Z924,Z2253,Z3897,Z924⟩,⟨Z1182,(R u121 (R u115 Z2516 115) 121),Z4012,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 (R u91 Z1274 91) 121),Z2663,Z4040⟩,⟨Z491,(R u96 (R Z1655 u92 92) 96),(R u58 (R u57 Z2953 57) 58),Z4159⟩,⟨Z723,(R u101 Z1988 101),Z3608,Z723⟩,⟨Z1012,Z2333,Z3934,Z1012⟩⟩,⟨⟨Z141,(R u28 Z1410 28),(R u101 (R u85 Z2736 85) 101),Z4087⟩,⟨Z516,Z1727,(R Z3206 u122 122),Z516⟩,⟨Z790,(R Z2060 u100 100),Z3721,Z790⟩,⟨(R u85 Z1069 85),Z2382,Z3962,(R u85 Z1069 85)⟩⟩,⟨⟨Z288,(R u96 Z1529 96),Z2803,(R Z4110 u100 100)⟩,⟨Z606,(R Z1840 u44 44),(R u96 Z3308 96),Z606⟩,⟨Z830,Z2170,Z3830,Z830⟩,⟨(R u21 Z1144 21),(R (R Z2458 u44 44) u64 64),(R Z3994 u100 100),(R u21 Z1144 21)⟩⟩,⟨⟨Z404,(R u63 Z1569 63),Z2908,Z4130⟩,⟨(R Z665 u69 69),(R u101 Z1932 101),Z3417,(R Z665 u69 69)⟩,⟨Z930,Z2261,Z3907,Z930⟩,⟨(R u96 Z1213 96),(R Z2589 u122 122),Z4020,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1336 u92 92) u122 122),(R u115 Z2675 115),Z4045⟩,⟨Z498,Z1659,Z3052,Z498⟩,⟨Z749,(R u101 Z1999 101),Z3654,Z749⟩,⟨Z1031,Z2345,Z3938,Z1031⟩⟩,⟨⟨Z159,(R u21 Z1461 21),Z2753,Z4095⟩,⟨Z525,Z1758,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z525⟩,⟨(R u96 Z809 96),(R u121 Z2102 121),Z3756,(R u96 Z809 96)⟩,⟨(R u21 Z1078 21),(R u63 Z2392 63),(R Z3969 u100 100),(R u21 Z1078 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1536,(R Z2829 u51 51),Z4115⟩,⟨(R (R Z615 u75 75) u92 92),(R u37 (R Z1888 u5 5) 37),Z3319,(R (R Z615 u75 75) u92 92)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z2195 u44 44) u59 59),Z3875,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1159 85),Z2471,Z4000,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z441 65),(R u96 (R u91 Z1584 91) 96),(R u121 Z2940 121),Z4136⟩,⟨Z671,(R u101 Z1936 101),Z3439,Z671⟩,⟨Z936,(R Z2270 u100 100),Z3919,Z936⟩,⟨(R u96 Z1217 96),(R u115 Z2624 115),Z4024,(R u96 Z1217 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
