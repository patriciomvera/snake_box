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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15435874339) (lf 155653) (lf 155653)) (lf 7046750245) (lf 1695823) (lf 68726792429613)) (node (node (lf 1155085) (lf 138552693194836) (lf 1155085) (lf 1155085)) (lf 16174686383) (lf 51132995624981) (lf 2056439)) (node (lf 1237015) (lf 12819226783) (lf 139103322218715) (lf 3227925)) (node (lf 7010483411371519295630) (lf 127008023060679) (lf 9003074085041039229092) (lf 85771570872336))) (node (node (node (lf 2483101701) (lf 14362001460) (lf 2483101701) (lf 2483101701)) (lf 1433763) (lf 16040714383) (lf 7584211047)) (node (node (lf 96217938911367) (lf 126459138850916) (lf 96217938911367) (lf 96217938911367)) (lf 32988906012692) (lf 5839142934) (lf 8389615707)) (node (lf 1237141) (lf 565315) (lf 8265136760400524181660) (lf 3244331)) (node (lf 123705863954589) (lf 468418346611146760) (lf 9076870068535266164902) (lf 10469269532))) (node (node (node (lf 1105927) (lf 15033983072) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 123709085573321) (lf 1974385)) (node (node (lf 1204243) (lf 16913358972) (lf 1204243) (lf 1204243)) (lf 4501284810151336230938) (lf 549489738181656602) (lf 141304224653501)) (node (lf 120409073901723) (lf 55531042021381) (lf 1004422578034032798) (lf 3227975)) (node (lf 1335331) (lf 745551) (lf 66527500738633) (lf 10603487262))) (node (node (node (lf 7305658333200028598407) (lf 123158724870216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702695) (lf 8855446076609906966728) (lf 8892402629997261095088)) (node (lf 46731190509587) (lf 11658900734477227884572) (lf 51133398294557) (lf 17249050849)) (node (lf 103914386186381) (lf 8412670172895966150788) (lf 1153045214564843680) (lf 3318163)) (node (lf 55528894341157) (lf 6241787981) (lf 893035) (lf 426019)))) (node (node (node (node (lf 1106053) (lf 1335403) (lf 1106053) (lf 1106053)) (lf 57177826181156) (lf 5302181903) (lf 139104396091621)) (node (node (lf 112710479093893) (lf 14362173526) (lf 112710479093893) (lf 112710479093893)) (lf 16174686353) (lf 46734747664404) (lf 2056419)) (node (lf 5838725143) (lf 1564849) (lf 139103053766813) (lf 3277079)) (node (lf 8191210140627843072142) (lf 118211393151111) (lf 9003074085041038983332) (lf 9664225296))) (node (node (node (lf 4630814725) (lf 876596) (lf 4630814725) (lf 4630814725)) (lf 1925307) (lf 62127843434569) (lf 7584210991)) (node (node (lf 1187857) (lf 15301804132) (lf 1187857) (lf 1187857)) (lf 4228276247) (lf 118211661586583) (lf 16980599003)) (node (lf 1220745) (lf 1614019) (lf 9298167940976408625308) (lf 3178801)) (node (lf 10805829777) (lf 128107132035271) (lf 66527500755045) (lf 13087506460))) (node (node (node (lf 2617434119) (lf 15436636262) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 123709085573265) (lf 508967238281003088)) (node (lf 3422740499) (lf 12550824091) (lf 14832853147) (lf 9445872513900345131196)) (node (lf 981886983952621714) (lf 117111747322053) (lf 53332488618016) (lf 3195211)) (node (lf 811043) (lf 1695949) (lf 8121098345) (lf 13087522846))) (node (node (node (lf 1140924421) (lf 15772221512) (lf 1140924421) (lf 1140924421)) (lf 16040452263) (lf 5839167571) (lf 1007715)) (node (lf 46732801187861) (lf 12684992669) (lf 53332555767837) (lf 3187075)) (node (lf 8117414157133615939732) (lf 43435608825863) (lf 106993846205060452603936802) (lf 3178861)) (node (lf 1368103) (lf 7315628109) (lf 1941739) (lf 1335363)))) (node (node (node (node (lf 1204359) (lf 983075) (lf 1204359) (lf 1204359)) (lf 368675) (lf 14966989007) (lf 139104396091565)) (node (node (lf 1171471) (lf 138552827412566) (lf 1171471) (lf 1171471)) (lf 3557187603) (lf 990909030104334484) (lf 1728691)) (node (lf 14429642899) (lf 2105533) (lf 139103322218701) (lf 3178785)) (node (lf 53328528793629) (lf 8486430125394151096454) (lf 495453140528414790) (lf 117657408552976))) (node (node (node (lf 11074084997) (lf 16912449588) (lf 11074084997) (lf 11074084997)) (lf 4094042157) (lf 62127843418185) (lf 110620845065368920025317422)) (node (node (lf 97316511015053) (lf 131956831289446) (lf 97316511015053) (lf 97316511015053)) (lf 4161159190) (lf 999917328870719638) (lf 68727731888189)) (node (lf 10404224882845128286226) (lf 1613893) (lf 123710025162911) (lf 3326269)) (node (lf 1319069) (lf 1044949476249747652) (lf 62129454243913) (lf 123155772080156))) (node (node (node (lf 10134560903) (lf 16107044931) (lf 10134560903) (lf 10134560903)) (lf 4228259887) (lf 114912724066449) (lf 132507192107217)) (node (lf 12013707411) (lf 33539064504349) (lf 14698569883) (lf 9445872510601273245884)) (node (lf 33537051025429) (lf 117111478853765) (lf 53332488618016) (lf 3342667)) (node (lf 1859747) (lf 1695939) (lf 128108608659657) (lf 123155906297886))) (node (node (node (lf 9731907719) (lf 117661971955796) (lf 9731907719) (lf 9731907719)) (lf 1450033) (lf 5839151123) (lf 811059)) (node (lf 10537312403) (lf 1564735) (lf 68725718556749) (lf 3260675)) (node (lf 1302559) (lf 56630687948871) (lf 59930430971973) (lf 3211631)) (node (lf 843815) (lf 14027432077) (lf 1941613) (lf 14227767331)))) (node (node (node (node (lf 1597587) (lf 548916) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 16040714439) (lf 8855504637150434525356)) (node (node (lf 113809185431687) (lf 15772418144) (lf 113809185431687) (lf 113809185431687)) (lf 102266595197074) (lf 1098999269653250196) (lf 16443547861)) (node (lf 118208171532435) (lf 2105521) (lf 121510330736797) (lf 3326241)) (node (lf 1297089471455674396) (lf 44535120437257) (lf 9076870068535266394310) (lf 131951059927056))) (node (node (node (lf 13221601413) (lf 14228676692) (lf 13221601413) (lf 13221601413)) (lf 4094009357) (lf 53331750363153) (lf 131407143362735)) (node (node (lf 7674638247921714299016) (lf 16108052592) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1531963) (lf 9076798001593970114710) (lf 68727664771132)) (node (lf 102814874558611) (lf 55531042054213) (lf 1008928926708973774) (lf 3260741)) (node (lf 15100813469) (lf 1044949476249747592) (lf 7047274569) (lf 15771861020))) (node (node (node (lf 13355835527) (lf 16912449603) (lf 13355835527) (lf 13355835527)) (lf 7449468967) (lf 132506252353737) (lf 141303419314385)) (node (lf 14161240211) (lf 68723570810925) (lf 53332555817045) (lf 999486)) (node (lf 51129505521677) (lf 125908377182341) (lf 1153045214564942032) (lf 3277139)) (node (lf 6778363941) (lf 1925339) (lf 128108541542600) (lf 15771877406))) (node (node (node (lf 110510650499205) (lf 14227955796) (lf 110510650499205) (lf 110510650499205)) (lf 7583703085) (lf 14295916691) (lf 2056437)) (node (lf 14295474325) (lf 4228243487) (lf 105180088500219139439820828) (lf 3178761)) (node (lf 122606352326811) (lf 98531217821735768159698950) (lf 468429893160960036) (lf 3342703)) (node (lf 127005338427527) (lf 15906611405) (lf 68727060930637) (lf 15033172003))))) (node (node (node (node (node (lf 286725) (lf 15436374118) (lf 286725) (lf 286725)) (lf 3288653833) (lf 5436465223) (lf 110016382146554406048989228)) (node (node (lf 86321394720901) (lf 123159664394326) (lf 86321394720901) (lf 86321394720901)) (lf 132503030849681) (lf 51132995510293) (lf 2023651)) (node (lf 2080563219) (lf 105015844126878) (lf 123709890977949) (lf 3277077)) (node (lf 8191075032088930599054) (lf 118210990497927) (lf 8707908163813707907236) (lf 86871082516496))) (node (node (node (lf 4630585349) (lf 15033172020) (lf 4630585349) (lf 4630585349)) (lf 1532079) (lf 8781650092566125265038) (lf 62129856897103)) (node (node (lf 113810124955783) (lf 15301697636) (lf 113810124955783) (lf 113810124955783)) (lf 29140413874196) (lf 47834259308566) (lf 8389615675)) (node (lf 10805764233) (lf 581699) (lf 9298167940976811344028) (lf 3260715)) (node (lf 10805829777) (lf 114912455614661) (lf 9076870067985174806694) (lf 10940022812))) (node (node (node (lf 1543577607) (lf 15301640259) (lf 1543577607) (lf 1543577607)) (lf 12684992677) (lf 132505178595529) (lf 62129856946257)) (node (node (lf 1543675923) (lf 16107110512) (lf 1543675923) (lf 1543675923)) (lf 12819341499) (lf 14967087323) (lf 139104664527069)) (node (lf 981871590655615122) (lf 97926090784102505085681668) (lf 1843297) (lf 3293511)) (node (lf 303139) (lf 876623) (lf 8121032805) (lf 10940039198))) (node (node (node (lf 1122313) (lf 125357748158536) (lf 1122313) (lf 1122313)) (lf 11879702671) (lf 8855378520966094717072) (lf 9445818464107209818288)) (node (lf 46732801122323) (lf 12685107357) (lf 68725718605853) (lf 17248952545)) (node (lf 121506572181645) (lf 1630279) (lf 1153045214430625952) (lf 3228003)) (node (lf 55528894275589) (lf 7315529805) (lf 909419) (lf 1335348)))) (node (node (node (node (lf 1204357) (lf 1925283) (lf 1204357) (lf 1204357)) (lf 57177155076104) (lf 7449731087) (lf 132507057823949)) (node (node (lf 112711552966797) (lf 15772336214) (lf 112711552966797) (lf 112711552966797)) (lf 1080961229026328720) (lf 50583239688212) (lf 2056403)) (node (lf 5838659591) (lf 2105535) (lf 123709890928845) (lf 3326231)) (node (lf 8191210140077751713934) (lf 127007486173319) (lf 1892455) (lf 13087408144))) (node (node (node (lf 2508919334607006007301) (lf 1925172) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1053944579064430754) (lf 62128917192783) (lf 7449927759)) (node (node (lf 1771031555610981269512) (lf 138553766936676) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 3422871575) (lf 135804653068487) (lf 16980598971)) (node (lf 87970997764232) (lf 1630403) (lf 123710025195735) (lf 3178813)) (node (lf 123705863954577) (lf 114912455614601) (lf 57731273498697) (lf 109961632350236))) (node (node (node (lf 4764917767) (lf 1925187) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 132505178595473) (lf 508967238281003056)) (node (lf 5570224147) (lf 16845856923) (lf 14967070931) (lf 9445872513900345000124)) (node (lf 1286173) (lf 125907840344261) (lf 6510313504) (lf 3244363)) (node (lf 1351843) (lf 1679555) (lf 7584161865) (lf 109961766567966))) (node (node (node (lf 4899020805) (lf 131954818023496) (lf 4899020805) (lf 4899020805)) (lf 12819226767) (lf 6107603027) (lf 1007699)) (node (lf 46732801122309) (lf 16980091053) (lf 68725987057741) (lf 3195139)) (node (lf 8117414157133615939724) (lf 56630687899719) (lf 15504023779) (lf 3244397)) (node (lf 385063) (lf 14027432133) (lf 1958123) (lf 1597603)))) (node (node (node (node (lf 1335431) (lf 1335416) (lf 1335431) (lf 1335431)) (lf 483373) (lf 16040730831) (lf 132507057627309)) (node (node (lf 9961593105864873598982) (lf 125359358771296) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 483379) (lf 1098999269653364884) (lf 9224480056518695862450)) (node (lf 10671546503) (lf 12685025441) (lf 123709890863261) (lf 3211553)) (node (lf 53328528793617) (lf 8486466157489704943750) (lf 495453140528414758) (lf 123154966773776))) (node (node (node (lf 13221568645) (lf 13422362691) (lf 13221568645) (lf 13221568645)) (lf 7315267629) (lf 44535388905489) (lf 132507192058063)) (node (node (lf 114908697059465) (lf 15436021862) (lf 114908697059465) (lf 114908697059465)) (lf 3355754518) (lf 1108007568553951382) (lf 68726792364093)) (node (lf 87421711769747) (lf 46734412161093) (lf 123710025097375) (lf 3350935)) (node (lf 15100813469) (lf 936859236700815496) (lf 7584161895) (lf 125354795368476))) (node (node (node (lf 11208302727) (lf 16107724912) (lf 11208302727) (lf 11208302727)) (lf 7449485359) (lf 132506252353741) (lf 132507192107185)) (node (lf 10403111059) (lf 68723570860085) (lf 16846119067) (lf 8255299647)) (node (lf 51129237069845) (lf 125907571875973) (lf 123710025212113) (lf 3211601)) (node (lf 1351717) (lf 1794255) (lf 132506789404873) (lf 125354929586206))) (node (node (node (lf 110510650499207) (lf 123159530176596) (lf 110510650499207) (lf 110510650499207)) (lf 3288719377) (lf 102157552558725185994768402) (lf 679987)) (node (lf 14295408787) (lf 4228341791) (lf 51132995575837) (lf 3293443)) (node (lf 34636831121435) (lf 56630687883271) (lf 59930162274341) (lf 3244399)) (node (lf 6912532487) (lf 14832738501) (lf 68727060930661) (lf 14228414548)))) (node (node (node (node (lf 873787397950718084) (lf 1597492) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417379) (lf 13893165199) (lf 9298240007368015970476)) (node (node (lf 96217938927759) (lf 131956428636256) (lf 96217938927759) (lf 96217938927759)) (lf 33538661834773) (lf 1761367) (lf 16577781975)) (node (lf 118208171532423) (lf 2105505) (lf 139103053717661) (lf 3309861)) (node (lf 10805829789) (lf 468418346611163204) (lf 9076870068535266394278) (lf 9664659472))) (node (node (node (lf 11074183301) (lf 14362001475) (lf 11074183301) (lf 11074183301)) (lf 7315365933) (lf 62127843385361) (lf 1080995317913796814)) (node (node (lf 7674638256168252850316) (lf 983147) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228358203) (lf 1794139) (lf 68726725247036)) (node (lf 120407060603027) (lf 46734143692805) (lf 1008928926708973726) (lf 3293509)) (node (lf 1319057) (lf 1044949476249731208) (lf 66528037642341) (lf 131951865233436))) (node (node (node (lf 11208417415) (lf 16913031292) (lf 11208417415) (lf 11208417415)) (lf 4228243471) (lf 123709085524113) (lf 132506789224625)) (node (lf 7748434236364146507923) (lf 68723570810909) (lf 68725987057755) (lf 901182)) (node (lf 51131384602653) (lf 7822338331541218279556) (lf 1013431976714698912) (lf 3178845)) (node (lf 3557072901) (lf 1053962173398220994) (lf 131957033582792) (lf 131951999451166))) (node (node (node (lf 13490004101) (lf 15772319828) (lf 13490004101) (lf 13490004101)) (lf 7583703057) (lf 14698602707) (lf 2007267)) (node (lf 14295408773) (lf 516143) (lf 105181121531399715726917660) (lf 3211529)) (node (lf 87421577519247) (lf 118211393167559) (lf 486444291670442020) (lf 3252619)) (node (lf 95668720124038) (lf 14832738445) (lf 68727060930605) (lf 15033720928))))) (node (node (node (node (node (lf 286739) (lf 876579) (lf 286739) (lf 286739)) (lf 3288637449) (lf 7449747535) (lf 110016824881924623630434348)) (node (node (lf 95118293082253) (lf 125358687682646) (lf 95118293082253) (lf 95118293082253)) (lf 11879686289) (lf 50583239802948) (lf 2023635)) (node (lf 5838659603) (lf 1564861) (lf 139103053766869) (lf 3211543)) (node (lf 8191210140627843104918) (lf 127007083520135) (lf 9003056068993060733092) (lf 10939924496))) (node (node (node (lf 2483200005) (lf 15301640244) (lf 2483200005) (lf 2483200005)) (lf 1925295) (lf 1712209) (lf 62129856897071)) (node (node (lf 113811198828687) (lf 15772450916) (lf 113811198828687) (lf 113811198828687)) (lf 270245118056103956) (lf 5839044630) (lf 1007707)) (node (lf 1319063) (lf 680003) (lf 9298167940976811278492) (lf 3309867)) (node (lf 1319071) (lf 128106595147973) (lf 1908841) (lf 10469408796))) (node (node (node (lf 2617319431) (lf 15302418532) (lf 2617319431) (lf 2617319431)) (lf 11611185293) (lf 114912858284177) (lf 62129856946225)) (node (node (lf 1812111379) (lf 138554572243056) (lf 1812111379) (lf 1812111379)) (lf 12685107355) (lf 14832853203) (lf 139104127525053)) (node (lf 981886983952629915) (lf 97926681079912863791333380) (lf 53332555735073) (lf 3342663)) (node (lf 319523) (lf 876635) (lf 7047258185) (lf 10603626526))) (node (node (node (lf 1140924423) (lf 126457259802696) (lf 1140924423) (lf 1140924423)) (lf 16040468655) (lf 8855446076609906966672) (lf 9445818464106941382832)) (node (lf 29139004465157) (lf 16980091067) (lf 53332555767885) (lf 141304157569248)) (node (lf 6936696433977169445004) (lf 47834058006599) (lf 1859683) (lf 3309923)) (node (lf 88255274414894044026257412) (lf 6241755205) (lf 876643) (lf 548899)))) (node (node (node (node (lf 1335429) (lf 16107044899) (lf 1335429) (lf 1335429)) (lf 57177826181128) (lf 495439944778039310) (lf 132507057823917)) (node (node (lf 918828891648401540) (lf 131955757547606) (lf 918828891648401540) (lf 918828891648401540)) (lf 434227) (lf 121510330671253) (lf 1859795)) (node (lf 10256777031044682629126) (lf 1548465) (lf 139103322218709) (lf 3277083)) (node (lf 1318945) (lf 127008023044231) (lf 61029808365639) (lf 109960827043856))) (node (node (node (lf 9463472261) (lf 16107044916) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 53331750412305) (lf 7449927727)) (node (node (lf 2951695242168969052172) (lf 15435915366) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 4228177943) (lf 122609976533143) (lf 2072701)) (node (lf 1269787) (lf 1728707) (lf 123710025195679) (lf 3244349)) (node (lf 15100813471) (lf 128106595147913) (lf 7047274597) (lf 116558702215196))) (node (node (node (lf 4765048839) (lf 1597547) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 123709085556937) (lf 508967238012370992)) (node (lf 10134659219) (lf 9224227824150620029082) (lf 16846151899) (lf 9445872513899808129212)) (node (lf 18143888236565) (lf 112713432342661) (lf 53332488618016) (lf 3260747)) (node (lf 1368227) (lf 1794253) (lf 8121032777) (lf 116558836432926))) (node (node (node (lf 4899086345) (lf 13422755912) (lf 4899086345) (lf 4899086345)) (lf 16040583343) (lf 5704933395) (lf 1007667)) (node (lf 10182836931262867980292) (lf 16980091037) (lf 53332555702301) (lf 3227907)) (node (lf 8117414155484147122316) (lf 47833655336967) (lf 1876069) (lf 3309933)) (node (lf 6912598055) (lf 14832771277) (lf 1925347) (lf 13422362659)))) (node (node (node (node (lf 1597575) (lf 16912449571) (lf 1597575) (lf 1597575)) (lf 483363) (lf 14027448463) (lf 139104127590605)) (node (node (lf 87420906365063) (lf 126458870415456) (lf 87420906365063) (lf 87420906365063)) (lf 417811) (lf 1098995421161226388) (lf 16980549861)) (node (lf 14429708439) (lf 17248526497) (lf 139103322218653) (lf 3244321)) (node (lf 53328528777233) (lf 1646665) (lf 468430992672604198) (lf 125353990062096))) (node (node (node (lf 10000375941) (lf 13423370312) (lf 10000375941) (lf 10000375941)) (lf 4094009381) (lf 62128917192781) (lf 132507192058031)) (node (node (lf 6493974569610265067656) (lf 138553901154406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4161060886) (lf 1108003719927611542) (lf 68727664902236)) (node (lf 102815008792731) (lf 55530505183301) (lf 122610245099679) (lf 3178821)) (node (lf 10805813393) (lf 8560226109437932765320) (lf 66527500755017) (lf 126454307012636))) (node (node (node (lf 13355786375) (lf 983107) (lf 13355786375) (lf 13355786375)) (lf 4228243495) (lf 123709085556881) (lf 132507057856721)) (node (lf 12013723795) (lf 68723570860061) (lf 9224371956933029675162) (lf 999534)) (node (lf 33537319477269) (lf 125908377247941) (lf 141302345474257) (lf 3342673)) (node (lf 3557138469) (lf 1925327) (lf 132506789388489) (lf 126454441230366))) (node (node (node (lf 13490004103) (lf 125358553464916) (lf 13490004103) (lf 13490004103)) (lf 7583703087) (lf 14430150867) (lf 67076786634802)) (node (lf 117108525670547) (lf 516155) (lf 68725718556701) (lf 3326211)) (node (lf 34636831121431) (lf 98530627489893313900199942) (lf 486445941139456068) (lf 3285391)) (node (lf 6912598055) (lf 15906480325) (lf 62129722662989) (lf 14362001443)))) (node (node (node (node (lf 1089541) (lf 13422362676) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 16040845519) (lf 9298226494919463764140)) (node (node (lf 113810124972175) (lf 15033368672) (lf 113810124972175) (lf 113810124972175)) (lf 33538661720085) (lf 47834326425623) (lf 2056315)) (node (lf 10805764245) (lf 1153025970829394080) (lf 139103053652125) (lf 3162411)) (node (lf 88521357631633) (lf 468414498119122952) (lf 8781695141208057757862) (lf 138548129792016))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 62128917192721) (lf 1080995317913600174)) (node (node (lf 7674638256168252850312) (lf 1925240) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094124083) (lf 6241869907) (lf 139105067180221)) (node (lf 102815008776339) (lf 55530236715013) (lf 1008928926708908190) (lf 3342661)) (node (lf 15100813457) (lf 647245) (lf 62129454227529) (lf 10469965852))) (node (node (node (lf 13355901063) (lf 116561655005256) (lf 13355901063) (lf 13355901063)) (lf 7449600047) (lf 132505178546321) (lf 9445818464107210014928)) (node (lf 1220629) (lf 68723570745373) (lf 53332555816989) (lf 141304224686305)) (node (lf 51131384569877) (lf 8412634141899923931268) (lf 1153045214564941984) (lf 3277149)) (node (lf 6778429477) (lf 1679437) (lf 131957033566408) (lf 10604183582))) (node (node (node (lf 13490069641) (lf 131955623329876) (lf 13490069641) (lf 13490069641)) (lf 11216124826914795126800) (lf 14430134419) (lf 2007251)) (node (lf 117108525670533) (lf 516127) (lf 105181121517887267174711324) (lf 3244303)) (node (lf 122606218076311) (lf 127007486189767) (lf 486445941139210276) (lf 3187075)) (node (lf 3288653861) (lf 15906480269) (lf 62129722466349) (lf 15301640227))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1925155) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26390829498376) (lf 7449731143) (lf 110016824868412175078228012)) (node (node (lf 112710479126669) (lf 126458199326806) (lf 112710479126669) (lf 112710479126669)) (lf 16174686381) (lf 50583239802900) (lf 2023603)) (node (lf 2080563207) (lf 17248542909) (lf 121510733455517) (lf 3227927)) (node (lf 8191210140627843104910) (lf 127008023109831) (lf 9003074083391570215076) (lf 9664102416))) (node (node (node (lf 4630683653) (lf 15435874356) (lf 4630683653) (lf 4630683653)) (lf 1532067) (lf 53331750412361) (lf 7584211023)) (node (node (lf 927837190414786694) (lf 131956697071716) (lf 927837190414786694) (lf 927837190414786694)) (lf 32988905898004) (lf 122609976631447) (lf 1007675)) (node (lf 1319061) (lf 811075) (lf 9298154428528259072156) (lf 3326251)) (node (lf 15100813471) (lf 110514274869385) (lf 62129454243941) (lf 10469531676))) (node (node (node (lf 4764803079) (lf 15435874371) (lf 4764803079) (lf 4764803079)) (lf 15906218149) (lf 132506252353743) (lf 62129722499121)) (node (node (lf 5570207763) (lf 16912449656) (lf 5570207763) (lf 5570207763)) (lf 12819325083) (lf 16846135515) (lf 9445872513900345131228)) (node (lf 981886983818403986) (lf 97926681115943859833552900) (lf 6510313552) (lf 3162443)) (node (lf 417827) (lf 12175328519692063703106) (lf 66528037642313) (lf 10603749406))) (node (node (node (lf 4899020807) (lf 13422649416) (lf 4899020807) (lf 4899020807)) (lf 11745419407) (lf 1728595) (lf 9445818463007429755056)) (node (lf 46731190509573) (lf 139100906021021) (lf 68725987057749) (lf 3162371)) (node (lf 8117288054694580748428) (lf 56630151028807) (lf 6913040483) (lf 3342691)) (node (lf 94569074278532) (lf 7315497029) (lf 1007723) (lf 1597475)))) (node (node (node (node (lf 1597573) (lf 16107462768) (lf 1597573) (lf 1597573)) (lf 57177826164744) (lf 14027448519) (lf 139104396091597)) (node (node (lf 918828892453707908) (lf 14362280022) (lf 918828892453707908) (lf 918828892453707908)) (lf 3959857203) (lf 1098999269653364932) (lf 1859763)) (node (lf 10671546515) (lf 1548449) (lf 123709890928797) (lf 3293467)) (node (lf 18144022470673) (lf 7896134315035445444742) (lf 61029808136231) (lf 116557896908816))) (node (node (node (lf 10000343173) (lf 983092) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 53331750395977) (lf 7449731119)) (node (node (lf 79724190736521) (lf 15772467302) (lf 79724190736521) (lf 79724190736521)) (lf 4161159206) (lf 1108007568553951430) (lf 68727732019261)) (node (lf 32437673631771) (lf 1859779) (lf 123710025162959) (lf 3277117)) (node (lf 10805813393) (lf 114912455598217) (lf 66528037642343) (lf 117658213859356))) (node (node (node (lf 9597689991) (lf 1925315) (lf 9597689991) (lf 9597689991)) (lf 1433647) (lf 132505178579145) (lf 508966138500743216)) (node (lf 10403094675) (lf 1548349) (lf 14967070875) (lf 9335178535360133824700)) (node (lf 33537319477275) (lf 125908377215173) (lf 6510215200) (lf 3293515)) (node (lf 1466531) (lf 1925325) (lf 132506789404901) (lf 117658348077086))) (node (node (node (lf 9740205138888510980100) (lf 138551887888456) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8781505959783715618958) (lf 6107619411) (lf 811091)) (node (lf 10182981046450943836164) (lf 139100905906333) (lf 68725987057693) (lf 3252619)) (node (lf 8117414157133615890572) (lf 56629748359175) (lf 59930162520101) (lf 3342701)) (node (lf 319495) (lf 15906513101) (lf 2056427) (lf 13423108168)))) (node (node (node (node (lf 1335443) (lf 16912769148) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 14966972615) (lf 139104127590573)) (node (node (lf 96216999387271) (lf 15033262176) (lf 96216999387271) (lf 96216999387271)) (lf 12550824083) (lf 9003002017000365523092) (lf 16980549845)) (node (lf 14429642887) (lf 1450145) (lf 139103053717709) (lf 3293473)) (node (lf 1297054836638056464) (lf 40136939708425) (lf 495453140528185382) (lf 15771762704))) (node (node (node (lf 11074117765) (lf 14227767363) (lf 11074117765) (lf 11074117765)) (lf 7315234853) (lf 62128917192777) (lf 132507191861423)) (node (node (lf 7674566190327676371080) (lf 16107044971) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 34088216215574) (lf 1108007568553853078) (lf 68727664902204)) (node (lf 120407194837147) (lf 42336097181701) (lf 122609976598687) (lf 3227973)) (node (lf 123705863938193) (lf 1044945627757707400) (lf 8121032807) (lf 10469859356))) (node (node (node (lf 11208351879) (lf 1597560) (lf 11208351879) (lf 11208351879)) (lf 3154436111) (lf 132505178579089) (lf 132507057856689)) (node (lf 12013756563) (lf 33538661785629) (lf 1810525) (lf 8188182590)) (node (lf 51129505521685) (lf 117111747289221) (lf 123709890896033) (lf 3227987)) (node (lf 3020201989) (lf 1794243) (lf 131957033582820) (lf 10604077086))) (node (node (node (lf 9731907717) (lf 126458065109076) (lf 9731907717) (lf 9731907717)) (lf 3288702993) (lf 14698586323) (lf 2023669)) (node (lf 10537312389) (lf 4228341791) (lf 68725718491165) (lf 3350935)) (node (lf 279240771163602966) (lf 98531217785703672605851654) (lf 486445941139456036) (lf 3309935)) (node (lf 6912532487) (lf 13758931085) (lf 62129722662957) (lf 14362632278)))) (node (node (node (node (lf 1409359877) (lf 14227767348) (lf 1409359877) (lf 1409359877)) (lf 1925293) (lf 14966972559) (lf 1957999)) (node (node (lf 113811198713999) (lf 138553498501216) (lf 113811198713999) (lf 113811198713999)) (lf 32988906012708) (lf 5839142982) (lf 1024123)) (node (lf 10134659209) (lf 1597507) (lf 9298167940976811344076) (lf 3195179)) (node (lf 10805829789) (lf 468418346611163144) (lf 9076843046387410583718) (lf 86871887822876))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 13221798021) (lf 13221798021)) (lf 11879686285) (lf 101553901283135817486237712) (lf 1076488969238724782)) (node (node (lf 7674638256168252833928) (lf 16912449643) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8254906427) (lf 8255152219) (lf 141304224653533)) (node (lf 120407194820755) (lf 55531042086981) (lf 1008928926440472734) (lf 3211591)) (node (lf 1843361) (lf 745549) (lf 7584161893) (lf 138548935098396))) (node (node (node (lf 13356032135) (lf 117661166649416) (lf 13356032135) (lf 13356032135)) (lf 4058562945784431820814) (lf 132506252353681) (lf 9445818464107210014896)) (node (lf 29139004465171) (lf 11658617006051033448476) (lf 68725718605909) (lf 17249050865)) (node (lf 121506572230805) (lf 8412670170696942895236) (lf 9445746397716005126304) (lf 3342685)) (node (lf 6778298373) (lf 5436448837) (lf 1925227) (lf 138549069316126))) (node (node (node (lf 900799099506311300) (lf 14228062292) (lf 900799099506311300) (lf 900799099506311300)) (lf 11879702673) (lf 1744981) (lf 2007219)) (node (lf 954848892909928580) (lf 12819325087) (lf 123709890978005) (lf 3178773)) (node (lf 122606218076303) (lf 113812943986823) (lf 9003074085041039229124) (lf 3219847)) (node (lf 2617548809) (lf 8707854109071898083468) (lf 68726792429645) (lf 15302156388))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x127a464c36b093d 0x1a7c36c48cb86e2 0x1282467c2fd119b 0x19ac24248d188d2) (w 0x16f42be48d38d6a 0x1b6246ac5f30672 0xfdc04648d78cd6 0x1b4433c86cc91b3)) (q (w 0x165433882b28d9b 0x236e1b584a48da3 0x160e2c1867b0b11 0x85c17d81eb055d) (w 0x1c37686ef0e42 0x237631086d68b13 0xf6c04780990171 0x182401e835c8133))) (q (q (w 0x1aa4363848f0926 0x52205cc4770d2e 0x237e0b3816f058a 0x238636c866d0561) (w 0x238e299852d07b5 0x1242472c6730941 0x124a248c4990cfa 0x1a5c36384998d16)) (q (w 0x23a614682b091cf 0x11a424348eb8212 0x43c089801a91db 0x23c608484a291df) (w 0x12c62588685096d 0x125225bc52f06f6 0x182441248f386a2 0x21d247ac82d1062)))) (q (q (q (w 0x23de43e88810c12 0x8aa47cc6810d8d 0x1f7247dc2ff0602 0x1d2247ec89d035a) (w 0x6943e848ff8efe 0x19bc2bc4901837e 0x2416304857e9207 0x12d2483c3810b3d)) (q (w 0x14c425949098702 0x243633586d49217 0xd24247490f893e 0x244e1c184b09223) (w 0x60248ac1b10f3d 0x1c1408649178336 0x96c12b82ae9233 0x96e1a4849084af))) (q (q (w 0xa8a48dc4590ac5 0x1824366491d851a 0x248634b887e923f 0x1d3a491c697103d) (w 0x85c1e387250ec2 0x1024205890e924b 0x243e1c1801a8817 0x1c9e10b86f70e4d)) (q (w 0x15e2493c67d0969 0x1aac11549298ce2 0x24b60cd812a9257 0x207a383c77b0e0d) (w 0x124a497c7a501f2 0xee2498c51b0d2e 0x1c2a499c3b707d6 0x215c00d470b8dee))))) (q (q (q (q (w 0x19f436548579026 0x147430786cc926b 0x24e61c184b4926f 0x243a49dc1bf1045) (w 0x6fc439490f8656 0x24fe0df8882927b 0x12224a0c5f10d99 0x14c4258494388d2)) (q (w 0x251e35286d8928b 0x197a4a4c6a909a9 0x1c9410b494b8c12 0x253626b85628e4b) (w 0xf6a4a7c4c90ab9 0x158c20b84c307e6 0x235c25049518ac2 0x1f0c3e4801a92a7))) (q (q (w 0x45408b81110f93 0x20f447787ce92ab 0x1f324abc9550fee 0x23be41c87f311de) (w 0x25661c3837d10bd 0x96a4adc4ef0d71 0x1f4095495d8a32 0x25861ac849492bf)) (q (w 0x105c4b1c4cf0a71 0x16124b2c1890302 0x19cc1504967869e 0xf1c47f877092d3) (w 0xcc41cd48ff8c62 0x25b63bd86ec92d7 0x186a4b7c0070e42 0x25c62bf8585048e)))) (q (q (q (w 0xf1c003896d0e95 0x25ce146829e92db 0x15da4bac77b0e95 0x142426a49778cd2) (w 0x18542bf4979826e 0x25f614682ae92f7 0xb9e17382ef0455 0x15d2177c6f70de9)) (q (w 0x1b5237ac4850cde 0x77410446f78c86 0x1ad24c0c5bf12ff 0x1aa434949838d3e) (w 0x261e0748486930b 0xbf436c498989d2 0x7742e285789317 0x263e167831c931b))) (q (q (w 0x19724c8c469093d 0x197430e86650482 0x265621e854e9327 0x1a4cbc3390909) (w 0x121a376c6ef0dda 0x2092377c2a30ce6 0x1ad24ccc81d0672 0x172c1cf499b87ce)) (q (w 0x4d40b5499d886e 0x25be4b78216933f 0x85a4d0c4370735 0x19c415747218e42) (w 0x121c33586b49347 0x269e3348574934b 0x1ae23a5c74b078d 0x26ae24289a98cd6)))))) (q (q (q (q (q (w 0x26b619c85bd0735 0x1e3206bc0d70531 0x5ba4d7c437087a 0x19b436c49b18106) (w 0x26d627284849367 0x1b9e37486e7000d 0x121a374c1330309 0x13a42a549b789d2)) (q (w 0x26ee08084a49373 0xaca4dec3310909 0x135c24949bf851a 0x19cc15949c181ba) (w 0xbf43ed49c38946 0x271e0998168938b 0x1ae24e4c0850175 0x273615089cb8cda))) (q (q (w 0x12424e7c3f9091d 0x4cc06d49d186b2 0x275633682a093a7 0xe44ebc077016d) (w 0x276e28d849293b3 0x6024eec13702d1 0x3a415049df8266 0xe7a4f1c2db13c3)) (q (w 0x17cc35a49e5886e 0x27a623a84b293cf 0xb2e16582c90d25 0x27ae2fd82d90d6d) (w 0x29a4ebc08313ad 0x18a436a426784ce 0x27be298855a93db 0x27c62c283f50b01)))) (q (q (q (w 0x12524f9c3310921 0x19c42bb49f588ea 0x23b24fcc2a313ef 0x197a4fdc0e909ea) (w 0x1b524fec66507de 0x13d424349ff8c42 0xedc22c85d69403 0x2140b74a038766)) (q (w 0x281e29784ae940b 0x282623d852b095d 0x8aa505c355091d 0x18f2171c2e305d2) (w 0x9140b74a0d8832 0x18ac3168924941f 0x284e33785949423 0x188450ac1f10b2d))) (q (q (w 0x28662648146942f 0x286e288844d0ac5 0x1b5250ec5f10d91 0x238c3e24a1f8d3e) (w 0x1582471c81b1056 0x14c42b04a21888e 0x111c29785609447 0x289e2898562944b)) (q (w 0x28a629585030ab9 0x1242515c5f30d6d 0x10ec1d04a2d89ae 0x1ae2518c06d145f) (w 0x284c2514a338d3e 0x28de09a82cc946b 0x219251cc61f0b31 0x1fa51dc5cd0b6e))))) (q (q (q (q (w 0x1b2251ec08f0176 0x1542cf4a3f8c12 0x290e2d185da9483 0x168a522c3310741) (w 0xfbc2b14a478d36 0xbbe17780069493 0x167a525c52b0961 0x29362b585cf0d36)) (q (w 0x229a527c06d0741 0x165a528c5c90b86 0x26c0c44a5386d6 0x295e04a80bc94ab) (w 0x10ec52cc6210c99 0x29762b3859294b7 0x192a52fc3850771 0xdc0b74a618c42))) (q (q (w 0x29962b3859494c7 0x1a743674a6786d6 0x9ec43e4a698be2 0x174c1dc4a6b8f1e) (w 0x9ec3c64a6d88b2 0x14342494a6f90d6 0xbac172822a94e3 0x28e61b18a3894e7)) (q (w 0x166253ac0e91401 0x187c2d14a778ad6 0x29ee019849494f3 0x29b253ec69f0dad) (w 0x25d439b4a6d870a 0x21aa4bac345078e 0x161a53fc5cd0b92 0x2a0e3638a818d12)))) (q (q (q (w 0x2a1643783391155 0x99a46cc03911b1 0x73c14c405780ae 0xa662f5863e84cf) (w 0xe4a31dc5eb0c75 0xcac1c843938656 0xe3e195838e8723 0xd6a1b0c32906c1)) (q (w 0xca41ae435b8652 0xd7e194835e86bb 0x18f20fdc1cd03f5 0x17a430c463d8bd6) (w 0x186e2f4861a8c33 0x79a30ec5e90c39 0xb2406b41e78396 0xb262f58a0c81af))) (q (q (w 0x1812303c5e10c0d 0x178430146058bc2 0x11ce19284728c07 0xd121a3c321068d) (w 0xc8c1ba43458642 0xde6191837886eb 0xd0a1bbc32306ed 0x178c31843438642)) (q (w 0x15a62f285688c63 0x259a0f2c1c303c9 0x6bc4eb463f8d32 0x16ae2d58a6692cf) (w 0x25424ebc6951505 0xf5c05c49518652 0x28362f18a108173 0x2622d8c5b114b5))))))) (q (q (q (q (q (q (w 0x16cc50b4099802a 0x16260e185889423 0x1a379c6f3000d 0x1bc400346eb8dd6) (w 0x1bc638e8216800f 0x85a38ec71f042d 0x1d1c1e342178e46 0x1c8e3a483c68e3f)) (q (w 0xf1a3a3c74d078d 0x1d441e347498e9e 0x1d363ab8472878f 0x15a2239c75908e5) (w 0x1d9c2b4474f8ec6 0x15a63b285688ea3 0x1c7a378c77d0de1 0x1dfc375471f8efa))) (q (q (w 0x1c763bf871c8dd7 0x1c02391c77f0e45 0x1dec39b47018ef6 0x1d063bd87408e6f) (w 0x1d3a3a6c77b0e99 0x1dd439c474f8ef6 0x1e3ba80068e73 0x1d1a10bc775042d)) (q (w 0x1d8438747478eea 0x1c5e3b087168e1f 0x1d0a39dc7610e75 0x1d8437947438ec2) (w 0x1d263b087488de7 0x1c62398c7330e61 0x213c00d47198e66 0xf461e8801a8e67)))) (q (q (q (w 0x6a196c32d0035 0x1f9c00d43298652 0x1d66426801a8eaf 0x6a18fc31f0035) (w 0xcbc00d432b8656 0xf2e1e5801a865f 0x6a1ebc3d70035 0x20d400d4761908a)) (q (w 0x1d9641c801a8ec7 0x6a3b3c85b0035 0x20f400d477590a6 0x1df6424801a8ef7) (w 0x6a3bfc8410035 0x1e2c00d47e79036 0x6e3d4801a8f17 0xf6a00cc01907b5))) (q (q (w 0x3c1ed47a98fd6 0x5600a83da801f 0x1cca1edc80b0f51 0x73c06b47339016) (w 0x1d5e0e0875681af 0xc7a3acc8090eb1 0x744197431f8fd2 0x1d460e48750865f)) (q (w 0x1d3a2b4c1c90ad1 0x1ffc3b0474f8392 0x1d8e3f787628ec3 0x1d9a3b2c7f30ec9) (w 0x203c3ba4767902e 0x1dee3fb877a8eeb 0x1dfa3bec8030ef9 0x1f8c3f3477f8ff6))))) (q (q (q (q (w 0x1e163c2878a8f53 0x2e200dc7a30035 0x172c51840b9879a 0x26600480988f17) (w 0x161a3f3c1dd13f1 0x1a3435d87eb8be2 0x1a64248849509ae 0x20d60ee857c9037)) (q (w 0x20e60ee8929053d 0x218a41ec07514d9 0x25ba420c5cd0b86 0x76c422c291051e) (w 0xeea424c2a70542 0x213622c85d5069e 0x3c00a801910ad 0xd4c1dd484f917a))) (q (q (w 0x1972429c5d508b2 0x1b2a42dc60b08a6 0x1a2c494c6190496 0x1a5c249849107ea) (w 0x23aa473c50d11ce 0xa3415049f985fa 0x20741b588269463 0x11c41b686ec94b7)) (q (w 0x209a533c4a1094a 0x1b1a536c82d0c42 0x10ec32749299252 0x77414f4a838b8e) (w 0x2a261988496950f 0x2a2e515866d150d 0x2a362bb86690d69 0x25b6236846b12d9)))) (q (q (q (w 0x24aa547c4370741 0x24ae36686cb0482 0x2a460f681f312dd 0x2a4e142827f0455) (w 0x164a54ac2fd0f99 0x2a5e2b3862103e2 0x2a662158435078d 0x297254dc68b0969)) (q (w 0x178c3254a9d83e2 0x70c1044a9f8bc2 0x11ec4bc4aa1838a 0x36a4bcc6a90a6a) (w 0xf1a551c47d0232 0xe042d14aa589b2 0x1d243b68606954f 0x2aae1f3848a9553))) (q (q (w 0x2ab62e485bf1151 0x152a557c4d90909 0x135c4a04ab189b2 0x1b241fc86189567) (w 0x2ade26e854a956b 0xfdc0474ab99532 0x2af60f885949577 0xeca55fc2fd0db5)) (q (w 0x4044704ac186fe 0x145c4884ac3896a 0x14dc29a884e958b 0x192453486d4958f) (w 0x2b260f782b294d3 0x2b2e2b386210b21 0x1e40078445017d 0x10d42a84acd8106)))))) (q (q (q (q (q (w 0xbde17b86d8959f 0x70c0e485770ff9 0x1eac1c087b495a3 0x2b56310864895a7) (w 0x2b5e0da819f0f05 0x15d2489c11b1225 0x1a7c5154ad98be6 0x2b7639582de95b7)) (q (w 0xc7256fc0dd0925 0xe41ae4ae185e2 0x46c49c4ae387ee 0x2b9629b84b09273) (w 0x1ae2573c2f90569 0x2bae16a8ae98d46 0x2bb608c811b10ad 0x2bbe12882530dad))) (q (q (w 0x2bc619283210909 0x2bce12882530db5 0x178438f87690c09 0x9f4378872895eb) (w 0x1ca6013857c84fb 0x2bde34d8381095d 0x9c1a182ef0e79 0x17942bb4af98642)) (q (w 0x2bf612882ae95f7 0x2bfe0e281c30415 0x15da580c04b0b29 0x1245804b038ace) (w 0x2c1601385789603 0x15d2583c3df0685 0x77c3944b098ace 0x2c2e213874a8e53)))) (q (q (q (w 0x2c361f283e90af9 0x2c3e42c86df10a1 0x23ea588c4750925 0x178c36a4b138c22) (w 0xfa42ba4b158bce 0x2c661c08598962f 0x1b1a58dc475092d 0x101436a4b1d8be2)) (q (w 0x2bea590c54f163f 0x8c435b4afb8bc2 0x269c35b4b238c02 0x2c96213839e934f) (w 0x15f2593c03f0651 0x159c33a4b298d66 0x18044bb8b229657 0x2cb6012820a9647))) (q (q (w 0x3c00c80150ec1 0x2cc623a8908965f 0x2c9a52bc28914ad 0xf8c37a4b278396) (w 0x17942ba4b3387be 0x1a9c36b4b358bc2 0x2ce62b28578966f 0x112c31983870845)) (q (w 0x1e7259dc537013a 0xcaa59ec7810a36 0xf8c4694b3f8032 0x1db43014b4187be) (w 0x1de43184b438e92 0xde43a0874a968b 0xc745898666968f 0x2d2635086b89627))))) (q (q (q (q (w 0x6400780150ef5 0x11ac2424b4b9116 0x1474284884e969b 0x2d4635586ce969f) (w 0x2bb65768ac70961 0x18c25a9c5670af1 0x1aa44274b558eee 0xa240d4831c96af)) (q (w 0x11740d48b1296b3 0x1652589c6df0512 0x159c2d68a9d080e 0x11d457b4b5b83e2) (w 0x2d761b184b095ef 0x167c2cc82690455 0x1b2c30886890d56 0xe041dc4b5f8d9a))) (q (q (w 0x113c4274b618ba6 0x1aac3644b638886 0x2d9e198839c96cb 0xd725b4c015164d) (w 0x124c24a83f3001e 0x18cc4ac85a096d7 0x2abe2358aae96db 0x8aa5b7c5f30c9d)) (q (w 0x19d2143c2870502 0xe3425a4b718552 0x139c2f986f496e7 0xdec1c18b3e96eb) (w 0x6400a8774967f 0x4dc0b24b779172 0xdec29b84ae96f3 0x24cc1b083b696f7)))) (q (q (q (w 0x73c4c283da96fb 0x7ea0e7c32f0656 0x2dfe2cf859904d2 0x1ce039845d0771) (w 0x2e061dc80330761 0xeca5c1c3610761 0x11441d94b8580a2 0xcb203cc079069a)) (q (w 0x21c0b74b8788fa 0x2e2e04d80ba9713 0x109c2a742838506 0x2e3e5788836971b) (w 0xdd25c8c3f506b9 0x1cec3b64b93809a 0x9c5cac603068a 0xcb25cbc4870476))) (q (q (w 0xcfc4694b998706 0x7dc1594b9b8bfe 0x10142018590973b 0x2f401680ba973f) (w 0x2e8e1f5884e9743 0x151a5d2c0d30291 0xf342914ba7886e 0xb404745238a52)) (q (w 0x1582294c0bb017a 0x2eae2998ba98882 0x6140c1826b014d 0xfec0b1808e84d7) (w 0x2dc05e823f006a 0x8fe36e86c682c7 0x1b1a5d6c50d0921 0x1541c84baf8c12)))))))) (q (q (q (q (q (q (q (w 0x242e08a890a9763 0x29025d9c5f10b05 0x182c333405380a6 0x2ed653c86da9483) (w 0x153a5dbc4ef0a95 0x26c0c04bb9886e 0x2ef621e864e9777 0xe425dfc0750659)) (q (w 0x1b6a5e0c4b3082e 0x4244684bc38c42 0x1b9c39a8344978b 0x2f2630b86ce978f) (w 0x101c31486a71249 0x2f2e24f86db0db2 0x23225e6c6a70db1 0x15ac2c04bcf9426))) (q (q (w 0x2f4e23a84b497a3 0x1b525eac4250cc5 0x8dc57a4bd78c4e 0x10325edc57917b3) (w 0x189c1b2840b8816 0x2f7623a848e881b 0x62c0c4819f028d 0x2f7e1a7848e8317)) (q (w 0x199a5f0c50d0d99 0xb6c35c4be388b2 0x2f9e34f84f517cb 0xaba5f4c4590ac1) (w 0x21625f5c1c5038e 0x2fbe3708bed8d3e 0x1a7c33a4bf18aba 0x123c01e849297e7)))) (q (q (q (w 0x2fde2738af097eb 0x2fe607d80cf063d 0x262441b8bfb8926 0x2ff619282ed0f4e) (w 0x1e245ffc1931329 0x5bc3e3831f0106 0x3740d881370276 0x20dc4c484890f4e)) (q (w 0x2ff43658b0f17f6 0x13442698321064a 0x134e40c88590992 0x2fee19083250911) (w 0x1b342f881dd0af5 0x15ee42183270642 0x64c2bd8995161d 0x1f1c18f80830f12))) (q (q (w 0x4dc09d82ed02de 0x37407487a70362 0x1a5441b881917f6 0x132442c84d30d2e) (w 0xc9c1928bf28277 0x15ee40c84d3851a 0xa3433a413b8276 0xc945f8867497f7)) (q (w 0x20fc0df828d064e 0x206426784c90276 0x3f41a884908277 0xc8c2e389a097e3) (w 0xd3c4194bfd8642 0x210c2e085749803 0xc9c19085f10c12 0xc9419188f09807))))) (q (q (q (q (w 0x30161be859891e3 0x237a603c5c30af1 0x69c0a14c098112 0x11042ad4c0b8366) (w 0x1a6c58c4c0d8a5e 0x30462e6839c981f 0x304e190832300c6 0x305600c800f063d)) (q (w 0x158460bc4150311 0x20dc26b8af09833 0x30760ee8b529837 0x307e0d881a50285) (w 0x4ac03d8c131065 0x3042609c31f183e 0x12d2608c3210646 0x211c59f8c218d36))) (q (q (w 0x25f442c81f10a2e 0x1fa43e382fd0d3e 0x19d400584751096 0xc9440c828d064e) (w 0x6459f8ae49847 0x308c34f88590a2e 0x1fa40318c111066 0xc9c33a800b1096)) (q (w 0x308e1928819051a 0xc9c19081dd180d 0x20cc0368c10980f 0x210c34c8495069e) (w 0x4ac0dd8789180e 0x1e2623a88191846 0x1a6c1c0856b16fd 0x20cc42388431847)))) (q (q (q (w 0x16942e685b70b86 0xc7c0698788984b 0x2fe434c849506b2 0x210a3c4cc1b08ea) (w 0x20643c48c27980e 0x91c0f347898276 0x30ae1a7881a9853 0x18c24a8c111801)) (q (w 0x694609812b01b2 0x210c3e381010d32 0xc8c60388f10946 0x300640c8bf9064a) (w 0x4ec60d87891076 0x304617686cc8f13 0x11d42498699184d 0x20645fc8c011076))) (q (q (w 0x1e9c2748b8e97f3 0x20dc0df81b1107e 0x306e17e87c69803 0x128c41d4c27822a) (w 0xc8c08082b1184e 0x4cc3d34c27864a 0x122460987c701d2 0x1f1e190832511e2)) (q (w 0x2af2478c69b1211 0x1b2a484c3270646 0x11f46094c2d85da 0x1a7c42c86950d26) (w 0x2424423856b0d36 0x309c3e3883b184a 0x301c33a88430d3a 0xc9440c80d7051a)))))) (q (q (q (q (q (w 0x1e245fc8837064e 0x37424447c78276 0x2fe441b87c71827 0x1e2409d8321064a) (w 0xfac2088c148277 0x6fc2b1855d0922 0xd3c24a47899096 0x1a5c28d86ce8f8f)) (q (w 0x3096601883297f3 0x1b225c1cb811705 0x1a5c5384c2785d6 0xc9434e8674985f) (w 0xb40954c31864e 0x1582016c0f702de 0x105c25a4c338892 0x68c4af4c358966))) (q (q (w 0x4ee09d8854986f 0x30e624983f30929 0x12ca61dc50b0921 0x52261ec4af00ba) (w 0x45c25842cb8596 0xe261c484b0987f 0x50c00a8c418236 0x310e00885150a22)) (q (w 0x12e2622c4110029 0x18242c04c478236 0x16e02d84b49893 0x127a625c34f0afd) (w 0x1f1a626c3250646 0x14dc00a47c78d32 0x2b1634b8ac4989f 0x3e44ed4c5188ea)))) (q (q (q (w 0x314e23a89db8d2e 0xc841928c130255 0x1d425884cf183e 0x445fe88330706) (w 0x313c0a14c1f822e 0xe0c62884b1099e 0x2ff44194c4f8022 0x307c41b8c53189e)) (q (w 0x45c42586ad161e 0x315e18d812a98ab 0x3166193832517f5 0x31542bdc57b10b1) (w 0x313a62ac83b10aa 0x313e23a811713b6 0x315262dc2db0541 0x286262ac13b189a))) (q (q (w 0x300c36486c7058a 0x313c4198bfd10a2 0x1a7c42c869718a6 0x212c40c8c590d3a) (w 0x30943664a198022 0x1e9c09582ed00ea 0x135c27480dd10b2 0x2bc42448c0117ee)) (q (w 0x286441b8c1f10a2 0x286608b8321064a 0x4ea49ac68b1269 0x286662a88551432) (w 0x2bc626884c90925 0x28645fbcc4d1075 0x300e21285469433 0x2eba60fc385076d))))) (q (q (q (q (w 0xfd46224baf8d2a 0x309636385630aba 0x50a622c68b0d95 0x1b320a1c4cf0a62) (w 0xb143708a499492 0x302c0a480150a2a 0x133c298852f0286 0x15720a1c0111096)) (q (w 0x212c6058c430dc2 0x6fc2ae42c58022 0xb142648c0b8dc2 0x4ec626883b0286) (w 0x316a09dca19107e 0x133c4a74143851a 0x253e07f812a858b 0x2e3a50cc44d0ab5))) (q (q (w 0x15ea5c7c4d70a1e 0x1b8c2b1413b8276 0x313e0df85629887 0x305262ac6ab050d) (w 0x24244234c15802a 0x2d963048b649213 0xe2260ac84b1829 0x1ec4294389822e)) (q (w 0x16942e8890890a7 0x317e06e812a98bb 0x1f1a630c24d0c35 0x14cc2ad4c6388f2) (w 0x319e031812a98cb 0x304a51fc695147d 0x304e41b8321064a 0xbb4269c4d310b1)))) (q (q (q (w 0x304c40c813b02d2 0x3a42444b8f971e 0x2e3a609c321064a 0x20dc60987a70372) (w 0x6fc2b04b8f9032 0x6fc612878898d3 0x3742488a7108ee 0x1a5c36582cf0542)) (q (w 0xa34425869f10b2 0x9aa3c4cc590d3a 0x4ac02784150166 0x2fbc3c4404f8306) (w 0x2ce40c8c59171e 0x3164059850d17d9 0x1b1a059c819171e 0xfac1f7848f0d16))) (q (q (w 0xbf415844158d2e 0x2e3e03d83b28f13 0x156a5f6c1a70a81 0x23c25f7c5130342) (w 0x4041584c2588fa 0x31ae04380be98b3 0x1c043964c6d88ae 0x2dec60d8ac298df)) (q (w 0x16ec56588470d36 0x2ff4419837b0646 0x211e42a80b3107e 0xf4403a8c5d076d) (w 0xd3c3e380fb01e6 0x20cc1bd88471086 0x2cc41f87e917fa 0x197a423c47510aa))))))) (q (q (q (q (q (q (w 0x28fc53982810c6e 0x1fa41468c31161e 0x214430486ad1096 0x173c4844ac39032) (w 0x211c4288ac30b4a 0x211e28b8505182a 0x210c42a8c071031 0xee2423c8471213)) (q (w 0x211c5fb4ac386fa 0x2fde20883b2908f 0x301e08b84b100ea 0x134a4b0c0fb12c1) (w 0x1d409544d3908e 0x134e2698818908f 0x135c2698485106d 0x1212269c321064a))) (q (q (w 0x4041594c1589ce 0x30c458786c69837 0x1ab42698819051a 0x242442886090d2a) (w 0xd3c5ee4b0f8af6 0x300417681689863 0x304c3d3848901ba 0x20dc09d8321064a)) (q (w 0x2c3c5fe88331862 0x1a5442a80b3107e 0x313441d89090af6 0x12ca059c81909a6) (w 0x30a42bf413b88f6 0x19f434684d38b0a 0x1e9e0798c628af7 0x123a419c6dd123d)))) (q (q (q (w 0x14f2484c50d0d2e 0x9140f34b0f879a 0x300609e82cc97fb 0x1d92609c8e50565) (w 0x21ec00a800f0032 0x12cc1c68b869853 0x1d925c3c69b0962 0x59a62ec0f101ee)) (q (w 0x18f2638c513010e 0x11a4251426584ca 0xf4246836098e7 0x167434d838e98eb) (w 0x1a6c5984c778b36 0xbd417d89249663 0x31ee273854a98f3 0x1b3263ec03f03cd))) (q (q (w 0x2d4263fc2ed0dbe 0xbba5a8c22b05ce 0x26aa640c0e301d6 0xb1c0a349ab89ce) (w 0x11042268014858f 0x92c161822a9907 0x2dda161c6cb0d8e 0xa825bbc8b9001e)) (q (w 0x1a646184845908a 0x3216089892c9863 0x1252643c2c70305 0xb6c4ad4c8981e6) (w 0x1c9c5a2495b8d3e 0x1b5417d82f5080a 0x64c2a74c8b8db2 0x1b22647c439191b))))) (q (q (q (q (w 0x324633d868905da 0x2b22488c50b1221 0x1c943798ac98216 0xa7c11b86ba9927) (w 0x1342514c9585b2 0xdda64bc10b0566 0x233c3e04c998806 0x18842c94c9b822a)) (q (w 0x327e19c8578993b 0x1982650c5f115a1 0xd8c0304ca388b2 0x243648684a0994b) (w 0x1ff2653c69b16fd 0x170c3f688011846 0x308e2d285cd0b6e 0x32a60e381c50565))) (q (q (w 0x1d5a655c6190d91 0x3c656c0150032 0x32c623a87c6995f 0x32ce2f882cf0d9d) (w 0xe6a58cc56b1631 0x135c2a34cb587ce 0x32e60ca8994996f 0x19d2239c74708e5)) (q (w 0x32ee0e481c708d2 0x32760e481c51939 0x52476c4e711d9 0x103c63b4cbd883a) (w 0x12f42394cbf8b3a 0xa9416d87a088e7 0x70c0e380dd01f2 0x17fc1a142a58fc2)))) (q (q (q (w 0x70c00185790aee 0x170c4084cc18392 0x3bc38187391982 0xc0e382db0546) (w 0xa7c3f081c3000a 0x71c3f687c70ffa 0x1fc415287e10386 0x1ce66338afe8e07)) (q (w 0x20442e68ca90202 0xa7c16d87a10362 0x1fc40e182a50e06 0x7243f0867508ce) (w 0x32ea152c69f038e 0x26f2152c2a50d3e 0xb3c4a0470389ae 0x1f840e1891c9283))) (q (q (w 0xff41268618937b 0x2b3e2728ace9977 0x170c4068a3f0ff9 0x14543654cc18b92) (w 0x3a416787a11987 0x70c0e382a3053e 0x1a2c24b4cc58fc2 0x27ce06e89f2998f)) (q (w 0x69418e82cf053d 0xbc43f081c3038e 0x1f045f58aa104e2 0x71c0e282b30212) (w 0x330462a880c9993 0xa7c167831d0b92 0x70c40381c11992 0x6945f582f10fc2)))))) (q (q (q (q (q (w 0x71415981090f82 0x20441528815038e 0x2bfc0318c568383 0x20344de80dd0b92) (w 0x204415288150dbe 0x71415981010382 0x311453841c1838e 0x3ba152c6970a1a)) (q (w 0x1400182e118de 0x158a001c2150422 0x6fc60582118822 0x1d5c48483f5002a) (w 0x3ec079868b0d52 0xb3c1528be10d96 0x8562868697100e 0x13f2538c6a50ce9))) (q (q (w 0x19ac24f4c4587c2 0x32b262acb210806 0x14540d9852b005a 0x31be0e087f5100e) (w 0x18c02a8c2315fd 0x7043fa84b50256 0x4046544c239022 0x1e840d88c231953)) (q (w 0x71c15180dd01d2 0x19f433b87e10386 0x32ba611c6970fe2 0xb3c5594cad900e) (w 0xd4c03d83b69567 0x30960888c24995f 0x12c4499847b1979 0x1d5c08b805311e2)))) (q (q (q (w 0xe042cc8caf184a 0x1fd4403869b0ad6 0x16bc64e47578382 0x31ba403c8011022) (w 0x14540d9852f1492 0x1a0434587a10966 0x8543f88cc501d2 0xb3c15181c10fea)) (q (w 0x71c3f081c3053e 0xf942418472842b 0x151c1cd86750c4e 0x1a7425a83630daa) (w 0x140e386810d16 0x1fd440287e50392 0x10dc40885c70382 0x1465b86ca800b))) (q (q (w 0xb3c10a87f9086e 0x71c65482a3053e 0xa62002c7e10386 0x85632f86670826) (w 0x17343fe87570fd9 0x82a239c8110b86 0x69439c475780c6 0x2fac39cc2fd0f82)) (q (w 0x1f9606e82a28f83 0x70c0e384730f82 0x16dc39c47c18fc2 0x25f44de80dd1022) (w 0x1f840e287c11002 0x1f0623a88f28e73 0xd6a39ccca90e71 0x6c418e47f1807e))))) (q (q (q (q (w 0x1ff617882cf04e2 0xe1c31cc6390b31 0x183c2298666900b 0x2b443458a1c937b) (w 0x143f685d111e2 0x71c14f8c23059e 0x1f840e087f50386 0x32a440687390b4a)) (q (w 0x2922002c80d100e 0x328436448078a22 0x12cc167868b147e 0x71c654829f1846) (w 0x1f840e087f50386 0x203600287390b4a 0x20046548b5d0b29 0x7240e2880d0d36))) (q (q (w 0x1ce42d281c10fea 0x287607482a2901b 0x3a43d087fd0411 0xa8c39c85a5038a) (w 0x71c3f081c3053e 0x1ce60aa854a838b 0x2fac0e2800302ba 0x1f840e1829f0546)) (q (w 0xbb449b4003838e 0x29262298c4e838b 0x14bc2958cad0a22 0x1440680030ff2) (w 0xe0e087f5102a 0x5bc248869915c5 0x23c43f640058926 0x2a842db85cd1002)))) (q (q (q (w 0x1e8464d8beb0ffa 0x19d4233829f05b6 0x7240e181c70d3e 0x1f8440881c10fea) (w 0x1a6424940038006 0x11cc40041c18a1e 0x72640885a50b6e 0x2bfc0318ca918ad)) (q (w 0x71c00182a301ba 0xe0e481c30fc2 0x1d3a0e1c3270ad1 0xc9c3a841c7864e) (w 0x11ce1fe8c608393 0x7122b4c3f318e9 0x16a453241c58dbe 0x1d462d48a5c8e9f))) (q (q (w 0x10523d0c69917bd 0x1a545b2441587da 0x1fb60db8c708fc3 0x2a5a05cc5050171) (w 0x169c56547f58b66 0x1fe62788b9a8b4f 0x2b623fec5e11551 0x16b454e48018b76)) (q (w 0x20462d68b52901b 0x14fa40ac22f1645 0x168229dc53b07a6 0x2cca29fc59d0d06) (w 0x13c45a0459d87c2 0x1036214840c8b43 0x29761db803d16f9 0x29962db85c31141))))))))) (q (q (q (q (q (q (q (q (w 0x121254bc1dd1239 0x19c4b68c81154a 0xe6c1ce842f084e 0xf1a54ec00301d6) (w 0x2da2550c4d909ca 0x2acc41a4aa58032 0x2aa62e08839132e 0x1b34559ccbb02dd)) (q (w 0x30c580896e9597 0xa8c14f82510576 0xa344be82b30412 0xa7a4b7c00303e2) (w 0xa344b782090462 0x7c151496f83e2 0x25be059828d12de 0x7c42d68ad18416))) (q (q (w 0x178c56cc1dd0ace 0x178c4b74ae3901a 0x7c42d6820b101a 0x72433a496f8ace) (w 0xdac08282a905de 0x127c25088cd06da 0xcec57fc0030166 0x11a424284690672)) (q (w 0x3ac07382de9647 0x2cce0f182a285bf 0x2f1a5a0c469132d 0x7c41594b538006) (w 0x2d961fa86cc96bb 0x2a825b4c3f30fe1 0xc4cb84891902 0xaec15e82ae9737)))) (q (q (q (w 0x9444d18592978f 0x203444a49a384a6 0xe6c2338a8897d7 0x22945974c23893e) (w 0x318622c8558965f 0x31be17685151595 0x116428781b90ac5 0x2407f4c718dc6)) (q (w 0x17d42ba4c758022 0xaca64dc66f066a 0x121264ec105052a 0x3b2650c4f11336) (w 0x3b600186e70dfe 0x15420f2c22f03c9 0x6445dc4ca98872 0x42417e8952995b))) (q (q (w 0x25de4bb8a2a92a7 0x32be3c181950f3d 0x32bc0c881930f01 0x10f421c886a995f) (w 0x3c00c87849977 0x157265ec797002a 0x144c2af42118422 0x19ac5eb4cc188a6)) (q (w 0x1f9c2418834998b 0x7742e185f3151a 0x193411987fc9993 0x1240864ccb8c92) (w 0x12c2666c2b1055e 0x2492667c05100aa 0x15e42bb83e70bee 0xe045044cd18006))))) (q (q (q (q (w 0x1a9436a4cd38d36 0x335e3a2837699ab 0x3a66cc5c10735 0x1b1a66dc4550892) (w 0x152a66ec9290c2e 0x283266fc54f07c2 0xc4244a0d8006 0x2a460018a909093)) (q (w 0x1a373c0030dcd 0xc37540078006 0x25b6001896c8dd7 0x1bb2177c00305dd) (w 0xc37946ed8006 0x1c9600187248de7 0x1c82393c0030e4d 0xc37847218006))) (q (q (w 0x1c76001871c8de3 0x299a10bc003042d 0xc4924a678006 0x9f6001827c924b) (w 0x2f2a57cc00315f1 0xc6454bcb8006 0x31e60018c789917 0x3202422c0031089)) (q (w 0xc6494c818006 0x324e21389248007 0x338607880f710ad 0x31143a3c7470eb9) (w 0x3116261853c8ebb 0x1dca58cc5d11631 0x101c1b686310dda 0x22123b9c8c9093e)))) (q (q (q (w 0x10e43ce4ce383ba 0x32041e34ce590de 0x91c11e866099cf 0x1be637386f899d3) (w 0x1dfa675c4370c99 0x226400c800f002a 0x33be17783c699db 0x33c621383650735)) (q (w 0x139c245829d1351 0x33ce0da831c9353 0x33d615986710b25 0x33de0fa82fb12f9) (w 0x5b60b6817902dd 0x14820bcc3f316c9 0x2d9636486cd0d52 0x5ba67cc1dd0545))) (q (q (w 0x51a67dc24d0496 0x4aa06cc0d909a2 0x13e2268c117199e 0x12c267ec71f0eb6) (w 0xc7267fcb870722 0x25f2120c24b0482 0x31e44928a7d04b2 0xb6416984f109be)) (q (w 0x340e1b2849e9a03 0xdac1b68c810391 0x341e06180ec9a0b 0x18c2684c42712d9) (w 0xfbc2ad4d0b84a6 0xccc6774d0d87f2 0xd4407d84909a1f 0x124401783b29a23)))))) (q (q (q (q (q (w 0x77446a4d1386a2 0x345634782cc91ab 0x7ec2d14d178d12 0x17ac22c865c9a33) (w 0x1a543644d1b8bd2 0x160268ec5e90bde 0x312a3f8c57f0fe2 0x17b42f486990ba2)) (q (w 0x17bc34b86c89897 0x31f42bf4d1f8bd2 0x1bc439a4d218b02 0x8c2418b0704b2) (w 0x1f9c2be864f0c96 0xb4c5468981041e 0x7742f98a8b05b2 0x349606e891c9a47))) (q (q (w 0x1662693c1dd041d 0x17b42f5859b00be 0x1d2c3a083769a53 0x311e1c68c469a57) (w 0x25f2591c69f1645 0x1a7c46e4d2d83e2 0xd3c34c857e91bb 0x1542697c5ed0bd2)) (q (w 0x1542698c19509d2 0x31f42c04d33832a 0x34d62f685e9043e 0x1b469bc1f10419) (w 0x34d42ea8d3990d2 0xf3c1ec83d5197a 0x21a4036820e9a6b 0x15fc2c385d503a6)))) (q (q (q (w 0x32f42f685e91a6a 0x9c41e783d907aa 0x34d645e85b70512 0x33b469dc4e70a8d) (w 0x175432e8d1b084a 0xf641ea83cf0bd6 0x230418c8d390bd2 0x34d434c869510f6)) (q (w 0xa2465e88bd0b6e 0xf641ea83cf04e2 0x139c4d484849a37 0x34d63108a1e9353) (w 0x22e41868d1d1182 0x346e18c88a51a36 0x16042c3834f0bb5 0x34e634c85ed0bd2))) (q (q (w 0x20aa69ec5fb1249 0x34fe138820903ba 0x346e68d85ad03e2 0x15642b081b90a4d) (w 0x350e17a80029a83 0x2d1266bc2ef19ad 0xd726a2c7270bf2 0x1b46934d478066)) (q (w 0x174c2e78869165e 0xf641ea83cf0b4a 0x229433b85809a93 0x7a40e981dd0b36) (w 0x1b46a5c20d041e 0x32f42f482710b9a 0x346c45788bd0512 0xf3c1ea83d90bda))))) (q (q (q (q (w 0x17ac6a54d4d8bd6 0x34826a5c5ed0bd2 0x353e2f685e9043e 0x17ac1d183190cb9) (w 0x264443d4d518bd2 0x247406e8d51092a 0x21a4607888b03fe 0x22bc2f585ed1a9a)) (q (w 0x2cbc69f83631a36 0x14fc33b86851a9e 0xf642f68d4b0b36 0x22bc2f583cf07aa) (w 0x7ea69fc2711a36 0x160433b8d299a52 0x74c0ee8d4d914a 0x9c469f81e90412))) (q (q (w 0x346c45785e9044a 0x34a42cd4d3f8bda 0x170c4528d4f0cee 0x22bc45e82251a7e) (w 0x34a62f585ed1a36 0x353269fc5c91179 0x7a4104898103a6 0x35362f685e9044a)) (q (w 0x17cc32783991069 0xc6436488c11a46 0xa340ee829f059e 0x166c33b8d4f165e) (w 0x22e469f8d4b1a9a 0x17ac2f782711a52 0x177c1ec83d5079e 0x346c45785ed0bd2)))) (q (q (q (w 0x34fe071887a9a53 0x230437d8d1f0dd6 0x7c1ca8d2300de 0x77454b85dd041e) (w 0x169442585df0ada 0x11c433a46fb8c82 0x1c940e486f31a47 0xa7c16c82d30e4e)) (q (w 0x2bfa6a5c1ff00d6 0x23326a6c69f08e2 0x177c6a6800305ea 0x19d26a6c28d1096) (w 0x76c6a64d51838e 0x1a7c6a5820f03aa 0x174468e88691182 0x7ac0f786fb114a))) (q (q (w 0x1694457884b0bbe 0xbec6a146fb851a 0xabc64e81d503b6 0x212c2ef86fb0412) (w 0x354237dc28d0b4a 0xbd42c487210196 0x7540ed806705f6 0x82410682b3055e)) (q (w 0x233c3ec40cb851a 0x22642b08d438a62 0x352e1cf899d084a 0x1bcc0e380c70ce9) (w 0xb6416987250e42 0x7fc035891d053e 0x32c0f581ef1a96 0x15b468e88c10d3e))))))) (q (q (q (q (q (q (w 0xd8c1c088690bba 0x1bec5a5869b0b46 0x9c4320828b0152 0xf3c11285eb043e) (w 0x17b42ef83d907aa 0xa342d288af1096 0xa246a48cbc8517 0xc5c186828b1172)) (q (w 0xf541e782710632 0x34a468d88af07b2 0x41423884a08517 0x1bee06e8a30862f) (w 0x3474460869f0195 0x17444348319061a 0x7a410481dd114a 0x212c2ef82710516))) (q (q (w 0x34a42d28d1b115e 0x17402c818a8197 0x32c415428b8022 0x346e293855c8197) (w 0xcaa68ec28b0fb1 0xcaa01ec03d019e 0x6bc09580f701e2 0x17bc34b86c69a53)) (q (w 0x26cc1574d498bd2 0x352e23a89089367 0x143434b847517e9 0x354e14e848a9a9b) (w 0x15da6aac46f093d 0x21a26abc2350476 0x16a42da88a51a5e 0x16b40f8897e9ab3)))) (q (q (q (w 0x357603e83b89ab7 0x16026afc4d71805 0xce460e4d618d32 0x246637589189ac7) (w 0x1ba5e7c36b179d 0x42c51a406f8df2 0x7c45e746f986e6 0x2f3e24686ce946b)) (q (w 0x359635084df0d69 0x2344243810118bd 0x4542584c5f88d2 0x12d45d8812a9acf) (w 0x16e02f805a9ad3 0x24926b5c7270ef1 0x1a7c35b4d6d8c4a 0x35c626d8a0c9adf))) (q (q (w 0x24926b9c1d3054d 0xe426bac5f70bea 0x74c2c34d7780b2 0x35ee01d81e69af3) (w 0x5ba6bec2cf0541 0x283436a4d7f8622 0xa7a6c0c69f09b6 0x18ac36a4d83851e)) (q (w 0xce426f8b4c9b0b 0x362637887689b0f 0x2292588c6971621 0x116c2ad4d8b9896) (w 0x1c840f786ec9b1b 0x1b3a6c8c2b31b1f 0xb4c35b4d938d2a 0x14346a44d958d46))))) (q (q (q (q (w 0x365e31487209a93 0xa8426b82cf0d99 0xdb43764d99890e 0x17a434a85869b37) (w 0x362c4344d9d8bda 0x42c01086ec9b17 0xad464e8209041a 0x1dc43188d0b04b2)) (q (w 0x212c2ef874b0e46 0x36862348ca09b3f 0x12426d1c2cf0df5 0x14546084da58066) (w 0x11a46cc4da78dc2 0x20aa6ccc28d0bd2 0x19f44854da99462 0xc7436483030cee))) (q (q (w 0x36644458da9059e 0x21ec6d387b901d2 0x8942f786e11a92 0x20ac06585e90452) (w 0xbd46964303837e 0x325c37985890386 0x177c23480e30cea 0x774012828d1096)) (q (w 0x119c57f88689a93 0x1a642488493069e 0x7744528d4910f6 0x9406e84d70d3e) (w 0x28c435b829f046e 0x2304146869f0d72 0x83a57fc82b0606 0x1bcc031872515e6)))) (q (q (q (w 0xa7407180eb0256 0x352642585df01ba 0xa42c4810511a1 0x212c2ef891d1286) (w 0x11a464b82d305b2 0x9541594d99851a 0x1bcc08087250562 0x366407180eb1a92)) (q (w 0x212c2ef8469192e 0x366616982d9051a 0x1ccc6d4c0711909 0x5bc099803911b2) (w 0x143c07c849102d2 0x366443d4dab843e 0xb3c16d87b91b56 0x6fc46787d915fe))) (q (q (w 0x2bfe41583031182 0x45415882fd0fb1 0x1dc67f4d998202 0x1b8c09583ab08c6) (w 0x3742ae855b09a2 0x202c35c8a3109ae 0x12c40df83d5079e 0x4ac0f787569b57)) (q (w 0x1d5e06e829d1a92 0x34b417882fd1a39 0x3c45c38733115e 0xf64114880b01ee) (w 0x34761468d990962 0x35261d683a70b05 0x1a6c2c3867d0965 0x352467f83910066)))))) (q (q (q (q (q (w 0x202c0e981dd114a 0x12c42f685e907aa 0x36b634d89e89a93 0x7c43ab88af10f6) (w 0x18c6a4820b123a 0x366468e84d10256 0xb6c3dc882b051a 0x36646d582d905a6)) (q (w 0xa3457f888b1a86 0x6fc18188c10d3e 0xaca181c8991056 0x21a2268c1f10212) (w 0x17242e688b91946 0x22f406585e90bd6 0xc0e18185a51132 0x18844ff86690b25))) (q (q (w 0xc6258d3e8eaf 0x940ee81d5114a 0x212c2ef8a31053e 0x76c0014899851a) (w 0x55448e831715ff 0x177c378872b05c2 0xbec17a828d1096 0x82415688d09897)) (q (w 0x1ee45fc887b04f2 0x17a42f781d505ae 0x2ae41704ca3859e 0x1bc4625872b0a9e) (w 0x1b943568ca30e4e 0x212c2ef82cf063a 0x20ac18185430196 0x190417d82f505e2)))) (q (q (q (w 0xc0f88c9c9573 0x226401281d5115e 0x212c2ef8a31053e 0x69455c4899851a) (w 0x1c840828a669573 0x940ea88690006 0x177c518829f1132 0xbec17a828d1096)) (q (w 0x15c145853e9133 0x174c330845d014e 0xf5411482250bd6 0x15e06585e907b2) (w 0x34bc48e82df10f5 0x1bcc45281db0baa 0x7c437c8ae3193a 0x26ec0c442299096))) (q (q (w 0x22bc3188057080e 0xf542a185390452 0xc0c50f849b07b2 0x1cac39387790e4a) (w 0x1b7c46082d90de2 0xb3c18e8ab91172 0x226417881a50196 0xbd417d85df1056)) (q (w 0x8a6036839e80af 0x18c42a78365032e 0x28d418185df1916 0x1c5c3bc805710d2) (w 0x256c16c87250e4e 0x1b7c460869f143e 0xb3c55c831d1172 0xbc417a82fb1132))))) (q (q (q (q (w 0x20ac18180cb0bbe 0x334202bc1a502e2 0x174445c88a503ba 0xa2e42585df0ba6) (w 0xbb451881570f71 0x2ee426b86cf059e 0xc0c2f485ef174e 0x2294586854685bf)) (q (w 0x1dcc2e7842f03b6 0x21a416f88b91b3e 0x14fc2d186770516 0x22bc0828363080e) (w 0x7ac24f86690d4e 0x34b415888c103d2 0x235c36d89470db2 0xa3402b88cd12fa))) (q (q (w 0xc0c42585ed0bd6 0x27e43ec40579056 0x168a02bc82b00ae 0x135c0b4428b8cee) (w 0x1bb23b9c54705bf 0x19dc36448998216 0x1be60fb86f89377 0x2ae612a825d0b25)) (q (w 0x1c22586c0dd18cd 0x1ee2625cccd000e 0x29c39987d913be 0x1d403d8193032a) (w 0x8944af812b0f2e 0x8960c6830307aa 0x1c4c17a82fb0e39 0x177c0b889df832e)))) (q (q (q (w 0xbe40ba8d909917 0x38c64587d905e6 0xa3442585df01d2 0xd8c0318b668fb3) (w 0x1a6425a812b0b0e 0x17a43ec887b08ea 0x894434818d0bda 0x15c44582f101ba)) (q (w 0x9f45868d368fb3 0x176c17a82fb0c82 0x19dc34d8d4f115e 0x63441585df0fb2) (w 0x222c17880dd044a 0x1a6443d47d980ae 0xe8419884830b0e 0x1f6421c806d0a8e))) (q (q (w 0x17b42f4822510d2 0x1f6606e82f10606 0x1b7c46082f51b01 0x19842e78663115e) (w 0x32c42585e90bd6 0x257a586c4250606 0x10f443487970376 0x337c58688b9086e)) (q (w 0xc0c3ec854b0a9e 0x7740ea88a501ba 0x366414f81d303b6 0x222c415828d1462) (w 0x173c45247d980ae 0xe744ce83391172 0x1a6c2d1859b06c6 0x17ac0f481f1115e)))))))) (q (q (q (q (q (q (q (w 0x15c44583030bda 0x6c44dc87b8961b 0x22e2645c303031a 0xe042e7886913ca) (w 0x168c2cd88a506c6 0x22bc0ee81ff0d36 0x25f4696829f03d2 0xc0c2f685eb051a)) (q (w 0x20ac3ec80571116 0x22bc34d8aa68fb3 0x17b42f581e903e2 0x1cac17d86f093cb) (w 0xeca553c5df05c2 0x26a42a38331084a 0x1ccc1c18aa709ce 0x15c445814b01e2))) (q (q (w 0x20ac18187d90252 0xb6c6c988c09947 0xf3c2f787b90a42 0xc0c2a185e907b2) (w 0x2f1c6514d1d859e 0x15c44589e512fa 0x229468e80f703aa 0xa3406e82a303ba)) (q (w 0x328e3ec882b08fe 0x151c24383331a11 0x367446084e71352 0xf3c651886906b6) (w 0x76c0e9884b0bbe 0x3dc07887330082 0xa8c0ee88a51a3a 0x11fc181828d01ba)))) (q (q (q (w 0x2a9a4d4c7d91056 0x8c42a589b909ce 0x18c178820d044a 0x2794095897d178e) (w 0x26a43ec80571116 0x89641583031916 0x328e13c823b0c9d 0x10dc2a384e9154e)) (q (w 0xaec46086df1172 0xb3c06582f1063a 0x2a9e1818c8b0fb2 0x1a7c63c846b0981) (w 0x5a42178427025a 0xb6428f87b90a8e 0x2a9c35689e309ce 0x212c2ef83d9079e))) (q (q (w 0x11fc3ec82cf0a86 0xc0c64589a9051a 0xe642a343cf9056 0x24741b18a9d0906) (w 0x22bc0ff869b0b46 0x25f469681e9161a 0x17ac1128869079e 0x222c42585ed0bbe)) (q (w 0x896415830300ae 0x229431f85d51a71 0x37407d8a9703ce 0xe6641585ed043e) (w 0xf3e0ee856715a1 0x27941cc87c7114a 0x11d42ef88f1115e 0x15c445822510f6))))) (q (q (q (q (w 0x2f3c2c343999056 0x229416d86991182 0x3e454b81e70f72 0x17bc10f80dd01f6) (w 0x20ac16785ed0bd2 0x177e26b8ba6843f 0x1b7c34b86cf1172 0xc0c2f485ef1a3e)) (q (w 0x60405781648bdb 0x33fc399853d0266 0x198c03880770616 0x10dc21c88b90f2e) (w 0x4ac26b8547084a 0xb6c3dc81b1000a 0x21a410f85ed1182 0xf5440585eb0732))) (q (q (w 0x150c06585e907b2 0x20ac3ec82cf0606 0x222c112887b08ea 0xa346cc421f80ae) (w 0x20ac02b888b043e 0x87e19c890280af 0x1602112c0590305 0x3ac37643998d2a)) (q (w 0x1b7c69d88c087ab 0x22e4330865f084a 0x32c2f485eb0b92 0x22f418180570b4a) (w 0x170c2e68d8a8197 0x32c43d8d59115e 0x15e02b85a5117a 0x832065c4070c99)))) (q (q (q (w 0x1361bb8047009a 0x1d140268c990195 0x234424f804b05de 0x2344082804d88d2) (w 0x42c17740cb8166 0xcfc58b84848607 0x17a62038a1e87b3 0x326424f45eb893e)) (q (w 0x17be26f8b488bdb 0x1d141e38d8706ed 0x178c677473385de 0x1e5e0f8880d193a) (w 0x1ee6367869d0da9 0x82a3ecc649116d 0x1c6c0f88d3703ca 0x832405c6f319ae))) (q (q (w 0x2d4a0f2c20b03ca 0x602415c023072e 0x85c397484b826a 0x21a6118872f85c2) (w 0x3c00a80190f51 0x222e36e891a90f7 0x1d040648b2b06ed 0x101c1e3874b05de)) (q (w 0x22960258a1f0d3e 0x22be2e984590761 0x32a45cc44d16ed 0xce41a0864d0c42) (w 0x109422d878704f6 0x222c370882d0ac6 0x208c4cc88311276 0x137c45240cb8ada)))))) (q (q (q (q (q (w 0x127c46880b30196 0xd0424383e509ae 0x116e23484890672 0x19d4064879719ad) (w 0x179c1e183c50bca 0x2cc1a0833908b6 0x12c243848907ca 0x3264688469093e)) (q (w 0xf0e30485d50ccd 0x12fc33a82ab03c9 0x70a1e2c1c90e36 0x12fc1bb86750e86) (w 0xa4105445b8782 0x20ac1b581f116a6 0xcec1b28cee897f 0x229636f891e8f2f))) (q (q (w 0x116c69584070db5 0xa410582ad0556 0x41425f882b16a6 0xf12155c3e50096) (w 0xcec3cb82ef0de6 0x41425f882b08d2 0xaac1e2c3e50096 0x2cc4688469093e)) (q (w 0x32423484870912 0xab436d40c99052 0x34ac01484070416 0x41425f882b16a6) (w 0x9dc10442ab8096 0xbec156872103b2 0x153c36d819705ea 0x2a8438a8403080e)))) (q (q (q (w 0x2f1408282ef0dda 0x11a424f804b0166 0xd061a084e911a2 0xf1424f80b30555) (w 0x127c46880b30682 0x20a426c83e508d2 0x11a424384890192 0x13842798cee8193)) (q (w 0x7c59642ab81ce 0x7c012820e8683 0x2540388060878b 0x179c2f2867488b7) (w 0x100c2038648897f 0x9ce139872089e7 0x7943cb82ad128d 0x1bcc38d83390666))) (q (q (w 0x2344234849f0096 0x17844c188be83cb 0xbde35382f68e37 0x1b6420386a5078d) (w 0xbd44a3482b8db6 0x7545a985890f2e 0xa34082891d03ba 0xf94468849f0096)) (q (w 0x22f623484870912 0xccc3cb8d0514e1 0x230607184690672 0x286c5d5850110f5) (w 0x1ab42b689990196 0x24ec5e287c50dc2 0xec2065c0571046 0x79243dc4590baa))))) (q (q (q (q (w 0x796234849f072e 0xef462f80631015 0x1cf406581e5068a 0x2cc241802705de) (w 0x20a4234849f0096 0x32449d88d10186 0x1e1c13d804c8197 0x20744458c37105a)) (q (w 0x341c155836506e2 0x127c02581010166 0x30c06e882908d2 0x1ea2026c4d711a2) (w 0x5a447d81330026 0x369c176831d19f6 0x39c1e287a504e2 0x121426b804d003a))) (q (q (w 0x1b845e287c50196 0x324411893b01ba 0x1812026c05708d2 0x7743f382a70476) (w 0xaae0ed88bc8197 0x12fc155480b923a 0x2cc234828d123a 0x83c056806e8557)) (q (w 0x2b605982310472 0x2b417082f5166d 0x326466b84070812 0x8e605986ed0e5a) (w 0x8e4204c3391551 0x1ab40ee896f053e 0x2b414f488b851a 0xbd4390809303aa)))) (q (q (q (w 0xf7c66b8d2d05f6 0x1cf44608345077a 0x3ac37686fd1902 0xa3425f80b301c6) (w 0xbd45e6409388d2 0xa340ea8588815b 0x23ec144831c8dfb 0x1ffc3e986190f2a)) (q (w 0xf7434e86cb0d2a 0x8e427d867500da 0xab40f889470392 0x8b4118820f0412) (w 0xa7c16782e10d9a 0x121426b80ad0dfa 0x66425f888b0126 0x1c543968bc5051a))) (q (q (w 0x320437687450ebe 0xaac07480eb01c6 0x12c05986e1037e 0x1ab44688469093e) (w 0x202a049c057009a 0x83a155c8970166 0xb8427dc23118ce 0xa3405686fd053e)) (q (w 0x1ec437681b10e5a 0x37407480eb01c6 0x13404988970556 0x12c08080b30d5a) (w 0x1364688469093e 0xd0417787330391 0xab415486750b1a 0x233450f8ca1080e))))))) (q (q (q (q (q (q (w 0x20a441880c30d3e 0x127c02580b30192 0x24e02688d108d2 0xaae2f18a1f117d) (w 0x233416c82fb0e41 0x1d9c04a80608b1b 0x5a40b781330106 0x1b4242879d09ae)) (q (w 0x7a40f88239072e 0x8c4107820900c6 0x1efc0df819905c2 0xb3c2c6889f0fbe) (w 0x1cb405686fd053e 0x320437687450e2a 0x202c06e80e901d6 0xaac5e2828d020a))) (q (q (w 0xd8c025804d0126 0x11a44688101093e 0x1fd421f404d8166 0x100c1ef8b531932) (w 0x12142a3819503ca 0x13a44dc87450eaa 0x2c540598d0705de 0x30c234849f0096)) (q (w 0x1ddc685409391a2 0x1a9c393874904f2 0x1b6c36c882b080e 0x2bcc15681f109ca) (w 0xf141058485155e 0x24c00f8027004a 0x127c46880b30192 0x24e0268b1508d2)))) (q (q (q (w 0x1a9c064c2bb0db1 0x2a8439882e083cb 0xb8411882088473 0x2e9c66b42ab855a) (w 0x7ac203863109ca 0x34b44be86db1056 0x1bf414f858d0556 0x1bb43bc872d015a)) (q (w 0x41440580eb1902 0x2cc0498989051a 0x11a424f804b162a 0x70a026c04d11a2) (w 0xd941b580938e92 0xe5e0d9891a8387 0x163613c82750e41 0x1cb627884df0e95))) (q (q (w 0x1eca139c27704e5 0x360a13bc8930a2a 0xf945a9473385a6 0x247239ec4870912) (w 0x19d23aac0eb03b6 0x2d4a15fc2af057e 0xdb43cb480b877a 0x10c10547978666)) (q (w 0x222e3048c7e9057 0x2ff245ec3e70c9d 0x240e2c388c1806e 0x22f654c88bd078d) (w 0x25be0ea82d7054d 0x26a61b680670739 0x279641186dd1059 0x15fa538c6890afd))))) (q (q (q (q (w 0x8c1054a9d8b9e 0x2a9e64e82ef0052 0x79a554c2ed0f49 0x15ac54e4ad18c2e) (w 0x23d44168695153b 0x8aa586c825104e 0x15c04c422b80ae 0x254602b89508133)) (q (w 0xb9a47dc05711f5 0x15c4b842e780ae 0xb8e02b82e292e3 0x29ca4c9c0571325) (w 0x15c0074a7380ae 0x24ae02b892a801f 0x52549c0571525 0x15c00c401580ae))) (q (q (w 0x2c4e02b8b128033 0x2daa58bc05716bd 0x15c5664b2b80ae 0xa1e02b8286959b) (w 0xb0a596c057167d 0x15c64142c380ae 0x2cfe02b8b50966f 0x2a925a8c05719b5)) (q (w 0xa4c33a405780ae 0xafe14982be954b 0x1ec2552c6a31549 0x1ea25afc1b1037e) (w 0x1bc456e4b6b801e 0xff467d861895bb 0x643b34bcd8d9e 0x2f365e6816e979f)))) (q (q (q (w 0x3c00c80150ef9 0x317e1468c9697fb 0x545b54c839902 0xe7a645c01916d7) (w 0x69448a4c978086 0x28c6438188922b 0x11a46414c878226 0x3266336829e9907)) (q (w 0x2f3a66dc7270391 0x1ae25e7c00f002a 0xdb42514c999932 0x17cc2be4d058216) (w 0x3c407b877e9a13 0x21409a822a9a17 0x3476173816f02d2 0x29a68fc67f146d))) (q (q (w 0x5400d426384c6 0x1302697c00f0032 0x18943264d398d42 0x34fe17881889a77) (w 0xf6219dc33b1a1d 0x14cc6454d0f8ace 0x111c2af4d438a5a 0x18a4325455f8dba)) (q (w 0x353e1f0839a9a93 0x166a6acc2870639 0x9c54742c98592 0x8ec56e4d81803e) (w 0x15942cf4d8384ba 0x43c08988569b0f 0x3646281884e9b17 0x157a6c9c533109d)))))) (q (q (q (q (q (w 0x18dc331455f8a66 0x36761f1839a9b33 0x2c8a6cfc6dd175d 0x2fb42ac4b2389ce) (w 0xf241e683ef0ac6 0x16625f6c9290d8e 0x2bbc6a4426584ca 0x18940fa859295df)) (q (w 0x34f62fc8d3c8c4b 0x626d5c10f0f51 0x33426d7c5030a26 0x1741124cd18cd2) (w 0x36c612c86d6844b 0x36426d9c2590c61 0xd2c2c14d918a26 0x130c2904db58c16))) (q (q (w 0x140c6d78b6a9b6f 0x14042888c8a96d7 0x36ee1b1849e9b73 0x33ba6dec61f0a7d) (w 0x1a0c2c24dbf86da 0x7a41594dc18cee 0x371620d83b29b87 0x371e27884df1249)) (q (w 0x151a6e4cd890c05 0x114c2b145ed8bda 0x373609b81669b97 0x36f20f0c1e11249) (w 0xa42444dbd86c6 0x2f239ec2a30e7a 0x26c1154dcf813a 0x374e209884e9ba3)))) (q (q (q (w 0x213a6eac4250735 0x286c2ae8bab0a02 0xdcc2514dd790da 0x227450d886c86e7) (w 0x2eac296884e9bb3 0x22740d38dd69bb7 0x375c6ec8dda9baf 0x375e44e81a710da)) (q (w 0x18541a58a710d8d 0x8d43974a718d2a 0x2e9a6edc2bb1bb3 0x1bf26eec40d1542) (w 0x42c1b946fd83b6 0x377e19c848886e7 0x122426c8797093d 0x23442348105090e))) (q (q (w 0x378621783a08f2f 0xa7a6f1c37d0b3d 0x34b417a86fd0556 0x2cc39e42ab851a) (w 0xe3a6f2ca97051a 0xdb45cd4de780b2 0xce4234840d093e 0x37ae21c8a4e9bd3)) (q (w 0x159c6f6c1dd0aed 0x1aac55a892a9bdf 0xc74549827f050a 0x37c6190833a956b) (w 0x322a6f9c96f1091 0x25043f34df58986 0x18cc29f4df7854e 0x37ee1b083b49bf3))))) (q (q (q (q (w 0x79a6feca370455 0x18cc3324dff8486 0x213c5b182871c03 0x380e40986a90d56) (w 0xa1c2cc81351a29 0x213c18e837d0c66 0x1b2c308850911f6 0x4243ee8e030d92)) (q (w 0xbb40d881c511a2 0x204c23489890f7a 0x1f7268ac04d105e 0x381e6eb8e05978a) (w 0x3456026886d1a2a 0x213c2b286330b31 0xd8c58b85090af2 0x4040958063073a))) (q (q (w 0x37419c81dd11a2 0x1ef417681c50362 0x20bc2348ddf01d2 0x2c5e68a804d1026) (w 0x213c5b186330cb9 0xa1a361c5090d86 0x23ec68ac31d146e 0x1f743618c7f0c22)) (q (w 0x6c40e288d10212 0x11a44c487bd05da 0x19fc33c882f1026 0x213c20b8b7e8d87) (w 0x1444280883d17d2 0x1b0c44e81bf1236 0xd8c1ce46c38cf6 0x18c0298b7f1c13)))) (q (q (q (w 0xce446881010256 0x3a43de81b101ba 0x20bc234886d1bbe 0x2c5c33d86c3009a) (w 0xd945cd4b17809a 0x42c0958063073a 0x37419c88d10202 0x11a4026886d1bbe)) (q (w 0x23ec47587dc9737 0x195c308831d05e2 0x23ae17688131b4e 0x6c44758b9b1139) (w 0x21b46ef80e90f7a 0x2cc2348b170ba6 0x37ea475c04d105e 0x2dfc209800900ea))) (q (q (w 0x1474427837d0b32 0xe1442b4b178a12 0x4a407b80f114ba 0x32442f88576870b) (w 0xe145658b170aca 0x20bc0ee856d08fe 0xe160d882ed009a 0x37456584d71681)) (q (w 0x6c41c2886d1bbe 0x11a44c487bd05da 0x2976026882f0ada 0x21b41c28a1d0f79) (w 0x13441781dd051a 0x3a463787bc870b 0xe146ef8a1d81ba 0x11a452e889d037e)))))))))) (q (q (w 0xe162b6804d105e 0x29760598cd71321 0x297258bc0eb1665 0x2976468810b020a) (w 0x147458b884f0802 0xa344c487bd0a12 0x134234882f162f 0x2d043f28aca9683)) (q (w 0x26243de82ed0362 0x7742b6828d08d2 0x2d061ca804d105e 0x22740df8a1d0545) (w 0x23ac1c285dd1682 0x7742b6828d1166 0x1c2c04d105e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150150839503328792265445863473156),(2,544758000333995134207485255828),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(22,8117414157133615906949),(30,7342691439533838475398),(38,66527433515093),(39,67103094448298091678449812),(41,9076843046387410083975),(43,981897982156251301),(45,1108003719927357575),(55,21763099804354644795244548),(57,8892375589155761168519),(60,923348437818286213),(73,262474119626695511910847709250),(76,4422080338314117699579800034803847),(86,59),(89,67),(92,9445872508950864896200),(100,8187781179),(101,901257829432703996033602330644),(107,1466523),(108,116010960257179),(118,19949194611137382822494212),(157,1108007568822427798),(161,68723033743380),(177,66800826099900788803485832),(182,67405731857672160349945996),(188,1153060606586691772),(197,549711270910478344306795102350),(224,8449622212787215507604),(225,2150183035919168982243682177048642),(226,139104395829405),(227,218259904036963),(228,224307217989731),(231,42041825443638678169279933591151755396),(240,17614319690372888063741565640496234533),(242,499771),(243,11544076420),(253,11678310534),(264,1153045214430617760),(266,77380144848956866029813934),(267,1806001728584532012),(271,3837377677628765970468),(274,8191250673024489439367),(276,468418346611163153),(277,102266259734690),(284,168797668231353642107220548741203415629852),(287,76473782561672966145056988),(288,1153051809486839968),(299,3355828239),(301,990909029768831124),(305,927838839682228358),(306,609139043437913678974646010033),(307,12483715218),(309,549707643026093256057979797638),(313,1783483730447704081),(315,9335079443514820132892),(318,33853833920188962826453008),(321,72845455265533977341075596),(323,132503634845858),(325,9039976579837755703462),(332,131407076245678),(338,9445872500154369015956),(341,430137516972193824661259000839382885351430),(351,53881573171238),(353,633901773896676362166604251298),(354,1153045214363123867),(355,981889732597473426),(356,609139043437913678974176051366),(357,609140252142313809124835680402),(367,6936696433977169444957),(369,103915527094429),(371,1139514621251829917),(375,1842008532686258180),(379,483359),(385,15089828501747421822980),(395,712723),(399,80273342496835),(404,887298196832829572),(405,896305396087570564),(406,950348591616016516),(407,124804368744580),(413,2150158272886700121074969509773318),(416,57177154953221),(417,11953868503918762827780),(418,11953940561512800755716),(419,11953940565911115702276),(429,954875284611965060),(430,1026932878649892996),(431,1026937276696404100),(432,1026937276964839556),(441,56630687973383),(442,12027664488512367419398),(443,12027736546106405347334),(444,12027736550504854511622),(450,5192923330547555115423359073706069),(452,122060220784775),(455,963883583378350214),(456,1035941177416278150),(457,1035945575865442438),(459,9445818456959310438557),(460,9335115478367811158180),(481,77380587593330982452273328),(482,57177826041861),(483,15053020595190753755202),(485,923326993851793540),(487,3911178174619298734118),(488,932334193106534532),(490,119989023840511190087385094),(491,986377388634980484),(492,3837377684775725842509),(493,119860593524899),(516,633901769136772302178475384885),(517,495443793135919174),(518,62128246087753),(522,1153060607123661005),(557,7305658338148367868039),(569,138554573168781),(584,120960574849172),(588,1130537661654278292),(600,122060220711062),(603,1013428127551529110),(607,7181320242),(616,56630687711263),(617,9003056068993060733060),(633,508966138500735047),(637,48362567474397203403218980),(657,1135030266232471708),(660,515044718053547161499015979150),(669,123160269340830),(671,1071984270166769830),(687,76473450434699699634307231),(692,125359158239381),(701,1044961021792911492),(705,1062977070777794724),(708,2150098843603531992132915086540804),(710,1783487581959700529),(718,468429892288651341),(720,68725181653069),(723,62129320009798),(725,463926292795432998),(728,508963387641036817),(751,121503618965577),(756,8389255239),(757,68725315878991),(758,807167736801550841577814425606),(759,68725584339004),(769,13429734148748914294828),(770,13429788193594314162220),(771,13429788191944442740780),(780,1080994217999302828),(781,1135039063399170220),(782,1135037413527748780),(786,508963939410526255),(792,13503521126143398363182),(796,74357498236005668106059951),(797,131957436235982),(798,131957436039342),(799,8560320698775009566884),(865,348491185552487110514877903007768304607317),(870,1153060608667254972),(872,468430990793293846),(883,1751936540138848260),(884,67102393472023290916814995),(885,1769950938648330244),(886,1787965337157812228),(887,414377898519330836),(888,1751958533056086060),(889,1823994134176776196),(890,3984965149814021595204),(891,67077793488977),(892,57181517570055),(893,9999712309),(894,32038969451243320719327238),(896,3252501),(897,121509256011858),(899,3252503),(901,3350807),(903,3318043),(907,3318049),(908,3350817),(909,16912310364),(910,1769972931565568044),(911,14352044320389790793794),(912,1783483730447679532),(913,14499618272979467206722),(914,1819512527466643500),(915,1842030525603495980),(916,486445941138825221),(918,119688268305299409180672066),(919,37480611392548597035008028),(920,3350845),(921,68723436593188),(923,3252549),(924,436899745483694101),(925,3318085),(926,16617074155171688346047988177509171206),(928,3252551),(929,3318087),(931,12876304794493026664514),(932,14942340130748496445506),(933,14610298737421724516418),(934,14647120165776485146642),(935,544992186539229222),(936,544996034964398118),(938,5704687621),(939,62129387135014),(940,80273342496875),(942,20605184100368234344513846969725632540),(944,1026900988382969956),(945,900800198816596040),(946,954843394345042004),(947,1134987379439861884),(953,56825417187140972093120592),(954,1080944183911415920),(957,963850593599782998),(958,1035908187637710950),(959,1008886589873487968),(962,657604719426961424),(964,3355697174),(965,62127306473489),(971,32040113279997874507628564),(976,1031445275242807497),(979,125908377215123),(980,80273342496820),(988,9335151509363249086574),(992,9002979499001624297605),(995,1031441426750709908),(996,711649014467035166),(1004,8854932610720404930640),(1008,9445872508951535780027),(1010,81917173448740),(1011,486445941139087380),(1013,9003042556542897651821),(1014,8301958157414907936913),(1016,604186074354943536047022768328),(1018,7584145509),(1020,68726255427661),(1022,307042076661112988414421516332),(1024,4612231016111485501508),(1026,74357498236005668643004591),(1027,9445872500153832145056),(1029,247611886798655375179581014020),(1030,7382818917),(1032,56631627382820),(1034,563007134804353069),(1037,69218862368708617372147772),(1045,468395254383566855),(1049,9335137994716412084412),(1050,486445941139210293),(1052,468429891147628597),(1054,1085494518890438791),(1056,125357748330601),(1058,2150098844208105591415719610859524),(1059,905311496099233927),(1060,262463237818372264577114210310),(1061,57430876234641815261855886),(1062,8892362091552025682056),(1063,119860593524856),(1065,1085493419378811013),(1067,80273342496888),(1069,77380144857964065217847501),(1076,37480611392548597236351004),(1085,8892362091551220351172),(1093,1139543212245614749),(1100,14647106643978392584196),(1106,1139543212245614780),(1111,8892371098750475092164),(1116,72543851193610551338541168),(1118,67792919959790646135736381902550482992),(1120,1351821),(1124,56630687973449),(1125,56630687973455),(1126,1024062),(1127,1024031),(1128,5839167510),(1129,563009333223923780),(1130,4612194980716322824245),(1131,679998),(1132,108313439240333),(1133,56630687899670),(1134,68727060881470),(1135,544759509646406076895413289100),(1136,507926),(1137,1013432525395492894),(1138,5838888982),(1139,77380587588826834210037908),(1140,4161183766),(1142,563003285574426644),(1143,954846142989500446),(1144,1040449725517078678),(1145,9002970490153102114949),(1146,1067421288924741684),(1147,8744711522236567945300),(1148,9445872512251077689564),(1149,105014904504479),(1150,88518739886110),(1151,2271904730338006202848682145497134),(1152,10805313566),(1153,9003074083391570215053),(1154,76473561187228334476247236),(1155,74357498236005668642955430),(1156,1139534415078768836),(1157,1108009217821393055),(1158,7382687766),(1159,7933005284632488460420),(1160,9003024534998502449353),(1161,999917328266420359),(1162,10804772892),(1163,7010478906672380297358),(1164,25994340227052891329839108),(1165,9445818456959310438560),(1166,3557064724),(1167,9445872508951536042172),(1168,139104663568468),(1169,139104663273524),(1170,262470492037476332793191841836),(1171,1108020212937572502),(1172,633901773896676373164203933900),(1173,633901773675207329297907171490),(1174,716158662482231432),(1175,81919253839900),(1176,1139527817807241364),(1177,1044947826982305928),(1178,1153060607593439420),(1179,9445872508949925167261),(1180,9076766473647195152519),(1181,10805313588),(1182,116559037857876),(1183,117658549485654),(1184,1153060607592603709),(1185,47834460618772),(1186,1013428126947205270),(1187,745534),(1188,9335052421375286984858),(1189,77380587593335931865440432),(1190,1153045213624926301),(1191,64078972100322948356833412),(1192,9445746390018014355616),(1193,712735),(1194,118207634505758),(1195,83021986971678),(1196,1040445326731427912),(1197,68725986730013),(1198,959379434061930644),(1199,905311496099233937),(1200,1099004217455689861),(1201,1008928926440472731),(1202,554661822473859659052858130574),(1203,936835043887792261),(1204,45633759518740),(1205,887266306565939270),(1206,262468981064678267941168398340),(1207,29140078272532),(1208,623995533130310267332200071364),(1209,4026966052),(1210,2150183033198643116711202311913476),(1211,37783101313563761207377956),(1212,1139531116677685405),(1213,76473561146694288360972484),(1214,4161183782),(1215,468429890140897318),(1216,508962286787231782),(1217,8389492828),(1218,76473634987712128990462130),(1219,414377900465627165),(1220,436895898602479645),(1221,999455),(1222,454917443333685301),(1223,1153025970023956541),(1224,5839167558),(1225,633901471333153050184327495884),(1226,62128916791313),(1227,454914145604223049),(1228,1026930671908069428),(1229,563017029805252677),(1230,508960089106333704),(1231,66497856896837421320347788),(1232,4169432588350818664516),(1233,468430989384081446),(1234,563009333223923732),(1235,4612172464368527114300),(1236,468422194901843975),(1237,563003285440069692),(1238,4169419070955336572998),(1239,900799097895395409),(1240,66497856775238581375606917),(1241,507942),(1242,436895898602676292),(1243,436895898602283028),(1244,53332018462749),(1245,9445872513900546457788),(1246,77380587593332632860598448),(1247,3557081110),(1248,1098995421160382485),(1249,47833453740054),(1250,131951999451199),(1251,66497856775239681491239059),(1252,62870636653085369849487502),(1253,68725651243059),(1254,563000534983155732),(1255,9003078578194030895300),(1256,1031445275242299525),(1257,63475173286816934754680979),(1258,67623992074260),(1259,77380587570812985120686244),(1260,7674732831760427630725),(1261,139102516822173),(1262,66499000599473590939918484),(1263,32038858707717488092872720),(1264,382838957232504861),(1265,562996686222671901),(1266,1157564199972110388),(1267,563017031214735452),(1268,1108007568553975958),(1269,563017031214342189),(1270,8188207151),(1271,8302025743298779676831),(1272,9003056068993060806820),(1273,120960573808661),(1274,1098996520874180756),(1275,486445941139071012),(1276,5838905375),(1277,562997787881807901),(1278,9445818464106941358256),(1279,8188207207),(1280,562996688168656916),(1281,69521647356559219467255944),(1282,66497856833787026402869393),(1283,9076811512392852299974),(1284,1108009218089869510),(1285,9003042553245503996109),(1286,33551491928950896100589612),(1287,66497856833789775383339156),(1288,7584145478),(1289,468430991665971238),(1290,60480119693382),(1291,62129387135046),(1292,8302034753246612496544),(1293,9445872500153832251552),(1295,1024110),(1296,9445818456959444705440),(1297,9445746393866908729503),(1298,9445818456958974943392),(1299,9445746390018416705693),(1300,9445746396066401747101),(1301,563017031214735420),(1302,117111142907997),(1303,4169432575156343152648),(1304,4026966036),(1305,8389361724),(1306,57181517570121),(1307,75564874335441879278280861),(1308,9076843046387409870919),(1309,126457259958377),(1310,283148828649031044570163163281741008912516),(1311,9445872513900143747260),(1312,77380144830940816776732848),(1313,609139043659283615058012717222),(1314,887266306565939208),(1315,8781690634858913120422),(1316,1153054010859290829),(1317,1013430327111630998),(1318,8892371100950437871782),(1319,468418346611146769),(1320,131956697145449),(1321,4058752127208035786790),(1322,67102393539577835217404049),(1323,72845455197979432235106439),(1324,508963939410378800),(1325,1035937871297044532),(1326,3763527650938809024516),(1327,8560329696077853819015),(1328,508966138500931632),(1329,66497856797758229383905413),(1330,126459139006569),(1331,14647106647829568995332),(1332,626471412470813042770552094800),(1333,1080980468465827889),(1334,131956831281204),(1335,1080973871395962929),(1336,77380587552798586611278025),(1337,139100905914530),(1338,562996688168853533),(1339,9076870068535266418886),(1340,9076838540037124833391),(1341,9002970490149545255045),(1342,8389509182),(1343,131954818097257),(1344,9261364533069014925476),(1345,4464621031974131597329),(1346,9298185943824139460677),(1347,55529364168754),(1348,9003002017000365129797),(1349,563012082606768181),(1350,4612172464368527310884),(1351,4169432588350818648072),(1352,262474420603587145679784525828),(1353,102266460979345),(1354,116558836432959),(1355,6778429460),(1356,123314603042287727034376258),(1357,1130538760830238870),(1358,9003096605238333579460),(1359,62129588469808),(1360,123314344747336099095494722),(1361,7932901679850289528979),(1362,68726054076475),(1363,123616502370214269862330374),(1364,139100904914972),(1365,490942942623146004),(1366,15301746793),(1367,53332421550148),(1368,53332421550112),(1369,594282856124500891624589729940),(1370,42540427918934314938552621390523269265),(1371,53332421115933),(1372,468430992672546863),(1373,887303695062114436),(1374,57181517660230),(1375,901151),(1376,7674777890300112208007),(1377,8560329696078257004680),(1378,1139527817807634633),(1379,1004420928095117432),(1380,5838880775),(1381,5192923328738667914020240177209492),(1382,539803519761609985081052635269),(1383,508960089911697440),(1384,1139541013221908612),(1385,7932996253789706584092),(1386,508966138500931664),(1387,88521222373392),(1388,58281029312565),(1389,68727060865084),(1390,32038784983802034472189980),(1391,1098999269653364757),(1392,1153024870512328767),(1393,6913040437),(1394,968387732626989206),(1395,25841073643542),(1396,68725651243067),(1397,68725651234845),(1398,7933018794881413316728),(1399,549501284194779183),(1400,1098998719897100436),(1401,401455),(1402,307042983687519092713074475052),(1403,1040453574143418569),(1404,25390246441303524251942918),(1405,58830852235300),(1406,27491079413798),(1407,17614035677211269576937012455595614226),(1408,468430992672219143),(1409,486445941273698340),(1410,3837377684772437008389),(1411,11953868506667541897220),(1412,486445941273698372),(1413,980480551227314684194674253890),(1414,76471789772810122735419444),(1415,1008928925903593630),(1416,1139531666433941652),(1417,626470506219228777598032273553),(1418,107),(1419,344402477681515006061094744320327893450805),(1420,9076870067985376272585),(1421,9003002018100078477460),(1422,9445872513900345000045),(1423,8187945039),(1424,67076719501344),(1425,563003285574426697),(1426,3837359659931050491912),(1427,108312969494662),(1428,37782769240639187515318308),(1429,604183655986723406334272274580),(1430,65894390187793823386845316),(1431,1026940575633997924),(1432,1040449725718405270),(1433,454892702778163205),(1434,58830852235332),(1435,1013429776953188487),(1436,1022374296796299300),(1437,8892371093253319286929),(1438,8154420226473410658320),(1439,626471413061253001856599474333),(1441,2271899778577775274351287710793772),(1442,15053047628335000698926),(1443,2150187984959095415146879673450502),(1444,68725651497020),(1445,981902380337037398),(1446,50583642480708),(1447,1139532215585316984),(1448,1013429776952729733),(1449,247610980104290664207699984388),(1450,14905473675745324285998),(1451,1139548708260118648),(1452,9445818437715709124753),(1453,6913040463),(1454,6912622614),(1455,10805313564),(1456,8892371093253386739848),(1457,1085487370991116408),(1458,5192923329947888899567644306800796),(1459,887266306096152584),(1460,995412079304810661),(1461,8302030241950336262196),(1462,609139345669368572183893950536),(1463,4612194982366664065072),(1464,549493036112404503),(1465,9076838533990616055943),(1466,37783101295547713162223684),(1467,1080983771162443888),(1468,66195625320336024197562508),(1469,9076766473647598149791),(1470,70126110207819738898301060),(1471,9076843046387410583686),(1472,1044949476249747589),(1473,70126110207823587592184006),(1474,7674750867053080666247),(1475,8523395679379461947524),(1476,66498484090639526938181777),(1477,62870636662092569238446220),(1478,53331616145440),(1479,936859236700815493),(1480,1067478469435760772),(1481,12027664488512367419431),(1482,277331515718200808123054522372),(1483,18611402971251436539972530031500501053),(1484,64987548235618360952504452),(1485,33233945342634205216352806592016039989),(1486,56628204453895),(1487,468430992672694351),(1488,7674638256168252850309),(1489,981899631557910648),(1490,981886983952621719),(1491,62128917282889),(1492,9445746397715132653728),(1493,9445746389468392456351),(1494,1139534415078654100),(1495,9445872513900143747292),(1496,1035941177416278153),(1497,1044961020786016365),(1498,9076838540037124833342),(1499,68725986557981),(1500,62128917127200),(1501,57430433512784046031290513),(1502,4169450606599229276177),(1503,7785431311700773118084),(1504,609136020496080754009288392838),(1505,7584145470),(1506,5839167519),(1507,4094124070),(1508,76473782561666368001245357),(1509,2292174755705008302659255218454572),(1510,42041906573286160531337529889851154580),(1511,1135026966690889852),(1512,9003074085041173471396),(1513,1108003720128938134),(1514,9445818464107209556049),(1515,8188207183),(1516,307042983687519092713074475045),(1517,168798665395766635555250806367116616826946),(1518,1098999269787607236),(1519,9003042553245503996105),(1520,9445872506202488479932),(1521,77380144848956865694474416),(1522,563017029805056029),(1523,68725181423645),(1524,9445818456959444656288),(1525,1035951066980327520),(1526,5192923331761572848961158962184406),(1527,8302034746649542385821),(1528,990909029500035205),(1529,68726054076466),(1530,1098999269653364869),(1531,8228180212511533465736),(1532,9335178530960543547549),(1533,67076786634805),(1534,1035947774888738918),(1535,62128916783121),(1536,75564874335441879278280851),(1537,14026547292),(1538,74357719601440902302261449),(1539,7933032307332180639879),(1540,4462669916623847844076646281920645),(1541,139103322226908),(1542,8302025743298712903840),(1543,8781695141208057897161),(1544,1153060608667254941),(1545,5838782486),(1546,563003285440184388),(1547,67103094659984316997820566),(1548,633893310382754741953678794902),(1549,10133848102),(1550,468430992873914421),(1551,8560329692229227577479),(1552,1040449725517054102),(1553,4949452701289053749911101880475718),(1554,127008023060627),(1555,9445872513900345131181),(1556,981901280825409620),(1557,69218862391226615509000252),(1558,9445872513900345000093),(1559,1139534415078768788),(1560,1031445275377049801),(1561,9445746397715132317841),(1562,1108003719927685270),(1563,905310946343420049),(1564,1098995421161300116),(1565,1013427027905642644),(1566,1108007568553951367),(1567,122060220711047),(1568,999917328669073543),(1569,1085491220020068512),(1570,1008928926910234782),(1571,74357461301979076927676551),(1572,76473561187228334476247204),(1573,212945636320730510279267368964),(1574,712771),(1575,140752589652176),(1576,1139528917520589001),(1577,139102651064477),(1578,436896998047211552),(1579,141297311711368),(1580,10133946418),(1581,562979093835128852),(1582,954849442665644116),(1583,47834259169287),(1584,9445818456959444811977),(1585,1031441426146295955),(1586,8302025739450421870751),(1587,87970997764105),(1588,140752589668560),(1589,62871706577752443885592712),(1590,72845344589573134576918664),(1592,1085491219550249117),(1593,47834460635158),(1594,116558702747783),(1595,589329584920792348176835461254),(1596,32039854985043497655459884),(1597,68725986992160),(1598,13221855397),(1599,1139543212715376797),(1600,15089819494550180372486),(1601,15089828512195668254741),(1602,716158662347915399),(1603,549711271537550549223010877575),(1604,1098995421161226387),(1605,119860593524788),(1606,53331682910225),(1607,53331213148177),(1609,17614238560735380151456110419145769004),(1610,563000534513369133),(1611,3837283095438648598535),(1612,563000534983155748),(1613,4169432590550513066057),(1614,5838782483),(1615,3837377684775725768740),(1616,563017029335531597),(1617,508963937866719277),(1618,6124994650490130194503),(1619,8560329705974398500998),(1620,436899746289025041),(1621,5192923331761572848961157552636076),(1622,508960089106014237),(1623,711654512695975969),(1624,1031442526463664276),(1625,9335178535359059173437),(1626,4021858626415561875526),(1627,14831853648),(1628,62128916766737),(1629,1080973868241920017),(1630,981897982155816976),(1631,589329584920792349826102902918),(1632,77380144799411770892746909),(1633,77380587633871626576560285),(1634,7583981647),(1635,9261364524271848161428),(1636,4612231016111485394997),(1637,20605326119329653072614739004164243522),(1638,10256777048638680711186),(1639,122060220211335),(1640,167437702020735126004631207686457165987876),(1641,1040455223679312073),(1642,901211),(1643,252563344724350999821138575364),(1644,4464566973385440542788),(1645,32040297805993102333558828),(1646,633901773896676373163666931885),(1647,6510190624),(1648,86321663099000),(1649,1026938368556441637),(1650,9298059812248247607377),(1651,2150158272886700134584118252052486),(1652,8892402627796626940069),(1653,4169459613798484222000),(1654,1008926177124515936),(1655,262470492037476332790507159556),(1656,3837359664329499680836),(1657,9445588753034396278929),(1658,495453140527923222),(1659,6912647215),(1660,55528894382100),(1661,8744747577974843482260),(1662,2150173130585465956269840052797468),(1663,549710364806472495737670254724),(1664,309517049787042102961597030453),(1665,47834259382345),(1666,47834259333127),(1667,19949194611138482535448580),(1668,4612194982366663966756),(1669,1008892638194090080),(1670,1067476821644779680),(1671,3837386693624248025165),(1672,120960574890117),(1673,8117526773515532419205),(1674,42540367064262750699290301648612876445),(1675,1022421581635739802),(1676,74357719596934552016502918),(1677,5192920848324896149781944296800412),(1678,5131994375935408803559223275454609),(1679,75566903486297736943493277),(1680,9003074085041039229100),(1681,549493036447842323),(1682,9999654948),(1683,468429890140897288),(1684,60150036978055297937506438),(1685,2150187984958800258232302042628102),(1686,6912720949),(1687,981897982155915292),(1688,436895898468065297),(1689,436899746758762513),(1690,8389533799),(1691,57181517250568),(1692,563000537063768090),(1693,4169432591649823129647),(1694,2535581007852476998544656895000622),(1695,8191075032088662097983),(1696,633901470742785174533928779980),(1697,1013432525396369460),(1698,20771439051508284711458845205685714988),(1699,1026932878649893001),(1700,508966138500481071),(1701,1139534415213011140),(1702,1139534415213011077),(1703,3837341644433029382212),(1704,14647264289761727758386),(1705,3394583752918373408805),(1706,6107619398),(1707,468429893160902701),(1708,77380144641767090962055328),(1709,56631627259952),(1710,1044949476249747601),(1711,14832771169),(1712,8707908163813708046500),(1713,3837386693624247951413),(1714,68726725238869),(1715,122060220711071),(1716,4990042279903893563866238705385620),(1717,1652879341253935148),(1718,18777597050402363529304283675741339692),(1719,8389492796),(1720,2535576054278599099717986134999084),(1721,90713736257556),(1722,2292182188181463838263381710028846),(1723,1035941177416278159),(1724,9003074083391570214949),(1725,11544076437),(1726,103907406004244),(1727,9482617333776198566028),(1728,4169432588350818263045),(1729,274855635860932423614562992156),(1730,8188125263),(1731,9076843046385531273315),(1732,1643872141999194156),(1733,87421308928120),(1734,8302034753246343725201),(1735,262463237744553761985037221892),(1736,1013431426018943096),(1737,8302039255746660786296),(1738,68726724976693),(1739,14610330274165867102252),(1740,77380144848943670346776751),(1741,119989097659022580941733892),(1742,4021858624766025973828),(1743,9335178533710396661980),(1744,563017029469773901),(1745,12684795957),(1746,990909025943101573),(1747,139104060448925),(1748,716158662347989127),(1749,716155362873475124),(1750,1040453574143418518),(1751,1013431426018943123),(1752,67074370428967),(1753,13503521126143398363175),(1754,8892375604549394178212),(1755,8265145769249046364316),(1756,1139534415615606836),(1757,13355376722),(1758,1044962118283944007),(1759,17614096576439607659686152916426702852),(1760,1112516666678870180),(1761,11207589910),(1762,7674777890300112265352),(1763,2535563671855448907461402672087084),(1764,277331515939669825596911108140),(1765,9445818456959310471328),(1766,66499000473372251483439244),(1767,62871780364728738858016904),(1768,6862963503626974273679),(1769,1076480171736399992),(1770,941309501624598596),(1771,9445872463864243421256),(1772,37480611392548597034950684),(1773,37480611401557445557133340),(1774,1010193228122421058216611356738),(1775,454910297112125460),(1776,3837359658831538847752),(1777,74357498236005668106084518),(1778,25692699257127269900107782),(1779,963883583378350223),(1780,2292174759029923264003906048901173),(1781,468427692459982865),(1782,486445941139456053),(1783,486445941273698357),(1784,262470492295739760873408970758),(1785,262463237818372264576107577350),(1786,1004424226764587060),(1787,633901772789241148365995278356),(1788,8892375605649039999142),(1790,5071072874953927396989990335668381),(1791,12684927108),(1792,77380144830941916288377008),(1793,5192923332063693587373224837587064),(1794,86869472370773),(1795,77380587048322301896073288),(1796,896273505350877192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2972475c469162d 0xa341518a1d81d6 0x2841154a5d83ba 0x2241e5818b162f) (w 0x4dc42785390116 0x5a40b781350266 0x10043f28b419026 0x23ac468810114ba)) (q (w 0x1ef45e287dd0936 0x774146889d1312 0x1f966f4804d08d2 0xc6c18888c3113a) (w 0xe1436f86e10616 0xe16026882f0166 0xd2c63e8e03184d 0x1a54304857f0b02))) (q (q (w 0x121a52ec5d10ad6 0x14744278401143a 0x1ef423484d70a12 0x9846f14c27809a) (w 0x23ec115884f063a 0x1b2c30b86a90d56 0xbb46138a710d9a 0x1a5441788130f7a)) (q (w 0x1f740d285d10ad6 0xe14454886d178a 0x11a44c4804d1166 0x1fc2130c04d105e) (w 0x1a5430485cf038a 0x32046ee47f18ad6 0x3246468810b18df 0x3a43de87f11186)))) (q (q (q (w 0x11fc13083950f2e 0x22a441788b30166 0x5ba130c04d070a 0x16142bf80370d7e) (w 0x362c09083530fe3 0x10045a04ddd8d2a 0x150c24d80dd143a 0x1343de8b418fba)) (q (w 0x414613873d1bc7 0x1ef46ee84a10216 0x15ac14680b308d2 0x21b42e88bc50fba) (w 0x37a602688b31152 0x1e5a6fdc4691311 0x230c6fd8de91922 0x1b7c185831b0622))) (q (q (w 0x13441780b304c2 0xbac0bc4261870a 0x160401f8c7d06b6 0x1a5430485cf0afe) (w 0x844427403f8ad6 0x369c36586150d52 0x1b8434a82ed0a2a 0x18545ab4c7d837e)) (q (w 0xcec36686cb0802 0x121c24484d709c2 0x11a4468810b020a 0x1ef407486e10d2a) (w 0x35f441788a918fa 0x375c63e87bd01d2 0x1b845e287dd0677 0xe144548261113a))))) (q (q (q (q (w 0x134417828d0166 0x23ac1ca8b9a84c3 0x26243de82ed0d96 0x1a0433b80b308d2) (w 0x9845e287dd034a 0x330a1c2c04d105e 0x377c07487bd05da 0x11a41c2889d1bae)) (q (w 0x2f143ee86810cee 0xe16026882f04c2 0x2e9c270cdfb184d 0x28fc36588c309ae) (w 0x19dc6fd87bd05da 0x22a441782610d02 0x22725abc04d070a 0xe144548b570676))) (q (q (w 0xa345e287dd0166 0x1f9219dc04d105e 0xe16026889d0166 0x1cf23f2c10b0941) (w 0x13846f188d1020a 0x22cc43685d11bba 0x1ef44548bc50fba 0xa343f280b31bf6)) (q (w 0x1e5a270c469009a 0xe143f284e118de 0xc2c18888c3113a 0x69419d86df0dc2) (w 0x9843418bc50fba 0x1340598469105e 0xcee08084a084c3 0x1b64314862719a1)))) (q (q (q (w 0x1fc21c2c2f70db6 0x138634a835301ee 0x380c17688eb0d95 0x22a44c487bd038a) (w 0x22cc436846914ba 0x1e5c33b86c28f2f 0x2872361c86d1166 0x1cf424280eb1016)) (q (w 0x414234828d0fca 0x1e5e2df80b311a2 0x213c115837d0c71 0x185c34086a90d56) (w 0x135c53886cd0d96 0x37ec3de82ed0f2e 0x230c55686950ad6 0x204c13085a50d86))) (q (q (w 0x2d0231cc86d1166 0x1612361c7bd178a 0xcc43f8c57f15a2 0x377427086c30912) (w 0x15ac6fd84d70f7a 0x230c55687970d2a 0x18e436f830b0622 0x11a45e287dd034a)) (q (w 0x21b445982610b4a 0x1b0e34a87f08c73 0x18e444e86e11c0d 0x22a401f88c28c73) (w 0x11fc1ca85c50b96 0x1fc62e588c28f2f 0x98431c87970dbe 0x1d442b46399166)))))) (q (q (q (q (q (w 0x18e631c882e8f2f 0x121c2f68c810e89 0x19ec2cc480b88d2 0xc7436586530cee) (w 0x153c178869d031a 0x101c20186db0daa 0x139426c86cd1a56 0xd8c025880b09ae)) (q (w 0x23ae234849f11a2 0x135c4c385c304ed 0x9de23482811256 0x224c47d861117c5) (w 0x169418e85c30fa6 0x14445d58b2e930f 0x1f4c44981411236 0x1aac33f82cd0b86))) (q (q (w 0x261c184828704ee 0x110c3334277978a 0x1aa4143834b00ae 0x1f8402bc5810afe) (w 0x1a542b58609147e 0xf6a13bc5a504ee 0x246c28885011756 0x240413b87fb0f86)) (q (w 0xfc4204277978a 0x2cc4758276930f 0x98431c89870b4a 0x18d44a5427788fe) (w 0x1e8c2e18a730f66 0x224a475c2ed0b4a 0x197c22c86090b86 0x2f8a4a5c5a50cca)))) (q (q (q (w 0x29cc3fd891b0d8a 0x23ac4c4894b0c6a 0x11a413b830f061a 0x98431c89870b4a) (w 0x1a54624427788fe 0x7442e187ff061f 0x992362c5a50396 0x1b2c18e86770cf6)) (q (w 0x153c178869d031a 0x101c20186db0daa 0x139426c8d2b0802 0xd8c025880b09ae) (w 0x996234849f11a2 0x2ddc35485010d95 0x2f143ed8a1b1756 0x294434a85c91136))) (q (q (w 0x100c5e289008807 0x29fc2d280b304ca 0x996130863904ee 0x1612201c5c90f75) (w 0x3a44a183311ae6 0x99416782ed0806 0x9dc52886950ad6 0x99631c82610b4a)) (q (w 0x28fc3f0868900ad 0x225202bc6090d2a 0xa1c3da8be31312 0x182402b82e505da) (w 0x169453285c91162 0x11a413288651006 0x2092132c63904c2 0x15c40e42778b86))))) (q (q (q (q (w 0x9842d286c504ee 0x20b2475c2650c72 0x984475894b8b92 0x197a475c2650c72) (w 0x18244c3c2870c6a 0x1f8c13b894b14e6 0x9842d288eb05ca 0x99441382650c72)) (q (w 0x99631c82610b9a 0x3741a589dd16ed 0x34ac39e86c30802 0x139426c810509c2) (w 0x202c46887bb09ae 0x317c4c4849f0fb6 0x11a444d828d178a 0x169418d85c90ada))) (q (q (w 0x1b7c5288a7f0dc2 0x1b7c528856b1296 0x13862e488b08637 0xc6c17586c11a41) (w 0x294434a84e10ad6 0x18e413085a50166 0x18e42e682650dbe 0x15c45b426184c2)) (q (w 0x20242e185c91146 0x219c45d804d0b4a 0x172445b426584c2 0x22ec02682650dbe) (w 0x1b7c4c3426584c2 0x172445188b70c12 0x9941728a730b86 0x1342d288ad1012)))) (q (q (q (w 0x1342e682611176 0xaaa130c2611176 0x3a407586e70e56 0x1ab425081051bca) (w 0x20bc1b988bb0166 0x15c454426588d2 0x204c2d985ad1186 0x21b413082650b4a)) (q (w 0x230c2d982648557 0x99613082ab0dbe 0x994155c5b70099 0x3a4518426584c2) (w 0x1ef41b9c2cf0637 0xaac132882f05da 0xdac4c8426584c2 0x167a130c26504c2))) (q (q (w 0x1a5445442658592 0x15e2ea80568c73 0x203a1e1c4590785 0x3562360c5c90d8a) (w 0x543b146c591f6 0x3062395c019001e 0x18d4539480b8a66 0x1f8414348eb8cbe)) (q (w 0x28761be8df8930f 0x38024bdc34b12f5 0x4046394a5d8886 0x2d0628486ca95a3) (w 0x213a5abc6110455 0x5a40b781370116 0x1e5e03d87969737 0x2c0a602c6331809))))))) (q (q (q (q (q (q (w 0x14243674b038b5a 0x7a46de4c198d52 0x2f462e78bd0984f 0x312636386891a41) (w 0x24a2637c6fd053d 0x35b2639c6c707de 0x75414f46238c46 0x26c607b89b098fb)) (q (w 0xd4c095803b0b09 0x19c1064c9180f6 0x2aee01c8aba9987 0x2c6262ec0f918b9) (w 0x52c48a4b198d36 0x35b62ea8db499a3 0x307250ec5d31439 0x16f464d4c1d8b5a))) (q (q (w 0x26f636e89bc9937 0xf0a0dec1bd1b19 0x174c60243c38dba 0x25b6192896c980b) (w 0x2982076c0b301d9 0xc845a94a618b5e 0x34de2db8d3696a7 0x1ba6b1c5c51ac5)) (q (w 0x2cc683406f8166 0x2c363568b0c9a0f 0x25d266bc32319ad 0xc8c69549758642) (w 0x70e19381c28647 0x34f2193c011190d 0x17846ba4c878bc2 0x188e2f186229a57)))) (q (q (q (w 0x37ba4d1c1f51345 0xc8445e4d3d8b5a 0x70e2f281c28643 0xc82193c3d3064d) (w 0x69c5d54321953e 0x10c40358cee917b 0x172c2dc88b0953f 0x1b343558b5699df)) (q (w 0x35ce1738b578d96 0x199622186370cc9 0x2fb26bac2f11a59 0x364a6bec6a90a02) (w 0x1a243674d8d8a5a 0x24162ea89049b27 0x36d62268441001d 0x172c1cd8a9f0739))) (q (q (w 0xb360a082cc953f 0x1f726dec1370309 0x1a944924dd793f2 0x378e03b812a9bbb) (w 0x20946f2c0e90f65 0x15742298d8c9bd3 0x2940fd4def8ac6 0x37e62db8894814b)) (q (w 0x1f6a6fdc5c91135 0x309c36d4e018b92 0xd6a701c49f1366 0x1572703c3a307d6) (w 0x2dda705c5010a5a 0x25ec45e8e0b0b92 0x16942db84e10ad6 0x29fc0d38a510d2a))))) (q (q (q (q (w 0x31962208c649c1b 0x3482707c3df16a5 0x38462b58bd10486 0x384e3ff85a91005) (w 0x3856344867b0d95 0x385e40785bb0ffd 0x386641685af104d 0x36aa1bbc74306ed)) (q (w 0x7746fb4dab8226 0x386e66a89249bef 0x24a270ec5bf0fcd 0x1aa43634e1f8d52) (w 0x1b0c01d8bac9c43 0x15ac2e8834f0c7e 0x3896224855a9c47 0x389e07a84791261))) (q (q (w 0x298a608c51b1821 0xd3c31f86c30076 0x298e2b5851b0ba2 0x1f7450d8d8d0ab9) (w 0x23f644e86e111fa 0x38a618e827f1255 0x35cc715c2810639 0x1f9c4534e2d85da)) (q (w 0xf941a34e2f905a 0x17c432187b89c63 0x38ce2e187e68f73 0x38d604180fd02dd) (w 0x4dc0bd8b51016d 0x38de04e818882f7 0x14446144e398a66 0x174431f4e3b8a02)))) (q (q (q (w 0x104405e4e3d8ad6 0x161a71fc09d0312 0x390634b861506aa 0x390e2828517109d) (w 0x1a2c3548ac5109d 0x141428b8d2e9c8b 0x143428a87ac9c8f 0x20c0d0817a9c93)) (q (w 0x11bc35284c082f7 0xb4416b87248983 0x39361f5835c9c97 0x2432727c28f0541) (w 0x3d44e34c27984e 0x380e46b8e029ca3 0xf6c00a80190651 0x20e2729c35906aa))) (q (q (w 0xcd46df4e558662 0xd1a19ac3a1073e 0x7540014dbf8e6a 0xc244e488fa9caf) (w 0xa3472b49c9836a 0x145c6454e578166 0x11bc2504e598a0a 0x35cc1808e2c9cb7)) (q (w 0x1b9c37f80ee9ae7 0x17f46cb46ff8166 0x1634218864f0c9a 0x9414f458d8e96) (w 0x67468e45fd8dfe 0x153c55b8b0a9a3b 0x7ac4be4b0b99be 0x13b44924d9785f6)))))) (q (q (q (q (q (w 0x397e06f86f29cbb 0xe2c2d1842100c1 0x3cc07d877e80c3 0x9ec036820c8717) (w 0x11bc533858c8843 0x25405b4a678942 0x1a744f68e56816f 0xb4436581db062e)) (q (w 0x247451886e1059e 0x39863ba87590036 0x118c731c0970169 0x388c539830d1576) (w 0x35f43658cdd1212 0x105400a86a908ee 0x4c37085630422 0x126c09481271cc2))) (q (q (w 0x3cc06e850d0d2e 0x375a093c0f901f6 0x8447294e239b1a 0x2eb428686e111ce) (w 0x6fc5d6cc2f08ee 0x1c46524127824e 0x118c252809703f2 0x1b2c3d0810914e6)) (q (w 0x1aa423b8d7d0f8a 0x84420a8c8b1a86 0x24ec3708c0b0ac6 0x126c07980fb0f52) (w 0x49c3f1850d0d2e 0x1f140d38bac812f 0x25e093809712a6 0x30bc093c4670675)))) (q (q (q (w 0x1bf204bc0970242 0xb4419dc91d062e 0xe2c51887b10082 0x225c05980dd01f2) (w 0xa34564833a8717 0x16325d6c1e50677 0x5440ae86ed0982 0x329616880e501be)) (q (w 0xa3456480ad0df9 0xa7c732c3171cc3 0x2cc5648ca49ccf 0x389c3d8828d112e) (w 0x1dc430877f081a 0x83c13d879300fa 0x225c0598bad053a 0x27e4480812b00c6))) (q (q (w 0x225c0598dfb1cce 0x389e44d838b051a 0x2cc2e3840d14cd 0xa3415882f5112e) (w 0x317c1bb84a29cd3 0x33b42338e4b0802 0x141428b84950f62 0x218468883510a36)) (q (w 0xbec44b86971cd2 0xdde00e828d0562 0xddc14f83171cad 0x1dfc17d82f5003a) (w 0x389c080810f0562 0x1f4414688970b16 0xdde44d838b13f2 0x98473481050dfd))))) (q (q (q (q (w 0xd8c22d87929c4f 0xd041ce8a2f03d2 0x32947138027003e 0x10444b80b3175a) (w 0x171c4fc87d10226 0x225c0598e67081a 0x211c430445b851a 0xe2c1bb811308b6)) (q (w 0x226c4fc87d11202 0x25e04b8823113a 0xf6c19683291211 0x114c00a800f0032) (w 0x246c2b182110172 0x6fc1bbc6dd0a1a 0x2a1a22dc0970717 0x2a22423c1dd13ee))) (q (q (w 0x27cc15349f781ba 0x1c9c5a249f39072 0x1aac30886c49513 0x1bca362c6cb0d9a) (w 0xcec5a2c0df01ca 0x146c3d882d11c96 0x225c34b82cf0d8a 0x2b244fc87d10ff6)) (q (w 0x2f42652cd97051a 0x2a1c0e988930c12 0x1b7c4808ca5053e 0x1a5c059828d13f2) (w 0x116e04b845b194b 0x116c411893b06ed 0xd744844097812e 0x389e09b8c2888b7)))) (q (q (q (w 0x1eb43948e5f1c95 0x21e43668acb0be2 0x2b2e43a80dd059e 0x30a25a2cb451c95) (w 0x5a430a81370422 0x39243d686cd1596 0x365c56480dd168a 0x27e43e68e0d175a)) (q (w 0x21e405982cf051a 0x2b2e13086e1103e 0x2b2c706c28d1ccd 0x207c43988790166) (w 0x389c0b44acb84c2 0x39243d6855f038a 0xb3c43c80dd168a 0x389e34a8bd08abf))) (q (q (w 0x397e0e988f710ea 0x1904356891d152e 0x2a1c72f829e9ccf 0x2b243e68e670abe) (w 0x19041468d9713f2 0x21cc05986ad1596 0x98404b881f10fe 0x157e1308097127a)) (q (w 0x2cca565c28d150d 0xa4457c4e5f81ca 0x11dc2474af9854e 0x1dd2733c6970a0a) (w 0x10443314e6981e6 0x60426781469cd7 0x3cc19480a10312 0x51e2478bf50926)))))))) (q (q (q (q (q (q (q (w 0x6140c0841f0a71 0x39be2e78e109cdb 0x137419a4e718c12 0xe7c2a4833d06ca) (w 0x171403684391bd6 0x152606c8180866b 0x7a41598101028e 0x2a1c4544e7384de)) (q (w 0xb3c1468e711ceb 0x67c3624e778d2e 0x346273cc6970a36 0x1a24208840f064e) (w 0x184436486630d02 0x69418e88fb0602 0x119c56f4d198c66 0x2b7e47284a10542))) (q (q (w 0x20d273dc0dd1bed 0x16e451a49f793ee 0x6044b181888b73 0x83a4b1c09b1c7e) (w 0x1e5273ec1dd0b8a 0x1a43764e7f887a 0x8cc17a872104fa 0x82c64e8ac91b2e)) (q (w 0x356c2d68d3d12fa 0x774059828d03e2 0x1a5c28d8c2c80d3 0x3a063548bae985b) (w 0x2252741c3311069 0x208c449889700d2 0x24745648b4480d3 0x25cc742c28d1b2e)))) (q (q (q (w 0x123a743c897107e 0x2f541cd4e898d16 0x161c67683310c6e 0xdac4b981d31c82) (w 0x1a2435485d510c2 0x208c3048baf1892 0x29cc18682eb059e 0x39c46fc88950ff6)) (q (w 0xdac1144bd58d2e 0x110c22588610f26 0x33b431b8663084a 0x37e45ea85050a2e) (w 0x39c41868a73112a 0x18de3fd86090d2e 0x2f4418e8d751129 0x3a1c4fc81d31202))) (q (q (w 0x1fec34b8637130e 0x22743048c110f62 0x35ec24b46379046 0xa1c6cc4bd58b0e) (w 0x16aa6bdc2e514e6 0x29cc5ab45ab83e2 0x141428b8cec96af 0x1a5c5fa845a9b33)) (q (w 0xca4247445b8a1a 0x3cc20a83db002a 0x158c6be868b01f6 0x1a5c0df8bed11ce) (w 0x1c47314bed8a1a 0x3cc5498d7d87ae 0x2aec1728a7308c6 0x33743d08bf50926))))) (q (q (q (q (w 0x11dc73386cb185a 0x1a5c4078b770d52 0x14340df8563082a 0x33760df82109577) (w 0x11042ac4df98a1a 0x390634284968ab3 0x2fb62868cdd17d9 0x31cc20a868b08b5)) (q (w 0xcb222dc50d0d2e 0x16cc4324c7387b6 0x127a677ccef10d6 0x7c41b585cd1426) (w 0xf3e0f883ce9427 0xf3a731c2f50e49 0xf1a743c1dd15f6 0x13042a3842f084e))) (q (q (w 0x1bb4585814d02ae 0x28c414f802505de 0xa3456483170166 0x2c2e1768e78829b) (w 0x39e637f88690789 0x3a140f28e8b862e 0xa3456480b31b2e 0x2a5c5438afb1d1b)) (q (w 0x98435685c303ba 0xb5c57f4e8f851a 0x1ecc0a68e8503ca 0x365c18b87d31616) (w 0x1ffc451828d12a6 0x3a3c44988631086 0x60426781889087 0x3a462d5881c95ff)))) (q (q (q (w 0x198c04d860f0a51 0x153c19a84250f0e 0x39ca19ac2190f4a 0x7a44d98c130552) (w 0x1e1c137c09b04de 0x18d41808335032a 0x1a5c5ab82230502 0x2c2c3d28b15062e)) (q (w 0x14a219ac1a50fc6 0xa2404e8d1905d6 0x322c21284390f0e 0x135c28285170a8e) (w 0x209c58581a5066a 0xaa19ac6970fc6 0xae0ef833d00d6 0xd941b6874b0dda))) (q (q (w 0x13b40ac815709ba 0x1f120efc5471846 0x254c74880b3066a 0x208c421881d1086) (w 0x13b42a843359086 0xcd44124635885e 0x11e45df43359086 0x404421c4930256)) (q (w 0xb3c5188adf01ba 0x69434b8d110d8a 0xa2403e8dce95bf 0x210e68888429ce7) (w 0x1244089810f0651 0x1522748cd111086 0x4843d481470142 0x88c1808e9101e6)))))) (q (q (q (q (q (w 0x34443f18d7316ae 0x1f14050c697034a 0x51e4a9854b09ae 0x10940ca8e730f0d) (w 0x145c2a387a51916 0x28426b851b0a0a 0x254c0a387c5031a 0x1f4a050c3351d1e)) (q (w 0x135c3ff895315be 0x27459741478a96 0x1f42828517017a 0x1e5456f828908ba) (w 0x1f4c58587b3032a 0x51c0c687ff12a6 0x28619a80a1104a 0x2843208ca500d1))) (q (q (w 0x1d42034c0a11046 0x3a42050cb0303fa 0x29720a3c0f90a36 0xbd463743358ba6) (w 0x31341468ac9062e 0x1b6448f82cf162a 0x37522a4cbaf0d3a 0xcc4331881d14b6)) (q (w 0x31245ea82870baa 0x1a5c1758e710fc6 0x1a2c344891f0c12 0x187c2a48baf0d56) (w 0x15265d7869d0daa 0xb3c3a8cb151c19 0x1e1256fcc4d14bb 0x3400987a3032a)))) (q (q (q (w 0x198c1448987002e 0x28fc34e86d50c3e 0x31be28d860915be 0x329605d82490a51) (w 0x35ce3f18d7b1915 0x187c33187e3130d 0x35cc51f869d0daa 0x31bc28b85050c12)) (q (w 0x135c2a58547084a 0xbac69045498a92 0x18245d7891f0d12 0x151c2128c6e9a43) (w 0x209a637c4d70a96 0x197a6b9c6091c22 0x261c51d872b0c66 0x145c6378d7300ae))) (q (q (w 0x17343608d210a0a 0x1a5c2a485a50b6e 0x1a22a4c0690c12 0x2e2a034c5490c6e) (w 0x6443c387c51526 0xb9453987a5032a 0x2ea2a4c7e305da 0x254c3e2809b0352)) (q (w 0xb9453987871526 0x2b7c41687e3132a 0x92c30c83fd07de 0x63456f85488c6f) (w 0x18641f783fd0c6e 0x7e41c7424b8496 0x2b142ee859b0b32 0x322c3f18a6d14e6))))) (q (q (q (q (w 0x313436a861f14ba 0x1a24345869d0d52 0x126c12586c70d02 0x188405041f98d2e) (w 0x1a40fc40a194c2 0x27c0dd852883f3 0x17742cc424b9526 0x27c294840f088a)) (q (w 0x92c3c345499526 0x10f460882eb14e6 0x153c41687e3084a 0x24a435586bd15be) (w 0x1e1a125c6970792 0x29cc3d281950a92 0x1f8c5368c1105d6 0x187c125818d14ba))) (q (q (w 0x1a243408c4d0daa 0x24a435e86ab0d3a 0x1a40fc86970792 0x2a4c04f852883f3) (w 0x211c33686f68497 0x2cbc5bb8c8b150e 0xb941258a728a93 0x10f43c387e305d6)) (q (w 0x15243a88425105a 0x152c2a3818d189a 0x146c2828517059e 0x1a452881f909ae) (w 0x92e0dd8e2883f3 0x152634b89f71bed 0x18de42387391c65 0x229c4ca824b0f29)))) (q (q (q (w 0x92c3c346bd8ffe 0x152441687e3132a 0x1a2c36685f10d7a 0x1a7452886d905e2) (w 0x123a35ec6970d96 0x634120861902f2 0x1b3436c82f10d7a 0x1a5c365869d0d16)) (q (w 0x2a5a120c06903f2 0x31343a881dd1d1a 0x2ad43c346bd962a 0x1b0641687e3087a) (w 0x1ffc4538ab51cfd 0x98435686c10d7a 0x2f2c41646bd831a 0x15dc2ba81dd07be))) (q (q (w 0x10d45e546c191ae 0x186411686c1114e 0x1a7433486c90be2 0x313436c894711ae) (w 0xbc435e4619962a 0x145c2a585470c32 0x294434b824109ae 0xeca0fcc06903f2)) (q (w 0x2b1403e84671b76 0x2b240ed86fe8483 0xc5c1468a31053e 0x7c464e86fe8c33) (w 0x28c41a0828d1592 0xc5c37f46bd83e2 0x2124025849e8d83 0x178c129867311ca))))))) (q (q (q (q (q (q (w 0x192432782a112de 0x1516626854502ae 0x22c437bc10116b9 0x24a603e83b28e73) (w 0x29124fbce890d95 0x1f41dd4a45886e 0x18540f389d694bb 0x26c0d48ca51742)) (q (w 0x9061aa8240956b 0x9fc4a98ab50f89 0x265426b84250f0e 0x20741a7854b0a9e) (w 0x20b43f18bb914e6 0x2ad617582ed15be 0xa843fe866d17ad 0x55c2a284dd12de))) (q (q (w 0x2c722a2cc4d09da 0x187c36a86490d3a 0x1a5c2a384d704de 0x3294120881c84df) (w 0xc041378425086e 0x1e1c3e2827f0136 0x252c0ca819114e6 0x2b7c554882d0fc6)) (q (w 0x2ad40c682e505da 0x2322120c06903f2 0x32ea137c9ff0cd6 0xbc4125879917be) (w 0x1b2c345869d0db2 0x1a5c2a5854f09ae 0x1a40fc8241101e 0x2eb414e8e8c956b)))) (q (q (q (w 0x2c546268adf8ea2 0x1e325c5c5c9163b 0x1a2c5ef87ef0496 0x1b6417886970d96) (w 0x265426b86cb0d3a 0x1a5c55a8bb90a96 0x100a125c24103f2 0xcec270815514c6)) (q (w 0x2b7c0f285b714fe 0x63413086ad0ea2 0x265641688b710a2 0x127a4fbc69713ed) (w 0x58c1b187c708ce 0x298e03e809d0766 0x1b6455ac27115c1 0x1b2c2f8869d0c9e))) (q (q (w 0x10dc5d384d70d9a 0x9843568b8a95c3 0x20741a789f69743 0x1e1c1a78a6293ef) (w 0x298e40e87c51916 0x145c282818d12a6 0x135c2a3843d084a 0x2e842e48ae113ee)) (q (w 0x1d5a4fbc18d0d2e 0x27dc4ca4ae183e2 0x92c12081f900d2 0x9060f88cf483f3) (w 0x1a2c2ed834f17a9 0x17c43638c490d12 0x92e34b858b14c2 0x92c4b981fd0ead))))) (q (q (q (q (w 0x2b2c4498097112a 0x226c16782eb1046 0x92e0fc80691bf6 0x37c07281f305dd) (w 0x1ff40ea896f0412 0x335432683e3078e 0x21820f9c62114c2 0x25cc22281fd14a6)) (q (w 0x27c3e881a9194a 0x9c413d879313f2 0x25c44a862103e6 0x92c28b8d990802) (w 0x29cc3d888231596 0x225c41f86ad05da 0x7e444d8dfb0ff6 0x208a125c2cf00d2))) (q (q (w 0x1b2c2f8868b0a92 0x224c12586970d9a 0x152603481f91bf6 0x9c54880971129) (w 0xa9c2fb828f0522 0x20fc4238a871072 0x3a140ee8981112e 0x26060ee8897107e)) (q (w 0x17d4322828f1c35 0x9e413a8847150e 0x20fc0ee89811d0a 0x36644118401112e) (w 0x226c6fd88930a92 0x22522a4c1f900d2 0x1b2c34e809713fe 0x1a40fc889b0d2e)))) (q (q (q (w 0x7e404b46458496 0x6ec6ba831c908f 0x7cc138827b0f26 0x36642008847112a) (w 0x225c41f86ad0c8a 0x1a40fc889b1bf6 0x902125c56d0496 0x92c41142418c42)) (q (w 0x1912125c1f90a92 0x7e412587b10a36 0x92e18c80bc83f3 0x276a2a4c09d00fa) (w 0x6c45598bf90d16 0x1916176851b01f2 0x2c1a423c0631489 0x32c41c898181ca))) (q (q (w 0x77e65b81de932b 0x19b41f18b1f15e9 0x19b616b8cf91c66 0x7e227ec74709f9) (w 0x26523a3c5430dbe 0x20b4065815d029a 0x1d243a5876d0e6e 0x1ab445b88a718aa)) (q (w 0x32e26e80b304c2 0x77441c8981054d 0x124c0938842829b 0x92e04a824a824f) (w 0x1ea412589530f89 0x1f8c03e812701e6 0x92e34b8d110f0e 0x207412581bb0f0d)))))) (q (q (q (q (q (w 0x5743dc8e329303 0x1cdc4c0814d059e 0x1a5c1308b150e96 0x109426b80b314a2) (w 0x6ec5c5824a829b 0x10f40a688630f2a 0x1ab40658bb90856 0x337c2a181f904c2)) (q (w 0x10942a584dd09ae 0x32e3a38a510a9e 0x53c2a384c10cd9 0x20b43a8815b02aa) (w 0x2cc3a386ad114e 0x55c153414d8196 0x2be441c415d82b6 0x2a5a125c1dd150e))) (q (q (w 0x83c022824b02aa 0x10d421b864712fe 0x7740ae85470c6e 0x1a5c18b81de82ab) (w 0xbba0efcb150166 0x1ea402083170056 0xf1c0ef80fb01e6 0x2cc5288b15081a)) (q (w 0x55c0ac84dd09da 0x49c40e402b8a8e 0x2bfa093c6970fc6 0x2540898c8b0616) (w 0x1f143d48451088a 0x3ec079881d0f0e 0x7e40158981024e 0x6440ca818d0a86)))) (q (q (q (w 0x984065814d02aa 0x1d1c528854709ae 0x1f142a48c8a8057 0x141428b881d0f0e) (w 0xac21284371302 0x150c0fc826102aa 0x6540c6874714a2 0xae0a680cb0322)) (q (w 0x5340158b8b1049 0x1e92015c2610d5a 0x32e32287bb1742 0x49e035833d151d) (w 0xae01587470195 0x32e62683170605 0xbbc06588e51591 0x151a065c317189a))) (q (q (w 0x153a0a6c43509da 0x3444361415598aa 0x15ac2bf86bf069e 0x1b5412e863082b3) (w 0x92e33588d703bf 0x1ab4059826115bd 0xc8a181c82d116e 0xc8e24f84a10096)) (q (w 0x9843568b8b1039 0x119c5ef8bb90a93 0x10ac58a8ae10646 0x135c26e83031772) (w 0x18de34b854b0a9e 0x191e1cd806b068d 0x20b2336c437133a 0x153c58a843715be))))) (q (q (q (q (w 0x1ab41308c4d0e8e 0x3e40d888428d7f 0x1eec407886b0f73 0x1ed2421c1010d2e) (w 0x26062e888e581f2 0x15241a783b10922 0xd8c35f884313fe 0x11bc352849f0942)) (q (w 0x109458a81550eba 0x31342a5854f09ae 0x1d1c31b82610d5a 0x3e424846378056) (w 0x18de66f86368d7f 0x29fc270834f02b1 0x16dc36f85a50d2e 0x150c0fc863702b3))) (q (q (w 0x1b7c18146378056 0x83c13c8c788607 0xbbc0358a8f0052 0x1d1e1e3847111ae) (w 0x83c15682791795 0x1ac5478029154e 0x1d1c25083c70196 0x56c2a240cb881a)) (q (w 0x19b41b680ca8a8b 0x53426e871f0e6a 0x151c58a80b304c2 0x65a065c40d086e) (w 0x299c37682f70e2a 0x1e2c1cd806b093a 0x13f41f289a9151e 0x10dc059846f08e2)))) (q (q (q (w 0x1ac13c820c8cdb 0x65a421c6eb0e3a 0xbd442187130842 0x5d40598317055a) (w 0x160c2b585da82eb 0xcc42f881d30b0e 0x1b4527864f041e 0x26ca210c39504f6)) (q (w 0x2a3c314820302ea 0xfa41f286490c9e 0x127c1b680b309fa 0x151c206866d0942) (w 0x1ab41308b15086e 0x335412e81748407 0x12841b68203128e 0x1034065866d093e))) (q (q (w 0x2c5418184370a8e 0xac2b682610d5a 0x32e2a181f90c6e 0x7e20bac6e70e69) (w 0x39b2101c5430606 0x251c26082f1025a 0x151c21583230976 0x40458a85430936)) (q (w 0x392c15043038942 0x3742a3842514c6 0x12543a4825d09ae 0x235c36a8bdf158a) (w 0x19ac233846f198a 0x53405986970ce6 0xc0a27ec34f1cce 0x17443ea88270a8a))))))))) (q (q (q (q (q (q (q (q (w 0x15b46888bdf0af6 0xd3c0a68191031a 0x109449487828a8b 0x151426b85470606) (w 0x13f424f836315c2 0x2c540a68549069e 0x80c0c686970d5a 0x6440ca802b0196)) (q (w 0x2e2c497414d8c6e 0x27fa181c34f0922 0xd8c3da849f0cd6 0x11141dd83b30ba2) (w 0x146c59e8e4700fa 0xd3c13086ad0606 0x12444c0857a8607 0x135c3108d1117be))) (q (q (w 0x10f413d85470c9a 0x1a5c2a4834f0606 0xac065814d0406 0x53634685868197) (w 0x32c2a1815903f1 0xd3c248402b8056 0x56c0ab8a308197 0x2ee421b854702af)) (q (w 0x7e607d87a882b3 0x28c2101c0fb1cd1 0x1a5c0a343038bfa 0x13f66c086fe828f) (w 0x1f622a2c1051131 0xe7a2a4c5e10bc6 0x66c0a345fd8c8e 0xc0e1468302828f)))) (q (q (q (w 0x18de01080230af9 0xcb2323c9530fa9 0xe2c034466d801e 0x284c43040698dbe) (w 0x1e0e01588950056 0x232419884671211 0x6fc2b184250736 0x38823ecc36b0a1a)) (q (w 0x1054324872b0be2 0x6fc66e8563084a 0x1a5c3ec886b0c42 0x191a3ecc50d14fe) (w 0x158c20a8bfd1c16 0x1f6428681bf19ba 0x1e0c370878300d2 0x1e0e06e8cf88c8f))) (q (q (w 0x209a3ecc0fb0af5 0x228428688e71cf6 0x226c3108bea9087 0xac44980690056) (w 0x2e7c33489fe9133 0x7ce31081f30c9a 0x185c32484250131 0xb3c36785f10c2a)) (q (w 0x9ec13a87931be6 0x1ab431081f304e2 0x1ec42b68897107e 0x37434580750082) (w 0x2f7c35f877f1046 0xac34b8d110196 0x2661a78e670f4e 0x11141d9841b0179))))) (q (q (q (q (w 0x9ec3c9807d0376 0x1ab441181f304e2 0x1ec40158897107e 0xd3c04c851b1b32) (w 0x16dc32388990ada 0x26601580691136 0x7ce24d86e117d9 0x2aea44cc0690132)) (q (w 0x2b82473c6e11bf2 0x226447389098b6e 0x210a04cc0690132 0x225403484e10dc2) (w 0x2ff2034c02b0132 0x1b84363861519ba 0x1a2c1a78e670d2e 0x225428680690f42))) (q (q (w 0x1a6323802b0132 0x266343868f16fd 0x191e3ff85c10fdd 0x1a2421c0c30dfd) (w 0x1d2a015c02b012e 0x16ac459409787ba 0xac436802b1152 0x33e45a28a868b57)) (q (w 0x10e40ca854e9133 0xa244c0c79b11cf 0x1b143de8e431a32 0x375c73b81a51616) (w 0xac41788130d2e 0x16ae01585ab10da 0x10dc5d3815d0a9d 0xac41781dd02bb)))) (q (q (q (w 0x19143de88c31152 0x21b444e85ab0056 0x5743de45ab8056 0x774461889d0c8a) (w 0x21b401588a9105e 0x5762d586df0056 0x5721c2c9470709 0x5760ae838b03e6)) (q (w 0x7ce2de833916e9 0x228a2d5c4c90a3d 0x10dc2a445bd9bda 0x171464f4645916e) (w 0x643ac46c583ba 0x164a4cac015001e 0x26a62f285e30b6e 0x2cd24fbc5b70b21))) (q (q (w 0x18cc53b4a138672 0x294e33e84ae8c67 0x265628085111329 0x121a530cb810651) (w 0xa64674496992d2 0x298e10c83c9089e 0x1bfa533c1eb1b1d 0x1bb43a5872d09c6)) (q (w 0x4bc1604a778166 0x14b427f855a825f 0x12443ec848e954f 0x2aee2998e248fb3) (w 0x2b162998c170ab5 0x21ba56fc5cb19d5 0x227c44088ab109a 0x2be61f38602909b)))))) (q (q (q (q (q (w 0x12cc25a85370721 0x17cc2df864a95ff 0x2c7e33c8d1e960f 0x166c2cc805f03f5) (w 0x1a043438a3680bf 0x2cf62808c0a966b 0x1844175c2eb0d99 0x207c130882096eb)) (q (w 0xac13087649717 0x3400987f71743 0xdec2574bad802e 0x156629785589797) (w 0x198a5eac3391611 0x14bc5e544198832 0xd8c30f8a429797 0xc4e18986cc9487))) (q (q (w 0x5ac0b480350119 0x29fc01f8a3a806b 0x14bc5d4403f8dc2 0xca459688ae9753) (w 0x640078b7717fa 0xc4c4de4beb802a 0x286c53888a70c1e 0x16dc2e18beb0a22)) (q (w 0xc4e2d286e10b92 0x26f644785c31109 0x2fb65a582611851 0x12bc608c68d0b45) (w 0xbf46964c178d36 0x103c00a83909893 0x7c417e82b6989b 0x3c5fe828d12aa)))) (q (q (q (w 0x40428085111b72 0x31561468b5c856f 0xa3462a87890fa9 0x20b4120882698df) (w 0xadc5128cef18de 0x313425881150202 0x14040df86e10ac2 0x1fc4a742418a22)) (q (w 0x5400c800f056e 0x14440df82410a5e 0x2552637c5010a2a 0xa344a781010f12) (w 0x5400c800f00fe 0x145428881bf1b72 0x27843de4ce98a02 0x33ae17e82b493c3))) (q (q (w 0x25f2677c9bf0f8a 0x7a46774d1985fa 0x104c0808115182e 0x14bc1c385610962) (w 0x6fc3708c6f19d2 0x275c0e9820e98df 0x29ac2e58d2710ea 0xfbc1f5806d10fa)) (q (w 0x30a43c7881f08a6 0x14ac1088c4f10ba 0x33a637081bf0aba 0xfbc1f589d71bd1) (w 0x3a40e98d2f150e 0xbb41468a31053e 0xce45974cef859e 0x1cac65e8609149e))))) (q (q (q (q (w 0x33bc366880708c6 0x32f621286e10422 0xfe65e803f1081 0x201c16782ed13c1) (w 0x313c146803f109e 0x6fc2ae852b0422 0x377201fcce90dc2 0xbdc36c8627046e)) (q (w 0x9ec54186db041e 0x1b4539882d049e 0xf74403845305fa 0x322c3e287870b9a) (w 0xfc414882f103a 0x1574108852b0a62 0x6fc0598c6f189e 0x322c22a824f8dc2))) (q (q (w 0x14ac1088c4f0fc6 0x278637081bf0aba 0x2ff40f4869b1769 0x1f2417e8d2d1366) (w 0x641ed832b065e 0xfc22a8b51002a 0x844295853113c2 0x1b840df8c4f0aba)) (q (w 0x1a6c15b403f88fe 0xcac1968cff095e 0x2d4400a801907b6 0x140428884490aa6) (w 0x40c1688588856f 0x25f41588a3103de 0xbf437781db03aa 0x34bc3e4828d01d2)))) (q (q (q (w 0x265400a8019001e 0x2cc2b08a230a5e 0x144426b86e1037e 0x9024cac5010a2a) (w 0xf6c2078413182e 0x154c15b824f039a 0xfc280851108fe 0x26542978db88483)) (q (w 0x1b8401f82410ac2 0x30cc127403f837e 0x143471d87f30a5e 0x90601f81bf0dc2) (w 0x641ed83291a95 0x11545a88c29002a 0xddc20a8462849f 0x844295824f19d2))) (q (q (w 0xfc1208c4f0aba 0x30ca01fc1bf0dc2 0x19dc47c42418a5e 0xade2958b3c849f) (w 0x1e222a9c67714a5 0x12d43e488f98202 0x2b843be49959216 0xc4c14689950d36)) (q (w 0x2cb44278b771916 0x5400c83db065a 0x2ea415b8a1b001e 0xc4e37081bf007e) (w 0x7c43e48d191915 0x19045f48beb0a62 0x3c00c80150626 0xfc50d8ba907b6))))))) (q (q (q (q (q (q (w 0xfe37081bf056e 0x1b1a189c6811535 0x249e189824f124e 0x12c425a84cb0a79) (w 0x265631386da8997 0x27863c3807d1039 0x294e35582e51801 0x6140c0853704c5)) (q (w 0x394c285848e84c7 0x2d4616c8c7c9537 0x1574162850f058d 0x19fc3488c38858b) (w 0x71c5b884a0858f 0x9746438721097a 0x23344ff80ad0c4e 0x12f62fd869f143e))) (q (q (w 0x12ba348c4db078d 0x6125b8c32b065a 0x10ec2104c018a6e 0x2cf62968b3c9867) (w 0x321a637c2db1515 0x232263ec6a30d42 0xac4394cbd88de 0x35e41534ce984c2)) (q (w 0x32c5ef80dd0d1a 0x1ae435b84d70be2 0x167a5efc34f0d32 0xe04677c1cd03a2) (w 0x298268cc7f70d36 0x1a6c61283b100b6 0xac5c54a618702 0x1d043904b8b9042)))) (q (q (q (w 0x8cc1044d1f86ea 0x291a581c1d91606 0x389a523c1d1039a 0xf946a74d278c12) (w 0x35ce1c08a469a9f 0x35e624884d70d75 0x35826c0c04d0fe5 0x35e26b0c1d10396)) (q (w 0xe6a6bcc3310ae6 0x1fba5cfcb9f06ce 0x72c2d285b50c7e 0x11ec1ed4d8f83a2) (w 0x1a5430485869b33 0x28626eac1d10396 0x3ac6254a198a26 0x1dd2625c28d01c6))) (q (q (w 0x384c3f78ddd9ada 0x3400b85b50b5e 0x37a62c581cb0026 0x165a1eac0e307a9) (w 0x121a0fbc1f706de 0x151a1b7c0e308da 0x106c2584ded8872 0x5c1e985370316)) (q (w 0x2492113c2f1044e 0x122c3b182d70666 0x3a4274895f1462 0x29c09b801b01fe) (w 0x6240c282f505f6 0x89c1ed84bb0a6a 0x884009800d002e 0x11fc0d288090fd2))))) (q (q (q (q (w 0x2ae4492422785e2 0x20243f4866f08d6 0x121c27382389573 0xaec11a8ab91312) (w 0x20243f48a310546 0x2e243c24239851a 0x120c40b8deb05da 0x3400b84d709ce)) (q (w 0x1e1255cc0dd0026 0x5bc0438df39bda 0x3400b82ed0a3a 0x5c6f94df78026) (w 0x152a6f9c013001a 0x37cc054880913be 0x2ae46fb8817192a 0x3740d2828d0ec6))) (q (q (w 0x37a411c80e90f46 0x1dec4ab822707ba 0x1f0c0098017001a 0x9ec6ee87fe93bf) (w 0x1e140318d37079e 0x3744ef895f0256 0x89c1ee8de90472 0x1f0c0d288090396)) (q (w 0x255c00980170ef6 0x57c07f4227801a 0x29c1c88c37037a 0x6240c284b10836) (w 0x4c00680170a62 0x89c40940a78442 0x162c17880a70ff6 0x5c3bd87c3034a)))) (q (q (q (w 0x11fc00689570026 0x3fe2da839e814f 0x12c4135841b0305 0x29e0538d2c837b) (w 0x89e2c58d8f1c25 0xf3e29a853707b5 0x7440e585d50c7d 0x12ac20d81888c7f)) (q (w 0x1dd431f8aff0722 0x5c1b18a150c42 0x11d42c58013001a 0x394c4e785868957) (w 0x12c429a8537079e 0x1a6469682f10956 0x11d40d281d10396 0x5c0068857044e))) (q (q (w 0x3a1c3b043cf8026 0x3442b8227079e 0x29c3b28013002e 0x3400b877b12ae) (w 0x6a053c7c30026 0xb6c00d43cf98b6 0x37462e83ce8957 0xf3e009800d002e)) (q (w 0x2d4469b89a31cc5 0x1bcc09580631a5a 0xb6c51880df01ca 0x4c00680170036) (w 0xf3c0d288090fd2 0xa3423f8817044e 0x76c4d18e568fff 0x82c69b8c9d178e)))))) (q (q (q (q (q (w 0x52c63381f10d7a 0x205c37c83cf0ffe 0x162c4048069044e 0x11fc3e181a5051a) (w 0x29c14686f71026 0x1fcc155881280d3 0x1a662480a700d2 0x1f8a053c40f0721)) (q (w 0x255c258406980d2 0x164c33486d4844f 0x1a431581f10557 0x5c00688570b6e) (w 0x72c4f840698026 0xf3e2c0861b03a2 0x168c1c38d99039d 0x734009800d002e))) (q (q (w 0x1a43be41cf83a2 0x72c10d83ce8d7b 0x13ac3a343cf83a2 0x12942a3836506da) (w 0x20243f484a108de 0x3442b85c7086e 0x205a37bc013002e 0x5c42b86f71742)) (q (w 0x204a37bc013001a 0x4c00680171742 0x1d8454b87a88e8f 0x1ffe009800d002e) (w 0x28c414686b10ce9 0x308c3d4849d0386 0x31743ff856d0d32 0x13ac26d87a309fa)))) (q (q (q (w 0x1d942a384d709de 0x205c42b85c7009a 0x1bdc08581050e8e 0x10dc009800d002e) (w 0x31740ab801a89fb 0x151c26b84930f52 0x1d9423a84371772 0x5c00684fd0ef6)) (q (w 0x1d9434c81578026 0x1bde0098017001a 0x18541b1896b0b0d 0x200c34d81cf148e) (w 0xbb453486210c3e 0x13a440b87a30d2a 0x1bdc2a384d709ce 0x1dec21b81d10396))) (q (q (w 0x4c00b800d09fa 0x291c40141cf8b8e 0x1bde53486210c3e 0x32042c7823912f9) (w 0x101c2d183c70efa 0x4c00680170c3e 0x20243f481d1039a 0x19a44c6423986c6)) (q (w 0x19dc3d482390daa 0x1e8c02382ed0dee 0x1364547881706c6 0x7cc4d684e509d2) (w 0x135c27e877b0672 0x5c0e787610a8e 0x10dc2e38013001a 0x10042ee8c7683e7))))) (q (q (q (q (w 0x365431189251006 0x192440a82530c3e 0x13ac26d85f30c9e 0x190434b88170f52) (w 0x20243f481d1039a 0x5c3b08437072a 0x1d940ab8013001a 0x171c0e7854703e6)) (q (w 0x4c00b800d086e 0x5c35e41579026 0x234a0e7c013001a 0x16420f9c3330bf2) (w 0x89a11cc5931726 0x187c31e8abf083a 0x1a440183811ae6 0x8843208ba10ef6))) (q (q (w 0x3442b81570fde 0x1afa113c013002e 0x1d94546833109ae 0x172466481dd106a) (w 0x17cc00b8013001a 0x38f46c08d1889fb 0x1e8a2c7c1cb0ba2 0x205c3d482db09fa)) (q (w 0x17242c78761044e 0x1fbc42b80691006 0x4c006801702ae 0x13f454587e289fb) (w 0x200c2e4858f0ec2 0x215c0ab87ef00d2 0x205c0098017001a 0x143c2484157844e)))) (q (q (q (w 0x13f60d68a22844f 0x385a2c8c3ed0ab9 0x15721e7c5a5079e 0x1af6295859389fe) (w 0x200c33b82c919dd 0x19042d285af079e 0x215c11081d1039a 0x8860098017001a)) (q (w 0x28ac35c84bd0d6d 0x205c34f88090fd2 0x5c00688571742 0x2aec1ed42c98026) (w 0x4dc24883f711b2 0xcec06e816f02d2 0x143c40487e90436 0x2e8440b88cf0f86))) (q (q (w 0x1d9400680170026 0x6e416982cf009a 0x88416482db0f46 0x215c5d088170f52) (w 0x1fec00680170026 0x13fc1ed421b82ae 0xa343c442218a16 0x233c3e442c98202)) (q (w 0x12f623a890b079f 0x161a2d7c531079d 0xf6c6868bef1c0e 0x12c409d867d070e) (w 0x72c3e189571216 0x343bd869b03a2 0x1e8c4678013002e 0x1a6c25e87f317ce)))))))) (q (q (q (q (q (q (w 0x34009877b0b5e 0x2f5c68046f7802e 0x1bdc3b08adb13ce 0x1a6c34f84bd0fe6) (w 0x6fc01f8803102e 0x1fec40487e900d2 0x86c3bd87a902ae 0x55e0098017001a)) (q (w 0x7ca10dc1151289 0x1a5461941f389e2 0x126c17e8956897b 0x215c484877c89e3) (w 0xcac25a86f78d36 0x13c62788157065a 0x18f23a3c6990929 0x16662cf859904d2))) (q (q (w 0x1df22d9c5b315c1 0x7a45e186db14f2 0xcac19787a912fa 0x13c637b84f102ae) (w 0x1bde2488c5d1a5d 0x6c16d89d517bd 0x1d943e380dd18ba 0x2a3406e8a2c8f47)) (q (w 0x1d842f981dd1c66 0x172402687650f46 0x13c45a5832d0652 0x55c1eb83cb07a2) (w 0x2d2c42b8ba10ece 0xf5c1e583d109e2 0xf441eb872b02ae 0x1e8e3d481570796)))) (q (q (q (w 0x33ec2c38243141d 0xb7457789248487 0xb5627b84e305aa 0x1bde26b84e30ded) (w 0x143c3e1c4ab0f51 0x2e9c67647e9891e 0x1ae459786990fd2 0xca435086f713ce)) (q (w 0x171c0268765065a 0x13c45a58ba10ece 0x55c1eb83cb07a2 0x1e8a37bc7a310ae) (w 0xcf42a247e9974e 0x24941b28cf1094a 0x193c6ca82530e42 0x1a643b085f30c92))) (q (q (w 0x34bc4f58c5d092e 0x135c27584ef0f52 0xc7c3ac84370fd2 0x1343b2832d0652) (w 0x2d2c5d087670b8e 0xf5c1e583d109e2 0x1bdc3d1885702ae 0x6c16d8a2a84a7)) (q (w 0x124434c80f90ec2 0x1ea45d08767091e 0x171c0268765065a 0x13c45a588570f46) (w 0xca41eb83cb07a2 0x12ac35c46f782ae 0x1ea437b84d70a1e 0x1343b2825319da))))) (q (q (q (q (w 0x2d2c5d087670b8e 0xf5c1e583d109e2 0x1a7c3d1885702ae 0x2d2c42b8ba10ece) (w 0xf5c1e583d109e2 0x69c193425382ae 0x14bc61e44ab8a66 0x1bde2958c3c89e3)) (q (w 0xfbc0f380310769 0x91e4b8857f048e 0x1c9c64382dd0d6d 0x1e8e07d8494876b) (w 0x260c5eb82d51455 0x2d1a16ac5f30d3e 0x26b454784f3008e 0xce427284d9086e))) (q (q (w 0x1dc038877a8fd3 0x1ffe4e58a868ff7 0x1d2210fc21f0909 0xe1c319480986ca) (w 0x234e29a813a902b 0x394a484cbf70961 0x2e1c25a84c3082e 0x3a20bc69b08ea)) (q (w 0x281a4a2c5190a0e 0x372a4b5c69b070e 0xb4c53349cb8a16 0xb742fd86ba939f) (w 0x277e2778ca893ab 0x277a4f8c1910a95 0x306c09549df832a 0xd1a503c06303fe)))) (q (q (q (w 0x14ac09d4a0f87be 0x28b629a8e529457 0x1e8a457c381115d 0x141c24947a386a2) (w 0x29e61988c1c948f 0x1ea2113c0f9044d 0x44425a4ab980ea 0xf241e9852495ff)) (q (w 0xdb408584a4965f 0x2e4e2088464968f 0x2cb6596837b001d 0x130c20883ed1915) (w 0x13bc49784929787 0x30ea5efc47f09ae 0x13fc6454bef86aa 0xf342898c0897ef))) (q (q (w 0x308e07b812a9813 0x1ea261dc6271b8d 0x259a62dc1170222 0x32a603d84451b8a) (w 0x1cfc39186a513fd 0x46c08c8b709993 0x19c1bc4cef970e 0x10dc2e589ad151e)) (q (w 0x14743078926935b 0x25e425885371916 0x36e46e58c8a99e3 0x322a67dc2b7144a) (w 0x322a680c44708a6 0x2dac2ae4d738a26 0x34025b5ca251982 0x33062ae85630a56)))))) (q (q (q (q (w 0x2dac660852b1ae5 0x3fa6b9c1b9144a 0x28207fc78700da 0x34d441640a18be6) (w 0x20c46c7c8271b03 0x3fa6ccc49b1716 0x116422f881d14b6 0x20c207fc827084a)) (q (w 0x126c5c58a5b943e 0x260a6e2c65d0c3e 0x3fc6e285f1129a 0x2e2c41881bf1b32) (w 0x360207fc82f0936 0x2e2c41880ff0dc6 0x3fe41788270936 0x20846c7803f1061))) (q (q (w 0x272c5fb494d81fe 0x293a5fbccc1144a 0x117c3b4878715f2 0x18b432e86f1084a) (w 0x17c432088290c3e 0x360637185b7143e 0x197632e82810531 0x360440e845917c6)) (q (w 0x1ad457582dd0be2 0x35cc26b87a50d72 0x1a7c49d8cc1144a 0x2534371856d0a86) (w 0x20bc41380ff1042 0x35ec4c3866697c7 0x1a546908db9088e 0x1b8c5f1883111ea)))) (q (q (q (w 0x1f8c2b6894d0c82 0x15662ac8c8a91eb 0x17c432f861f143d 0x20c434f82cf0d6e) (w 0xc7417888cc8d6f 0x1b8c35b86e3037e 0x3fc410803f1062 0x1b40238d1e8d6f)) (q (w 0x34dc581874f0c5a 0xae40f8880d16b6 0x9c414482870f0e 0x3fc41487e30d6e) (w 0x23d441288270b6e 0x1fd441640ff905e 0x209c47a882501fe 0xe042d3882681ff))) (w 0x5a786c6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150150839503328792265445863473156),(2,544758000333995134207485255828),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(21,139102516093015),(22,8117414157133615906949),(26,544755279439118145865691381904),(30,7342691439533838475398),(31,16980386007),(38,66527433515093),(39,67103094448298091678449812),(41,9076843046387410083975),(43,77380587593330981982404770),(45,1108003719927357575),(47,9076870068535266394286),(48,609136323133350497794323972231),(52,1335399),(55,2656412220204165152772),(57,8892375589155761168519),(60,923348437818286213),(73,262474119626695511910847709250),(75,14610744602581732540482),(76,1044962120431984774),(80,563016481458937957),(82,932336942758092934),(83,1035942826683719814),(86,59),(89,67),(91,62870046294216368882516103),(92,9445872508950864896200),(100,8187781179),(101,1031445275242733716),(107,1466523),(108,116010960257179),(118,1918587496001439842308),(127,127558785703988),(147,4169432590551452557317),(151,36874525164759746403885085),(157,1108007568822427798),(161,68723033743380),(163,9335011878529454563485),(166,9003074083390563582116),(170,53332153065504),(171,1335409),(172,508960089106194461),(174,1139536064346128471),(177,66800826099900788803485832),(182,67405731857672160349945996),(186,1463706163987136516),(188,1153060606586691772),(189,557121078272726585324201902213),(197,549711270910478344306795102350),(222,549710363109187388973622886534),(224,8449622212787215507604),(225,30226798351064124178899015),(226,139104395829405),(227,218259904036963),(228,224307217989731),(231,1884323),(239,13503566162689427882047),(240,17614319690372888063741565640496234533),(242,499771),(243,11544076420),(249,563012081533165641),(251,495453140528209927),(252,959348644045176884),(253,11678310534),(257,1080981018557595760),(264,1153045214430617760),(266,77380144848956866029813934),(267,1806001728584532012),(269,123709488152735),(271,31435797966661147733557284),(272,1013431426489106595),(274,8191250673024489439367),(275,123709353918621),(276,468418346611163153),(277,102266259734690),(284,807170154911494033511581073480),(287,76473782561672966145056988),(288,9445746393866841620625),(289,4949474988141426546028659145416852),(291,41875631369449486008200255760825352357),(293,1648379043114541134),(295,1153060609405583580),(297,80273342496881),(299,3355828239),(301,990909029768831124),(304,16979255381),(305,4361188535500908777861061945720966),(306,74357793388417197140197542),(307,12483715218),(309,549707643026093256057979797638),(311,62129319895113),(313,1783483730447704081),(315,125352446599220),(318,33853833920188962826453008),(321,72845455265533977341075596),(323,132503634845858),(325,9039976579837755703462),(332,131407076245678),(338,9445872500154369015956),(341,60480119693350),(347,139103322202327),(351,53881573171238),(353,633901773896676362166604251298),(354,633893310382781764101198798994),(355,117111747141780),(356,10133872671),(357,609140252142313809124835680402),(358,75565944255605904046964895),(362,37783101304556561952686109),(367,6936696433977169444957),(369,103915527094429),(371,1139514621251829917),(373,1153060608667254957),(375,1842008532686258180),(379,483359),(385,3099323249499784232966),(391,9335137996365948010660),(393,138003139313814),(395,712723),(397,46733271146525),(399,80273342496835),(400,1010193228048634083570570797104),(401,262474119257706582843081719880),(403,8191286701821508419719),(404,887298196832829572),(405,896305396087570564),(406,950348591616016516),(407,124804368744580),(410,9445818460256972906672),(413,3911101593081782640660),(416,57177154953221),(417,11953868503918762827780),(418,11953940561512800755716),(419,11953940565911115702276),(429,954875284611965060),(430,1026932878649892996),(431,1026937276696404100),(432,1026937276964839556),(439,50583239565331),(441,103909553512477),(442,12027664488512367419398),(443,1139543211977121952),(444,12027736550504854511622),(450,279806489250093396982327705631),(452,122060220784775),(453,139104395993301),(455,963883583378350214),(456,1035941177416278150),(457,1035945575865442438),(459,9445818456959310438557),(460,9335115478367811158180),(474,556722723944823243670832252445381093605405),(481,9335137994716411928752),(482,57177826041861),(483,15053020595190753755202),(485,923326993851793540),(487,711649014467035261),(488,932334193106534532),(490,14647097636781151133702),(491,986377388634980484),(492,3837377684775725842509),(493,119860593524899),(513,1080949680596918300),(516,633901769136772302178475384885),(517,495443793135919174),(518,62128246087753),(522,1153060607123661005),(523,4685803661782613165132709253791876),(524,77380144848943670346965168),(528,604187283169560201598096449553),(557,633901773527669425848631042248),(569,138554573168781),(584,120960574849172),(588,1130537661654278292),(597,1013423726283423879),(600,122060220711062),(603,1013428127551529110),(606,76473413559167119939674129),(607,7181320242),(608,50583642497050),(613,74357203016031898994720918),(616,56630687711263),(617,9003056068993060733060),(624,1080990362527146086),(632,9076811512392852299911),(633,508966138500735047),(637,48362567474397203403218980),(638,1153045214095081631),(657,1135030266232471708),(660,515044718053547161499015979150),(669,123160269340830),(671,1071984270166769830),(674,1787976885251268612),(676,131948576833616),(681,134705074331846),(684,633893310309017319001590145076),(687,139103723847767),(692,125359158239381),(701,1044961021792911492),(705,1062977070777794724),(708,2150098843603531992132915086540804),(710,8032114009535311531747095744102458),(711,8523427196880339017832),(712,9445746397715266904224),(713,9445746397715938058400),(716,74357793388417197140459718),(718,468429892288651341),(720,68725181653069),(723,7933005284629199757364),(725,9298167940976408625307),(727,68010305569533958764396669),(728,508963387641036817),(729,925799),(732,6912925769),(734,8412201745202163761205),(751,121503618965577),(756,8389255239),(757,68725315878991),(758,807167736801550841577814425606),(759,68725584339004),(766,802216581217963559589350285382),(769,13429734148748914294828),(770,13429788193594314162220),(771,13429788191944442740780),(780,391859351096565788),(781,1135039063399170220),(782,1135037413527748780),(785,279808000370424893023302664236),(786,508963939410526255),(792,13503521126143398363182),(793,74357830281905344760897734),(794,436891499951816733),(795,486445941138726917),(796,139104663568484),(797,131957436235982),(798,131957436039342),(799,1085493418573504675),(802,1080922741421121609),(803,1026930677142986857),(814,633898146602654646518383493297),(818,77380144830928721678827695),(822,65894242622850079749456006),(840,1010196854899879905402200621122),(862,9445746396066402181280),(863,120960574849181),(864,3210111786588733227012),(865,9335097462319832662148),(866,454917444139032629),(870,1153060608667254972),(872,468430990793293846),(883,1751936540138848260),(884,67102393472023290916814995),(885,1769950938648330244),(886,1787965337157812228),(887,414377898519330836),(888,1751958533056086060),(889,1823994134176776196),(890,3984965149814021595204),(891,9076811514592211124359),(892,57181517570055),(893,9999712309),(894,32038969451243320719327238),(895,3099179116718851145732),(896,3252501),(897,121509256011858),(899,3252503),(901,3350807),(903,3318043),(907,3318049),(908,3350817),(909,16912310364),(910,1769972931565568044),(911,14352044320389790793794),(912,1783483730447679532),(913,14499618272979467206722),(914,1819512527466643500),(915,1842030525603495980),(916,486445941138825221),(917,981897982156275784),(918,119688268305299409180672066),(919,37480611392548597035008028),(920,3350845),(921,68723436593188),(923,3252549),(924,1080990364540469298),(925,3318085),(926,16617074155171688346047988177509171206),(928,3252551),(929,3318087),(931,1031441426750668948),(932,14942340130748496445506),(933,14610298737421724516418),(934,14647120165776485146642),(935,544992186539229222),(936,47833185484853),(938,5704687621),(939,62129387135014),(940,80273342496875),(942,20605184100368234344513846969725632540),(944,1026900988382969956),(945,900800198816596040),(946,954843394345042004),(947,1134987379439861884),(953,56825417187140972093120592),(954,1080944183911415920),(957,963850593599782998),(958,1035908187637710950),(959,1008886589873487968),(961,81920394698802),(962,657604719426961424),(964,3355697174),(965,62127306473489),(971,110510717608056),(976,1031445275242807497),(977,1098995421161267333),(979,125908377215123),(980,80273342496820),(988,73752592523262044281217174),(992,9002979499001624297605),(993,5756041750219114651709),(995,1031441426750709908),(996,711649014467035166),(1004,9003056068992658219204),(1008,9445872508951535780027),(1010,5839142919),(1011,486445941139087380),(1012,1260139123313870620232196320184654827589541954),(1013,9003042556542897651821),(1014,8301958157414907936913),(1016,131949449257033),(1018,7584145509),(1020,68726255427661),(1021,963850594338021462),(1022,307042076661112988414421516332),(1023,563005484933021749),(1024,4612231016111485501508),(1026,74357498236005668643004591),(1027,9445872500153832145056),(1028,1002763471676183598563062243394),(1029,77379554422519023688474774),(1032,56631627382820),(1034,74357830281905344760963279),(1037,69218862368708617372147772),(1045,468395254383566855),(1049,9335137994716412084412),(1050,486445941139210293),(1052,468429891147628597),(1054,1085494518890438791),(1056,125357748330601),(1057,3099179117818564100100),(1058,2150098844208105591415719610859524),(1059,7268634220319900180553),(1060,262463237818372264577114210310),(1061,57430876234641815261855886),(1062,623994622598536329341751165000),(1063,119860593524856),(1065,1085493419378811013),(1067,80273342496888),(1069,77380144857964065217847501),(1076,37480611392548597236351004),(1085,8892362091551220351172),(1093,1139543212245614749),(1100,262473816140654823666065055750),(1106,1139543212245614780),(1111,8892371098751414640836),(1116,72543851193610551338541168),(1118,1153045213558153375),(1120,1351821),(1124,56630687973449),(1125,56630687973455),(1126,1024062),(1127,1024031),(1128,5839167510),(1129,1108005919286091926),(1130,4612194980716322824245),(1131,679998),(1132,108313439240333),(1133,56630687899670),(1134,68727060881470),(1135,544759509646406076895413289100),(1136,507926),(1137,1013432525395492894),(1138,1035945022283628572),(1139,53331213131793),(1140,4161183766),(1141,5192923329041194570895913798467746),(1142,563003285574426644),(1143,954846142989500446),(1144,1040449725517078678),(1145,9002970490153102114949),(1147,8744711522236567945300),(1148,10133848095),(1149,105014904504479),(1150,9335043403724027068446),(1151,2271904730338006202848682145497134),(1152,10805313566),(1153,9003074083391570215053),(1154,76473561187226685007274180),(1155,74357498236005668642955430),(1156,64987400661665223802011784),(1157,1108009217821393055),(1158,7382687766),(1159,7933005284632488460420),(1160,9003024534998502449353),(1161,999917328266420359),(1162,10804772892),(1163,7010478906672380297358),(1164,25994340227052891329839108),(1165,9445818456959310438560),(1166,3557064724),(1167,9445872508951536042172),(1168,139104663568468),(1169,139104663273524),(1170,262470492037476332793191841836),(1171,77380587570808036982833302),(1172,936859236700815505),(1173,633901773675207329297907171490),(1174,716158662482231432),(1175,81919253839900),(1176,1139527817807241364),(1177,1044947826982305928),(1178,1153060607593439420),(1179,9445872508949925167261),(1180,9076766473647195152519),(1181,10805313588),(1182,116559037857876),(1183,117658549485654),(1184,1153060607592603709),(1185,47834460618772),(1186,995412629462950021),(1187,745534),(1188,9335052421375286984858),(1189,131949516365876),(1191,64078972100322948356833412),(1192,9445746390018014355616),(1193,712735),(1194,118207634505758),(1195,83021986971678),(1196,1040445326731427912),(1197,68725986730013),(1198,959379434061930644),(1199,905311496099233937),(1200,1099004217455689861),(1201,37222724788103240020365959704943403144),(1202,554661822473859659052858130574),(1203,936835043887792261),(1204,414377898989232148),(1205,1040455223410835663),(1206,32039670540121858879045636),(1207,29140078272532),(1208,623995533130310267332200071364),(1209,4026966052),(1210,262473514794756239832910438404),(1211,37783101313563761207377956),(1212,1139531116677685405),(1213,76473561146694288360972489),(1214,4161183782),(1215,468429890140897318),(1216,648584323549175837),(1217,8389492828),(1218,76473634987712128990462130),(1219,77380587593330981109899426),(1220,436895898602479645),(1221,999455),(1222,454917443333685301),(1223,1153025970023956541),(1224,5839167558),(1225,633901471333153050184327495884),(1226,7583948862),(1227,454914145604223049),(1228,1026930671908069428),(1229,563017029805252677),(1230,508960089106333704),(1231,66497856896837421320347788),(1232,4169432588350818664516),(1233,57181517258799),(1234,563009333223923732),(1235,4612172464368527114300),(1236,66527634972710),(1237,563003285440069692),(1238,54168332993090831429806595813988180036),(1239,900799097895395409),(1240,8117414157133615865989),(1241,507942),(1242,436895898602676292),(1243,436895898602283028),(1244,53332018462749),(1245,9445872513900546457788),(1246,125358687723606),(1247,3557081110),(1248,1098995421160382485),(1249,47833453740054),(1250,131951999451199),(1251,66497856775239681491239059),(1252,62871190005867435479146638),(1253,9445818456958840709280),(1254,563000534983155732),(1255,2535563663694314068745031096877060),(1256,1031445275242299525),(1257,63475173286816934754680979),(1258,563012082002665501),(1259,77380587570812985120686244),(1260,7674732831760427630725),(1261,139102516822173),(1262,66499000599473590939918484),(1263,563003284634443793),(1264,75321378766864),(1265,562996686222671901),(1266,1157564199972110388),(1267,563017031214735452),(1268,1108007568553975958),(1269,563017031214342189),(1270,8188207151),(1271,8302025743298779676831),(1272,53332488216605),(1273,66498778860209895488528420),(1274,1098996520874180756),(1275,544996034964373574),(1276,5838905375),(1277,562997787881807901),(1278,9445818464106941358256),(1279,8188207207),(1280,562996688168656916),(1281,69521647356559219467255944),(1282,66497856833787026402869393),(1283,720657307595481097),(1284,1108009218089869510),(1285,9003042553245503996109),(1286,33551491928950896100589612),(1287,11953940565911451246596),(1288,7584145478),(1289,481942341511979081),(1290,60480119693382),(1291,62129387135046),(1292,8302034745000006516893),(1293,9445872500153832251552),(1294,1085494517682479270),(1295,1024110),(1296,9445818456959444705440),(1297,9445746393866908729503),(1298,9445818456958974943392),(1299,9445746390018416705693),(1300,9445746396066401747101),(1301,1108009218089869462),(1302,69219231389185426411004063),(1303,4169432575156343152648),(1304,4026966036),(1305,8389361724),(1306,57181517570121),(1307,75564874335441879278280861),(1308,9076843046387409870919),(1309,126457259958377),(1310,283148828649031044570163163281741008912516),(1311,9445872513900143747260),(1312,77380144830940816776732848),(1313,609139043474784634827592032327),(1314,7268526128980571004936),(1315,9002997513400737833108),(1316,1153054010859290829),(1317,1013430327111630998),(1318,8892371100950437871782),(1319,468418346611146769),(1320,131956697145449),(1321,9334908288042517389459),(1322,67102393539577835217404049),(1323,72845455197979432235106439),(1324,508963939410378800),(1325,16912334900),(1326,1044949476249731217),(1327,8560329696077853819015),(1328,574474001627545014367587459234),(1329,72846340956972236735357093),(1330,126459139006569),(1331,32038969451238373051219972),(1332,626471412470813042770552094800),(1333,1080980468465827889),(1334,131956831281204),(1335,1080973871395962929),(1336,77380587552798586611278025),(1337,139100905914530),(1338,562996688168853533),(1339,2535563671855190644012429787316228),(1340,108308808376373),(1341,9002970490149545255045),(1342,8389509182),(1343,131954818097257),(1344,9261364533069014925476),(1345,4464621031974131597329),(1346,9298185943824139460677),(1347,55529364168754),(1348,277332120402588641210264829996),(1349,563012082606768181),(1350,4612172464368527310884),(1351,4169432588350818648072),(1352,262474420603587145679784525828),(1353,102266460979345),(1354,116558836432959),(1355,6778429460),(1356,123314603042287727034376258),(1357,604183958476455246671172452557),(1358,9003096605238333579460),(1359,18777495598732707600222072009180463110),(1360,123314344747336099095494722),(1361,7932901679850289528979),(1362,68726054076475),(1363,8302021238599640678559),(1364,139100904914972),(1365,490942942623146004),(1366,15301746793),(1367,53332421550148),(1368,53332421550112),(1369,594282856124500891624589729940),(1370,1153024869437792305),(1371,53332421115933),(1372,905303798645293108),(1373,8302025738897511932049),(1374,57181517660230),(1375,901151),(1376,7674777890300112208007),(1377,8560329696078257004680),(1378,68010194853064910488985750),(1379,1004420928095117432),(1380,5838880775),(1381,6778486837),(1382,539803519761609985081052635269),(1383,508960089911697440),(1384,83018967064646),(1385,7932996253789706584092),(1386,508966138500931664),(1387,88521222373392),(1388,58281029312565),(1389,68727060865084),(1390,32038784983802034472189980),(1391,508967237542551600),(1392,7584153703),(1393,6913040437),(1394,968387732626989206),(1395,25841073643542),(1396,68725651243067),(1397,68725651234845),(1398,7933018794881413316728),(1399,549501284194779183),(1400,1098998719897100436),(1401,401455),(1402,307042983687519092713074475052),(1403,1040453574143418569),(1404,13429734148748914237484),(1405,58830852235300),(1406,27491079413798),(1407,1108003719927611539),(1408,468430992672219143),(1409,468430992873725990),(1410,3837377684772437008389),(1411,563012083211083824),(1412,486445941273698372),(1413,77380587593322183271899293),(1414,9334935268403494813748),(1415,1008928925903593630),(1416,1139531666433941652),(1417,626470506219228777598032273553),(1418,107),(1419,6862963503626974257287),(1420,1071983720276877513),(1421,9003002018100078477460),(1422,558503534237745205),(1423,9039760383413524357277),(1424,67076719501344),(1425,563003285574426697),(1426,3837359659931050491912),(1427,108312969494662),(1428,37782769240639187515318308),(1429,604183655986723406334272274580),(1430,8043748802220925706402),(1431,1135030266232430748),(1432,1040449725718405270),(1433,454892702778163205),(1434,9113547359708362563741),(1435,1013429776953188487),(1436,1022374296796299300),(1437,8892371093253319286929),(1438,139103322202271),(1439,626471413061253001856599474333),(1440,77380587633871626173907101),(1441,2271899778577775274351287710793772),(1442,262463237855265752723526688774),(1443,5839069191),(1444,68725651497020),(1445,981902380337037398),(1446,50583642480708),(1447,1139532215585316984),(1448,68723033915437),(1449,30225949719762040749342724),(1450,14905473675745324285998),(1451,77380587606848379209236642),(1452,9445818437715709124753),(1454,6912622614),(1455,10805313564),(1456,8892371093253386739848),(1457,1085487370991116408),(1458,5192923329947888899567644306800796),(1459,887266306096152584),(1460,995412079304810661),(1461,633898146196781232650940817460),(1462,609139345669368572183893950536),(1463,4612194982366664065072),(1464,74357129229031411410845828),(1465,9076838533990616055943),(1466,1153060609002799277),(1467,1080983771162443888),(1468,66195625320336024197562508),(1469,9076766473647598149791),(1470,70126110207819738898301060),(1471,9076843046387410583686),(1472,1044949476249747589),(1473,70126110207823587592184006),(1474,7674750867053080666247),(1475,8523395679379461947524),(1476,66498484090639526938181777),(1477,139102583201844),(1478,53331616145440),(1479,936859236700815493),(1480,1067478469435760772),(1481,8855446084306689687696),(1482,277331515718200808123054522372),(1483,18611402971251436539972530031500501053),(1484,64987548235618360952504452),(1485,4462640200925449885942090529144952),(1486,56628204453895),(1487,3837386691974577856580),(1488,9334710100518767632471),(1489,981899631557910648),(1490,981886983952621719),(1491,62128917282889),(1492,9445746393866841956512),(1493,9445746389468392456351),(1494,139102583545977),(1495,9445872513900143747292),(1496,1035941177416278153),(1497,1044961020786016365),(1498,9076838540037124833342),(1499,68725986557981),(1500,62128917127200),(1501,57430433512784046031290513),(1502,4169450606599229276177),(1503,7785431311700773118084),(1504,609136020496080754009288392838),(1505,122610379268148),(1506,5839167519),(1507,4094124070),(1508,76473782561666368001245357),(1509,9076811512392852299977),(1510,42041906573286160531337529889851154580),(1511,1135026966690889852),(1512,9003096605238333579428),(1513,1108003720128938134),(1514,3984965150914137202761),(1515,8188207183),(1516,307042983687519092713074475045),(1517,168798665395766635555250806367116616826946),(1518,1098999269787607236),(1519,73752334255292427660927028),(1520,9445872506202488479932),(1522,563017029805056029),(1523,68725181423645),(1524,9445818456959444656288),(1525,4564081967666118052877509807964262),(1526,9335034403677772824780),(1527,1031448024021835924),(1528,990909029500035205),(1529,68726054076466),(1530,1098999269653364869),(1531,77380144799407923138920500),(1532,9335178530960543547549),(1533,67076786634805),(1534,1035947774888738918),(1535,62128916783121),(1536,64987400612104734697013398),(1537,14026547292),(1538,9076883578784056991945),(1539,7933032307332180639879),(1540,557134981030346132099586736261),(1541,139103322226908),(1542,8302025743298712903840),(1543,8781695141208057897161),(1544,9076870067984168173734),(1545,5838782486),(1546,563003285440184388),(1547,8781690632659889864870),(1548,9335151509363181977757),(1549,10133848102),(1550,56631627382837),(1551,8560329692229227577479),(1552,1040449725517054102),(1553,720662262109503621),(1554,127008023060627),(1555,8560329629548675391510),(1556,981901280825409620),(1557,69218862391226615509000252),(1558,1153060609606721693),(1559,1139534415078768788),(1560,1031445275377049801),(1561,73753330465034204296585233),(1562,1108003719927685270),(1563,905310946343420049),(1564,1098995421161300116),(1565,20771479621279251839931340023090495532),(1566,1108007568553951367),(1567,122060220711047),(1568,999917328669073543),(1569,1085491220020068512),(1570,1008928926910234782),(1571,74357461301979076927676551),(1572,6912647199),(1573,212951378866001688198241230854),(1574,8486484173537817460935),(1575,140752589652176),(1576,1139528917520589001),(1577,139102651064477),(1578,6912647190),(1579,141297311711368),(1580,10133946418),(1581,118207634505780),(1582,86321663098964),(1583,47834259169287),(1584,9445818456959444811977),(1585,1031441426146295955),(1586,8302025738900263403679),(1587,87970997764105),(1588,140752589668560),(1589,62871706577752443885592712),(1590,72845344589573134576918664),(1591,563012082606710813),(1592,1085491219550249117),(1593,65894242622850078675615876),(1594,116558702747783),(1595,589329584920792348176835461254),(1596,32039854985043497655459884),(1597,68725986992160),(1598,37783470270965980770877486),(1599,1139543212715376797),(1600,15089819494550180372486),(1601,15089828512195668254741),(1602,716158662347915399),(1603,309519165997544756919495245870),(1604,1098995421161226387),(1605,119860593524788),(1606,53331682910225),(1607,53331213148177),(1608,604184865318429932429323190405),(1609,17614238560735380151456110419145769004),(1610,563000534513369133),(1611,3837283095438648598535),(1612,563000534983155748),(1613,508962288800735305),(1614,5838782483),(1615,3837377684775725768740),(1616,563017029335531597),(1617,508963937866719277),(1618,515044718533180521813973803150),(1619,8560329705974398500998),(1620,7637857377803532640389),(1621,5192923331761572848961157552636076),(1622,508960089106014237),(1623,711654512695975969),(1624,1031442526463664276),(1625,9335178535359059173437),(1626,4021858626415561875526),(1627,14831853648),(1628,62128916766737),(1629,1080973868241920017),(1630,56630956449865),(1631,589329584920792349826102902918),(1633,468414496642482183),(1634,7583981647),(1635,9261364524271848161428),(1636,98833855195094783976112194),(1637,20605326119329653072614739004164243522),(1638,10256777048638680711186),(1639,122060220211335),(1640,10805813278),(1641,1040455223679312073),(1642,901211),(1643,30830486416546749686530052),(1644,4464566973385440542788),(1645,32040297805993102333558828),(1646,140752589652175),(1647,6510190624),(1648,86321663099000),(1649,1026938368556441637),(1650,9298059812248247607377),(1651,2150158272886700134584118252052486),(1652,1139533859148005463),(1653,2550390806),(1654,1008926177124515936),(1655,74357461301979073706451076),(1656,5192923329040419654482846100406324),(1657,9445588753034396278929),(1658,495453140527923222),(1659,6912647215),(1660,55528894382100),(1661,77380587593328783898443828),(1662,2150173130585465956269840052797468),(1663,549710364806472495737670254724),(1664,1085491219885858868),(1665,47834259382345),(1666,47834259333127),(1667,1918587497101152796676),(1668,4612194982366663966756),(1669,1008892638194090080),(1670,1067476821644779680),(1671,3837386693624248025165),(1672,120960574890117),(1673,8117526773515532419205),(1674,42540367064262750699290301648612876445),(1675,1022421581635739802),(1676,1044962120633180246),(1677,5192920848324896149781944296800412),(1678,626464157218677831915835392145),(1681,549493036447842323),(1682,9999654948),(1683,1139543212379906212),(1684,60150036978055297937506438),(1685,279807395833728110513388732462),(1686,6912720949),(1687,981897982155915292),(1688,436895898468065297),(1689,436899746758762513),(1690,8389533799),(1691,66527366086664),(1692,563000537063768090),(1693,4169432591649823129647),(1694,59380540940341),(1695,8191075032088662097983),(1696,633901470742785174533928779980),(1697,1013432525396369460),(1698,20771439051508284711458845205685714988),(1699,1026932878649893001),(1700,508966138500481071),(1701,1139534415213011140),(1702,1139534415213011077),(1703,468425493705203782),(1704,14647264289761727758386),(1705,3394583752918373408805),(1706,6107619398),(1707,468429893160902701),(1708,77380144641767090962055328),(1709,56631627259952),(1710,1044949476249747601),(1711,14832771169),(1712,1062977070777933987),(1713,463926292661215285),(1714,68726725238869),(1715,122060220711071),(1716,4990042279903893563866238705385620),(1717,1652879341253935148),(1718,1085493418036633764),(1719,8389492796),(1720,2535576054278599099717986134999084),(1722,12818636853),(1723,1035941177416278159),(1724,64380760693730304969900069),(1725,633901773564598933446817456290),(1726,4442283510990026350577335271522436),(1727,9482617333776198566028),(1729,274855635860932423614562992156),(1730,8188125263),(1731,9076843046385531273315),(1732,1643872141999194156),(1733,87421308928120),(1734,1013432525396369528),(1735,131956831395892),(1736,1013431426018943096),(1737,9335151509363719110844),(1738,68726724976693),(1739,434223),(1741,119989097659022580941733892),(1742,4021858624766025973828),(1743,9335178533710396661980),(1744,563017029469773901),(1745,12684795957),(1746,990909025943101573),(1747,139104060448925),(1748,716158662347989127),(1749,87421308928052),(1750,1040453574143418518),(1751,1013431426018943123),(1752,67074370428967),(1753,13503521126143398363175),(1754,1013429776953188485),(1755,8265145769249046364316),(1756,1139534415615606836),(1757,13355376722),(1758,67103463518288104782012566),(1759,14315123807345938309124),(1760,1112516666678870180),(1761,11207589910),(1763,2535563671855448907461402672087084),(1764,277331515939669825596911108140),(1766,66499000473372251483439244),(1767,62871780364728738858016904),(1768,6862963503626974273679),(1769,1076480171736399992),(1770,1139543212245418147),(1771,86869472370741),(1772,37480611392548597034950684),(1773,37480611401557445557133340),(1775,454910297112125460),(1776,3837359658831538847752),(1777,720658413684662405),(1778,8412417914134711410709),(1779,963883583378350223),(1781,468427692459982865),(1782,53332488560657),(1783,77380144799410668361212024),(1784,262470492295739760873408970758),(1786,1004424226764587060),(1788,1153060607929000143),(1790,5071072874953927396989990335668381),(1791,12684927108),(1792,1080950780108546078),(1793,127558851682366),(1794,86869472370773),(1795,954878033323925636),(1796,896273505350877192),(1797,9445872500154771439775),(1799,30226134187202777844858884),(1802,1153060608063275196),(1804,1080990362527146036),(1806,508966138299195412),(1807,633901773675297423283573186764),(1808,9445872510601273245915),(1809,8302039248044441657397),(1812,5192923329947298450621701312217233),(1813,9445818437715709255840),(1814,5192923329948073348981885446127773),(1815,8855464037675525013524),(1816,11953940570859454898180),(1818,66498779238544706290983045),(1819,67103020796430335752716433),(1820,68009715161141307633746065),(1821,9335065932723455115348),(1822,1040457422299799716),(1823,512564606734553706001419346056),(1824,9113790571682171748500),(1825,1139532216055480440),(1826,9335183021915317543032),(1828,1139534415614607388),(1829,14905446626656480772125),(1830,1026935627428962436),(1831,32989308690452),(1832,66498779238544706425299091),(1833,1031444175731146949),(1834,887266307975118901),(1835,262469584605138265084973432836),(1836,1139532216055480372),(1837,6107619350),(1838,17614238568165740544017971682778382365),(1839,454892702778236933),(1840,3911101593081446965266),(1841,1819512527802187820),(1842,477429393686700069),(1843,139102919499972),(1845,77380144857966263838302384),(1847,9003096605238333579453),(1848,9335151512112766689469),(1850,1026886689765105714),(1852,168797668373308219157782227323025587585030),(1854,454903698095996936),(1856,9445872508951536042203),(1857,887268507200036917),(1861,168797668373315653749452136906326597083142),(1864,604181237950562666751932489876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ade17a82fb15b9 0x285232ec65d0ccd 0x332411c480d86c6 0x25361678b5891eb) (w 0x2d6e2e582790c9d 0x28e650f8a39093d 0x261a520c44f1481 0x37d24c3c28114e6)) (q (w 0x160c61e8c350c16 0x316c0f387a91b82 0x12543ec80fb01e6 0x36a5f1c4750d32) (w 0x2a6c6454cc1852e 0x13343494a9b8d32 0x34606680d10966 0x131c20b80d50d25))) (q (q (w 0x11d40688493092a 0x3462b5869b0d32 0x2a7206ac69b1029 0x207220bce530c16) (w 0x2f0c1d844c78b9a 0x209a40acaf70702 0xd3c61888150b6e 0x316a40ac5a5098e)) (q (w 0x205413b4cc99a22 0x347e00580d0902b 0x1a4c31e822304cd 0x30f41c684cd0b46) (w 0x16e34d847500b6 0x347c02d89610f51 0x15ac34c84750fc6 0xe3462d84b480b7)))) (q (q (q (w 0x3cc133c69b0f52 0x123c1fc85870076 0x16c6458e531872 0x16e2b5869908ea) (w 0x16c61a896118b5 0x16e34d869908ea 0x3cc0688e530929 0x125a068c69908ea)) (q (w 0x260c0f384d70076 0x161441885f10c1a 0x1a642b68b0d153a 0x173c320856b0b16) (w 0x3445b983d68077 0x1f8c1ac8e5318b6 0x2f8a068c69b08ea 0x173c34c8a9d0c1a))) (q (q (w 0x16c2e780d501a2 0x34636f80b880b7 0x125e40e85c71059 0xebc266c69906b9) (w 0xebe248849307d6 0x1a4e0c98d670f89 0x2e2a4b0c4d70aa1 0x357c4114b0d807e)) (q (w 0x252a5f1cb0d16e7 0x131e5b984c708b2 0x34862208cd31915 0x11046b3c5471045) (w 0xfb426b84251916 0x35cc27f8d669ae7 0x12ba6b3c4d7084a 0x34841c0851f098a))))) (q (q (q (q (w 0x207c02688210d36 0x2f8c1f68bc31ace 0x299c159451f898e 0x1c92690c67308da) (w 0x3843798a6715ce 0xe7c0338d211402 0x1f1400e8aeb13aa 0x242c0808c5b06c6)) (q (w 0x208434d813b095e 0x131440f87a5009a 0x206464584ff0a06 0x2f0c26b84251052) (w 0x20c441684c707da 0x280628f881d17c6 0x20942b5828b1865 0x28bc32781e90ae6))) (q (q (w 0x9ec036820d041e 0x103c2248787105a 0x131c2128a010826 0x2072145c51f103a) (w 0x147c14588230bbe 0xd8c114428b905a 0x134410869b095e 0x1e1c27f84c5103e)) (q (w 0x116422f8d01103a 0xa2c2638bc3084a 0xa2e46787c48453 0x8a45b944c5822a) (w 0x147e17e8a7c8453 0x15fc41281f10e9d 0x19dc34189830be2 0x64c2a8474f8276)))) (q (q (q (w 0xea4262874e9403 0xd8c3f18b2d0746 0x8a44138bc307da 0x1d3e5f1883109ae) (w 0x2f0c3a784c50961 0x13a262cbe31062 0x86c08a80a718ea 0x28341998a4e8e9f)) (q (w 0x28cc17e86d705ba 0x20643a787c50d3e 0x1e1c262881d084a 0x340426484bb08be) (w 0x1e945758bf7103e 0x15542ab8bc316d6 0x209c2638d5f1046 0x135c5f188310452))) (q (q (w 0xb3c55a864c85bb 0x155c5198a6d11ba 0x131c26b84250aaa 0x8a441382dd105a) (w 0x1ada22fcbe31062 0x28cc56a88dd0476 0x117c2308b2f0296 0xfb426b84251052)) (q (w 0x131416e882d098e 0x2f8c4188229104e 0x117e27f8d0085bb 0x208c22f89ff1059) (w 0x13440f869f0a8e 0x8a441382dd1042 0x10945f18831098e 0x6740c3422989ae)))))) (q (q (q (q (q (w 0x117e114882e85bb 0xbf4262c1f11365 0x14d42aac7c5098f 0x19dc24783491916) (w 0x12c425a88270822 0x11d422f8cc911e2 0x15e43218bd88aaf 0x135c24783310aea)) (q (w 0x153c2a58cdf080a 0x11d440a87a50322 0x209440c869718a6 0x36223a7c8311716) (w 0x18be57a86050c5e 0x151c40f8d4b1045 0x2e2c1f283df067e 0xcfe1988831105e))) (q (q (w 0x15d419f81d91249 0xe1431486271a56 0x1b6c05688291032 0xbf436c86a50cd2) (w 0x36cc4d948dd919e 0x10143918771098a 0x34a24d9c8291032 0x11741d98c5b0706)) (q (w 0x2aa43c389e11362 0x13a40c681930f4a 0x26cc2a3854f09ae 0x1b6435286db0fc6) (w 0x20bc4188b8b05fa 0x209a4d9c82d119e 0x208c45789ff898a 0xbf44cc83391366)))) (q (q (q (w 0x233c41788311716 0xcc446e882d0ada 0x352c3a788229367 0x1b6435286690db6) (w 0x20c44178b8b05fa 0x26cc40f4a4f919e 0x26ce2b68331149e 0x15d42bc82370c5d)) (q (w 0x2b441488191366 0x1b6435286690db6 0x18be46e88cf05fa 0x151c411850d047d) (w 0x15d42f883e307d2 0xf6419f881f1246 0x235c46e882d0c5e 0x1b64334869d1062))) (q (q (w 0x36e219fc8cf05fa 0x367c51f82291af6 0x1f8c17e86d90d3a 0x8a64188609105e) (w 0x23c2317cb011739 0x29cc02b48dd98b6 0x9dc41749b38dbe 0x117c7408c8a949f)) (q (w 0x26cc52086670cca 0x16943f186df130e 0x20bc4a58a4f0c12 0x14d429b8c8a949f) (w 0x2b5615b8822956b 0x261a573c1190f51 0x2c063f189878dbe 0x38824bac02712e9))))) (q (q (q (q (w 0x199c3328c8b08be 0x2c0436f89b31482 0x1a543f186090baa 0x45455a8a549367) (w 0x13a42a881910f8a 0x2aa4370882308ca 0x1b1c18a8a73060e 0xf4c1e686a90d9e)) (q (w 0x10944178b8b0fc6 0x29b4665430788be 0x1a4c2a884e509b2 0x110458c87871046) (w 0x10042088413088a 0x1f8c40c8c8b165a 0x26cc416856d149e 0x117c618881f084a))) (q (q (w 0xc56356882f1716 0x1e1c3678d311551 0x113422886891046 0x1a54183831512f6) (w 0x30c440f84251366 0xc1e4178b8b08be 0x114630f8b1914d9 0x1a545278aa914d2)) (q (w 0x20bc4d9882d1716 0x4544788a6c8d8f 0x15440c887c50c92 0x20bc4168a4f1716) (w 0x207c4d986c709d2 0x20bc5c5847b1862 0x17c41f7831515aa 0x2e2c212845f060e)))) (q (q (q (w 0x29c42ac4307905e 0x20bc5c586e1056e 0xbae30b82ea856f 0x1a4c5678ab11995) (w 0x10f45ff87c5156a 0x20b42b68a4f1032 0x20bc5c589b308a2 0x35743c343158d5a)) (q (w 0x322c5968401062a 0x208c18387e3062b 0x2e2c618881f056e 0x37fc3674559905e) (w 0xffc3448583006e 0x1a5430a897b0696 0x6a404d8ca48c93 0x6444dc4a4184fe))) (q (q (w 0x29cc5548a410f8a 0x30c440f87e305da 0x3742520c82f1716 0x6a44a485290282) (w 0x2afc3e28ab512f2 0x185c228864b04e2 0x1f8c52086cf0be2 0x1a5452789b3105a)) (q (w 0x1aa44178b8b08f6 0x10f469886c68353 0x19242ac81a90f0e 0x30c440f82b71046) (w 0x26cc416882f1716 0x114450a41a9860e 0x4544788363104e 0x6443c387c51aba))))))) (q (q (q (q (q (q (w 0xc1c5278551032a 0x2e2c23d89b309ae 0x20bc0d485090f4a 0x26dc4ba8484856f) (w 0xe042b585988a53 0x114411c88270d36 0xe544178b8b0936 0x1cfc1e989b3149e)) (q (w 0x206441484bb0e46 0x10d421585290cde 0x14143d2881f056e 0xe5441484bb0a12) (w 0x20b40d484d70ada 0x23d441342399366 0x14844bd85650ad6 0x126c414881908fe))) (q (q (w 0x150c34a8a4f072a 0x10d44178b8b08a2 0xade4d9882d0856 0x31441a78b2d0761) (w 0x65452e87868a53 0x148415b834b0aa2 0x207c2a184d70296 0x20bc3f18b8b0a52)) (q (w 0x1e9428e8314856f 0x2e2c294881f056e 0xc1c11c882f0fc6 0xfc41141a98352) (w 0x20bc5c581a90473 0x209c5278ae08353 0x26cc41681a90ba2 0x1744134859e8353)))) (q (q (q (w 0x18f434d83810ad6 0x1d41d942698c76 0xc1e03d8bbe856f 0x12c41d983ef1569) (w 0x1b3c19f85a70f8a 0x26dc26b83311552 0x4ac06e84870912 0x209452787e3060e)) (q (w 0x119c33e868b0352 0x2e2c23a881f08fa 0x26c218ac18d105e 0x1e945548ca90e06) (w 0x1f1403c81911916 0x1a4c3c3811518b6 0x63418a84a9094e 0x11d440f847b08ce))) (q (q (w 0x32aa18ac82f1716 0xd8456682850632 0x6c417684450766 0x6a44b08bcc850b) (w 0x2422253c67d0d16 0x129c07b836118b6 0x2cb41428787087a 0x1a2c32081a91916)) (q (w 0xc5423a847b0cfa 0x20bc5c5847d060e 0xa160d882ed0fc6 0xfbc07b8b990765) (w 0x14743678ab307ea 0x6a417681b1050a 0xc1c33e868b0c82 0x1f8c4178b8b08fa))))) (q (q (q (q (w 0x11f462d894e850b 0x3744db44a788ea 0xc6449545298256 0x322c290809f061a) (w 0xd3401c89d9017e 0x109421e83b30f0e 0x129c29484a90aa2 0x150c23d84670cfa)) (q (w 0x1f8c23e8307062a 0x207c14287a509d2 0x27e4178b8b08ea 0x6ec3c3843d0aa1) (w 0xa143d284e9013e 0x20bc5c58475103e 0x20bc5c58239062a 0x45455a84b0813f))) (q (q (w 0x2094527833e817f 0x2b8441342858352 0x2e2c08a88f1062b 0x1f14417809f149e) (w 0x39645fa409f850a 0x129e1e48b0e867f 0xd361a6808907fd 0x159c1b18a4f1579)) (q (w 0xe0441381a9104a 0x33ea254c82f1716 0x27c41689e5037e 0x14a64178b8b1046) (w 0x14d4258891315cd 0x249c3078ab48ab3 0x20b44178b8b0962 0x2e2a2d3c4a9013e)))) (q (q (q (w 0xa143e2882f022a 0x26e40ca87868c1f 0x33c455a87a500f2 0x12a45c5860f0962) (w 0x14a404f882d0dbe 0x1e614287c5105e 0x207c4918475067d 0x1e64178b8b00f2)) (q (w 0x4ac1d985690b4d 0x6340ca89e1022a 0x71440f87a51372 0x1564645844f18a2) (w 0x2e2c14287c500f2 0x20b436f84a9072a 0x20bc0d48529013e 0xa161448cf280f3))) (q (q (w 0x19e433f88fb1bf9 0x1b7c63f8b570c22 0x2fc5c542e785ce 0x1e41e484a9105e) (w 0x12bc34d89fe867f 0x20bc5c584a905fa 0x27fa19fc33f0f8a 0xcfc29b87c505fa)) (q (w 0xcfe4178b8b00f2 0x1a6c2e98a6116d9 0x2e2c24d87e3067e 0x1e4221882f072a) (w 0x2c2219fc09f105a 0xecc1988aaf17b6 0x209c2b38d0f060e 0x11f423a8c05103e)))))) (q (q (q (q (q (w 0xcfc34284670d1a 0x14a403c84010886 0x209404f882d0952 0x1f8c40c8a4f0352) (w 0x1e6356882f1716 0x35204fc3331369 0x31fc3d240d58b9e 0x109c2a384d709d2)) (q (w 0x2074320881915ea 0x6a62f886ad00f2 0x6a4272859d0a8d 0x2abc64f8575046e) (w 0x20bc03c881d0b82 0x77e0ef86d88353 0xe6a19fc7230ee2 0x109c36a84a9880e))) (q (q (w 0x159c04f833f0a53 0x2abc0d486690cde 0x190441488191332 0x1e440e88250b82) (w 0x1c405b409f905e 0x6543e28787016f 0x2bd455b818d0322 0x2c245cf8579046e)) (q (w 0xfac1fb88270ace 0xd7413387a907ba 0x2fd4079892f0662 0x11d472c8493091e) (w 0x206404f881f1246 0x209403c881d0b82 0x1ab441786411716 0x6a64178b8b0472)))) (q (q (q (w 0xe6c1d0804706f1 0xde621385468473 0xaec35a8d83143d 0x156634f88cd1466) (w 0x1572047c249011d 0x3082124c56108be 0x133c5964569871a 0x332457f89e901b6)) (q (w 0x19dc24883490fc6 0x167623a84930cfe 0xecc1a48ab50aa9 0x45c2ab88270962) (w 0x241c1807511ba 0x14922aac81d08ea 0x233441845578362 0x28f22d3c2fd00f2))) (q (q (w 0x87449d82490632 0x36c249850f028a 0x5c42a187a901e6 0x18ee07d8a7a8c1f) (w 0x924324c30b0311 0x18ec30787c5034e 0x29c1e483d30836 0x19dc343869b0722)) (q (w 0x29e23a84b10966 0x209416a86e31059 0x20c411387470f4a 0x47c6a680330492) (w 0x20640538c5b0246 0x29e40a84751052 0x48e62d811f1b49 0x20c2307c0fb1b49))))) (q (q (q (q (w 0x1ea40798c2f119e 0x322c3e2850b0c1e 0x29c297852b0a62 0x176407f40a788ea) (w 0x15a4525852f1536 0x29c08b8055199e 0x10e4500405588ea 0x1f1426b8787103a)) (q (w 0x454091807700f6 0x27c43d240a798b6 0x135c467883118a6 0x3cc5b3849481ff) (w 0x2fc66783630f52 0x145c40e863b0a6e 0x11d403c86971cb2 0x48e3e2881500c6))) (q (q (w 0x18ec1988c890f51 0x12cc1b18677073a 0x11d455a80bf199e 0xa1c05d45d980c6) (w 0x36c416813d02fe 0x287c2a382c70c86 0x1dc67f87a901e6 0x277c3c381a500e2)) (q (w 0xf2428c83fb0f4a 0x1f8c1ca89830bb2 0x117c26b881508ea 0x48c41880a70f8a) (w 0x2fc33b8c388247 0x159c2ca836315fe 0x1e9c07981f1104a 0x1ec47887a9104e)))) (q (q (q (w 0x1f14091881d0aaa 0x3fc40a80a708ea 0x1ea4079859d017f 0x3fe40e855500f6) (w 0x19dc1988e090969 0x2fc09ec4930922 0x18c23a87a901e6 0x1e1a05fc0ff102a)) (q (w 0x3fc03882c7991e 0x2fc03b82c68acf 0x15205fc0ff0ace 0x2fe05f88230b4e) (w 0x6f43d480cf0929 0x1f403d83a70cee 0x242c29881a700ea 0x1f1423a80550436))) (q (q (w 0x11d409e43a7817e 0x208c07f81230252 0x18c40a80bf074e 0x15441740bf905e) (w 0x316c053807b1046 0xbf43e24055817e 0x15da05fc115014f 0x209407fc1d90c02)) (q (w 0x7c4533882700b6 0xad43388293052a 0x20a440c80bf0562 0x316c4178815003a) (w 0x135c4f840bf8202 0x35343d28bf51046 0x2fc4188c530d2e 0x4543e28c5b08ea)))))))) (q (q (q (q (q (q (q (w 0x1d3c02d89fe817f 0x1b6435286690db6 0x8fa091c2fd119a 0x14346a582291722) (w 0x48c41189e51a9a 0x20c434e80790d2e 0xbf432088cd0db2 0x145c50581a88247)) (q (w 0x109452b413d8d2e 0x15544ef85470f0e 0x24bc07981f909de 0x4f441881a50256) (w 0x2ad429b85311046 0x11d423f81230f8a 0x34fa09ec0bf00aa 0x19c43d482af00b2))) (q (q (w 0x4ac2ca80fb01e6 0x1541b181a503e2 0x1a6c41384b1102a 0x2fc23a813d0966) (w 0x4f409187c4827b 0x1e94497892c8247 0x209402d8314827b 0x20a440c813d05aa)) (q (w 0x20b405f805508fe 0x16e14588150246 0x3ec07982670629 0x32b43e281a50256) (w 0x15423a803f1046 0x48c4168815017e 0x314c3d28079103a 0x156417805b1062)))) (q (q (q (w 0x15f202dc50b1915 0x1b8c4e540bf846a 0x123c01e84d48247 0x6a62838dcc807b) (w 0x9fc54982e3133d 0x16e27f805a83f3 0x6cc00580f71811 0xe41fb835a8453)) (q (w 0x12d41d68bb0847f 0xbfc4254267986a 0xffa13fc19d1526 0x9746b5428b9206) (w 0x335446681df03ca 0xac41b42b58d3e 0x349c407431590b2 0x205c1adc1cb02ae))) (q (q (w 0xeb61298774874f 0x26122aac157101d 0x145c367456788f6 0x1676729857e8b2b) (w 0x208444889e30f5d 0x1fc443645a790e2 0x278c3de45d994fe 0x180643f882f118e)) (q (w 0x207c417804d1041 0x167634c859c8c97 0x1a4e43f8261111d 0xff41fb83f10515) (w 0x137c69c46c787f6 0x3ec1e8470388d6 0x174c1db474781e6 0x1d3e1958329075a))))) (q (q (q (q (w 0x270a3bac44f0775 0x20c2022c047008a 0x1fc6412882d1002 0x182454e8b691a4d) (w 0xcf431b83a09003 0x18242ea83988c6f 0x55c40781d10396 0x153c26d8c9282af)) (q (w 0x12d20e8ccdf0a96 0xcdc6ce43998722 0x1c946a786f31306 0x11bc19bc62d141a) (w 0x233417a83171192 0x2cc2f1836b0df2 0x180c19e839a901f 0x178c3a4840d080a))) (q (q (w 0xcf41de8d44867b 0x178c393876f0e4a 0x101431b85fc877b 0xef44c18d4f0e92) (w 0xbec392873b0de6 0x178c0858337119a 0xcde238804d0166 0x353c4c183e31969)) (q (w 0x101464b86ec877b 0x11bc2388925067a 0x1dbc50f84a5093e 0xcf639287270e42) (w 0x233431bc25d143d 0x13fc285884e9097 0x61e09a81869193 0x155246ecdd50aa9)))) (q (q (q (w 0x16dc270463f8c7e 0x23d62868e3a89c3 0x25ea481c1af1361 0x6ac71c49098d2a) (w 0xbfe17f8a529247 0x1bda319c5cf0c65 0x11f457f46f788f6 0x165634b8594924f)) (q (w 0x39c202bc6df00ad 0x1b7c5ab492b8d2a 0x252636f8b0a925b 0x2a224b0c69b19dd) (w 0x1b7c6bd49758bc6 0x49e2e2812692f7 0x2c0a4c2c3db17d5 0xd9425249998b5a))) (q (q (w 0x87e19c821e933f 0x38b20fcc1b503f1 0xf843ae49b18dbe 0x1d7634c87d887c3) (w 0xb523eccc351ad1 0x172c2c642d58b76 0x26ce0598c4a8b1b 0x10821c2cafb0709)) (q (w 0x2f1470044218b96 0x23124dac04d021e 0xd8c56849c38b92 0x277e2348dba93b3) (w 0x36c09988cf1c01 0x26d404c8b7f0d0a 0x15ac2d2801101e2 0x29d420184e114a2)))))) (q (q (q (q (q (w 0x13413089c308d2 0x380406e8c848133 0xedc19888cf1286 0x277c04c83ad00ea) (w 0x11a453a84030b4a 0x1344a582611386 0x4ac4ec83b68133 0x26403d80f706a6)) (q (w 0x252c4e18a750806 0x1694234826114a2 0x21ea04cc1bf009a 0x6fc5f444038662) (w 0x2c54191487b8dc6 0x35945cb8b4c9287 0x11a41df84df0bde 0x21ec261891a877f))) (q (q (w 0x6122f7c6e3037e 0xd8c20149b58992 0x246c26b849f090a 0x26423486e3037e) (w 0x100c532804c8807 0xefc2b88b4c93b3 0x137e02684df1aca 0x1a7c2f58da11285)) (q (w 0x19041ca846909be 0x15c64ec858b0132 0x15c44ecc5c31155 0x100e201804d04c2) (w 0x19d22b8c00f0759 0x132049c4bf0126 0x173443745d98bb2 0x100c420804c93bf)))) (q (q (q (w 0x278e2e6804c93c3 0x1a7c2f58da10645 0x11a44f18867077e 0x162c20185d90c82) (w 0x1321dfc9e10ada 0x100c13083bf13be 0xefe02684031476 0x82411982311add)) (q (w 0x8dc4b941d783ae 0x260a119c2d91ade 0x1a7c64383b509f2 0xed638f875b078e) (w 0x21da2ecc4e70d71 0x98443a475b8b6e 0x22c30983fe93c3 0x278e34f89e68c27))) (q (q (w 0x25d24f2cafd0411 0x283412e8643080a 0x27fe4668a1f0a8e 0x28062e883530b09) (w 0xaf615e82bb0561 0x1a6c2b585d1120d 0x18245408a3e920f 0x2f82505c6950dbe)) (q (w 0x16445114a158dba 0xac43b45918a62 0x101450f4a2384c2 0x95412e8596947b) (w 0xe7c507839c8b2f 0x293e0cd8dbc9483 0x15822c9c52d0b25 0x308a529c55d07da))))) (q (q (q (q (w 0x28645964a5580f6 0x4dc28184d494af 0x11dc27f87a094bb 0x29c617e87de94c3) (w 0x13253ac3bf118d 0x22d24e1c8c71386 0x29ee463804d0b6e 0xa1c2f6813505bd)) (q (w 0x374641831d0e8a 0x1d4419d87bf059e 0x12c2e688311312 0xbd40d2899111a2) (w 0x254c70187df05e2 0x11a440b8859117e 0x227c463804d0b4a 0x270c53d858b14ea))) (q (q (w 0x4dc6b68bce85bf 0x135c0b781691182 0x335c3a284010bda 0x3740758c81059e) (w 0x22fc418833b0ea2 0x2764372846910b2 0x380c17a85cd13be 0x1342d285b7116a)) (q (w 0xb7c4a987df034a 0x23444c8804b062e 0xb7e4638a75113e 0x12142a380e71c1d) (w 0xb7c3df84e9136e 0x264446883170096 0x13423485cd0b86 0x39e53a889f118e)))) (q (q (q (w 0xe4a16fc38f16fd 0x10c022438f8ba6 0x25cc5a2891c808b 0x1dc03887668bdb) (w 0x38f41a782468e8b 0x37c2123c6990ad6 0x122c243846b08da 0x216617e88e0902f)) (q (w 0x25b22d4c5a91611 0xce42458ddf07d2 0x31e43858ccc9183 0x19cc235846d078e) (w 0xeec1c783b291c3 0xd4403d8d1108be 0xe3e02a81131b56 0x93612683fd0c39))) (q (q (w 0x152c519814f0ab1 0x1fc2260c4db0982 0x1afc065866f0662 0x136c3d2892f0646) (w 0x20c441484d709de 0x10dc40e842b086a 0x1a84191461d905a 0x10ac30e86b50cd6)) (q (w 0x20a43278437086a 0x10ae0268831105a 0x187641780551715 0x20bc3f8cb0d1061) (w 0x230433585289323 0x207419c88291bbe 0x1a6c6c348c180f2 0x7c40ff88270af2))))))) (q (q (q (q (q (q (w 0x341c15949c383d2 0x15e410f867109d2 0x188c4d649d98672 0x1d2c4b68741057e) (w 0x8142b78adf080e 0x17d42fb88c113b2 0x2abc24d88191052 0xd8c4e18067024e)) (q (w 0x208c547843719b2 0x2e2c40e83391322 0x20c403c85dd105e 0x49e2df86410ada) (w 0x49c37a8bd50fd1 0x206441489911046 0x16fc19c8b8b0936 0x20bc4188079103a))) (q (q (w 0x49c02a881e824f 0x49e41788311716 0x2b6c16a81e515b9 0xafe26b8982840b) (w 0xcc4684456f8ab6 0x1e9456e822703b2 0x2b6c16a8d4903ca 0x126c325842b1046)) (q (w 0x16fc32088191052 0x49c41785f30d5a 0x233429880a683b3 0x2d7c411855b014f) (w 0x207c26b84f509ce 0x49c0ec882100aa 0x193c212812713c6 0x76609385f30b7e)))) (q (q (q (w 0x76413a82790409 0x49c40c8829105e 0x49c050882e83b3 0xd9459240a183b2) (w 0x7660508824824f 0x289a102c3570921 0x180c6b242d58342 0x2f421abc76f078e)) (q (w 0x1a545e4442b8d32 0x15fc1fc89708beb 0x192c34c834f0eba 0x188e4178b8b1296) (w 0x214c37aca6303cd 0x378a3a0c5d51ada 0x295455c47e981ee 0x4f63d2819b027a))) (q (q (w 0x13ac2a383e30d69 0x230636f8d5890a7 0x12141d0842f11c1 0x8bc0e989d70662) (w 0x7c42e68d370416 0x2d43638c8a845f 0x1b43c3809b1c7e 0x45447d822f00c6)) (q (w 0x206441487e30f8a 0x207424d882f103e 0x131c175869500f2 0x1aa441384e91b0a) (w 0x24b455486890d3a 0x261c48f8baf1256 0x1f8c04f86950c12 0x1f12117c6df103e))))) (q (q (q (q (w 0xb1e0d281bb058e 0xd0468380e11231 0x7dc0f8881719ea 0x200430f8827157e) (w 0x18244c383790cc6 0x27c26b845f0d2a 0x20742e682c7045e 0x20a43f180790dbe)) (q (w 0x126c417881f1032 0x2d0c4708996813f 0x7de35b86d881c3 0x1ae435a823b1052) (w 0x8be34f881f09ce 0x7de414814b03ed 0x151c0ca8a3d087d 0x1c743a988531372))) (q (q (w 0x1e9457588cd05f6 0x1ad411d882903ee 0x207c273869f0d72 0x23840a78d3883ef) (w 0x233c42989b901c2 0x1a7c35c86b50476 0x7dc11784e706f2 0x126c32088191052)) (q (w 0x27c418881f1046 0x137c191409f9046 0x38634f85eb1942 0x39c23485b70b9a) (w 0x27c4108b8b0c96 0x1904417881f1052 0x19cc2368ccc813f 0xbd414982c0829f)))) (q (q (q (w 0x13a42a341f78d4e 0x370c2d1422f886e 0x341c076861f052a 0x1ac033836314d2) (w 0x2a3c1cd86951552 0x120c34d856b1062 0x151c41384d709ce 0x10dc05088250b66)) (q (w 0x33144b640ed845e 0x1224272806b00ce 0x1faa149c48b151e 0x24941168b5b03ce) (w 0x29a448186290c4e 0x15ac41886951552 0x209c26b84e709b2 0x20a42d980ad0a8e))) (q (q (w 0x10dc05088251032 0x12f441842c18f4a 0x151c16084e70f0e 0x3b414983310666) (w 0x192c40f8829045e 0x20bc4a580a1104a 0x27c4168823086e 0x1e42288a5a81db)) (q (w 0x209432580ed103a 0x27c416894b0142 0x17ec5ad4079905e 0x1ac18b8174813f) (w 0xd9409385fd008a 0x3b62e88246808b 0x49e2e8856b0c45 0x31e447f81f11331)))))) (q (q (q (q (q (w 0x4f433f89d282eb 0x13bc5ef87a5125e 0x10141c784670a8e 0x20b40ba84010bd6) (w 0x11fc40c88290142 0x287c42588cf0f8a 0x1544108853119a 0xec413413d8d3e)) (q (w 0x1a7c2f58d8508ce 0xbba0bac0551042 0xf1c0f886f903ae 0x20b40ba8c7911fe) (w 0xc5c50f884b1032 0xd3c34f8853119a 0x2084260813d104a 0x363a0bac82900aa))) (q (q (w 0x20940ba8641024e 0x15441084c1027a 0x27c63c41279052 0x11204fc4370c4e) (w 0x19bc252833701fe 0x23fc6818365084e 0x49c40e809f146a 0x130446680ad10a6)) (q (w 0x1a7c410884b143e 0x208c40c882900aa 0x11603c847f105e 0xec34284671471) (w 0x20741a7856b1042 0x173413b8815104e 0x1142d285b71296 0x20bc03c861d1062)))) (q (q (q (w 0x2e2c36e8cfa8077 0x238a022c03b105e 0x1b8c1248123119e 0x150c49d80451062) (w 0x29c41040798076 0x92403c881f077e 0x20bc02288310dc6 0x11601d85431276)) (q (w 0x20c45c5803f0075 0x4046754079905e 0x305c25887c503d2 0x29c30f803b0436) (w 0x76204fc0790076 0x1ab4022882d01da 0x28441640a780f2 0x138c4ea40a1808a))) (q (q (w 0x7245f78727125e 0xaa433a80a1104a 0xf741da846f0942 0x20a46a188cd015a) (w 0x162c34f85431032 0xefc40f86270c52 0x208446787c50076 0x114416882f013e)) (q (w 0x25432440ff80f2 0x20746198787024f 0x207c34c86ad01da 0x1f140d68249077e) (w 0x114416882f119e 0x315a09ec03b00f2 0x248a0bac07701f6 0x11e4249805b0616))))) (q (q (q (q (w 0xec0ba87a901e6 0x3b4619881c82eb 0x1ab409e81750f0e 0x9241df881f0d32) (w 0x20bc46787c5035a 0xec03c8045105a 0x108c05285a2827b 0x125422f805b0d0a)) (q (w 0x44c07d83590922 0x1f1430f813d1b56 0x1a6403c80ff119e 0x27c41083bf103e) (w 0x2962b5803b105e 0x294050c0a11049 0x2940538496814b 0x27c41083bf103e))) (q (q (w 0x287c022803b105e 0x1146c7409f80f2 0x15ba03cc079013e 0x121a04fc4250c86) (w 0x1c0c519855902a2 0x17ec6438dc708d6 0x189c31488191052 0x193a052c045105a)) (q (w 0x35944928231013e 0x192c29880a51ade 0x18a440c882908fe 0x6b4022882d0c4e) (w 0xd8c1de87c50076 0x3554410409f80f2 0x27c40f83b500aa 0x150c40c8829077a)))) (q (q (q (w 0x18a403c83630076 0x156022882d0c4e 0x127c23387a10141 0xdf4410864b00b6) (w 0xec02a881d0702 0xbf417a807906c6 0x114417894b119a 0x20bc01d87f1143e)) (q (w 0x209c40680788077 0x11401d8e1914da 0x106c6bb403b905e 0xb5c2028c78808b) (w 0xf7c51888d70daa 0x2624245866b08d6 0x156274854701d2 0xfc42308411064d))) (q (q (w 0x25403880bd016a 0x1e60f589e480b7 0x27e50d8e0b1695 0xf0a050c97b0d91) (w 0xddc43840a5930e 0x28c4053c7af01d2 0x221a05ac2cf05da 0xc7440082f11a5a)) (q (w 0x261c0528833142a 0x2d43fb86950c12 0x1a5c6638c2c814b 0xce41cb885e816b) (w 0x20d419880b510e2 0x29c28a8da70be2 0x22144de8cf901ba 0x2d2a052c28d014a))))))))) (q (q (q (q (q (q (q (q (w 0x266a053c5010a22 0x13c400a40b587ca 0x13a444040ff8dee 0x54601589e0827b) (w 0xb8a0bac50713b9 0x5860ce81611776 0x31e20ebc30105c5 0x20d20ecc8d7198a)) (q (w 0x142c102422f8be6 0x92608b8568848f 0x220213bc5eb0645 0x22e2149c89101ce) (w 0x2ea42ae85630a56 0xb0627384868553 0x3452163c0fd11e5 0x852175c67f0cf2))) (q (q (w 0xc2447d83010c1a 0x1f941ea88ec842b 0x3684301432388d2 0x2d44191876b0d6a) (w 0x139c14680b30d3e 0xe3e5068974866f 0x31e21cbc52d14b9 0x1a7c11988cd10a6)) (q (w 0x27a43438aa2876b 0xf0e08c80f50266 0x2fc433b8b7b1289 0x244c1e183ad058e) (w 0x2bcc12f42c788ea 0xbec12b862d03ea 0xac130887c83eb 0xf7e1698ae88787)))) (q (q (q (w 0x6e60dc850f0ab9 0xac415e82551bb1 0x2b2c45343e58566 0x135c3ff44239962) (w 0x15cc1f38b94887f 0x121464a8c990d76 0x17644e6866b01d6 0x229a228c28d09ce)) (q (w 0x74c06e8c2b150e 0x114443e89730542 0x117e462828d10d6 0x135c3598e830921) (w 0x5d42008b7688c3 0x1abc46787db03be 0x2b643bc8461151a 0x29440ee80790e4e))) (q (q (w 0x230c14688b70ada 0x257416c82d3059e 0xb6c3dd81b101f2 0x121643588c508be) (w 0x25c409585d10e71 0x1f1c631868d060e 0x125e2aa8699069e 0x257424b8485114d)) (q (w 0x6c4146886b01f2 0x231422f82db0f76 0x1bcc41582b2890b 0x38c075872514ce) (w 0x170c0ee8a9700f2 0x2d41a24497851a 0x1cdc160848b0cd6 0x82c139829d03b6))))) (q (q (q (q (w 0x309445881f11a6e 0x18c03a8799075a 0x21ac52a812b12be 0x125c27382db0f76) (w 0x22dc42882d305b2 0x22c2139c04d111a 0xacc0f481f1120e 0x13444682730202)) (q (w 0x125c453828d10d6 0x22dc42882d305b2 0x1c841ea891c84e7 0xacc12a81ef0402) (w 0x223212ac28d11d2 0x1d41d68c25066e 0x9540808a550256 0x6c4435827309c2))) (q (q (w 0x21f424b82db0f76 0x117c16982d9090a 0x230c45b8851118a 0x15cc0208b5284ab) (w 0xeb423683e70052 0x247416089a50916 0x139c06e80f101ee 0xa42b98b9484e7)) (q (w 0xcde48e89a50916 0x121443e827304a9 0x231422f82db0f76 0xe0415b83ac84ab) (w 0x364c14542b7984a 0x22c456c88a70d2a 0xff41f88089056e 0xbb428e816f07ee)))) (q (q (q (w 0x37407487bb0362 0x7946ec445f916e 0x52c35688b703ea 0x18542d28e2e890b) (w 0x1a3436785990be2 0xe0447883130cfa 0x40424288b10d36 0x22dc0a5851d07ca)) (q (w 0xf241e1888d0d5a 0x27c43ed43e5859e 0x119c27488f1022a 0x22dc02a44859312) (w 0x3614492449790a2 0x11ac24288b103ea 0x1eec16889890cd6 0x2474518823507ca))) (q (q (w 0x214445b83dd08be 0x7d61e1888d051a 0x22dc0f28d971bb1 0x4ac03a83ac87cb) (w 0x2714474445f94aa 0x2dda242c101022a 0x1f6c4bc81331802 0x22c469682f105fa)) (q (w 0x28c225ec45f184a 0x12f406e891d07ca 0xf0c44686ad090a 0x1eec0d884970f76) (w 0xeb20fac1f5092e 0x45c08882030f82 0x27d453c88a687cb 0xf9459888b11962)))))) (q (q (q (q (q (w 0x16a46598a30890b 0xcc41a7848d114e 0x125e06e88b10d2e 0x399c1d9841116ed) (w 0xe0c2588313092e 0x2cc4242820300ea 0x21f434b8c5107ca 0x9541e1888d03ea)) (q (w 0x1eea0fac86b1186 0x144c12ac87d17ce 0x9521f2c2a90a16 0x2ddc12ac4ff0a06) (w 0x23141bd82a907ca 0x295407883ac8553 0x7c4368810118ae 0xf96458836309c2))) (q (q (w 0x2f9c43e82030921 0xeac1d183e50f76 0x6fc29582550ab6 0xfc46283830702) (w 0x21f410184228757 0x1f6a1f2c2db17ce 0x28642988423919e 0xeac59683e50f76)) (q (w 0xfc1c188c50552 0xaa644d81bf0aaa 0x31941d18aa716ed 0x3e4287822712ba) (w 0xf9637d84908757 0xb6c12a8aa70746 0x1ae212ac3ab0f76 0x6fc63283a389ae)))) (q (q (q (w 0x142c1a483e4890b 0xb6c12a848516ee 0x233c3ed83ab0f76 0x26443e81bf0d3e) (w 0xaa444683c3118a 0x50c3dd40999136 0xeb212ac0dd01f2 0x4ac26a80d30226)) (q (w 0x95474883af0cf2 0x108c68884770aaa 0x6fc605855b118a 0x233c462425589fe) (w 0x1f6c44683c30553 0x95612a852d0a56 0x86c52588f90fb5 0x95443e8403111a))) (q (q (w 0xaa43ed4255851a 0x100c446803f0436 0xaa21d5c89b0132 0x22f410887db0a1a) (w 0x143c5f287ba8553 0x23140df8c6509ae 0x1b84462869f0846 0x80a154c1bf0552)) (q (w 0xd241d9849100ea 0xaa45bb844d0a16 0x26412a83ab10fa 0x21ac46181f51136) (w 0x7d6285825a8133 0x60204cc0990075 0x348a0c0c185083e 0xe045c042038522))))) (q (q (q (q (w 0xb6c6b742558ba6 0x1584261856284b7 0x1ebc1df87ac8523 0x2d2c1df8c288553) (w 0xebe14883da8757 0x1c0a1f2c5d31a31 0x152c42989ff02e6 0x8ec34f88cd03ca)) (q (w 0x24920b9c4e71306 0x261c33341e59b2a 0x100e36f85cf0c12 0xa9a20fc6991635) (w 0x8de16c8d6f046e 0x121627384ef0f59 0x221a017c02f07a1 0x33a444144979446))) (q (q (w 0x5460a88884897b 0x622260c4eb1ae1 0x3944129405d80ba 0x37423044c79c6a) (w 0x11860ee8a8d0fce 0x158a26fc9ed1249 0x46c2b444f188aa 0x1eb413087ae8237)) (q (w 0x14460ee89f28a03 0x107429f443f887e 0x1b1433784888ab3 0x15ce0ca8bb68adf) (w 0x25da1a1c0b50685 0xce42b745998be6 0x142428e8c288adf 0x98447680e68b53)))) (q (q (q (w 0x16ae2d581648bf7 0x4ac3f480710659 0x3c4a282048bfb 0x187626d8546840b) (w 0x26ca0f2c9eb03c9 0xa3415882af0092 0x190e08b83ac8c47 0x71c640872d102d)) (q (w 0x19260598bfb0392 0x158a325c10314cd 0x2e1a22dc50d08b6 0x2b2444c46858c86) (w 0x77414680b300f2 0x2cc16c89ce8d5f 0x2e1a362c29f0d6f 0x2b92342c6850222))) (q (q (w 0x3ac35b46c7822a 0x11dc52346d181c6 0x269c6bc85988dab 0x68c05b45998be6) (w 0x14e0298a5e816f 0x19b236ecdb51701 0x19b62268441166e 0x15c237bc00f18e5)) (q (w 0x36bc2818571802a 0x642b845038a26 0x13c60db84f08ae3 0x13c451482410ae1) (w 0x1aa45f641b7836e 0x10ce21983c68483 0x1bda278ccbb0f31 0x2416f46f7802a))))))) (q (q (q (q (q (q (w 0x14742b842df8ad6 0x145c2b8451d8a12 0x6b42c8472d8a0a 0x135406783288e73) (w 0x15c2067c48f17ea 0x1b141594753889a 0x67c5bc46c5851a 0x1c7e38f8dbe8f0f)) (q (w 0x224a3d2c19f0639 0xf246a047a99cfa 0x11a460a47c187a6 0x1a5c01e84928f8b) (w 0x123a01ec6a90a0a 0x8941c947e39ca6 0x14141e68e1e844b 0x1f9e07c895c8727))) (q (q (w 0x1fae0da828918d5 0x28ca3f8c679198d 0x1b1a0b9c4e702e6 0x28f42a347ff86f6) (w 0x205633f80da901b 0x5d40d482e90119 0x50a0d4c3cd033e 0x46425842e981ba)) (q (w 0x20761bd8c069033 0xcfa36eccd30db9 0xd3c3ae433f884e 0x207e33c8a808ebb) (w 0x91a20bc699082d 0xac43c482181f6 0x17b47454823917e 0x1bf419d87511b2e)))) (q (q (q (w 0x2d1c18b80ad0076 0x13435683151046 0x209e36f8b74904b 0xb3c35683150ea1) (w 0x92a3a8c03b009a 0x2adc4a187490eee 0xc54411815519be 0x1dde320804d0d5a)) (q (w 0x12ec14086651851 0x1f3426b83e105ce 0x254c0aa854b0a9e 0x1ddc2e98501126e) (w 0x208c24d882510ba 0xac3f986ad062a 0x162c3a886df009a 0x1a3c329805e82ab))) (q (q (w 0x1aac59a8a370d92 0xc744608b1f0502 0x254c3e68e0305e2 0x1fcc412885d0ba6) (w 0x1d4436f804d0056 0x1e3a02fc155031a 0x6440ca87cd1626 0x17c42e87ad0ba6)) (q (w 0xac3f98155104a 0x131202fc751009a 0x1f343c78b5905e2 0x1b020aac191032a) (w 0xec0f8833b0682 0x21e441b86f9015a 0x98436f875102aa 0xbc44c3831c82ab))))) (q (q (q (q (w 0xec3578d2d02a2 0x1fcc36f88790936 0x23dc4bd419184c2 0x173443b86af0322) (w 0x22f4223885d0abe 0x1ab425e88f51c92 0xec43c849b0c82 0x64613087f30dbe)) (q (w 0x125a0aac1550a95 0x135c24d815500be 0x15c34a8e6e80bf 0x170c42e815111ee) (w 0x190435685cd0eb6 0x55613087f30936 0x6460aa805f0321 0x100c3e684d110ed))) (q (q (w 0x111c35781510322 0x17c25e88f51c92 0x126c01d828d02aa 0x246c13087f310f2) (w 0x98424d84bd127a 0x10c41d0405f8dbe 0xb6c01d4155816a 0x255419584b08323)) (q (w 0xa0600a800f0032 0x97a173c1171661 0x3814447425784ae 0x172413d820e84bf) (w 0x1a7c4c587ce862b 0x84412086ca87c3 0x1316074803a8483 0x135c43888d7090e)))) (q (q (q (w 0x1f3c17e85150552 0x134637080a71756 0xbc40f78c1b1015 0x19cc3708171029e) (w 0x157e0838788829f 0xf1c385814f0f9e 0x121c199867308d6 0x217c41d88170916)) (q (w 0x135c053840109a2 0x21c426288711112 0x2802053c5150552 0x9d4661414f8ad6) (w 0xe141ec81e0898b 0x1b6433488d70b76 0x78636d86290c4e 0x3a412082ed0551))) (q (q (w 0x784442873d0d2a 0xac446b8103020e 0x1f3c05684bb05fa 0x223450d809f17da) (w 0xe5441d8889014a 0x21c40538211051a 0x223204fc03b0dc2 0x29405682fd03c2)) (q (w 0x12ec29681510f9e 0x15741208b4b0d2a 0x1b8441d88890422 0x296053803b10e2) (w 0x170419c8ce30af9 0xec42f887102a2 0x1b8436685f1013e 0x1b340528615014e)))))) (q (q (q (q (q (w 0xaa204fc0a70dc2 0x27c16782ed0636 0x27e0df88710076 0x2f5c6b28aef03c9) (w 0x1fe4052c69f0be6 0x25343c840a78b76 0x19c0368483108a 0x17341cf839b00d6)) (q (w 0x2224371891b10be 0x21c426b81bf1076 0x7845eb888c83c3 0x8cc6e38a3d0bd2) (w 0xbec17a87cf0076 0x20ec44482f105fa 0x21c404f82930d3e 0x78604f8293119a))) (q (q (w 0x79604f88cd0525 0x1b40b280810155 0x614048885f0242 0x1e44138818710f6) (w 0xc7414381350512 0xb52040c7f70dc6 0x14cc2968b4b08a6 0x2f9c2d381990102)) (q (w 0xa4c4388543051a 0x1c4401d86e30f9e 0xbf417d82f50de2 0x222444681e505e2) (w 0x260c11d82cf037e 0xa4c34f81e10d72 0x10c1594081813e 0x24614686d107aa)))) (q (q (q (w 0xd1423680670df9 0x122c243891d0046 0x8e34f86b90122 0x24651e85e9073d) (w 0x122c243834511c2 0x82a055c1db053a 0x2ac0c3c91d0da2 0x1c8439a803b0046)) (q (w 0xbf417d82f50de2 0x1ae411d883b1112 0x17e44f185c90d3e 0x21c40f089830102) (w 0xa4c466809f0526 0xbe43924023813e 0x1bcc384810d05e6 0x290c2c14007800e))) (q (q (w 0x19341cf867b03d2 0x83419881d30be2 0xc54541843b1866 0x190413d806d145e) (w 0x15c2040c5c7072a 0x1bf204fc5070a32 0x1bec24940ab85ea 0x842086c4770076)) (q (w 0x6662a1893f0622 0xf1c17781ef0989 0x37c35085f918fa 0x7863d786b90d76) (w 0x135c286850f1122 0x2fbc2b884010332 0x1904011883b1112 0xa3414f802501ba))))) (q (q (q (q (w 0x1b8422d41999462 0x24fc44285991122 0x28c406e86410046 0x1b8415241e58a86) (w 0x135c28781e08483 0x786012883b1112 0x176c0fb858b19b5 0x29dc2c08d97018a)) (q (w 0x19d435c85f10bf2 0x10434f82331ade 0x119c34684790ef6 0x206c1ac81e10926) (w 0x15c420082411122 0x15b434c8bef0332 0xa7c0e9802503ca 0x22241468a3101ba))) (q (q (w 0xec1ca86410046 0x43434c81e4818b 0x8c06284ff0076 0x8442b840c5872a) (w 0x1f3a086c6e1100e 0x221a0ccc7cd04c2 0x1d4a0f0c87f04c2 0x1a643f141e58882)) (q (w 0x2e3c15b424188ea 0x37fc2c342a58702 0x123c248868d01f6 0xbce07d89d0856f) (w 0x318218ac6e3189d 0x28240f243458dc6 0x19042b843d99a26 0x14ac1a2443b930a)))) (q (q (q (w 0x2b4c16387d4868b 0x23a41ca825b05fa 0x22d41a288b10be6 0x4ec01d803d0202) (w 0x228423a80ff1412 0x334c29588031862 0x33c1c18c3e807b 0xf433b86810926)) (q (w 0x11d4669852b1006 0x19dc08e8492807b 0x11d425b8c0d1796 0x1f540d689ee819f) (w 0x1f5208ec8e905fa 0x27a429882c7919e 0x22d4226811d0202 0x244433b803b18a2))) (q (q (w 0xf421d411d88ea 0x33e08e803d819e 0x3341d980510759 0x22bc598838107b2) (w 0x7d44888677019e 0x11d401e844d0692 0xe0c5c28bd2807b 0x3cc034832a80a3)) (q (w 0x1a41e540cd9a22 0x19dc0288d1101e6 0x11341a481f51222 0x52028c03d08ea) (w 0x33e1c184b71496 0xca45e9811f1405 0x30c423a80ff019a 0x3cc68880510b16)))))))) (q (q (q (q (q (q (w 0x33a066c03d00d2 0x19dc2478329022e 0x34440798069019a 0x336028803d08ea) (w 0xd4401e80690651 0x124c33b80ff0922 0xf60288475019a 0x14ac09d80d309a9)) (q (w 0x19e45e5803d0032 0x14406684930cee 0x44425b403d88ea 0xf428584ff0032) (w 0xecc667802e80a3 0xd44321402f891a 0x14bc2a9802f092a 0x15c40f28b2d096e))) (q (q (w 0x142c27f84750aaa 0x1df2066c051007a 0xbc24a8351022e 0x1164028803d1006) (w 0x154c4b584b7019a 0x33e23a837b0a5e 0x11d401788f307a1 0xe24034837b0aa6)) (q (w 0x14401e852f019e 0x1ae2017c0cd08b2 0x2f3c697869f0322 0x13fc285850f005e) (w 0xbe01e84d70a1a 0xf622c86e309f9 0x1466098c270949 0x33615786711579)))) (q (q (q (w 0x17e43f854300bd 0x21fc02f85c910f9 0x33c2e6885c819f 0x22f42b840cf90fe) (w 0xec4fc87cd167a 0x217402f893d1436 0x150c43880cf104a 0x326202fc6e110fe)) (q (w 0x31e453e40cf85b6 0x3fe0f88cea81a7 0xcda073c26101cd 0x1a7c273848b016a) (w 0x26945558336823b 0xabc3178006823f 0x4ee339846d0566 0x842066c1f10199))) (q (q (w 0x6461e483d30a4e 0xabe19c8b29043d 0xd2c30585d50afd 0x1d408b812a8567) (w 0x1734619888c866f 0xdee1f48602868b 0x25f209dc66f0275 0x19341ecc25904ba)) (q (w 0x1eba1f4c5c904ea 0x10ee06e80f90286 0x1ccc6ca81dd06f5 0x3e43e3437b8426) (w 0x221c1ba8a1688a7 0x1cb471e87430802 0x224402081d31c96 0x10ec3bd82a31462))))) (q (q (q (q (w 0x1e843d187af01ba 0xa3444484530f8e 0x19043d38699072a 0xfb44ac8b4a86eb) (w 0x17443ae83b70776 0x11dc18385b3110e 0xe543fb8d9706ea 0x221a1bac7a7069e)) (q (w 0x119c4df81f1093e 0x6fc2ab448d88ea 0x11dc24681010256 0xdd60158374891b) (w 0x12341ba8ae11165 0xd8c2d283950132 0xdfc3a380cb08ea 0x17542e883c90766))) (q (q (w 0xd3c3d383070776 0x22d21bac03b0c7e 0x26450b87b5019e 0x161c0e984d7072a) (w 0x169428c851707f2 0xeec2e883630baa 0x18fc183834f0766 0xdd437b86990076)) (q (w 0x33e34687a708ee 0x123664e85971cad 0x1efc0f880cd05a2 0x127e0ed8891116a) (w 0x1ed40f8848d0199 0x127c21d82d305b6 0xa3448e81db097e 0x28c423a80dd08ce)))) (q (q (q (w 0xa2c35f861501ba 0x1bdc01d80cf0196 0x16942e8836306ea 0xd3c34c83bb0766) (w 0x18fc18384770d1a 0xb6c4e640cd8f4e 0x1ef41bac4ef019f 0x374246c8c7113a)) (q (w 0x12ee1f68524893f 0x2962262c40f001d 0x226c3c984d184f6 0x3b42d28547112a) (w 0x110c222840f12e2 0x1a6426b83ed0dee 0x19b4212868d069e 0x1e9c23b863f019a))) (q (q (w 0x2124338862481db 0x225c16d896f0542 0x135644a889b0f62 0x76c33886251089) (w 0xa9e15382a103aa 0x151a27ec2751a75 0x111437b45158d66 0x9ec492878107ba)) (q (w 0x13f428a864f0c3a 0xb4c16c87af1196 0x109423382a705b6 0x15241ba87b50f76) (w 0x3972293c42509aa 0x13f4168854709ba 0x227c4b788cb054e 0x224446288b50f7e)))))) (q (w 0x17440208527117e 0xcb406e85a50baa 0x3444065875d0d7e 0x119c059834f01da) (w 0x334336842508ea 0x32e3d384770c7e 0xedc2bd89090989 0xed8d1a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2150150839503328792265445863473156),(2,544758000333995134207485255828),(3,2150148363623434661911389267869700),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,1013427578130604118),(21,139102516093015),(22,8117414157133615906949),(23,123709488275657),(26,544755279439118145865691381904),(29,52),(30,1085491219684466847),(31,16980386007),(34,126457260597391),(38,66527433515093),(39,67103094448298091678449812),(40,127558851682326),(41,74357498236005668173193351),(42,3911146639523953680413),(43,9335137994714801209506),(45,4868332962466785707419261637632135),(46,67102725648525156399825031),(47,1139534415145893972),(48,609136323133350497794323972231),(52,1335399),(55,2656412220204165152772),(57,8892375589155761168519),(60,57177960472612),(64,9076829475107804618769),(71,918838238302544004),(72,563007133328154632),(73,2474706541639984282934696663859250),(75,14610744602581732540482),(76,16107044936),(79,1080985420899664029),(80,5192923331761572853469155495108770),(82,2535581006945708896400835038691381),(83,309521583996830009007217852469),(85,32038969473761318856179718),(86,59),(89,67),(90,68727664648261),(91,936836143399403655),(92,9445872508950864896200),(95,3984965149812410785837),(98,557137699674391536141433643068),(100,8187781179),(101,9298190454576431833141),(102,1031441426817876169),(103,563000534513197076),(104,1139543211574468808),(105,309518259192499581506028060716),(106,1085494519158989007),(107,1466523),(108,116010960257179),(112,2535600815799799983388171768053832),(115,8322211925),(118,5132024103121147937434299216199816),(127,6912466966),(134,76473413541211552953630880),(141,1040449725516734599),(142,309518863323345474195628064788),(143,309518863138878033458532548628),(145,1085491219550281888),(147,77681674985272013136994439),(151,36874525164759746403885085),(157,17614380569790558223929912805856428036),(158,9298113844446847803421),(161,68723033743380),(163,9335011878529454563485),(166,9003074083390563582116),(167,9003051565391755378821),(168,1139536064412590180),(170,37783433377475084505653256),(171,139103590490275),(172,508960089106194461),(174,1139536064346128471),(176,470474342650882534234549002381),(177,66800826099900788803485832),(182,67405731857672160349945996),(185,563003285440053279),(186,66196547783641049131622548),(188,1153060606586691772),(189,557121078272726585324201902213),(192,7637807818416556556438),(195,309517050192870463236485709832),(197,549711270910478344306795102350),(200,77380550627775895078961308),(204,1139528367697281054),(212,66196547653035009932132484),(219,77380107905922524633079953),(220,1153045214564884637),(222,549710363109187388973622886534),(224,8449622212787215507604),(225,30226798351064124178899015),(226,139104395829405),(227,218259904036963),(228,224307217989731),(231,1884323),(232,2535563673063931951170668437274656),(235,860291443549528221),(236,34156065519226501907103788),(239,1648384541343924302),(240,9335088446873300566118),(242,1080987620258488521),(243,11544076420),(249,563012081533165641),(250,1013427027905683604),(251,4027015194),(252,66497450955877259135819916),(253,11678310534),(257,549493036447866899),(258,8043739796118229385349),(264,1153045214430617760),(266,633898146455071686178555314335),(267,1806001728584532012),(269,123709488152735),(271,3837377681477190885412),(272,1013431426489106595),(274,569519521350397852855865434266),(275,123709353918621),(276,1013422626704695429),(277,102266259734690),(279,4612194982366663966773),(281,8389042221),(283,68723033874452),(284,807168341448901064183173947460),(287,116561655931021),(288,8449599697538193727694),(289,4949474988141426546028659145416852),(291,1013427027905249413),(292,127008023134343),(293,1648379043114541134),(294,138554371768461),(295,1153060609405583580),(297,80273342496881),(298,8892371093253386739845),(299,4058562946884010631206),(301,68726724927517),(303,117658348355669),(304,16979255381),(305,4361188535500908777861061945720966),(306,74357793388417197140197542),(307,74357535124984168784773257),(308,8855513641600037798089),(309,549707643026093256057979797638),(311,62129319895113),(313,594258674693095143397573328949),(315,309517050119106019235382001736),(318,33853833920188962826453008),(319,53500944979185885357678734),(320,67103426737415239834550302),(321,72845455265533977341075596),(322,9445818437715709108369),(323,132503634845858),(325,604186074244249557507080036548),(328,1153045214363517088),(329,138552828133500),(332,131407076245678),(338,8855477605105967636676),(340,8301998720048258031644),(341,60480119693350),(343,37782769240634789804351524),(345,9003096601389707141321),(346,309518863655463439163103617068),(347,73753182891140445808132285),(350,4094124054),(351,14832083052),(352,563003285440184340),(353,633901773896676362166604251298),(354,633893310382781764101198798994),(355,126454441418854),(356,10133872671),(357,609140252142313809124835680402),(358,75565944255605904046964895),(362,9445746390018416697501),(366,67102393467518591576449166),(367,609136625549371947772553003141),(369,103915527094429),(371,1040449725718405255),(372,81922005311517),(373,5192903521998868706160415431975069),(375,1842008532686258180),(377,125908847075461),(379,483359),(383,1139513522008613011),(385,3099323249499784232966),(387,950370033166598281),(391,9335137996365948010660),(393,138003139313814),(394,132506252443856),(395,712723),(397,46733271146525),(399,80273342496835),(400,1010193228048634083570570797104),(401,119990499719667371293032501),(403,8191286701821508419719),(404,887298196832829572),(405,896305396087570564),(406,950348591616016516),(407,124804368744580),(410,9445818460256972906672),(411,968384431541878919),(413,3911101593081782640660),(414,1393944955634522005689506632837665717966192684),(415,20272998828069695564845049885426786370),(416,57177154953221),(417,97927603624288729399074820),(418,604187283170015074506712358929),(419,11953940565911115702276),(422,71334740861516989435453573),(427,67793163363561775000773786327532978220),(429,139103724937379),(430,1026932878649892996),(431,1026937276696404100),(432,1026937276964839556),(439,50583239565331),(441,103909553512477),(442,563003283292266516),(443,1139543211977121952),(444,53332488609865),(445,13429792697192867651637),(450,34155991781780456181366815),(452,122060220784775),(453,139104395993301),(455,2271904725501417417617634327117868),(456,1035941177416278150),(457,77380587606847829990662357),(459,9224385467181551575197),(460,609136020496080757307890385030),(465,121504424476732),(467,127008962273404),(469,68010121097625910757654649),(470,131951194325124),(471,77379554427031422361690272),(474,37782843009599435247730741),(478,563007133193936966),(479,123703179010133),(481,1139542655241158743),(482,57177826041861),(483,15053020595190753755202),(485,923326993851793540),(487,711649014467035261),(488,932334193106534532),(490,14647097636781151133702),(491,986377388634980484),(492,7449518127),(493,119860593524899),(495,68725651234869),(496,117658348396630),(498,1085494517279514710),(500,544997682687942703),(513,9335137995816192049314),(516,633901769136772302178475384885),(517,495443793135919174),(518,62128246087753),(522,1153060607123661005),(523,72846304058987637320040653),(524,77380144848943670346965168),(527,8449599695888791928980),(528,73753330465034202685972497),(529,131951999557744),(533,8892393620049025999012),(537,1010191111911868859714204352529),(541,7896165812190323589173),(543,7858875982535073431605),(552,37783064370525570580578357),(553,1031441426750709917),(557,633901773527669425848630968480),(559,72542965488657643831722130),(560,64379912066943372080160821),(569,138554573168781),(578,954848891298914397),(582,9298167905236105469972),(584,120960574849172),(587,1139537163924217958),(588,1130537661654278292),(591,9298167905238052175925),(595,123160269267102),(596,4095645602710534299716),(597,1013423726283423879),(600,122060220711062),(603,1013428127551529110),(605,9298167940976811319452),(606,1139533865389334624),(607,7181320242),(608,309518561313305554164122075180),(611,4462657532085520261415322724122737),(613,74357203016031898994720918),(614,9039863975001919627396),(616,508963939410378769),(617,9003056068993060733060),(618,326709292092625767549186039303778322251782),(623,2474733778134237272707189514387500),(624,131956831363177),(632,8855337954478413062225),(633,508966138500735047),(637,48362567474397203403218980),(640,1139528367697264668),(641,1080987620459790493),(648,8117526716334215757877),(650,563009883315241021),(654,1139542661952815261),(655,8389509151),(657,1135030266232471708),(660,4501473981677993271364),(669,123160269340830),(671,1071984270166769830),(674,1787976885251268612),(681,134705074331846),(682,1966243),(684,8560329704324594188454),(687,3355697159),(691,76473634987712128990503090),(692,1040449725516660871),(695,454910296507981844),(696,131956026753228),(697,68725986533393),(705,1062977070777794724),(708,2150098843603531992132915086540804),(710,980482667179540401473033093178),(711,8523427196880339017832),(712,9445746393866707402911),(713,9445746396066267529375),(714,9335178530960543686844),(718,71335183677961896652873934),(720,68725181653069),(724,9335047913376740253780),(725,41875225674209645930340890209701494924),(727,68010305569533958764396669),(728,508963387641036817),(729,925799),(732,6912925769),(734,8412201745202163761205),(748,563017030140862524),(751,121503618965577),(756,8389255239),(757,68725315878991),(758,32038969428721474224758790),(759,132506252435657),(762,9335178527112722612397),(765,53332153114644),(766,522459663977790119690865098897),(768,1135023664799875122),(769,13429734148748914294828),(770,13429788193594314162220),(771,13429788191944442740780),(775,120960574365829),(777,72845898136035275568423069),(780,391859351096565788),(781,1135039063399170220),(782,68725987041360),(785,3173222820734786846741),(791,468430992672440327),(792,13503521126143398363182),(793,9076883578784258318534),(794,436891499951816733),(795,8389124143),(796,139104663568484),(797,1098995421160743045),(798,131957436039342),(799,125908377215139),(802,1080922741421121609),(803,1026930677142986857),(804,170161456337592939680122175484356727316486),(805,262463237744544752036466581508),(814,77380144848956866030076110),(834,8855477608954727776388),(840,1010196854899879905402200621122),(841,139102583947384),(855,3911178173518847582237),(859,37782842847449505079640068),(862,9445746396066402181280),(863,120960574849181),(864,3210111786588733227012),(865,9335097462319832662148),(866,37782842811411361070989316),(867,118211393142943),(870,1153060608667254972),(872,37782842955540295122739221),(874,1098998719897116820),(878,70126220946838673094656133),(883,1751936540138848260),(884,67102393472023290916814995),(885,1769950938648330244),(886,1787965337157812228),(887,414377898519330836),(888,1751958533056086060),(889,1823994134176776196),(890,72846340956972236735291524),(891,981900731069595794),(892,57181517570055),(894,32038969451243320719327238),(895,3099179116718851145732),(896,3252501),(897,68725584338970),(899,3252503),(903,3318043),(907,3318049),(908,3350817),(909,16912310364),(910,1769972931565568044),(911,2150183033198864486649485104529412),(912,1783483730447679532),(913,14499618272979467206722),(914,1819512527466643500),(915,1842030525603495980),(916,486445941138825221),(917,981897982156275784),(918,1139542661952872654),(919,37480611392548597035008028),(920,3350845),(921,68723436593188),(923,3252549),(924,1153045214095057055),(925,3318085),(928,8892366597351481647305),(930,1134987380178100348),(931,959380530956247174),(932,14942340130748496445506),(933,14610298737421724516418),(934,14647120165776485146642),(935,69822882403525879189782660),(938,5704687621),(939,62129387135014),(940,80273342496875),(944,1026900988382969956),(945,900800198816596040),(946,954843394345042004),(947,1134987379439861884),(953,56825417187140972093120592),(954,8892375591354986168456),(957,963850593599782998),(958,1035908187637710950),(959,1008886589873487968),(961,81920394698802),(962,657604719426961424),(963,8080520668436440973452),(964,3355697174),(965,62127306473489),(971,110510717608056),(976,1031445275242807497),(977,1098995421161267333),(978,9445588753034396295325),(979,125908377215123),(980,68917036291764584796520456),(988,73752592523262044281217174),(992,77380550627781392973037775),(993,5756041750219114651709),(994,563003285574426692),(995,1031441426750709908),(996,711649014467035166),(1004,609136020496080754006671147156),(1008,9445872508951535780027),(1010,5839142919),(1011,117111747322013),(1012,720662262109577349),(1013,8892267504960976068744),(1014,8301958157414907936913),(1016,1130524467044843668),(1018,7584145509),(1021,963850594338021462),(1022,307042076661112988414421516332),(1023,118211393167519),(1024,626471413245770012429454573768),(1026,74357498236005668643004591),(1028,1002763471676183598563062243394),(1030,68725987049551),(1031,37783027508572517164458028),(1032,56631627382820),(1034,9039850436711890976915),(1035,32039928803546089866297350),(1036,999917328065093779),(1038,968387732828618887),(1039,1130533264211607716),(1040,123709353992325),(1041,558512881428783188),(1043,139104395952301),(1050,486445941139210293),(1052,468429891147628597),(1054,1085494518890438791),(1056,125357748330601),(1057,3099179117818564100100),(1058,2150098844208105591415719610859524),(1059,7268634220319900180553),(1060,262463237818372264577114210310),(1061,1024047),(1062,623994622598536329341751165000),(1063,119860593524856),(1065,68727664812109),(1067,80273342496888),(1068,253974),(1069,77380144857964065217847501),(1076,37480611392548597236351004),(1085,132506252460233),(1093,1139543212245614749),(1106,1139543212245614780),(1111,8892371098751414640836),(1118,1153045213558153375),(1120,76473450277056119081025696),(1124,1013431426489106552),(1126,1024062),(1127,1024031),(1128,5839167510),(1129,1108005919286091926),(1130,4612194980716322824245),(1132,108313439240333),(1133,56630687899670),(1134,139103590449315),(1135,544759509646406076895413289100),(1136,2150148369366570327995353840058398),(1138,1035945022283628572),(1139,53331213131793),(1140,4161183766),(1141,5192923329041194570895913798467746),(1143,954846142989500446),(1144,1040449725517078678),(1146,1139534415615606868),(1149,105014904504479),(1150,9335043403724027068446),(1151,2271904730338006202848682145497134),(1152,10805313566),(1153,990895282651799685),(1154,76473561187226685007274180),(1155,1040457422434017446),(1156,9335097462319832735945),(1157,1108009217821393055),(1158,7382687766),(1159,7933005284632488460420),(1161,999917328266420359),(1162,10804772892),(1163,7010478906672380297358),(1165,9445818456959310438560),(1166,3557064724),(1167,9445872508951536042172),(1168,139104663568468),(1170,262470492037476332793191841836),(1171,135254360244371),(1172,936859236700815505),(1174,9335151512112028041378),(1176,1139527817807241364),(1177,1044947826982305928),(1178,1153060607593439420),(1180,9076766473647195152519),(1182,116559037857876),(1184,1153060607592603709),(1186,995412629462950021),(1187,745534),(1188,9335137985916090704029),(1191,64078972100322948356833412),(1192,9445746390018014355616),(1193,712735),(1194,118207634505758),(1195,83021986971678),(1197,68725986730013),(1198,959379434061930644),(1200,8523395679379462021252),(1201,37222724788103240020365959704943403144),(1202,554661822473859659052858130574),(1203,936835043887792261),(1204,414377898989232148),(1205,1040455223410835663),(1207,29140078272532),(1209,4026966052),(1210,33854018585804027250196524),(1212,1139531116677685405),(1214,4161183782),(1215,468429890140897318),(1216,648584323549175837),(1217,8389492828),(1219,1139543212245262498),(1220,436895898602479645),(1222,454917443333685301),(1223,1153025970023956541),(1225,633901471333153050184327495884),(1226,7583948862),(1230,508960089106333704),(1231,47834058006550),(1232,4169432588350818664516),(1233,57181517258799),(1234,563009333223923732),(1236,66527634972710),(1237,563003285440069692),(1239,900799097895395409),(1240,626471413245720451389116907677),(1241,25995041347459373848502278),(1242,67103537435885281555505302),(1243,436895898602283028),(1245,9445872513900546457788),(1247,3557081110),(1248,1098995421160382485),(1250,131951999451199),(1251,66497856775239681491239059),(1252,62871190005867435479146638),(1253,9445818456958840709280),(1254,563000534983155732),(1261,139102516822173),(1265,68727060865116),(1267,563017031214735452),(1269,563017031214342189),(1272,53332488216605),(1274,1098996520874180756),(1275,544996034964373574),(1276,5838905375),(1277,562997787881807901),(1278,9445818464106941358256),(1282,66497856833787026402869393),(1283,720657307595481097),(1285,9335137994714465665188),(1287,11953940565911451246596),(1288,7584145478),(1289,481942341511979081),(1292,8302034745000006516893),(1293,9445872500153832251552),(1294,1085494517682479270),(1295,1024110),(1296,9445818456959444705440),(1298,9445818456958974943392),(1300,9445746396066401747101),(1301,1108009218089869462),(1302,69219231389185426411004063),(1304,4026966036),(1305,8389361724),(1309,126457259958377),(1310,8389271631),(1311,9445872513900143747260),(1312,802216581217963555740656402436),(1314,7268526128980571004936),(1316,1153054010859290829),(1318,8892371100950437871782),(1319,8191340761509711290518),(1320,131956697145449),(1321,1153045214564819104),(1322,905311496569012357),(1323,4564091872093458728512109260570781),(1328,1031448024424554697),(1330,126459139006569),(1331,32038969451238373051219972),(1333,1080980468465827889),(1335,1080973871395962929),(1336,138549069316159),(1337,139100905914530),(1342,8389509182),(1343,131954818097257),(1346,9298185943824139460677),(1347,55529364168754),(1349,563012082606768181),(1350,4612172464368527310884),(1351,4169432588350818648072),(1352,262474420603587145679784525828),(1353,102266460979345),(1354,116558836432959),(1355,6778429460),(1356,123314603042287727034376258),(1358,9003096605238333579460),(1359,18777495598732707600222072009180463110),(1360,123314344747336099095494722),(1361,7932901679850289528979),(1362,68726054076475),(1363,8302021238599640678559),(1366,15301746793),(1367,53332421550148),(1369,594282856124500891624589729940),(1371,53332421115933),(1373,8302025738897511932049),(1375,901151),(1376,7674777890300112208007),(1377,8560329696078257004680),(1378,68010194853064910488985750),(1379,1004420928095117432),(1380,5838880775),(1381,6778486837),(1385,7932996253789706584092),(1387,88521222373392),(1391,508967237542551600),(1393,6913040437),(1398,7933018794881413316728),(1400,1098998719897100436),(1402,307042983687519092713074475052),(1403,1040453574143418569),(1404,13429734148748914237484),(1410,3837377684772437008389),(1411,563012083211083824),(1416,1139531666433941652),(1418,107),(1419,6862963503626974257287),(1420,1071983720276877513),(1422,558503534237745205),(1424,67076719501344),(1425,563003285574426697),(1427,108312969494662),(1429,604183655986723406334272274580),(1430,8043748802220925706402),(1431,1135030266232430748),(1432,1040449725718405270),(1433,454892702778163205),(1434,9113547359708362563741),(1435,1013429776953188487),(1436,1022374296796299300),(1437,8892371093253319286929),(1439,626471413061253001856599474333),(1440,77380587633871626173907101),(1441,2271899778577775274351287710793772),(1442,262463237855265752723526688774),(1444,68725651497020),(1445,981902380337037398),(1447,1139532215585316984),(1448,68723033915437),(1450,14905473675745324285998),(1452,9445818437715709124753),(1454,6912622614),(1456,8892371093253386739848),(1457,1085487370991116408),(1458,5192923329947888899567644306800796),(1463,4612194982366664065072),(1464,74357129229031411410845828),(1470,70126110207819738898301060),(1472,1044949476249747589),(1473,70126110207823587592184006),(1475,8523395679379461947524),(1476,66498484090639526938181777),(1478,53331616145440),(1481,8855446084306689687696),(1485,4462640200925449885942090529144952),(1488,9334710100518767632471),(1489,981899631557910648),(1490,981886983952621719),(1491,62128917282889),(1492,9445746393866841956512),(1493,9445746389468392456351),(1494,139102583545977),(1495,9445872513900143747292),(1497,1044961020786016365),(1498,9076838540037124833342),(1500,62128917127200),(1502,4169450606599229276177),(1504,609136020496080754009288392838),(1507,4094124070),(1511,1135026966690889852),(1512,9003096605238333579428),(1513,1108003720128938134),(1514,3984965150914137202761),(1515,8188207183),(1518,1098999269787607236),(1522,563017029805056029),(1523,68725181423645),(1527,1031448024021835924),(1528,990909029500035205),(1529,68726054076466),(1530,1098999269653364869),(1532,9335178530960543547549),(1533,67076786634805),(1534,1035947774888738918),(1537,14026547292),(1538,9076883578784056991945),(1543,8781695141208057897161),(1544,9076870067984168173734),(1548,9335151509363181977757),(1550,56631627382837),(1551,8560329692229227577479),(1554,127008023060627),(1559,1139534415078768788),(1562,1108003719927685270),(1563,905310946343420049),(1564,1098995421161300116),(1565,20771479621279251839931340023090495532),(1566,1108007568553951367),(1568,999917328669073543),(1569,1085491220020068512),(1570,1008928926910234782),(1571,74357461301979076927676551),(1572,6912647199),(1574,8486484173537817460935),(1575,140752589652176),(1576,1139528917520589001),(1577,139102651064477),(1578,6912647190),(1579,141297311711368),(1580,10133946418),(1582,86321663098964),(1583,47834259169287),(1586,8302025738900263403679),(1587,87970997764105),(1588,140752589668560),(1590,72845344589573134576918664),(1591,563012082606710813),(1592,1085491219550249117),(1594,116558702747783),(1595,589329584920792348176835461254),(1596,32039854985043497655459884),(1597,68725986992160),(1599,1139543212715376797),(1600,15089819494550180372486),(1603,309519165997544756919495245870),(1606,53331682910225),(1608,604184865318429932429323190405),(1610,563000534513369133),(1612,563000534983155748),(1613,508962288800735305),(1614,5838782483),(1617,508963937866719277),(1619,8560329705974398500998),(1623,711654512695975969),(1627,14831853648),(1628,62128916766737),(1630,56630956449865),(1631,589329584920792349826102902918),(1632,7748474768760792842387),(1633,468414496642482183),(1638,10256777048638680711186),(1640,10805813278),(1641,1040455223679312073),(1645,32040297805993102333558828),(1646,140752589652175),(1648,86321663099000),(1650,9298059812248247607377),(1651,2150158272886700134584118252052486),(1654,1008926177124515936),(1659,6912647215),(1660,55528894382100),(1662,2150173130585465956269840052797468),(1665,47834259382345),(1666,47834259333127),(1668,4612194982366663966756),(1669,1008892638194090080),(1670,1067476821644779680),(1672,120960574890117),(1675,1022421581635739802),(1677,5192920848324896149781944296800412),(1678,626464157218677831915835392145),(1679,69823915677937124003561619),(1682,9999654948),(1683,1139543212379906212),(1685,279807395833728110513388732462),(1686,6912720949),(1689,436899746758762513),(1690,8389533799),(1694,59380540940341),(1699,1026932878649893001),(1704,14647264289761727758386),(1705,3394583752918373408805),(1706,6107619398),(1707,468429893160902701),(1709,56631627259952),(1711,14832771169),(1712,1062977070777933987),(1713,463926292661215285),(1718,1085493418036633764),(1719,8389492796),(1722,12818636853),(1726,4442283510990026350577335271522436),(1727,9482617333776198566028),(1730,8188125263),(1733,87421308928120),(1734,1013432525396369528),(1736,1013431426018943096),(1738,68726724976693),(1739,434223),(1741,119989097659022580941733892),(1745,12684795957),(1748,716158662347989127),(1750,1040453574143418518),(1752,67074370428967),(1755,8265145769249046364316),(1763,2535563671855448907461402672087084),(1764,277331515939669825596911108140),(1767,62871780364728738858016904),(1769,1076480171736399992),(1771,86869472370741),(1772,37480611392548597034950684),(1773,37480611401557445557133340),(1775,454910297112125460),(1776,3837359658831538847752),(1778,8412417914134711410709),(1779,963883583378350223),(1781,468427692459982865),(1782,53332488560657),(1783,77380144799410668361212024),(1788,1153060607929000143),(1793,127558851682366),(1795,954878033323925636),(1802,1153060608063275196),(1806,508966138299195412),(1809,8302039248044441657397),(1812,5192923329947298450621701312217233),(1813,9445818437715709255840),(1816,11953940570859454898180),(1818,66498779238544706290983045),(1819,67103020796430335752716433),(1823,512564606734553706001419346056),(1824,9113790571682171748500),(1825,1139532216055480440),(1826,9335183021915317543032),(1829,14905446626656480772125),(1830,1026935627428962436),(1831,32989308690452),(1832,66498779238544706425299091),(1833,1031444175731146949),(1834,887266307975118901),(1835,262469584605138265084973432836),(1837,6107619350),(1839,454892702778236933),(1840,3911101593081446965266),(1841,1819512527802187820),(1842,477429393686700069),(1845,77380144857966263838302384),(1850,1026886689765105714),(1852,168797668373308219157782227323025587585030),(1854,454903698095996936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cb41f782b70b29 0x11dc34586990dee 0x22342688790854f 0x1f7215bc02b092e) (w 0x13443cd44c59892 0xadc268c8c31166 0x1744153844508ea 0x32c07685a50baa)) (q (w 0x3342128307069e 0xec3d384770c7e 0x119415b8b2e8197 0x193a066c42507da) (w 0x1e0421e827b0a2a 0x3b64e683750f76 0x1e743df843d1a65 0x227a076c0ed118a))) (q (q (w 0x1cb407682a789aa 0x135c06683b306fe 0x2b042b840cd8082 0xd3c530850b166e) (w 0x1e9c1d680750f42 0x3b634c80cb0f46 0x152a15bc4451581 0x1640b14375831a)) (q (w 0xa9c1ba8c030766 0x2cc06682b70e5a 0x1d402084d701ba 0x3362e88c1e80b3) (w 0xecc39684c30975 0x45c1c1881d0962 0x138402c416380ea 0x3343e3803b02c6)))) (q (q (q (w 0x1e9c1d680ed00ea 0x114c3d086990f46 0x127a02cc34f0196 0x1f1c01d840f0e5a) (w 0x1e8402c845301da 0x1cb424641638196 0xa9c22284d0854f 0x10940b183b70b4a)) (q (w 0x3343e380dd0076 0xeb4076805900ea 0x1e8434c87a30f4e 0x58e1a780cb08a6) (w 0x58c1d9837f054d 0xeb403a80ed00b2 0x114c1a7803b0f4e 0x1f1c06e86990f46))) (q (q (w 0xcaa02cc0cb0f42 0x58e1dd83b100ea 0x32ba153c2e9118d 0x8962a8818d044a) (w 0x89442680cf0f61 0x130c26485050706 0x1d400a80cd076e 0x114c23f83950ada)) (q (w 0x109426b87c701ba 0x117422c87a107da 0x1e8c2ea81630886 0x16431f87a70d32) (w 0x33e1a780cb0076 0xf5c19786c30a49 0x58c1f68459019e 0x1e843d180590baa))))) (q (q (q (q (w 0x18fc3d380cb08a6 0x1bda02cc34f0d32 0x2842065c47908ee 0x11c17740cf86c6) (w 0x1bc431b8946808f 0x180c1bc87691686 0x14645c442258d66 0xbb40da8e34856f)) (q (w 0x8ec11241b58a36 0x139c4c188530576 0x89634f88cd0bb2 0xaee4928dc71691) (w 0xba6199842f0735 0x2cb21a7c0e912d1 0x39a1bac3a907fe 0x124474437f93f6))) (q (q (w 0xfcc2d5404992fa 0x35fa1ffc523047e 0x8ec05f44538072 0x11966a9821e817f) (w 0x1cfc334833f0471 0x2bd43918bd50aea 0xf543b5423989ca 0xe6c2ba83690c0a)) (q (w 0x8e429484270cd2 0x1734661423989ca 0x11fc130802288ef 0xddc1c98570891b) (w 0x286c286805919ba 0x223a1c9c6e1037e 0x17c130c261091a 0x17a1c9c393091b)))) (q (q (q (w 0xfc13083930d2e 0x36c17281448727 0x127e3708df8828b 0x127c246c03f0919) (w 0xdde1bb8692893f 0x228a25dc52b109d 0x1232261c8671426 0x1aa4086438b8716)) (q (w 0x6fc37086970d96 0x98447a838b00be 0x35f202fc49f007e 0x32c5498c2f01e6) (w 0x1054231808f0ae2 0x123422d856305e6 0x17c17282ed14e6 0xfc0df826111ea))) (q (q (w 0x1b8424f838b0aaa 0x68c02d405f8726 0x1f603e815c80b7 0x23e17d8db112f9) (w 0x118a086cb2301cd 0x202130c3d3079a 0x102a040c4210cee 0x20e2172ca3d0c56)) (q (w 0x270435c438b855e 0xe6c00f80468727 0x139c4d240478742 0xf360998aa28737) (w 0xc740c285310dc9 0x398a205c133033e 0x1efa210c2fb0466 0x5ba09ec485027a)))))) (q (q (q (q (q (w 0x233c3e643ff87fe 0x121626b8be488b7 0x1482246c5c5087d 0x38da1e9c3c907a6) (w 0xd8440e449f8346 0xfd41f783b28993 0x1346467879e87df 0x13563a783e50759)) (q (w 0x2cc0b9880d11c1 0x13c64d784f089c3 0x13f6088811710ad 0x132626584a70991) (w 0x12b42538b930765 0x14563e280e6895b 0x1d843b285c30099 0x126c1df825e8a43))) (q (q (w 0x1ec40c7879284bf 0x1320c7ccaf0fa2 0x144c52445238b92 0xe4e1c98a308a4b) (w 0x282293c60d0cc5 0x141400a40a18dbe 0x309426a452d8a2e 0x127454f44d58936)) (q (w 0x1cd44df8429141e 0x395c37386b707d2 0xa3456481db03ba 0x1526169846f08e2) (w 0x9c0aa88090739 0x1e437f872500d6 0xc0c1698549123a 0x2cc335847108de)))) (q (q (q (w 0xa345a88ac90b9a 0x19d4350874882ab 0x34240e483650862 0x9c0f8839d0742) (w 0x1bb2218c06b0682 0x1c943938431062e 0x247403c87330e42 0xa345a88ac90b9a)) (q (w 0x1c840e38bf28863 0xcea2a4c1dd051a 0x17c46b78d95053a 0x2cc1b5889517a2) (w 0x77444981d3112e 0x7fc055897c8677 0x1b9c2a8c7351482 0x1a6419d84a3020a))) (q (q (w 0x2cc0ed81dd1126 0x2b242e68873112e 0xd042a244a3851a 0x155e05981f116ba) (w 0xcf44c18d5509f1 0x1c9c3af804d077a 0xd940ef44f9912e 0x1de42ab84f90d3e)) (q (w 0x1ccc2f687270e42 0x225c059891d00f2 0x2d4456485cd0c82 0xcec2a844f9851a) (w 0x224c23886990dce 0x13e40ed81dd0946 0x2cc02688731592 0xcee2e6828d112e))))) (q (q (q (q (w 0x15bc24084651071 0x170c204c4090672 0x14dc29a8cec88cb 0x390c72286ca8947) (w 0x96012884289f3 0x205a2a8c81f0d9d 0x16a22abc6230092 0x174c65345758a36)) (q (w 0x15f623287628af7 0x12d418982cf1375 0x26fc2f8810112e6 0x15ec5fe81f11a7a) (w 0xcbc1d684650e56 0xcb41958ba10ef6 0x7741e583d707a2 0xa343c144658ec2))) (q (q (w 0x1d9434b84950af7 0x1d84194832d08ca 0x15fe22e892888cb 0x73a2cbc6951209) (w 0x166619483ad07ca 0x194421545a78936 0x29342cd89511c0e 0x73c37181bf0d36)) (q (w 0x734593832f075a 0x173c0e7459b8652 0xca41d6859b0b53 0x142c18a83ac8b37) (w 0x166c726835f06ba 0x240462143158b4e 0xfac1f988cf0a86 0x1dec1a4815d0ece)))) (q (q (q (w 0x5761aa83ad062a 0x35843288cbf039d 0xd7419481cd065e 0x16a41d6815d08b2) (w 0xca41d6845906ba 0x16a41d6434982ba 0x156411043eb8652 0x6fc2b1856112a2)) (q (w 0xca40e683eb039e 0x8861a483ad0dc6 0x215c2e186af0075 0x1d841ae8c710036) (w 0x1dec3ac83ad0442 0x204a0aec15d062a 0x1dec0ae8765077e 0xd7a0aec329062a))) (q (q (w 0x148442b42218b32 0x20e401d42218442 0xcc436f8179059e 0x1d9c0b787c282f3) (w 0x3743c281790376 0x2a1c67c8deb059e 0xd7432383f307ee 0xf9414688570ec6)) (q (w 0xcc41d681cf0076 0x1d840ae877f0652 0x37ac15b878482f3 0x3174167876306ba) (w 0xb6c00d81b108fe 0x170c0ae877f1072 0x1d9c01d83310ec2 0x8840bc88570056))))))) (q (q (q (q (q (q (w 0x9dc2f582b48377 0x17fc33781bb072a 0x20e441a85790476 0x170c0ee802b0ece) (w 0x94c034803b10ae 0x1d8419483310eb2 0x1d8a0bcc1790442 0x5e4194863f0b9a)) (q (w 0xf920ddc3291026 0x173440187ef0a2a 0x6ec3b288570b6e 0x5743bf83290662) (w 0xe9c0e741bb875a 0x9de19481790443 0x6c42c7823f07fd 0xb6c06e801b039e))) (q (q (w 0xec4d5848b059e 0x1d9413b86ad09ce 0x6ec0ae877f0662 0x9de194817910ae) (w 0xf1c04980c7008d 0x13ac26d833f0536 0x14a42f889831ade 0x73c01d842b0d3e)) (q (w 0x94c1d6856d00d2 0x2c9c198831f0eb2 0x1dfc13b863f0ec6 0x6ec194817902ba) (w 0x136c425892480d3 0x17c44c18d9509d6 0x10ac34f82370a52 0xeb403481cf0076)))) (q (q (q (w 0x2c9c198831f0eb2 0x9dc31f87630376 0x5743bf81790652 0x1a60bc83290442) (w 0x215c5d68d2513e9 0x23743b0803b03ba 0x1d9c3f9869700d2 0x215c1f2857c818f)) (q (w 0x23743b0803b039e 0x39c1d686df00d2 0x1194063c767018e 0x5763b383ad0dbe) (w 0x1b7c4968d5f0a4d 0xcbc2c3823d018e 0xeb4304869500d2 0x86414c82190ece))) (q (q (w 0x18242c38a9d03ce 0x1a419783ad0d2a 0x57406383d10ece 0x57402f877e82bb) (w 0xf2c1eb884f0ece 0x208a063c0c707a2 0x6437b415d81ce 0x6ee22c81e482f3)) (q (w 0x31020f2c29705fd 0x125c0f042218a6e 0x8f629884a283c3 0x1fa202bc15700ad) (w 0x3f41024157835e 0x8161ad840281fb 0x2aea13bc3c9082d 0x115c3f541ab8356))))) (q (q (q (q (w 0xa6e34a8800852f 0x372217fc5550d09 0x178c47f43158bc2 0xcfe2f08b428653) (w 0x5821a4c19d098d 0xf6c140416183ae 0xd6e0d785fc8503 0xdd2175c19f05d5)) (q (w 0xdc4172435f874a 0xdc60ed8e5685cb 0x83a1bac5b5101d 0x2cc00343a58b96) (w 0xe9e2d780c6800f 0xea15ac3c10569 0x118421f427384e6 0x76619281d8878f))) (q (q (w 0x14ea192c1190815 0x190404043e5895a 0x31e063803a8103 0x89411e43eb879e) (w 0x1d641f581710502 0xf5c1e58253063e 0x1d943b180c707a2 0x15b41d685d50503)) (q (w 0x86c1128cec87d7 0x31c129831f0eb2 0xf441eb83cb0656 0x6c07c849487ff) (w 0x31c196806912b6 0x1dfc10d83ce8807 0x1a6419580c70806 0xea1e7c03b07d6)))) (q (q (q (w 0xffc3b286990806 0xf2c195821b19da 0x1f242b683d107ae 0x1ad411d831487d7) (w 0x33b427385d910a6 0x2334056825d007a 0xf2c1d68253143e 0x31c34f83d107ae)) (q (w 0xec60dd83b084bb 0x1643b2856d04b9 0x9763e483eb0ec6 0xa021f5c8fb05d5) (w 0x134c1ca856d0d32 0xa061978069079e 0x139c3c281930a95 0x1a41d88ced0afe))) (q (q (w 0xf2c19580c7075a 0x9741e783d107ae 0x1d8a12ec6990eca 0xcbc269825d0502) (w 0xe7a12ec3cf00d2 0xde40ef43b18872 0x6c3bc82270efe 0x2b8c16d86b30e4e)) (q (w 0x1e424683c70e66 0x1d640ee869f0466 0xa34063806904a6 0xa042d484d28797) (w 0xeb41e587610d32 0xa063bd832f00d2 0x1a6c60281151889 0x1df42488af711e2)))))) (q (q (q (q (q (w 0x1d8467c8ae301ba 0xa043b18059005e 0x11d41978069075a 0x1d8a140c77b051a) (w 0x170c2e6876100b2 0x31a140c2810797 0x16e43be43cf887e 0x1a434c84d30b9e)) (q (w 0xeb402c8763065e 0xf2c21f43d18502 0x6c16d83d10ec2 0xffe0638069044e) (w 0x100e1e88ae30ec1 0xf6e0e68a1d07b5 0x174c1ed8c0302c5 0x1afc4ae84d70a0e))) (q (q (w 0x58e07c8069075a 0x2a342ff83790651 0x340c337857687b7 0xad41ed89750d66) (w 0x58c3b1884b143e 0xb6400d84030efa 0x1dfc1e7873305b6 0x94c3ac831f07fe)) (q (w 0x77414083cb018e 0x6e01d83d10ec2 0x1b1439085450ef5 0x365c07580e304ba) (w 0x160c08e81cb03a6 0x260c16c82d30be2 0xc7c2d285cd1466 0xec03482530eb2)))) (q (q (q (w 0x6c3b284e70ec2 0x2ecc4c14163818e 0x9740e581cf0b9e 0x139c0b1804d0ef6) (w 0x1d940638069075a 0xeba0b1c7610036 0x160c63b860b0ca2 0x173c06a81bf0dc6)) (q (w 0x72c0e681cf120e 0x1dfc1df877b04ba 0x1a41d6876102c6 0x58e00d8765065e) (w 0x1d8c0e5c3390715 0xeb406381cf115e 0x7742e1876500d2 0x15b4290877b0076))) (q (q (w 0x1df2034c01b02c6 0x12c434d810101fe 0x86c3e483a716e2 0x1dec01d80690656) (w 0x6c0b1856d0a42 0x3fe021800680d3 0x61c36886c512fa 0x38c5468c990476)) (q (w 0x1dfc27386ef01d6 0x170c0ee852100d2 0x31c3ac81630ada 0x215c01d801b0eca) (w 0x13cc13c86068037 0x2a12034c4070c9a 0x2d02063c3310b0e 0xb72075c6a905da))))) (q (q (q (q (w 0x9ec73e41638136 0x14bc25d41cd80da 0x21c429887cc839f 0xde01b81e68477) (w 0xd7433a856d038d 0x1c841fb803908ce 0xb3c169816f000a 0x28cc2718c8684a7)) (q (w 0x217212dc2db04b6 0x7a44be425d8056 0xa062f983c684f3 0x104c0298b810035) (w 0x2c642e8856b04d2 0x2fc2029c3810d36 0x6c40b44269928a 0x43c00d42dd859e))) (q (q (w 0x170c14041138226 0x4e609c8cc0863f 0xcae28c83550921 0x27d2197cbc117a5) (w 0x183c266435d86b2 0x129c62284930922 0xb2616487d08717 0x1fa1d7c537093d)) (q (w 0x6221e5c63b093e 0x93a1e7c4b1008a 0x11d461e83890a5a 0xf4620e8e6a8713) (w 0x18244c383890a7a 0xd2c2ea87748713 0x14e612805287b7 0x6a197c475065d)))) (q (q (q (w 0x6240998135162e 0x1ac43043f7830a 0x2ac02c86f30416 0x34b464e88930842) (w 0xec0f88ae30df2 0x225c41f804d10e6 0x126c44e84bd113e 0x19d21ffc89d0b6e)) (q (w 0x1c9c12d81c902aa 0xcec44d840d015a 0x8cc1ff8897107e 0x227c34f808f051a) (w 0x15b424d889d097a 0xec439805910c2 0x2fec0568cda84b7 0x11a401d8233011e))) (q (q (w 0x1a7c44b856d04b6 0x126c25e889f07fe 0x1ca4360425b913a 0x170c6b782db152e) (w 0x12f444f825b1126 0x77a19dc89d0936 0x1c9c3bc869f0be6 0x371c564833a8807)) (q (w 0x224c44b84030d6a 0x23c146823304b6 0x227c1ff883f0d3e 0xcee24d889d097a) (w 0x170c59981e31609 0x17a433784a50a8a 0x225c390833b0bd6 0xa34119825b1126)))))))) (q (q (q (q (q (q (q (w 0x227c41f869f011e 0x2b424d889d097a 0x9644bf41e38076 0x247212cc275160e) (w 0x10c2013c029004e 0xb4c1b8402982aa 0x393a12dc91d1462 0x78c441433b85a6)) (q (w 0xffe2b5859683c7 0x9f2201c40f0831 0x25fc032c20b00ca 0xb442f680df14ce) (w 0x77467c807905ae 0x102e1468e5f1596 0x1c0ed83411239 0x3a427486ee800f))) (q (q (w 0x164455440f83ba 0xa6a20bc86f0827 0x1824475891f00ae 0x6a14dc9870b9e) (w 0x3e00780150032 0x6a00ac4470f81 0x3600b800d0026 0x4e45a8c490fbd)) (q (w 0x3a00bc9cb001d 0x272c2ae844709fe 0x3a00cc1bf18d2 0x6b42c88593144a) (w 0x289435e8016835b 0x164c299800e802f 0x28a4292800e8833 0x3a215c1bf144a)))) (q (q (q (w 0x2ea4148856307f2 0x106420e85408863 0x48c2b082911326 0x10fe32288668523) (w 0x11e0718483008d 0x3a223c2f10c45 0x7c48e4461813a 0x7e0138a8f0042)) (q (w 0x861468c95023d 0x247208fc46d17f5 0x6bc5c4446583aa 0x128e1ea8844891b) (w 0x10a40338369073d 0xb4c35185d886d3 0x1c840e48aa48853 0x28c42518c810902))) (q (q (w 0x71c08f86ec8947 0x128c16986b10e42 0x9d417c8256823f 0x7ae14681eb07b2) (w 0xdbc37683df0e41 0x120c68442578166 0x95c08f8a9703ba 0x1d54059855f03d6)) (q (w 0x47e14685c916a2 0x1e7a0f5c51d0d9d 0x1744484427597ce 0x19c10542f98ad6) (w 0xa54236867487b3 0xa3403c85ec852b 0x7c4081800680f3 0xa342af8d2d18aa))))) (q (q (q (q (w 0x11b619882a4800f 0x96a251c05f1101 0x12b61468ac90dfe 0x2d441b7875501fd) (w 0xa7401044bb851a 0x83410385cd08a2 0x2d4453389bf0976 0x1d54146842906de)) (q (w 0x1ab4273871b0166 0x1b4402b88b4840f 0x8044b9891d059e 0x22b451d8a6512fa) (w 0x5fc0b242018b6e 0xd361a681e682ff 0xfd451882cf0b29 0x145c61c848f01ba))) (q (q (w 0x141400743f58d2e 0x11402e839088a3 0x33f464a892480bb 0xd7634c835c8723) (w 0x6a25dc0f90919 0x394c20f44c781f6 0x6be0d78c6c883f 0x12441678e551155)) (q (w 0x3c07c84bb083e 0x1ecc57187b4883f 0x24746ec8a308977 0x31b423080bc899b) (w 0xbb414240bd833a 0x8d4170419d8dbe 0x1cc40238a31123a 0x8d66cb84cc808f)))) (q (q (q (w 0x13344a3804919cd 0x1baa0b9c17305fa 0x188c382848b004e 0xa340598049199a) (w 0x2b411a428586de 0xccc470423589ce 0x29bc278864c8667 0x103c450446190d6)) (q (w 0xdc2a844f38f6a 0x5bc344823f0486 0x87a01bc6950d9e 0x754170421f83ba) (w 0xd9c33489f68487 0xa8a170cd850c56 0x20e2121c2a10486 0xce42b78239017e))) (q (q (w 0x282a11cc4d909ce 0xd9e19881d3059e 0x2b7c32784070ff9 0x2f1c0ff81fd133a) (w 0x28c448e84cd1946 0x12a20ffc43707d2 0x13340b98483084e 0x13942738abf05ee)) (q (w 0x1dbc0348aa087d3 0x139c21b89a1008e 0x14dc0c5404789ca 0x12340b485710266) (w 0x88c04d8cd1022a 0xbb4034c9791a3a 0x11c46287db0f32 0x120c17882f51bd6)))))) (q (q (q (q (q (w 0x126c11a80dd0c46 0x365c1f484e709ae 0x31e2023c00d0296 0x188c33485f70a52) (w 0x2a5c11c898d106a 0x365c1f480470672 0x52c059849b087e 0xf62023c4e509b2)) (q (w 0x2a840ea82ef03de 0x62e27284d918f2 0x65c03383d50e29 0x62c2138b8d0742) (w 0x38c31184831bd6 0x365c3aa83e9046a 0x130c44588be80cf 0x135c273804700ce))) (q (q (w 0x11e0a580b30936 0xbdc2a3842f02e5 0x7bc5e3418b86f2 0x8e651884cd102e) (w 0x1472034c00d00d1 0x1a608a8069075e 0x1a419cc4f10a8d 0x8e406e862305e2)) (q (w 0x1f6c1bc88c505da 0x10fc5d38d970316 0xebe24d80b30296 0xeba1ecc04b137d) (w 0x87c21f8ba7044a 0x1f843ca43af8166 0xbb436f819d1182 0x2f20cec00d19a2)))) (q (q (q (w 0xfa609b81330e8a 0xb8c0b280af0179 0x245c0c2809b0a6a 0x34144811507d2) (w 0x1f7c3ce8ad71806 0x188c1788ded033a 0x87c24d823901ba 0x52c6cb818b06f2)) (q (w 0x2be320821f044a 0x1b7c17887a50fad 0x1b5c55f898705da 0x179c2f184c30e36) (w 0x2cc02383af015e 0x189c0b94047801a 0x24a057cabf05ee 0x1b4c31086271a56))) (q (q (w 0x29bc3c68461177a 0x133406e848100d2 0x136414682f105ea 0x1f2c273886f05da) (w 0x365c272886b015e 0x2f6059814b10ce 0x21ac05e80af0c45 0x126c11a84e51b2e)) (q (w 0x2f6059814b10ce 0x17c4304883510c5 0x8d424180bd18fe 0x52c26b84e710de) (w 0x10d405740bd90ce 0xf9c27040af8a8e 0x121c26682370736 0x1a20b9cd970916))))) (q (q (q (q (w 0x1d5c6a8406985da 0x17e434f89e709c2 0x8cc4c186d10e42 0xce4034886f1466) (w 0xbc417a817301ba 0x2bc3e5828d0936 0x219c6cb80bd10d6 0xc820cec0b30296)) (q (w 0xbbc48e848b03fa 0x25f43118947132a 0x21ac057819d0092 0xdbc6cb814b0936) (w 0x2cc3aa8867017a 0x34b42028b54815f 0x2afc17e85470de6 0x6766cb828d0abe))) (q (q (w 0x230400781350301 0x67c1768979038a 0x19412b4181801a 0x8cc10386d1053a) (w 0x4540c0886f1466 0x126c17882f502e6 0x1f2c4338d970296 0xdbc0578641033a)) (q (w 0x1960598755017a 0x74c4378d2710c5 0x219448e8021152e 0x6740328d2d0c46) (w 0x2f41b780af0c82 0x1d54059849b008e 0x13a43db80668043 0x11e01080b30936)))) (q (q (q (w 0x1eea032c9f10315 0xccc2454067974e 0xde4074896f1312 0x2ac13e8476815f) (w 0x1ed44b981f103aa 0x1b7c5ac829b059e 0x1e0417a82f11b2e 0x9f410340bd801a)) (q (w 0x37b405e87bf0466 0x2e9c10f87b305ea 0x19405780670f3e 0x1942ab8d9706de) (w 0x122a032c3791b2e 0x3a418d891d06ce 0x19143db84c30e36 0x2cc24d804700ca))) (q (q (w 0x1543d540478042 0x2cc010804710ce 0xa846ed82a28043 0x1cec1a38528808f) (w 0x2a1c3b681db067e 0x3654169837b0e66 0x13ac34f8213051e 0x19f4367406589b6)) (q (w 0x3cc124801a80cf 0x19dc3ec40af88ea 0x3e408a819b0926 0xf3400d40bd88ea) (w 0x30d446980fd0cfe 0x3e408a82490926 0x213a0b9c69b08ea 0x2f20c5c0d504ee))))))) (q (q (q (q (q (q (w 0x184c1a640bd82e6 0x67607c87b282e7 0x35b20fec5371459 0x22a20b9c34b02e6) (w 0x11540074207952e 0x1a041cb42138892 0x26c2112c47b1456 0x34413819f11f6)) (q (w 0x34f44a08aca846b 0x22d427388768473 0xa3e20184b884ef 0x209c17683eb0469) (w 0x5840b34235801a 0x67c07a81331ca2 0x1a6c62340f5801a 0x14ac297824082c3))) (q (q (w 0x67e54588a882cf 0x172120c6291875 0x8840fe8aed1aea 0xd5402c88b3034a) (w 0xa3467c88a9098a 0x3cc057801b1166 0x124c5fa848f01ba 0x135c43f892108ea)) (q (w 0x1e2c3cd405d918e 0x11c06e848300d2 0xa340b888bb10da 0x230c69682fb05e2) (w 0x231c02e84e90f7a 0x134c1d4828a85df 0x185436786890626 0xbbc3ff884f0696)))) (q (q (q (w 0x6c417684d7005a 0x231c4bc81150d2a 0x227402e84e90f7a 0x3384345811a85df) (w 0xbe430a80370d9e 0x22cc0168961158e 0x11fc26b811505de 0x13a43de81b105da)) (q (w 0x231c34a889d00ba 0x7ec5da411b801a 0x320412142ef8012 0xae4177801b0082) (w 0x2cc23e81490446 0x1a6c17e828d09d2 0x1cc43ee8c491166 0x132c13c80608293))) (q (q (w 0x33840908129071a 0x22cc2b5869b05fa 0x1f7427487bd1892 0x18644e805d0236) (w 0x2a8449381490595 0x159c0078401070e 0x5a401b80d70c2a 0x22ec059839500c2)) (q (w 0x1a6c0d882ed08fe 0x1a5462488b30ad6 0x231c02e84e90f7a 0x227408d87dd09ae) (w 0x3124459805310da 0x2042030c11b0fba 0x35e0ee8a970906 0x2cfc3448805001d))))) (q (q (q (q (w 0x3434d86cf1832 0x1e6c06e848c8237 0x19a0a4c1cd0ade 0x23c418383ef0626) (w 0x5244368c250702 0x45401682ff158e 0x6c417688c309ae 0x19e00684e90f7a)) (q (w 0x14f408d867d1869 0x13f417f8085099e 0x240c0b4816f1566 0x17742b7879b01ba) (w 0x135c1ca81cd0292 0x1ef434d81b105da 0x35c459806709d2 0x46e44e88a91186))) (q (q (w 0x338409084c905fd 0x4861c0869b01ee 0x1b3c60c86ab1749 0x4840b48ab308be) (w 0x52661281b105da 0x1ec0b7803907c9 0x92427e8ce11206 0x52433e8553096a)) (q (w 0x19c08d886d0702 0x22a406b88b30d36 0x1ef417681b100c2 0x135c02e847f09d2) (w 0x30d201cc8c7113a 0x2fd42478e5309fa 0x1aa43de84e910fe 0x2ebc176824f0d16)))) (q (q (q (w 0x135c34a88a50c12 0x15ec249405d8dbe 0x135c43f892108ea 0x12cc267884e80c3) (w 0x64c3cd4067986a 0x40427e81771206 0x33840b4812d00ce 0x22cc34d89350492)) (q (w 0x17c43ee82fd1a7a 0x71463f81b1046a 0x18427487bd05da 0xe436f805d1152) (w 0xe644e84d7118e 0x17668884fd1661 0x142e282cf0a21 0x3074459805d10da))) (q (q (w 0x124434c83311152 0x11d407c81b10926 0x139c277887f0f7a 0xe626b889d0072) (w 0x17601c803f054d 0x39d200bc6e3002d 0x124c34c8061851a 0xb6c43f847500ba)) (q (w 0xfc46384d709ea 0x1b8c215405d8072 0x1a641678e7480cf 0x3e40178493000a) (w 0xa340df84d708ea 0x35e01c805d0f7a 0xfc4638d351165 0x1743de80671186)))))) (q (q (q (q (q (w 0x233c3ee411b8072 0x46c1c6821b0293 0x338401c803f118e 0xb20bbc05d0f7a) (w 0x45417f855d0622 0x64e03381bf0a62 0x1fc145867d0491 0xbfc0e7848d07e2)) (q (w 0x5bc0168473047e 0x15ac06b803f09ae 0x1ef4033811b00a6 0x5dc0df812b00ba) (w 0x4446f41cf8072 0x118c11483f100fe 0xc4462781b70422 0x6fc0958a2b039e))) (q (q (w 0x135c0c9869b02ee 0x1ef4033811b00a6 0xa3462c803900ba 0x135c0c987dd05fa) (w 0xe402e87bd0236 0xb641208a7c82ef 0x5dc4548a8b05a6 0x46c0c987dd05fa)) (q (w 0x19c46180d710fe 0xfc463805d0f7a 0x2cc26b88bb0072 0x1464283800e8073) (w 0xb4c16c872080bb 0x27404f81f881af 0x27e006827f0162 0x3a058c27d0419)))) (q (q (q (w 0xf44257411b91a6 0x2d3c340868b0806 0x18244c3891f147e 0x213a0bbc00d05da) (w 0x8aa0dbc4b7044a 0x3447d41cf801a 0x88e00682e283f3 0x2a4a115c00d14e5)) (q (w 0x341964235801a 0x90600683d6847f 0x2cb2121c00d050d 0x345c34279801a) (w 0xa1e00682c284ff 0x3472145c00d1259 0x344e442b9801a 0xb2e0068e288587))) (q (q (w 0x25220a3c00d028d 0x343dc42e3801a 0xbe6006896085df 0xc1a17fc00d1a3d) (w 0x344c34307801a 0xcb600687468643 0x295a199c00d1181 0x3410a4339801a)) (q (w 0xcfe006835a842b 0xbaa050c00d0141 0x340eb42eb801a 0xd36006835e83af) (w 0xfda1adc00d121d 0x3414d435f801a 0x3600683888537 0x1b721b3c9e31151))))) (q (q (q (q (w 0x188456f437b8702 0xe3617f801a8713 0x2be5958bf5015d 0xe6e4368039174d) (w 0x22721d4c56f1151 0x231a1cdc8c30736 0x2f9c43f43af92b6 0xd7607d835c879b)) (q (w 0x13f447887f51165 0x11d402c87a31152 0xf46461887f1242 0x230c1ebc5b31165) (w 0x3a4029820687cb 0xe6c1f287bd07a2 0x22a402c83cc87a3 0x230c3de82db1516))) (q (q (w 0xf461cd83d1118e 0x28ca1f3c42508d9 0xb6c01f88c70072 0xfa63de803f118e) (w 0xc1451f43d187a2 0x1a0456581891152 0x11d425884b3008a 0x22a21f5c1a5022a)) (q (w 0x145c11c848f06aa 0x4ac51f8d4687e3 0xcb434082cf13ea 0x2b1c25983eb064e) (w 0x11d41e88115034a 0x3441f8884f098a 0x22cc1e886df1242 0x1ef41d7887f08ea)))) (q (q (q (w 0x4941cc40d1913a 0x9b40f3831d0012 0x207c33182990432 0xfcc1f686810d16) (w 0x229451f8b6507a6 0x1b7c31c83210c12 0x49416d88c6824b 0x358c454834f059e)) (q (w 0x1ef401c80d108fe 0x346459886d07a2 0x2be23a8e43015d 0x1b1c08087890fb9) (w 0x62c0578387186a 0x21fc49084750172 0x2be34d828d07a2 0x11fc074829b0751))) (q (q (w 0xf443de86df015e 0xd741c640af90da 0x49623a82490316 0x22a40c5c2db1595) (w 0x231c1e887bd024a 0x34405788c7079a 0x390c41340af8f7a 0x2be1f480ae81a3)) (q (w 0x45439c88d31a35 0x4960df803f0a62 0x390c17e87ff0fb9 0x16445482391a5a) (w 0xdcc02b4219815e 0x21fc0748a971152 0xf443de86df0432 0x1ef41d788b3015e))))))))) (q (q (q (q (q (q (q (q (w 0x1ec37a4219913a 0x8e62ea83db1ada 0x23c45b1830716c1 0x309434d811511a6) (w 0x1a5c3d1885684db 0xa6661282e708ea 0x21fc14d80e9040d 0x233446386df0532)) (q (w 0x9b43ee87bd05fa 0x8661e880af0432 0x28944278741040d 0xf440df85ef0dc6) (w 0x864017887f01d2 0x215a103c7bd015e 0x81c612883d04aa 0xf44057821908b2))) (q (q (w 0x81e13d8388815f 0x1ab403480dd008d 0xa340b8814b1176 0x1e6c69682f11b2e) (w 0x1a646180af040e 0x1c7438981970a99 0xbd403488c716a2 0xa346968d97040e)) (q (w 0x52c45d803902e2 0x22744368437015e 0x22cc26288b31186 0x1a04345828e80d3) (w 0x182451f8ac7109e 0xbb40e289790642 0x293c42742078dbe 0xb0c24f4219958e)))) (q (q (q (w 0x88403f8045189a 0x213c563863b0d8e 0x1f6428385190cee 0x1f7408a80bd0256) (w 0x3e423a88c7119e 0x31ea022c1b118a6 0x1c743898ded032e 0x2d4467b8d2d05ea)) (q (w 0x5c408a8207118e 0x22a40a588bb0072 0xa34022887f1ac6 0x2f643680af1166) (w 0x233c46386df02ed 0x358c45480bd0fba 0x22cc057804510fe 0x11644e806910da))) (q (q (w 0x94411882f50e5d 0x22a46ad8d2d1596 0x22ec46386df02ee 0x22a2034c0af0296) (w 0xd6c54b8aed0472 0x45452a80dd01e2 0xf9403488cf0fba 0x11405781b11166)) (q (w 0x7742d6820a817b 0x1a3c56382b31152 0x4cc551826b0cfe 0xcdc095885700c6) (w 0x1ffc52a80bd186e 0x1a446787dd022a 0x2bc0f881b107ca 0x1bb2022c8b3008a))))) (q (q (q (q (w 0xf3a034c1070206 0xbf43ee81150a62 0x1140d98d2d05e2 0x6da05ec8b3015e) (w 0x6cc08a85311432 0x1f7462488b2820f 0x2bc02280bd020e 0x2f608a8218808b)) (q (w 0xe444e8ded10d9 0x2146708786820f 0x11ec0eb81f902c2 0x2f6563884f017a) (w 0x5fa083c1070f35 0xa0c05d8ce10446 0x6bc22b808700e2 0xa240ab80bd04fe))) (q (q (w 0x41c08a819b1676 0x21e1cd8045015e 0xa6c45485c5043d 0xe462986df10fe) (w 0x231a05dc0af008a 0x21c3ee80bb119e 0x3642043c86d0736 0x2ee10d8193070e)) (q (w 0xfc05d8149118d 0x21e0578087008a 0xd9c46382ed03d5 0x14c33e830707de) (w 0x234c4788313109e 0x1a6c01c81150ffe 0x230c0228381184a 0x117a05dc087015e)))) (q (q (q (w 0x14c09082fd18b2 0x6c41468045184a 0x2ec3ee8087015e 0x52205ec0af18a6) (w 0x2ee05e88c70176 0xfc463805306cd 0x11405d88c30072 0x19446074039810e)) (q (w 0x2d8c2848c7f1c2a 0xbb40e2829b1706 0x174c1c08c530dbe 0x18cc2218b828177) (w 0x231a05ec5d30792 0x1f7405788cf0176 0x21c022803904da 0x7b44d1820c8073))) (q (q (w 0x59c285800e808b 0xbc41e740878a5e 0x3fc10540af8a62 0x136c27584de8177) (w 0x19e424c41078d3e 0x116402c82908243 0x10546e941578dc6 0x58605c865f0cce)) (q (w 0x59e4b2841b1bcd 0xac418b80ab12e5 0xe4447828d06da 0x21b425288551176) (w 0x1820bbc039111e 0x1a4c0bb817f80b2 0x5820bbc039118e 0x58619086090b9e)))))) (q (q (q (q (q (w 0x13ac4f5840d18f1 0x1a7c4668ba70c3a 0xc1450241af886e 0x22ec42a81ae836f) (w 0x230c4368039111e 0x1640cf41eb82ee 0xe444788d110fe 0x67e0bb81eb1186)) (q (w 0x12942038b5112e9 0x233417d82f5121a 0xa345ae8641051a 0x5dc0cf8039111e) (w 0x73c166884e82ef 0x1a1c36785f50c2a 0x17742b585a30d02 0x8ac721863d0a7e))) (q (q (w 0x16c4b18e3f03f6 0x39c46389210d26 0x59e0d28167111e 0xc3418c85df0595) (w 0x24840d2854302ce 0x9bc45980e7118e 0x59e43688c3111e 0x1a0430b85dd04c9)) (q (w 0x177c14386cd1c2a 0xc14184805b03f6 0x59c180830b03f2 0x150c3de8cb90f36) (w 0x5dc08487dd0202 0x22cc07388c71242 0x230c01c888f04de 0x38c43c5405b90da)))) (q (q (q (w 0x59e00e86e70e6a 0x23630a86170119 0x2345fc8a450fe1 0x1b40e688a902ce) (w 0x42c08288550f36 0x5bc43685cb01ce 0x4243ee81a501f2 0x146c176888f02ee)) (q (w 0x67e46380390d26 0x2e9a0f5c9630571 0x258a0cfc86d033e 0x67c04f82b90602) (w 0x150c02d851b01f2 0x4243ee81a50202 0x231c349888f02ee 0x124a02dc8c30072))) (q (q (w 0x1dc11f41fb996e 0x32e43de420780e2 0x11e4103879b033e 0x1a4c02d812903f6) (w 0x223c07388c71242 0x21b446184370072 0x2d644b1822a80b7 0x112c6e741298512)) (q (w 0x1a4c09481f901a2 0x16e445940d18512 0x1e6c068807d02c2 0x223c43681a511ce) (w 0x1a4c17187bd0a86 0x16c36f8039118e 0x5dc08487dd0202 0x5fc01c888f118e))))) (q (q (q (q (w 0x16e01c88c70d26 0x22ec42a81af1185 0xe4447886d00b6 0x12740e186748253) (w 0x2b2c34f828d073e 0x67e21c861d00da 0x1b6417d8329143d 0x1a7c32088550802)) (q (w 0xd6472082de835f 0x6a472941c38d32 0x15ac34c81c309a6 0x171445481af03f7) (w 0x135c275819f0b4a 0x187405481090fba 0x15cc3de80f90872 0x16e4459810d10fe))) (q (q (w 0x151c01c888f10da 0x245a054c86d0872 0x6c7298095026e 0x4040d781c309a6) (w 0x1a6407c81090fba 0x223c436810d10fe 0x22cc2e7856b0072 0x67e0db81f8812b)) (q (w 0x3d40cf809500c1 0x13ac27787bd01f2 0x69408084d709b6 0x43443f81090fba) (w 0x21b42dc80a90f36 0x1a7c35c8039111e 0x18602d81770252 0x1ae4273817f10fd)))) (q (q (q (w 0x16e02d80610d3e 0x4140568371053d 0x267c3a44061851a 0x25672584ed09ba) (w 0x24c2054cca30e5d 0x1ef407c84a108ce 0x16c45d8855012a 0x4344638d9710fe)) (q (w 0x2e9c01c888f10da 0x2e9a04ac86d1186 0xb4c16c840d020e 0x16c45d8855012a) (w 0x21b44618039111e 0x10dc0ad854e812b 0x240c0b3879a8253 0xe920adc4d710aa))) (q (q (w 0x59e3cd806d04f6 0x240c0ad81cd0f35 0x135c02d82cf10da 0x376434e80c882b7) (w 0x22a4046816717f2 0x3e40b7879b039a 0x41408588c702b6 0x365c09487bd012a)) (q (w 0x135c0d288bb1186 0x16c16789530fba 0x223c436810d10fe 0x1c40f5408d8072) (w 0xeb4046809f033e 0x1ef407c8e5102b6 0x16c16784d70252 0x1f740d2810d10fe))))))) (q (q (q (q (q (q (w 0x21b4461854312a6 0x25408581050202 0x1c64638039111e 0xb640838627143d) (w 0x230c5d3807105a6 0x21b402d88bb10aa 0xa2c0fc8e2a80e3 0x1714357408d904e)) (q (w 0x236c45981611152 0x21fc17187bd1176 0x254c3ee886d021a 0x22ca04ac039111e) (w 0xbc4102809f9a5a 0x3445ac844b00fa 0x26040d28039111e 0x23472180950202))) (q (q (w 0x248436f82e30f7a 0x43443f805b059e 0x254c3ee81a510da 0x1c401c888f0a86) (w 0x2246c5835e80e3 0x100429c8b9b109e 0x22ec42a82f118f2 0x136c27588cd02de)) (q (w 0x3e40ba82d909ae 0x21fc16782db0f7a 0x254c3ee886d021a 0x1f601c888f0a86) (w 0x1c5c6f681970a95 0x22ec46682fb0e4a 0xb4c16c807d10da 0x69403888c705b6)))) (q (q (q (w 0x223c02d89530fba 0x2ab45b740718072 0x10f413d80591152 0x16fc45d86ae80fb) (w 0x223c02c88a91186 0x1a4c03881470f7a 0x362a044c039118e 0x30dc04e844512ce)) (q (w 0x1f40ba879b109e 0xc8c43f80f90fce 0x22ec42a884b0e42 0x223c4618071059e) (w 0xb6416981a50072 0x16c04482db0f7a 0x226084878880fb 0x1f43ee89f9111d))) (q (q (w 0x6946eb407d8072 0x22ca04ac039111e 0x2846ad86571586 0x79435582710f2e) (w 0x15c4548333063a 0xe434984f90886 0xc2419a809e813b 0x1a4c27c809d05e2)) (q (w 0x2243ee409d8072 0x39c36f8921013a 0x16c1678071118e 0xa3401c888f00fa) (w 0x2b8c0ef4089812a 0x5d442784010c82 0x16407c87e71152 0xf542fd40958362))))) (q (q (q (q (w 0x25443f84690fca 0x1f403882cf10aa 0x1c8434f82db0f7a 0x223c42587270ef2) (w 0xb4c45d82d90072 0x2240a4805b0112 0x1c607984c680b7 0x73a03ec51b0571)) (q (w 0x614427809b0282 0x2260d1849f0312 0x164c2b182111745 0x2a9c0938260812b) (w 0xd5404a8e531b1a 0x17c153409b9192 0x53204ec05b113a 0x1fc31d80330062))) (q (q (w 0x1a640fc861b0112 0x3641e5884e8063 0xce095818515e2 0x13c03f800b0589) (w 0xc2c2c985610426 0x17c018821d0066 0x36340df812b0d32 0x26c248400b97de)) (q (w 0x27400584ab1192 0x31bc1bf88a910fe 0x233c3ee81bf0296 0x16c44e805f118e) (w 0x2e01c888f1186 0x5bc728833f11b1 0xc4456280051736 0x89c07c80950616)))) (q (q (q (w 0x1922018c1bf0a1e 0x2354234869f081a 0x17c46388bb04de 0x22742348d051186) (w 0xce01c888f00b6 0x9ec20685b10c91 0x57c0518182809f 0x235434f804e8113)) (q (w 0x21fa027c4691a0a 0x2c3de80310066 0x231c46787dd10da 0x2e02d889d00be) (w 0x31bc45483a305e5 0x6e2018c69f05b6 0x1ef4287822708a6 0x208407d8d8d0062))) (q (q (w 0x227402f88c7037e 0x58c111403180b6 0x1fb40b28d8d03ae 0x3dc03b808302f6) (w 0x21fc02786010f36 0x233c3ee8d8b0062 0xa3401c888f1176 0x227402f88c7037e)) (q (w 0x2c461886d00b6 0x48c71180188017 0xe444781bf0dc6 0x2c00cc05b113a) (w 0x36446c680148063 0x1b8c0d98def0a26 0x1ef4349800b04be 0x39c02d889d13f6)))))) (q (q (q (q (q (w 0xe4447803110fe 0x560448ce08017 0x21fa018c50d0d25 0x31bc5f388a901da) (w 0x230c005805b113a 0xcc47e88c68067 0x1ef402d800b02e2 0x1de02f88c6809f)) (q (w 0x227402787dd119e 0xcc463404f80b6 0xe43de804f0062 0x293a018c05b113a) (w 0xce07b8d8b0616 0x4dc019831102d1 0x6cc2ae855b0376 0x3dc6c580148067))) (q (q (w 0x117c18586e8802b 0xdf450888b2809f 0xd4c1b3408386c6 0x362c3cb80830766) (w 0x110400a804f021e 0xcc26b8503117a 0x230c005805f118e 0x5602d889d0366)) (q (w 0xce02d80771139 0x3341d980cf1165 0x17cc70e404f8696 0x338403a804f1152) (w 0x2274005844d01ba 0x19f440a404f80b6 0x1e5c6c584d30266 0x17442b583bb00f6)))) (q (q (q (w 0x11341a583d70016 0x13c02d889d0016 0x4cc0be845e80ef 0x1dc4548a8b05ba) (w 0x546c68513009e 0x2c01988cf0fba 0x16c44e81b31186 0x641e640158062)) (q (w 0x69c1bb88c70f7a 0xe402d889d002a 0x16c02f889c8063 0x150400c81908067) (w 0xcc0df85ef0dc6 0x2274005803110f6 0x6600a803900b6 0x2c02d887b1139))) (q (q (w 0x363437182d48063 0x227400c84590062 0x375c00a800b00b6 0xa8a005c039111e) (w 0x228200ac29f168a 0x2884007401980b2 0xc64e585930832 0x13ac26d8bd70e91)) (q (w 0x1a7c16989e30e4a 0xe623581d88067 0x13e00580210f59 0x16e005802110f9) (w 0x1de14680471a59 0x1eba041c4971169 0x22fa044c7bf0056 0x17c448409580be))))) (q (q (q (q (w 0x1d2c6cd839c8137 0xda463c409d8e3e 0x19d42c48ccd08d6 0x35c38381c7052a) (w 0x2cc518891d0676 0x365c146869f13d6 0x1d5408f88d503e6 0x5542a4409f8016)) (q (w 0x8cc0a1891d0676 0x24a051c00b1b2e 0x398423881051cb6 0xa346b789730bf2) (w 0xa7401440938d3e 0xa6059800b05b6 0x28c0148a8b0125 0x21da014c0b3081a))) (q (q (w 0x16f2049c00b0042 0x2202051c5e10bca 0x77a064c00b0042 0x92a066c69f1642) (w 0x287a067c74d0782 0x2a4405840d18bc6 0x2adc5c687488163 0x17a40ef40d78c6a)) (q (w 0x9206cc69f0762 0xbd439982b10092 0x18ac1ab40ed851a 0xb941ba80d281e7) (w 0x16d465e836b077a 0x187c42d40d38016 0x65c03680d881ef 0x1c743898771019a)))) (q (q (q (w 0x1ccc4ad8d97119e 0x36600585cd03ba 0xf7a07dc51708a1 0x19600585cd00ca) (w 0x21ca04dc09b1105 0x8442e41058946 0x39c42e41078016 0x57444440e790be)) (q (w 0x17e02f88608213 0x128a085c095112d 0x12f404d83bf0056 0x43e12e885e821b) (w 0x49e31681ed0555 0x2a094c4eb0d21 0xe5c00740a7814e 0x7d463281210196))) (q (q (w 0x89419c41218a1e 0x52637181ac8283 0xca090c1a10241 0x27ac2e48a8b04b2) (w 0x1eca019c69f0016 0xe3a0a6c7d30242 0x287c3818197085a 0x1c44059854b0a8e)) (q (w 0x206400d41558de2 0xd4413c85370442 0x2c4424a850501f6 0x6f20adc69708ea) (w 0x55a08cc1330232 0x7bc03741579202 0x6fc00b406f841e 0x377c64d8038802f)))))))) (q (q (q (q (q (q (w 0xb220aec0e908ca 0x1b8c018415f822a 0x941504031837e 0x3e403e4025853e) (w 0x1f600580890f22 0x46a0b0c6df0535 0x35a08dc1150ffe 0x3e40e040d7832a)) (q (w 0xfc3df416388ea 0x104462241658f62 0x2bdc1a88d110766 0xb4409741678702) (w 0x1e408186fd0d4e 0xa3417e855f0562 0x6451d412f8166 0x16dc2e184750ad2))) (q (q (w 0x6a0b7c1170016 0x135203dc07b184a 0x16020bbc07b06f6 0x5ac01a85f1048a) (w 0x212426082cf1306 0x2cc50f833b046e 0x4c1768056806b 0x6c419b80dd006a)) (q (w 0x17540398b150082 0x4f201ac383024e 0x63c62b854d175e 0x233c6ec405798ea) (w 0xbdc5188d97123a 0xcdc06e80350faa 0xc4c02b814b0362 0x1cc02c8b15094e)))) (q (q (q (w 0x1a0c33b8c45084a 0x104429e84cf0996 0x12c403a85d50772 0x1f4201ac383022e) (w 0x26202bc8951892 0x5ae1ca80738b66 0x13340d880dd066d 0xbdc6cb88cf0f6a)) (q (w 0xd40b587d5025e 0x212201acb1500ae 0x233411b82f1131e 0x19546228c7f0026) (w 0xecc40e86590cb6 0x37407c8b7d06c2 0x2405981b1066e 0x2c5425380750082))) (q (q (w 0xd41c181170962 0x1f4c09787b282d7 0x5ee4fa8331183a 0x1f4c467812f00ed) (w 0x19dc0bd80dd15c6 0x49c01a8b1517a6 0x4f203bc383022e 0x1954265854d049e)) (q (w 0x207462b818d084a 0x31d44a78db70766 0x5ac03b8b7d06c2 0x240088057024e) (w 0x45c25884a700ea 0x1ed2008c0350706 0x1f540978d9702d6 0x1ed2008cb150022))))) (q (q (q (q (w 0x49e3ea8077825e 0x311433b82ef0b66 0xee45be841117a6 0xd400880990bae) (w 0x1d41c184b1162a 0x461ca8009022e 0x4c2a385a102a9 0x4c46c2830f1542)) (q (w 0x18bc38686690aca 0x2ac10b87270f9a 0xbd417e81d303aa 0x7c469689a90416) (w 0x11432080b3051a 0x3c463340358016 0x295400d80c1006a 0x52c0d88c550202))) (q (q (w 0x4ea01ac5d500b2 0x1d544c480e912de 0x26a417e87cd0f3e 0x2c05981f11a5a) (w 0xd624d8059006a 0x34b457182fd0fa5 0xe540398035008b 0x3c427d872e806b)) (q (w 0x295437e801b12e6 0x12408081030362 0xbf46cb88590f6a 0x22b417b88cf025e) (w 0x15c00880350faa 0x2c641b040118166 0x132c253841d103a 0x2408b82e704fe)))) (q (q (q (w 0x2ce2004c3810d36 0x7a43e9859f03ba 0x40447489bf05fa 0xedc265833106a6) (w 0xe0434d85d3017a 0x1ec612801b02ce 0x304447840358012 0x25f430f810103d2)) (q (w 0x1a6c17e8abf10b2 0xf9c05f40738702 0x188c17a872f0152 0x2b2c54b8033081e) (w 0x2cc03987d30f9a 0xe5404c8d970936 0xe12039c0530146 0x224c3e881dd05fa))) (q (q (w 0xd404c805300e6 0x6c0b383950166 0x44004807b184a 0x246c24284d08023) (w 0x440df80670dc6 0x2642d982c6806b 0xfc009869f006a 0xe9a01ac3950022)) (q (w 0x309443d883d04aa 0x2ed2039ccd30376 0x7a408088f10d1a 0xe0434d897d11d2) (w 0x1f4c11787de80eb 0xa94198807505fa 0xe54039809900a6 0xd466981bb007e)))))) (w 0x80443b40118022 0x170c3ea801905fa 0x442e480990b6e 0xcc3950016))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2150150839503328792265445863473156),(2,544758000333995134207485255828),(3,32040371606473048892735519),(4,8523404686581333999751),(5,983093),(6,42540427911503350009388562557617553543),(7,14631420108),(8,968384431407300661),(9,1135033560538775605),(10,262463237560104336745761579014),(11,132506252402901),(12,1035946125285376053),(13,9798992004),(15,4169432588350818525189),(16,532378297340395715772730220597),(17,1013427578130604118),(18,25389656059914327735590918),(19,4630945797),(20,309519165886918340621776789557),(21,139102516093015),(22,8117414157133615906949),(23,123709488275657),(24,132506252386463),(25,37783101304554912416809013),(27,42041622582407463009906230884232831124),(28,4169441588953674776620),(29,52),(30,1085491219684466847),(31,16980386007),(34,125354929610805),(35,307041168601522567406644592660),(36,4161183751),(38,66527433515093),(39,532378297340553341759687925788),(40,127558851682326),(42,3911146639523953680413),(43,1035951070201511989),(44,15369674953),(45,594276206442107087027675340853),(46,121510330744989),(47,139101643472968),(48,3911101589782912155671),(50,309518863323340971146629046325),(51,132506252402845),(52,1787965338030366724),(55,257513290607175251758164344836),(56,14295408774),(58,1040449724911960117),(59,69518990489430916877164575),(60,32040371439821719597195270),(61,1040449724912574598),(62,42041176329768196813401965545256091664),(64,8449153783441662746641),(65,1035945570361876582),(67,8449622218285310992597),(68,7896165816038547464220),(70,633901773675301922483006079135),(71,8187715631),(72,563007133328154632),(73,569517405656399477131512127541),(74,15100510315),(75,14610744602581732540482),(76,16107044936),(77,117656066457686),(78,9683608122195457773608370584168550675278865694724),(79,20771479608899247316213637332278353940),(80,76473782561672966144917711),(81,125351507066933),(82,2535581006945708896400835038691381),(83,37783101304554911611502645),(84,2515298597342057131388100264968220),(85,32038969473761318856179718),(86,59),(87,569520428081629008936857419839),(88,1248986028123342570653207471258249135862644740),(89,67),(90,68727664648261),(91,936836143399403655),(92,9445872508950864896200),(93,17614380527693644051928506820032872452),(98,557137699674391536141433643068),(99,5111771406194354398803389871464517),(100,623986767384956220222324088885),(101,117112150016204),(102,13503579673488310149152),(103,983035012037616763796959420434),(104,1024107),(105,309517050155985988886263668780),(106,1085494519158989007),(107,122407650382614130822717457),(108,2535578531065556538670587270570028),(112,2535600815799799983388171768053832),(115,963886881912619080),(117,1153060609204117661),(118,4612064353235237044245),(121,555361594274310442020784622690636730482732),(122,66498779107938667360051345),(123,77380144830940817917583471),(125,139103053717710),(126,981901830580838533),(127,262469282558110257122470076420),(130,116556554829908),(131,64987585124550677579235381),(132,117656066662507),(133,8322375776),(134,1139528361791397984),(135,9335016381576574042184),(137,10671546500),(140,549710363109187390622689001606),(141,1108003719524982943),(142,309518863323345474195628064788),(143,309521583996830009556973559839),(144,8301994210401518330004),(145,1085491219550281888),(146,77380329266848660167319708),(147,69519064501588292730142773),(148,123315045764145496264917058),(151,477438738662940701),(156,7748474770410060284051),(157,17614380569790558223929912805856428036),(160,4564091871186247845938433579262102),(161,68723033743380),(162,42041257451983505357324370221982711955),(163,1139527817203277981),(164,1085491219684565151),(166,564568667850705008541019914268),(167,9003051565391755378821),(168,1139536064412590180),(170,11419230527674639093481170683611817441140653916186),(171,5111763977345156036496301868449822),(172,508960089106194461),(173,76472491149955874713493652),(174,34156065568767197118373917),(175,1008924524165201973),(176,1139543212379906260),(177,1031448024156119197),(178,968359690113908764),(182,67405731857672160349945996),(183,968391026933571637),(185,596758434008510247662649942173),(186,66196547783641049131622548),(187,8560329705424642711686),(188,119860929085644),(192,76473450389647207464935574),(195,309517050192870463236485709832),(197,68726255165469),(201,8523409192930679971997),(204,1139528367697281054),(206,1026937823028871196),(212,66196547653035009932132484),(213,1013430876330254481),(218,1139527814250373253),(226,139104395829405),(227,218259904036963),(228,224307217989731),(229,37782769240634789804285988),(232,2535563673063931951170668437274656),(235,105016045330589),(239,1648384541343924302),(240,1139537163924963430),(241,15034138720),(243,11544076420),(245,23112492623241181417294340715687983998580292722824),(249,563012081533165641),(251,4027015194),(252,12819202207),(253,2587200901990201270917123422125824760228249744),(254,8449613206687674048671),(255,92798869817133080146781569783158117811322747812544532),(257,549493036447866899),(264,1153045214430617760),(266,77380144830941367941718175),(269,123709488152735),(275,123709353918621),(276,1013422626704695429),(281,8389042221),(282,12483698833),(284,1085493969403093193),(285,8302039252440206442526),(286,1004420928095117408),(288,120406322233476),(289,16174760113),(291,1013427027905249413),(292,127008023134343),(294,138554371768461),(295,1153060609405583580),(297,11049004890157140067525744064880060684137241047310402702393388),(298,8892371093253386739845),(299,2535563671553217339956758638018564),(301,37782842964543095861051410),(305,4361188535500908777861061945720966),(307,74357535124984168784773257),(308,959379983817744517),(309,549707643026093256057979797638),(313,72541342125621965746774088),(314,5829873757559269531678),(315,9298194957618987671645),(318,33853833920188962826453008),(319,1040453574142902404),(320,7858875987483077419061),(322,3394588265863916724254),(329,138552828133500),(331,1085480220675416200),(333,9445872508951670333652),(340,8301998720048258031644),(343,37782769240634789804351524),(346,37783064411067314350825516),(347,64382863906313925882445969),(349,20771337580030681127386425495774412844),(350,4094124054),(351,14832083052),(352,563003285440184340),(355,126454441418854),(362,9445746390018416697501),(368,66527366340681),(369,1139543211171373213),(372,3837359663229853835334),(373,77380292445404361280184477),(379,483359),(380,1040453574142976132),(383,8523427206779434082451),(385,3099323249499784232966),(387,116011966808201),(393,138003139313814),(394,33853944789819433645621292),(395,712723),(397,46733271146525),(399,7858875991881727909941),(400,139104396026033),(402,5111761496325851343174484314267795),(405,1031441426414805140),(407,74357424376964631934189702),(409,9335137973273452036256),(411,968384431541878919),(413,68723436593172),(414,1393944955634522005689506632837665717966192684),(416,57177154953221),(417,97927603624288729399074820),(418,604187283170015074506712358929),(419,11953940565911115702276),(420,544757999522153730336105742449),(422,584378126589241337263773245580),(427,67793163363561775000773786327532978220),(430,125908511531141),(436,508963937799708679),(439,50583239565331),(444,53332488609865),(453,4543811936858543909408235867766921),(456,11419163611826585588001287747065067605505090109468),(457,73752334255292429338378293),(469,68010121097625910757654649),(474,37782843009599435247730741),(479,123703179010133),(481,1139542655241158743),(482,57177826041861),(483,7858875984734298349621),(487,569519521387264314457717989526),(490,14647097636781151133702),(492,39036219867143),(495,68725651234869),(496,117658348396630),(506,9335178518315958640693),(511,9335137995816191992004),(516,633901769136785821773651845173),(517,33853834127383134330069021),(519,454916894383054877),(521,1135024217575620708),(523,1135024212408041544),(527,343041184048287728553443985106323771293749),(528,1819522976048472117),(529,131951999557744),(532,563003285439995957),(536,77379997225455333127299232),(537,1010191111911868859714204352529),(541,7896165812190323589173),(543,1080973868913197153),(547,7047043592457803776021),(557,116558836768852),(559,72542965488657643831722130),(562,3557138452),(582,8117490733720443977873),(593,123709286219860),(598,2535563670042023171950323676889092),(600,122060220711062),(605,1035953269090197532),(607,7181320242),(614,37480611379035049373696020),(616,86871888601116),(617,9003056068993060733060),(624,2535563673064633017532307837911084),(633,69521647045756412574212149),(640,1139528367697264668),(641,1080987620459790493),(654,1139542661952815261),(655,8389509151),(657,66528037494869),(674,1787976885251268612),(680,626471413061293559543624073380),(687,3355697159),(698,1139532215585316948),(710,980482667179540401473033093178),(718,71335183677961896652873934),(729,925799),(756,8389255239),(759,132506252435657),(769,13429734148748914294828),(780,391859351096565788),(785,3173222820734786846741),(792,13503521126143398363182),(805,262463237744544752036466581508),(814,77380144848956866030076110),(862,9445746396066402181280),(864,3210111786588733227012),(867,118211393142943),(874,1098998719897116820),(886,1787965337157812228),(888,1751958533056086060),(889,1823994134176776196),(894,32038969451243320719327238),(896,3252501),(903,3318043),(907,3318049),(908,3350817),(910,1769972931565568044),(912,1783483730447679532),(914,1819512527466643500),(915,1842030525603495980),(919,37480611392548597035008028),(921,68723436593188),(923,3252549),(924,1153045214095057055),(938,5704687621),(953,56825417187140972093120592),(963,8080520668436440973452),(965,62127306473489),(980,68917036291764584796520456),(1004,609136020496080754006671147156),(1011,117111747322013),(1021,963850594338021462),(1023,118211393167519),(1040,123709353992325),(1054,1085494518890438791),(1056,125357748330601),(1057,3099179117818564100100),(1059,7268634220319900180553),(1061,1024047),(1065,68727664812109),(1076,37480611392548597236351004),(1085,132506252460233),(1126,1024062),(1127,1024031),(1129,1108005919286091926),(1138,1035945022283628572),(1139,53331213131793),(1140,4161183766),(1143,954846142989500446),(1144,1040449725517078678),(1152,10805313566),(1156,9335097462319832735945),(1157,1108009217821393055),(1161,999917328266420359),(1162,10804772892),(1166,3557064724),(1177,1044947826982305928),(1180,9076766473647195152519),(1182,116559037857876),(1187,745534),(1193,712735),(1194,118207634505758),(1195,83021986971678),(1197,68725986730013),(1205,1040455223410835663),(1209,4026966052),(1210,33854018585804027250196524),(1212,1139531116677685405),(1214,4161183782),(1217,8389492828),(1223,1153025970023956541),(1230,508960089106333704),(1236,66527634972710),(1241,25995041347459373848502278),(1242,67103537435885281555505302),(1243,436895898602283028),(1247,3557081110),(1250,131951999451199),(1251,66497856775239681491239059),(1261,139102516822173),(1274,1098996520874180756),(1276,5838905375),(1278,9445818464106941358256),(1283,720657307595481097),(1295,1024110),(1301,1108009218089869462),(1304,4026966036),(1305,8389361724),(1309,126457259958377),(1311,9445872513900143747260),(1319,8191340761509711290518),(1320,131956697145449),(1321,1153045214564819104),(1322,905311496569012357),(1330,126459139006569),(1331,32038969451238373051219972),(1333,1080980468465827889),(1336,138549069316159),(1343,131954818097257),(1354,116558836432959),(1355,6778429460),(1356,123314603042287727034376258),(1367,53332421550148),(1378,68010194853064910488985750),(1380,5838880775),(1381,6778486837),(1385,7932996253789706584092),(1393,6913040437),(1404,13429734148748914237484),(1418,107),(1422,558503534237745205),(1432,1040449725718405270),(1434,9113547359708362563741),(1445,981902380337037398),(1493,9445746389468392456351),(1500,62128917127200),(1511,1135026966690889852),(1513,1108003720128938134),(1515,8188207183),(1518,1098999269787607236),(1523,68725181423645),(1533,67076786634805),(1538,9076883578784056991945),(1554,127008023060627),(1562,1108003719927685270),(1563,905310946343420049),(1564,1098995421161300116),(1570,1008928926910234782),(1571,74357461301979076927676551),(1574,8486484173537817460935),(1576,1139528917520589001),(1577,139102651064477),(1578,6912647190),(1583,47834259169287),(1591,563012082606710813),(1592,1085491219550249117),(1596,32039854985043497655459884),(1600,15089819494550180372486),(1606,53331682910225),(1608,604184865318429932429323190405),(1617,508963937866719277),(1645,32040297805993102333558828),(1650,9298059812248247607377),(1660,55528894382100),(1668,4612194982366663966756),(1669,1008892638194090080),(1670,1067476821644779680),(1675,1022421581635739802),(1683,1139543212379906212),(1686,6912720949),(1690,8389533799),(1707,468429893160902701),(1730,8188125263),(1739,434223),(1745,12684795957),(1748,716158662347989127),(1750,1040453574143418518),(1772,37480611392548597034950684),(1776,3837359658831538847752),(1778,8412417914134711410709),(1781,468427692459982865),(1793,127558851682366),(1832,66498779238544706425299091),(1833,1031444175731146949),(1837,6107619350),(1839,454892702778236933),(1840,3911101593081446965266),(1842,477429393686700069),(1852,168797668373308219157782227323025587585030),(1854,454903698095996936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1e544498c8d0fa5 0xedc212845d06a6 0x2400d807b04aa 0x169400c8c250702) (w 0x442e480990b86 0x5da004c3950016 0x14bc218865d107a 0x6fc43d86e308b2)) (q (w 0x16942e480990012 0x261ca800b0022 0x3e40078c370351 0x104a008c7e704d2) (w 0x3740078cf907ea 0x244c19b86810a6a 0x243ff81a51272 0x22aa00cc475051a))) (q (q (w 0x56a01ac8b515c6 0x64038803518a2 0x12ea00cc0590012 0x164008801912b6) (w 0x6600487ff022a 0x244c0c2813f0035 0x19dc34185351922 0x1754178811b001e)) (q (w 0x22d401a8d2d0472 0x243ff81a5022a 0x93c29a89b480a7 0x182410a811b001e) (w 0x1ffc08a82390baa 0x1ce36f8009034a 0x1ffc4bc81c5001d 0x119409d407b8012)))) (q (q (q (w 0x1ecc6f289b70eaa 0x2cc0f88ae310ea 0x13cc43b40a38146 0x126c039807b0146) (w 0x614185821480e7 0x3244489801b027e 0x3c33b86830a6a 0x45411c85d50236)) (q (w 0x1ee00487ff034a 0xa3408e8cf910e9 0x9341fc816c817b 0x113c4fe86610622) (w 0x287c00782670c3e 0x36c12185350d0e 0x11f409981390232 0x1ec3ff8a550036))) (q (q (w 0x6940958337186e 0x1ed205fc009022a 0x2f406e80bf0146 0x1cc029823312b6) (w 0x19041ca849b0032 0x2b8c449405380f6 0x14e03d8053112a 0x79c484808b0699)) (q (w 0x1b3c2a886890626 0x147400786150696 0x4541768a5512f2 0x1a5400487ff034a) (w 0x2cc02a87b480e7 0x271c22f408b915a 0x1cc4508a9701ba 0x69408a82ed0a3a))))) (q (q (q (q (w 0xc92039c0090ffe 0x117c178813304c6 0xa141678c37066e 0x22d413b8a3304e6) (w 0x6443b808b00e6 0x5c424d85b3112a 0x26400481a5022a 0x11a00cc053072a)) (q (w 0x1546cb80750582 0xa3454b889310ea 0x2c542338b310166 0x17440d2812b01ba) (w 0x45447883071266 0x1a6c08d8381184a 0x50200cc0190012 0x2f9c3da40538a62))) (q (q (w 0x16cc039c8b510ee 0xf41c0809900a6 0x6401f821b005e 0x240d28115072a) (w 0x26403d8a648033 0xbe1ca800b0b92 0x23c408d83071265 0xbc34d8c250702)) (q (w 0x6400481150b4a 0x1a1c0a28a3e8013 0x1c4197801b0d02 0x114080800d06ba) (w 0x11d44ed803f18aa 0x3600486df0172 0x343ea88ad00ed 0x34b2006c47513b6)))) (q (q (q (w 0x2c0498021152a 0x15c00680198012 0x3392006c013007e 0xfb40388547016e) (w 0x123c4fa84d707f6 0x14d40fe889f001e 0xbc41e785310a6e 0x22d401a8d2d0d32)) (q (w 0x11d40d281150012 0x124c6d1808c805f 0xf634b86df034a 0x1a040fc86110141) (w 0x14dc61a8c4d079e 0xf428b80fb0d8e 0xbc36f86970172 0x69408a800908ea))) (q (q (w 0x227c0578d2c805f 0x45400480c9116a 0x281c058403d834a 0x37406f80e503aa) (w 0xc741678a3112e6 0x28c027832111ce 0x2424d80b3020e 0x26a436f8641051a)) (q (w 0x2c69682f103e2 0xc844c7831a80a7 0x14c449887302ca 0x2b8c17882f50302) (w 0x69408a8d971a5a 0xbc01e86df007e 0x14c049889480a7 0x24017803d007e)))))) (q (q (q (q (q (w 0x378418a400d801a 0x27d44c180630662 0x40434c81290256 0x315457180450e4e) (w 0x1f5407c82e100ca 0x24543cf87d70f96 0x24059895b119e 0x11fc0058d970466)) (q (w 0xbc00b8056805f 0x1f3200bc00d0c82 0x1cc69682fd04ea 0x1ab400c805700ce) (w 0xc5200bc017001a 0x4a4007898307ba 0xf3c39385370a6a 0x36144d482f105ea))) (q (q (w 0x2cc0f88d2d15c6 0x365c00582330012 0xbe0d281150d3e 0x3341988deb032d) (w 0x19dc38b877113ea 0x1943ec87250e3a 0xbc43288ad11ca 0x8cc00480b312b6)) (q (w 0x69408a81711b2e 0xafa01ec47508fe 0xf7434c848f062a 0x14d411e88931ca6) (w 0xbd41e785310a6e 0x246968ae305e2 0x69408a8d970466 0x2252022c03d08ea)))) (q (q (q (w 0x190401e80450292 0x240178092807b 0x21cc1ee80f280a7 0x1c9c298823d143e) (w 0x26a417882f5079e 0x2cc0f88d2d15c6 0x365c00582330012 0x1ca03ac1a5022a)) (q (w 0x14c03a889500ce 0x5c3568641007a 0x16cc4e2400d801a 0x314c09380179a5a) (w 0xfc02b8019087e 0x4e00680090026 0x16c28b835517b9 0x14dc29a889b001e))) (q (q (w 0x23141e78695007e 0x2b8c2d982f1114e 0x69408a80091a5a 0x314c0ac87b48033) (w 0x22c401f88950126 0x4c00c8865116a 0xb1a009c00d0012 0x5e009800d002e)) (q (w 0x16cc017804500e9 0x27d442388948033 0x1ed447281630256 0x228434c839305b6) (w 0x2443284750502 0x27c22383ce805f 0x24c43b88950a62 0x219445688b1005e))))) (q (q (q (q (w 0x5c408a81a50032 0x126c009869f002e 0x4aa006c00d0012 0x1a6c61a8dad0716) (w 0x4e23a824900e2 0x314c00bc40b0f3d 0xd743eb87df0fa6 0x444474801b05fa)) (q (w 0x1efa00cc0b30202 0x1a5c3ef802f825e 0x31140d88b150926 0x2461a8dad0026) (w 0x11d412480710d36 0x1e43cf403d801a 0x1f7c3e98c5303ba 0xbf40f7835d087e))) (q (q (w 0x23a44df801b0c82 0xf408081110032 0x11d412480090166 0x39f200cc543001a) (w 0x2674565840b10d2 0x1a5c34c886f1156 0x18c61c8b15015a 0x2f4c095800f06c6)) (q (w 0x4540d288d3186a 0x240598d970032 0x11d412480710d36 0xc7c06c4019801a) (w 0x25541ae87d3008b 0x1f5c3e589150026 0x2400588cf12b6 0x8cc00685430b16)))) (q (q (q (w 0x3d403f40138032 0x14e07e805d0036 0x256c3d9804515a5 0x2c5434c80530016) (w 0x2f4c095800f1872 0x4540d288d3186a 0x2400c82330026 0x924038869b0b16)) (q (w 0x592009c00d08ea 0x142c097807f083e 0x3c09587df048e 0x14ac0df803f012a) (w 0x2461a8dad007a 0x11d412480710d36 0x29c200cc013001a 0x4040af88e9007e))) (q (q (w 0x1f6a00cc0130032 0x3c3e98123063e 0x24043e88a2b010e 0x2c61a8dad119e) (w 0x4c23a800d0d36 0x1b8c3ed403d8032 0x1f4c007831f0d7a 0x25ac17e835d1042)) (q (w 0x57c474801b037e 0x2c01e81010222 0x4c00684750492 0x62c44940198032) (w 0x1ec434b8699113e 0x4ac00780531872 0x694469890b186a 0x1c40098019022a))))))) (q (q (q (q (q (q (w 0x1a6c00484750492 0x39e40124013801a 0xbdc26688e90206 0x4bc17e855f119e) (w 0x1b1a00ccd97051a 0x102c43a4025870e 0x1b7c0e2829b009e 0x21e400680b30c82)) (q (w 0x4c00580090042 0x21d430a8036807b 0x2a42668acb01ba 0x1eb41768575015a) (w 0x16c21b81a51b2e 0x234c012800f007a 0x21e400c87cd022a 0x84440800d0d36))) (q (q (w 0x4c00481070016 0x3c01e805b02b2 0x3434d88d3004a 0x643e68115020e) (w 0x24010888110f2 0x210a01ec0130016 0x2a417a82bd0092 0x1166cb8acb152e)) (q (w 0x46f580b5068d 0x19d406680cf032e 0x1cdc0e387170ee2 0x36439087250e3a) (w 0x162c24d80b300ca 0x365c083828d001a 0x8cc01088790032 0x4c01e895b0d3e)))) (q (q (q (w 0xf7a000c00b0012 0x1c4c38c871d0252 0x21d40408bb9032e 0x4019843717ae) (w 0xf4119869f12b6 0x846cb88790032 0x2c00480b3020e 0x19c46240018026)) (q (w 0x5844494021913e 0xba01ec03f1136 0x1022017c7df0042 0x17c01e889b0dbe) (w 0x340058009007e 0xba01ec0010026 0x4082803d117e 0x189c04b402f8026))) (q (q (w 0x1b6436d8bcf0d4a 0x5e2027c0b30a5e 0x12c42598229070e 0x1a4515804f04fe) (w 0xbf40b288e90202 0x2cc44f87df025e 0x4143aa800d0d36 0x13e01780130002)) (q (w 0x1b6c35286270b19 0x1a405980ad0db2 0x17c3e882fd11d2 0x24059804f007e) (w 0x4c00081050eaa 0xbe000810b005e 0x84027c6e30249 0x1a6c01e889f118a))))) (q (q (q (q (w 0x4c0008105001a 0x140c0c94021805e 0x12240e980c6807b 0xf43df80e9123a) (w 0x19f4233868d1a1a 0x94298890b179e 0x1a6c004889f11a6 0x4c0008105001a)) (q (w 0x190401781a5022a 0x9ec3d440538042 0x18c1fe8793006e 0x374095816d091a) (w 0xb417c80ad099a 0x365c0b282ed0a3a 0x19040d2810b0026 0x14c02f803f0042))) (q (q (w 0x9400780010012 0x1a6c017811511a6 0xe4244402d801a 0x18540e985870662) (w 0xb5c48e856b0d2a 0x57418d80e91126 0x9400783dd005a 0x414006869b11a6)) (q (w 0xbc08a810b0026 0x14c02f803f0042 0x1f42010c0010012 0x19c3d6402d919e) (w 0x21e43e6887d025e 0x108c03384d0805f 0x84016802f17ce 0x82016c0130002)))) (q (q (q (w 0x31e2017c01308b6 0x71c1b48bfb08d6 0xbd421087210de6 0x27c311803781c6) (w 0x29c08f87cb03e6 0x162c004849b0166 0x1d540168233001a 0x1a7c0058d97005e)) (q (w 0x147c3eb402d8042 0xb6010802d0bc6 0x21cc43e8067009d 0x1b414b8792805f) (w 0x774157403980c6 0xe404883570576 0xf7446682f50e4e 0x218444b82330166))) (q (q (w 0x2f9c3d8889b0012 0x9400740399b2e 0xfe08a869b11a6 0x342c13580850f0d) (w 0x293c62381f903ae 0x1a6c007847b026e 0x13e11e81a5022a 0x35444981dd0395)) (q (w 0x226c3d88039009e 0xbc5f3800910c2 0x1a6c0098001005a 0x1eea01cc021001a) (w 0xfc52986e3007a 0x2f9c01c8531004a 0x4c006869b005e 0xb40d280210002)))))) (q (q (q (q (q (w 0x4b40fb8720805f 0x31bc16d8185038e 0x1ce433a87ad0616 0x9401f8467007a) (w 0x8ec6cb869f1216 0x162c24d887910e6 0x4540b8828d0d36 0x2332012c641034a)) (q (w 0x1d540f9809f006e 0x21846cb869f014e 0x2424d80b3112e 0xb401780250b16) (w 0x4c00080210466 0xbd466d4037801a 0x365c34f88cd17f6 0x119c1ee84bf014a))) (q (q (w 0x9401b890b007e 0x84119802d005e 0x2cc14680130002 0x6006869b0b16) (w 0x182414d80b90b39 0x3606a856b0dbe 0x6c26982ff1ca5 0x16940b7835d0d32)) (q (w 0x29fc42080d50ad6 0x2400580011476 0x23c42983148027 0x10a4010c2331306) (w 0x1eac033886109ce 0x1a7c2e185c917ce 0x28ec420800d10de 0x4c42e85a514fe)))) (q (q (q (w 0x2c00085cd0012 0x1f3c01587de8003 0x542004c0010016 0x2c01a808315c6) (w 0x39443fd400d8002 0x2c015851b0f22 0x11fc00c40138002 0x9600580010212)) (q (w 0xde469686310dad 0x135c178869d0ee2 0x23418e8a3f0e3a 0x69416782d705a2) (w 0xae19086df1b2e 0xbd439280d70161 0x20c62a8d2d01fe 0x3940e981d51a4e))) (q (q (w 0xac518897301be 0x102c0a8805910be 0x2cc44682e30f5e 0x365c01280090212) (w 0x11fc58e88910d2e 0x26fa015c0010016 0x37c02481ef0176 0x2a5c72f801505ae)) (q (w 0x5443d781dd1596 0x2c0598059028e 0x7aa016c28d0002 0x8d418081b512ae) (w 0x4d403e87910026 0x146c0a88169068a 0x22402280f905da 0x190434b81a50a86))))) (q (q (q (q (w 0xac42f801f086e 0x11fc58e8891005a 0x42401280091b2e 0x217c0ac800b0002) (w 0x2c74448802b005a 0x4084847f1b2e 0x4e01280090016 0x3041ac82411ca5)) (q (w 0xb3c56583031156 0x1e746d481ab0692 0x143c43783310f16 0x22407c8121044e) (w 0x2c564847f0002 0x399403c401f851a 0x2401888c5003e 0x78c08480b313f2))) (q (q (w 0x404d8ac9021a 0x26009800b051a 0x180c57c83e30741 0x2cc04881291306) (w 0x1b40cb81d08027 0x1c9c38b87690026 0x2cc03287250de2 0x65c5dc401392b6)) (q (w 0x7e4ad87250e2e 0x77a012c0ed0675 0xb3c0ba8b4b0802 0x22145718acb063e) (w 0x1a7c21d80590fce 0x9438e87710f5e 0x22246cb847f12b6 0xae00582330002)))) (q (q (q (w 0x8cc0098ae301b1 0x20400f40139b2e 0x4c0198437110a 0x256c012802b10be) (w 0x8cc23f80b31b2e 0x233c3e788890016 0xa0444240138002 0x4a00fc00100b2)) (q (w 0x446787cf034a 0x12942f483b48027 0x1bb41a082ad1cb6 0x9418b872104b6) (w 0x365c4ad88cd01a2 0xa3456482330166 0x1f2c02c87d28057 0x11fc0158012805b))) (q (q (w 0x102c63887ae8027 0x16400f8885111a 0x222400981e30166 0xc41f0401f8002) (w 0x2b143e7402f8002 0x34b4003810105e2 0x1412980cb18aa 0x1ebc19582270a1e)) (q (w 0xa0416782db110a 0x1a7c017888d018a 0x6fc119828d1b2e 0x10ec444801303c6) (w 0x400f885f0016 0xb46388016800b 0x2cc04c80310f96 0xe84219827c800f)))))))) (q (q (q (q (q (q (w 0x9c03583c50122 0x19d412d84ad08de 0x1c8439381c70406 0x1a7c6cb828d004a) (w 0x5e059823301a6 0x138c27b80910139 0x37c0728a33140e 0x50c16d807901ba)) (q (w 0xa3456480b3002e 0xe441b2833c803f 0xf1c39982b50bfe 0x7c0ee8acb0816) (w 0x11fc059800701a6 0x78c0df8233051a 0x27e46cb80010026 0xc445b4007800a))) (q (q (w 0x4c0f180070fae 0x1e00289f90002 0x7e02c819d0299 0x3c108830b1589) (w 0xcac1ac86d50226 0x3e4113850f0d32 0x6fc00f87ab10c6 0x37c730401f805a)) (q (w 0x2b24059814300f2 0x34c0144027851a 0x11fc0598027003e 0x78c14089f90466) (w 0x4c0038b150002 0x25ca002c009000a 0x1bf453381511aae 0x78408186690536)))) (q (q (q (w 0x25f447486d90dbe 0xbdc44687551a5a 0x157c4a9801905fa 0xa4c084828d0166) (w 0x1e00580050002 0xb3c176831b0f5d 0x20c69682f1063a 0x69436f83210536)) (q (w 0x21c414981990016 0x345c60240098002 0x4d459a885f1696 0xbac199840901d6) (w 0xbc40d881c50dbe 0x103c16786230a02 0x340a88acb152e 0x2c438888d0012))) (q (q (w 0x1400082930332 0x340268b1c801b 0x2c00081e3000e 0xa74174811c800f) (w 0x12c098818702aa 0x95c38789bf0086 0x28cc1b7872514ce 0x139c21487551b2e)) (q (w 0x2cc444887117ce 0x78c00388cf0466 0xaa006c001000a 0x78c003800d009a) (w 0xa4a003c00b0002 0x140038543021a 0x1a006c0010016 0x400580050046))))) (q (q (q (q (w 0xeac07b8a1e8027 0x21742f78bab0baa 0x6637180010016 0x28cc37e815303ed) (w 0x50c16d807901be 0x2cc43a8019002e 0x21f443c828d1592 0x13449e89f90f9a)) (q (w 0x1c2a1800d0026 0xeaa00bc00b000a 0x17bc22c8bab05aa 0x1b8c000800b10ba) (w 0x77c0358090803f 0x2c026869f0d82 0xaa438e8771003e 0x2b8c54b840b0e66))) (q (q (w 0x1f3449e801703ba 0x2b244fc887910fa 0x341198013009a 0x2cc00385431b2e) (w 0x2c0008005051a 0x2a646518972800f 0x30c64086fd14ce 0x25f44748947099a)) (q (w 0x157c17e812f05ee 0x78c003828d0166 0x365c43887551112 0x822006c001000a) (w 0x2a4118843d00de 0x4e0038dd90e5e 0x2abc0998a990ee5 0x1c9c02083310036)))) (q (q (q (w 0x75437e8585029e 0x1744009897303a6 0x78406e80e30ad6 0x2cc05685b3099a) (w 0x1d5444481e3000e 0x6640d28d9710e2 0xbb442f8695001a 0x1400082930a02)) (q (w 0x14000829302a2 0x2cc02a40178016 0x14438888903c6 0x13940ff401b8002) (w 0x1244a382851366 0x22240f180070166 0x4005800510e2 0x7e006801b002e))) (q (q (w 0x281c53383d91339 0x38c4b981d50156 0xbd402380a901ba 0x2cc00b8437003e) (w 0x22240f18007051a 0x6946cb88710eaa 0x1400082930332 0x4a00bc00d0036)) (q (w 0x188c17a80a9086e 0x5c5658a9701c6 0x78c003800d0036 0x365c43887551112) (w 0x2fea006c001000a 0x34d40e485f909c2 0x10a405387271306 0x34119869f09ce)))))) (q (q (q (q (q (w 0x2cc44488711b2e 0x400281e3000e 0x148c0158b1c801b 0x2c00081e3001a) (w 0x14011800d800e 0x71a009c00b0002 0x5e2a2820318aa 0xa3405981db0006)) (q (w 0x30dc53540038e42 0x190400e83c511de 0x27e400385230f9a 0x374002800b0026) (w 0x6c00b80ee8037 0x1a7c0598003123a 0x8cc01287210e02 0x4c29188790946))) (q (q (w 0x140068d97000e 0x6c1a140038016 0xc0ee8a971a12 0x128c43c80268007) (w 0x1c00680130a46 0x217200bc00b000a 0x1cdc31080290006 0x5c0128721143e)) (q (w 0x21e425182330d3e 0x346cb80130a46 0xe0058005000e 0x3a002c05902a1) (w 0x43a003c175056e 0x170c2e68001000a 0x1623f800b0006 0x442f80591109)))) (q (q (q (w 0x2c00185c30b9a 0x144678416801b 0x2c00185c30b9a 0x135c00381fa8027) (w 0x25d416789830802 0x8cc0128619062a 0x16dc2e485a50002 0x212c50f8a3b08fe)) (q (w 0x66c07c869f10a6 0x256c3d58013005a 0x170c0028417001a 0x2c00185cd00b2) (w 0x25d42008010800f 0x254c0128101005a 0x17242d280510466 0x2104532847f0b6e))) (q (q (w 0x256c3d9884b143e 0x17340028417001a 0x2c00185c3000e 0x233c018802c800f) (w 0x1420b805914fe 0x2c00185c30b9a 0x36000800703c6 0x294442088cf02ad)) (q (w 0x1420b85a5001a 0x2c00185c30b9a 0x16000800703c6 0x25f4474822d0c95) (w 0xbf417b835303ce 0x241ff8d270eaa 0x1724059888d10e2 0xc2db80830212))))) (q (q (q (q (w 0x2c00080050526 0x54116872e800f 0x2ac1a981e700c2 0x349c18b80ad00a2) (w 0xf0c7018ac907fe 0x16940598d97000e 0x16dc04181090b92 0x400282930006)) (q (w 0x95a003c28d0016 0x8cc3aa884b1592 0x221c4568277051a 0x1ab400185b710ee) (w 0x26000800b000a 0x139c214869f0041 0xc2e185c910e2 0x36000800b000a))) (q (q (w 0x3c305844f02e5 0x1eb426b8169026e 0xf5416789830f9a 0x18418a840101ba) (w 0x214c4ba825b0e42 0x245418b80ad00a2 0x287c1468ac90132 0x233c1198d9712b6)) (q (w 0x169405980d10d3e 0x16dc2e185c90b9a 0x2400580050006 0x1f32004c007001a) (w 0xefc46781bf0032 0x240f180230132 0x17242e68001000e 0x1e00580050006)))) (q (q (w 0x2174433846901c1 0x17242e680e710be 0x2c00280030b6e 0x139c12b40098002) (w 0x8cc62f81e31096 0x11a41df87550526 0x21d44518151110a 0x1400185c3000e)) (w 0xec00480010016 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h20 h27 h44 h47 h58 h59 h63 h64 h76 h92 h96 h108 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u143 := (R Z3460 u205 205)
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
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4003,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u20 Z993 20),Z1958,Z2771⟩,⟨⟨Z247,Z4122,Z247,Z247⟩,(R u96 Z1217 96),Z2124,(R u121 Z2935 121)⟩,⟨Z512,(R u96 Z1587 96),Z2358,Z3415⟩,⟨Z771,Z1799,Z2589,Z3896⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4040 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1065 85),(R u101 Z2000 101),(R u63 Z2811 63)⟩,⟨⟨Z343,Z4141,Z343,Z343⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨(R u92 (R u76 Z594 76) 92),(R u37 (R u1 Z1666 1) 37),Z2377,Z3521⟩,⟨Z807,(R (R Z1844 u44 44) u164 164),Z2645,Z3941⟩⟩,⟨⟨⟨Z88,Z4086,Z88,Z88⟩,(R u85 Z1106 85),Z2042,Z2859⟩,⟨⟨Z406,Z4159,Z406,Z406⟩,(R Z1470 u157 157),(R (R Z2299 u47 47) u173 173),Z3199⟩,⟨Z660,Z1732,(R Z2434 u127 127),Z3645⟩,⟨Z830,(R u37 Z1879 37),Z2661,Z3961⟩⟩,⟨⟨⟨Z139,Z4105,Z139,Z139⟩,(R u85 Z1156 85),Z2058,Z2908⟩,⟨Z466,(R Z1524 u32 32),Z2336,(R u96 Z3306 96)⟩,⟨Z705,Z1763,(R Z2486 u108 108),Z3756⟩,⟨Z901,(R u37 Z1907 37),(R u37 (R u21 Z2710 21) 37),(R Z3983 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4007,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R u20 Z1011 20) u28 28) u148 148),(R u37 Z1971 37),Z2790⟩,⟨⟨Z291,Z4127,Z291,Z291⟩,(R u96 Z1228 96),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨(R u27 Z531 27),(R u96 (R u92 Z1637 92) 96),Z2365,Z3427⟩,⟨Z775,Z1809,Z2593,Z3904⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4044 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1073 85),Z2017,(R u63 Z2815 63)⟩,⟨⟨Z353,(R Z4145 u124 124),Z353,Z353⟩,(R u27 Z1353 27),Z2211,(R u121 Z3137 121)⟩,⟨(R u92 (R u76 Z605 76) 92),(R u101 (R u65 Z1692 65) 101),Z2381,Z3545⟩,⟨(R u96 Z811 96),Z1850,Z2649,Z3948⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4090,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1110 85),Z2046,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u1 Z420 1),(R u85 Z1490 85),(R u101 Z2311 101),Z3206⟩,⟨(R Z670 u69 69),Z1749,(R (R (R Z2457 u44 44) u47 47) u176 176),Z3663⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1889 101),(R u20 Z2665 20),Z3968⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4109,(R u20 Z153 20),(R u20 Z153 20)⟩,(R u85 Z1168 85),(R u57 Z2067 57),(R u57 Z2923 57)⟩,⟨Z478,(R u96 Z1540 96),Z2342,Z3318⟩,⟨Z720,Z1772,Z2511,Z3810⟩,⟨Z936,(R u37 Z1913 37),(R u101 (R u85 Z2736 85) 101),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4011 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1045 21),(R u101 Z1986 101),Z2794⟩,⟨⟨Z300,Z4131,Z300,Z300⟩,(R u57 Z1245 57),(R Z2165 u108 108),(R u121 Z2944 121)⟩,⟨(R u76 Z542 76),(R u96 (R u92 Z1645 92) 96),Z2369,Z3469⟩,⟨Z781,Z1814,(R (R Z2615 u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4048 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1078 21),Z2023,Z2829⟩,⟨⟨Z382,Z4150,Z382,Z382⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z2218 u108 108),Z3168⟩,⟨(R Z639 u5 5),Z1712,Z2415,Z3604⟩,⟨(R u96 (R u76 Z815 76) 96),(R Z1865 u108 108),Z2653,Z3952⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4095,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1131 21),Z2050,Z2888⟩,⟨(R u65 Z440 65),Z1506,(R u101 Z2320 101),Z3210⟩,⟨Z677,Z1753,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3670⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1894 101),Z2676,Z3972⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4114,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1182,(R u57 Z2080 57),(R u57 Z2927 57)⟩,⟨(R u76 Z486 76),Z1553,Z2346,Z3323⟩,⟨Z724,Z1782,Z2553,Z3820⟩,⟨(R u27 (R u20 Z945 20) 27),(R u101 Z1935 101),Z2753,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4036 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),(R u101 Z1996 101),Z2802⟩,⟨⟨Z333,Z4136,Z333,Z333⟩,(R (R Z1282 u90 90) u91 91),(R Z2169 u108 108),(R u121 Z2980 121)⟩,⟨Z551,(R u96 (R u92 Z1650 92) 96),Z2373,Z3475⟩,⟨(R (R Z800 u12 12) u32 32),Z1831,Z2641,Z3914⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1084 21),Z2029,Z2851⟩,⟨⟨Z402,Z4155,Z402,Z402⟩,Z1447,Z2222,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z650,Z1726,(R Z2429 u127 127),Z3637⟩,⟨(R u96 Z819 96),(R Z1869 u108 108),(R u20 Z2657 20),Z3956⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4099,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1142 21),Z2054,Z2902⟩,⟨(R u65 Z450 65),Z1518,Z2330,(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z686,Z1758,(R Z2482 u108 108),Z3703⟩,⟨(R u20 Z896 20),(R u101 Z1901 101),(R (R Z2697 u84 84) u124 124),Z3976⟩⟩,⟨⟨⟨Z180,Z4118,Z180,Z180⟩,(R u20 Z1195 20),(R u121 Z2100 121),(R u121 Z2931 121)⟩,⟨(R u76 Z498 76),(R u27 Z1570 27),Z2351,Z3351⟩,⟨Z754,Z1791,(R (R Z2565 u58 58) u178 178),Z3825⟩,⟨Z981,(R u101 Z1939 101),Z2767,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4004,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u20 Z995 20),(R u37 Z1959 37),Z2776⟩,⟨⟨Z284,Z4124,Z284,Z284⟩,Z1218,Z2135,(R u121 Z2936 121)⟩,⟨(R u27 Z524 27),(R (R Z1605 u91 91) u127 127),Z2359,Z3417⟩,⟨Z772,Z1800,Z2590,Z3897⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4041 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1066 85),Z2009,Z2812⟩,⟨⟨Z344,Z4142,Z344,Z344⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨(R u76 Z596 76),(R u37 (R u1 Z1672 1) 37),Z2378,Z3522⟩,⟨(R u76 Z808 76),Z1845,Z2646,Z3942⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4087,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1107 85),Z2043,Z2862⟩,⟨⟨(R u1 Z408 1),(R Z4162 u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1475 85),(R u101 Z2304 101),Z3201⟩,⟨(R Z666 u69 69),Z1734,Z2435,Z3649⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1880 37),(R u20 Z2662 20),Z3962⟩⟩,⟨⟨⟨Z141,Z4106,Z141,Z141⟩,(R u85 Z1158 85),Z2060,Z2909⟩,⟨Z469,(R u96 Z1529 96),Z2339,(R u96 Z3310 96)⟩,⟨Z715,Z1765,(R Z2487 u108 108),Z3769⟩,⟨Z903,(R u37 Z1908 37),(R u37 (R u21 Z2716 21) 37),(R Z3984 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4008,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R u20 Z1013 20) u28 28) u148 148),(R u37 Z1974 37),Z2791⟩,⟨⟨Z293,Z4128,Z293,Z293⟩,(R Z1231 u84 84),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨(R u27 Z532 27),(R u96 (R u92 Z1639 92) 96),Z2366,Z3430⟩,⟨Z776,Z1810,Z2594,Z3905⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4045 u90 90),(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 (R Z1075 u69 69) 85),Z2019,(R u63 Z2823 63)⟩,⟨⟨(R Z374 u136 136),Z4146,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u27 Z1355 27),Z2213,(R u121 Z3138 121)⟩,⟨(R (R u76 Z613 76) u108 108),(R u101 (R u65 Z1698 65) 101),Z2409,Z3598⟩,⟨Z812,Z1851,Z2650,Z3949⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4092,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1111 85),Z2047,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u1 Z421 1),(R u85 Z1493 85),(R u101 Z2313 101),Z3207⟩,⟨Z671,Z1750,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3665⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1890 101),(R u20 Z2666 20),Z3969⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4110,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u85 Z1169 85),(R u57 Z2070 57),(R u57 Z2924 57)⟩,⟨Z479,(R u96 Z1541 96),Z2343,Z3319⟩,⟨Z721,Z1773,(R u121 Z2516 121),Z3813⟩,⟨(R u27 (R u20 Z941 20) 27),(R u101 Z1932 101),(R u101 (R u85 Z2742 85) 101),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4012 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1046 21),(R u101 Z1987 101),Z2795⟩,⟨⟨(R Z326 u5 5),Z4133,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2166 u108 108),(R u121 Z2945 121)⟩,⟨(R u76 Z543 76),(R u96 Z1646 96),Z2370,Z3470⟩,⟨Z786,Z1817,(R (R Z2616 u59 59) u179 179),Z3909⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4079,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1080 21),Z2024,Z2838⟩,⟨⟨Z386,(R Z4151 u124 124),Z386,Z386⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2219 u108 108),Z3178⟩,⟨Z645,Z1723,Z2417,Z3613⟩,⟨(R u76 Z816 76),(R Z1866 u108 108),(R u20 Z2654 20),Z3953⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4096,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1133 21),Z2051,Z2889⟩,⟨(R u65 Z443 65),Z1507,(R u101 Z2322 101),(R u63 Z3226 63)⟩,⟨Z678,Z1754,Z2463,Z3690⟩,⟨Z883,(R u101 Z1895 101),Z2679,Z3973⟩⟩,⟨⟨⟨Z174,Z4115,Z174,Z174⟩,(R u20 Z1188 20),Z2086,(R u57 Z2928 57)⟩,⟨(R u76 Z489 76),(R u27 Z1565 27),Z2347,Z3325⟩,⟨Z727,Z1785,Z2560,Z3821⟩,⟨(R u20 Z946 20),(R u101 Z1936 101),Z2764,Z3996⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4037 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1061 85),(R u101 Z1997 101),Z2803⟩,⟨⟨Z334,Z4137,Z334,Z334⟩,Z1294,Z2170,(R u121 Z3039 121)⟩,⟨Z556,(R u96 (R u92 Z1651 92) 96),Z2374,Z3495⟩,⟨(R u76 Z804 76),(R (R Z1839 u44 44) u164 164),Z2642,(R Z3915 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1085 21),Z2030,(R Z2853 u127 127)⟩,⟨⟨Z403,(R Z4156 u124 124),Z403,Z403⟩,(R u21 Z1449 21),Z2276,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z651,Z1727,(R Z2431 u127 127),Z3639⟩,⟨(R u96 (R u76 Z820 76) 96),(R Z1870 u108 108),Z2658,Z3957⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4100,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1143 21),Z2055,Z2904⟩,⟨Z455,Z1519,Z2332,(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z687,Z1760,(R Z2483 u108 108),Z3742⟩,⟨(R u20 Z897 20),(R u101 (R Z1904 u69 69) 101),(R (R Z2698 u84 84) u124 124),Z3977⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4119,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u20 Z1201 20),(R u121 Z2102 121),(R u121 Z2932 121)⟩,⟨(R u76 Z500 76),(R u63 (R u27 Z1571 27) 63),Z2353,Z3352⟩,⟨Z761,Z1796,(R (R Z2566 u58 58) u178 178),Z3854⟩,⟨(R (R Z983 u84 84) u91 91),(R u101 Z1940 101),Z2768,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4005,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u20 Z1001 20),(R u37 Z1961 37),Z2777⟩,⟨⟨Z287,Z4125,Z287,Z287⟩,(R u96 Z1222 96),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨(R u27 Z528 27),(R u96 (R u92 Z1633 92) 96),Z2361,Z3424⟩,⟨Z773,Z1801,Z2591,Z3899⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4042 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1068 85),Z2011,Z2813⟩,⟨⟨Z346,Z4143,Z346,Z346⟩,(R (R Z1313 u58 58) u154 154),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u92 (R u76 Z597 76) 92),(R u37 (R u1 Z1677 1) 37),Z2379,Z3524⟩,⟨(R u96 (R u76 Z809 76) 96),Z1847,Z2647,(R Z3944 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4088,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1108 85),Z2044,Z2863⟩,⟨⟨(R u1 Z411 1),Z4163,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1481 85),(R u101 Z2307 101),Z3204⟩,⟨(R Z668 u69 69),Z1735,Z2450,Z3651⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1885 37),(R u20 Z2663 20),(R Z3964 u90 90)⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4107,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u85 Z1159 85),Z2061,Z2910⟩,⟨Z476,(R u96 Z1530 96),Z2340,(R (R Z3311 u124 124) u127 127)⟩,⟨Z718,Z1770,Z2488,Z3773⟩,⟨Z908,(R u37 Z1910 37),(R u37 (R u21 Z2719 21) 37),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4009,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R u20 Z1014 20) u28 28) u148 148),(R (R Z1983 u47 47) u167 167),Z2792⟩,⟨⟨(R Z296 u69 69),Z4129,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 (R u27 Z1239 27) 57),Z2161,(R u121 Z2942 121)⟩,⟨(R Z534 u12 12),(R u96 (R u92 Z1643 92) 96),Z2367,Z3446⟩,⟨Z777,Z1811,Z2606,Z3906⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4046 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,Z2020,(R u63 Z2824 63)⟩,⟨⟨(R Z377 u136 136),Z4148,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u27 Z1358 27),Z2214,Z3158⟩,⟨Z618,(R u101 (R u65 Z1703 65) 101),Z2412,Z3601⟩,⟨(R u96 Z813 96),Z1854,(R u20 Z2651 20),Z3950⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4093,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),Z2048,(R (R Z2884 u64 64) u184 184)⟩,⟨(R u65 Z434 65),Z1496,(R u101 Z2316 101),Z3208⟩,⟨Z672,Z1751,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3666⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1891 101),(R u20 Z2667 20),Z3970⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4111 u124 124),(R u20 Z160 20),(R u20 Z160 20)⟩,(R u85 Z1170 85),(R u57 Z2074 57),(R u57 Z2925 57)⟩,⟨(R Z480 u12 12),(R u96 Z1542 96),Z2344,Z3321⟩,⟨Z722,Z1774,Z2541,Z3816⟩,⟨(R u20 Z943 20),(R u101 Z1933 101),(R u101 (R u85 Z2745 85) 101),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4013,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1053 21),(R u101 Z1988 101),Z2796⟩,⟨⟨Z331,Z4134,Z331,Z331⟩,(R u57 (R u27 Z1251 27) 57),(R Z2167 u108 108),(R u121 Z2977 121)⟩,⟨(R u76 Z545 76),(R u96 Z1648 96),Z2371,Z3471⟩,⟨Z792,Z1818,(R (R Z2618 u59 59) u179 179),Z3910⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4080,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1081 21),Z2025,Z2839⟩,⟨⟨Z400,Z4152,Z400,Z400⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2220 u108 108),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z647,Z1724,Z2421,Z3632⟩,⟨(R u96 Z817 96),Z1867,Z2655,Z3954⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4097 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1140 21),Z2052,Z2897⟩,⟨(R u65 Z446 65),Z1510,Z2325,(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z683,Z1755,Z2475,Z3696⟩,⟨(R u20 Z894 20),(R u101 Z1896 101),Z2685,Z3974⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4116,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u20 Z1189 20),(R u121 Z2093 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z492,(R u63 (R u27 Z1566 27) 63),Z2348,Z3327⟩,⟨Z730,Z1787,(R (R Z2562 u58 58) u178 178),Z3823⟩,⟨(R u27 Z954 27),(R u101 Z1937 101),Z2765,Z3997⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4038 u90 90),Z35,Z35⟩,(R u85 Z1062 85),(R u101 Z1998 101),Z2804⟩,⟨⟨Z335,(R Z4138 u124 124),Z335,Z335⟩,Z1305,Z2185,Z3105⟩,⟨(R u76 Z592 76),(R u96 Z1656 96),Z2375,Z3517⟩,⟨Z805,(R (R Z1842 u44 44) u164 164),Z2643,Z3916⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),Z2031,(R Z2856 u127 127)⟩,⟨⟨Z404,(R Z4157 u124 124),Z404,Z404⟩,(R u21 Z1452 21),(R u37 Z2281 37),Z3193⟩,⟨Z656,Z1728,(R Z2432 u127 127),Z3641⟩,⟨(R u76 Z821 76),(R u37 Z1873 37),Z2659,(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4103,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1144 21),Z2056,Z2906⟩,⟨Z459,Z1520,Z2333,Z3304⟩,⟨Z690,Z1761,(R Z2484 u108 108),Z3746⟩,⟨(R u20 Z898 20),Z1905,(R (R Z2699 u84 84) u124 124),(R Z3978 u124 124)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4120,(R u76 Z185 76),(R u76 Z185 76)⟩,(R Z1206 u32 32),(R u121 Z2106 121),(R u121 Z2933 121)⟩,⟨Z503,(R u63 (R u27 Z1572 27) 63),Z2354,Z3385⟩,⟨Z763,Z1797,(R (R Z2567 u58 58) u178 178),Z3866⟩,⟨(R u20 Z990 20),(R u101 Z1941 101),Z2769,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R u20 Z1010 20) u28 28) u148 148),(R u37 Z1970 37),Z2778⟩,⟨⟨Z288,Z4126,Z288,Z288⟩,(R u96 Z1223 96),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨(R u27 Z529 27),(R u96 Z1636 96),Z2362,Z3425⟩,⟨Z774,Z1808,Z2592,(R Z3901 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4043 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1069 85),Z2016,(R u63 Z2814 63)⟩,⟨⟨(R Z349 u69 69),Z4144,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2209,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u92 (R u76 Z603 76) 92),(R u37 (R u1 Z1678 1) 37),Z2380,Z3525⟩,⟨(R u76 Z810 76),Z1848,Z2648,Z3947⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4089,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1109 85),Z2045,Z2875⟩,⟨⟨(R u1 Z415 1),(R Z4165 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1487 85),(R u101 Z2310 101),Z3205⟩,⟨(R Z669 u69 69),Z1737,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3661⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R Z1888 u5 5) 37),Z2664,Z3967⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4108,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u85 Z1167 85),Z2064,Z2911⟩,⟨Z477,Z1536,Z2341,Z3317⟩,⟨Z719,Z1771,(R u57 Z2490 57),Z3774⟩,⟨(R (R Z930 u84 84) u90 90),(R u37 Z1911 37),(R u37 (R u21 Z2720 21) 37),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4010,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R u20 Z1015 20) u28 28) u148 148),(R u101 Z1985 101),Z2793⟩,⟨⟨(R Z298 u69 69),(R Z4130 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1242 57),(R Z2164 u108 108),(R u121 Z2943 121)⟩,⟨(R u76 Z539 76),(R u96 (R u92 Z1644 92) 96),Z2368,Z3447⟩,⟨Z779,Z1813,Z2613,Z3907⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4047 u90 90) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),Z2022,(R u63 Z2826 63)⟩,⟨⟨Z380,Z4149,Z380,Z380⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2217 u108 108),Z3167⟩,⟨Z621,(R u101 (R u65 Z1704 65) 101),Z2413,Z3602⟩,⟨(R u76 Z814 76),Z1857,Z2652,Z3951⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4094,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1129,Z2049,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u65 Z437 65),Z1500,(R u101 Z2317 101),Z3209⟩,⟨Z674,Z1752,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3668⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1892 101),Z2674,Z3971⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4112,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1180,(R u57 Z2076 57),(R u57 Z2926 57)⟩,⟨(R Z481 u12 12),Z1546,Z2345,Z3322⟩,⟨Z723,Z1775,Z2548,Z3817⟩,⟨(R u27 (R u20 Z944 20) 27),(R u101 Z1934 101),(R u101 (R u85 Z2746 85) 101),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),Z2797⟩,⟨⟨Z332,Z4135,Z332,Z332⟩,(R u121 Z1280 121),Z2168,(R u121 Z2978 121)⟩,⟨(R u76 Z547 76),(R u96 (R u92 Z1649 92) 96),Z2372,Z3473⟩,⟨(R (R Z798 u12 12) u32 32),Z1822,(R (R Z2619 u59 59) u179 179),Z3913⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4081,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1083 21),Z2028,Z2842⟩,⟨⟨Z401,Z4154,Z401,Z401⟩,(R (R (R u27 Z1367 27) u59 59) u155 155),(R Z2221 u108 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z648,Z1725,Z2426,Z3635⟩,⟨Z818,(R Z1868 u108 108),(R u20 Z2656 20),Z3955⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4098 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1141 21),Z2053,Z2898⟩,⟨(R u65 Z449 65),Z1517,Z2329,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z684,Z1756,Z2476,Z3701⟩,⟨(R u20 Z895 20),(R u101 Z1898 101),(R (R Z2695 u84 84) u124 124),Z3975⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4117,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u20 Z1194 20),(R u121 Z2096 121),(R u121 Z2930 121)⟩,⟨(R u76 Z496 76),(R u63 Z1569 63),Z2349,Z3328⟩,⟨(R (R Z747 u47 47) u143 143),Z1788,(R (R Z2563 u58 58) u178 178),Z3824⟩,⟨(R u27 Z956 27),(R u101 Z1938 101),Z2766,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4039 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1064 85),(R u101 Z1999 101),Z2806⟩,⟨⟨Z336,Z4139,Z336,Z336⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u76 Z593 76),Z1659,Z2376,Z3519⟩,⟨(R u96 Z806 96),(R (R Z1843 u44 44) u164 164),Z2644,Z3940⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4085,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1105 85),Z2034,(R Z2858 u127 127)⟩,⟨⟨Z405,Z4158,Z405,Z405⟩,(R u21 Z1462 21),(R u37 Z2284 37),Z3198⟩,⟨Z657,Z1729,(R Z2433 u127 127),Z3644⟩,⟨(R u96 (R u76 Z822 76) 96),(R u37 Z1875 37),(R u20 Z2660 20),Z3959⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4104,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1154 u151 151),Z2057,Z2907⟩,⟨Z465,(R Z1521 u32 32),Z2335,(R u96 Z3305 96)⟩,⟨Z704,Z1762,Z2485,Z3749⟩,⟨(R u20 Z899 20),(R u37 Z1906 37),Z2700,Z3979⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4121 u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,(R u96 Z1216 96),Z2117,(R u121 Z2934 121)⟩,⟨(R Z510 u90 90),(R u96 Z1582 96),Z2356,Z3412⟩,⟨Z765,Z1798,Z2588,Z3868⟩,⟨(R u20 Z992 20),Z1957,Z2770,Z4002⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
