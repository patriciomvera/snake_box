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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116561655005256) (lf 57349) (lf 57349)) (lf 1925295) (lf 53331750363153) (lf 9445818464107209818288)) (node (lf 86321394720901) (lf 4161159206) (lf 1108003719927611542) (lf 3187075)) (node (lf 2080563219) (lf 1630403) (lf 712735) (lf 3178845)) (node (lf 123705863954589) (lf 114912455598217) (lf 7584161865) (lf 15771877406))) (node (node (node (lf 1089541) (lf 131955623329876) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 132506252353737) (lf 2023651)) (node (lf 113810124955783) (lf 9224227824150620029082) (lf 51133398294557) (lf 3326229)) (node (lf 10134659209) (lf 125907840344261) (lf 1859683) (lf 3252619)) (node (lf 303139) (lf 1695939) (lf 1925347) (lf 15033720928))) (node (node (node (lf 13221666949) (lf 15033368672) (lf 13221666949) (lf 13221666949)) (lf 16040452239) (lf 14698586323) (lf 1007707)) (node (lf 1543675923) (lf 16980091037) (lf 123709890977949) (lf 3326245)) (node (lf 981886983818403986) (lf 56630687899719) (lf 9003056068993060733092) (lf 131951059927056)) (node (lf 125905692565637) (lf 14027432077) (lf 132507057823917) (lf 13422362676))) (node (node (node (lf 7305658333200028598407) (lf 1925240) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 434227) (lf 1098999269653364932) (lf 9445872513900345131228)) (node (lf 46732801122323) (lf 2105535) (lf 9298167940976811344028) (lf 3227973)) (node (lf 4228128799) (lf 127008023044231) (lf 66527500755045) (lf 15771861020)) (node (lf 3288637449) (lf 14027448519) (lf 132507192058063) (lf 14362894422)))) (node (node (node (node (lf 286739) (lf 126457259802696) (lf 286739) (lf 286739)) (lf 3288703013) (lf 123709085573321) (lf 1007699)) (node (lf 112711552966797) (lf 34088216215574) (lf 761947) (lf 3260675)) (node (lf 5838725143) (lf 46734412161093) (lf 6510321745) (lf 3318163)) (node (lf 10805829777) (lf 1044945627757707400) (lf 132506789404873) (lf 426019))) (node (node (node (lf 1409392645) (lf 125358687682646) (lf 1409392645) (lf 1409392645)) (lf 1433647) (lf 8855446076609906966728) (lf 2056403)) (node (lf 1771031555610981269512) (lf 68723570860061) (lf 53332555767837) (lf 3326231)) (node (lf 1269787) (lf 125907571875973) (lf 1876069) (lf 86871082516496)) (node (lf 1351843) (lf 1925339) (lf 62129722662989) (lf 15436374118))) (node (node (node (lf 1543577607) (lf 15772450916) (lf 1543577607) (lf 1543577607)) (lf 7583703087) (lf 14698569875) (lf 1135045110511911098)) (node (lf 5570224147) (lf 4228341791) (lf 123709890928845) (lf 3260715)) (node (lf 51129237069845) (lf 56630687883271) (lf 61029808365607) (lf 10469269532)) (node (lf 6912598055) (lf 15906611405) (lf 139104127590573) (lf 15301640244))) (node (node (node (lf 4899020805) (lf 138554572243056) (lf 4899020805) (lf 4899020805)) (lf 417811) (lf 9003002017000365523092) (lf 9335178535360133824700)) (node (lf 46732801122309) (lf 2105533) (lf 6510305367) (lf 3162439)) (node (lf 855771900802187406) (lf 1646665) (lf 7584161895) (lf 10603487262)) (node (lf 57177826181128) (lf 13893165199) (lf 1080995317913600174) (lf 15302418532)))) (node (node (node (node (lf 1335429) (lf 13422755912) (lf 1335429) (lf 1335429)) (lf 7315234853) (lf 123709085573265) (lf 679987)) (node (lf 1171471) (lf 8254890043) (lf 14832853147) (lf 3178761)) (node (lf 14429642899) (lf 46734143692805) (lf 141302345474257) (lf 3342691)) (node (lf 1319069) (lf 745549) (lf 131957033566408) (lf 1597603))) (node (node (node (lf 9463472261) (lf 131955757547606) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 1728595) (lf 16980549861)) (node (lf 114908697059465) (lf 68723570745373) (lf 68725718556749) (lf 3178785)) (node (lf 102815008792731) (lf 125908377182341) (lf 59930162274341) (lf 13087408144)) (node (lf 1351717) (lf 6241787981) (lf 62129722466349) (lf 16107044899))) (node (node (node (lf 4765048839) (lf 15435915366) (lf 4765048839) (lf 4765048839)) (lf 7583703057) (lf 46734814781461) (lf 68727731888189)) (node (lf 10403111059) (lf 516143) (lf 123709890863261) (lf 3244337)) (node (lf 121506572230805) (lf 118211393167559) (lf 495453140528185382) (lf 13087506460)) (node (lf 6912598055) (lf 1695823) (lf 7584211047) (lf 16107044916))) (node (node (lf 13490004103) (lf 32988906012692) (lf 5839151127) (lf 1007679)) (node (lf 14295408787) (lf 2105505) (lf 6510272543) (lf 3342663)) (node (lf 53328528793629) (lf 468418346611163144) (lf 66528037642341) (lf 13087522846)) (node (lf 483375) (lf 53331750412361) (lf 508967238281003088) (lf 1597547)))) (node (node (node (node (lf 1597575) (lf 125358553464916) (lf 1597575) (lf 1597575)) (lf 11879686285) (lf 114912724066449) (lf 2007267)) (node (lf 96217938927759) (lf 12819341499) (lf 1810525) (lf 3244303)) (node (lf 118208171532435) (lf 97926090784102505085681668) (lf 140752589652128) (lf 3211631)) (node (lf 1319057) (lf 1695949) (lf 876643) (lf 14228414548))) (node (node (node (lf 10000375941) (lf 126458870415456) (lf 10000375941) (lf 10000375941)) (lf 7449600047) (lf 6107619411) (lf 2056315)) (node (lf 7674638256168252850316) (lf 16980091067) (lf 105180088500219139439820828) (lf 3326241)) (node (lf 120409073901723) (lf 8412670172895966150788) (lf 486445941139210276) (lf 123154966773776)) (node (lf 6778429477) (lf 7315628109) (lf 110016824881924623630434348) (lf 16912449571))) (node (node (node (lf 13355786375) (lf 138553901154406) (lf 13355786375) (lf 13355786375)) (lf 11879686289) (lf 46734747664404) (lf 68727664771132)) (node (lf 7748434236364146507923) (lf 12819226783) (lf 139103053717661) (lf 3277117)) (node (lf 8117414157133615939732) (lf 118210990497927) (lf 9076843046387410583718) (lf 123155772080156)) (node (lf 3288653861) (lf 647239) (lf 7584210991) (lf 13423370312))) (node (node (lf 13490069641) (lf 4228276263) (lf 118211661586583) (lf 17249050865)) (node (lf 14295408773) (lf 581699) (lf 6107619359) (lf 3293515)) (node (lf 1297089471455674396) (lf 110514274869385) (lf 8121032805) (lf 123155906297886)) (node (lf 1532077) (lf 62127843418185) (lf 132507192107217) (lf 983107))))) (node (node (node (node (node (lf 155653) (lf 117661166649416) (lf 155653) (lf 155653)) (lf 1532067) (lf 62127843385361) (lf 9445818464106941382832)) (node (lf 95118293082253) (lf 4161159190) (lf 135254360244374) (lf 3195139)) (node (lf 5838659603) (lf 1728707) (lf 647199) (lf 3277149)) (node (lf 10805829777) (lf 1044949476249747652) (lf 8121032777) (lf 131951999451166))) (node (node (node (lf 1409359877) (lf 14228062292) (lf 1409359877) (lf 1409359877)) (lf 12684992653) (lf 123709085524113) (lf 2023635)) (node (lf 113811198828687) (lf 1548349) (lf 68725718605853) (lf 3211543)) (node (lf 1237141) (lf 112713432342661) (lf 6913040483) (lf 3187075)) (node (lf 319523) (lf 1794255) (lf 2056427) (lf 15301640227))) (node (node (node (lf 13221798021) (lf 138553498501216) (lf 13221798021) (lf 13221798021)) (lf 8781505959783715618958) (lf 14295916691) (lf 1007675)) (node (lf 1812111379) (lf 139100905906333) (lf 139103053766869) (lf 3162411)) (node (lf 981886983952621714) (lf 47833655336967) (lf 9003074083391570215076) (lf 9664659472)) (node (lf 94569074278532) (lf 14832738501) (lf 139104396091597) (lf 14227767348))) (node (node (node (lf 1122313) (lf 16912449643) (lf 1122313) (lf 1122313)) (lf 3959857203) (lf 990909030104334484) (lf 9445872513900345131196)) (node (lf 29139004465157) (lf 17248542897) (lf 9298167940976811278492) (lf 3260741)) (node (lf 87421577519247) (lf 7896134315035445444742) (lf 7047274597) (lf 131951865233436)) (node (lf 26390829498376) (lf 16040730831) (lf 132507192058031) (lf 15033172035)))) (node (node (node (node (lf 9518817198302440767492) (lf 13422649416) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 132505178595529) (lf 1007667)) (node (lf 918828891648401540) (lf 1531963) (lf 745555) (lf 3293443)) (node (lf 5838659591) (lf 55530505183301) (lf 6510321697) (lf 3162467)) (node (lf 123705863954577) (lf 1044949476249747592) (lf 132506789388489) (lf 1335348))) (node (node (node (lf 2483200005) (lf 126458199326806) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 8265082710607389065360) (lf 1859795)) (node (lf 2951623176328392572936) (lf 33538661785629) (lf 68725987057741) (lf 3162395)) (node (lf 32437673631771) (lf 125908377247941) (lf 59930162520133) (lf 10939924496)) (node (lf 1368227) (lf 1053962173398220994) (lf 62129722662957) (lf 1925155))) (node (node (node (lf 4764803079) (lf 131956697071716) (lf 4764803079) (lf 4764803079)) (lf 62125695688721) (lf 1744981) (lf 2072701)) (node (lf 3025491222364862709779) (lf 516155) (lf 139103322218709) (lf 3309867)) (node (lf 51131384569883) (lf 98530627489893313900199942) (lf 495453140528414790) (lf 10940022812)) (node (lf 319495) (lf 14832738445) (lf 8855504637150434525356) (lf 15435874356))) (node (node (node (lf 4899086345) (lf 16912449656) (lf 4899086345) (lf 4899086345)) (lf 102266595197074) (lf 1098999269653250196) (lf 9445872510601273245884)) (node (lf 10182836931262867980292) (lf 17248526497) (lf 794715) (lf 3211591)) (node (lf 855771900802154638) (lf 44535120437257) (lf 66527500755017) (lf 10940039198)) (node (lf 57177826164744) (lf 16040714383) (lf 1076488969238724782) (lf 15435874371)))) (node (node (node (node (lf 1597573) (lf 138551887888456) (lf 1597573) (lf 1597573)) (lf 4094009357) (lf 132505178595473) (lf 67076786634802)) (node (lf 9961593105864873598982) (lf 4228341811) (lf 14698569883) (lf 3211529)) (node (lf 10671546503) (lf 55530236715013) (lf 123709890896033) (lf 3178861)) (node (lf 15100813469) (lf 745551) (lf 1925227) (lf 13422362659))) (node (node (node (lf 10000343173) (lf 14362280022) (lf 10000343173) (lf 10000343173)) (lf 3154436111) (lf 5839167571) (lf 16980549845)) (node (lf 6493974569610265067656) (lf 11658617006051033448476) (lf 51132995575837) (lf 3211553)) (node (lf 120407194837147) (lf 7822338331541218279556) (lf 486445941139456068) (lf 109960827043856)) (node (lf 3557138469) (lf 7315529805) (lf 68726792429645) (lf 16107462768))) (node (node (node (lf 9597689991) (lf 15772467302) (lf 9597689991) (lf 9597689991)) (lf 11216124826914795126800) (lf 51132995510293) (lf 68726792364093)) (node (lf 12013723795) (lf 516127) (lf 139103322218653) (lf 3260721)) (node (lf 121506572181645) (lf 127007486189767) (lf 9076870068535266394310) (lf 109961632350236)) (node (lf 6912532487) (lf 5436465223) (lf 62129856897103) (lf 983092))) (node (node (lf 9731907717) (lf 29140413874196) (lf 47834326425623) (lf 909375)) (node (lf 117108525670547) (lf 1153025970829394080) (lf 794703) (lf 3162443)) (node (lf 53328528793617) (lf 468418346611146760) (lf 62129454227529) (lf 109961766567966)) (node (lf 10994736881380318609442) (lf 62127843434569) (lf 508967238281003056) (lf 1925315)))) (node (node (node (node (lf 1335443) (lf 126458065109076) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 132506252353741) (lf 2007251)) (node (lf 113810124972175) (lf 12685107355) (lf 53332555817045) (lf 3178773)) (node (lf 118208171532423) (lf 97926681079912863791333380) (lf 1153045214430625952) (lf 3285391)) (node (lf 15100813457) (lf 1679555) (lf 1007723) (lf 14362001443))) (node (node (node (lf 11074117765) (lf 15033262176) (lf 11074117765) (lf 11074117765)) (lf 4058562945784431820814) (lf 5839151123) (lf 1024123)) (node (lf 7674638256168252850312) (lf 139100906021021) (lf 105181121531399715726917660) (lf 3195173)) (node (lf 837756402579759250) (lf 1630279) (lf 9003074085041039229124) (lf 125353990062096)) (node (lf 6778298373) (lf 14027432133) (lf 110016824868412175078228012) (lf 16912769148))) (node (node (node (lf 13355835527) (lf 16107044971) (lf 13355835527) (lf 13355835527)) (lf 16174686381) (lf 50583239688212) (lf 563017030879117372)) (node (lf 1220629) (lf 105015844126878) (lf 139103053652125) (lf 3326269)) (node (lf 8117414157133615890572) (lf 127007083520135) (lf 9076870067985174806694) (lf 125354795368476)) (node (lf 2617548809) (lf 7449731143) (lf 7449927759) (lf 14227767363))) (node (node (lf 900799099506311300) (lf 4228276247) (lf 135254360342726) (lf 17249050849)) (node (lf 117108525670533) (lf 680003) (lf 745503) (lf 3342667)) (node (lf 10805829789) (lf 128107132035271) (lf 7047258185) (lf 125354929586206)) (node (lf 1925293) (lf 44535388905489) (lf 9445818464107210014928) (lf 1597560))))) (node (node (node (node (node (lf 286725) (lf 123158724870216) (lf 286725) (lf 286725)) (lf 1925307) (lf 62128917192721) (lf 9445818463007429755056)) (node (lf 112710479126669) (lf 3355754518) (lf 1108003719927611542) (lf 3227907)) (node (lf 2080563207) (lf 1859779) (lf 12913153246644708950046) (lf 3342685)) (node (lf 1319071) (lf 936859236700815496) (lf 132506789404901) (lf 10604183582))) (node (node (node (lf 2483101701) (lf 138552693194836) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 132505178546321) (lf 2023603)) (node (lf 927837190414786694) (lf 33539064504349) (lf 53332555767885) (lf 3227927)) (node (lf 10805764233) (lf 125908377215173) (lf 106993846205060452603936802) (lf 3219847)) (node (lf 417827) (lf 1925327) (lf 1941613) (lf 15302156388))) (node (node (node (lf 7231862348606289805445) (lf 126459138850916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1450033) (lf 14698602707) (lf 16980599003)) (node (lf 5570207763) (lf 1135011022429847708) (lf 121510733455517) (lf 3195179)) (node (lf 1286173) (lf 56629748359175) (lf 9003074085041038983332) (lf 138548129792016)) (node (lf 1368103) (lf 15906480325) (lf 139104396091565) (lf 14362001460))) (node (node (node (lf 1140924423) (lf 16913358972) (lf 1140924423) (lf 1140924423)) (lf 3557187603) (lf 1098999269653364884) (lf 9445872513900345000124)) (node (lf 46731190509573) (lf 1548465) (lf 9298154428528259072156) (lf 3293509)) (node (lf 720663361889681550) (lf 8486430125394151096454) (lf 66528037642343) (lf 10469965852)) (node (lf 57177826181156) (lf 14027448463) (lf 132507191861423) (lf 15033983072)))) (node (node (node (node (lf 1106053) (lf 15772221512) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 114912858284177) (lf 811091)) (node (lf 918828892453732493) (lf 4228358203) (lf 14832853203) (lf 3326211)) (node (lf 10256777031044682629126) (lf 42336097181701) (lf 6510223393) (lf 3228003)) (node (lf 15100813471) (lf 1044949476249731208) (lf 131957033582820) (lf 1597475))) (node (node (node (lf 4630683653) (lf 14362173526) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 8855378520966094717072) (lf 1859763)) (node (lf 2951695242168969052172) (lf 68723570810925) (lf 53332555702301) (lf 3277083)) (node (lf 10404368998033204142098) (lf 117111747289221) (lf 59930162520101) (lf 9664102416)) (node (lf 1466531) (lf 1679437) (lf 68727060930637) (lf 1335403))) (node (node (node (lf 2617434119) (lf 15301804132) (lf 2617434119) (lf 2617434119)) (lf 3288702993) (lf 51132995625029) (lf 68727732019293)) (node (lf 10134659219) (lf 4228341791) (lf 123709890928797) (lf 3326251)) (node (lf 33537319477269) (lf 98531217785703672605851654) (lf 495453140528414758) (lf 10469408796)) (node (lf 843815) (lf 15906480269) (lf 9298240007368015970476) (lf 876596))) (node (node (lf 9740205138888510980100) (lf 33538661720085) (lf 1761367) (lf 1007727)) (node (lf 10182981046450943836164) (lf 1450145) (lf 6510272591) (lf 3227975)) (node (lf 855771350710796430) (lf 468418346611163204) (lf 8121032807) (lf 10603626526)) (node (lf 385069) (lf 1071971074416623758) (lf 1974385) (lf 15436636262)))) (node (node (node (node (lf 1204359) (lf 117661971955796) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 123709085556937) (lf 2023669)) (node (lf 87420906365063) (lf 8254906427) (lf 16846119067) (lf 3244301)) (node (lf 14429708439) (lf 55531042086981) (lf 140752589652176) (lf 3309933)) (node (lf 10805813393) (lf 876635) (lf 893035) (lf 13423108168))) (node (node (node (lf 11074084997) (lf 138552827412566) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 6107603027) (lf 16443547861)) (node (lf 7674566190327676371080) (lf 11658900734477227884572) (lf 68725718556701) (lf 3244321)) (node (lf 120407060603027) (lf 8412634141899923931268) (lf 486445941139456036) (lf 116557896908816)) (node (lf 6778363941) (lf 6241755205) (lf 68726792429613) (lf 983075))) (node (node (node (lf 10134560903) (lf 131956831289446) (lf 10134560903) (lf 10134560903)) (lf 11879702673) (lf 50583239802948) (lf 68727664902236)) (node (lf 12013756563) (lf 4228243487) (lf 139103053717709) (lf 3178813)) (node (lf 6936696433977169445004) (lf 113812943986823) (lf 9076870068535266394278) (lf 116558702215196)) (node (lf 95668720124038) (lf 663631) (lf 62129856897071) (lf 16912449588))) (node (node (lf 110510650499205) (lf 270245118056103956) (lf 5839052823) (lf 8188182590)) (node (lf 10537312389) (lf 1597507) (lf 794655) (lf 3195211)) (node (lf 53328528777233) (lf 114912455614661) (lf 7584161893) (lf 116558836432926)) (node (lf 1433773) (lf 62128917192783) (lf 508967238012370992) (lf 16107044931)))) (node (node (node (node (lf 1597587) (lf 14227955796) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 123709085556881) (lf 2007219)) (node (lf 113811198713999) (lf 12819325083) (lf 68725987057755) (lf 3227925)) (node (lf 963857191810515078) (lf 97926681115943859833552900) (lf 140752589553824) (lf 3309935)) (node (lf 1843361) (lf 1794253) (lf 1941739) (lf 14362632278))) (node (node (node (lf 13221601413) (lf 15772418144) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 102157552558725185994768402) (lf 8389615707)) (node (lf 7674638256168252833928) (lf 12684992669) (lf 123709890978005) (lf 3227941)) (node (lf 981871590655615122) (lf 47834058006599) (lf 9003074085041039229092) (lf 126453501706256)) (node (lf 55528894275589) (lf 14832771277) (lf 139104396091621) (lf 548916))) (node (node (node (lf 13355901063) (lf 16108052592) (lf 13355901063) (lf 13355901063)) (lf 16174686353) (lf 121510330785941) (lf 68726725247036)) (node (lf 29139004465171) (lf 17248542909) (lf 9298167940976811344076) (lf 3350935)) (node (lf 1302559) (lf 127008023109831) (lf 1908841) (lf 126454307012636)) (node (lf 7046750245) (lf 909391) (lf 7449927727) (lf 14228676692))) (node (node (lf 1155085) (lf 3422871575) (lf 118211594469526) (lf 17248952545)) (node (lf 954848892909928580) (lf 811075) (lf 712783) (lf 3211601)) (node (lf 88521357631633) (lf 114912455614601) (lf 66528037642313) (lf 126454441230366)) (node (lf 1433763) (lf 62128917192781) (lf 9445818464107210014896) (lf 16912449603))))) (node (node (node (node (node (lf 155655) (lf 125357748158536) (lf 155655) (lf 155655)) (lf 1053944579064430754) (lf 101553310987325458780586000) (lf 1007715)) (node (lf 112710479093893) (lf 4161060886) (lf 1794139) (lf 3252619)) (node (lf 47830836371463) (lf 1613893) (lf 1843297) (lf 3211615)) (node (lf 15100813471) (lf 8560226109437932765320) (lf 128108608659657) (lf 138549069316126))) (node (node (node (lf 4630585349) (lf 123159664394326) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 132506252353681) (lf 2056419)) (node (lf 1187857) (lf 68723570860085) (lf 68725987057749) (lf 3277079)) (node (lf 87970997764232) (lf 117111478853765) (lf 15504023779) (lf 85771570872336)) (node (lf 811043) (lf 1794243) (lf 68727060930661) (lf 15435874339))) (node (node (node (lf 1105927) (lf 15301697636) (lf 1105927) (lf 1105927)) (lf 3288719377) (lf 14430134419) (lf 16980598971)) (node (lf 1812127763) (lf 1564735) (lf 139103053766813) (lf 3244331)) (node (lf 18143888236565) (lf 56630687948871) (lf 1892455) (lf 86871887822876)) (node (lf 385063) (lf 13758931085) (lf 139104127590605) (lf 15033172020))) (node (node (node (lf 4899020807) (lf 16107110512) (lf 4899020807) (lf 4899020807)) (lf 483379) (lf 1098995421161226388) (lf 9445872513899808129212)) (node (lf 46732801187861) (lf 1548449) (lf 9298167940976408625308) (lf 3342661)) (node (lf 855771900802187414) (lf 8486466157489704943750) (lf 62129454243913) (lf 138548935098396)) (node (lf 57177155076104) (lf 16040714439) (lf 1080995317913796814) (lf 15301640259)))) (node (node (node (node (lf 1204357) (lf 131954818023496) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 132506252353743) (lf 811059)) (node (lf 918828892453707908) (lf 4094124083) (lf 16846135515) (lf 3350935)) (node (lf 10671546515) (lf 55531042054213) (lf 53332488618016) (lf 3309923)) (node (lf 10805813393) (lf 647245) (lf 131957033582792) (lf 1335363))) (node (node (node (lf 4630814725) (lf 15772336214) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 8855446076609906966672) (lf 9224480056518695862450)) (node (lf 114908697059469) (lf 68723570810909) (lf 68725987057693) (lf 3326235)) (node (lf 87421711769747) (lf 125907840311429) (lf 55531981545509) (lf 9664225296)) (node (lf 1859747) (lf 5436448837) (lf 68727060930605) (lf 1925283))) (node (node (node (lf 4764917767) (lf 138553766936676) (lf 4764917767) (lf 4764917767)) (lf 7583703085) (lf 51132995624981) (lf 68727732019261)) (node (lf 10403094675) (lf 4228243487) (lf 139103322218701) (lf 3178801)) (node (lf 33537050976269) (lf 98531217821735768159698950) (lf 468430992672604198) (lf 10469531676)) (node (lf 6912532487) (lf 8707854109071898083468) (lf 1957999) (lf 1925172))) (node (node (lf 9731907719) (lf 32988906012708) (lf 5839151175) (lf 8255299647)) (node (lf 10537312403) (lf 2105521) (lf 794711) (lf 3293511)) (node (lf 1318945) (lf 468414498119122952) (lf 7047274569) (lf 10603749406)) (node (lf 483373) (lf 1712209) (lf 62129856946257) (lf 1925187)))) (node (node (node (node (lf 1335431) (lf 123159530176596) (lf 1335431) (lf 1335431)) (lf 11879686309) (lf 132505178579145) (lf 2056437)) (node (lf 113809185431687) (lf 4501284810151336230938) (lf 1126020867820241050) (lf 3211535)) (node (lf 14429642887) (lf 55531042021381) (lf 123709823778976) (lf 3342701)) (node (lf 15100813469) (lf 12175328519692063703106) (lf 909419) (lf 14227767331))) (node (node (node (lf 13221568645) (lf 125359358771296) (lf 13221568645) (lf 13221568645)) (lf 4228243471) (lf 5704933395) (lf 16577781975)) (node (lf 7674638247921714299016) (lf 12685107357) (lf 68725718491165) (lf 3293473)) (node (lf 120407194820755) (lf 8412670170696942895236) (lf 468429893160960036) (lf 117657408552976)) (node (lf 3557072901) (lf 7315497029) (lf 110016382146554406048989228) (lf 1335416))) (node (node (node (lf 11208302727) (lf 15436021862) (lf 11208302727) (lf 11208302727)) (lf 16174686383) (lf 50583239802900) (lf 68727664902204)) (node (lf 14161240211) (lf 12819325087) (lf 121510330736797) (lf 3244349)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 8781695141208057757862) (lf 117658213859356)) (node (lf 126455045701766) (lf 7449747535) (lf 7584211023) (lf 13422362691))) (node (node (lf 13490004101) (lf 32988905898004) (lf 47834259308566) (lf 141304224686305)) (node (lf 14295474325) (lf 565315) (lf 745559) (lf 3244363)) (node (lf 1297054836638056464) (lf 128106595147973) (lf 66527500738633) (lf 117658348077086)) (node (lf 1417379) (lf 53331750395977) (lf 508966138500743216) (lf 16107724912)))) (node (node (node (node (lf 873787397950718084) (lf 15772319828) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 132505178579089) (lf 2056439)) (node (lf 96217938911367) (lf 12550824091) (lf 68725718605909) (lf 3277077)) (node (lf 10805764245) (lf 117111747322053) (lf 1153045214430625952) (lf 3342703)) (node (lf 1335331) (lf 1925325) (lf 1958123) (lf 15033172003))) (node (node (node (lf 11074183301) (lf 131956428636256) (lf 11074183301) (lf 11074183301)) (lf 12819226767) (lf 14430150867) (lf 8389615675)) (node (lf 1204243) (lf 16980091053) (lf 139103322218715) (lf 3309861)) (node (lf 981886983952629915) (lf 43435608825863) (lf 8707908163813707907236) (lf 15771762704)) (node (lf 88255274414894044026257412) (lf 15906513101) (lf 132507057823949) (lf 1597492))) (node (node (node (lf 13356032135) (lf 983147) (lf 13356032135) (lf 13356032135)) (lf 1080961229026328720) (lf 121510330671253) (lf 139104127525053)) (node (lf 46731190509587) (lf 1564849) (lf 8265136760400524181660) (lf 3178821)) (node (lf 2214846487) (lf 118211393151111) (lf 62129454243941) (lf 10469859356)) (node (lf 3288653833) (lf 647183) (lf 110620845065368920025317422) (lf 14362001475))) (node (node (lf 9887797121271134789636) (lf 4228177943) (lf 135254360342678) (lf 3162371)) (node (lf 1237015) (lf 1614019) (lf 5839118367) (lf 3277139)) (node (lf 10805829789) (lf 128106595147913) (lf 8121098345) (lf 10604077086)) (node (lf 1532079) (lf 62128917192777) (lf 8892402629997261095088) (lf 16913031292))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21b632a860908a9 0x169c18785730a71 0x21c61e3808a90df 0x199e33586170ccd) (w 0x19ae2a7860f0509 0x14fe29f86190a89 0x7cc16881c70501 0x2c34286870d8e)) (q (w 0x90612080a48a8b 0x2da439c5d10ce9 0x25e1d5808f012e 0x11942de80410669) (w 0x18cc322866108c2 0xa6c0a140b78882 0x118a43ac15702b6 0x1192231c46b0c36))) (q (q (w 0x984141446b8c52 0x115a43cc10910ef 0x44c00f487b8866 0x42423b487d821e) (w 0x11f4311848290ff 0x119a241c35108fb 0x16f43e44881864e 0x2062441c7d10faa)) (q (w 0x221641088250b7a 0x81a443c61f0cc1 0x152a16bc2d705b2 0x6343c248898a46) (w 0x1c9437a488b9082 0x6740c28778911b 0x22462b285f4911f 0x1562449c60d0a6d)))) (q (q (q (w 0xd5c240489586ae 0x226618f8460912f 0x1d1a44dc35908f9 0x1a8c086489d8322) (w 0x8dc1198280913f 0x8de18f84628467 0x147a450c17b02c9 0x98413948a38842)) (q (w 0x229e2de8666914b 0x1be2454c6331045 0x7cc1cb86cb0e12 0x22b61ac801e9157) (w 0x1b360f9868f0d99 0x81a457c60f0a6d 0x5ec09348b18c8e 0x1a9639086a49167))) (q (q (w 0x22d63a680f70f85 0x22de26c863308c9 0x22e61c483bb0715 0x7a354c68f0d51) (w 0x199a3fdc7b70ff6 0x1f1a2e1c4db0b86 0xc0445648bb833a 0x22f60ce8816915b)) (q (w 0x199a45fc19d104d 0x10cc22c48c18b4a 0x231632284969187 0x7ca463c5bd0bf9) (w 0x124428c46cb8d96 0x112409a84969193 0x1dac3b8801e826b 0x45408b81110893))))) (q (q (q (q (w 0x1f8443e87768ee3 0x1dd2465c7710f3a 0x21f63ee879910fa 0x23361ae83531005) (w 0x8da467c4af0cb1 0x1e409348d189ae 0x2356198846691a7 0xdb246bc3250a81)) (q (w 0x1c8434248d9860e 0x237600586c711b7 0x14ec2a082210b99 0x2c46d86f691bf) (w 0x98413748db872e 0x238e39086f691c3 0x125a472c6070a69 0x14ea473c133098e))) (q (q (w 0x98414048e98b8e 0xaec161820691d7 0xb0e347868c8577 0x1154346c60d0a65) (w 0x23b60dc81e48d1f 0x18ec32a48ef8aea 0x23ce322862e91e3 0x12a447ac0e708ad)) (q (w 0x23e6187845491ef 0x1a1634386850015 0x1a1e139861108ad 0x1f2247dc13102cd) (w 0x195247ec7c1061e 0x16041b848ff876e 0x23740f9490187fe 0x240e1ff836c91bb)))) (q (q (q (w 0xa02363c6c703e5 0x182432a49058c1e 0x181c299490788ae 0x1bde37b83969213) (w 0x242e22a86090cb1 0x2436187857306d9 0x1cca06ac0d504d5 0x56a135c3ff080a)) (q (w 0x129422a490f8102 0x1a0433f800a9223 0x1a0609781668cff 0x1152489c4a908ad) (w 0x9841424915860e 0x36c24c8464922f 0x246e16987829233 0x56248ec61108ed))) (q (q (w 0x182c32c491f825e 0x1aaa491c2711243 0xcc423146ab8e46 0x249e3058270924b) (w 0xf4494c0730169 0x24b626c84649257 0x9c2497c13302b1 0xdc2498c2af01ce)) (q (w 0x169c32a493380c6 0x24de21f847e926b 0x24e62d782ad0cad 0x1c1e1cb888d0e0d) (w 0x14f2446c0811251 0x118a494c541078a 0xf8428b493b860e 0x24fe2d285f2927b)))))) (q (q (q (q (q (w 0x14d24a0c43f08cd 0x21ea4a1c2730c1e 0x115a4a2c0e7096a 0x10842c64947896a) (w 0x11ea2c6c3850712 0xaf41034949888a 0xf9c2f442b7856e 0x176c2ee88aa9297)) (q (w 0x253e306854e929b 0x17444a8c1cd0aa1 0x2556248814092a7 0x255e26784150a3d) (w 0x14724acc5a50cc5 0x134428f495b881e 0x257e260851892bb 0x118a4b0c5a70cad))) (q (q (w 0x100c1b949638932 0x19624b3c06b12cb 0x253c23b49698c76 0x25ae09882a0929f) (w 0x25b62c1856d1011 0x25be04780b900f5 0x15624b8c5bd0cc5 0x156c2c7497380b2)) (q (w 0x25de183837292eb 0x2a4bcc6370ab5 0x18dc2ac42c38586 0xdca4bdc5270b0a) (w 0x15e4425497d80d6 0x2640b5497f8afe 0x260e2e885f49303 0x148c2a649858806)))) (q (q (q (w 0x26261ad838a930f 0x476007800d0239 0x153a4c5c5d10be5 0x944410498d8a46) (w 0x16241c547358e6a 0x944399498f8842 0x132c2324991901e 0xafc15c82069327)) (q (w 0x265e0738946932b 0xb160fa81ff0589 0x119a4ccc5270aa5 0x18ec33a499b806e) (w 0x263e1ad898e933b 0xc6c1cb88e30dc1 0x160c2bf880e91c7 0x26863138542933f))) (q (q (w 0xc3c42749a38cc2 0xfac12049a59026 0xfae01e88708483 0x19220ebc1ab03ad) (w 0x167c2f546498b46 0x179e2cf85e68bd7 0xd921b3c30106cd 0xc041b143658602)) (q (w 0xce617f833886c7 0xcd2199c2ff0665 0xbfc19b433585fe 0x7560d581d4866f) (w 0x172a2f4c59f0bd1 0x16742e645cb8b3a 0x70e0d481c28b9b 0x252a06ac29f01a9))))) (q (q (q (q (w 0x16542dd429f8b3e 0x16e62ca85b88b77 0x10f22dbc5950b6d 0xbdc18e443d85f6) (w 0xc6e17b831a863b 0xd3a1a5c2f90695 0xbe41a6434f85f2 0xc6617b8318869b)) (q (w 0x14922efc5970bbd 0x6840df45258b32 0x21c631a88d6837f 0x268a446c18f1119) (w 0xe9c05b48d78c62 0x252e2cb894c816f 0x25a2b3c5671309 0x15a44a940978032))) (q (q (w 0x15160d08544929b 0x2a345c68b0015 0x1a2400546838d06 0x1a2636181f28017) (w 0x7ca361c6c503e5 0x1bcc1cb41f38d92 0x1b2637a83968d8b 0xe5a379c6f9072d)) (q (w 0x1bfc21e43978df6 0x1bd63868524887b 0x149237cc7110a49 0x1c2c29246fb8e1e) (w 0x1ba639186e88a4b 0x1b12344c7230d11 0x1c8c29246c58e46 0x1aee39286ba8a4b)))) (q (q (q (w 0x1b0a341c7250d05 0x1c9436446c38e4a 0x1a76390869c8d93 0x1b8235ec7210d79) (w 0x1c8437646e18e42 0x1bd639086f48ddb 0x1b4a371c71b0dc5 0x1c6c00546d38e36)) (q (w 0x7ce38d81f28017 0x1b9235bc7090d6d 0x1c2437746e58e12 0x1a2e384868a8ddf) (w 0x1b02379c7090de5 0x1b7435746c18dba 0x1a8636e86a08d5f 0x1ae236dc6dd0db5))) (q (q (w 0x1fcc00f46b98dba 0xe861d0801e8dbb 0x7a181c303003d 0x1e3400f42ff85fe) (w 0x1c263f8801e8dff 0x7a17ac2f5003d 0xc1400f43018602 0xe6e1cd801e860b)) (q (w 0x7a1d3c3a7003d 0x1f6400f470b8fd2 0x1c3e3ee801e8e1b 0x7a388c7ff003d) (w 0x1f8400f471b8fee 0x1c8e3f6801e8e43 0x7a392c7e5003d 0x1cc400f478d8f7e))))))) (q (q (q (q (q (q (w 0x7e3a8801e8e63 0xeaa00ec01d0755 0x4c1d547518f22 0x6600c83aa8027) (w 0x1b721d5c7af0ea1 0x6b406a46dd8f5e 0x1bfe0cf86fe81ab 0xbd2384c7ad0e11)) (q (w 0x6bc18242f58f1e 0x1be60d386f8860b 0x149237dc1a70df5 0x69c37a4525834e) (w 0x1c2e3d2870a8deb 0x1c3a386c7950e19 0x1eec388470f8f32 0x1c6e3d9871a8e23))) (q (q (w 0x1c8a390c79d0e41 0x1e8439247238f52 0x1d463c5878c8e4b 0x7a395c72b0e61) (w 0xe7405b401f8e96 0x1cc62c08966816f 0x250a04bc00d012d 0x16942a1478d8372)) (q (w 0x119c24c862b0cba 0x14e23c8c63508c6 0x22bc13747bf8372 0x1c44c747d98372) (w 0x110c19383028fbb 0x18cc265846508c6 0x160c2bc88068fc3 0x99413188dc8fcb)))) (q (q (q (w 0x9dc13881b70fd3 0x162c192838c8fdb 0x743fd47f18842 0x1fce43080130032) (w 0x162c21083290719 0x1ffe08482828fef 0x22be2e582250cc9 0x9c243cc2d310f1)) (q (w 0xd043e5494384c2 0x17443e549678f82 0x15c43e449858fa2 0x22bc330498f8fa2) (w 0x15f420185f6915f 0x269e0dc826e9347 0xc624d4c9610c16 0x181c32a49ab8dbe))) (q (q (w 0x10d446d49ad8a6a 0xffc1b948db886e 0x199410d88b0935f 0x73c46e421b8cce) (w 0xb4c3ba48b18392 0x17440e6854c9363 0xff41cb49b38a46 0x31c09649b587ea)) (q (w 0x26de3148480818f 0x17ca4dcc1cd130d 0x7924ddc5950b2e 0x239a4dec1a30342) (w 0x362473c645088a 0x156a4dfc4470232 0x1c542dd49c186ae 0xedc22d49c38de6))))) (q (q (q (q (w 0x271e1348282938b 0x23024e4c49b08a9 0x184414149cb8932 0x273e2958612939b) (w 0x148c4e8c1cd0a9d 0x27561aa838493a7 0xa024ebc4d51131 0x72c14249d98c16)) (q (w 0x148c2e8854a93b7 0x4c20680bc93bb 0x143a4efc08100ea 0x165c2f849e187fa) (w 0x14d43d149e38b2a 0x1d724f2c1a1034e 0x17c24f3c75306ae 0x5fc39449e98ba2))) (q (q (w 0x46c44d49eb832a 0x27be31d896093db 0x1a244f8c6d50565 0x197432a859b0522) (w 0x27d616382f293e7 0x27de1e3803d0669 0xa1a4fcc59b0ca9 0x18fc32c49fb859e)) (q (w 0x1fea4ffc2a913fb 0x19d2500c1190236 0x1152501c22d045e 0x16e2502c2fb05ee) (w 0x16e62ca86c50e26 0x8b411589d91405 0x94c34486ce93b3 0x281e1ab847a8d9f)))) (q (q (q (w 0x166429a4a098c6e 0x283611682809417 0x79a4fcc59513f1 0x1a3a507c1a30342) (w 0x1952508c5b3062a 0x284e2d983af1212 0x14d250ac04f0a9d 0xf742a54a178a46)) (q (w 0x13450a4a1987b2 0x286e1d78318942b 0x14e250ec5230a65 0x1fd250fc3b50772) (w 0x1192510c7fd0cf2 0xee42994a23887e 0x289e1ab8552944b 0x282a514c5b50a71))) (q (q (w 0x82c32b4a0b8b2a 0x195a516c5b51457 0x10c17f49099212 0x28c63298538945f) (w 0x28b62da88e51459 0x1c2a519c02b03cd 0x28d6009801d0032 0x28ba51bc43f112d)) (q (w 0x3fc23e4a2f8352 0xebc1d9868e9473 0x28f619d847c9477 0x16642994a3f81fe) (w 0x190c33a4a418b2a 0x291629085369487 0x104c2f0835d07d9 0x741804a478136)))))) (q (q (q (q (q (w 0xebc1d9886c9493 0x1bcc38a85b69497 0x1bda527c215149b 0x1962528c34f0dda) (w 0x643904a538c7a 0x2956417801d0026 0x11f252bc43508a9 0x148c29b4a019402)) (q (w 0x9740c482f294b3 0x26e41ed854e94b7 0x29760e685230ac6 0xe2a504c43f1411) (w 0x1fca52fc58906ae 0x198a530c40b082e 0x645174a638c8e 0x13cc27586f294cb))) (q (q (w 0x13cc27586f694cf 0x272621a89c894d3 0x81a535c3e10851 0xd3a12dc25b04ae) (w 0x169c3474a6d8dd6 0xd645244a6f894e 0x6438d4a4986a2 0x552538c85d003a)) (q (w 0xd5c23e4a738266 0x29de1a8847a94eb 0xc040d688f30755 0x8f40ea48f3860a) (w 0xe0a53cc5590aa6 0xe1253dc38b006e 0x10641c24a7d80aa 0xc0a03ac0750646)))) (q (q (q (w 0xf641b64a7f888e 0x28143ed43f187e2 0x2a0e028834a9503 0x1c5618d86e50e29) (w 0xd641814a858b6e 0x16cc18a886c950f 0x2a2e0e982849513 0x2a3605d80310171)) (q (w 0x13820a1c0d10285 0x23a270c4e7073a 0x139e05c80bb0062 0x292547c4090a39) (w 0x2a460b38165047e 0xe41e58153011d 0xe605a80bb0432 0x11fa047c5bd0cc1))) (q (q (w 0x169429f4153822a 0x15e02b89728433 0x17da4b9c5bf0c09 0x1c41814a93880a) (w 0x19fc36f831a952b 0x2a66293853c952f 0x180254dc43f0901 0x10fc2304a9d87de)) (q (w 0x5ac0bf8140953f 0xc94230416d82da 0x2a8e21086049543 0x12d4552c2af0cb1) (w 0xc3c22d4aa78c76 0x2aae210851c9553 0x2ab6244848b08ad 0x2abe0d181a50501))))) (q (q (q (q (w 0x19ec558c63b0ff9 0x18ec3094ab38a32 0x11840208464956b 0x2ae62538a04956f) (w 0x2aee07c80cf05e9 0x13d43b74abd88ca 0x23dc55fc74f0266 0x124c17d8abd0fb6)) (q (w 0x116255ec7bd0922 0x2afa560c2f705f6 0x1f6c3de8ac101ce 0x2af63fe8abd0c66) (w 0x98417e82fb1569 0x2af4561c7bd157f 0x2b161308612957b 0xbf417d8ab30c25))) (q (q (w 0x1f8c559c19d04c2 0x2af63de8491157a 0x2b1e07d832708c5 0x2b2623f861508c9) (w 0xbdc17c857d1205 0x2b3619287d69597 0x16f43f385770a65 0x2b3e17e82f70b4a)) (q (w 0x21fe17d82f910fd 0x14da568c3530aa5 0xfbc28b4ad38af2 0x21d6043887495ab) (w 0x289a56bc4090a2d 0x160c1b74ad98c6e 0xbdc17c806315b7 0x7400982f495bb)))) (q (q (q (w 0x2b861f2816a95bf 0x12645024ae38a3a 0x6e452c4ae58fb6 0x6440c2813c95cf) (w 0x1dc56e87d6827b 0x4f617a813d024e 0x2b6e17b82f915b5 0x11f256ec6370901)) (q (w 0x18ec3fe84d51492 0x1e3c0318adb0fae 0xbf4309800f0fde 0x2ba617d87bd04c2) (w 0xbf417b81b915a5 0x1f5c0358ada95a7 0x1f9c31a8467064a 0x49c0cc872f15a6))) (q (q (w 0x1cbe21f87bd15d2 0x18dc1ab852714f1 0x1f5c3f587e715d3 0x15742c1856d0af2) (w 0xbd4068872e95d7 0x2aec31a84670662 0x1f9a397cae5087e 0x1ef43978aed95a6)) (q (w 0x8840e1472f957a 0x2bc6192879095df 0x18c2338adb1599 0x61409e812701ae) (w 0x1f9c3b780ff0c6a 0xbe4569887f08ee 0x2b363de8abb05f6 0x2af4572872f0fbe)))))))) (q (q (q (q (q (q (q (w 0x2b6e16086668e5f 0x10fc232863515d9 0x1ef455d8acd0fbe 0x1d3c2548a809577) (w 0x1f6c0ce81910fc6 0x454169876e959b 0x2b9423b87de95cb 0xbec17c80ff0506)) (q (w 0x39c097874e95cb 0x21fc22c813d0ede 0x225a3b7c2f705f6 0xbe44e8487f8c6e) (w 0x111c09e489785fa 0x18ec3fe86310c5e 0x225c3f585270c6e 0x2b943b787df15d6))) (q (q (w 0x2b4c30987e70c72 0xbec3de80d504c2 0x1cbc55d87db05fa 0x36c22c40d5957a) (w 0x2aec3ed80d5027b 0x1cbc55e82f705f6 0x1cbe0ce851881ab 0x1f5a3b7c32508cd)) (q (w 0xafc3314abb959e 0xbec31c8612957b 0xc40934ae585fa 0x1472018c0f502b6) (w 0x60c4694aeb8822 0x35606a87f895db 0x118a579c1970a35 0x17423f4af58992)))) (q (q (q (w 0x45c23e4af788f6 0xd7e1af847c95f3 0x193c2994afb8236 0x2bfe08d848495fb) (w 0x5aa580c5bd0a79 0x18d43b74b038226 0x10fc31989d68edf 0x191c24a814093af)) (q (w 0x18cc07b892c892b 0x1f5a582c43f125b 0x45c583cacb1136 0x192c5838a209613) (w 0xbc40934b07822e 0xbf417d8ac485e3 0x2b0e56187fc9617 0x2c1e3ef87f9160e))) (q (q (w 0x9c2586c1171135 0x13bc5834b0f855e 0xa6c4aa4b0781aa 0x1fd456786630cc2) (w 0x2c1458687d71596 0x18e431d87fd0c66 0x255600a87bd1616 0xb040388abb0ccd)) (q (w 0x36c3fe874f024e 0x2b3455c84990952 0x2c243fa8a0508b2 0xbdc17d89550fb6) (w 0x2c1c3fc80d5022e 0x124c248846492ab 0x255427787de940b 0x2ae61ad838892ab))))) (q (q (q (q (w 0xb6404f818d1605 0x199414d89950276 0x1e3c26586330cf6 0x12544aa87e30fde) (w 0x23a04fc0d5002a 0x39c3de408f8c62 0x27c3ed874f1582 0x134c33d8518813f)) (q (w 0x1f8c04f80d58326 0x18a4332409f92aa 0xa6e33d872e8277 0x49a24ac261161d) (w 0x105428b495581fa 0x12642668a809577 0x27e04f8ac29503 0x147a560c67d0a3d))) (q (q (w 0x191c12d4acf833a 0x2b7e00c8ade9607 0x298a44bc8970fd5 0x1fbc56f4a638b7a) (w 0xd7e08b835e95bf 0x225a3fbc0770fed 0x1dba583c55d0b0e 0x18c0934b098886)) (q (w 0x25c631889709623 0x1f6c17b82fb0279 0x1ff655f87fc827b 0x1ef404f81590582) (w 0x116209eca81027a 0x2a0617b82fb01ce 0x2a043a781970279 0x147209ec7bd0fb6)))) (q (q (q (w 0x2c45484abf833a 0x594093805307ca 0x2c655987bc80a7 0x2c2c05884cb1561) (w 0x1982058c7bd027a 0xeec1df84610c52 0xb4c141413d8c66 0x2ace03b83849563)) (q (w 0x2c2e26881810a2d 0xa0a589c44710fd 0x21405e4b1581fe 0x11ea58bc41f010b) (w 0x15c44ee87eb0c6e 0x2b2c3eb835105f2 0x1fae3fc80b10fc6 0xe840388b070711))) (q (q (w 0xc943b780f901e2 0x1f5c1a887eb0fce 0x2c43f1878f1596 0x17f23f5c43f0ff2) (w 0x25c44ca82570bca 0x1e3c1308ae51442 0x1fd42de864b0fde 0x161444b4b078f7a)) (q (w 0x1fac3fa8b070aba 0x1fae26a84c315be 0x1f9c3fc8ad30f79 0x1f8a3f5c7eb0fcf) (w 0x1f7c44bc0b109de 0x3e446a47eb8fd6 0x1fae3f587fc91ab 0x1ef23fec071024d)))))) (q (q (q (q (q (w 0x11543ed47eb8fd6 0xbdc17d84990fd6 0x2b4e25384548fd7 0x198256fc0ff0509) (w 0x1ef41308ae51442 0x16f4318864b0fd6 0x288656187e70fea 0x56254fc325153d)) (q (w 0x116406d8acd0582 0xbdc17d8a810e9e 0x1f5c54f87db013e 0x2c43f18a211596) (w 0x1f9c56186310ff2 0x1ef43f588970fbe 0x2c6222847e813f 0x1d3e2a08aef0a75))) (q (q (w 0x2c223ebc61b0c56 0x18cc23047db81e2 0x87c0e147e78996 0x4c00e870e843f) (w 0x29fa3f5c81f0032 0x18dc23e847f06c2 0x3bc07a870e912f 0x29fe21984769443)) (q (w 0x15542ab863706c5 0xee4244839686c7 0x28de31b8a369503 0x2b0e16582d11155) (w 0x199a565c0430385 0xb0a566c2c10cf2 0x242a572c0e101d2 0xa740a0490b894e)))) (q (q (q (w 0x102420a8018853b 0xa6614c820695df 0x29c642e801314e1 0x195c01582c31501) (w 0x2a06137865904e2 0x2a7a3f4c7e904e1 0x44c4594a9f8c6a 0x2c6614e8164960f)) (q (w 0x233a58dc0f108cd 0x2262467c63b055e 0x42c4ed48998992 0x2c76365868b13b7) (w 0xab413782110cb9 0xa140288476963f 0x13d43b44b218216 0x17442a64b23822a))) (q (q (w 0x2c9e1878536964b 0x17fa594c5a513c9 0x18dc53c4b2b8842 0x1e9c57487a2965b) (w 0x160c2b685790f26 0x68c1424ae98aba 0x172c3314b2f834a 0x2cce21f876e9663)) (q (w 0xdb2513c527144d 0x10cc3094b35876e 0x2c9259bc1a7034a 0xd8a592c1a70346) (w 0x1d222abc55707c2 0x36c07b8275055e 0x9d63c481a1034a 0x14dc29a85b30631))))) (q (q (q (q (w 0x2ce60d381a1000a 0x1b8c59c85790f69 0xabc13980ed0d3e 0x6840048005034a) (w 0x1dbc3d1826f0f12 0x1e240d081a50f26 0x283a002c79704ea 0x2cbc07f80099622)) (q (w 0x1d240c887b50b06 0x9d4002826f055e 0x184c21887970342 0x18ec0d281a70f12) (w 0x1431d8b36800b 0x9d624c8914800b 0x229234fc2a31181 0x172a460c7890342))) (q (q (w 0x278248ac3cd044e 0x25c43d149e1894a 0x2cde2bf85790f62 0xa8c3a484d30cc9) (w 0x694139826f01ce 0x24ea59cc7890342 0xa8c137493b81b6 0x6840d2818505e6)) (q (w 0x26f412282c70f12 0xa140848769155e 0x1ec259dc1a50346 0xbcc2bf8b371606) (w 0x67c59d826f0546 0xb1c3c481a10f56 0x4243b48185155e 0x1ee40d281a3050a)))) (q (q (q (w 0xbc20cfc7b5000a 0x36c2bf8a0f00c6 0x1ee433c87b11182 0x3fc0cf87b5000a) (w 0x160d281a3050a 0x18cc265813b1325 0x67e265829a8277 0x283a320c6410c25)) (q (w 0x49c031805915d2 0x1ed4002879b0902 0x264e07f8b2e8f57 0x39c3a481910f56) (w 0x6840d2827301b6 0x1e5c30d86150f12 0xa8c4e547ab8c66 0xca403b83889397))) (q (q (w 0x2c0e0888b1295d3 0x2ba45818af90dfd 0x1bfe002879b06ae 0x1e9c3da85651649) (w 0x187c314847e95d3 0x67c3cb8b3915f3 0x1e6a3cbc0050f36 0x24ca57cc00515f2)) (q (w 0x5bc23e81270676 0x2be433284990a1e 0xa8c3cb879f07fe 0x264c139826f01b6) (w 0x143cd81a1034a 0x1e5e3da857d0f12 0x17f430283e30bd5 0x1e8c37f87929267))))))) (q (q (q (q (q (q (w 0x1bfe3da85790b06 0x223d1c06303cd 0x261698769030a 0x36c1394769955e) (w 0x6840d286ff0ed2 0x15b400447698f12 0x23ac46080db0f6a 0x1e240d187690f4e)) (q (w 0x1da621f88808013 0xcca004c9930011 0x6441794af98086 0x2c4e16382a3048a) (w 0x21fc4f2862912b1 0xa8c3cb87930b0e 0x6840d2826f0f56 0x15743c480050f36))) (q (q (w 0x2ba44c987b10012 0x2ca433147978f62 0x11fc151862912e2 0x6944c9826f0f56) (w 0x1e24002879b0342 0x1e5e3cb80090aba 0x1e9c4c98a3d0a9d 0x69c0d187970c6e)) (q (w 0x242ae80050f36 0x66c213851c8013 0x170e16085c28f2f 0x1ee23d5c41b159d) (w 0x2c4c55740098012 0x264c093806303c6 0x1d240cb81a10346 0x9bc3c48009055e)))) (q (q (q (w 0x68e3c481a50342 0x56c231863513ed 0x21fc3c947b188ca 0x26f42b685830f4e) (w 0x1e7c5918aaf1626 0xabc06d87490346 0x184c218826f1182 0x69c0d081a50c76)) (q (w 0x1e243da80050f36 0x18d423240058012 0x1bfc3d34009899a 0x68e3da855d0ada) (w 0x283c031899305e1 0x694002827301b6 0x160d181a10f12 0x1bd20d0c2fd0df5))) (q (q (w 0xbf437c41a385fa 0x69e17e8524834b 0x2632292c6790b85 0x15844c345c38ac2) (w 0x1be631a8aa08deb 0x298a09ec3bd0279 0x130c05b46fb8c62 0x1bfe2b489b2816f)) (q (w 0x2a222afc55f13b9 0x16544e147498962 0x1e4e2b189b88f13 0x28b23cdc56314b1) (w 0x12c4508479f8412 0x1ed61d88a3a8f4f 0x292a3dcc3b11425 0x15e442248c18962))))) (q (q (q (q (w 0x6e445249598ada 0x126c2528396930f 0x264e00e8a64931b 0x1f6447c89cb0f7d) (w 0x24540ad49b38aee 0x30450a88dc922b 0x9cc137822d051a 0x984475828503ca)) (q (w 0x9ba46ec005039a 0x98446e81e50416 0x8c13948dd839a 0x79c04f826111ba) (w 0x148c0e6856311bb 0x1e4c2cb89b98372 0x270e0d28612937b 0x2a5a0dec1bd04e5))) (q (q (w 0x73414249cb800a 0x27961e2866693bb 0xa024fbc3c315f1 0x1532507c28d051e) (w 0x2416117822d120a 0x28d2508c7931071 0x108428a4a139092 0x10842668af2945b)) (q (w 0x3407e4a358cfa 0xd0423b4a3b802a 0xc2c2d485329497 0x9a41424a598c1a) (w 0x23fc22a4a638206 0x1a6c0754a658962 0x6fa544c0050cfe 0x13bc3bb4a978412)))) (q (q (q (w 0x23944b04aaf89ea 0x1ca40ba874691cb 0x5c40b987268e53 0x100440747298e52) (w 0x743954ae9880a 0x1cfe39f80190026 0x2be6081810b1511 0x17d24aec41b12b9)) (q (w 0x1efa589c22b046a 0x169c4d6878d08a6 0x1e22591c1b90af2 0x2c962f885f5041a) (w 0xa6221ec48b0879 0x55c0ac823f0446 0x43211fc1671142 0xa661418281009a))) (q (q (w 0x16602a805908f9 0x122e31b83571291 0xd32450c18b02c9 0x13f44554b298de2) (w 0xdb2597c00509ee 0x10440094b378aee 0x144a54b39883a 0x1fb600287ec9297)) (q (w 0x19fa458c0051161 0x14005467f800a 0x1a0e00286828017 0xb0a46dc00511b5) (w 0x1434242c3800a 0x1a2e002868a8d0b 0x1b32365c0050d95 0x1436346cd800a)))))) (q (q (q (q (q (w 0x1a2600286888d8f 0x7ca361c0050d85 0x144f941f3800a 0x22ae00288aa93e7) (w 0x2b0a367c0050d9d 0x143f44ac3800a 0x2a060028a808fd3 0x2c72572c00515c9)) (q (w 0x3d43fd4005800a 0x161c5134b1d81de 0x2cee34586ca944f 0x2cf611082170bfd) (w 0x17d2348c67f0d21 0x643924b3f87fe 0x2d0641e801d0026 0xbca5a1c2c3072d))) (q (q (w 0x183c2a64b45832a 0xf0c4f24b47850a 0x2d260dc827293cb 0x896113822502b5) (w 0x35e06b84930281 0x124e08b8059024d 0x2d2e36287010971 0x225c5a6c36508f9)) (q (w 0x267411a88ea969f 0x12c424f8ac31156 0x17c25a8c2ad054e 0x6925a9c5d707aa) (w 0x2d561a0834315ca 0x1bda5abc0c11511 0x177a5acc4ed09d2 0xefc28b4b5b845e)))) (q (q (q (w 0xc245a14b5d8792 0xc9c07c846296bf 0x118c019838496c3 0x6e44374b63864e) (w 0x189c31682a090df 0x167c21085fa96cb 0x18c43314b678b3a 0x198a5b4c59d0b46)) (q (w 0x2dae2ce85a30c66 0x2db629e8acb0a75 0x286c11a86890dbd 0x17dc2f9802708a6) (w 0x23bc0f5878d0a72 0x26a415682a7135a 0x229250dc1b90b4e 0x6e40f54b6f81b6))) (q (q (w 0x155402f855296e3 0xd3202fc5a10b3e 0x2bfa5b9c6f70dda 0x7344754aff86c2) (w 0x21ce31d887296eb 0x2dde0ba84a90a1d 0x14f25bcc1750a1d 0x16842ce81fb1596)) (q (w 0x2df60e681e896f7 0x162c5bfc80d00d6 0xea41d2873f16f6 0x1ac0f54b7b873e) (w 0x150c2c581b1101a 0x16842ce8b7b0a76 0xe7c1d483a50e7e 0x21842b6825d048a))))) (q (q (q (q (w 0x1e040a98a5496f7 0x2d9c5a084f509de 0xea41d2839f0b16 0x185430d82ef16fe) (w 0x1cfc430856d16f6 0xe941cf824504ba 0xfbc28e4b7b8752 0x21742b485d10bea)) (q (w 0xfd42758ac296ff 0x262c2fa85ad0b5e 0x1fbc2c985d110e6 0x21945bf8b410ad2) (w 0x91417682e516d2 0x21741d483a5073e 0x2dee177884916f6 0x1f3a5bfc5af1155))) (q (q (w 0x2e0612281e50372 0x2e025c1c0f10db9 0x2dee5bd8563039a 0x145428e819709c9) (w 0x2e1616580049703 0x2032594c2c31651 0x1ac5b84b8795b2 0x16242c2880d1426)) (q (w 0xea41d2839f0aba 0x212430a853c96e3 0x7140d881b90aaa 0x1ac5c4c1e903d6) (w 0x1cfc2ce82450b06 0x2dec429886104ba 0xe7c1d283a90b42 0x167c5c44b8b8b3e)))) (q (q (q (w 0x2db25c4c5a10b3a 0x2e362d0859d03f6 0xbbc5b384ef1681 0x20bc1cf83a50752) (w 0x16845c5880d15b2 0x2b665bd88530b3e 0x14f430a805f03a9 0x15fc430405f9092)) (q (w 0x23bc0d8805e96cf 0x167410081c503ca 0xdac3df405f8b42 0x219450d85a70bee) (w 0x9bc15182ef0cc6 0x2e3450982610372 0x2e2402f85550c2a 0x91456c885d16ce))) (q (q (w 0xe941cf859f0b46 0x16842ce85930752 0x207a02fcb7b10a6 0x1a4c5b5868301c2) (w 0xda450d806d10ca 0x261c2c881eb0046 0x1fbc2c985290372 0x184a1b5c5ed0aba)) (q (w 0x69434586938876 0xab415386cd0d96 0x23be0ed806904de 0x30414182cb165d) (w 0xee454087ef0b26 0x164c13689690cae 0x286e31d82610fde 0x10ec56cc1a30c25))))))))) (q (q (q (q (q (q (q (q (w 0x9c415385450d8e 0x7ac0d981b71436 0x219427e863b11de 0x21242c38b69101a) (w 0x164c0e381cb06d6 0x9842ae88530fde 0x6dc1688b8486d7 0x7941408a630366)) (q (w 0x15743f7859306d6 0x32456c436b84c2 0xb4416585450d8e 0xa040d981b700ce) (w 0x9840f281e9050a 0xfbc28e883c8193 0x184a477c3711202 0x1b1c34581a3018a))) (q (q (w 0x9bc15682a70d96 0x23bc0ed8069114a 0x18ec06481c70396 0x16442948b6910ca) (w 0x156c19d8357101a 0x29c1b58a550c6e 0x7ec12285ed04be 0xe941cf82010b3e)) (q (w 0x1fbc2d085930752 0x316130855d10a6 0x217412e8b710e7d 0xbbc17682e5018a) (w 0xea41d2839f048a 0x31602f8b7b10a6 0x32212fc0db1285 0xb945b488650c76)))) (q (q (q (w 0x21242c3880d05de 0x3140e281e50372 0x214c3f78593048a 0x17e02f855d16f6) (w 0x5402e805b02d9 0x17e02f87ce818b 0x1e02064c4e50a31 0x33c18042ed818a)) (q (w 0x133428d40418082 0x168c319866086d7 0x10fc55b44e58b3a 0x2e0a39fc4cb0c66) (w 0x9b422d48ef81f2 0x83c10a85349437 0xe2e03c838a95b3 0x2d9e13182651161))) (q (q (w 0x1bc25b4c6350a79 0x1a0c44f4b6b8586 0x1b6348806c913f 0xd261a4810b129d) (w 0x1952348c0ef0db9 0x11f24a7c63d093e 0x17544554b71822a 0x2e0e31d865696f7)) (q (w 0x22aa5c2c1b104ed 0xd925c4c5ab0b52 0x6c42a14b8b80b6 0x2e3e174815a971b) (w 0x295a5c8c26304dd 0x1c4a5c9c30f093e 0x22c42a74b958d12 0x2e6627e8396972f))))) (q (q (q (q (w 0x145a511c6331445 0x72c3424b9b8846 0x18c43344b9d8d8e 0x18f42448654973f) (w 0x18fc15386569743 0x139626584e49747 0x199a5d2c5d90d8d 0x115c13884990546)) (q (w 0x17d410685f0974f 0x2eae1a186849753 0x17c25d6c4a50a1d 0x2ebe2d686550762) (w 0x97a5d8c43314c9 0xdc2314bb38546 0x19ec2698ada976b 0x16742198ba6976f))) (q (q (w 0x250c3e74ba784c2 0x185430d81529773 0xa8c179866305b6 0x39c5d3882f1772) (w 0x139440f8bb70ec2 0x81410085a30cf6 0x6743e7805f0b3a 0x6841658b7485b7)) (q (w 0x184c590868b0a8a 0x1fbc2c9843301c2 0x13960dc802b04c2 0x2b0c37b8b750345) (w 0x10c430984fd0912 0x139440f863508ca 0x1fbc2c981b91092 0x36c24c82610c76)))) (q (q (q (w 0x195c13782110772 0x98431d86591286 0x13963e782db10ca 0x18c36589d903d5) (w 0x38407481270d16 0x1fbc2c980db04da 0x21ec27e8b50974f 0xa125dcc7ef0b26)) (q (w 0x3fc36582830462 0x3840748ba70d16 0x164c2198b211772 0xa9c15682610fde) (w 0x2ee60378b068b27 0x4bc01e83eb0dba 0x3dc231815902b6 0x207a0fdc1fb099a))) (q (q (w 0xabc3b081fb0b26 0x14043c084e50546 0x1f3c16d8865033a 0xa0c169878083f7) (w 0x2d3a272c0ff022a 0x49c1be842d00e6 0x146428b84930cfa 0x19644a1849901b6)) (q (w 0x6741d2839f0f5e 0x72c3d1459388fa 0x36c1368ba7024e 0xb1c16982ec8f47) (w 0x225c36e885316ea 0x8143d780f501de 0x984272847d0752 0xdfc1bc853e85db)))))) (q (q (q (q (q (w 0x150c30d847e974f 0x2d3c1b280370c6e 0x6c40dc8849174e 0x16842ce83a50f5e) (w 0x18dc49b47af88fa 0x1e8c429881f174f 0x1ebc0f388a5039a 0xbb4249812700c6)) (q (w 0x1d843e7826109ca 0x164c15682a7055e 0x9840fd882f09ca 0x67416d88650c76) (w 0x20320fdc83d0f9e 0x15fc2c1885d1656 0x218402f859d0b3e 0x7ee0fd855d107a))) (q (q (w 0x7ea16dc06b06e1 0x18542ad42ed89de 0x164e085868489cb 0xd223d1c6150cc5) (w 0x8e42a647af83a6 0x2c353483d8462 0x16144244b2b8532 0xdbc480830f10ba)) (q (w 0x18dc2ad85550676 0x167c0e281cd10a6 0xbb441781fb0b42 0x214c31b89c090bb) (w 0x16842cf81c5039a 0xabc5cf88649383 0xe7c2d1876109be 0x7ec283859d0752)))) (q (q (q (w 0x8542fb459d8546 0x148c46e45a3849e 0x153c42948dd8372 0xa0419d83570c1e) (w 0xbb441789c108fa 0x224e18788929383 0x1b7405280f515d9 0x20bc1d2820113da)) (q (w 0x3d43484b9f85da 0x10a433c84dc8d23 0x20403980bd02b6 0x80434886dd014a) (w 0x17c1d483a5073e 0x8060c881fb0a0e 0x2e7c10080c508f9 0x1e040b3816b025e))) (q (q (w 0xea410282f309ea 0x112c176882f00be 0x2caa02fc19103f6 0x76c13980e109ea) (w 0x20340e5885d00d2 0x1fbc16389c111d6 0x3160fd826105da 0xb0443284a712d1)) (q (w 0x7ec062805f0546 0x1674424405f8f9e 0x39c45282710372 0x1f3c130805f0ec2) (w 0xde41b2405f8896 0xe942498467024e 0x11fc31b81850c2a 0x10fc27a878108fa))))) (q (q (q (q (w 0xbb4417805f103e 0x16c0b240c583f6 0x3c447781410403 0x1e040c280c501ee) (w 0x17c40f847d09ea 0x20bc0fd83a9040a 0x18c429e405f85da 0x45427a8780818b)) (q (w 0x7ec176882f00be 0x506074868480bf 0x214a0fdc2ed105d 0x167c2b68583170e) (w 0x17c2ae88610b42 0x1440f4405f83f6 0x7aa0fdc34d0096 0x295a102c0230376))) (q (q (w 0x1b9c1cb831b0912 0xc54512845485db 0xe4e1c984ba873f 0x2d6c1cf86070ce9) (w 0x1b221d2c71f072e 0xa5c38c860f073e 0x4b452186430bbe 0xe961d286af0d9a)) (q (w 0x11521d4c5b50cad 0xf64362459d862a 0x14602881e68b3f 0x13dc5618ad90751) (w 0x16862a486128753 0x7a2348c5f110b5 0x1b62357c1e7152e 0xe5a36cc2b503e6)))) (q (q (q (w 0x13dc27e863b1762 0x162421083828dbb 0x16f42c586048e3f 0xc4419e8b428ec3) (w 0x1f3e33c88a68f03 0x22aa203c251080d 0x2d0a3f7c3470392 0x128607284a10966)) (q (w 0x7aa259c0231465 0x182406c0230056 0x184a030c09500de 0x17c240fc59b0b32) (w 0x1b1a1e9c3d307b6 0x23c44314247848e 0x2d54320482f8b2a 0x10cc18783090f02))) (q (q (w 0x2b4036464181c2 0x84c424c1eb015b 0x26ca109c09f0416 0x84c1374853861e) (w 0xb2c36380930366 0xebc5948b7505a2 0x1b9c320831b071e 0x3a4342869915ca)) (q (w 0x98440f809f01c2 0x6cc2a246418866 0x1b6c15a469984c2 0xcf418d485d931a) (w 0x1c0438186c50dc6 0x682371c3b50976 0xcf41a087038de6 0x1b7c1a381a690c3))))))) (q (q (q (q (q (q (w 0x184c430831b11c6 0x69e1da86e30ca2 0x1b1a1a3c1a10c25 0x1bda432c24f0492) (w 0x91a477c4b1093e 0x134c3ad4247849a 0x1b40f3424d906e 0x1a1436382470456)) (q (w 0xa9c5c8422b813e 0x18fc154865a9367 0xe4e1c783929383 0x17c2512c0ab04a5) (w 0x2b40f44407880e 0x71c0f240ad813e 0x3a40db88a49467 0x212604f8848952f))) (q (q (w 0x77e42481df1449 0x1b1a424c22d0d8d 0x99c13d827d0476 0xa0414a861284f7) (w 0x28963058654852b 0xd0c3c04b558502 0x41c57247818612 0xc243c0839708ee)) (q (w 0x13fc27c80e10866 0x1460258050820f 0x13427cc04903cd 0x2b32028c05108ee) (w 0xedc2fb4b878b7a 0x150c01d821e9723 0x26d45c88396843f 0x6cc15582769723)))) (q (q (q (w 0x11dc081867e973f 0xed425d86e30e02 0x1a6408180ca8dc7 0x207c54b82a50296) (w 0x115c13082711642 0x1b8a065c8a50866 0x116455680cb09de 0x2c8440f8a9708ae)) (q (w 0x2ca2065c43304c2 0x41c23b8285039a 0x984219810909fe 0x190c14b410781c2) (w 0x6cc13685450596 0x19cc2a8410984c2 0x84a0a5c1cd16ea 0xa4415a81ed0126))) (q (q (w 0x24e0a581a50c26 0xc241d7810904de 0x13dc27e812d072e 0x207c08381790c82) (w 0x2b94073843304c2 0x1ab433f86d50d62 0x38434186970016 0x19c44e14107813e)) (q (w 0x7b61428283039a 0x7b423a836d0125 0x5e4096810904de 0x12ec1c983b10a02) (w 0x207c08384550912 0x1ac4572870501ce 0x2c356867f0daa 0x32c07086830d2e))))) (q (q (q (q (w 0x10cc1308b21152e 0x9440bb4093813e 0x24e27780928197 0x41e50f84890975) (w 0x115418a84f71731 0x10cc130881f020e 0x2b9438280e70372 0x26342ce4107813e)) (q (w 0x1a1408384ed16b2 0x6e445280e115ca 0x2a5c40f8b210126 0x24e04f843304c2) (w 0x68c0e4894b0aa1 0xdc2083c6f71156 0x69418d855103b6 0xf541ee82c30dce))) (q (q (w 0x184c23b81070206 0x6cc1538651034e 0x2ab413884a70962 0x265c22b8459114a) (w 0x984590881f152e 0x2b9436e41078866 0x207c049809f020e 0x41e21982611642)) (q (w 0x71c476822d11d5 0xa9c156868b0d96 0x6e4452826f01c2 0x2a5c40f8b21020e) (w 0x27c219809304c2 0x1f1c33b87d08127 0x19b42e88346820f 0xc6c37286be8213)))) (q (q (q (w 0x12402683710d5e 0x41ec83d508ee 0x1abc0268476825b 0x238c35f834300ce) (w 0x4b6000812d0de6 0x12820d3c6270a75 0x19c430941c981be 0x126414d87c6868f)) (q (w 0x11d621984570727 0x271a250c5850a75 0x9a41a384bb8206 0xd3413e8476868f) (w 0xbc188802703ce 0x6841a386130586 0x79a0d0c4fd0866 0x298c161802f004e))) (q (q (w 0x11d623a87d484fb 0x167601687811651 0x1aba320c2c10e99 0x1afe0e586978096) (w 0x42c0e5869708ed 0x70a34bc6bb0d06 0x7341a646bb8b92 0x1b7c35f827d0dd2)) (q (w 0xe54176831b0d82 0x149c25042ed8722 0x220c3e886310723 0x81a1cac7c90f96) (w 0x17c04b420780be 0xb5e02f82d6812f 0x237a15dc05f0575 0x17c15b44a180be)))))) (q (q (q (q (q (w 0x1b0602f8994856f 0x86a009c05f0025 0x17c00c421b80be 0x7602f801c8033) (w 0x96a371c05f13bd 0x17c524425b80be 0x1b9e02f8aee8dcb 0x8fa374c05f1671)) (q (w 0x17c4c9423f80be 0x1c16183839480bf 0x7ec13386bd10c9 0x1e043758b210d7e) (w 0xb421986970b3a 0x2edc432893e83f7 0x1d3433982cb0346 0x7ec06f84bb068e))) (q (q (w 0x13dc21987c70f9a 0x11d404f870509fa 0x1676133861283f7 0x24c219839308a9) (w 0x42413388648727 0xedc34bc5f10bee 0x1f341ca8397075e 0x42c16186850d16)) (q (w 0xb40fd84770182 0x27c2198393060e 0x13dc325809308ea 0x2aac3e841fb89fa) (w 0xc241db87c10d2e 0x22ec33d8397075e 0x1a1434587c70f9a 0x27c219802d04fa)))) (q (q (q (w 0x13f427b809308ea 0x7ec0e6834914c6 0x1f340e443938c96 0xe4c22a84b31512) (w 0x7ec0e68a630692 0x24c219847509fa 0xa520e4c64b013e 0x12cc07541fb84ce)) (q (w 0x13bc0e4429594c6 0x6fe10881be8393 0x4b423b834305d9 0x27c04984330216) (w 0xe4e16186dc85db 0x37c27e809f05da 0x8545614697805a 0x12ec27b896911e2))) (q (q (w 0x11dc1ec82ed1512 0x24c219869715f2 0x27e40168453013e 0x72404987d508a6) (w 0xedc47887d485db 0x114c0e4809305da 0x19d41278b5a85db 0x99c13c880d165e)) (q (w 0x1c741a386131512 0x1bcc0d181cb038e 0x12c447786a1052a 0x10cc36e863b096a) (w 0x1f54244809f0126 0xbb422a81c90126 0x167213cc4fd0866 0x1f3413c42958c7e))))) (q (q (q (q (w 0x6743ac42798126 0x12cc1c942ed8322 0x7345318349013e 0x1f5404987cd04f2) (w 0x17d20e4c1c90126 0x7340d0427990ca 0x1d420d0c27d0dda 0x4b40d0427d8026)) (q (w 0x10cc36e88ef0de6 0x13f427b809f0126 0x11643e684b10c76 0x724049843310f6) (w 0x24c0e484ef08ea 0x68656c82b2825b 0x27c20e4c64d139d 0x13dc5b943478d12))) (q (q (w 0x1c53181cd0693 0x4b447c87a7013e 0x7a21c9c3d90866 0x99c14381b51092) (w 0x2c840e580510096 0xe4c0758a890d3a 0x115418b8af908ee 0x27c049843308ae)) (q (w 0x6d45144393825a 0xf645b9830f1586 0x298c25d8477039a 0x27c21980070206) (w 0x11d6244812d0f4e 0x72414a822b04f5 0x27c342852b0b6a 0x7c40ef8a0e8393)))) (q (q (q (w 0x195c10982b300fe 0x1b5c36886950be2 0x14d4303809f0d0a 0x13fc23b81790392) (w 0xf641ea83df07ba 0x14434286b511de 0x129c3d3809f0866 0xc5c1c984750126)) (q (w 0x195a0e4c12d061e 0x2b411682810c16 0xf7c27f81c702f2 0x1b1c03f81a107aa) (w 0x1a5435a86d711de 0x129c3d3809f0d0a 0xc5c1c984750126 0xa5429881b5061e))) (q (q (w 0x10cc09681c90a5e 0xa1c1ec83a880ff 0x2c840e584770c16 0x724297807f0216) (w 0x4b43d3809f0866 0x2b0c3ff83a480ff 0x4b43d3809f0866 0x2ae0bc80aa8343)) (q (w 0x72636586cf0d6e 0x1b4c35880ab04a5 0xa5c06386ad0d56 0x13fc23b827f0392) (w 0x6841ec83d507be 0xa410284b3038e 0x183c2918a890046 0x19342da85a70ca6)))))))) (q (q (q (q (q (q (q (w 0x24c29c853700a2 0x11d424484a7013e 0x10cc03f84590726 0x167c34d4029825a) (w 0xac57c80eb08ee 0x11d403f84590052 0x24c21983930912 0xa609687a7013e)) (q (w 0x1fe1158a330d8d 0x1a1429585b5052a 0x1a1403f40ab813e 0xac432d407f813e) (w 0x270429a807f0c0e 0x1bda03fc0510156 0x1a143d385311742 0x37c072807f013e))) (q (q (w 0x12d447c8455128e 0x2ae09684330052 0x2d52063c4b50cb9 0x5340a780ad045a) (w 0x2ac1ea83df018e 0x27c34286c7038e 0x14c42978295036a 0x251c06f80e500fe)) (q (w 0x12d4219845511f2 0x2c82055c12d0052 0x1fc29880ab144a 0x23e422a80df01ca) (w 0x10cc01484b5128e 0xa604987cd025a 0x11dc0e683d90691 0x10cc003810314c6)))) (q (q (q (w 0xb44597407f813e 0x1441338287036a 0x1a140858b210396 0x1fc27b84fd0dee) (w 0x23e422a8317062a 0x146096809f0866 0x13bc3e3829b0fa9 0x24c01480510932)) (q (w 0xf3411285ca8053 0x7438840518cd2 0x146028815a80ff 0x4c00e80190e45) (w 0x24c3e680288157 0x24e1308b208053 0x2b61ec83d506d9 0x74063c01904f9))) (q (q (w 0x53e0c2889c825b 0x44c0508b1902d5 0x726305826e8343 0x1fa0efc6cd0349) (w 0x196203fc0130032 0xd0c23b41c98392 0x169c29c410b8216 0x3bc07a872483e3)) (q (w 0x20c0988206840b 0x84e15d815b02b2 0x4c00e8019003d 0x8ae097823e844b) (w 0x5aa116c5d50be9 0x43c115423f858e 0x94e1888b5e8457 0x8aa13dc5d90ce9))))) (q (q (q (q (w 0x103c28d422b8036 0x17642f9427d8cee 0x3840748b3a84ff 0xc5e1d8836c8567) (w 0x15521a1c25b05e5 0x8541a34349853e 0xe9629085588727 0xea608781130ff5)) (q (w 0x18021d8c4c10fe5 0xecc1b643df8bca 0x13fe501827e88eb 0x146e2ea81d10a99) (w 0x1d42295c5ad16fd 0x134400e452f821e 0x174100459d8982 0x167e11a86748403))) (q (q (w 0x14fa1d8c4d10761 0x31a2dfc5bf0642 0x4b2063c4c10b3a 0xe122e5c4bf099e) (w 0x127c45545d587d2 0x2e542db464d8962 0x5dc35b86ca8cb7 0x1a5e20d851e8d2b)) (q (w 0x2cea0abc13302ad 0x26410346a183a6 0x1ab627788408d57 0x146454784bf0fe5) (w 0x21040c3881112ae 0xc840d386608d7f 0xad20d3c6310b8e 0x83c36c46d18daa)))) (q (q (q (w 0x1a6236ac28d0da7 0xc3c22c4699836e 0x1b761fb83728daf 0x14d2382c40112f9) (w 0x1e06291871d8372 0x94a3d3c6cd03d9 0x2e7c3f6425385ee 0x212610e81c28fff)) (q (w 0x96a44ec19d1555 0x279246fc2f312d6 0x10c5658333057e 0x16f42c2853b0a7a) (w 0x21ea021c5270c62 0x126414d487b81ce 0x1f4c06a876510f6 0x150206ac4ef1082))) (q (q (w 0x1aee318853b0d76 0x1afc43dc5010f09 0x1afe27788410cf6 0x1604426804310cd) (w 0x24fe22583690af6 0x19e44c9c58110cd 0x215c01486bf127e 0x265603887fa927f)) (q (w 0x126447a85790499 0x93621982570436 0x20dc16b85c51545 0x157417985790ef6) (w 0x133c5478a1291eb 0x1dec41b81391146 0x191c30e82a10af2 0x23d416f825b049a)))))) (q (q (q (q (q (w 0x102c302424d8a02 0x191412d832100be 0x1bec02fc53d0a76 0x18c429385bd12e2) (w 0xeaa126c55d049a 0x228c26784bf151e 0x1404447824d0f42 0x10e02187e4849b)) (q (w 0x24fc02184ef0499 0x231a126c44b0052 0x15e4360875b0bc6 0xa86160855d0e96) (w 0x10842de8579106d 0x231e2ae86030bfa 0x1e84451865f1545 0x23dc46385e30d82))) (q (q (w 0x93417382e50542 0x24fc021855d0866 0x2c02021c44b0052 0x6bc2bc87a50c62) (w 0x1992126c55d0352 0x2a3c5388645097e 0x18c42bf883f12ae 0x140444742a192fe)) (q (w 0x10c4cf84ef0542 0x1d8a150c029127e 0x2e142a042e78afe 0xb9c07388c3060e) (w 0x149c15082a30582 0x1574021897f0c62 0x17a021c93f0052 0x18c44b886fb0c4e)))) (q (q (q (w 0x23dc41c405f8b7a 0xb0412d875d1546 0x21542de805f0572 0x1ea42ae89590afe) (w 0xa421980431012 0x15e43e44043927e 0xa8402f87c08543 0x24fc014855d049a)) (q (w 0x15fc3e8424d8086 0x24fc014824d0cbf 0x178c2fe424d8086 0x197c36085bd04b6) (w 0x93415c878b0542 0x10c49f80290aba 0xa42c180430f96 0x13bc41f4043927e))) (q (q (w 0x93633c867b0afe 0xa2463c57f10a9 0x10e021893f049a 0x1afc126c56d0051) (w 0x39c4a146bf8086 0xa249fc2a311eb 0x10c35f80d50ad6 0x17e2c5805e8087)) (q (w 0xd0a06ac4210ec1 0x6438646bf85ae 0x1b023b0c01d0026 0x96a2f1c5fd0bc6) (w 0xc8447449c18df6 0x270e07f8a7e91d3 0x81a4e7c4c70cc9 0x2243f949df8b8a))))) (q (q (q (q (w 0x27c60ac815b0266 0x2b424cac0771329 0x158c50b4a258bc2 0x19142638668942f) (w 0x9941318b969453 0x161454c4a338c1e 0x19843138b6c9493 0x19841df88ae94ff)) (q (w 0x2a660338900915f 0x9ba2e9c5d316f5 0x3d44874acb8366 0x49c01f8540921f) (w 0x7a2568c0770652 0x1bc3fd4ad980ce 0x288607b8a2095df 0x53a513c637144d))) (q (q (w 0x162c2df4af9828a 0x2b9e2b18ae68b7f 0x2e6a52cc57314b1 0x19dc06a419b8336) (w 0x28962c48a2481ab 0x2a2217dc2fb11b5 0x15944c548db813e 0x272e17b89ca9317)) (q (w 0x1b2544c56d16f9 0x27c5ab406d813e 0xe5632583949603 0x2182471c2f711c5) (w 0x540d042fd85fa 0x14ae2ca852a8343 0x174a430c5951711 0x74448245d38b2e)))) (q (q (q (w 0x158e2b18780920b 0x2e4217cc2f90fdd 0x166417e42f785ee 0x6861d181a085fb) (w 0xbda115c0ef0455 0x61c54742f79376 0xfe40348b428f03 0x16042b788548fdf)) (q (w 0x199c32389de8adf 0xaee15d89bb8cca 0x180e20585e50c05 0x19a24efc2c716e9) (w 0x8542f94b198c4e 0x105420480129643 0xdb43f7836e9653 0x4cc0b347ef8b02))) (q (q (w 0x2cee03981269673 0x1f025aac2530fdd 0x1d725abc75301ce 0x39c3ad4b5b81ce) (w 0x28e05181d496bf 0x20fa0eac56d1071 0x15fc3c14b738afe 0xdd41dd833296f7)) (q (w 0x292410e8b6c96fb 0x15843d4421d8a4e 0x15c43d24b7f8f4a 0x15943e54b858f66) (w 0x1bbc1a64b898fa2 0x14be089852e869b 0x145a5c8c6450cc1 0x110c45b4b958822))))))) (q (q (q (q (q (q (w 0x136456d48b781e6 0x19ec445851895b7 0x95c179488b9082 0xaee16082bb172f) (w 0x2e663e8878d1095 0x56a5cdc5790f19 0x2d25dbc08101f6 0x2d609981630dd2)) (q (w 0x1faa0b1c09b02d5 0x21c25ddc4bf099e 0x150a5dec5270b0e 0x2efe31985c70656) (w 0x2f0626184d50fe5 0x2f0e26584d30ea9 0x2d604081810169 0x2f1615282ab0d95))) (q (q (w 0x9c25e3c3bb0669 0x3cc48f4bc984c6 0x2f362be85f09797 0xbfa5e7c3f90be9) (w 0xcac1d58019003a 0x1b7c18e4bd18662 0x9840d9800497a7 0x4d400e4bd5813e)) (q (w 0x130c26a812c826b 0x19fc34d80ec97af 0x16c45d24bd9813e 0x21941fc85f70bea) (w 0xac13745b18dee 0x5f4109486597b2 0xb440e388ea8427 0x3c407c8724974b)))) (q (q (q (w 0x19cc5e78ac297b7 0x8c43664bcf89ee 0x40c53184bb03da 0x9844c386990876) (w 0x2f764528943041e 0x250c3ac8047054a 0x27c06d80f717b6 0x276c5ee4bdb9076)) (q (w 0x1a2c0844bdd84c2 0xa0c25d81cb08e2 0x2f741658a0f1486 0x9844528987036e) (w 0x1a1427b85b097bf 0x2f8615280e301ba 0x290c14184710211 0x276c34c868b0596))) (q (q (w 0x7645e7410984c2 0x42453184bb17c7 0x9bc01581b317cb 0x2f825f3c9a71286) (w 0x98441d809f13b6 0x2f3c3398b2097d3 0x2f3e0d98be29643 0x13f445b8be90eb1)) (q (w 0x1e403988050e4a 0x9b40f582510e72 0x18c41d809f17be 0x22de43c888f024e) (w 0x12ec40284fd179d 0x20dc0848bbd14c6 0x9bc4d381b10056 0x27c5b988b71286))))) (q (q (q (q (w 0x20fc5ed82611076 0x2f745f086d0916f 0x2c84105868913b6 0x20ec04f857d09fa) (w 0x98414182cb05a2 0x24c1a684768da3 0x2d042188bc507a2 0x130c26a84670eb2)) (q (w 0x20145b0832709b2 0x20ec319864b0da2 0xd36130828305a2 0x2f54366843b03d9) (w 0xd3413789a70366 0x1c9416882cb0042 0x22dc07f810f0506 0x1de4130883b0a8e))) (q (q (w 0x7b641f8bdb10f2 0x192c368810317b1 0x18439c434d8086 0xdbc4b281c50676) (w 0xd3401680230966 0x20ec04f8bdf17c2 0x21e43bc8113008e 0x13f45f384fd0afa)) (q (w 0x98441d809f0afa 0x1843fe880480c3 0x223c5ed81ed0226 0x210441f88790ef2) (w 0x1462030c19f0f8e 0x6740f6c6770996 0x9da33bc061069b 0x1afa368c7d91276)))) (q (q (q (w 0x199433386470b8a 0x374071868a8ccb 0xa945e28bdd0d7f 0xa8c33284d90eb2) (w 0x1de43d0883b0c66 0x2e9413089db10f2 0x20dc2de8a488ffb 0x1ff413789a70362)) (q (w 0x98443c8679111e 0x18433b8633013e 0x1f1c45d81ec8cef 0x1f9a030c0610cee) (w 0x4cc3f541ed866a 0x1afe35f8bc48cef 0x276c35f8bc30a31 0x27c1308bdf174a))) (q (q (w 0x208433d87c3103a 0xb2c3d347e78086 0x42421d81030976 0x269c137802b0366) (w 0x1f9c1308ba51286 0x205c40e809f1042 0x5623d3c0430f86 0x1d5413e85250cee)) (q (w 0x207406d86bf1786 0x18c4524427d8546 0x6c444288190cef 0x192c45289870fcf) (w 0x1f9c13747fd8bda 0x1dd43fe827d134e 0x9845d2887913b6 0x27c32587a70bda)))))) (q (q (q (q (q (w 0x10c03087c3102e 0x9f60218061117a 0x6f23d3c261134d 0x110423041bd81c6) (w 0x1c6a3f3c6330986 0x161410e47fd81e2 0x269c426421d8b7a 0x13640bf8664910b)) (q (w 0x15ec0f546658c66 0x191404748b78372 0x24ee18387be917b 0x2e9445289db0d7d) (w 0x20ec3f188e104c2 0x179454e836c9643 0x2efc2a18b41060e 0x20141a088e10362))) (q (q (w 0x29fc31386450b16 0xa8c3e385bd011e 0x1e8436082e5057e 0x18cc10e81d51072) (w 0x1ce41a082da94ff 0xfbc2058413100a 0x13545a085e50c02 0x20e40ea8a7f0986)) (q (w 0x18cc10e82e50d82 0x20e20eac7a10b7a 0x223c52482f313be 0x270459088790362) (w 0x1d643d0863303aa 0x1f1c42085bd15b6 0x1b0412d83de83ab 0x1b044dd43df8572)))) (q (q (q (w 0x130c26a8b408bcb 0x18cc55b81ec9377 0x132c39741ed8996 0x145620485148e5f) (w 0x22bc09e862903d9 0xc0a09ec4cb0c66 0x15a440441ed8756 0x52a2b7c56f101e)) (q (w 0x23720a5c3410b06 0xb2c36548af839a 0x6e450588ae91bb 0x19922b0c5611417) (w 0x9f441c46658582 0x20da2b0c56109de 0x1f1a2b0c56109de 0x15862b08a7f89de))) (q (q (w 0x12b61fb84ad0a1d 0x119409384431529 0x43c17f4a9d96c2 0x2d8454e84630226) (w 0x285c0ec86f4953b 0x3dc26c8a9c8deb 0x2e411184e695b7 0x189c15f8b6c8173)) (q (w 0x88e2de808f114e 0x75627781d50ac1 0x15864c585d10de9 0x276c0e68a6317b1) (w 0x7344a184b304c2 0x2c8607f89dc8deb 0xffc4bb4b6d90aa 0x2dce03c838c92ef))))) (q (q (q (q (w 0x2d1a4fac24513e9 0x73c1614bc3839a 0x2e7c0f280dd01c6 0xecc1cb87890366) (w 0x17444c584f70bea 0x2f0e2e88bc2839f 0x26ba4bbc06312ed 0xc72189c0690626)) (q (w 0x1d725e7c36d00d2 0x3dc2314bdb81ee 0x14fc293858e97bf 0xc1c2d281b10a86) (w 0x1ac4be85f703d6 0x150a5f0c36904a2 0xc942314be38c56 0x1ff607c87fc97cf))) (q (q (w 0x2b6a432c8651285 0x40c2c94adb8c66 0x16542cb86908b27 0x2f3e5e783708d23) (w 0x219256dc17b15b5 0x11bc2a5486584c2 0x4c1814be98c1a 0x19e41a681d497d7)) (q (w 0x20140a587c683ab 0x52e277883909de 0x52e0a5867b0e5e 0x1f5a1a6c0db1691) (w 0x1744508472f81f2 0x20dc0ea84ef107e 0x13f40e74a1189de 0x17c41f78096839f)))) (q (q (q (w 0x19a42d285c70b92 0x92439c87ff0546 0x17440e7824504a2 0x14a441d87e30c96) (w 0x18a403880470eb2 0x2f7c39287c701b6 0x18cc5b08be71542 0xc943f387db09de)) (q (w 0xe141f480ba812f 0x1ce403c8199081a 0x1f1c0e7824504a2 0x13bc41d87e30c96) (w 0x25c26c89bb0eb2 0x52c5088529064a 0x13bc0ea883f0ada 0x67c41c4097833e))) (q (q (w 0x292a04bc4ef012e 0x18b453c414b939a 0x15dc3ca41cf8c4a 0x3045ec41d58f4a) (w 0x13bc03080968183 0x2d2435f89a680c3 0x15cc1878a6e8c5b 0x1ffe24884dc8fcf)) (q (w 0x1a4238ec71d108d 0x2c9a4ddc85b07fe 0x11ea4e6c1b90af6 0x15b42a64a11887e) (w 0x29025f6c5990b2e 0x17844cc4a41861e 0x266633e8af28bc3 0x2cf2579c61b08f5)))))))))) (q (q (q (q (w 0x7d41cc84170bd6 0x2cf60e38b9c83eb 0x1bdc47784a317b1 0xa5a5cec09f0d0a) (w 0x12f428b412b8256 0x118c397846097df 0x2b8657085168e5f 0x204a5f8c581167d)) (q (w 0x210c412884f0fe2 0x2fce1db85b68fe3 0x2fd62d385750be5 0x25ae30f862512d5) (w 0x11fa5fbc4bf0535 0x6bc3174bf98c2a 0xafc33341ad835a 0x1f12333c5c5057f))) (q (q (w 0x1c3a5fdc7c30086 0x1e745fec0610086 0x2ffe00d8011002e 0x180250ec30f1439) (w 0x173c4ba4c0187ce 0x1b9438f49758676 0x4c53880ab05fe 0x1faa601c019003a)) (q (w 0x156a602ca550086 0x301e31b847b0c56 0xd92604c2d316e9 0xa22605c3e10032) (w 0x9843b881cd05a6 0x133c2e580130156 0x2772144c0ff097e 0x2ac43be4c0d84c2)))) (q (q (w 0x1f2a607c261181a 0x15bc60787d11786 0x45407f828912b6 0x19ec28e8c0b08fa) (w 0x15be26784bf033a 0x255407f8ab10ee1 0x74009807b04c2 0x133c0ce85cb0032)) (w 0x5e1c4bf09a6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150150839503328792265445863473156),(4,8449622212787215507604),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(20,6980034645),(24,8117414157133615906949),(28,66800826099900788803485832),(32,7342691439533838475398),(33,16979255381),(40,42041906573286160531337529889851154580),(41,7711459686172482257044),(43,9076843046387410083975),(44,14429528199),(47,77380587593330981982404770),(48,139102516093015),(54,2656412220204165152772),(58,923348437818286213),(63,1135026966690889852),(66,62871706577752443885592712),(71,9445872513900143747292),(73,47834259169287),(75,1139537163857109079),(79,67),(81,932336942758092934),(85,1035947774888738918),(86,57179906842692),(88,135254628819094),(90,557121078272726585324201902213),(91,9445872508950864896200),(92,515044718533180521813973803150),(96,3099179117818564100100),(98,9335115478367811158180),(99,8302030241950336262196),(100,633901470742767156836347150492),(101,10625833520154844315676),(106,9335137994716411928752),(107,116010960257179),(131,1157564199972110388),(132,2292174758727322779625587787055108),(133,47834259333127),(142,117658348609669),(149,36874525164759746403885085),(150,119860593524788),(154,9224362942036186472595),(157,9445872500154369015956),(158,633901773527669425848631042248),(160,119989023840511190087385094),(161,981886983952621719),(165,463918595274424342),(167,10804772892),(169,135254360342687),(171,66499000473372251483439244),(177,7637807818416556523665),(182,65893467769502251583946894),(205,123709823721617),(207,16980386005),(208,932333094467502215),(209,218259904036963),(210,224307217989731),(211,77380587552798586611278025),(214,1126035163149123747),(222,454892702778236933),(223,10773389486384832880644),(225,11544076420),(228,563000534983155748),(231,1044962120431984774),(234,1026930677142986857),(235,15436406918),(239,32040297805993102333558828),(246,65894242622850078675615876),(248,4612194982366663966756),(249,1806001728584532012),(250,72846340956972236735357093),(253,53881573171238),(256,896304297448521863),(258,1008892638194090080),(259,102266259734690),(265,626464157218677831915835392145),(268,1044961020786016365),(269,633901773675207329297907171490),(270,9335151512112766689469),(271,9003074083391570215053),(273,77380587606848380014993628),(274,981897982155915292),(277,990879889623326867),(278,4169432591649823129647),(281,3355828239),(283,990909029768831124),(287,720663361621180479),(288,131401304367238),(291,1783483730447704081),(294,66527366406229),(297,262470492295739760873408970758),(301,132503634845858),(303,9999712309),(309,900799097895395409),(314,121509256011858),(316,119687825601463186761580602),(317,67077793103919),(318,139103723847767),(319,508966138500481071),(324,76473044606330628317233303),(330,68726054076475),(332,10256777048638680711186),(333,16980386012),(334,981889732597473426),(335,131957435981998),(336,125352446599220),(345,2150145887743171664255145149112326),(347,103915527094429),(349,5192923329948073348981885446127773),(351,1153060608667254957),(353,1842008532686258180),(354,138551150108828),(363,105014904504479),(365,468418346611163153),(371,1080949680596918300),(374,10805313564),(376,141297311711368),(378,80273342496835),(379,1010193228048634083570570797104),(380,2150190460839210870385627984396327),(381,32039670540121858879045636),(382,30226798351064124178899015),(383,887298196832829572),(384,896305396087570564),(385,950348591616016516),(386,124804368744580),(393,4169432590551452557317),(395,3837341644433029382212),(396,11953868503918762827780),(397,11953940561512800755716),(398,11953940565911115702276),(409,954875284611965060),(410,1026932878649892996),(411,1026937276696404100),(412,1026937276964839556),(417,77380144641767090962055328),(419,32038784983802034472189980),(420,609139043437913678974176051366),(421,12027664488512367419398),(422,81920394698802),(423,12027736550504854511622),(431,14430101639),(433,589329584920792348176835461254),(434,1035941177416278150),(435,1035945575865442438),(437,9445746392767397101725),(453,1044949476249747601),(456,9003096605238333579460),(457,32947139568993738032529436),(458,9334935268403494813748),(459,15053020595190753755202),(461,923326993851793540),(463,3837377684775725842509),(464,932334193106534532),(466,9076843046385531273315),(467,986377388634980484),(468,87421308928120),(469,119860593524899),(472,1013431426018943096),(489,508966138500735047),(495,633901773564598933446817456290),(501,108313439240333),(504,468427692862677060),(515,55829868007631132777986213818562838577),(542,1801487135586017298),(548,711649014467035166),(561,120960574849172),(565,1130537661654278292),(570,4021858624766025973828),(574,14430027926),(577,118211393167510),(581,127008291610825),(585,118208238616711),(586,68723033743380),(592,623995533130310267332200071364),(598,436891499951816733),(601,57177154953221),(605,5838979091),(624,1135030266232471708),(626,9039976579837755703462),(627,515044718053547161499015979150),(636,468395254383566855),(639,549501284194779183),(650,1153045214430617801),(653,508963939410526255),(658,139104395829405),(661,309519165997544756919495245870),(663,87421308928052),(671,1062977070777794724),(674,2150098843603531992132915086540804),(683,589329584920792349826102902918),(687,62129320009798),(688,544997684567400549),(689,59380540940341),(691,508963387641036817),(695,9335088452921219277000),(710,69521647356559219467255944),(713,1787976885251268612),(718,1013431426018943123),(719,67074370428967),(720,4501505510174120886311),(721,508963937866719277),(728,8032114009535311531747095744102458),(731,13429734148748914294828),(732,307042983687519092713074475052),(733,13429788191944442740780),(735,1085493418036633764),(737,544992186539229222),(741,1139534415615606836),(742,1135039063399170220),(745,279808000370424893023302664236),(746,7674777890300112265352),(751,13503521126143398363182),(752,74357830281905344760897734),(753,5192923329041194570895913798467746),(754,77380587606848379209236642),(755,131957436235982),(756,131957436039342),(757,131407076245678),(769,77380144830928721678827695),(790,262473816140654823666065055750),(800,139100904914972),(804,138555311210682),(806,2535563671855448907461402672087084),(813,277331515939669825596911108140),(815,131949516365876),(818,77380587593322183271899293),(819,1153060609002799277),(821,468430990793293846),(827,9335137998565105508516),(831,1751936540138848260),(832,7010483411371720622227),(833,1769950938648330244),(834,1787965337157812228),(835,414377898519330836),(836,1751958533056086060),(837,1823994134176776196),(838,486445941139333188),(839,3984965149814021595204),(840,131948576833616),(841,549493036447842323),(842,262460819450183661710485979152),(843,9445818456959310471328),(844,32038969451243320719327238),(846,3252501),(847,1153060607592603709),(848,2150190453584585906418744278794244),(850,3252503),(852,3350807),(853,6862963503626974273679),(854,15033368663),(855,88255422205023813929861124),(859,3318049),(860,3350817),(861,9335097462319832662148),(862,3252517),(863,262463237855265752723526688774),(864,139100905914530),(865,1769972931565568044),(866,14352044320389790793794),(867,1783483730447679532),(868,14499618272979467206722),(869,1819512527466643500),(870,1842030525603495980),(871,33853833920188962826453008),(872,66498778860209895488528420),(873,37480611392548597034950684),(874,37480611401557445557133340),(875,454910297112125460),(876,37480611392548597035008028),(877,3350845),(878,3837359658831538847752),(880,3252549),(881,539803519761609985081052635269),(882,65894390187793823386845316),(883,1013429776953188487),(884,1013429776952729733),(886,3252551),(887,3318087),(889,14942340130748496445506),(890,31435871731118893806559260),(891,14610298737421724516418),(892,1031445275242807497),(893,9445872508951535780027),(895,7584145509),(897,262474119626695511910847709250),(898,468427692459982865),(899,12950091770787864870978),(900,80273342496875),(901,1026900988382969956),(902,900800198816596040),(903,954843394345042004),(904,1134987379439861884),(906,13466573575556983988228),(909,1080944183911415920),(910,8412201745202163761205),(911,8892371098750475092164),(912,963850593599782998),(913,1035908187637710950),(914,1008886589873487968),(916,711654512695975969),(917,657604719426961424),(919,9003056068992658219204),(920,62127306473489),(922,1080980468465827889),(927,1139534415213011077),(932,68726255427661),(935,9003056068993060733060),(936,80273342496820),(944,981897982156275784),(948,9002979499001624297605),(951,1031441426750709908),(952,118207634505758),(960,1153045213558153375),(964,307042076661112988414421516332),(966,486445941139087380),(968,69218862368708617372147772),(969,7382818917),(971,140753663434897),(973,56631627382820),(975,563007134804353069),(977,9445872513900546457788),(979,6778486837),(981,1153054010859290829),(983,57181517570055),(984,544758000333995134207485255828),(986,468429892288651341),(988,563007134804615245),(991,486445941139210293),(999,1139543212245614780),(1003,1044961021792911492),(1004,468429891147628597),(1005,125908377215123),(1006,1085494518890438791),(1008,76472860084835697019748486),(1010,125357748330601),(1011,4612194980717128228937),(1012,2150098844208105591415719610859524),(1013,981901280825409620),(1014,262463237818372264577114210310),(1015,18777495598732707600222072009180463110),(1016,623994622598536329341751165000),(1017,119860593524856),(1019,1085493419378811013),(1021,80273342496888),(1022,1080981018557595760),(1023,9298167940976408625307),(1030,57177826041861),(1039,7181320242),(1047,16912310364),(1054,468430992672546863),(1060,12684927108),(1065,633901769136772302178475384885),(1070,168797668231353642107220548741203415629852),(1072,279807395833728110513388732462),(1074,3099323249499784232966),(1078,563009333223923780),(1079,4612194980716322824245),(1080,8560320698775009566884),(1081,68727060881470),(1082,4462669916623847844076646281920645),(1083,4161183766),(1084,5838905375),(1085,10604183639),(1086,954846142989500446),(1087,1040449725517078678),(1088,9002970490153102114949),(1089,1067421288924741684),(1090,1026886689765105714),(1091,9445872512251077689564),(1092,495453140528439366),(1093,1139531660057640990),(1094,936835043887792261),(1095,10805313566),(1096,4464621033075656753200),(1097,3837377677628765970468),(1098,74357498236005668642955430),(1099,1040449722295435396),(1100,9003024534998502449353),(1101,118210990096519),(1102,140753663434953),(1103,25994340227052891329839108),(1104,8301750990182512992398),(1105,9445818456959310438560),(1106,3557064724),(1107,9445872508951536042172),(1108,139104663568468),(1109,262470492037476332793191841836),(1110,7933005284632488460420),(1111,477438742018957365),(1112,262474420603587145679784525828),(1113,716158662482231432),(1114,81919253839900),(1115,454903698095996936),(1116,1044947826982305928),(1117,10805313588),(1118,9445872508951536042203),(1119,117658549485654),(1120,68725181653069),(1121,47834460618772),(1122,1139531666702352538),(1123,1080990362527146086),(1124,1153045214363123867),(1125,83021986971678),(1126,1040445326731427912),(1127,68725986730013),(1128,959379434061930644),(1129,905311496099233937),(1130,1099004217455689861),(1131,77380587570812985120686244),(1132,887266306565939270),(1133,1918587496001439842308),(1134,1819512527802187820),(1135,42540367064262750699290301648612876445),(1136,4026966052),(1137,262473514794756239832910438404),(1138,37783101313563761207377956),(1139,1139531116677685405),(1140,76473561146694288360972489),(1141,4161183782),(1142,468429890140897318),(1143,119688268305299409180672066),(1144,8389492828),(1145,42041825443638678169279933591151755396),(1146,46733271146525),(1147,436895898602479645),(1148,454914145604223049),(1149,7010605009111549714582),(1150,1026930671908069428),(1151,563017029805252677),(1152,508960089106333704),(1153,4169432588350818664516),(1154,57181517258799),(1155,563009333223923732),(1156,4612172464368527114300),(1157,563003285440069692),(1158,4169419070955336572998),(1159,8117414157133615865989),(1160,436895898602676292),(1161,436895898602283028),(1162,594282856124500891624589729940),(1163,3557081110),(1164,1098995421160382485),(1165,131951999451199),(1166,47833453846550),(1167,66497856775239681491239059),(1168,68725651243059),(1169,563000534983155732),(1170,1031445275242299525),(1171,67623992074260),(1172,9003056068993060806820),(1173,7674732831760427630725),(1174,139102516822173),(1175,66499000599473590939918484),(1176,562996686222671901),(1177,77380144848956866029813934),(1178,563017031214735452),(1179,135254360367254),(1180,563017031214342189),(1181,887268507200036917),(1182,1013430876330582176),(1183,103909553512477),(1184,1098996520874180756),(1185,4026966036),(1186,562997787881807901),(1187,562996688168656916),(1188,135254628819142),(1189,33551491928950896100589612),(1190,7584145478),(1191,68726725238869),(1192,60480119693382),(1193,62129387135046),(1194,64078972100322948356833412),(1195,9445872500153832251552),(1196,126459139006569),(1197,1153054010859184288),(1198,9445818456958303469725),(1199,1153045214363123869),(1200,563017031214735420),(1201,117111142907997),(1202,4169432575156343152648),(1203,1035937871297044532),(1204,8389361724),(1205,9113547359708362563741),(1206,126457259958377),(1207,283148828649031044570163163281741008912516),(1208,9445872513900143747260),(1209,77380144830940816776732848),(1210,609139043474784634827592032327),(1211,7268634220319900180553),(1212,8781690634858913120422),(1213,8892371100950437871782),(1214,468418346611146769),(1215,131956697145449),(1216,7010550965916021211281),(1217,508963939410378800),(1218,131956831281204),(1219,6778429460),(1220,8560329696077853819015),(1221,544997684567400496),(1222,123314344747336099095494722),(1223,1080989263015518260),(1224,1080973871395962929),(1225,131949449257033),(1226,110510717608056),(1227,562996688168853533),(1228,1085491220020068509),(1229,9002970490149545255045),(1230,8389509182),(1231,131954818097257),(1232,9261364533069014925476),(1233,4464621031974131597329),(1234,9298185943824139460677),(1235,55529364168754),(1236,563012082606768181),(1237,14315051745353585434628),(1238,4612172464368527310884),(1239,4169432588350818648072),(1240,116558836432959),(1241,68723436593188),(1242,123314603042287727034376258),(1243,1130538760830238870),(1244,58281029312565),(1245,1080922741421121609),(1246,6913040437),(1247,7932901679850289528979),(1248,77380587593330981109899426),(1249,83018967064646),(1250,490942942623146004),(1251,4160929811),(1252,53332421550148),(1253,30225949719762040749342724),(1254,454917444139032629),(1255,77380587633871626173907101),(1256,57181517660230),(1257,57181517684806),(1258,7674777890300112208007),(1259,1139528917520589001),(1260,401455),(1261,5838880775),(1262,6912622614),(1263,12818636853),(1264,508960089911697440),(1265,62129588469840),(1266,1153060606586691772),(1267,7932996253789706584092),(1268,508966138500931664),(1269,88521222373392),(1270,118210990170247),(1271,68727060865084),(1272,4462640200925449885942090529144952),(1273,37782916774036839080493084),(1274,1153024869437792305),(1275,995412079304810661),(1276,8389484636),(1277,25841073643542),(1278,68725651243067),(1279,68725651234845),(1280,968382782207197304),(1281,8187682863),(1282,1098998719897100436),(1283,1108012516356276425),(1284,127008023158985),(1285,57181517684789),(1286,27491079413798),(1287,4094124070),(1288,135254360367302),(1289,1026940575633997924),(1290,468430992672219143),(1291,59380540940324),(1292,57181517660239),(1293,3394583752918373408805),(1294,3984965150914137202761),(1295,468429892825489444),(1296,86321663098964),(1297,1139531666433941652),(1298,9076883578784056991945),(1299,1071983720276877513),(1300,9335151509363181977757),(1301,563017030878765101),(1302,1153054010859290825),(1303,108312969494662),(1304,37782769240639187515318308),(1305,2150192940647671120549324127567876),(1306,1085491219550249117),(1307,1040449725718405270),(1308,14430027799),(1309,116558702747783),(1310,14429634631),(1311,14428987415),(1312,481942341511979081),(1313,7382483003),(1314,1022374296796299300),(1315,8892371093253319286929),(1316,9003096605238333579428),(1317,463918595878494230),(1318,2271899778577775274351287710793772),(1319,2271899778577775274351287710793789),(1320,2150187984959095415146879673450502),(1321,68725651497020),(1322,981902380337037398),(1323,50583642480708),(1324,508962288800735305),(1325,9445818437715709124753),(1326,6913040463),(1327,8892371093253386739848),(1328,1085487370991116408),(1329,5838782483),(1330,563017029335531597),(1331,1824016129711505474),(1332,1783483733065171010),(1333,8855446076609772716231),(1334,14462706768234515324934),(1335,37783101295547713162223684),(1336,1080983771162443888),(1337,66195625320336024197562508),(1338,127008023060630),(1339,1108003719927685321),(1340,9076843046387410583686),(1341,1044949476249747589),(1342,7674750867053080666247),(1343,15033098292),(1344,20771662150577820835137273276775153670),(1345,12027664488512367419431),(1346,277331515718200808123054522372),(1347,64987548235618360952504452),(1348,66527366086664),(1349,56628204453895),(1350,7674638256168252850309),(1351,1153045213558153376),(1352,62265583384414002768642182),(1353,4169450606599229276177),(1354,7785431311700773118084),(1355,5704687621),(1356,508960089106333703),(1357,1108003720128938134),(1358,604181237950562666751932489876),(1359,1031445275377049801),(1360,9003042553245503996105),(1361,77380144848956865694474416),(1362,563017029805056029),(1363,68725181423645),(1364,454914145604149268),(1365,1153054010859135136),(1366,6107602964),(1367,14362591329),(1368,3355697174),(1369,936859236700815493),(1370,68726054076466),(1371,1098999269653364869),(1372,8560329692229227577479),(1373,1013430876196380832),(1374,9445872513900345131181),(1375,17181712592),(1376,1085491220020068512),(1377,32039854985043497655459884),(1378,67076786634805),(1379,990909029500035205),(1380,8117535783464169816212),(1381,32988906012717),(1382,1139543212715376797),(1383,140752589652176),(1384,604184865318429932429323190405),(1385,563003285440184388),(1386,123709823385681),(1387,1013430876330598560),(1388,468414496642482183),(1389,9335011878529454563485),(1390,1040449725517054102),(1391,10133848102),(1392,68010194853064910488985750),(1393,77379554422519023688474774),(1394,15089819494550180372486),(1395,56631627382837),(1396,1080973868241920017),(1397,1153045213557817489),(1398,905310946343420049),(1399,657605269384102008),(1400,69218862391226615509000252),(1401,135256373649606),(1402,1013427027905642644),(1403,135254360342663),(1404,10805813278),(1405,118211392823431),(1406,37783470230429187420225597),(1407,9076838533990616129671),(1408,1918587497101152796676),(1409,127008023060627),(1410,139102651064477),(1411,716158662347915399),(1412,1031441426146295955),(1413,1013424279126270109),(1414,14430052487),(1415,562979093835128852),(1416,87970997764105),(1417,508963937866604583),(1418,10133946418),(1419,72845344589573134576918664),(1420,9335151509363719110844),(1421,1098995421161226387),(1422,86321663099000),(1423,563000534513369133),(1424,10134282290),(1425,4612231016111485394997),(1426,20605326119329653072614739004164243522),(1427,3837377684775725768740),(1428,1013429776953188485),(1429,212945636320730510279267368964),(1430,8560329705974398500998),(1431,32039744295566358048260140),(1432,5192923331761572848961157552636076),(1433,1031442526463664276),(1434,4021858626415561875526),(1435,4464566973385440542788),(1436,8080529676185585819798),(1437,720658413684662405),(1438,32038969451238373051219972),(1439,4169459613798484222000),(1440,1008926177124515936),(1441,262470492037476332790507159556),(1442,9445588753034396278929),(1443,495453140527923222),(1444,55528894382100),(1445,2150173130585465956269840052797468),(1446,8486470661089399062662),(1447,64987363763653682459099268),(1448,309517049787042102961597030453),(1449,62129655578703),(1450,18777495598734823404887350245725454342),(1451,900805693085909013),(1452,14610298741270619193410),(1453,8486204891529061244949),(1454,130307229065376),(1455,8412417914134711410709),(1456,120960574890117),(1457,8117526773515532419205),(1458,1022421581635739802),(1459,262474420603564631530274086916),(1460,8707908163813708046500),(1461,1472713363241877508),(1462,1080990364540469298),(1463,9999654948),(1464,14430027935),(1465,1044949476249731217),(1466,6912720949),(1467,436895898468065297),(1468,436899746758762513),(1469,1080950780108546078),(1470,954878033323925636),(1471,1035953269560516713),(1472,77380550627779193949782220),(1473,8389492796),(1474,1080989265834221673),(1475,1139543212245614749),(1476,1080990362527146036),(1477,1035941177416278159),(1478,9003074083391570214949),(1479,9482617333776198566028),(1480,9445872510601273245915),(1481,563005484866117705),(1482,1013430876330262673),(1483,9445818437715709255840),(1484,8855464037675525013524),(1485,544994935318159380),(1486,2535563671855190644012429787316228),(1487,29140078272532),(1488,8389492827),(1489,68726724976693),(1490,434223),(1491,127008023158934),(1492,508967238012370989),(1493,119989097659022580941733892),(1494,436895898468458528),(1495,4612235519711716900941),(1496,563017029469773901),(1497,12684795957),(1498,990909025943101573),(1499,66498779238544706290983045),(1500,716158662347989127),(1501,9335065932723455115348),(1502,1040457422299799716),(1503,9335083949870810767524),(1504,1139532216055480440),(1505,626465670110185013051599159440),(1506,14905446626656480772125),(1507,1026935627428962436),(1508,32989308690452),(1509,66498779238544706425299091),(1510,4464621033075992297545),(1511,802216581217963559589350285382),(1512,1031444175731146949),(1513,14315123807345938309124),(1514,262469584605138265084973432836),(1515,1139532216055480372),(1516,3099179116718851145732),(1517,1035945022283628572),(1518,3911101593081782640660),(1519,120960574849181),(1520,604187283169560201598096449553),(1521,9003074083390563582116),(1522,1260136400722547086994691650690624581949235204),(1523,1031445275242733716),(1524,495453140528324691),(1525,65894242622850079749456006),(1526,66527634972710),(1527,1013430326977495200),(1528,508967237542551600),(1529,13429734148748914237484),(1530,563012083211083824),(1531,16980386011),(1532,134704604528790),(1533,139102583947316),(1534,9334710100518767632471),(1535,139102583545977),(1536,77380144848943670346965168),(1537,4564081967666118052877509807964262),(1538,9335034403677772824780),(1539,1071983719337214118),(1540,6912647199),(1541,8486484173537817460935),(1542,6912647190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1db4607c2d3050d 0x45460381c5122e 0x147423e83e301fe 0x19ec2b78bc306ba) (w 0x19ec0ce8519033a 0x11ec31b82888adf 0xeac1808303169e 0x10443748019003a)) (q (w 0x112c2b784bf099e 0x67433d851d0536 0x2eec575856e8513 0xa240ce867b0996) (w 0xa260ce867b0a32 0x2bca2b7c615110d 0x3fc55846e98c2a 0x54c2408449110f))) (q (q (w 0x73451c828495d7 0x98457586370e46 0xeac18186e5025a 0x255c0098019003a) (w 0x6741448a8f17ee 0x187c4db42898cf6 0x1cb403c87c092af 0x2b2e1568aca936f)) (q (w 0x146446484cd0539 0xa542388282853b 0x21cc0d186cb04ce 0x2b0c37b86f304f6) (w 0xee431d84fd0912 0x12741cb48c98b5e 0xc04181847a95d7 0x2f0e2018be095e7)))) (q (q (q (w 0x14aa608c2af1351 0x205a609c63f0c7a 0x9da60ac04300c2 0x2a8406d862b171a) (w 0x195c24c85a517ce 0x2a8619286350cb2 0x2e360d581af0ab1 0x305e3ce863706ae)) (q (w 0x2fee3e2806117f5 0x1b1a60cc4c10755 0x79260dc34b0dda 0x8360da8a17041a) (w 0x25e60d781ab12f1 0x2c2a33bc5bd0ced 0x134460c4a17883a 0xc5e1da83169833))) (q (q (w 0x141260ec3b91695 0x126432e45058e0e 0xa43cc470788c6 0x6bc0d48b68983f) (w 0xc1c298870696d3 0x15ac43887948e0f 0x30860d781a90aba 0x150a611c4450755)) (q (w 0x6bc0d486310b7a 0x309e2688aba984b 0x98407080e91655 0x30ae2df871a9853) (w 0x15ac2b28b7f0f2a 0x6a400b80110036 0x3840a04c2d8a8e 0x74c1a285508283))))) (q (q (q (q (w 0x38421b845683a7 0x5b41f4847c985f 0xb1c101801b0746 0xaac18488aa9863) (w 0x234c4a1845b0e1a 0x7c07e80e70952 0xb2c16880a50266 0xeac243816b02ce)) (q (w 0x5c008801b1862 0x6143d6878f03fa 0x22aa618c2c70896 0x1e3c3068435107a) (w 0x129c42e483d8f5a 0x83c41e88f708ae 0x1e3c4a18273051a 0x2d3241ec2610f5a))) (q (q (w 0x232c61883990a8e 0x5c00d80110e42 0x30ac3d2485d8ed6 0x18c54488af04a2) (w 0x217446981270e56 0xeb4616883d01b6 0x6143d681a91862 0x5c00d87210ed6)) (q (w 0x3f23d2c0111196 0xd94576819b02a2 0x59c23e83e9014a 0x5c008801b02d6) (w 0x1e943db40a583fa 0x151c16380a50f42 0x6c390876b030a 0x112c00888cb002e)))) (q (q (q (w 0x3f62b58370814b 0x11f454883e902c9 0x2960528b748337 0x1e962a38c2116fd) (w 0x6bc0d4858b10e1 0xd941f4816a907b 0x25442e8871b107a 0x5c008801b0676)) (q (w 0x2dd4163847d0a8e 0x443fd87a5030a 0x1c2a42ec0170036 0x1fec3d2885d1416) (w 0x1c3c00b801b0022 0x6c39088cb014a 0x2963b580170022 0x7a42ecb0f003d))) (q (q (w 0x288442e4871855e 0x5c008801b01b6 0x2a2448288dc90bb 0x49c0318b751596) (w 0x250c06e80e30d16 0x4400d801f055e 0x6143d6878f002e 0x112c3dd87a510ba)) (q (w 0x24145ea48af84c2 0x2a245318a0f036e 0x2c440e686f503ce 0x1ebc42e88af028a) (w 0x1eb404b87a50f76 0x1dac0c282610a8e 0x98459087b70896 0x9343db4097814a)))))) (q (q (q (q (q (w 0x302405280970f32 0x2960b0850e812f 0x1e2a0b0c3e106c9 0x232c23e4097812e) (w 0x176c1ec8950849b 0x443fd856d012e 0x24a204bc0170036 0x14f42e681af0352)) (q (w 0x1bd605688aa8bb7 0x156c1ae8c2311e5 0x6ac00b80110036 0x25c39147a5835e) (w 0x6a40fb85da90bb 0x23642a145db835e 0x23662e388af8676 0x12ac4558ba30f15))) (q (q (w 0x2e843d6878f11e2 0x4400d870b0b4e 0x1e7c1ee822f002e 0x15cc2d385f70be2) (w 0x5c008801b0e16 0x21723cfc7bb07fe 0x23ce00b80110036 0x17a42e688af0ab5)) (q (w 0x6b432483a3073a 0x1c8421f88f30c6e 0x18d42ed855d09de 0x6c0fb85ed0f3e) (w 0x6ac0d480170022 0xffc10181fd035e 0x1e9414f847a8407 0x18cc0fe85ed0c6e)))) (q (q (q (w 0x80c0d781a9177e 0x442778721087e 0x6c42e80170036 0x290a14fc0170022) (w 0x2f3443086498596 0x148c2e887fb0a36 0x13ac1ff878f0e46 0xa7c385857309e6)) (q (w 0x1e7e00b80110036 0x2f3416582d110c1 0x16442aa48af8cea 0x6bc0d588af0b9e) (w 0x13cc27583ff0f1e 0x6b431c829f0e16 0x1c8421f879f0c6e 0x442f6836909de))) (q (q (w 0x80c31980170036 0x8c5a141ad8f6e 0x23e4554843714b2 0x2b44e487ad0f1e) (w 0x15cc1b9890d0096 0x4400d870b061e 0xffc0d68799002e 0x1bb404b834e8407)) (q (w 0x12c10184a50dee 0x272448680ad06e6 0x1c2c2b9830f0052 0x1e3c00b80110036) (w 0x6b43cc83ff0f5a 0x156c46c87a48407 0x17443d48637053f 0x1fec2be8b250b9e))))) (q (q (q (q (w 0x10c318872109e6 0x122425284a70f76 0x6a400b80110036 0xffc3c781af0356) (w 0x80c29481ad0f32 0x6ac0d4829e8ae7 0x173c42e8631035e 0x14a41ff878f164a)) (q (w 0x6c00887210406 0x29b214fc7bb002e 0x10dc0118683012e 0xdb422a845b0096) (w 0xa43c7829f0612 0x1e642be83ff0ae6 0xa7e27584f3035a 0x1c8414f863710b9))) (q (q (w 0x5c00d80110052 0xa7e0d687990afa 0x23c416582d10a55 0x1c8c43984eb09e6) (w 0x5c008801b0c6e 0x94c1b6479f8f1e 0xa5419d843700ce 0x68c2e7852b0ab6)) (q (w 0x21cc33a827b0f52 0x16bc2d686f71586 0x6bc0d588f10c76 0x15f429487ad0f1e) (w 0x57c43b87508f4b 0x5c008801b014a 0x16b443648af8a1e 0x232c242486d8612)))) (q (q (q (w 0x13cc27587a491b3 0xa4390829f0f3e 0x4400d87fb0afa 0x6b43cc83ff002e) (w 0xa214fc5730406 0x4400d87fb0afa 0x15ce0d68799002e 0x16942a1861b11b1)) (q (w 0x129c3cf88af11e2 0x1c8410181af0352 0xcec1b983070ae6 0xa7c0d6879906e2) (w 0x6c00887fb0afa 0x21723cfc3ff002e 0x13ac59285cf12f2 0xc2419d83d90f3e))) (q (q (w 0x1fec2be837306e2 0x6b43cc83ff0f1e 0x1c8414f82030a52 0x5c00d80110ae6) (w 0x1534541854a835b 0xd5c27a824c8407 0x2ff439080970f52 0x443fd81ad0f2a)) (q (w 0x2f7a126c0170036 0x1c3c4d683070932 0x15fc59181b90f7e 0x169c00d80170022) (w 0x2ef460f8c16853f 0x1d2a2b9c1a90b0e 0x1eec3a882af053e 0x15fc2b9870b049a))))))) (q (q (q (q (q (q (w 0x1e543fd80970f52 0x5c008801b035a 0xa7c4d4878a853f 0x1ea42bf85730e16) (w 0x1fec0d68795012e 0x1eec00b801b0022 0x133423141ad849a 0xa7e0c6851c849b)) (q (w 0x2e123cfc3bd0a31 0x14622edc55d0bb6 0x15fc3fd47a5897a 0x217600b801b0022) (w 0x1ea430a83491719 0x17b42ae85650bb6 0x1fec0fe81af0356 0x7f600b801b0022))) (q (q (w 0x258432c88c90cad 0x1eec31d87ad0f1e 0x6c00887fb17fa 0x2e541d54349802e) (w 0x4cc23183c707d6 0x2f7406d815b02b2 0x13343d6878f03ee 0xa438785010ed6)) (q (w 0x1d2c0cb82a70546 0x1d440fe8349055e 0x5c3fd8bfd0f76 0x6b43d080110036) (w 0x3fc1308ab083ef 0x54c224893703fb 0x2df42a14349887e 0xd741d58b5d1616)))) (q (q (q (w 0x54c23e80b10c36 0x6bc0d4876b1196 0x6c00887210c6e 0x2d4422a45db802e) (w 0x11fc54082530862 0x21dc07f81050202 0x176c16984fb0a06 0x1eb43c785730e1a)) (q (w 0x2a9c3a582610c76 0x1c8431b83490f32 0x176e00d8011002e 0x27bc49a8b5316a1) (w 0x1e642ed870b0b4e 0x1eec31b863b0692 0x25c0ce82890f52 0x6b43d087ad0f1e))) (q (q (w 0x7dc390885d0ea2 0x6b600b801b0022 0x21b20fbc5ad0ca9 0xb4c46543498962) (w 0x6b4180847d08da 0x1d2e31a84668bb7 0x15642a9823d0bd1 0x1bdc37682028aa7)) (q (w 0x1e3e51c82828ed7 0x174418086750c16 0x176c31b8723035a 0xa0c07f84848c17) (w 0xc0c180875104c2 0x176e30585db035a 0x182e2318a210449 0x7c15789271541))))) (q (q (q (q (w 0x1c3c3b780db1442 0x26b406d89628f43 0x1c2c2d381b91736 0x15fc014870f0f42) (w 0x176c52a830305fe 0x6b41d3839b0742 0x29543fd8bfd0e22 0xe9c1cd83a10bb6)) (q (w 0xe841d38761035a 0x22aa3d0c1ad0736 0x8bc255849d09da 0x8be2f885f70a1e) (w 0x22aa3d0c7a10ea1 0x128c15482b109fe 0x128c30547ad896e 0x21c43a8460b8932))) (q (q (w 0x21b623084cd10bb 0x18d443684e91681 0x182c49a86591426 0x1c3c18182ff0c7a) (w 0x2ff4388857d0052 0xe6c1d085db14aa 0x1e843fd81ad074e 0x92458981e48c17)) (q (w 0xbf4309828f0a56 0x1b840d88bcf08de 0x13b45ac86350a86 0x195450985a50b5a) (w 0x1c2418289350cb2 0xa438782ff05ea 0x29545fe87110afa 0xe9c1cd83a10bb6)))) (q (q (q (w 0xffc30587fb035a 0x142c11742fd8f42 0x18d438585a71746 0x89449c8a2108d2) (w 0xbf424c84af0ea2 0xbfc17a870907fe 0x15f4014870f0606 0x176c52a8bfd0e22)) (q (w 0x6b41d3839b0742 0x2582117c7a10ff6 0x3dc385801f055e 0x1c4423084630c6a) (w 0x1c3c181875117fa 0x1fec3d0857d0052 0xe6c1d085db14aa 0xbf60d682ff074e))) (q (q (w 0x126426688710cb1 0x8bc5a0875105fa 0x1c442be80290e1e 0xe842ed8a5517fa) (w 0x1fec0d683a70736 0x2ff4388863b0f42 0xe842ed8a550ff6 0x8be0d683a70736)) (q (w 0xe1a0d0c1870341 0x8841df81c3006a 0x195a110c4a10a76 0xbf6366852b0562) (w 0x25821c3c0f908cd 0x18ec4788b530f5a 0x12c52844698b4e 0xffc48689af07a6)))))) (q (q (q (q (q (w 0x176e18784a50936 0x1152305c921134d 0xcf437947a19126 0xfdc255850e8f5b) (w 0x17861ae85e090db 0x21c626b84c50025 0x224e31b835d08f5 0x22be21f84bd1591)) (q (w 0x2cf2464c4c90d2d 0x16bc32e48d9854e 0x5ec11549058562 0x76c56f81268457) (w 0xebc18e492180c6 0x1c7e1ab871e924f 0x11921c3c327070d 0xc1c5734929898a))) (q (q (w 0x181e3038afc92c3 0x145a126c0f70499 0x23042874963899a 0x299c36548c1894e) (w 0xe641d184e292f3 0x1b941a880129417 0x284e1958af48dcb 0x4b2510c4bd0259)) (q (w 0x21d2528c41d0822 0x49a43ac39d09a2 0x4443a84a6d81ea 0x17544464a83822e) (w 0x29a22eac077081a 0x28643b5488d8dda 0x2784534476b93c2 0x46c08c8af29433)))) (q (q (q (w 0x10c423f411b912e 0x2aa6033834e9543 0xffc2c0890d135e 0x1abc35e8a68921b) (w 0x172c34b812c9593 0x4b234bcbf712b6 0x146220dc40f0836 0x31e4ad895d018e)) (q (w 0x1ac07e495d832e 0x169c2b040fd8e5a 0x2944128872c8ac3 0x14641f784bd0bea) (w 0x1f0c3e889850a3a 0x2bd63e5856d0052 0x109c3e0896701f9 0x14743e583ef0842))) (q (q (w 0x3f63e9819d15ea 0x1534309829305f1 0x16bc29d85210a96 0x101c4c542938b4a) (w 0x18ec1b483250526 0x259c4a842938c6a 0x1bf42b087c90526 0x13dc27e8be90d92)) (q (w 0xa43e1899d175e 0x19f43e889851712 0x2fec3ea863b01fa 0x1f2c3e687bd08da) (w 0x2dc207ec7d30a0e 0xbe64a882938676 0x26143b6856d0f8a 0x262a203c7cb0fa6))))) (q (q (q (q (w 0x140c29588ab1456 0x101c16a82cd09f6 0x1ef431d899d175e 0x1f2c2b680fd0f9a) (w 0xb563e987d1130a 0x1f1416a82890fa9 0x232451042d581fa 0x674203c51912b6)) (q (w 0x25f22a6c67d0a97 0x109c389872d17e6 0x17742fd868907de 0x16942f687cd0b9e) (w 0x1cb40358a888dfb 0xb1c1798797048a 0x19f42b686fd133a 0x17aa37ec5071176))) (q (q (w 0x108455185fb04ae 0xac42d286fd0f82 0x196432a89ff0546 0x256c4ae84990e9a) (w 0x141c31d88bb0a32 0x1f2c16a867d0a52 0x270430245fb8fa6 0x88c2e5840f07be)) (q (w 0x17ec3ea88830c62 0x14a416a85ed0cfa 0x145409642238f16 0x2d2c166864c85ab) (w 0xb141ec8505028a 0x121c4ce88890452 0x103c20d85cf0bd6 0x16cc2da86050bfa)))) (q (q (q (w 0xa8c32c86570b4a 0x18ec28387cd0f7a 0x1f02114c7cb0faa 0x17f455585a5143a) (w 0xbcc163899d0b9e 0xb162b6867d033a 0x8a4162854b0f85 0xa243ea867d0f92)) (q (w 0x15b411180fd0f8a 0x306a114c7d30f96 0x170c2ee806b0096 0x1e4c52e8a89041a) (w 0x96c396828b039a 0x1e2c114824504ba 0x1f2c2b680fd0f9a 0x3f63e982230f92))) (q (q (w 0x1f2407e86ff0fa1 0x1f2a07ec7cb0446 0x83619d83570abe 0x88e16582d1068d) (w 0x80a114c33b12a1 0xa8c52d428b911a 0x1f1c45d8aaa858b 0xa42c187c109de)) (q (w 0x105c4b942cd8fa6 0x95c36089c0868f 0x1456066847e84af 0x123c44b80d30c5d) (w 0x18d421f851508ca 0x1782069c5270c6e 0x160c3e0448f8c6e 0x152e2b687ca8a2b)))))))) (q (q (q (q (q (q (q (w 0x2a0a2afc5151412 0x3c06945e196c2 0xd84541848081a7 0x2a0a2f5c6370ea2) (w 0x18d421f847f11aa 0x15343e345fb8c6e 0x1f042be87d08a9b 0x18be31a83348bfb)) (q (w 0x118c23283bb0702 0x195e5b8876c8703 0x126428746fd82e6 0x1e5e1448bfa8f27) (w 0x1e5c441c4f50f8d 0xf8423e81150eda 0xc3c1ca488997f6 0xdb42f68547060e))) (q (q (w 0xfbc3e0842902c2 0x26144a843958676 0xe541ab84250f96 0x59404a847d0676) (w 0x5d43b6872d022a 0xfbc287816f02e2 0x1d342488bfb0932 0x1f0c1de812d098e)) (q (w 0x22242e587c717ae 0x10945bc872c872b 0x12641f7865f111b 0xef409684c70e9a) (w 0xe5444485cb0f8e 0x2e221cac3950a2a 0x27b443f819b084a 0x1db408a817b0a2a)))) (q (q (q (w 0x1f1c27784f50f8a 0xef426e848d0922 0x197a2e5c39509c2 0x172e2e585150842) (w 0x2226204848b0259 0x4b420d84090bf9 0x23562e583bd097a 0xc9431a85270941)) (q (w 0x22344aec55d131e 0xe541de849907de 0x1d3428a88d50f8e 0x152e2a585cb098a) (w 0x4b4205895d1711 0xef42e585150a96 0x102453f4515872a 0x28243e283bd025a))) (q (q (w 0x152c25e8a7e8a97 0x11ea2a5ca090f8a 0x22241ab84dd091a 0x1f0c01487c50c6e) (w 0x14541ca83bd0a96 0x10dc59e82848a97 0x27ec36545cb8c22 0x251c06f868b167a)) (q (w 0x24141b880670b96 0xcec3b6802113fe 0x11ec0a980ff1506 0xa43e286370162) (w 0x130424687c30e9a 0x1f343de812d097a 0x14541de849907de 0x1f041ca87d50fa2))))) (q (q (q (q (w 0x13945e145cb8a96 0x71429887c90a4e 0x7a40f589650bee 0x1cb43e8825100d6) (w 0x172c1f183e10822 0x152c3e0851507de 0x28422e5ca7f09cb 0x13742e587c50c6e)) (q (w 0x13942148a6b0746 0x13962a58395077a 0x18dc23d833b05b5 0x12343e180290f8a) (w 0x106c3e0872d097a 0x14541f78421084e 0x13d43b642db89ca 0x152e058811509cb))) (q (q (w 0x55407780f5074d 0x12140b28361015e 0xa8c27a876d022a 0x124431b878b12d2) (w 0x1f543e3848d031e 0x13741d1842b0932 0xb6c1ca84e1077a 0xef426e848d140e)) (q (w 0x2be31b839505b6 0x2842246c6370a95 0xef4246812d07c2 0x2bc31b82db0f8e) (w 0x123627787c4815f 0x2be16d87c7015e 0x1db416989851339 0x1376169899c85b7)))) (q (q (q (w 0x170a16dcb7105b5 0x169429d87c9039a 0x2c430a862111e2 0x170e0b9850e8a97) (w 0x1094210872d0f8e 0x220c3b645cb87de 0xdd41bd854b022a 0xef419d878b0dca)) (q (w 0x1f5424c80af0f96 0x2bc1bd80fd072a 0x1db42e582da8a97 0x2bc2a5847d022a) (w 0xb6e24c83950faa 0x1742a5c09502c9 0xc2422d45cb82c2 0x4542e5847c9113))) (q (q (w 0xb6c0b780af0eda 0x104c09684f50922 0x12641f7850f077a 0x5cc1f086568b97) (w 0x143c2e5872d0856 0xef424c83ef0a0e 0x28ec029417385b6 0x10ae5b8811502c2)) (q (w 0xac44a5830912f9 0x18ec4b482d30cea 0xfbc3de842b0eda 0x109c39682db0f82) (w 0x1f0c20d8491090e 0x31c3a689ff080e 0x5cc3e385110a26 0x1f5405787cb0a2a)))))) (q (q (q (q (q (w 0x17d2063c499072a 0x261443982a313ea 0xfbc288851312d2 0x31c3e885150932) (w 0xe543ea80af0f96 0x21cc10a822282e7 0x282c0a2896913d2 0xfbc3e681730852)) (q (w 0x1f4428a83bd0932 0x2bc3e582db018e 0x106a063c3950faa 0x92c5974173897a) (w 0x27fc39685ad0bea 0x1d3452887d1130a 0x1f1c26684bd02e6 0x25a4478821509de))) (q (q (w 0x31c3e280290f86 0xe543ea8515015e 0x12641f787cd0f7a 0x31e0be8168815f) (w 0x195a0b9c0af0fa5 0x2854545424b89ea 0x19e4360805e85b7 0xa8615087d2872b)) (q (w 0x180c0b988bd0259 0x95c1ca83470c0a 0x16f42ae878b0cf2 0xa863e9865f0542) (w 0x95a203cbf70f8d 0x106e3c582578cf2 0x2e42214c02d11c5 0x1814301812d02e6)))) (q (q (q (w 0x106c33c8395068e 0x18c43c585bd0b16 0x1db408a8980868f 0x10bc254850f02e2) (w 0xb74320867b0f8e 0x19a433082eb0d82 0x1e2c1d1839d0c8a 0x5cc1f787d317f6)) (q (w 0x126c4c28b2485bb 0x1f1c37e850f094a 0x10342048a270e5a 0x4b437283d107c6) (w 0x14a4150878b0f7a 0x1f0c1f783470fa2 0x1f4c5fd8173153e 0x2ddc32042eb8c96))) (q (q (w 0x189c3e3872d0cd2 0xbac47484150832 0xfbc1a3863105ba 0x2fec0b98a9f0f86) (w 0x289c4c242dd8fa6 0x239c27243958b9e 0x10663e98bfb0e9a 0x17c408a887f1309)) (q (w 0x2fec28781710eda 0x12a43e987d10542 0x2a7c3e183470832 0x101c3e98bfb088a) (w 0xb742d283bf05d6 0xb5216ec3ef02e6 0x69e33d8bf7034e 0x2c9215fc5c9057d))))) (q (q (q (q (w 0x101437e89e109d6 0x1f4429482a10f7a 0x1f4c5fd8347072a 0xe2c39642d58c96) (w 0x4b437283d105aa 0x1f1c16e878b05ab 0x2fec54f87c3034e 0x212433442eb8fa6)) (q (w 0xf3c313853f0076 0x18c42e388e90642 0x62404c80b88077 0xb0436084e504aa) (w 0x4e435540b98f16 0x239c0c488c509ce 0x17cc12284f50eda 0x19a42d285c9072a))) (q (q (w 0xd1c3e8878b0172 0x2fec22286310542 0x106205cc6450fa6 0x2e4396840516ee) (w 0x69c3e3803b05d6 0x1f4c5fd8a9f0f86 0xee16e83470fa2 0xcec3e5839512a1)) (q (w 0x1db41c5811510fe 0x143c0ba81710e5a 0xd1c24c82dd0542 0x131c3a68bfb088a) (w 0x115205cc7d30076 0x154a0c4c9130852 0x1f2c31b83570a4e 0x2fec23683950406)))) (q (q (q (w 0xd1c15083690fa6 0x121c36486eb0746 0x62430687bd0f9a 0x1f0c05c83fd07ea) (w 0x121c26384c30e9a 0x126429483690f9a 0x2e61a387d10076 0x1484293828b0f95)) (q (w 0x1ef422584df11d2 0xa841b4846d0f9a 0x2fec1ca85070c62 0x1f441fa83fd0fa6) (w 0x1b941c14189868e 0x1cb20d3c9d7064a 0xc84287817516e6 0x12640a284df0312))) (q (q (w 0x2fec0d387c30a0e 0xb520c4c7d30f16 0x1f0c0c4874d09b6 0x1f4c3c58bfb034e) (w 0x115421484568313 0xb7405c8188834f 0xa243e3403b8076 0x1f4c5fd803b0173)) (q (w 0x6263cb87d28077 0x2fec0e68a39168d 0x1f2c15082038fa6 0xe541a8803b0b0e) (w 0x9563e98bfb068e 0x1f4c5fd8bd7153d 0x183428481a68517 0x69e4f0876b164a))))))) (q (q (q (q (q (q (w 0x116c06d811515d9 0x2c9412883b70e5a 0x143428585f50be2 0x13cc27a876d034e) (w 0x95414587c309d6 0xda423687cd0f7a 0x161c3e585290542 0x1f440c487c70076)) (q (w 0x1f4c5fd8347072a 0x8f42ac403b8c96 0x18dc1ab85270b0e 0xe120d3c5e70bd2) (w 0x1dc54a423d80e2 0x36c285845684ab 0x10c43c58255024e 0x2fec21f87c3088e))) (q (q (w 0x243a145c16f0fa6 0x1d3432085d504ea 0x1db403a8171025a 0x1bf439681151506) (w 0x10c40b7828b08f2 0x2fec21f87c3088a 0xbbc59840758fa6 0xe1419c86e304b2)) (q (w 0x5c60c882c1081a 0x18a401d879300a1 0x2a0c23e40518c36 0x1cb4202805101ea) (w 0xec09686e502e2 0x111430d86290bda 0x111c12a8075087e 0xb043c587d317f6)))) (q (q (q (w 0x2a1c1c240518322 0x24541e283bf01ea 0x64402884db0cd2 0x18a42f6803b0582) (w 0x2fec22382550c36 0x2552028c78b0fa6 0x5c621f84471506 0x96609380db1225)) (q (w 0x27417282ef0435 0x24ac05e812d09be 0xe143968323007a 0x11e428783ef080a) (w 0x10c430d817104b2 0x95403a8507088a 0x1d34254878b088e 0x2fec21f87c300a2))) (q (q (w 0x1014287409d8fa6 0x12a404e81990e5a 0x10fc3e180510e9a 0x2e403a87d317f6) (w 0x1f22028c7d317f6 0x1f4c5fd803b041a 0x2760c4888280eb 0x21fc3e589850405)) (q (w 0x17b41508bfb022a 0x2743b687d300a2 0xa844e8405180ea 0xec3e485230676) (w 0x1f4c5fd83570f96 0x41c0ce86968077 0x1463e380510fa2 0x2fea03ac25d1689))))) (q (q (q (q (w 0x14401d87d30496 0x14618489108077 0x16e204ec585091d 0x192c2f687bd09e6) (w 0xd3c08689dc8173 0xb0c34186f10d46 0xdb401584f50096 0x184421b845b06e6)) (q (w 0xe3c1cf84a50f6a 0x2c9c29982110172 0x27245fd846d0f7a 0x1f4c01d87c10aee) (w 0xd3c284836c8173 0x1a6c37680eb000e 0xdba003c6c50dee 0x1bb40008023069e))) (q (q (w 0x12a427986f7000e 0x148c02888f90dae 0x23f44e480b90c1a 0x2fec23687cd0f7a) (w 0xec3e087c90aee 0x12c1a740078fa6 0x146205cc36d06e6 0x2b7205ec51d02e6)) (q (w 0x2c343e0410786c2 0x6260c884e282e3 0x2bc25e86e50709 0x2be3c58b61064e) (w 0x3c423e88af0dc9 0x1e2c05787511506 0x22642f08bf8815f 0x13d43e380af0992)))) (q (q (q (w 0x3f43e340af887e 0x2a0c23e84f506fe 0x2be50480af00ee 0x22ec05e82ef12dd) (w 0x1194266813f03f2 0x141c3a880f101b2 0x3e44cd40fd82ba 0x86e170816a841b)) (q (w 0x3f43b68187017a 0xe641d183e9041a 0x189431b836502c2 0x10fc23e847f0c2a) (w 0x11a433e87d081fb 0x9343a5874d0f92 0x1cfc01b80bd0faa 0x3f454181250242))) (q (q (w 0x157c21f87cd0f7a 0x2a0c0908bb481fb 0x3f602c80fc824b 0x1cb43e084010b85) (w 0x1cc03b876d0932 0x4965418115024a 0x8341838b1b0ea1 0x11fc19d861506de)) (q (w 0x18c21f8b7100b2 0x966092876d0abe 0x1f2429182930a9d 0x1d443e587db039a) (w 0x1f040b8807710fe 0x49421f876d04b2 0x2ba0b8c4f50abe 0x5c43e380fd00e2)))))) (q (q (q (q (q (w 0x1d440678466815f 0x1dc1bc86150336 0x54c0c3807100f2 0x1db421f80fd16e2) (w 0x5c43e34079815e 0x1f4a03cc7d300f2 0x49403b87c701fa 0x1db203cc0791506)) (q (w 0x14d2057c11505a6 0x17ec3e481b50b6a 0x9a40e68b3d0f96 0xa0c143860f04ce) (w 0x843e687bd015e 0x3fc54187d30abe 0x1f5439f8882815f 0x4543b68a83015e))) (q (q (w 0xa0402d823e815f 0x3e4078860f0ea2 0x6140e681270a9e 0x11f42af80790676) (w 0x10fc23f86370f96 0x13d42a640fd815e 0x22ca07ec0fd0eda 0x2542092c74d116a)) (q (w 0x17ec3e58985147a 0x1ef409284690f92 0x2bc03c844b0f9a 0x4962af80fd0fa2) (w 0x26744c2863708fd 0x10fc092876d05a6 0x80a092c0fd015e 0x17ac3e589850452)))) (q (q (q (w 0x61409380f901e2 0xa243e384f50eda 0x157c0578079087e 0x1f4c09287d501fa) (w 0x2be264812c80f3 0x125a07ec20f0a71 0x55a020c4610082 0x12f40574125898a)) (q (w 0x3c07a8874815f 0xf1c19941578326 0x1a3436b4171807a 0xf3a0dac30f0b4e) (w 0x19dc3d94203843e 0x87e3dd81a9035a 0x1eca11fc22f0e35 0x13543344259835a))) (q (q (w 0xa1e5e8853a84eb 0x1f1441a89310ead 0x24c43a9428b902a 0x2042149c8011026) (w 0x1d92150c99f1326 0x208c3e9886b1262 0x1f0c01487c485ab 0xa1e31a828685bb)) (q (w 0xb9641180431065 0xf341e383c10405 0x3e41d042eb8796 0x105c1c6432381e2) (w 0xce614683928667 0x16f41c889f70ced 0xd86308810a868f 0x6a42de858b0189))))) (q (q (q (q (w 0x3160d687b3035e 0x1a2c478830d08e9 0x17744a586cb062e 0xa542a48280835b) (w 0x13dc0d6847104ce 0x27c2cb84bb0296 0x52e33987af0682 0xc5c47883b31669)) (q (w 0x12f426487f2835b 0xc360988168835f 0x96218bcc2504b1 0x15b44634379907a) (w 0xe2e2658bba86ff 0x23a21c7c18f121d 0x62c0b143918c62 0x9d631982748727))) (q (q (w 0x87202fc67900bd 0x19e42f2421d8c62 0xf2e33c8664873f 0xce208dc6370235) (w 0x19e41ef43398b2a 0xc4e2bd831287bf 0x300a203c56d12a1 0xc3c3d044178756)) (q (w 0xaee33c82ba8833 0x11a220dc6350e5d 0x16042d844298ae2 0x111e04f8c288857) (w 0x2dea234c58117c1 0xa408784758a02 0x121e2bf886888f3 0x145a247c33b1385)))) (q (q (q (w 0x1674247812706fa 0xd4c1ad823f01de 0x265c173837f033a 0x197c02184870866) (w 0x4bc23a435b8052 0x73c53c862301b2 0x157400a80ef08f2 0xb9c1bf897f0a4e)) (q (w 0x10c2438433132e 0x36c58340158052 0xc1c28088c316f6 0x5411f80710712) (w 0x265c173855d06b6 0x197c02184870866 0x123c1c440158052 0x1dc07a8329024e))) (q (q (w 0x121c4cb82e7002a 0x10cc021897f0cbe 0x560ce80290aba 0x73e379827b0d95) (w 0x59a173c67d1139 0xb9c00a435b8922 0x11e6009823e88eb 0x184a243c133025e)) (q (w 0xa2247c81f0e06 0x160c40942a18542 0xa8433e82cc89bf 0x13dc247826108ea) (w 0x18ec5d885290a8e 0x137c04f843309fa 0x1f94014804308ea 0xe5a150c4750052))))))))) (q (q (q (q (q (q (q (q (w 0xa844b642cd89ee 0x2382150c02908ea 0x137e1568b830422 0x14ac17e84b911e1) (w 0x1b1438083970c76 0x2e0c1588b4a85fb 0x129c32c44b991e2 0x18f4244865889cf)) (q (w 0x143602188188913 0x24d2288c3f71759 0x28340f245138c76 0xa3c14682828a2b) (w 0x149c2c38894851f 0x26844b845218c6e 0x148e31886790b7a 0x206a299c79f0a39))) (q (q (w 0x7da29ac04300c2 0x8e42a841f7876a 0x249c1b745398462 0x5ec59c453b86e2) (w 0x157e03b8a6c8a9b 0x1b922bbc1cd0cd5 0x130424b4581984e 0x12f437c45b18266)) (q (w 0xb4c3c345b58882 0x1726150886a8b87 0x17242e5c4ef1085 0x32e06585f48b93) (w 0x22922eac1b70585 0x1c422f0c8e10d7e 0x8822f2c07300de 0x18d42938bbd064a)))) (q (q (q (w 0x10d421b82528443 0xbea129c45b08ae 0xc3c22d86d70772 0x2b0c35482988773) (w 0x184421a8437072e 0xfe01f85428bcf 0x1f4c2f4c7970fa9 0x1f3427983b88bd7)) (q (w 0xe921dcc03b0f82 0x76c3e585370c6e 0xa121d2c1c5039a 0x106430784a91602) (w 0x243229bc30f0a6e 0xbec37681fb0ba6 0x14b45f883db0dee 0x16ac1dc853703c2))) (q (q (w 0x11b43de87cd0b52 0xe9403383131392 0x26bc1ff8b370676 0x1f0418785eb0f8e) (w 0xec2c887d317f6 0x15d42f685290faa 0x1a3c50e85da83f7 0x1f342f587c703f6)) (q (w 0xc3c5fd846d0f7a 0x1f5401d87c10aea 0x1e43e141fb8fa6 0x1f4c3ea8bfb03f6) (w 0x181c36289aa83f7 0x24d432e81bb0c7a 0x6ee2d38575135a 0xdcc3e0842312c5))))) (q (q (q (q (w 0x287c3dc81f703c2 0x10a427e874d1696 0x1ef43e6863b11e2 0x2e843e387c30aea) (w 0x94439681fb0b4e 0x145c24c88f083ef 0xe963e388bb0627 0xe941ff85090375)) (q (w 0xfbc2d387bd0f9a 0xf5c2ba81fb0f72 0x15d40148bf50bee 0xe120ddc1fb0b4e) (w 0x1f044db830706ae 0x1f0c3f3840514de 0x144a1d2c3ef00f2 0x1f1c45d85170932))) (q (q (w 0x1f142fb83ef074a 0x1f2c2d385750376 0x2a0c44b41bb83f6 0x27bc24c82a3071e) (w 0x1e2c214874d13e6 0x1f2c2d387bd0f9a 0x1cb4127824903f6 0x112c16e81bb04a2)) (q (w 0x12321d2c5750fa6 0xe943e183b980f2 0x1f0c03c87c503ee 0x9443968199074a) (w 0x1f4a0ddc7d30376 0x6ee0dd81fb0ac2 0x247414141f78f92 0xcb6196846283f7)))) (q (q (q (w 0x1c5c1cb85b7129d 0x23c419c8658874b 0x18d452443398c76 0x7d60fa81c287af) (w 0xd0a211c0f51675 0x2bc55d43438cf2 0xfdc2f3452d825a 0x235c183845506e6)) (q (w 0x2a240f382090362 0x4b2104c1cd0b06 0x2640b180b305d6 0x824031806b0e5a) (w 0x1e2c3b6811505ae 0x1f4c3e187bd0f9a 0x18c401d87c108da 0x12a427984f5057e))) (q (q (w 0x190431386450f96 0x229c047821d073e 0x1c31885bd04ae 0x2ce33c87c30f16) (w 0x227a096c18509c9 0x2d1c2598b0101be 0x13d40e981cd04a6 0x18041a385cf0f96)) (q (w 0x18c42de825709e6 0x2cc003849902e6 0x19e43e08583025a 0x1ef43e6878b0076) (w 0x1e23687d30f86 0xb7c059c8fb04b5 0xb8c059412d8c02 0x29342f388f88167)))))) (q (q (q (q (q (w 0x1a446d845a8413 0x6b421b83730096 0x82402883f70612 0x13ac27a87bd0b06) (w 0x195410a87cd09e6 0x18ec3e184a70cb2 0x274c3e4421d8fa6 0x92c2c587cb0676)) (q (w 0x8742ae87c10b12 0x173c09680b30bfe 0x13840a28223133a 0x17b43e6878b02e6) (w 0x195410a85a508da 0x454253863b0cb2 0x1f0c3ea84f50eda 0x8ac3a840b38f8e))) (q (q (w 0x4b608a855f13da 0x252c2a7860d14c9 0xd5c3e581cd0ada 0x13ac4ce824b0676) (w 0x88e31d87d30f7a 0xcec1ab84070f95 0x88c3e9824b0ce6 0x1f04096874d13fe)) (q (w 0x18ec32c8655042a 0x13d43b687c3094e 0xc240a6845a825b 0x13ac10484a71182) (w 0x2cc09684f3043a 0x11b42f687bd0f9a 0x196432a821509ea 0x1f0c3e384a70c76)))) (q (q (q (w 0x13d43b681850faa 0x1f1c24687c7000e 0x184421b8298800f 0x72c0338ac88167) (w 0x116c12983090622 0x1aba096c7bd0f9a 0x1af434281cb00ce 0x99c14b42098f7a)) (q (w 0x10ac10ec6430596 0x37c07281470412 0x13cc275812d029a 0x6ec3de87cd0952) (w 0x51e184870481cb 0x53635a86f702ee 0x10dc4d7806901d5 0x7aa111c0510612))) (q (q (w 0x9445498311037e 0x1ac40bb870500d6 0x1a7435e82230d8a 0x13d427584f3029a) (w 0x3940dd87bd0f9a 0x13cc285812c81cb 0x197c0dd87c301ca 0x1c3e887c70fa6)) (q (w 0xc441a787ee81cb 0x123c13482090002 0x1744339866d0166 0x129c35286ed164a) (w 0x143c50c84f509e6 0xffc07284eb0a22 0xa40dd87bd0f9a 0x1c3e8865f0f86))))) (q (q (q (q (w 0x25e2000c7d30f8e 0x23c42d782d1175e 0x267432484a70c76 0x1f0401d83950faa) (w 0x1f0c3de87cd0002 0x197c0dd87c905ba 0x1f4c3e380070fa2 0x1e2c382208003)) (q (w 0x600083b90f8d 0x168201dc4eb0a55 0x19f405e40e58bce 0x4b600085071176) (w 0x140c27d8349039d 0x1f044b482a90562 0x4b43e887bd0f9a 0x53616984b50c76))) (q (q (w 0x1f545fd82890001 0x114c47841bf8fa6 0x3fc60741cf8bde 0x301c23e876d038a) (w 0x7da110c5cf16e2 0x192c09687d1000e 0x6ec3e841f7837e 0x25410d41bb825a)) (q (w 0x1f045e1872d0437 0x1f0c31a864b000e 0x1db40c680bd0542 0x4b43e887d30a02) (w 0xbc2111c001037e 0xe4a125c07301f2 0x110c23280af05c2 0x4125875101e2)))) (q (q (q (w 0x1c5e187c08497 0x192c111824b0e5a 0x2f415087c30c6a 0x1f4c280876d031a) (w 0x40df812d0fa2 0xfb4051855a817b 0x119c0b980af0c46 0x44c07c833108c6)) (q (w 0x1db42e780bd0a5e 0xa843e186350a02 0x43e982210f8a 0x6ec3e440a38a4e) (w 0x7dc2fe40a38146 0x1f1415087c30146 0x4b400087d30442 0x4b432f87d28147))) (q (q (w 0x112c5b882dc817b 0x2674169876d02e7 0x7de05181bf017a 0x13dc27e85af0971) (w 0x1f0c03c87c5165e 0xb2c16881f70443 0x28c05e899d175e 0x428387bd0f9a)) (q (w 0x6fc31d812d0fa2 0x1ef43e682208147 0x2ebc0fbc0010a0e 0x267416882cb0c76) (w 0x4b44c287d11712 0xb4c3b681730fa6 0x28c4c28b89133a 0x28e0df87d3025a))))))) (q (q (q (q (q (q (w 0x1f2423184291169 0x14b428b85b506ea 0x1ef43e68353015e 0xa84051812d0fa2) (w 0x123a057c0010fa6 0xbf423882670376 0x2bc3e081ad03f6 0x13dc280876d031a)) (q (w 0x1f343e282dd0542 0xcec00085070f7a 0x176431d85470146 0x1f4c09687d10bae) (w 0x5ce08a8126815f 0x36c1b88063030e 0x14144a78aad0bde 0x141c3de87cd02ba))) (q (q (w 0x4b43e885d70002 0x1e43e181ad08da 0x271a0c3c0a30676 0x8c09380eb01fe) (w 0x43a6819300c6 0x73c1b740eb81b6 0x28c19d80eb06e2 0xc4a075c12d0fa2)) (q (w 0x19320ddc3ef0bde 0x17dc226820b052a 0x175c2ec8b8311e2 0xa0c02482fa837f) (w 0x6fc2958267052a 0x6ec1b8836d0622 0x64c07581b50346 0x1a743a685d90002)))) (q (q (q (w 0x4b43e885d70dee 0xcec0d687bd0f9a 0x1db40a684fb0146 0xd5c3e187c1030e) (w 0x151c05180af00f2 0x4b43e9865f0ce6 0x4b40fb87d080f3 0x37c10486c6815f)) (q (w 0x2e4c19c85af005a 0x127c4a78aad14ae 0xb741ab87c10f9a 0xb4405780a30896) (w 0x18ec5d7899d0596 0x1e409687d1017a 0x46c30d803e81bf 0x6343c5815302e6))) (q (q (w 0x2d4c2d286370eda 0xf541b88063060e 0x2b447e85270676 0x141c15080df0a0a) (w 0x1ef416987cd0002 0x112c16e83570f82 0x267416582d1015e 0x1f443e9863b175e)) (q (w 0x28c05e8079025a 0x63e980010bd2 0x26143e582290145 0x1f4c09680011712) (w 0xfe1f48b8a8003 0x198a03cc1c70a29 0x133c52a40a387be 0xed447f40ad897e))))) (q (q (q (q (w 0x2f61b089da815f 0x24ba06fc0610a19 0x9ec52640eb898a 0x4b633a83dd1156) (w 0x1efa0a6c2d9056d 0x132419641738b4e 0x6d608b8106830f 0x6ee41a85c91049)) (q (w 0x22020dfc4a708ad 0x185c46f40fb81f6 0x170449941cf8c3a 0x7de16f82d705b2) (w 0x4bc49b8625137d 0x21c2079c11901e6 0x3ec563861514ee 0x10fc4f680f3047e))) (q (q (w 0x7444ec823a81e7 0x3ee16882330bba 0x74603080431041 0x14620fdc2a713f9) (w 0x1b4a0cbc197099a 0xa3c47b82098462 0x3fc21882850506 0x886130847d08f6)) (q (w 0xa14141828f0411 0x2ccc3d3884a8413 0x8a624c860a8447 0x197429883b71509) (w 0x3a422a8b1f0392 0x129c27389230c12 0x269c425424b84c2 0x9c40d880db15e2)))) (q (q (q (w 0x203c125882111c2 0x118a133c86904c2 0xa5e24c86531276 0x16cc3fa885b14cd) (w 0x1e43658297135a 0x216c294897f0372 0xab4153886704c2 0x99c157876301ee)) (q (w 0x161c5b642a990d2 0x18ac12a84a1024e 0x18d4192876f1612 0xaa442542b184b2) (w 0x203c07b88d10562 0xabc3b1819104c2 0xa12154c86904ce 0x1b2c59e868b09f2))) (q (q (w 0x261c03c80e101d2 0xac613085790372 0x116c30480af0635 0x9b40db86e1037e) (w 0x73454481e7048e 0x1d0411f8b0310aa 0x49c469806300e2 0xabc3b1880f0abe)) (q (w 0xa9c15682b1094e 0xa4418885b0fea 0x7342908854848f 0x91c07f8285038a) (w 0x98440780291062 0xa9c15682b11096 0x2292123c85b0fea 0x72c0ee86c70282)))))) (q (q (q (q (q (w 0x98443b82850462 0x2c0c27788308563 0x157c0938071047e 0x91c1bf82b101fe) (w 0xabc3b18191101e 0xa9c15682a91042 0x216c3fa886904ce 0x11c4e5424790ce)) (q (w 0x10dc1db802f0a62 0x6fc483845b047e 0x36c07780f5114a 0x14c454241bf894e) (w 0x2294483845b005e 0x20840df82468563 0x99c15787630552 0x8f411f424790d2))) (q (q (w 0x80a11ecb0306ae 0x26e442586311632 0xf04043823d10aa 0x136c0ad83c7079a) (w 0x39c3b181910582 0x392043c85b01b6 0x283c32484f309ea 0x83c07d86d30522)) (q (w 0x74432587f510b6 0x2e62072c145075a 0x154c2d285c70aba 0x255c30d862b0cd2) (w 0x215431b835710fe 0x136c10480ff01ca 0x20c4325885b028a 0x396151839903a2)))) (q (q (q (w 0x216c31b83570441 0xa1411886a08443 0x22aa118c26110ee 0x2154133c0fb09e6) (w 0xa9447b84350442 0x250c10780e50ec6 0x216c1d68087114a 0x20c432582610fea)) (q (w 0x15742a0408783a2 0x212c16d86150c42 0x2f1418a868b0162 0x11f437280fb04ce) (w 0xbc42a823101fe 0x83c1528221060e 0x183421b84350362 0x23dc452894308b6))) (q (q (w 0x216c12c80e70952 0x20c432582610fea 0xa345ba40e583a2 0x216c13080fb0da6) (w 0x3ec44b885481f7 0x96410480ff0abe 0x1d8c418826110b6 0x49c038823e81f7)) (q (w 0x246c43b42098abe 0x1e0a110c0ff022a 0x2dd416382d30d02 0x8c61048b0310aa) (w 0x36c45280fb1285 0x20c432582210462 0x644072876303a2 0x21e04380e50ec6))))) (q (q (q (q (w 0x4443fe8769047d 0x258442540e5822e 0x28dc42a8b331282 0x226c3fe40fb81ca) (w 0x208431980e501f6 0x91c0e88831010e 0x1d8a043c80f10ce 0x134407dc821154e)) (q (w 0x3ea118c5190992 0x29c407dc4bd0982 0x21a41a885190462 0x157c077823e8463) (w 0x73433580ff05e2 0x91e42a833b06fe 0x2a9c41087fd08c5 0xdf41ba82470ec6))) (q (q (w 0xd5c0ce80fb0a2e 0x91e144886906b2 0x2a9c41087fd0445 0x309c3b14223855e) (w 0x8c412386e50446 0x964144835910d2 0x29c2111c83f033a 0x234456b837517de)) (q (w 0x8c607b84cd049a 0xdd4123c25f08c5 0x1d8c15780fb17de 0x126432c40fb8462) (w 0xa460ce8ad704cf 0x29c4264831f048d 0x1d8c15780fb0522 0x20840ce863b0462)))) (q (q (q (w 0x20c40e88869002a 0x1d8a00ac83f0446 0x3ee06d80f7092a 0x125c0688113047d) (w 0x2a741c08617024e 0x2d84220825901f6 0x11f437480e481f7 0x3ec3c185011062)) (q (w 0x67414d851710d2 0x221c3c140e5897a 0x11d44188b7108fa 0x39613080e51042) (w 0x11d4418822108f9 0x1d8a07dc83f002a 0x2b5c24c84cd154a 0x21a431d8869033a))) (q (q (w 0x8860ce8a8f0cf6 0xe1423180710ff9 0x29c420a84c9063e 0x39407d88210442) (w 0x219c043883f002a 0x132411b4015901e 0x5600a8000810f 0x2e0a072c2650d25)) (q (w 0xa843aa40fb855e 0x162460b42218eae 0x2bc21a8a4c8447 0x8540dc845708b6) (w 0x18ec48386590d0e 0x8de5d188aa8463 0xab45c1821104ed 0xce01983a08423)))))))) (q (q (q (q (q (w 0x209a123c5351055 0x37c4144265982a 0x17602e816a81bf 0xa465db8bcb045d) (w 0x26b43c680db052d 0x10c3ab42978372 0x287c5a542a98eaa 0xb760dc86d0857f)) (q (w 0x183422c42298452 0x2bc18c42df939a 0xbae2d388e485c7 0xc4626884c10025) (w 0x1faa16fc30f05bd 0x552189c4c709b6 0x1bc18143158ffe 0x8da037c1270846))) (q (q (w 0x13422342379272 0xc6613082830502 0x94a196c117047d 0x6940d18ae511de) (w 0xaca19cc09f158a 0x4f428f42b38396 0xcb444b413d8996 0x2b2c4d982b286c3)) (q (w 0x27c5d288eb1692 0x18b2159c1b904c2 0x98404f807913b6 0xab446c43758372) (w 0xe06137837d813e 0xd861b08111112d 0xe5607080e906f9 0xbaa1dac4411251)))) (q (q (q (w 0xbae2d389090e0e 0xc0202bc0571311 0x29ea188c3110b3a 0x1b9c5f543b99652) (w 0x7b21e0c4150812 0x6423c41ed8026 0x13442ce84c1079b 0xf3600e83cc87bf)) (q (w 0x1d021f6c3fb072d 0x640f643fb95d2 0x131c26d83cc83db 0x130c26a83cc8853) (w 0x11560c68532889b 0x2adc24b80cf05fd 0x10541e640cf88c2 0x9841c0828488e3))) (q (q (w 0x11d60bf8a728703 0xbca23cc6c517a5 0xe645c0447b82fe 0x10cc569448d8746) (w 0x18cc02084648973 0xd9a020c6450986 0x3dc46842018402 0x65412e808486cf)) (q (w 0x2940af8876810b 0xd445b840a58a1e 0x49415e808a82bf 0x22e1ce817f01d6) (w 0xbf2075c0db0929 0x19245d784fd05a2 0x49631d84f7133a 0x23c215ec11908f9))))) (q (q (q (q (w 0x129c0d684e7149e 0xbf627984eb0c76 0x121a20dc3250835 0x59c0b58a17012a) (w 0x185c4d040958726 0x61e07c81868727 0x121e2ec8a030be9 0x12fe43180611039)) (q (w 0x199a13ec4ef04f9 0xfe41b944c18cf2 0xabc00044c5815e 0x1dc4180847c898f) (w 0x133e00c8013003a 0xdf2119c2330475 0x250c4528101036e 0x7aa11dc87711d6))) (q (q (w 0x226dc57f04a2 0x2a3c05644e581ce 0x2b7c57144f98cf6 0x57405982c70396) (w 0x2ac2059c6110cf6 0x2cc3bb850b820a 0x184421a83970d52 0x94c22d84570612)) (q (w 0xf4427c88030fbe 0x20544168499015a 0x134c110881509ca 0x2ce1248ad8815b) (w 0x2b60ce80ad0535 0x2d4c4a784ff046d 0x4b2269c63b0b4e 0x1d24269412d955a)))) (q (q (q (w 0xf7428244e58ae2 0x1cda27cc63b0cea 0x1ac22987e9058a 0xdc41b6806900ce) (w 0x19f445188030b06 0x12640ce87df105a 0x113c56242c5902a 0x101c32981a51286)) (q (w 0x15fc26985d716a6 0xf541ec82c51062 0x426f864d0d9a 0xb4c16882cb0eee) (w 0x18ec3ef882d058e 0x205405681bb0962 0x8ec227848e858b 0x127c31d82610566))) (q (q (w 0x21cc00085030962 0x12c428382c509f2 0x6ec40a849f0fbe 0x2159c82d015a) (w 0x160c4be84530476 0xfbc21388030e6e 0xacc418899905ce 0x12c411082c509f2)) (w 0x141c24c84b5093e 0x2b40dd87df105a 0x221902a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,52),(2,2150150839503328792265445863473156),(3,76171182113334440891064518),(4,8449622212787215507604),(5,1805979735667294212),(9,119860593524869),(10,16107044936),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(20,6980034645),(24,8117414157133615906949),(25,7637681711578803675270),(28,66800826099900788803485832),(29,309519165997576282116886839342),(31,126457260597391),(32,76472638723911762790596742),(33,16979255381),(40,436895898602676297),(41,7711459686172482257044),(43,74357498236005668173193351),(44,14429528199),(46,7342659913237203632263),(47,9335137994714801209506),(48,139102516093015),(54,2656412220204165152772),(55,522459663977790119690865098897),(58,9445818437715709108369),(60,57177960472612),(63,1135026966690889852),(66,8892267504960976068744),(67,1013427027905683604),(69,66196547653035009932132484),(71,9445872513900143747292),(73,47834259169287),(74,594279227944819266214377472145),(75,1335399),(78,1085494519158989007),(79,67),(81,5192923331761572853469155495108770),(82,436899746758959135),(85,1035947774888738918),(86,9335065928875163721814),(87,68727664648261),(88,135254628819094),(89,4169432575154934038535),(90,557121078272726585324201902213),(91,9445872508950864896200),(92,807168341448901064183173947460),(94,5839069191),(96,3099179117818564100100),(98,139103590490275),(99,7010478906672380256398),(100,633901470742767156836347150492),(101,713087618841535266176108838940),(103,5071206582151089583652033210261638),(105,69823915677937124003561619),(106,9335137994716411928752),(107,116010960257179),(111,1139536064412590180),(114,549493036447866899),(117,81922005311517),(121,8855405546411947974813),(125,68726724927517),(126,3984965149812410785837),(131,1040449725516660871),(132,2292174758727322779625587787055108),(133,47834259333127),(141,1040449722295509124),(142,117658348609669),(146,2535581008154708516508605986013250),(149,36874525164759746403885085),(150,166075907939043571336307132973025641988116),(154,9224362942036186472595),(157,9445872500154369015956),(158,633901773527669425848630968480),(160,14647097636781151133702),(161,981886983952621719),(163,3837359663229853835281),(165,37783027508572517164458028),(166,860291443549528221),(167,10804772892),(169,135254360342687),(171,1013422626704695429),(175,118211393167519),(176,1035942826683719814),(177,7637807818416556523665),(182,65893467769502251583946894),(184,116561655931021),(185,4612194982366663966773),(195,123709353992325),(196,9298167940976811278497),(203,140752589594781),(205,64985666478546918411731078),(207,16980386005),(208,1013423726283423879),(209,218259904036963),(210,224307217989731),(211,8855513641600037798089),(214,563007133193936966),(215,1013431426489106552),(218,127008023134343),(221,138552828133500),(222,454892702778236933),(223,594258674693095143397573328949),(225,11544076420),(228,563000534983155748),(231,5192903521998868706160415431975069),(232,1139542655241158743),(233,495453140528209927),(234,1026930677142986857),(235,15436406918),(239,32040297805993102333558828),(246,981900731069595794),(248,4612194982366663966756),(249,1806001728584532012),(250,72846340956972236735291524),(251,633898146455071686178555314335),(253,68725651234869),(254,10133872671),(256,69521130762155660617703578),(257,604186074244249557507080036548),(258,1008892638194090080),(259,102266259734690),(260,72542965488657643831722130),(262,1098995421160743045),(264,68723033874452),(265,626464157218677831915835392145),(268,1044961020786016365),(269,9482347117248330735751),(270,4027015194),(271,127008962273404),(272,8301998720045908992086),(273,1085494517279514710),(274,981897982155915292),(276,7858875982535073431605),(277,120956950651027),(278,4169432591649823129647),(279,80273342496881),(280,2535578531065187531721073211383828),(281,4058562946884010631206),(283,170161456479584663999728471862468642512942),(286,72544072541028086879649924),(287,131951194325124),(288,131401304367238),(291,1139537163924217958),(293,37783064370525570580578357),(294,123709353918621),(297,32039928803546089866297350),(298,950370033166598281),(299,1139543212245262498),(300,1966243),(301,132503634845858),(303,9999712309),(306,1139533865389334624),(307,121504424476732),(309,900799097895395409),(314,9335178530960543686844),(316,119687825601463186761580602),(317,67077793103919),(318,16980435031),(319,508966138500481071),(323,71335183677961896652873934),(324,16980386007),(325,9298122900028573532210),(327,4094124054),(328,4462657532085520261415322724122737),(329,76170148956014583069712434),(330,68726054076475),(331,64379912066943372080160821),(332,10256777048638680711186),(333,16980386012),(334,77379554449541171208478866),(335,140752589553823),(336,123703179010133),(340,1139528367697264668),(344,2535578526833688868117143112482836),(347,103915527094429),(349,626471413245720451389116907677),(350,118210788843667),(351,144297005587184194982026187192956491169820),(353,1842008532686258180),(358,15053020593541486313538),(362,1135023664799875122),(363,105014904504479),(365,468430992672440327),(366,8117526716334215757877),(367,454910296507981844),(369,97927603624288729399074820),(370,139102583947384),(371,16175079625),(373,64380760693736904388812860),(374,10805313564),(376,141297311711368),(378,80273342496835),(379,1010193228048634083570570797104),(380,968361338441891943),(381,32039670540121858879045636),(382,20771459326489643590805776686090076226),(383,887298196832829572),(384,896305396087570564),(385,950348591616016516),(386,124804368744580),(390,7010605009111549714574),(392,68010231742054406217244806),(393,9335047913376740253780),(394,41875225674209645930340890209701494924),(395,139103590449315),(396,3173222820734786846741),(397,11953940561512800755716),(398,11953940565911115702276),(401,959380530956247174),(406,1080982118203539588),(409,8892375591354986168456),(410,1026932878649892996),(411,1026937276696404100),(412,170161456337592939680122175484356727316486),(417,76473450277056119081025696),(419,626471413245770012429454573768),(420,563012081533165641),(421,12027664488512367419398),(422,81920394698802),(423,12027736550504854511622),(429,8154447273362359312534),(431,14430101639),(432,1080990918591660164),(433,589329584920792348176835461254),(434,1035941177416278150),(435,117111747322013),(437,9445746392767397101725),(442,3911178173518847582237),(444,125908377215139),(446,37782842847449505079640068),(447,131956831363177),(448,37782842811411361070989316),(451,1098995421161267333),(453,1139534415615606868),(455,990895282651799685),(456,9335097462319832735945),(457,1130533264211607716),(458,37782842955540295122739221),(459,15053020595190753755202),(461,923326993851793540),(463,9335151512112028041378),(464,932334193106534532),(466,67793163363561775000773786327532978220),(467,986377388634980484),(468,87421308928120),(469,119860593524899),(472,1013431426018943096),(474,1098998719897116820),(476,8560302679977648242821),(480,68010121084113462272213138),(485,9335137985916090704029),(486,131956026753228),(489,508966138500735047),(491,8892393620049025999012),(495,1080987620459790493),(501,108313439240333),(502,1010191111911868859714204352529),(504,468427692862677060),(509,8855337954478413062225),(515,66527836299334),(523,557138912068617926376648736870),(524,3837377681477190885412),(525,1044961022397030601),(529,720662262109577349),(532,1139542661952815261),(533,980482667179540401473033093178),(542,1801487135586017298),(547,25995041347459373848502278),(548,711649014467035166),(550,1139542661952872654),(554,140752589529247),(561,120960574849172),(564,73753330465034202685972497),(565,1130537661654278292),(568,8855450585157538005193),(570,8080520668436440973452),(572,2150183033198864486649485104529412),(573,9445588753034396295325),(574,14430027926),(577,118211393167510),(579,549501283926147119),(580,8389353532),(581,127008291610825),(582,9445867996554674700495),(583,2474706541639984282934696663859250),(585,118208238616711),(586,68723033743380),(592,623995533130310267332200071364),(598,436891499951816733),(601,57177154953221),(604,563003285574426692),(605,5838979091),(607,558512881428783188),(608,139104395952301),(610,37783433377475084505653256),(611,8389107741),(615,8043748803320638357534),(617,2535581006945708896400835038691381),(621,544997679734857736),(622,8389509151),(623,8389042221),(624,1135030266232471708),(626,309521583996830009007217852469),(627,563017030140862524),(642,262472305868972655100534734878),(645,3355697159),(649,68727060865116),(653,508963939410526255),(656,1040457422434017446),(657,9335137994714465665188),(658,139104395829405),(661,309519165997544756919495245870),(665,140752589529248),(668,468430990793498671),(669,802216581217963555740656402436),(671,1062977070777794724),(674,2150098843603531992132915086540804),(677,5903674260600271282311),(678,986392782670373014),(683,589329584920792349826102902918),(687,905311496569012357),(689,59380540940341),(691,508963387641036817),(695,1153060609405583580),(697,1040457421494181992),(699,57181517430806),(704,557138912068595405627115962525),(710,69521647356559219467255944),(713,1787976885251268612),(719,67074370428967),(721,508963937866719277),(728,9224385467181551575197),(730,1031448024424554697),(731,13429734148748914294828),(732,307042983687519092713074475052),(733,13429788191944442740780),(735,1085493418036633764),(737,138549069316159),(740,138546787311701),(741,138553498501207),(742,1135039063399170220),(746,15089733919009360986118),(751,13503521126143398363182),(752,32038969428721474224758790),(753,5192923329041194570895913798467746),(754,1134987380178100348),(755,2150148369366570327995353840058398),(791,9039863975001919627396),(804,901179),(806,2535563671855448907461402672087084),(813,277331515939669825596911108140),(827,1139543212379906212),(831,1751936540138848260),(832,7010483411371720622227),(833,1769950938648330244),(834,1787965337157812228),(835,414377898519330836),(836,1751958533056086060),(837,1823994134176776196),(840,131948576833616),(842,262460819450183661710485979152),(844,32038969451243320719327238),(846,3252501),(847,1153060607592603709),(850,3252503),(854,15033368663),(859,3318049),(860,3350817),(861,9335097462319832662148),(863,262463237855265752723526688774),(865,1769972931565568044),(867,1783483730447679532),(868,14499618272979467206722),(869,1819512527466643500),(870,1842030525603495980),(871,33853833920188962826453008),(873,37480611392548597034950684),(874,37480611401557445557133340),(875,454910297112125460),(876,37480611392548597035008028),(877,3350845),(878,3837359658831538847752),(880,3252549),(882,8043748802220925706402),(883,1013429776953188487),(884,16443433158),(886,3252551),(887,3318087),(889,14942340130748496445506),(890,17614380537601094445171577323042226220),(891,14610298737421724516418),(892,1031445275242807497),(893,9445872508951535780027),(895,7584145509),(898,468427692459982865),(900,80273342496875),(901,1026900988382969956),(902,900800198816596040),(903,954843394345042004),(904,1134987379439861884),(906,13466573575556983988228),(910,8412201745202163761205),(911,8892371098751414640836),(912,963850593599782998),(913,1035908187637710950),(914,1008886589873487968),(916,711654512695975969),(917,657604719426961424),(920,62127306473489),(922,1080980468465827889),(935,9003056068993060733060),(944,981897982156275784),(951,1031441426750709908),(952,118207634505758),(960,1153045213558153375),(964,307042076661112988414421516332),(967,118210788048946),(968,69218862368708617372147772),(973,56631627382820),(977,9445872513900546457788),(978,1153045214363558048),(979,6778486837),(981,1153054010859290829),(982,1002763471676183598563062243394),(983,57181517570055),(984,544758000333995134207485255828),(991,486445941139210293),(999,1139543212245614780),(1003,1044961021792911492),(1004,468429891147628597),(1005,125908377215123),(1006,1085494518890438791),(1008,76472860084835697019748486),(1010,125357748330601),(1012,2150098844208105591415719610859524),(1014,262463237818372264577114210310),(1015,18777495598732707600222072009180463110),(1016,623994622598536329341751165000),(1017,119860593524856),(1019,1085493419378811013),(1021,80273342496888),(1030,57177826041861),(1039,7181320242),(1047,16912310364),(1060,12684927108),(1065,633901769136772302178475384885),(1070,5756041750219114651709),(1072,279807395833728110513388732462),(1074,3099323249499784232966),(1078,563003284903239712),(1079,4612194980716322824245),(1080,995412629462950021),(1083,4161183766),(1084,5838905375),(1085,10604183639),(1086,954846142989500446),(1087,1040449725517078678),(1088,9002970490153102114949),(1090,1026886689765105714),(1092,414377900130246676),(1093,1139531660057640990),(1095,10805313566),(1096,4464621033075656753200),(1097,127008023134415),(1099,1040449722295435396),(1100,9003024534998502449353),(1101,118210990096519),(1104,8301750990182512992398),(1106,3557064724),(1107,9445872508951536042172),(1108,139104663568468),(1109,262470492037476332793191841836),(1110,7933005284632488460420),(1112,262474420603587145679784525828),(1115,454903698095996936),(1116,1044947826982305928),(1119,117658549485654),(1120,563003285440143392),(1124,9445818456958840709280),(1125,83021986971678),(1126,1040445326731427912),(1127,68725986730013),(1134,1819512527802187820),(1136,4026966052),(1139,1139531116677685405),(1141,4161183782),(1142,468429890140897318),(1143,119688268305299409180672066),(1144,8389492828),(1145,1884323),(1146,46733271146525),(1147,436895898602479645),(1149,7010605009111549714582),(1152,508960089106333704),(1153,4169432588350818664516),(1155,563009333223923732),(1157,563003285440069692),(1161,436895898602283028),(1162,594282856124500891624589729940),(1163,3557081110),(1164,1098995421160382485),(1165,131951999451199),(1167,66497856775239681491239059),(1168,720657307595481097),(1169,563000534983155732),(1170,1031445275242299525),(1171,11953940565911451246596),(1174,139102516822173),(1178,563017031214735452),(1179,135254360367254),(1180,563017031214342189),(1182,1013430876330582176),(1183,103909553512477),(1184,1098996520874180756),(1185,4026966036),(1186,562997787881807901),(1188,135254628819142),(1190,7584145478),(1192,60480119693382),(1193,62129387135046),(1195,138003139313814),(1196,126459139006569),(1197,1153054010859184288),(1199,1153045214363123869),(1202,4169432575156343152648),(1204,8389361724),(1205,9113547359708362563741),(1206,126457259958377),(1208,9445872513900143747260),(1210,609139043474784634827592032327),(1211,7268634220319900180553),(1213,8892371100950437871782),(1215,131956697145449),(1216,7010550965916021211281),(1217,508963939410378800),(1219,6778429460),(1222,123314344747336099095494722),(1224,1080973871395962929),(1226,110510717608056),(1230,8389509182),(1231,131954818097257),(1233,4464621031974131597329),(1234,9298185943824139460677),(1235,55529364168754),(1236,563012082606768181),(1238,4612172464368527310884),(1239,4169432588350818648072),(1240,116558836432959),(1241,68723436593188),(1242,123314603042287727034376258),(1245,1080922741421121609),(1246,6913040437),(1250,490942942623146004),(1252,53332421550148),(1255,77380587633871626173907101),(1256,57181517660230),(1258,7674777890300112208007),(1259,1139528917520589001),(1261,5838880775),(1262,6912622614),(1263,12818636853),(1264,508960089911697440),(1265,62129588469840),(1266,1153060606586691772),(1267,7932996253789706584092),(1268,508966138500931664),(1269,88521222373392),(1270,118210990170247),(1272,4462640200925449885942090529144952),(1276,8389484636),(1280,968382782207197304),(1282,1098998719897100436),(1284,127008023158985),(1285,1135030266232430748),(1287,4094124070),(1289,1031448024021835924),(1293,3394583752918373408805),(1294,3984965150914137202761),(1295,468429892825489444),(1297,1139531666433941652),(1298,9076883578784056991945),(1299,1071983720276877513),(1300,9335151509363181977757),(1302,1153054010859290825),(1303,108312969494662),(1304,37782769240639187515318308),(1305,2150192940647671120549324127567876),(1306,1085491219550249117),(1307,1040449725718405270),(1311,14428987415),(1312,481942341511979081),(1313,7382483003),(1314,1022374296796299300),(1315,8892371093253319286929),(1316,9003096605238333579428),(1317,463918595878494230),(1318,2271899778577775274351287710793772),(1321,68725651497020),(1322,981902380337037398),(1324,508962288800735305),(1325,9445818437715709124753),(1327,8892371093253386739848),(1328,1085487370991116408),(1329,5838782483),(1331,1824016129711505474),(1332,1783483733065171010),(1338,127008023060630),(1339,1108003719927685321),(1341,1044949476249747589),(1342,7674750867053080666247),(1344,20771662150577820835137273276775153670),(1350,7674638256168252850309),(1352,62265583384414002768642182),(1353,4169450606599229276177),(1355,5704687621),(1356,508960089106333703),(1357,1108003720128938134),(1359,1031445275377049801),(1360,135254359851091),(1363,68725181423645),(1364,98531217821735768293957641),(1365,1153054010859135136),(1366,6107602964),(1367,14362591329),(1369,936859236700815493),(1370,68726054076466),(1371,1098999269653364869),(1372,8560329692229227577479),(1374,9445872513900345131181),(1375,17181712592),(1376,1085491220020068512),(1377,32039854985043497655459884),(1378,67076786634805),(1379,990909029500035205),(1381,68723033915437),(1382,1139543212715376797),(1383,140752589652176),(1384,604184865318429932429323190405),(1386,123709823385681),(1387,1013430876330598560),(1388,468414496642482183),(1389,9335011878529454563485),(1392,68010194853064910488985750),(1394,15089819494550180372486),(1395,56631627382837),(1397,1010196854899879905402200621122),(1398,905310946343420049),(1399,657605269384102008),(1401,9076766447255224893572),(1403,135254360342663),(1404,10805813278),(1405,118211392823431),(1407,9076838533990616129671),(1409,127008023060627),(1410,139102651064477),(1411,716158662347915399),(1414,14430052487),(1416,87970997764105),(1417,508963937866604583),(1418,10133946418),(1419,72845344589573134576918664),(1422,86321663099000),(1423,563000534513369133),(1426,20605326119329653072614739004164243522),(1429,212945636320730510279267368964),(1430,8560329705974398500998),(1431,32039744295566358048260140),(1438,32038969451238373051219972),(1439,4169459613798484222000),(1444,55528894382100),(1447,64987363763653682459099268),(1449,62129655578703),(1450,18777495598734823404887350245725454342),(1451,900805693085909013),(1453,8486204891529061244949),(1454,130307229065376),(1455,8412417914134711410709),(1456,120960574890117),(1457,8117526773515532419205),(1458,1022421581635739802),(1459,262474420603564631530274086916),(1460,1062977070777933987),(1461,1472713363241877508),(1463,9999654948),(1464,14430027935),(1466,6912720949),(1468,436899746758762513),(1470,954878033323925636),(1473,8389492796),(1475,1139543212245614749),(1479,9482617333776198566028),(1482,1013430876330262673),(1483,9445818437715709255840),(1486,2535563671855190644012429787316228),(1487,29140078272532),(1488,8389492827),(1489,68726724976693),(1490,434223),(1491,127008023158934),(1492,508967238012370989),(1493,119989097659022580941733892),(1497,12684795957),(1499,66498779238544706290983045),(1500,716158662347989127),(1502,1040457422299799716),(1504,1139532216055480440),(1505,73753330465034204296585233),(1506,14905446626656480772125),(1507,1026935627428962436),(1508,32989308690452),(1509,66498779238544706425299091),(1510,4464621033075992297545),(1512,1031444175731146949),(1514,262469584605138265084973432836),(1516,3099179116718851145732),(1517,1035945022283628572),(1518,3911101593081782640660),(1519,120960574849181),(1521,9003074083390563582116),(1522,1260136400722547086994691650690624581949235204),(1523,1031445275242733716),(1526,66527634972710),(1527,1013430326977495200),(1528,508967237542551600),(1529,13429734148748914237484),(1530,563012083211083824),(1534,9334710100518767632471),(1535,139102583545977),(1536,77380144848943670346965168),(1538,9335034403677772824780),(1540,6912647199),(1541,8486484173537817460935),(1542,6912647190),(1543,2550390806),(1544,563012082606710813),(1545,37783470270965980770877486),(1548,1013431426018992285),(1550,2211045119104011747347490360803356),(1555,1013422629590401181),(1559,50583239565331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x447583950461 0x1f7c416867507ba 0x6ec31d82210cb2 0x2a2118c815015a) (w 0x48c035815500fa 0xb9c0b380911006 0x97439b8245061a 0x19f4179825b0262)) (q (w 0x2a9c14581790f3a 0x6ec40a850704c2 0x1a2435880010eee 0xb1c16982d10596) (w 0x67441688310462 0x196447882150546 0x2b40dd863b0442 0x504024828480fb))) (q (q (w 0x1a62048c261072a 0x9c18d843700ce 0x24422d8457114a 0xdc2013c63b0cb2) (w 0x179c048c3d507b2 0x9b422d84570636 0xe540f340a9836e 0x9c0548123914a)) (q (w 0x1a2436386df0002 0x20b416982d10596 0x18ec32c82150fbe 0x1f42d685130afe) (w 0x6ec40a822111e2 0xe540964027815a 0x85431d88eb054e 0x144c2d680270002)))) (q (q (q (w 0x88432c88f100fa 0x6ec3ef882d0c76 0x1b2a013c815015a 0x1a9c08682c9059e) (w 0x1412005c00b0d16 0x25d429f407d955a 0x17d41b88619038a 0x7a418381b10b4a)) (q (w 0x136c4d184031786 0x17b4128806b12ca 0x1a62054c57d06d2 0x97c23240ad8596) (w 0x1462086c4410002 0x141c45f812d85d2 0xb0c0e580b282f3 0x18f42d68c13072e))) (q (q (w 0x1d5c32c865d01ba 0x132c26688350167 0xf341e881790932 0x9c3ef882d1426) (w 0x9bc01580db0bda 0x4f20bcc94304c2 0x20a417588350cf6 0x36c2f68027117e)) (q (w 0x4ea09ec5071286 0x1334059413b8cf6 0xac3ef882d0932 0x8742a381de8167) (w 0x14f45d280c30b1e 0x19642d285ad173a 0x18ec26f8b830c26 0x18ac2218721008e))))) (q (q (q (q (w 0xcc405984650862 0xf4409d88350f22 0x18d45098179079a 0x6c4015813d0a52) (w 0x9844a180db04de 0xda42f68027105a 0x18d409e40b38002 0x2cc25e8001021a)) (q (w 0x1dda059c369004e 0x11c2061c7750086 0x2acc11e410d8812 0x21242a1413d86ae) (w 0x1184231862b01f2 0x88607c892482f3 0x28b2118c67d159d 0x2524086423b8cfa))) (q (q (w 0x17b41e6423d96c6 0x3cc3be425b882e 0xda407d82d313ce 0x8ec42a85a710ee) (w 0x402080ff10b2 0x10fc57b89490162 0x122c3d48a9f108a 0x119458680ce8083)) (q (w 0x1ea402086150c3e 0x1192020c43f0916 0x2b5c53b8615023e 0x145a067c43f0906) (w 0x21dc169877d031a 0x3cc07f893681e7 0x226430a8001082a 0x10412d40f3887e)))) (q (q (q (w 0x33e0798041819e 0x3341c28055047d 0x1c7c51b8357047a 0x21c44c8615019e) (w 0x10fc0208415063e 0xd6453e8a9a8083 0x3c404b830080ab 0x25c1cd40cd96c2)) (q (w 0x185402a8b6101e2 0x105418f80871132 0x163202ac041087e 0x33417f8a9b0242) (w 0x151c54f843f15ee 0x10404b80f116c2 0x118458682fe819b 0x3c404b80cd0c2a))) (q (q (w 0x336020843f16c2 0xc9c020809705fd 0x119430a8af708c6 0x125a020c43f019a) (w 0x10400e80b101a2 0x119430a861714ee 0x10621f8055019a 0x12f400e81110905)) (q (w 0xca02ac0410992 0xce22f838500b2 0xcc23383270659 0x43437284830dd2) (w 0x12f421f8259079a 0x16602a80410992 0x119c19381170e45 0x15402087a90066)))))) (q (q (q (q (q (w 0x224c24180590842 0x33621f83510dd2 0x10fc01988810741 0xd7c04b83510dd2) (w 0x108402a8041019a 0x131c32c403380b2 0xcc03f82250c76 0x132c25e84c9099a)) (q (w 0xa7a019c0410932 0x492020c4210cfa 0x183c4e8405589de 0x20041a080598502) (w 0x2052066c1cd0ada 0x722067c81b04fa 0x2b0c4ce40d1855e 0x47e0e68c0e81e7))) (q (q (w 0xac2090c0430b91 0x18ec253845b015e 0x241c4e282b0824b 0xa0416d800a844b) (w 0x8ee3088437050a 0x106202cc1cd00b1 0x49a11ec30f1462 0x179a12dc071022e)) (q (w 0x97e22b845b076e 0x9f62c18bc31061 0x8ea140c4870075 0x8e4475423b8c1a) (w 0x9242fa8239846a 0x12543ab42858afe 0x1dba145c0db01ee 0xd2c4a9429f81ee)))) (q (q (q (w 0x2ef437783d11056 0x11c0d88bc5089a 0x1c841398943106a 0xe1c3ab80db0516) (w 0x20b414f876f0df2 0x1f6c31a836904c2 0xfbc13c42b18bda 0x13c1a583850dda)) (q (w 0x154448b84f30676 0xda42e881cd0c92 0xef44668a5484f3 0x161c20d8389071a) (w 0x110412a82791056 0x1e744168ba50562 0x9e63ed832506d2 0x7042a182270089))) (q (q (w 0x89e2bb82468383 0x89c158c6ad1065 0x1d7209dc43f0276 0x1e40e581cd0bc2) (w 0x20bc113c261122e 0x23402281b10276 0x90c54682070262 0x6140b482ef05d2)) (q (w 0xbc407f811d05ae 0xcec1c6855d013e 0x20e2022c43f070a 0x6441b5882b09de) (w 0x20bc48b8227039a 0x622046c43f013e 0x23407f8127033a 0x11042e685430362))))) (q (q (q (q (w 0x18d431581c10932 0x18413c8264811b 0x5404687e10562 0x75c022855d06d2) (w 0x18d431581c1087e 0xc8c1808be70932 0xe141f383e906aa 0xe342c585870732)) (q (w 0xde419287db04aa 0x34442c40458002 0xda400a89530eba 0xf242a181b10932) (w 0x162c2ae84d709aa 0xe141c685870676 0x41bc8255064a 0x110402281ed0c6a))) (q (q (w 0x2f52046c62b0fb6 0xa94068ca630a72 0x21643b381cd00b2 0x16208ec1b7106a) (w 0xabc3ae81cd01a2 0x207c08e828b054e 0x10c413088a5036e 0x36c4a1843f01b6)) (q (w 0x2f9c1018bdf0b8e 0x1140f68001011a 0xe142ae85870676 0x18ac1928635071a) (w 0x1f6c1bc82550882 0x1661578922808b 0x21043b2808d895e 0x47606d80d190d6)))) (q (q (q (w 0x4a09dc3bd09c5 0x2c4c01d416987c2 0x27c12881e50bee 0x303201dc369002a) (w 0xec104873d01fe 0x6c42ae89b30322 0x152432786128077 0xab42fb85f516ce)) (q (w 0x1ce412881c903ca 0xec41c883f1076 0x6c4010855d013e 0x6262e588348077) (w 0x7042e685430076 0x12641f782550862 0xde41e0813b08ba 0x18ac250840d07a2))) (q (q (w 0xf840038635064a 0x11041de81ed0816 0xee21f80450fb6 0x1ce40e0c2511305) (w 0x2c1c5578839107e 0x1c2ae803b0606 0x102c20683e10942 0x11741de813b03da)) (q (w 0x10fc31583250c6a 0x1141e083ef04aa 0x1e3ed844106f2 0x9c43f6860f0a35) (w 0x1d6441d82af173e 0x1fa201dc839107e 0x6cc0db860f0a36 0x8b20ebc27704e2))))))) (q (q (q (q (q (q (w 0x13a429542278492 0xeb420681ec845b 0x13a412888ab0e4e 0x13b4113822d0bee) (w 0xabc15382ad0eae 0x1d743b183ef03ae 0xfbc01d8691011a 0x162c2c380470312)) (q (w 0x2f7c18180db0aba 0x1c5b08be70836 0xf0421f809f064a 0x1f6c2208379008a) (w 0x1f5c1c88168800f 0x9d20b4c62b0712 0x7b422683bf02f2 0x5e622086290c6a))) (q (q (w 0x91c41881c10e6d 0x30243c2418980c2 0x215c0e0874283af 0x10fc0c481c190ce) (w 0x162c2c38179081a 0xc9400381690aba 0xde402283ef04aa 0x1e00087db0882)) (q (w 0xef421781891415 0x23441a404587de 0x17da0b4c8270eae 0x10141288227045a) (w 0x1d743b1872709da 0x5e6491808d054e 0x1d143b3840516f1 0x210a0bcc17910d2)))) (q (q (q (w 0x5a40bc803b8076 0x1141c28355089a 0xf32022c0470932 0x16d426486e713aa) (w 0x8fc03886f9064a 0x18d400383870fb6 0x62620689d482f3 0x13c43c3808d0e8d)) (q (w 0x16c01c422d8306 0x89c34a4039870a 0xa9c156875d0ec6 0x152a02dc923011a) (w 0x13c402d87870226 0xfbc09d850f0922 0xec417822d0072 0x29c0c4844d02d2))) (q (q (w 0x126406d809f008a 0x2ae201cc071008e 0xdfc01c403b8b0e 0xec3b78001161a) (w 0x1f6c11f817900e2 0xa7c37c8635070e 0x47201cc325000e 0x1dbc00083e1089a)) (q (w 0x1be401c829f02f2 0x11340684045800e 0x16c20681c080b7 0xfbc02283890aba) (w 0xec3b780db0002 0x8fc0bc803900e2 0x1be431a83870fb6 0x1161928007053e))))) (q (q (q (q (w 0x1141c2835500b5 0x8fc03881790072 0xa7c19280010fb6 0x1dbc06d8635070e) (w 0xc0201cc0070df2 0x1161c6838300e2 0x1ca202dc0eb10d5 0x236287816f0402)) (q (w 0x2343f880590eb1 0xe2424884c306b2 0x14a403880190076 0x36c14f844b06d2) (w 0xef41f784990ede 0x102c21284210df2 0x18d41c3858b008a 0x401c83790fb6))) (q (q (w 0x138a01dc325000e 0xec1d383050d76 0x162c02283bd0842 0xa7c37c83870072) (w 0x18d41bc87db000e 0x11040f64007864a 0x12c16140398886 0xb040ca8bb68077)) (q (w 0x26d42f8404589b2 0x22ac3268a5280b3 0x2361ff8bcc80e3 0x34618483f706d9) (w 0x3ae1bd83cf0dc9 0x21da08ec9450241 0xc52026c8eb009a 0x4ee27081710786)))) (q (q (q (w 0x10dc02580e916d5 0x34422d89af0172 0x12e1ff830900a2 0x3f2028c03d171d) (w 0x286c20c40fd842a 0x1bac28480b882d3 0x12942dc86c9143a 0x160c56c416f89e6)) (q (w 0x112c02180268313 0x2021c0431066 0x1e0406182d316ea 0x67c067829b0716) (w 0x65614480430cf6 0x36606c82b9027d 0xd040668673080d 0x10c0138801019e))) (q (q (w 0x10e0cf81950512 0x67c021828905c9 0x202c52088468087 0xb442cf88ea819b) (w 0xe8c1ce842c819f 0x11a430a80a8827f 0x65611e87d88153 0xea0cfc9190cb1)) (q (w 0xee1b9836d0046 0x59a0e0c4a7120d 0x2372100c12f02fe 0x56a116c2d109be) (w 0x15ec114413b8276 0x58e0c181628487 0x9d61e283bf0709 0x27c27a84f30bcd)))))) (q (q (q (q (q (w 0x9ae13583fa84f3 0xa6e40084a90ea5 0xa7e08881170ff5 0xac62bd830f0e09) (w 0xa2159c4b90241 0xae6385870f0af2 0x1eaa162c57f0051 0x67c4a142c989a2)) (q (w 0x28e33c80a2833f 0xb6e26a84c30031 0xfcc49384730fdd 0xdf414286df122e) (w 0x6dc0dc8bd50cfe 0x10e421d826113b6 0x1eb41b742eb854e 0x1b2c034802d098a))) (q (q (w 0xbac452807917b2 0x10ec21c8865054e 0x276c2c1809f0c12 0x1bca175c2611596) (w 0xcf41fc86130c7a 0xdbc1b981f1034a 0x1a4259802d039a 0x24d45d082be85df)) (q (w 0x18ec30981a50b4e 0x164c23b8a4b07b2 0x1b1c36586cd05de 0x160c45280791366) (w 0x2ad215fc2611596 0x6e413086c70346 0x2e8c1368bdc85df 0x20e452485a51706)))) (q (q (q (w 0x6c441d809f0682 0x23aa178c1b9106e 0x1b7c29d81db015a 0x11dc081867f061b) (w 0x6e441b863505e2 0x205c41d809f036e 0x40e13089db0b06 0x7344ee84b30b25)) (q (w 0x6b45974315813e 0x16cc3df431b9076 0x2bc30981a5063f 0x18ec19e82cd08de) (w 0x1b3436383150636 0x27c45280791366 0x98456585831076 0x19fc178830c859b))) (q (q (w 0x40c41b843b0c6a 0x276c16681b70372 0x20ec04f8029102e 0x290a081c58304c2) (w 0x5a43ec428d851a 0x214c18782df089e 0x2af2166c57902d3 0xb4413d42df8b8a)) (q (w 0xbc62d689e884f7 0x19a2015c02b0181 0x134129430d8726 0x136418943158632) (w 0xc6e2c48b2c8627 0x1e8a191c2cd0e19 0x238424089570546 0x158c48b85a501fe))))) (q (q (q (q (w 0x1d8418d80ab039a 0x1c84182823f059a 0xe84181830117fa 0x1c2c0dc839b074e) (w 0xb36130834c8157 0x2ac387863308ce 0x2ae38582ff0606 0xbfc11f822311e5)) (q (w 0x17e41eb431b88da 0x25ec2aa851d16fa 0x23cc33e819d0c6e 0x6ac5178305047e) (w 0x1614479432585fe 0xbfc11f8325065b 0x1324118823e864b 0xc945e38337066a))) (q (q (w 0x223c56042318636 0xeec1e185010a0e 0xc6e11f82310e42 0x2da42fc855711e5) (w 0xcd417f81ab060a 0xcb411f831b0842 0xbfc11f8421066a 0x19f455f431b8636)) (q (w 0x1eda18dc31b047e 0x1c8418d870f0542 0x2118c2ff0462 0x19e44f282a30fb2) (w 0x56c42e431b860e 0x1cac18d81990e22 0x2d2438282a301b6 0x7541e183c7134e)))) (q (q (q (w 0x9843fd870d066a 0x8fc47980010446 0x8c439282ff060e 0x13bc39241998e16) (w 0x6660cc823103ab 0xbfc1bc85830e19 0xc6e17f87b70332 0x1ea43ca82b30445)) (q (w 0x1c3c3fd856d0b06 0x1c9417f83070636 0x23ca159c23f0462 0xbfc0cc821f843e) (w 0x15cc0b8813a8637 0x36c00f88f30322 0x242c22d82a3055e 0xc6c32584a70002))) (q (q (w 0x8c439283070e1e 0xc6e17f81990566 0xdb427786ed1551 0x127428486f706e6) (w 0x13cc2d288f10956 0x8fc04b88f307ae 0x28bc18382f50e12 0xc6c1bc870d0566)) (q (w 0x8c4392819905fe 0x25e0cc82ff043e 0x1fec5ff8b6f1281 0xc5c38580010372) (w 0x1c443cc8633012e 0x1fec11183228333 0xc5c385800111e6 0x48411f8679012e)))))))) (q (q (q (q (q (q (q (w 0x2ac0ccc7110332 0x2ae388823f0cf2 0x229210fc0010ff6 0x87c2de85430362) (w 0x184390894101b6 0xc1411f80010ff6 0x87e3888633012e 0x19e416f861f15e5)) (q (w 0xe9c10f8c05047e 0x6641d0839b0e22 0x18c42de85430386 0x1c4404b8305047e) (w 0xe6c1d387f30156 0x12fa055c1990742 0x740f641998242 0x436210810c83db))) (q (q (w 0x108a02fc0c500bd 0x306418840c5831e 0x62e0c58b94843f 0xd1a042c41f0109) (w 0x9641b042238c62 0x9662ca865a8463 0xa42159c5951499 0xeac267429182fa)) (q (w 0x1be0c7806e85bf 0x3aa0c7c17f039d 0x6dc5ea40eb86ee 0x52e2b5814a839f) (w 0x2005c09f0015 0xa5c11441bf837e 0x80608c8200852f 0x2a202ac02900a9)))) (q (q (q (w 0x2ac00040a98bda 0x303c07f8b4e8157 0xb7a17fc3a10892 0xe6c0e682ff02ba) (w 0x161439183a1074e 0x63a16fc23f0b16 0x185457942ff85ae 0xb7c04b83050e9e)) (q (w 0x934533872485bf 0xabc2d986cb003e 0x1e412182971366 0x1c2417a81b909be) (w 0x90e13080ab012e 0x18d416f832d0e9d 0x25c11f82430e16 0x1c8a121c721060a))) (q (q (w 0x1c38589bd1412 0x90e39082430e1a 0x160c38580070e19 0x90e12183118af2) (w 0x6dc519431789de 0x36c13b8271173e 0x93400f8467055e 0xc0c1a083170e4a)) (q (w 0x1d3c2c288f30e46 0xbd400386350e1a 0xc1404b823f0e12 0x9de12183110156) (w 0x9dc38583110451 0x25c126801f055e 0x412181d50156 0x1b1c2c98720803f))))) (q (q (q (q (w 0x3a407082df0702 0x4940d481b1174a 0xab415385a50a7e 0x15742c1896911e2) (w 0x25c117870905ea 0x1c3c253870b0002 0x23c20eac0ab003e 0x6a447985850432)) (q (w 0x754014872105be 0x2ac04b823f094e 0x756385801f0e1e 0x14fc1b185f90a39) (w 0x161404e819d0cfa 0x6a40d588f30a42 0x1c94150872105be 0x25c11f870b03aa))) (q (q (w 0x6a600f870f060a 0x1c340cac30f0329 0x8fc05588f30e3e 0x6e42bc870f012e) (w 0x14a415c87210002 0x1c8a04bc01f0352 0x11f431b80ff023e 0xc045b8844915e6)) (q (w 0x14a415c8721012e 0x2a04bc01f0352 0xe04475811f8092 0x72410a8123072a) (w 0x1a1c07480e1135a 0xae404b8725094e 0x6a429485790372 0x7c38780ab0e12)))) (q (q (q (w 0x16ea00fc7fb0002 0xf6c2fa83d3049e 0x2ae17b89ae812f 0x3a618385431349) (w 0x6a632282c1139d 0x22da063c099018d 0x68a0d5c06b04a2 0x10c419a86130a52)) (q (w 0x1ec436383c7007a 0xf615182a702b6 0x3ec4b484a30a55 0x169c14b40fb855e) (w 0x15c53d801e8393 0x161c29381a707c6 0x15e1ab8637144e 0x7a0d3c871158d))) (q (q (w 0x722089c113021e 0xcac23141d58af2 0xcc44a0421989ae 0x8be31784628453) (w 0x1ea0fec1fd0ef1 0x5aa11fc20d02c6 0x15ba121c47d007e 0x10fc57b835f05b6)) (q (w 0x162c199424f8b7a 0x2c0c02b42778642 0x79c034880480af 0x8b405680070d16) (w 0x1ebc5ba8a63106e 0x205c00081cd137a 0x210c41d87e30052 0x15b4236884104ca)))))) (q (q (q (q (q (w 0x12ec54042b99082 0x98431d82cb054e 0x694175861285b7 0x13f416d86cd01f6) (w 0x1f8c08180bd107e 0x98426f82b91076 0x994421863b019e 0x2014294846d1082)) (q (w 0x2f60008817000e 0x24c56282db03bd 0x13f400084df019e 0x1f8c29480bd0866) (w 0x210c15c863b1076 0x24e420846d04ca 0x19540dc8a1f165d 0x20ec31d80cf0af2))) (q (q (w 0x24c41b87e309be 0x210423682651086 0x3ee2d98b2e817b 0x24c41b883b017a) (w 0x1f8c31d80cf09be 0x11b442082651086 0x12ec0268a808127 0x24c16582a709fa)) (q (w 0x18ec41d87e304c2 0x210423682651086 0x8d447640938002 0x229205ec24917ea) (w 0xafa016c02f005a 0xa9c0e7410385d6 0x2f220e7c8a51286 0x17541cb4235854e)))) (q (q (q (w 0xae629585ad1366 0x3002049c093104d 0x19436742bf87c2 0x2cf4476806583ce) (w 0xaac15285e101ba 0x1e9c0dc8b4900f2 0x229216dc261037a 0xb7e00581b70966)) (q (w 0x6e407384a90d0d 0x204c003884e85eb 0x229c02f82228603 0x95c2c285bd0bc6) (w 0x6400e801e8447 0x103c24640138026 0x4400b801e8033 0x30243c340118036))) (q (q (w 0x12f4009401790b2 0x2afc4648519081e 0x6a00ec19d0037 0xb24009401b831a) (w 0x6360ce895b12be 0xea164c9bb1015 0xc62181c0e108a6 0x36c09d4305858e)) (q (w 0x5c4485845b0546 0x4a09dc4a7060e 0x8c45241718136 0x8e01689af004a) (w 0x961308b1f0449 0x2b12112c10d0a2d 0xd1454c4311886e 0xc6e0d988a4862f))))) (q (q (q (q (w 0x2dd418b80230015 0x1fa2005c57f181a 0xcfc1b841418282 0x139a18bc3f300ce) (w 0xa52191c2a70c7e 0x2b9422786c7034a 0x1a120a0c9430282 0x194436381a30622)) (q (w 0x8ca0a0c141054e 0x71c11c8249059e 0x7ec36341c784c2 0x8ce04f8c2f0d0a) (w 0x261c0dc845303e1 0x142c0e382330282 0x15fc5658a97013e 0x10a4334414184c2))) (q (q (w 0x8e65538746838f 0x1e242dd87151391 0x2cfc2f983f5042a 0x19c0f342159122) (w 0x9a421b8612852b 0x98403c85e084d3 0x73408082de80f3 0x9842858b75181a)) (q (w 0xb7e183813c859f 0x73a188c0431049 0xc9613089db17b2 0x47a04dc09b07bd) (w 0x9845658c2f152e 0x92c13680248657 0xcac0f481e30b06 0x30bc5658b3d122e)))) (q (q (q (w 0x27c54b82610646 0xcae32584a7105e 0x216210bc2170385 0x2294151839500be) (w 0x256447581dd11c2 0x7762b6885112da 0xd92196c4c30025 0x8a201fc03f00ba)) (q (w 0x3e400f405d8c6a 0x1d6c4de875c8453 0x229436989428667 0x2c5c0b880ba866b) (w 0xb0403a40bb82fa 0x83c15a40758cf2 0x1b6c1818943114a 0xc3c228848e82e3))) (q (q (w 0x2b9401d81d30612 0xb4341403b84c2 0xa6418c86a308b6 0x30bc130809f009a) (w 0x74e18485e682fb 0x203c4c8826b0be9 0x18ec1ff8280841f 0xa3614686d88503)) (q (w 0xad63ae82f51089 0x1f62181c1b90831 0x129c187816f01fa 0xa8c291416f8936) (w 0x1e2219bc3070362 0x24045f885f707b6 0x168c50781db03b2 0xa144a188a5066a))))))) (q (q (q (q (q (q (w 0xbec247428587fe 0x13cc5ba804d05f7 0x98419a86430596 0x129424d84a7152e) (w 0x25c4c6433d974a 0xffc48181710e2e 0x5b204bc4a5094e 0x2be408a8159025e)) (q (w 0x239c10981ff0132 0x1e0c3a082c102db 0xb2c382809710d2 0x36c18c8453058e) (w 0x129c24c846d067a 0x25e008814509ea 0xc642d584f31585 0xc3c4c3816f0f7e))) (q (q (w 0x11b416484f5012e 0x25e252849b013e 0x6cc16181cb0529 0x129424d8ac3131a) (w 0x38418c845307e2 0x5bc27a833d02e3 0x2e1c431416f952e 0x25c2f6816f019a)) (q (w 0x27c2368499094e 0xc241424097828a 0x5be181845b155a 0x2ea4592800b0095) (w 0x30bc0b783190ce6 0x13ac05284f30606 0x7ec140400b87fe 0x2e279800b11e2)))) (q (q (q (w 0xcd412981cb141d 0xec1cb404b9286 0x13cc27586730ce2 0x296008816c8077) (w 0x45405281630851 0x1d040a3803a814b 0xc6416380a504d6 0x21a4160804b01b6)) (q (w 0x13d43c184f3185e 0x514164800b174a 0x245a0a3c46d013e 0x8cc1be816d809e) (w 0x5be4b484df05fa 0x11b4164800b028e 0xc0c6178145152e 0x1cea0a3c09f174a))) (q (q (w 0x19e403a83430df6 0x1d60088af90582 0x1c1420083090075 0x4bc2f280ba8077) (w 0x97408a81670266 0x7fe2a680128177 0x45405d8413083e 0x1d43c3874513d6)) (q (w 0x12c18c82c70076 0x13cc1818c2f08da 0x5bc0a28ba509ea 0x2e941818c2f152e) (w 0x11ec3bf404b8bda 0x95c1608679058e 0x334417867509ea 0x51c025859b0b2e))))) (q (q (q (q (w 0x12e008809f012e 0x17442eb8861091d 0x1ccc1078a930cde 0x36c22780a51322) (w 0x98416382cb066a 0x129c40982c10936 0x129440784f50ee6 0x27c0a2880b174a)) (q (w 0x25e4c3833c80eb 0x25c03a84f50631 0x27c0a2880b08da 0x16f43df880680eb) (w 0x114c03a8acd0b4a 0x12642538813012e 0x1d64058145013e 0x8440e083b704f1))) (q (q (w 0x2e9422d8457066a 0x51e339820e8177 0x299a052c2c10149 0x204c478822d0b5a) (w 0x2ec06d8147014a 0x1dcc23682c70596 0x202c03a880f09ea 0xbda0a3c09f028a)) (q (w 0xb0c452845b03b2 0x23ac18c84eb09e6 0x203c27a8147009a 0x2a5c03a8c2f08da) (w 0x23ec1a14147813e 0x5be008817f0582 0xe5413680650465 0x204c4b484df0656)))) (q (q (q (w 0xb2c05d811502de 0x2e940a2846d058e 0x17b427a87731016 0x19654b8075028e) (w 0x6c44098677100d 0x20244528025130e 0x13d40328b750632 0x12c03a81470bda)) (q (w 0x13d40b8404b88da 0x11b4254875f012e 0x1960258a97013e 0x116a03ac00b0ec5) (w 0x39c5cf88f703a6 0x1b3c0c4409789e6 0x23840e681b3015a 0x296c11182a30eba))) (q (q (w 0xb2c1638ba50cf2 0xcaa0a3c0110e4e 0x51c3b384df0d9e 0x1d6c16580bb0076) (w 0x1d43a3800b0606 0x2e9461784f5012e 0x2e27984f5062a 0x23d4452833708b5)) (q (w 0x1d7c066882f01ce 0x11b4032800b1376 0x203a005c04b013e 0x97c1d785230be2) (w 0x19cc53381b1060e 0x201c0be82a309e6 0x13d45e288a508b6 0x2e9417a8b9f11ea)))))) (q (q (q (q (q (w 0x1d4c14d8b570526 0x984025800b1016 0x9ca005c09f08da 0xaca01dc2710daa) (w 0x2e8c15389a709e6 0x127425581ef04c6 0x3c40da801e8097 0x10fc0a94065887e)) (q (w 0x3dc3ad40758c6e 0x2ee4c3884c812f 0x336208841d0025 0x1114058861f0b61) (w 0x5fc16b82ba828f 0x1e9a0b7c0110982 0x206a0b8c5630d3e 0x12120bfc859094e))) (q (q (w 0xbc18e4189857e 0xb0417f816e805f 0xfa0b7c0110982 0x61457d8a0113be) (w 0x21340eb800710ae 0x7c42b82611692 0x2adc06d80f100ca 0x208c454843f08ca)) (q (w 0x1d0a032c86b0932 0x36c22980a50e62 0x57442f88110076 0x2dd416882c704c2) (w 0x194254876510ce 0xdec10141c190d6 0x19a431389570e9e 0x57c3f983210b8e)))) (q (q (q (w 0xb0424c80310382 0x239c08a86310322 0x194254876510d6 0xc408d41c19082) (w 0x126408a81c110ae 0x12a43b281910582 0x44435884100ca 0x74e27a87848383)) (q (w 0x1e6a0e0c8410382 0x75e0dc898708a6 0x454101c0310461 0x1d940c882c10932) (w 0xe3c118420f8952 0xb0424c81ab0e86 0x75c42b84a90eca 0x6ae420884d10ce))) (q (q (w 0x50a108c0f50461 0x8243348a290c8e 0xb041088159122a 0xd5c3748b030322) (w 0x215c10781ab1022 0x1d940e0884d03ae 0x210424c80650952 0xa7c23f406590d6)) (q (w 0x1d942548823156e 0x23c160856f0c52 0x126431887cf0b7a 0xb34232408f8cf2) (w 0x126441188a9087e 0x1d940b781d28287 0x23c42681430952 0x126443580650cf2))))) (q (q (q (q (w 0xa7c51b40659082 0xa8c16e408f96c2 0x23c40887b10af6 0xc1c4268ae710ae) (w 0x64423284630c6a 0x208c3b2843f01ee 0x210403284a7095e 0xa2402d40658932)) (q (w 0x984442408f80ca 0x10fc04784650c6a 0x126425a82af1046 0x23e032828910d6) (w 0x1e120a1c67d0319 0xb4c1af847d007e 0x67442b8b75058e 0x1d9407a829f163a))) (q (q (w 0x2c341188065011e 0x2c7407a80650286 0x58201fc08f0eca 0x1e145b885170926) (w 0x67424c8b7505a6 0xfe0328857007e 0x1e1408a81470449 0x215c01f8b7505a6)) (q (w 0x23c3b2819d0932 0xba4018403f80ca 0x67408a82310a32 0x126410141618286) (w 0x23c3b28143007e 0x6740968065033a 0x98458a80650932 0x12640b0878505a6)))) (q (q (q (w 0x1940478765007e 0xa9c15686c6807f 0x23e36781e880cb 0x1fca096c0b10025) (w 0x4b20b7c483028e 0x44103418d8906 0x70600882d68357 0xe9a0ebc011056d)) (q (w 0x4437241e98022 0x81e00888968407 0x84a107c011073d 0x4456d42138022) (w 0x94e00883ca844b 0x34a08dc0110235 0x4412a40d38022 0x95e008825684ab))) (q (q (w 0x160212ec0110685 0x440fb426b8022 0x1be008806e83ef 0x63a051c0110145) (w 0x440a6418f8022 0x3ae00880ea829b 0x88a140c0111159 0x144c42640118022)) (q (w 0xa4e16382428447 0x18dc42b829596ea 0x208c08a8185126e 0x74a14dc84103a6) (w 0x222445542ad80ea 0x13cc15282ab01ce 0xfc5d288f509d6 0xa6c40887f910be))))))))) (q (q (q (q (q (q (q (q (w 0x21aa14dc7651082 0x2a9c41142b3919e 0x17607c805c856f 0xa7c43f86ff10ad) (w 0x10fc0038387109a 0xa7e43388231152 0x1e142e8856905f1 0xaee43388571812)) (q (w 0xafe27a8b710f09 0xa7c07380570175 0x2ee14d82bb0eca 0x26a44268007056d) (w 0x21ac4338765055e 0xb7a05dc29b0176 0xfc4b4429f87de 0x21ac157828910d6))) (q (q (w 0x2ec15bc7650512 0xa6e15b829a8177 0x45422a80b10191 0x2caa064c19d0512) (w 0xade13080dd01c6 0x2f04169815f0f09 0x1c426817116ea 0x24fc02f41718536)) (q (w 0x208c0738987109a 0x2ec3b2867902e2 0x1d9415988570536 0x1dc0fa405f9082) (w 0x5c62c582770b7e 0x21fc530825514bd 0x2c0c31b81150162 0x21041ab82be83eb)))) (q (q (q (w 0x2ea02fc29b00be 0x17e14d805f05ce 0x1fcc30f86290311 0x239c12b85bd12e2) (w 0x2ee33c82c10a4a 0xa520c4c54d0fe5 0x17c42b8191022a 0x280213bc84103a6)) (q (w 0x4542af80ef0502 0x64442084f50f0a 0x2a4214dc27700be 0x2bb412d87fb025e) (w 0x4540af855f0536 0x64442084f50f0a 0x1a1213bc27700be 0x90a082c1050202))) (q (q (w 0xb1c1698785022a 0x17c13b819316ea 0x309c0b7429b90ae 0x215a0b7c193022a) (w 0xa6c0b787851812 0x41a0b7c05f04ee 0x36c58e84570862 0x9443398bf084ef)) (q (w 0xd24533429b8e86 0xab40b742b38d96 0x2a8422b42ad9082 0x18dc01f846d0632) (w 0xaee08a815d02de 0xfc13b80a50535 0x17c08a815d02de 0x29643382bb058e))))) (q (q (q (q (w 0x2c7c0fd8ba50565 0x98442f87f9007e 0x74c43380a510d6 0x210440882ad1046) (w 0x291c1588742814b 0x239c05d87f3109a 0x4540b7805f0a4a 0x6c418c82728177)) (q (w 0x4ec32a85a50a7e 0x4ee2c2863b04c2 0x299a0c4c1150311 0xb2c3658189075a) (w 0x27409d82c705a2 0x1fe423682b1109a 0x2104408816f10be 0x17c0bd815d014a))) (q (q (w 0x21ac1308acb1046 0x208a09dc743007e 0x2ee02f8b050176 0x4ec08a80c5040d) (w 0x5bc02f80bb00ea 0x74c05288411022 0xd741d840a59082 0x1e3a05dcb7102c2)) (q (w 0xe3a062c26106ba 0x145c0ab842d05d2 0x3141d882310a32 0x5bc05d878505a6) (w 0x50c02f80a50326 0x71a052c05f014a 0x9d4111886b0582 0x1fcc02b861b04aa)))) (q (q (q (w 0x57c058887f12ae 0x2c0c31b803f022a 0x17c433816f06ae 0x2c54104403f814a) (w 0x5bc581821105a6 0x29402f819104c2 0x74a01fc03f0f0a 0x2940b7803f03ea)) (q (w 0xee43fd405f9082 0x162402f848b0fba 0x2945818357007e 0x47c0f3403f82de) (w 0x299c4da82f080bf 0x185c23540a589d6 0x31633e8aaa8177 0x4ee01f84ef1065))) (q (q (w 0x1b620b7c9810425 0x7045cb417b8b46 0x8a20c4c4c1041e 0x1cc57740f181e2) (w 0x74e26c8212838f 0x1fcc04c81390355 0x60c0b1816b02ce 0x2fbc10d813e8133)) (q (w 0x4e60d7851917a2 0x4ec420804300b5 0xdc01a8be280b7 0x173404c807b041a) (w 0x1fca01ac6350382 0x59c50280d7047e 0x3c14e4037824e 0x1474066805300f6)))))) (q (q (q (q (q (w 0x7e401b82e10f4a 0x49c31a8043006a 0x118a007ca13033a 0x3c0d081af0272) (w 0x474426882300b6 0x1e140ce81451822 0x2104021886b0a02 0xfc41988670276)) (q (w 0x2f2c03783ea801f 0x2b843d889f102b6 0x3dc28c82e105d2 0xd60ce84cd049a) (w 0x94427e85670671 0x18ec04a8743006f 0x10cc085885f10de 0x10c43585010f0a))) (q (q (w 0x67401f883310ce 0x592029c13b1082 0xf7c02dc1510142 0x2c7402982e10a32) (w 0x21042808785033a 0x14e01f88330276 0x42c437863b006d 0x67409340378866)) (q (w 0x208c029813b1082 0x228404d822a80a7 0xdc3a181c7025e 0x1e1409d884110be) (w 0xfc41988670a02 0x1d9401a882300a6 0x14043c28811001e 0x4ec420804310d6)))) (q (q (q (w 0x882007c03f1066 0xabc608884d04ce 0x1440cb40358c76 0xd43b284cd049a) (w 0x10c435819d01f2 0x75a01ac13b1082 0x2d40aa814d018e 0x1d0c07a80730102)) (q (w 0xd4411803705aa 0x217c28087850752 0x674130803f1066 0x4ec420804310d6) (w 0x3e00788671022 0x210400ec67d0039 0xec201ac00f0276 0x19f40c985190032))) (q (q (w 0x25143b282e5001e 0x208c090813b1082 0x3e01f8833006a 0xb9200cc05b1639) (w 0x5e441140358996 0x21046088aa7109a 0xde433800f0276 0x57401b888b10d5)) (q (w 0x20cc43d87650276 0xdc4354051807e 0xfc3b28051006a 0x153201ac13b1082) (w 0xde07a83a905c2 0x4cc01b82e902b1 0x64c28c8517021a 0x3d41d48018806f))))) (q (q (q (q (w 0x82417086808033 0xd4c4a6885680a3 0xca411140538676 0xea44ca8053070a) (w 0x102400c8051021e 0xdc24c83df0f02 0x219c007804310d6 0x1e1409d88410326)) (q (w 0xd401f88330a02 0x2104173800e8033 0x9ca007c0190276 0x9fa00cc26f0d7e) (w 0x211201ac7890492 0x2d4c3794037800e 0x169c36584ab093a 0x1d5201fc2a70a26))) (q (q (w 0x2082028c00f0016 0xba029c00f0016 0x8dc05c89b30b4e 0x129c37086ed0d96) (w 0x29a453384eb09de 0x18ec1ff886d0a1e 0x16e1238858805f 0x1be3b380610ead)) (q (w 0x22aa039c04310c5 0x10c41a4035806a 0x1bdc5d5836e80f7 0xc5c561408188f2) (w 0x184c2a28299086a 0x19435281a304d2 0x27c4a188a5046a 0x2e94130863b1272)))) (q (q (q (w 0x2a5c0a0886f0692 0xbac1774065801e 0x137c24a88a5046a 0x123a04ac00f174a) (w 0x6dc084843b09ee 0x9845c188e10b5a 0x9b408140998c76 0x26e04f800f055e)) (q (w 0x25404d89a90131 0x206a04ac09f09fa 0x1c7204cc00f0016 0x3ca04dc5950b32) (w 0x21b427985df09d6 0x2e8c60e81fa8143 0x2d615384890a06 0x299a047c8b1011d))) (q (q (w 0xc2c53340b9895a 0xaa063c40106e6 0xb2c4d98283009a 0x52c079402b84c2) (w 0x13dc1a081ad09fa 0x31a066c00f0ad6 0x1c64050817700d6 0x13d436186cb0d66)) (q (w 0x26cc467809f174a 0x31e00785830372 0x7ea06bc4d50659 0xa94138404b8096) (w 0x1ec41340f384c6 0x3d6188881680f7 0x3e6007800b1001 0x92411383fd0429))))))) (q (q (q (q (q (q (w 0x40e2e8856d051a 0x2012085c1991059 0x1cc41d40438086 0xa84030831080e7) (w 0x292087c26500f6 0x2baa052c00f0aca 0x1394007411d8956 0xe42d880128243)) (q (w 0x13340438ad70176 0x2ee0a3826a810f 0x21a00dc67d0035 0x2f401f40878302) (w 0x3c49c857f1352 0x21c3ad403f8c76 0x27c53340bd8ef6 0xaf400f41398d96))) (q (q (w 0x35c193820315f6 0x10fc51184670986 0x4640cd413b8c66 0x223c0624119825e) (w 0x303451f8950818b 0x7ac0e5806c825f 0x4d610f813480db 0x1bd209fc0210209)) (q (w 0x182452c843504f6 0x39c18d80f30dae 0x7f20a2c30f013e 0x3dc0e94147822a) (w 0x52e007806f0e6e 0x4b20a8c6790021 0x2e2096c11502be 0x3dc00440b982ea)))) (q (q (q (w 0xa243b34009887e 0x8bc1da41558eb2 0xa94095415981ee 0x1e408086990c86) (w 0x984169850b0506 0xdc4b6412b813e 0x15b42bc843f020e 0x7a083c117001e)) (q (w 0x1de203bc0771606 0x1d720adc8391812 0x5963be81638256 0x2b4027867312a1) (w 0x7345ba8bed03ce 0x5d6007809f181a 0x2fc0ba80ef1621 0x303407f855f003e))) (q (q (w 0x2e7c11d40ef8322 0x1d1c54b88f701ce 0x2dd45f682d30eea 0x3bc007809f039a) (w 0x1dea077c46d000e 0x5d65ba89bd05a6 0x174409740ef81de 0x3bc27a877c825f)) (q (w 0x81a077c15b161a 0x2912006c00d022e 0x7143bd85590372 0x3fc43b891705a6) (w 0xe2423e83070652 0x7c1ab86370b12 0x45e00680771606 0x1b640bd829f01f9))))) (q (q (q (q (w 0xfc17a83190596 0x1dec3ba87a7130e 0x2e94236809f09ea 0x15c04d8369002a) (w 0x3f40a38a7481fb 0x3be0778a09022e 0x187c09a40fd85ce 0x120c0c6889b0502)) (q (w 0x3fc613847d0abe 0x4ac169875d10ee 0x674097877d10a2 0xda407780fd002a) (w 0x21dc07f8a7481fb 0x1dec0b98786822f 0x4f4183811705a6 0xda4173801500ae))) (q (q (w 0x3f4245810d0512 0x77440d405781de 0x15e43be803705a6 0x15c2bf80150ada) (w 0x1dea01bc369001e 0xe24194883709ea 0xd5c006801f00ee 0x15e42ae80371606)) (q (w 0x54173800f00ae 0xda400780570afe 0x4c576808a801b 0xde1b381a701ee) (w 0x213a02bc9ed0019 0x4ea03bc859137a 0x15c078807713ae 0xcca02bc007001a)))) (q (q (q (w 0x1c01b8057119e 0xde006815f022a 0x27b40b38137003d 0x4c30a862115a2) (w 0x5c42c582c7025a 0x45442c807716ea 0x15e006815f030a 0x4b4009835b0add)) (q (w 0x5c42c585bd03ee 0x340c2815f022a 0x1494009408b8cf2 0x3be006815f11ce) (w 0x244c54b831b0475 0x26f440c875b16be 0x26e04d809f039a 0x3bc04d82b51035))) (q (q (w 0x7da045c46d0116 0x7c09b816705c2 0x18543108ad113da 0x5c42c5812d0026) (w 0x340af8185022a 0x4945a4881881df 0x46400f40fd84c2 0x61412d8aed0abe)) (q (w 0x1d72086c00d022a 0x3f406d810d0136 0x22c02b84df119e 0x17b41b4846d006e) (w 0x26f441b405781de 0x15e07780571072 0x70c1c8808901d5 0x19a4186862712ae)))))) (q (q (q (q (q (w 0x10a400985c70642 0x454160855f11ce 0x18c4006815f030a 0x97c33980588113) (w 0x13cc275817d0d9a 0x2d6c254831b01e6 0x21445d2809f0eba 0x36c48f820880b3)) (q (w 0x10a40448845130e 0x57c0c281150582 0xb1c1004089801a 0x5fc0df817d0412) (w 0x206c02c808910b2 0x11b40978839006e 0x340c2811502ba 0xde02b8369002a))) (q (q (w 0xdc006811514e9 0x206c553875c806f 0x2ec097805790b2 0xcc0208357002a) (w 0xda401b828916e2 0xce0068185022a 0x15fc00a80ef12b1 0x22e201bc369001e)) (q (w 0xd5c43f812d04aa 0x157401b86371606 0x36019800d022a 0x187c31280d912e1) (w 0x1740788937003e 0x30340ba80ff049e 0x19e405b843f125a 0x21440b14033801a)))) (q (q (q (w 0x10fc49680330efa 0x2c4d88b748067 0xde006800f0132 0x5c144815b0066) (w 0x3414a88588067 0x622020c185022a 0x19e40c284651766 0x171405140598c66)) (q (w 0x302c121861f0382 0x135406b8b7108fe 0x19e431980b700b2 0x454006843f0082) (w 0x3414a4059830a 0x20e2044c185022a 0x10414480890132 0xce019800d00b2))) (q (q (w 0x18c18386dd04b1 0x474093894111e2 0x5d436680ff0c6a 0x13cc0258c0d137a) (w 0x1dfc3b9877d01ee 0x233c27a814f0e8e 0x2e9426f800d013e 0x10400e815a8083)) (q (w 0x1dd2020c0330bda 0x15c5ba82d30472 0x192c01b815b0286 0x5da020c0410066) (w 0x250405083070e0a 0x1b0c30a86b70e32 0x2f6c025847f0d96 0x233c044880910a2))))) (q (q (q (q (w 0x2e9426f800d013e 0x16621f811502ba 0x164044801b1071 0x22404c401b8bda) (w 0x50c02b4059801a 0x6c02c80891072 0x6e01980410c96 0xce5ba812f1235)) (q (w 0xdc1648b0502ca 0x3400b828902b6 0x1b3405540178036 0xc6c07981db03b2) (w 0x13427582b70bc2 0x2e9404f84f311d6 0x2c143ae8293006f 0x215414488390132))) (q (q (w 0x224404885110b2 0x5c0ae8115030a 0x5e00d800d08da 0x24f440d81590025) (w 0x126432683ad0042 0x23c45d1823706fa 0x40423e82b91502 0x56c28184fb01fe)) (q (w 0xbb43ae88eb10ee 0x4ac16984f50a16 0xcc3be885110aa 0x6c130800d013e) (w 0x5c31d84df174a 0x25044bb88388067 0x1d745ed8009024e 0x211431a819f055e)))) (q (q (q (w 0x34404843f0392 0x19418282428013 0x214442a80091036 0x4540c280891012) (w 0x5c31d803302ba 0x2600d800d08da 0x1dec58282db0e8d 0xb4c02e877f0f0e)) (q (w 0x3fc0888877003e 0x4ac3b34017813e 0xce5d380088037 0x2c140dc80790e8d) (w 0x17416487870ef6 0x7c2f682d30396 0x44400b8877122e 0x3404f803301fe))) (q (q (w 0x1d4004843f036a 0x75406340178012 0x2e9c3b8805d0ef6 0x3c27a877f0ee6) (w 0x137c0048547001a 0x5e0048075002e 0x51c43b82890b85 0x10600b803301fe)) (q (w 0x7543d2867d0f05 0x1740c3877b0026 0x7c0ce889305a6 0x3fc088814710ee) (w 0x10fc0da800f0066 0x54c02080170012 0x5e0048637087e 0x2062019c35d16e1)))))))) (q (q (q (q (q (w 0x1494008805105b6 0x2404f85ed0cf2 0x3c006800b103a 0xc408d4041802e) (w 0x1d5416083130063 0x1dd408a8033030a 0x2c412800909ea 0x14600b800d001e)) (q (w 0x19cc59288610119 0xdc16584f309d6 0x10402983ff00a2 0x2c40198013075a) (w 0x2431b846d013e 0x1dd408a8ba501f2 0x2c412881d09ea 0x10600b800f001a))) (q (q (w 0xb2c147804d0181 0x2e943d3898702f6 0x1c14057831c80a3 0x28421e81770006) (w 0x68c35b87190c26 0x1b2c36181f30dc2 0x27c02580c70d8e 0x984004854708da)) (q (w 0x207427a8ba501f2 0x233c31d84df0016 0x3c00680170082 0x1b0c08e81fa8007) (w 0xbc0bb86b30d72 0xffc27988190152 0x137c4678003007e 0x2e9440e84f50082)))) (q (q (q (w 0x3404f80f90016 0x5c0048547001e 0x210c0a188688007 0x20fc0a888368017) (w 0x2c00d40418512 0x19e40b4401b8f0e 0xa240218041107e 0x5c004800f001a)) (q (w 0x218c00d40418006 0x5c00180f50082 0x55c1ae81ec8037 0x2c4103847d08fe) (w 0xb4c0aa887701fe 0x18dc42187870256 0x2d52029c0030012 0x1bc428184fb069e))) (q (q (w 0x142c43b81010586 0xa24021877905a6 0x151c006809f00a6 0x2a5c23682610012) (w 0x6c00b800301ea 0x32200dc00300e6 0x21a400580538cfa 0x2431b80411086)) (q (w 0x6c00b800301ea 0x1061ef81608017 0x229422c81b101d1 0x2d74020876701ce) (w 0x1fc30d84310c56 0x210c058803302a6 0x3d40048637001a 0x61408a80170006))))) (q (q (q (q (w 0x15e00585ed0036 0x55416084290061 0x15c00585ed030a 0x6c08a80330006) (w 0xcbc08d40318012 0x18c42e381b10a86 0x39c41b88a50a4e 0xcc0098031028a)) (q (w 0x3d400486370162 0x6c08a8073002e 0x15c02182890016 0x23ba005c003001a) (w 0x21dc1198503020a 0x2a5c169850b0037 0x205c41d8779174a 0xc626f8261013e))) (q (q (w 0x208409581430ea9 0x6a021c81d0eea 0x216c2858ba505a6 0x137c130809f0f06) (w 0x1264119401b952e 0x1d1c5d2850b0a32 0x6c0a1867d0ebe 0x9840218aa7152e)) (q (w 0x2c018819d09be 0x10aa00dc0170006 0x2d443b8231027e 0x4ac169850309f6) (w 0x27c40e88010eea 0xc0058009001a 0xc600d85ed002e 0xc5c56284351585)))) (q (q (q (w 0x8b4363868b0346 0x19418c80e10596 0x4840a087730692 0x151c006846d013e) (w 0x2a5c00d84df0012 0x18ec0078ba50062 0x13743bf401b8016 0x6e005801b0b2e)) (q (w 0x205c410814300a5 0xc641ee807c8063 0x1ce2021c09f133a 0x14e031806b010a) (w 0xe9403881b90479 0xb2c36680530122 0x11b404f83ad0086 0x34402883b09be))) (q (w 0x2e945538759107e 0x2c4019801280a7 0x11d202bc1150c6e 0x5341028a910106) (w 0x4cc2a68aff0382 0x45431b8013088a 0x59830a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,52),(1,118204480102453),(2,2150150839503328792265445863473156),(3,15369674953),(4,126458266452021),(5,118205822337077),(6,14430052405),(7,983093),(8,9445872508951670333652),(9,14631420108),(10,16107044936),(11,118211795025973),(12,262463237560104336745761579014),(13,118208104038453),(14,16175079637),(15,9798992004),(17,4169432588350818525189),(18,37783064348007572443668500),(19,1013427578130604118),(20,6980034645),(21,4612064353235237044245),(22,4630945797),(23,11419241678048401636142860455335700169036541558816),(24,74356870961101929045557332),(25,127008023109791),(26,168798831488418879556253251218025040265260),(27,18777495633400771577484742610859048989),(28,117112150016204),(29,307041168601522567406644592660),(30,11049004890157140067525744064880060684137241047310402702393388),(31,37783101304554912416809013),(32,72544072586067931779293341),(33,2535563672762180197191217190445086),(34,1139527814250373253),(37,4612190474916397015093),(38,4161183751),(40,20605326109426132795198163352948015108),(41,37222745107635628721855715871675555870),(42,37783101322572060175294530),(43,127008023085215),(44,571996005928771911616382083168),(45,1035945570361876582),(46,125908511531141),(47,17614380527693644051928506820032872452),(48,139102516093015),(54,257513290607175251758164344836),(55,7896165816038547464220),(59,1135033565236396085),(60,32040371439821719597195270),(61,117656066457686),(64,9683608122195457773608370584168550675278865694724),(67,8301994210401518330004),(70,4464621033075992436809),(71,1248986028123342570653207471258249135862644740),(72,57179906842632),(73,15034138720),(74,2535581006945635086907642112188469),(75,1026937823028871196),(78,1085494519158989007),(79,67),(82,8276225887504803995549158743752757),(84,8449153783441662746641),(86,32038969473761318856179718),(89,557137699674391536141433643068),(91,9445872508950864896200),(92,122407650382614130822717457),(94,564568667850705008541019914268),(97,1139528367697281054),(98,1085491218744082462),(99,2535578531065556538670587270570028),(101,713087618841535266176108838940),(102,309517050155985988886263668780),(103,8187715631),(104,3837359663229853835334),(105,8523427206779434082451),(106,9335137994716411928752),(111,1139536064412590180),(114,549493036447866899),(125,2535571103425283869833352236613676),(129,11327987038224252927322762488834485770860816990212),(131,968391026933571637),(132,2292174758727322779625587787055108),(133,117656066662507),(135,1139528361791397984),(137,10671546500),(142,123315045764145496264917058),(143,262469282558110257122470076420),(144,37783101304554911611502645),(145,309517050192870463236485709832),(146,309518863323345474195628064788),(156,3911146634575614427180),(161,16175079581),(165,42041176329768196813401965545256091664),(167,10804772892),(169,135254360342687),(180,633901769136785821773651845173),(182,39036219867143),(183,5131994380771038290536745527312529),(189,2515298597342057131388100264968220),(190,3394588265863916724254),(197,1013430876330254481),(199,77380292445404361280184477),(202,37782769240634789804285988),(209,218259904036963),(210,224307217989731),(212,1153060609204117661),(221,138552828133500),(222,454892702778236933),(228,7858875987483077419061),(231,37782842964543095861051410),(232,1139542655241158743),(239,32040297805993102333558828),(244,120406322233476),(248,4612194982366663966756),(255,7600977397156595081366),(267,11879620740),(268,1031441426414805140),(270,4027015194),(274,1139527817203277981),(281,2535563671553217339956758638018564),(282,68723436593172),(288,131401304367238),(293,37783064370525570580578357),(294,123709353918621),(297,1139543211171373213),(299,139104396026033),(300,33853944789819433645621292),(302,9335137973273452036256),(303,18112881605794428115308804302046478356),(316,32040113275494275551428652),(318,604187283170015074506712358929),(322,92798869817133080146781569783158117811322747812544532),(323,71335183677961896652873934),(325,7896165812190323589173),(328,544757999522153730336105742449),(331,7858875984734298349621),(336,123703179010133),(340,1139528367697264668),(354,66528037494869),(359,32040371606473048892735519),(365,33853834127383134330069021),(369,97927603624288729399074820),(371,16175079625),(378,454916894383054877),(381,1360489753783627899615129455100681574703742980),(384,1135024212408041544),(392,123709286219860),(396,3173222820734786846741),(399,4612154448319139577909),(401,563003285439995957),(402,2535563670042023171950323676889092),(410,37480611379035049373696020),(442,3911178173518847582237),(448,37782842811411361070989316),(458,37782842955540295122739221),(474,1098998719897116820),(502,1010191111911868859714204352529),(547,25995041347459373848502278),(554,140752589529247),(586,68723033743380),(617,2535581006945708896400835038691381),(623,8389042221),(658,139104395829405),(665,140752589529248),(678,986392782670373014),(713,1787976885251268612),(731,13429734148748914294828),(751,13503521126143398363182),(752,32038969428721474224758790),(755,2150148369366570327995353840058398),(827,1139543212379906212),(836,1751958533056086060),(844,32038969451243320719327238),(846,3252501),(859,3318049),(865,1769972931565568044),(867,1783483730447679532),(869,1819512527466643500),(870,1842030525603495980),(871,33853833920188962826453008),(873,37480611392548597034950684),(876,37480611392548597035008028),(880,3252549),(920,62127306473489),(922,1080980468465827889),(935,9003056068993060733060),(979,6778486837),(984,544758000333995134207485255828),(1010,125357748330601),(1019,1085493419378811013),(1030,57177826041861),(1039,7181320242),(1072,279807395833728110513388732462),(1074,3099323249499784232966),(1078,563003284903239712),(1084,5838905375),(1086,954846142989500446),(1106,3557064724),(1120,563003285440143392),(1125,83021986971678),(1127,68725986730013),(1136,4026966052),(1141,4161183782),(1144,8389492828),(1146,46733271146525),(1147,436895898602479645),(1152,508960089106333704),(1163,3557081110),(1168,720657307595481097),(1185,4026966036),(1204,8389361724),(1205,9113547359708362563741),(1206,126457259958377),(1208,9445872513900143747260),(1215,131956697145449),(1219,6778429460),(1231,131954818097257),(1239,4169432588350818648072),(1241,68723436593188),(1242,123314603042287727034376258),(1246,6913040437),(1261,5838880775),(1264,508960089911697440),(1265,62129588469840),(1276,8389484636),(1298,9076883578784056991945),(1306,1085491219550249117),(1322,981902380337037398),(1331,1824016129711505474),(1355,5704687621),(1363,68725181423645),(1377,32039854985043497655459884),(1378,67076786634805),(1386,123709823385681),(1392,68010194853064910488985750),(1398,905310946343420049),(1431,32039744295566358048260140),(1438,32038969451238373051219972),(1458,1022421581635739802),(1466,6912720949),(1490,434223),(1492,508967238012370989),(1500,716158662347989127),(1512,1031444175731146949),(1522,1260136400722547086994691650690624581949235204),(1528,508967237542551600),(1529,13429734148748914237484),(1542,6912647190),(1544,563012082606710813),(1559,50583239565331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x27441b81b90329 0x20fc3ac805300b2 0x2a9c0ae800d100a 0x5c001801b0062) (w 0x14e00580090c6e 0x14cc33e80410ec5 0x2a9c029803300ae 0x5c00486370062)) (q (w 0x6c0c2800b0006 0x4a410e86c68063 0x304415781670346 0x1154309875505c2) (w 0xcc02b84310082 0x205c5d2863b02a6 0x98431b8547103a 0xce2f68185022a))) (q (q (w 0x10c56282cb03bd 0x207c2698ba50c76 0x54c02b8431075a 0x6c0ae80310066) (w 0x5c001800b09be 0x151c236809f04c2 0xa1a001c0090c6e 0x19e42de8011016e)) (q (w 0x2f42004c09d0a4e 0x18d400f874f01a6 0x149c2ae810700ba 0x25b44cf87e5013a) (w 0x2e006800f0006 0x96416383ad03fd 0x4541ca80cf11d6 0x1dcc26f88f1004a)))) (q (q (q (w 0x13d412584a70646 0x2a9c3a98143100a 0x27440585790afe 0x1f9400488130c76) (w 0x20042ae899f12da 0xc2c1800d0016 0x1843c34003801e 0x26001800f0eee)) (q (w 0x1dc02d89bd01bd 0x19d2005c003001e 0x1c642798b750bbe 0x25c436182c70c72) (w 0xa8c15582a505e6 0x95c33c8ba5030a 0x1b2c05c808e801b 0x30345ba811f0596))) (q (q (w 0x6c40d9867700b6 0x250c47080dd01c6 0x37c0038803001a 0x20c4129875705b6) (w 0x13d4004810b013e 0x3c2778835174a 0x17c48b400d8006 0xaac06e804d0396)) (q (w 0x1e9c4c381bd0032 0x89406f87570372 0xc007809f000e 0x232c0b7401784c2) (w 0x52c39b82d9008a 0x3dc26c80df04fa 0x18cc0c2806f00a2 0x200c01183ff0bda))))) (q (q (q (q (w 0x13bc41a8017001a 0x13d40048ba50896 0x6600780030216 0x26bc03381e10bc1) (w 0x2ea44308035076e 0x13ac3398bf1011a 0x6401b82cb09e6 0x3400b880307fe)) (q (w 0x27c5d284ef106a 0x2400780030216 0x7a45e8400d89ea 0x219442780bf0662) (w 0x62c14882a30f4e 0xc1c39887451772 0x21c12684cd1026 0x112c001806f01ee))) (q (q (w 0x5e130800f13b6 0x6cc0db84fd17c9 0x5c1ba80790602 0x21e4004801d10d2) (w 0x43c049810b013e 0x984001807b13b6 0xdca004c00d001e 0x23c42db8bf30766)) (q (w 0x3604f8091023a 0x1ac0bb886d14cd 0x1b3435b8713001a 0x27c02586cb0d12) (w 0x5dc017400d919e 0x1b2c36686b7014a 0x8d200bc8cf013e 0x16cc53340198056)))) (q (q (q (w 0x27c0038829052e 0x112c46780190d96 0x137c001882d174a 0x344de80c68037) (w 0x5a006cba509be 0x13cc1ff88290152 0x6c401800d007e 0x27c5d288cf0032)) (q (w 0x20b400784df0896 0x20a2006c00309ea 0x5e00180070392 0x6e3b980070ef5) (w 0x1d5a006c4ef0019 0x20a441882db146a 0x24c04f8007002e 0x5e001882d001a))) (q (q (w 0x3fc1638ae10eed 0xe46068b75059e 0x93426687b1007a 0xabc41487570432) (w 0x20c405981c90546 0x9845d2863b003a 0x34049819d09be 0x200c007828b105a)) (q (w 0x5200bc003002e 0xfb4367401f803a 0x1a4406809106e6 0x73c1928439005a) (w 0x1b340d180e50c26 0x2e9413080190d8e 0x27c26f80cd0c76 0x12dc04880808047)))))) (q (q (q (q (q (w 0x38c4b489210946 0xabc03c80db01ba 0x276c04f8023092a 0x26cc07d402b84c2) (w 0x7c01581b9052e 0x67426f844b013e 0x2e94001800d0126 0x7442d401f802e)) (q (w 0xc0068093003e 0x1c04b80bc803f 0x14641708ae08057 0xcc41da81130026) (w 0x93426686350432 0xac3a9880701ee 0x42200dc01b033a 0x125403c80dd01c6))) (q (q (w 0xae13089db013e 0xac00d80cd0129 0x21e426f844b013e 0x6e00180930392) (w 0x27e44f1849915a9 0x24c0ce801f0036 0x2400b8003001a 0xc27a80928013)) (q (w 0xb0447a8756801b 0x2dd416382f30546 0x19e412b801100b6 0x6ec061800f030a) (w 0x2892008c003102a 0x25ac4018a5516ca 0x9740b481a90262 0x6442928679031e)))) (q (q (q (w 0xa8c18c82a9058e 0x37c3d3898705ea 0x205441880110016 0xc0dd80c3001e) (w 0x24c00684ef0012 0x344092400b8006 0x13c091813904da 0x2cf411989170092)) (q (w 0x2a5c5d28969185e 0x20b440a84a70646 0x24c00584df013e 0x24c27780030012) (w 0xc03d400b8006 0x141c08781ba802f 0xc00780090016 0x24013800a8037))) (q (q (w 0x200200fc003001e 0x52410e402d85ce 0x1e406e89690d32 0xb40118495055e) (w 0x207413089db013e 0x6c00f80291042 0xc7a011c0090016 0x26cc0168b2f0616)) (q (w 0x207441080230372 0x6c26f801f0052 0x2404f800b174a 0x101403681e48017) (w 0x1b4c36c817b0416 0xcd4070801b8016 0x205454b882d0126 0x7e0018009174a))))) (q (q (q (q (w 0x1340be84a505f5 0x7bc16586430206 0x2c130809f003e 0x3440a8a97105a) (w 0x3c00484eb09e6 0x278200fc0030126 0x2b0c35b89b50196 0xb2c33986cb0d9a)) (q (w 0x250c47083190366 0x27c27984eb003e 0x205441680930016 0x24001800d174a) (w 0xebc33985f0803f 0x116c0be825f0bce 0x23dc25484f30556 0x2c04f88f501ce))) (q (q (w 0x2440a882d0126 0x129414240238006 0x134275817d088e 0x20b4049800b013e) (w 0xc0078009102a 0xa60068023003e 0x248459e816d1201 0x38447081b3015a)) (q (w 0xb2c01d817b01b6 0x27c00f83ff0052 0x20b4049800b04c2 0x6145d28815152e) (w 0x2400181bb0186 0x6a00fc00d0046 0xc64165817b07fe 0x7c3d3898701c2)))) (q (q (q (w 0x24c005800d0046 0x2e9440a8a97105a 0x2b12006c0030012 0x2940d285ad04f2) (w 0x48436586cd11e2 0x137c31d84a70646 0x20b440a8ba5001a 0x24049800b013e)) (q (w 0xc04984ef0006 0xc0048027001b 0x30340d1401b801e 0x1400fc59301ca) (w 0x1b1c130809f036e 0x21f45768734800b 0x1dd42f68021101a 0x6c43c800b058a))) (q (q (w 0x8606d8009001e 0x2294010801f01d9 0x1a7431d809f000a 0xc4426f80190d8e) (w 0x2c00d82c5103a 0x3c004800d174a 0x7c401082e2800b 0x1600281b9130e)) (q (w 0xc4440e83750055 0x2c006801b058a 0x200200fc00f0012 0x1b842e88095000a) (w 0x7c00c86c700aa 0x207418884df0c76 0x141c5d2801b058a 0x27c004800b001a))))))) (q (q (q (q (w 0x1c4144005801e 0x15e42c180031006 0x13bc004c00f000a 0x1c00e899e8017) (w 0x2c049800f000a 0x140406240078006 0x14003897f0fca 0x2c0498009001e)) (q (w 0x13d400840078006 0x1c002857f1062 0x26277800f0006 0x1fdc33b821701a9) (w 0x24049801703a2 0x15fc00181bb00b6 0x1c00780050ada 0x9041f285fe8013))) (q (q (w 0x5ac05382450026 0x1240bb81e30a9a 0x1acc1d688c101fe 0x169412c8381008e) (w 0x1b0c163839504da 0x944788c2f0466 0x1d5c0a7877702fa 0x129c19184df174a)) (q (w 0x2a9c1258a9709ea 0x15744168831102a 0x142bc857f0b06 0x13bc001800f000e) (w 0xa8401640098012 0x240498027002a 0x142bf85830006 0x24a004c00f000e)))) (q (w 0x2004005c2a109de 0x1c00285831006 0x20a2006c003001e 0x15e400488190016) (w 0xc0078007000a 0x1001a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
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
  have u111 := (R u47 Z2382 47)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4103,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1068 85),Z2029,Z2909⟩,⟨Z284,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2220 u108 108),Z3318⟩,⟨(R u27 Z524 27),(R u101 (R u65 Z1698 65) 101),(R u63 (R u47 Z2401 47) 63),Z3742⟩,⟨Z807,Z1857,(R u20 Z2666 20),Z3976⟩⟩,⟨⟨⟨Z35,Z4120,Z35,Z35⟩,(R u85 Z1109 85),Z2054,(R u121 Z2936 121)⟩,⟨Z344,Z1496,Z2336,Z3420⟩,⟨(R u76 Z593 76),Z1750,Z2488,Z3854⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),(R u101 (R u85 Z2745 85) 101),Z4000⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4138 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1171 85),(R u121 Z2096 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u1 Z408 1),(R u96 Z1542 96),Z2359,Z3496⟩,⟨(R Z669 u69 69),Z1773,Z2591,Z3914⟩,⟨Z928,(R u101 Z1935 101),Z2792,(R Z4038 u90 90)⟩⟩,⟨⟨⟨Z139,(R Z4157 u124 124),Z139,Z139⟩,(R u57 (R u27 Z1239 27) 57),(R Z2164 u108 108),Z3205⟩,⟨Z469,(R u96 (R u92 Z1639 92) 96),Z2378,Z3635⟩,⟨(R u47 Z734 47),Z1811,Z2649,Z3956⟩,⟨(R u20 Z1001 20),(R u101 Z1985 101),Z2838,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4107,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1077 21),Z2042,(R u57 Z2924 57)⟩,⟨Z293,(R (R (R u27 Z1367 27) u59 59) u155 155),(R u47 (R u37 Z2278 37) 47),Z3323⟩,⟨(R u27 Z531 27),Z1723,(R u47 Z2437 47),Z3756⟩,⟨(R u96 Z811 96),(R Z1868 u108 108),Z2679,(R Z3983 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4125,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1129,Z2058,(R u121 Z2940 121)⟩,⟨(R Z374 u136 136),Z1510,Z2342,Z3430⟩,⟨Z618,Z1754,Z2541,Z3897⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1901 101),Z2765,Z4004⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4143,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u20 Z1189 20),(R u121 Z2109 121),(R Z3155 u127 127)⟩,⟨(R u1 Z421 1),(R u27 Z1565 27),Z2366,Z3522⟩,⟨Z678,Z1785,Z2607,Z3941⟩,⟨(R u20 Z943 20),(R u101 Z1939 101),Z2797,(R Z4042 u90 90)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4163,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u57 (R u27 Z1251 27) 57),Z2168,Z3209⟩,⟨Z479,(R u96 (R u92 Z1645 92) 96),(R u47 Z2383 47),Z3642⟩,⟨(R Z774 u111 111),Z1818,(R u20 Z2654 20),Z3961⟩,⟨(R (R (R u20 Z1014 20) u28 28) u148 148),(R u101 Z1997 101),(R Z2856 u127 127),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4111 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1083 21),Z2046,(R u57 Z2928 57)⟩,⟨Z300,(R u21 Z1456 21),(R u101 Z2311 101),Z3351⟩,⟨(R u76 Z542 76),Z1727,Z2475,Z3774⟩,⟨(R u96 (R u76 Z815 76) 96),(R u37 Z1875 37),(R (R Z2699 u84 84) u124 124),Z3992⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4129,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1140 21),Z2064,(R u121 Z2977 121)⟩,⟨Z386,Z1520,Z2346,Z3469⟩,⟨Z647,Z1758,Z2560,Z3905⟩,⟨Z883,(R u37 Z1907 37),Z2769,Z4009⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4148,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u20 Z1201 20),Z2126,Z3168⟩,⟨(R u65 Z443 65),(R u63 (R u27 Z1571 27) 63),Z2370,Z3547⟩,⟨Z704,Z1796,(R (R Z2619 u59 59) u179 179),Z3948⟩,⟨(R u27 Z954 27),Z1958,(R u63 Z2811 63),(R Z4046 u90 90)⟩⟩,⟨⟨(R u76 Z176 76),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u47 Z2183 47),(R u63 (R u47 Z3227 47) 63)⟩,⟨(R u76 Z489 76),(R u96 (R u92 Z1651 92) 96),(R u47 Z2389 47),Z3651⟩,⟨Z781,(R (R Z1843 u44 44) u164 164),Z2658,Z3968⟩,⟨(R u21 Z1050 21),Z2016,(R (R Z2880 u64 64) u184 184),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4116,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1105 85),Z2050,(R u121 Z2932 121)⟩,⟨Z334,(R u85 Z1475 85),Z2329,Z3385⟩,⟨Z551,Z1734,(R (R Z2484 u108 108) u111 111),Z3820⟩,⟨(R u96 (R u76 Z820 76) 96),(R u101 Z1889 101),(R u37 (R u21 Z2719 21) 37),Z3996⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4134,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1144 21),(R u57 Z2076 57),Z3105⟩,⟨Z403,(R u96 Z1530 96),Z2351,Z3475⟩,⟨Z660,Z1763,(R (R Z2567 u58 58) u178 178),Z3909⟩,⟨(R u20 Z898 20),(R u37 Z1913 37),Z2777,Z4013⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4152,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1222 96),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z455,(R u96 Z1587 96),Z2374,Z3602⟩,⟨Z720,Z1800,Z2644,Z3952⟩,⟨(R u20 Z990 20),(R u47 (R u37 Z1969 37) 47),(R u63 Z2815 63),Z4080⟩⟩,⟨⟨(R u76 Z185 76),(R u27 Z1352 27),Z2211,(R u96 Z3305 96)⟩,⟨(R u76 Z500 76),(R u37 (R u1 Z1672 1) 37),(R u47 Z2395 47),Z3668⟩,⟨(R (R Z800 u12 12) u32 32),Z1848,(R u20 Z2662 20),Z3972⟩,⟨(R u85 Z1062 85),Z2023,Z2888,(R Z4097 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4104,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1069 85),Z2030,Z2910⟩,⟨Z287,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R Z2221 u108 108) u111 111),Z3319⟩,⟨(R u27 Z528 27),(R u101 (R u65 Z1703 65) 101),(R u63 (R u47 Z2402 47) 63),Z3746⟩,⟨(R u76 Z808 76),(R Z1865 u108 108),(R u20 Z2667 20),Z3977⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4121 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1110 85),Z2055,(R u121 Z2937 121)⟩,⟨Z346,Z1500,Z2339,Z3424⟩,⟨(R u92 (R u76 Z594 76) 92),Z1751,(R u57 Z2490 57),Z3866⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1895 101),(R u101 (R u85 Z2746 85) 101),Z4001⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4139,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1180,(R u121 Z2100 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u1 Z411 1),Z1546,Z2361,Z3517⟩,⟨(R Z670 u69 69),Z1774,Z2592,(R Z3915 u124 124)⟩,⟨(R (R Z930 u84 84) u90 90),(R u101 Z1936 101),Z2793,(R Z4039 u90 90)⟩⟩,⟨⟨⟨Z141,Z4158,Z141,Z141⟩,(R u57 Z1242 57),(R Z2165 u108 108),Z3206⟩,⟨Z476,(R u96 Z1641 96),Z2379,Z3637⟩,⟨Z761,Z1813,(R u20 Z2651 20),Z3957⟩,⟨(R (R (R u20 Z1010 20) u28 28) u148 148),(R u101 Z1987 101),Z2839,Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4108,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),Z2043,(R u57 Z2925 57)⟩,⟨(R Z296 u69 69),Z1447,(R u47 (R u37 Z2287 37) 47),Z3325⟩,⟨(R u27 Z532 27),Z1724,(R u47 Z2439 47),Z3765⟩,⟨Z812,(R Z1869 u108 108),Z2685,(R Z3984 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4126,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),Z2059,(R u121 Z2942 121)⟩,⟨(R Z375 u136 136),Z1517,Z2343,Z3441⟩,⟨Z621,Z1755,Z2547,Z3899⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R Z1904 u69 69) 101),Z2766,Z4006⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4144,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1192,Z2117,Z3158⟩,⟨(R Z429 u137 137),(R u63 (R u27 Z1566 27) 63),Z2367,Z3524⟩,⟨Z681,Z1787,(R (R Z2615 u59 59) u179 179),Z3942⟩,⟨(R u27 (R u20 Z944 20) 27),(R u101 Z1940 101),Z2802,(R Z4043 u90 90)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4165 u124 124),(R u20 Z160 20),(R u20 Z160 20)⟩,(R (R Z1282 u90 90) u91 91),(R Z2169 u108 108),Z3210⟩,⟨(R Z480 u12 12),(R u96 Z1648 96),(R u63 (R u47 Z2385 47) 63),Z3644⟩,⟨(R Z775 u111 111),Z1831,Z2655,Z3962⟩,⟨(R (R (R u20 Z1015 20) u28 28) u148 148),(R u101 Z2000 101),(R Z2858 u127 127),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4112,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1084 21),Z2047,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z326 u5 5),(R u21 Z1458 21),(R u101 Z2320 101),Z3352⟩,⟨(R u76 Z543 76),Z1728,Z2476,Z3810⟩,⟨(R u76 Z816 76),(R u37 Z1879 37),Z2700,Z3993⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4130 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1141 21),(R u57 Z2067 57),(R u121 Z2978 121)⟩,⟨Z400,(R Z1521 u32 32),Z2347,Z3470⟩,⟨Z648,Z1760,(R (R Z2562 u58 58) u178 178),Z3906⟩,⟨(R u20 Z894 20),(R u37 Z1908 37),Z2770,Z4010⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4149,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1206 u32 32),Z2135,Z3178⟩,⟨(R u65 Z446 65),(R u63 (R u27 Z1572 27) 63),Z2371,Z3548⟩,⟨Z715,Z1797,Z2641,Z3949⟩,⟨(R u27 Z956 27),(R u37 Z1959 37),Z2812,(R (R Z4047 u90 90) u124 124)⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2185,(R u63 (R u47 Z3231 47) 63)⟩,⟨Z492,(R u96 Z1656 96),(R u63 (R u47 Z2390 47) 63),Z3661⟩,⟨Z786,(R (R Z1844 u44 44) u164 164),Z2659,Z3969⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2017,(R (R Z2881 u64 64) u184 184),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4117,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),Z2051,(R u121 Z2933 121)⟩,⟨Z335,(R u85 Z1481 85),Z2330,Z3412⟩,⟨Z556,Z1735,(R Z2485 u111 111),Z3823⟩,⟨(R u76 Z821 76),(R u101 Z1890 101),(R u37 (R u21 Z2720 21) 37),Z3997⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4135,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1154 u151 151),(R u57 Z2080 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z404,Z1536,Z2353,Z3489⟩,⟨(R Z665 u69 69),Z1765,Z2588,Z3910⟩,⟨(R u20 Z899 20),(R u101 Z1932 101),Z2778,Z4014⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4154,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1223 96),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3183 u58 58) u190 190)⟩,⟨Z459,(R (R Z1605 u91 91) u127 127),Z2375,Z3604⟩,⟨Z723,Z1801,Z2646,Z3953⟩,⟨(R u20 Z992 20),(R u37 Z1970 37),(R u63 Z2823 63),Z4081⟩⟩,⟨⟨(R Z190 u84 84),(R u27 Z1353 27),(R (R Z2217 u108 108) u111 111),(R u96 Z3306 96)⟩,⟨Z503,(R u37 (R u1 Z1677 1) 37),(R u63 (R u47 Z2398 47) 63),Z3670⟩,⟨(R u76 Z804 76),Z1850,(R u20 Z2663 20),Z3973⟩,⟨(R u85 Z1064 85),Z2024,Z2906,(R Z4098 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4105,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1073 85),Z2031,Z2911⟩,⟨Z288,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2222 u111 111),Z3321⟩,⟨(R u27 Z529 27),(R u101 (R u65 Z1704 65) 101),(R u47 Z2404 47),Z3749⟩,⟨(R u96 (R u76 Z809 76) 96),(R Z1866 u108 108),Z2674,(R Z3978 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4122,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),Z2056,(R u121 Z2938 121)⟩,⟨(R Z349 u69 69),Z1506,Z2340,Z3425⟩,⟨(R u76 Z596 76),Z1752,Z2511,Z3868⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1896 101),Z2753,Z4002⟩⟩,⟨⟨⟨Z87,Z4141,Z87,Z87⟩,Z1182,(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨(R u1 Z415 1),(R Z1551 u90 90),Z2362,Z3519⟩,⟨Z671,Z1775,Z2593,Z3916⟩,⟨Z936,(R u101 Z1937 101),Z2794,(R Z4040 u90 90)⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4159,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u57 Z1245 57),(R Z2166 u108 108),Z3207⟩,⟨Z477,(R u96 (R u92 Z1643 92) 96),Z2380,Z3639⟩,⟨(R Z772 u111 111),Z1814,Z2652,(R Z3958 u124 124)⟩,⟨(R (R (R u20 Z1011 20) u28 28) u148 148),(R u101 Z1988 101),Z2842,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4109,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),Z2044,(R u57 Z2926 57)⟩,⟨(R Z297 u69 69),(R u21 Z1449 21),(R u101 Z2307 101),Z3327⟩,⟨(R Z534 u12 12),Z1725,(R u47 Z2444 47),Z3769⟩,⟨(R u96 Z813 96),(R Z1870 u108 108),(R (R Z2695 u84 84) u124 124),Z3990⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4127,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1131 21),Z2060,(R u121 Z2943 121)⟩,⟨(R Z377 u136 136),Z1518,Z2344,Z3446⟩,⟨(R Z640 u5 5),Z1756,Z2548,(R Z3901 u90 90)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1905,Z2767,Z4007⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4145 u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u20 Z1194 20),Z2122,Z3166⟩,⟨(R u65 Z434 65),(R u63 Z1569 63),Z2368,Z3525⟩,⟨Z683,Z1788,(R (R Z2616 u59 59) u179 179),(R Z3944 u90 90)⟩,⟨(R u27 (R u20 Z945 20) 27),(R u101 Z1941 101),Z2803,(R Z4044 u90 90)⟩⟩,⟨⟨(R Z163 u12 12),Z1305,Z2170,(R u63 (R u47 Z3225 47) 63)⟩,⟨(R Z481 u12 12),(R u96 (R u92 Z1649 92) 96),(R u47 Z2387 47),Z3645⟩,⟨(R Z776 u111 111),(R (R Z1839 u44 44) u164 164),(R u20 Z2656 20),(R Z3964 u90 90)⟩,⟨(R u21 Z1044 21),(R Z2009 u111 111),Z2859,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1085 21),Z2048,(R u121 Z2930 121)⟩,⟨Z331,(R u21 Z1462 21),(R u101 Z2322 101),Z3375⟩,⟨(R u76 Z545 76),Z1729,(R (R Z2482 u108 108) u111 111),Z3816⟩,⟨(R u96 Z817 96),(R u37 Z1885 37),(R u37 (R u21 Z2710 21) 37),Z3994⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4131,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),(R u57 Z2070 57),(R u121 Z2980 121)⟩,⟨Z401,(R Z1524 u32 32),Z2348,Z3471⟩,⟨Z651,Z1761,(R (R Z2563 u58 58) u178 178),Z3907⟩,⟨(R u20 Z896 20),(R u37 Z1910 37),Z2771,(R Z4011 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4150,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1216 96),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z449 65),(R u63 Z1573 63),Z2372,Z3598⟩,⟨Z718,Z1798,Z2642,Z3950⟩,⟨(R (R Z983 u84 84) u91 91),(R u47 (R u37 Z1960 37) 47),Z2813,(R Z4048 u90 90)⟩⟩,⟨⟨Z180,(R (R Z1313 u58 58) u154 154),(R u47 Z2188 47),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u76 Z496 76),Z1659,(R u63 (R u47 Z2392 47) 63),Z3663⟩,⟨Z792,Z1845,(R u20 Z2660 20),Z3970⟩,⟨(R u85 Z1060 85),Z2019,(R (R Z2884 u64 64) u184 184),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4118,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),Z2052,(R u121 Z2934 121)⟩,⟨Z336,(R u85 Z1487 85),Z2332,Z3415⟩,⟨(R Z564 u91 91),Z1737,(R (R Z2486 u108 108) u111 111),Z3824⟩,⟨(R u96 (R u76 Z822 76) 96),(R u101 Z1891 101),(R u101 (R u85 Z2736 85) 101),Z3998⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4136,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),Z2086,(R u57 Z3111 57)⟩,⟨Z405,(R u96 Z1540 96),Z2356,Z3491⟩,⟨(R Z666 u69 69),Z1770,Z2589,Z3911⟩,⟨Z903,(R u101 Z1933 101),Z2790,(R Z4036 u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4155,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1228 96),Z2150,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z465,(R u96 Z1636 96),Z2376,Z3613⟩,⟨Z724,Z1808,Z2647,Z3954⟩,⟨(R u20 Z993 20),(R u47 (R u37 Z1972 37) 47),(R u63 Z2824 63),Z4082⟩⟩,⟨⟨Z247,(R u27 Z1355 27),(R (R Z2218 u108 108) u111 111),(R u96 Z3310 96)⟩,⟨(R Z510 u90 90),(R u37 (R u1 Z1678 1) 37),(R u63 (R u47 Z2399 47) 63),Z3690⟩,⟨Z805,Z1851,Z2664,Z3974⟩,⟨(R u85 Z1065 85),Z2025,Z2907,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4106,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2033,(R u57 Z2923 57)⟩,⟨Z291,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2276,Z3322⟩,⟨Z530,Z1712,Z2435,Z3752⟩,⟨(R u76 Z810 76),Z1867,Z2676,Z3979⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4124,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),Z2057,(R u121 Z2939 121)⟩,⟨Z353,Z1507,Z2341,Z3427⟩,⟨(R (R u76 Z613 76) u108 108),Z1753,(R u121 Z2516 121),Z3896⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1898 101),Z2764,Z4003⟩⟩,⟨⟨⟨Z88,Z4142,Z88,Z88⟩,(R u20 Z1188 20),(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨(R u1 Z417 1),Z1553,Z2365,Z3521⟩,⟨Z672,Z1782,Z2594,Z3940⟩,⟨(R u27 (R u20 Z941 20) 27),(R u101 Z1938 101),Z2796,(R Z4041 u90 90)⟩⟩,⟨⟨⟨(R u20 Z151 20),(R Z4162 u124 124),(R u20 Z151 20),(R u20 Z151 20)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2167 u108 108),Z3208⟩,⟨Z478,(R u96 (R u92 Z1644 92) 96),Z2381,Z3641⟩,⟨(R Z773 u111 111),Z1817,Z2653,Z3959⟩,⟨(R (R (R u20 Z1013 20) u28 28) u148 148),(R u101 Z1996 101),(R Z2853 u127 127),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4110,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),Z2045,(R u57 Z2927 57)⟩,⟨(R Z298 u69 69),(R u21 Z1452 21),(R u101 Z2310 101),Z3328⟩,⟨(R u76 Z539 76),Z1726,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3773⟩,⟨(R u76 Z814 76),(R u37 Z1873 37),(R (R Z2698 u84 84) u124 124),Z3991⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4128,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),Z2061,(R u121 Z2945 121)⟩,⟨Z383,Z1519,Z2345,Z3449⟩,⟨Z645,Z1757,Z2551,Z3904⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1906 37),Z2768,Z4008⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4146,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u20 Z1195 20),Z2124,Z3167⟩,⟨(R u65 Z437 65),(R u27 Z1570 27),Z2369,Z3545⟩,⟨Z688,Z1791,(R (R Z2618 u59 59) u179 179),Z3947⟩,⟨(R u20 Z946 20),Z1957,Z2806,(R Z4045 u90 90)⟩⟩,⟨⟨(R u76 Z172 76),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u47 Z2181 47),(R u63 Z3226 63)⟩,⟨(R u76 Z486 76),(R u96 (R u92 Z1650 92) 96),(R u63 (R u47 Z2388 47) 63),Z3649⟩,⟨Z777,(R (R Z1842 u44 44) u164 164),(R u20 Z2657 20),Z3967⟩,⟨(R u21 Z1046 21),Z2011,Z2862,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4115,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1103 85),Z2049,(R u121 Z2931 121)⟩,⟨Z333,(R Z1470 u157 157),(R Z2325 u111 111),Z3384⟩,⟨(R u76 Z547 76),Z1732,(R (R Z2483 u108 108) u111 111),Z3817⟩,⟨(R u96 Z819 96),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2716 21) 37),Z3995⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4133,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1143 21),(R u57 Z2074 57),(R u121 Z3039 121)⟩,⟨Z402,(R u96 Z1529 96),Z2349,Z3473⟩,⟨Z657,Z1762,(R (R Z2565 u58 58) u178 178),Z3908⟩,⟨(R u20 Z897 20),(R u37 Z1911 37),Z2776,(R Z4012 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4151 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1217 96),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z450 65),(R u96 Z1582 96),Z2373,Z3601⟩,⟨Z719,Z1799,Z2643,Z3951⟩,⟨(R (R Z986 u84 84) u91 91),(R u37 Z1961 37),(R u63 Z2814 63),Z4079⟩⟩,⟨⟨(R u76 Z182 76),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3304⟩,⟨(R u76 Z498 76),(R u37 (R u1 Z1666 1) 37),(R u63 (R u47 Z2394 47) 63),Z3665⟩,⟨(R (R Z798 u12 12) u32 32),Z1847,Z2661,Z3971⟩,⟨(R u85 Z1061 85),Z2022,(R (R Z2885 u64 64) u184 184),Z4096⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4119,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),Z2053,(R u121 Z2935 121)⟩,⟨Z343,(R u85 Z1490 85),Z2335,Z3417⟩,⟨(R u76 Z592 76),Z1749,(R Z2487 u108 108),Z3825⟩,⟨Z830,(R u101 Z1892 101),(R u101 (R u85 Z2742 85) 101),Z3999⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4137,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1169 85),(R u121 Z2093 121),(R u57 Z3112 57)⟩,⟨Z406,(R u96 Z1541 96),Z2358,Z3495⟩,⟨(R Z668 u69 69),Z1772,Z2590,Z3913⟩,⟨Z908,(R u101 Z1934 101),Z2791,(R Z4037 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4156 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1231 u84 84),Z2161,Z3204⟩,⟨Z466,(R u96 (R u92 Z1637 92) 96),Z2377,Z3632⟩,⟨(R u47 Z731 47),Z1809,Z2648,Z3955⟩,⟨(R u20 Z995 20),(R u47 (R u37 Z1973 37) 47),Z2829,Z4083⟩⟩,⟨⟨(R Z272 u5 5),(R u27 Z1358 27),(R (R Z2219 u108 108) u111 111),Z3317⟩,⟨Z512,(R u101 (R u65 Z1692 65) 101),(R u47 Z2400 47),Z3703⟩,⟨(R u96 Z806 96),Z1854,(R u20 Z2665 20),Z3975⟩,⟨(R u85 Z1066 85),Z2028,Z2908,Z4100⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
