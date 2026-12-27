import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2601304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 57349) (lf 57349)) (node (lf 6715398561535624495238) (lf 138554572243056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7896134315035445444742) (lf 16712081641)) (node (node (lf 24740957921293) (lf 10940022812) (lf 24740957921293) (lf 24740957921293)) (lf 1450033) (lf 14966972615) (lf 141303419363537)) (node (node (lf 12147990677) (lf 17046986878) (lf 12147990677) (lf 12147990677)) (lf 16711688373) (lf 122060220711062) (lf 141304359002305)) (node (node (lf 1302559) (lf 14362894422) (lf 1302559) (lf 1302559)) (lf 140200551866527) (lf 140202699579551) (lf 3457321))) (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (lf 11342749833) (lf 114912455614601) (lf 1941613)) (node (node (lf 87420906365063) (lf 139648446742556) (lf 87420906365063) (lf 87420906365063)) (lf 132503030849681) (lf 62128917192777) (lf 1859763)) (node (node (lf 12282159251) (lf 139649252048936) (lf 12282159251) (lf 12282159251)) (lf 16845856923) (lf 16980336853) (lf 9482770506747171569856)) (node (node (lf 35736342732817) (lf 116561655005256) (lf 35736342732817) (lf 35736342732817)) (lf 12953575613) (lf 1892579) (lf 3408183))) (node (node (node (lf 11074183301) (lf 3539321) (lf 11074183301) (lf 11074183301)) (lf 4094042157) (lf 1794255) (lf 69826572574823)) (node (node (lf 6493974569610265067656) (lf 138549069316126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550856883) (lf 132506252353737) (lf 17114816731)) (node (node (lf 1237141) (lf 105565330604086) (lf 1237141) (lf 1237141)) (lf 139100906021045) (lf 1135030266031079580) (lf 3482023)) (node (node (lf 15101075617) (lf 136353669906516) (lf 15101075617) (lf 15101075617)) (lf 46734412161093) (lf 1612349146650951718) (lf 3162439))) (node (node (node (lf 1122313) (lf 92368640737296) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 1941709) (lf 140203773452463)) (node (node (lf 7748434236364146507923) (lf 14228414548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396149973036613654) (lf 186922681532436) (lf 1720444884026638398)) (node (node (lf 120409073901723) (lf 109964048269376) (lf 120409073901723) (lf 120409073901723)) (lf 69823350956091) (lf 52232641437727) (lf 3211543)) (node (node (lf 12148121765) (lf 139653010145376) (lf 12148121765) (lf 12148121765)) (lf 56630687899719) (lf 57731273269289) (lf 3391821)))) (node (node (node (node (lf 548871) (lf 3359079) (lf 548871) (lf 548871)) (node (lf 26940786663433) (lf 139654889193596) (lf 26940786663433) (lf 26940786663433)) (lf 1646665) (lf 16712016041)) (node (node (lf 86321394720901) (lf 105563585773596) (lf 86321394720901) (lf 86321394720901)) (lf 35737416605737) (lf 14966972559) (lf 141303419314385)) (node (node (lf 14295670933) (lf 11274838056) (lf 14295670933) (lf 14295670933)) (lf 1581225) (lf 1827035) (lf 141304358904033)) (node (node (lf 7010483411371519295630) (lf 15436636262) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 140200551768223) (lf 9371954918371161129118) (lf 3195179))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318609442) (lf 1044945627757707400) (lf 13429788193594314407980)) (node (node (lf 96217938911367) (lf 98966650126366) (lf 96217938911367) (lf 96217938911367)) (lf 132503030833297) (lf 123709085573321) (lf 991317)) (node (node (lf 14429708439) (lf 13087703092) (lf 14429708439) (lf 14429708439)) (lf 35738222026781) (lf 16980386005) (lf 3162371)) (node (node (lf 10625756950164884652048) (lf 13422649416) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12953559217) (lf 129757943185604) (lf 3522871))) (node (node (node (lf 1543626759) (lf 3391869) (lf 1543626759) (lf 1543626759)) (lf 7315365933) (lf 1053962173398220994) (lf 69826572574767)) (node (node (lf 7674638256168252850312) (lf 12080021539) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482805) (lf 8855446076609906966728) (lf 2072701)) (node (node (lf 1220745) (lf 116560447045686) (lf 1220745) (lf 1220745)) (lf 139101174472877) (lf 53332690034775) (lf 3178761)) (node (node (lf 1351843) (lf 126458199326806) (lf 1351843) (lf 1351843)) (lf 117111747322053) (lf 131407143297191) (lf 3375433))) (node (node (node (lf 9740205138888510980100) (lf 9664225296) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228243471) (lf 5436465223) (lf 8855513644349823500462)) (node (node (lf 29139004465157) (lf 15033720928) (lf 29139004465157) (lf 29139004465157)) (lf 105015642742935) (lf 117112082825364) (lf 141304358985919)) (node (node (lf 33537319477275) (lf 126456722931776) (lf 33537319477275) (lf 33537319477275)) (lf 69823350956079) (lf 123710025195679) (lf 3277083)) (node (node (lf 1368103) (lf 136354877866086) (lf 1368103) (lf 1368103)) (lf 98530627489893313900199942) (lf 66527500509225) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3506535) (lf 1204357) (lf 1204357)) (lf 10920940888539839889416) (lf 12101532530700077023300) (lf 136904835670185)) (node (node (lf 112710479126669) (lf 116558702215196) (lf 112710479126669) (lf 112710479126669)) (lf 35737416572945) (lf 53331750412361) (lf 8892402629997261095088)) (node (node (lf 30238650327059) (lf 117659019165736) (lf 30238650327059) (lf 30238650327059)) (lf 4228358203) (lf 14967070931) (lf 141304224751809)) (node (node (lf 8191210140627843072142) (lf 16107044931) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738356260897) (lf 1585320401457250336) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3506545) (lf 4630814725) (lf 4630814725)) (lf 1925293) (lf 647235) (lf 16175177901)) (node (node (lf 1187857) (lf 13087522846) (lf 1187857) (lf 1187857)) (lf 7084346957107568115856) (lf 123709085573265) (lf 696373)) (node (node (lf 100615985488019) (lf 123157382692916) (lf 100615985488019) (lf 100615985488019)) (lf 68723839311925) (lf 16980385949) (lf 3252619)) (node (node (lf 12953329823) (lf 138551887888456) (lf 12953329823) (lf 12953329823)) (lf 1597507) (lf 129757942939812) (lf 3375425))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 12249124497688531337228) (lf 110621361574202983892762670)) (node (node (lf 10134659219) (lf 12885426211) (lf 10134659219) (lf 10134659219)) (lf 12148056213) (lf 8855446076609772716176) (lf 17249050861)) (node (node (lf 32437673631771) (lf 12214689846) (lf 32437673631771) (lf 32437673631771)) (lf 139100905971869) (lf 69825498701911) (lf 3211535)) (node (node (lf 1351717) (lf 138552827412566) (lf 1351717) (lf 1351717)) (lf 13490495621) (lf 1071984270166769830) (lf 3490121))) (node (node (node (lf 13490004103) (lf 123154966773776) (lf 13490004103) (lf 13490004103)) (lf 12819243183) (lf 7449731143) (lf 62129856716849)) (node (node (lf 10182981059645083369476) (lf 1925283) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 16711606453) (lf 188022797295638) (lf 1153061709118554334)) (node (node (lf 10477894764999764770828) (lf 136352327729216) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 69823216672799) (lf 140202833862863) (lf 3244321)) (node (node (lf 56628540203047) (lf 16108052592) (lf 56628540203047) (lf 56628540203047)) (lf 113812943986823) (lf 15638257865) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (lf 92919941079177) (lf 12101532530700077006856) (lf 1941739)) (node (node (lf 1171471) (lf 15771861020) (lf 1171471) (lf 1171471)) (lf 91882494582086001678942224) (lf 53331750395977) (lf 2056419)) (node (node (lf 47832446984199) (lf 15771959336) (lf 47832446984199) (lf 47832446984199)) (lf 12685107355) (lf 16846119067) (lf 141303956250849)) (node (node (lf 35736342749213) (lf 16912449603) (lf 35736342749213) (lf 35736342749213)) (lf 1441187619047702560) (lf 193520556703776) (lf 3391797))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (lf 1532067) (lf 1679555) (lf 16980484269)) (node (node (lf 82209907429036952849055752) (lf 123155906297886) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8855301943827363070096) (lf 114912724066449) (lf 17181909224)) (node (node (lf 118209782210711) (lf 131953475846196) (lf 118209782210711) (lf 118209782210711)) (lf 95509714816837451367415836) (lf 16980222109) (lf 3326211)) (node (node (lf 10805813393) (lf 126458065109076) (lf 10805813393) (lf 10805813393)) (lf 1630403) (lf 1612349146718330950) (lf 3506497))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 14027432077) (lf 140203907735759)) (node (node (lf 12013723795) (lf 1597603) (lf 12013723795) (lf 12013723795)) (lf 1396149973036613654) (lf 14698602707) (lf 2089087)) (node (node (lf 102815008792731) (lf 138550679928886) (lf 102815008792731) (lf 102815008792731)) (lf 9298023808194401632412) (lf 69825498701855) (lf 3490065)) (node (node (lf 10773132750418740527108) (lf 15772418144) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 14295801989) (lf 62129454243913) (lf 3244363))) (node (node (node (lf 11342585993) (lf 138548129792016) (lf 11342585993) (lf 11342585993)) (lf 16040452263) (lf 14027448519) (lf 111225344864161882050265136)) (node (node (lf 99516339626131) (lf 16644333688) (lf 99516339626131) (lf 99516339626131)) (lf 16711606441) (lf 122609976533143) (lf 1148555359906676926)) (node (node (lf 12684894365) (lf 13423370312) (lf 12684894365) (lf 12684894365)) (lf 140200686117039) (lf 122610245099679) (lf 3326247)) (node (node (lf 127004935774343) (lf 16913358972) (lf 127004935774343) (lf 127004935774343)) (lf 127008023109831) (lf 132506789404841) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (node (lf 8486322024707362447522) (lf 139654083887216) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 8486430125394151096454) (lf 16175145161)) (node (node (lf 42333143965709) (lf 92369446043676) (lf 42333143965709) (lf 42333143965709)) (lf 35737416622121) (lf 16040714439) (lf 141303419363505)) (node (node (lf 14295474325) (lf 98967321215016) (lf 14295474325) (lf 14295474325)) (lf 1482921) (lf 999917328870719638) (lf 141304358969585)) (node (node (lf 86441664369572614550798358) (lf 15033172035) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015642808479) (lf 140202699514015) (lf 3506473))) (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (lf 15637815465) (lf 1044949476249747652) (lf 68727060930637)) (node (node (lf 96217938927759) (lf 10603487262) (lf 96217938927759) (lf 96217938927759)) (lf 132503030833321) (lf 53331750363153) (lf 1728691)) (node (node (lf 14429642899) (lf 100067638165556) (lf 14429642899) (lf 14429642899)) (lf 9224227824150620029082) (lf 14698586269) (lf 9482770506746634698944)) (node (node (lf 53328528777233) (lf 117661166649416) (lf 53328528777233) (lf 53328528777233)) (lf 12953575601) (lf 15638225093) (lf 3424567))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 7315267629) (lf 1925327) (lf 62129856897103)) (node (node (lf 7674566190327676371080) (lf 139648580960286) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282388627) (lf 123709085524113) (lf 17114816699)) (node (node (lf 1319063) (lf 12214362166) (lf 1319063) (lf 1319063)) (lf 139100906021021) (lf 1135026967093543068) (lf 3514795)) (node (node (lf 8265006124671624773776) (lf 138552693194836) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 46734143692805) (lf 131407277777095) (lf 3211591))) (node (node (node (lf 40134925950983) (lf 98965710602256) (lf 40134925950983) (lf 40134925950983)) (lf 3288719399) (lf 1679501) (lf 131407143362735)) (node (node (lf 1220629) (lf 14362001443) (lf 1220629) (lf 1220629)) (lf 1396149973036613654) (lf 14295916741) (lf 1720444884026638398)) (node (node (lf 981871590655615122) (lf 116561118134336) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356211759) (lf 69825364418591) (lf 3227927)) (node (node (lf 11611185285) (lf 15435915366) (lf 11611185285) (lf 11611185285)) (lf 47833655336967) (lf 66528037642313) (lf 3359055)))) (node (node (node (node (lf 548883) (lf 3408231) (lf 548883) (lf 548883)) (lf 57727649128487) (lf 40136939708425) (lf 15638012073)) (node (node (lf 95117487743109) (lf 10469531676) (lf 95117487743109) (lf 95117487743109)) (lf 62125695672361) (lf 16040714383) (lf 141303419314353)) (node (node (lf 117108525670533) (lf 13087604776) (lf 117108525670533) (lf 117108525670533)) (lf 2040001) (lf 1794259) (lf 141304358904001)) (node (node (lf 8191075032088930599054) (lf 876611) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 7084410014100092207262) (lf 1843297) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3441009) (lf 2483134469) (lf 2483134469)) (lf 1433773) (lf 1044949476249747592) (lf 13429788191944845393964)) (node (node (lf 113810124955783) (lf 100066161770526) (lf 113810124955783) (lf 113810124955783)) (lf 132504104607913) (lf 132505178595529) (lf 991285)) (node (node (lf 12282159239) (lf 109963242962996) (lf 12282159239) (lf 12282159239)) (lf 68723839311931) (lf 15101239453) (lf 3187075)) (node (node (lf 10805829789) (lf 15772221512) (lf 10805829789) (lf 10805829789)) (lf 17248559281) (lf 129757943185572) (lf 3391803))) (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 1679437) (lf 69826438291535)) (node (node (lf 7674638256168252833928) (lf 12080930868) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094074917) (lf 8265082710607389065360) (lf 8389500989)) (node (node (lf 1319049) (lf 117659958689846) (lf 1319049) (lf 1319049)) (lf 139101174472861) (lf 69825498701915) (lf 3326217)) (node (node (lf 1368227) (lf 15772336214) (lf 1368227) (lf 1368227)) (lf 13758963909) (lf 1071984270166999238) (lf 3408201))) (node (node (node (lf 9731907719) (lf 13087408144) (lf 9731907719) (lf 9731907719)) (lf 7449600047) (lf 6376005711) (lf 9372026984762365821102)) (node (node (lf 46731190509573) (lf 15435874339) (lf 46731190509573) (lf 46731190509573)) (lf 855784546461073558) (lf 1761367) (lf 141304358887647)) (node (node (lf 33537051025429) (lf 12885778496) (lf 33537051025429) (lf 33537051025429)) (lf 69823350956063) (lf 123710025162959) (lf 3522845)) (node (node (lf 30239724216359) (lf 138553901154406) (lf 30239724216359) (lf 30239724216359)) (lf 98531217785703672605851654) (lf 13282196226605860044872) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 1335429) (lf 1335429)) (lf 10920940892388331929608) (lf 99135754491495030974873608) (lf 9150666052579047833768)) (node (node (lf 95118293049477) (lf 117658213859356) (lf 95118293049477) (lf 95118293049477)) (lf 62126769446953) (lf 62127843434569) (lf 9445818464107209818288)) (node (node (lf 47832446984211) (lf 123156577386536) (lf 47832446984211) (lf 47832446984211)) (lf 4094124059) (lf 16846151899) (lf 141304224686305)) (node (node (lf 8191210140077751713934) (lf 16107724912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 35738356162593) (lf 193520556818464) (lf 3522863))) (node (node (node (lf 9463472261) (lf 3539313) (lf 9463472261) (lf 9463472261)) (lf 1433763) (lf 745551) (lf 139104396091597)) (node (node (lf 44533509398543) (lf 109961766567966) (lf 44533509398543) (lf 44533509398543)) (lf 8855301943827497320616) (lf 132505178595473) (lf 2039929)) (node (node (lf 118208171532435) (lf 126455917625396) (lf 118208171532435) (lf 118208171532435)) (lf 35738221912093) (lf 16980287693) (lf 3260675)) (node (node (lf 15100813471) (lf 139651399532616) (lf 15100813471) (lf 15100813471)) (lf 565315) (lf 1892455) (lf 3408193))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 14027432133) (lf 140203907735783)) (node (node (lf 10403094675) (lf 12886237248) (lf 10403094675) (lf 10403094675)) (lf 846776247694688404) (lf 14430150867) (lf 17249050813)) (node (node (lf 50029859676187) (lf 15772074038) (lf 50029859676187) (lf 50029859676187)) (lf 139100905906333) (lf 53332690001951) (lf 3293455)) (node (node (lf 29140078370853) (lf 139652339056726) (lf 29140078370853) (lf 29140078370853)) (lf 14295867589) (lf 1071983720075411622) (lf 3539273))) (node (node (node (lf 9731907717) (lf 15771762704) (lf 9731907717) (lf 9731907717)) (lf 16040468655) (lf 5302181903) (lf 62129454063665)) (node (node (lf 10537312403) (lf 16107044899) (lf 10537312403) (lf 10537312403)) (lf 1581239) (lf 188022327394326) (lf 1153061709118554302)) (node (node (lf 10478020867438799962132) (lf 138551351017536) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 106115691405471) (lf 123710025097375) (lf 3178789)) (node (node (lf 56628540137479) (lf 16643981419) (lf 56628540137479) (lf 56628540137479)) (lf 127008023060679) (lf 15638257833) (lf 3539287)))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (lf 11879653543) (lf 114912455614661) (lf 1958123)) (node (node (lf 9961593097067841052678) (lf 131951865233436) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 132503030849705) (lf 62127843418185) (lf 2056403)) (node (node (lf 10256632915856606773254) (lf 131952670539816) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12819325107) (lf 15101288661) (lf 141303956250817)) (node (node (lf 53328528793629) (lf 16913031292) (lf 53328528793629) (lf 53328528793629)) (lf 11806208975238779502624) (lf 15101321425) (lf 3473717))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (lf 1925307) (lf 1794253) (lf 15906480301)) (node (node (lf 79724190736521) (lf 15771877406) (lf 79724190736521) (lf 79724190736521)) (lf 12282405043) (lf 132506252353741) (lf 17114833147)) (node (node (lf 118209782145159) (lf 136351522422836) (lf 118209782145159) (lf 118209782145159)) (lf 106115557187765) (lf 1135030266031145164) (lf 3350935)) (node (node (lf 15100813469) (lf 14227955796) (lf 15100813469) (lf 15100813469)) (lf 1728707) (lf 1612349146718330918) (lf 3522881))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 1679557) (lf 140203907735727)) (node (node (lf 14161207443) (lf 13422362659) (lf 14161207443) (lf 14161207443)) (lf 170428463505446) (lf 14430134419) (lf 210015244632158)) (node (node (lf 120407194837147) (lf 139650191573046) (lf 120407194837147) (lf 120407194837147)) (lf 9298023808193998979228) (lf 69825364451415) (lf 3490067)) (node (node (lf 11611218085) (lf 131956428636256) (lf 11611218085) (lf 11611218085)) (lf 7822338331541218279556) (lf 62129454243881) (lf 3260747))) (node (node (node (lf 13490069641) (lf 139647641436176) (lf 13490069641) (lf 13490069641)) (lf 12819226767) (lf 14966989007) (lf 13577312605488242360368)) (node (node (lf 117108525670547) (lf 16912449571) (lf 117108525670547) (lf 117108525670547)) (lf 2039991) (lf 122060220809414) (lf 141304359002361)) (node (node (lf 10537312397) (lf 14227767363) (lf 10537312397) (lf 10537312397)) (lf 140200686117023) (lf 140202699612319) (lf 3375401)) (node (node (lf 127005875364007) (lf 17046683755) (lf 127005875364007) (lf 127005875364007)) (lf 118211393151111) (lf 136904835915977) (lf 3375457))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 138555109113976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8486466154191170060422) (lf 16175145129)) (node (node (lf 9887797121270329483268) (lf 98966515908636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695688745) (lf 13893165199) (lf 141303419347153)) (node (node (lf 12147925125) (lf 100066832859176) (lf 12147925125) (lf 12147925125)) (lf 16711590057) (lf 1794139) (lf 141304358969569)) (node (node (lf 86441664369572614550798350) (lf 15033983072) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 140200551833775) (lf 9371954918371161194702) (lf 3522857))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (lf 385069) (lf 936859236700815496) (lf 68727060930605)) (node (node (lf 113810124972175) (lf 10940039198) (lf 113810124972175) (lf 113810124972175)) (lf 106114751766673) (lf 62127843385361) (lf 137454121795762)) (node (node (lf 10671546503) (lf 105565196386356) (lf 10671546503) (lf 10671546503)) (lf 1548349) (lf 16980336797) (lf 9482770504547611443392)) (node (node (lf 53330676293661) (lf 123158724870216) (lf 53330676293661) (lf 53330676293661)) (lf 12953575585) (lf 15637979301) (lf 3473719))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094009381) (lf 1794243) (lf 62129856897071)) (node (node (lf 7674638247921714299016) (lf 11274616867) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550824083) (lf 132505178546321) (lf 16846119099)) (node (node (lf 1237129) (lf 13087719478) (lf 1237129) (lf 1237129)) (lf 106115557138605) (lf 1135030265628426396) (lf 3547567)) (node (node (lf 303139) (lf 139652204838996) (lf 303139) (lf 303139)) (lf 11953832472922519257092) (lf 128108608413863) (lf 3227975))) (node (node (node (lf 40134925950981) (lf 100065222246416) (lf 40134925950981) (lf 40134925950981)) (lf 7449485359) (lf 15906480269) (lf 140203773255855)) (node (node (lf 29139004465171) (lf 14362632278) (lf 29139004465171) (lf 29139004465171)) (lf 12282388631) (lf 14295916693) (lf 141304358985967)) (node (node (lf 981886983818403986) (lf 117660629778496) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738356211743) (lf 123710025195735) (lf 3277079)) (node (node (lf 12148056197) (lf 15772467302) (lf 12148056197) (lf 12148056197)) (lf 56630687948871) (lf 66528037642281) (lf 3375445)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920688686960707141640) (lf 57729796874311) (lf 136905372803273)) (node (node (lf 112709673787525) (lf 13087506460) (lf 112709673787525) (lf 112709673787525)) (lf 35737416605713) (lf 8781650092566125265038) (lf 9445818464107210014928)) (node (node (lf 117110136283269) (lf 109962437656616) (lf 117110136283269) (lf 117110136283269)) (lf 2039977) (lf 2056411) (lf 141304224751857)) (node (node (lf 8191210140627843104918) (lf 1925187) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9371810785588751548590) (lf 53332689952801) (lf 3260715))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (lf 1417379) (lf 1044949476249731208) (lf 16980517101)) (node (node (lf 113811198828687) (lf 105563719991326) (lf 113811198828687) (lf 113811198828687)) (lf 132503030800529) (lf 114912858284177) (lf 1024085)) (node (node (lf 14429642887) (lf 116560312827956) (lf 14429642887) (lf 14429642887)) (lf 35738221977645) (lf 16980385997) (lf 3195139)) (node (node (lf 88521357631633) (lf 131954818023496) (lf 88521357631633) (lf 88521357631633)) (lf 17248559265) (lf 127558517031076) (lf 3277117))) (node (node (node (lf 4764917767) (lf 3359103) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 7315529805) (lf 110620845065368920025317422)) (node (node (lf 1543675923) (lf 12214255651) (lf 1543675923) (lf 1543675923)) (lf 1387141674136010772) (lf 8855446076609906966672) (lf 208915598770236)) (node (node (lf 87970997764232) (lf 123157516910646) (lf 87970997764232) (lf 87970997764232)) (lf 103915996946589) (lf 53332690034719) (lf 3178765)) (node (node (lf 1466531) (lf 131955757547606) (lf 1466531) (lf 1466531)) (lf 14295834821) (lf 1071984270166999206) (lf 3424585))) (node (node (node (lf 110510650499207) (lf 116557896908816) (lf 110510650499207) (lf 110510650499207)) (lf 91277957943850287122137102) (lf 7449747535) (lf 9372022478413690945710)) (node (node (lf 10182836931262867980292) (lf 15436374118) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12953510069) (lf 52232641372183) (lf 141304358887615)) (node (node (lf 33537319477269) (lf 15772155968) (lf 33537319477269) (lf 33537319477269)) (lf 69823216705591) (lf 140202833862871) (lf 3490079)) (node (node (lf 30239321546759) (lf 139653412798566) (lf 30239321546759) (lf 30239321546759)) (lf 118211393167559) (lf 16175145191) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1597573) (lf 1597573)) (lf 10920940892388331913224) (lf 12101532526851584983048) (lf 893035)) (node (node (lf 112711552966797) (lf 123155772080156) (lf 112711552966797) (lf 112711552966797)) (lf 62125695639569) (lf 62128917192783) (lf 9445818464106941382832)) (node (node (lf 30238650327047) (lf 126455112319016) (lf 30238650327047) (lf 30238650327047)) (lf 1414164371881811994) (lf 14967070875) (lf 141304224686273)) (node (node (lf 1318945) (lf 16643981379) (lf 1318945) (lf 1318945)) (lf 11806208975238779502624) (lf 1585320401457250336) (lf 3309873))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (lf 1532079) (lf 12175328519692063703106) (lf 139104396091565)) (node (node (lf 82209907429028706310520840) (lf 116558836432926) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 8855301943827497320592) (lf 123709085556937) (lf 25233924200)) (node (node (lf 100615985488007) (lf 12080472116) (lf 100615985488007) (lf 100615985488007)) (lf 68723839311901) (lf 14295867549) (lf 3293443)) (node (node (lf 106113677910161) (lf 117661971955796) (lf 106113677910161) (lf 106113677910161)) (lf 581699) (lf 61029942616135) (lf 3440961))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 1712333) (lf 132507192058063)) (node (node (lf 12013707411) (lf 548899) (lf 12013707411) (lf 12013707411)) (lf 1499191) (lf 14698586323) (lf 16980484285)) (node (node (lf 10404369013426501156891) (lf 131953610063926) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 7084401006900703232156) (lf 69825498701903) (lf 3440913)) (node (node (lf 29139809902597) (lf 126458870415456) (lf 29139809902597) (lf 29139809902597)) (lf 117111747289221) (lf 1908841) (lf 3162443))) (node (node (node (lf 110510650499205) (lf 131951059927056) (lf 110510650499205) (lf 110510650499205)) (lf 12819226791) (lf 7449862223) (lf 13577312605488510992464)) (node (node (lf 12147925139) (lf 16107462768) (lf 12147925139) (lf 12147925139)) (lf 16711688375) (lf 1540282755446259734) (lf 1153061709118423230)) (node (node (lf 10478020867438799912972) (lf 139650862661696) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 140200686117051) (lf 140202833862815) (lf 3227941)) (node (node (lf 88859811120685952352403462) (lf 16644923512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 118210990497927) (lf 136905372803303) (lf 3391835)))) (node (node (node (node (lf 1335443) (lf 3211631) (lf 1335443) (lf 1335443)) (lf 97318121824393) (lf 110514274869385) (lf 1925347)) (node (node (lf 9961593105863934074886) (lf 136349911810076) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106114751783057) (lf 62128917192781) (lf 2056371)) (node (node (lf 10256777031044682629126) (lf 136350717116456) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12819325083) (lf 16980386011) (lf 141303956119745)) (node (node (lf 35736342749201) (lf 17046683715) (lf 35736342749201) (lf 35736342749201)) (lf 1441187619047604256) (lf 15101321377) (lf 3522869))) (node (node (node (lf 11074117765) (lf 3473785) (lf 11074117765) (lf 11074117765)) (lf 1053944579064430754) (lf 1925325) (lf 9298240007368015970476)) (node (node (lf 114908697059465) (lf 131951999451166) (lf 114908697059465) (lf 114908697059465)) (lf 12550840499) (lf 123709085556881) (lf 16980599003)) (node (node (lf 7896026205551422750854) (lf 138550545711156) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 139101174472891) (lf 1008926177527169180) (lf 3416479)) (node (node (lf 12953329809) (lf 15772319828) (lf 12953329809) (lf 12953329809)) (lf 1859779) (lf 1612345848116068390) (lf 3547567))) (node (node (node (lf 13356032135) (lf 86871082516496) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 15906480325) (lf 132507191861423)) (node (node (lf 12013756563) (lf 13423108168) (lf 12013756563) (lf 12013756563)) (lf 170428463505430) (lf 8043744303020015894674) (lf 210015244632126)) (node (node (lf 102815008776339) (lf 12885450816) (lf 102815008776339) (lf 102815008776339)) (lf 1564735) (lf 69825364451359) (lf 3178773)) (node (node (lf 12148088997) (lf 136354475212896) (lf 12148088997) (lf 12148088997)) (lf 1630279) (lf 66527500755017) (lf 3293515))) (node (node (node (lf 13490266249) (lf 86871887822876) (lf 13490266249) (lf 13490266249)) (lf 16040583343) (lf 16040730831) (lf 13577312604388730732592)) (node (node (lf 117110136283283) (lf 16912769148) (lf 117110136283283) (lf 117110136283283)) (lf 12953493673) (lf 122060220809366) (lf 141304359002353)) (node (node (lf 12684861581) (lf 14228676692) (lf 12684861581) (lf 12684861581)) (lf 105015911309471) (lf 140202699579599) (lf 3408169)) (node (node (lf 127005338427527) (lf 17047576702) (lf 127005338427527) (lf 127005338427527)) (lf 127007486173319) (lf 136904835915945) (lf 3408225))))) (node (node (node (node (node (lf 286727) (lf 3539297) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 139654620758136) (lf 1384489) (lf 1384489)) (lf 8486466157489704943750) (lf 16712016073)) (node (node (lf 9887797121271134789636) (lf 100066027552796) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 62126769446959) (lf 16040845519) (lf 141303419347121)) (node (node (lf 14295408773) (lf 105564391079976) (lf 14295408773) (lf 14295408773)) (lf 2039989) (lf 190221820583962) (lf 141304358969537)) (node (node (lf 105014032031895) (lf 15435874371) (lf 105014032031895) (lf 105014032031895)) (lf 140200551833759) (lf 8265145767599913156766) (lf 3162411))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (lf 385059) (lf 8560226109437932765320) (lf 62129722466349)) (node (node (lf 113811198713999) (lf 92369580261406) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607917) (lf 62128917192721) (lf 1024121)) (node (node (lf 12282224791) (lf 12080144436) (lf 12282224791) (lf 12282224791)) (lf 35738222026805) (lf 15101239501) (lf 9482761497348356702400)) (node (node (lf 53330676293649) (lf 126457259802696) (lf 53330676293649) (lf 53330676293649)) (lf 17248559295) (lf 15906414757) (lf 3506487))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 1925339) (lf 69826572574799)) (node (node (lf 7674638256168252850316) (lf 11275624488) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 6863008549520194945170) (lf 132506252353681) (lf 9372081034554964132026)) (node (node (lf 1319061) (lf 109963377180726) (lf 1319061) (lf 1319061)) (lf 139101174472885) (lf 1826911) (lf 3383707)) (node (node (lf 319523) (lf 123159664394326) (lf 319523) (lf 319523)) (lf 11953868503918561476612) (lf 127008828350631) (lf 3342663))) (node (node (node (lf 40134926016521) (lf 105562780467216) (lf 40134926016521) (lf 40134926016521)) (lf 7449468967) (lf 1695823) (lf 9372026984762366017742)) (node (node (lf 46731190509587) (lf 15033172003) (lf 46731190509587) (lf 46731190509587)) (lf 12282290327) (lf 14295802005) (lf 141304358985951)) (node (node (lf 1286173) (lf 123158187999296) (lf 1286173) (lf 1286173)) (lf 69823350956087) (lf 140202833862875) (lf 3293463)) (node (node (lf 6641602578041397330052) (lf 131956831289446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 56630687883271) (lf 62129453998121) (lf 3391829)))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (lf 10920940892388331929636) (lf 44535120453641) (lf 132506789159081)) (node (node (lf 95118293082253) (lf 109961632350236) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446957) (lf 1712209) (lf 9445818464107210014896)) (node (node (lf 1237015) (lf 116559507521576) (lf 1237015) (lf 1237015)) (lf 1116998272919437480) (lf 1794203) (lf 141304224751841)) (node (node (lf 8191210140627843104910) (lf 1925315) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1581121) (lf 193520556818512) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (lf 1532077) (lf 630851) (lf 16175177933)) (node (node (lf 927837190414786694) (lf 10603749406) (lf 927837190414786694) (lf 927837190414786694)) (lf 132504104607889) (lf 132506252353743) (lf 1024053)) (node (node (lf 14429905047) (lf 117659824472116) (lf 14429905047) (lf 14429905047)) (lf 35738221977629) (lf 15101173917) (lf 3227907)) (node (node (lf 10805829777) (lf 136352864600136) (lf 10805829777) (lf 10805829777)) (lf 9445602264933595480224) (lf 129757540286628) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (lf 11879686285) (lf 7315497029) (lf 110621361578709332567638062)) (node (node (lf 1234000593027235859) (lf 12215148598) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12685058213) (lf 8855446076609906933904) (lf 17249050875)) (node (node (lf 1269787) (lf 126456051843126) (lf 1269787) (lf 1269787)) (lf 139100905971885) (lf 53332690001999) (lf 3293453)) (node (node (lf 1859747) (lf 136353804124246) (lf 1859747) (lf 1859747)) (lf 117111478853765) (lf 1044962122311188646) (lf 3457353))) (node (node (node (lf 11342520455) (lf 117657408552976) (lf 11342520455) (lf 11342520455)) (lf 11879702695) (lf 6375989319) (lf 1974385)) (node (node (lf 10182981046450943836164) (lf 1925155) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1499317) (lf 188022797295686) (lf 140203773386943)) (node (node (lf 33537050976269) (lf 131954281152576) (lf 33537050976269) (lf 33537050976269)) (lf 69823216672815) (lf 123710025162911) (lf 3522847)) (node (node (lf 56628540153895) (lf 16107044971) (lf 56628540153895) (lf 56628540153895)) (lf 127007486189767) (lf 16712016103) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 12101532530700077023240) (lf 909419)) (node (node (lf 918828892453707908) (lf 126454307012636) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446929) (lf 53331750412305) (lf 9445818463007429755056)) (node (node (lf 47832447049751) (lf 11275165736) (lf 47832447049751) (lf 47832447049751)) (lf 12819341499) (lf 14698569883) (lf 141304224555201)) (node (node (lf 18144022470673) (lf 16644595832) (lf 18144022470673) (lf 18144022470673)) (lf 1441187619047702576) (lf 1585320401457250336) (lf 3375413))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 1695949) (lf 16980484301)) (node (node (lf 82209907429036952849072136) (lf 117658348077086) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8855301943827497287824) (lf 132505178579145) (lf 17249018089)) (node (node (lf 118208171532423) (lf 15772057652) (lf 118208171532423) (lf 118208171532423)) (lf 68723570745373) (lf 16980287645) (lf 3318163)) (node (node (lf 123705863954577) (lf 123159530176596) (lf 123705863954577) (lf 123705863954577)) (lf 1614019) (lf 61029808136231) (lf 3473729))) (node (node (node (lf 13355835527) (lf 3506559) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 15906513101) (lf 132507192058031)) (node (node (lf 10403111059) (lf 1335363) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 14295916691) (lf 1153060609606910140)) (node (node (lf 87421711769747) (lf 136351656640566) (lf 87421711769747) (lf 87421711769747)) (lf 9298023808194401697948) (lf 53332689936415) (lf 3457297)) (node (node (lf 10773096719422698307588) (lf 15033262176) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 13758931077) (lf 66528037642343) (lf 3195211))) (node (node (node (lf 13490004101) (lf 136349106503696) (lf 13490004101) (lf 13490004101)) (lf 11745419407) (lf 100949364644900102929432590) (lf 13577312605488510992432)) (node (node (lf 14295408787) (lf 16643981347) (lf 14295408787) (lf 14295408787)) (lf 1499305) (lf 1540282755446259734) (lf 1153061708313116862)) (node (node (lf 10537361549) (lf 13422362691) (lf 10537361549) (lf 10537361549)) (lf 106115691307167) (lf 140202699612375) (lf 3309861)) (node (node (lf 127005338443943) (lf 16912449643) (lf 127005338443943) (lf 127005338443943)) (lf 127007083520135) (lf 132506789404873) (lf 3440987)))) (node (node (node (node (lf 1597587) (lf 3244399) (lf 1597587) (lf 1597587)) (lf 11879653541) (lf 128107132035271) (lf 2056427)) (node (node (lf 9961593105864873598982) (lf 138548935098396) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 132504104607919) (lf 53331750395921) (lf 1859795)) (node (node (lf 10671546515) (lf 138549740404776) (lf 10671546515) (lf 10671546515)) (lf 12550824091) (lf 15101288605) (lf 9482770506747171700928)) (node (node (lf 53330676293663) (lf 17047249022) (lf 53330676293663) (lf 53330676293663)) (lf 1441187618913386528) (lf 1153045214564843680) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 1695939) (lf 1957999)) (node (node (lf 114909770817673) (lf 136350046027806) (lf 114909770817673) (lf 114909770817673)) (lf 12148170899) (lf 132505178579089) (lf 16980598971)) (node (node (lf 10134659209) (lf 139650057355316) (lf 10134659209) (lf 10134659209)) (lf 103916399665309) (lf 1135030266031145116) (lf 3449251)) (node (node (lf 15100813457) (lf 131955623329876) (lf 15100813457) (lf 15100813457)) (lf 1613893) (lf 13208364209916567142438) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 10939924496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8707709976289488437388) (lf 13758931085) (lf 140203773452495)) (node (node (lf 14161240211) (lf 14227767331) (lf 14161240211) (lf 14161240211)) (lf 170427993604118) (lf 1744981) (lf 210015244501054)) (node (node (lf 120407194820755) (lf 13087801408) (lf 120407194820755) (lf 120407194820755)) (lf 35738356244535) (lf 69825364418639) (lf 3293461)) (node (node (lf 11342749829) (lf 138553498501216) (lf 11342749829) (lf 11342749829)) (lf 47834058006599) (lf 66527500754985) (lf 3342667))) (node (node (node (lf 7379454313395251101828) (lf 10469269532) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452239) (lf 14027448463) (lf 141303419363565)) (node (node (lf 10537312389) (lf 17046683683) (lf 10537312389) (lf 10537312389)) (lf 1581237) (lf 118211594469526) (lf 141304359002337)) (node (node (lf 6936696433977169445004) (lf 14362001475) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 140200551866551) (lf 122609976598687) (lf 3424553)) (node (node (lf 127005875298439) (lf 136355548954736) (lf 127005875298439) (lf 127005875298439)) (lf 127008023044231) (lf 128108608430249) (lf 3440993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x664505c3650731 0x283e1f084ee941b 0xcbc508c5371139 0x1ac03980209427) (w 0x285e1b886de942b 0x2866129825502fd 0xdd61ba83790479 0xde603880770041)) (q (w 0x1faa50dc57d09f5 0x203c2de4a1d909e 0x13d43a0c7ef0e82 0x287e1f085e103de) (w 0x285a510c84f0f3d 0x212c4244a238ab2 0x289613f80ae9093 0x1bc2513c6410db9))) (q (q (w 0x214c36f4a298d36 0x247239fc7ed0e7e 0x1ac03788770522 0x15cc2b4844880df) (w 0x28b608b82dc9457 0x2132517c12909f9 0x3e40bf4a31909e 0x4940104a3382ae)) (q (w 0x45c2794a35823e 0x28e639f84f0946f 0x140251dc1170ac6 0x13a251ec56b07da) (w 0x241a51fc10d079e 0x24f2520c971061a 0x270a521c9390c5a 0x259a522c9bf0c5a)))) (q (q (q (w 0x25ca523c7110e1e 0x292652389df0e3a 0x292e18182ff120d 0xdce1b983770479) (w 0x29361e681dd0b61 0x25ca527c30b1481 0x25d2528c7070df6 0x29465288a090e22)) (q (w 0x290452783091239 0x294e42787fa9483 0x295e2cb8a55909a 0x296618183071239) (w 0x1ae252dc3890479 0x160427e4a5d8df6 0x22a4496893f09a6 0xdec37a4a5f925e))) (q (q (w 0x281c380897094c3 0x1f9a531ca51140a 0x18b42d44a659096 0x16a2534c3cd14cf) (w 0x294c3f54a6b8c16 0x173a537c4ef14db 0x20144014a7187e6 0x165c53ac7b914e7)) (q (w 0x13fa1cdc39b14ef 0x15bc27e4a7987e6 0x240c186893a94f7 0x1aec36b4a7d94b2) (w 0x2a061fa850094ff 0xd9c36f4a838b02 0x2a1e42787b0950b 0x1ec208dc7610235))))) (q (q (q (q (w 0x2a2616d87619442 0x6ac0c44a8b873a 0x22140848890951b 0x2a460d5818a951f) (w 0x240a549c79f05b5 0x209a54ac90f0212 0x2a664048a97909e 0x1b5a39bc7370ecd)) (q (w 0x1d841ce47678d3a 0x249418489029537 0x4244e24a4b9496 0x1fe43ee4a9d927e) (w 0x2a7e11484350f1e 0x13ba550c65b0479 0xfd4010447388e6 0x8a439d87909547))) (q (q (w 0x2a961ae839c8f23 0x532517c581145d 0x20d43b14aa78356 0x404081892c8ec7) (w 0x14d42244a8f951e 0x29d41ce4aa98a46 0xbdc4914aab8b2e 0xbbc4824aad9206)) (q (w 0x10aa556caad0606 0x1e62557c42908a6 0x265c01047999096 0xdfc11e499791f2) (w 0x2a1e543884c9563 0x13fa551c3b91545 0x6ac45c4ab38d46 0x20ec41c4ab58376)))) (q (q (q (w 0x2a0255bc7b51073 0x15bc2804ab98aca 0x2af642788089577 0x8a255fc62d0d19) (w 0x15d42cf478f8f1e 0x2a5c4264ac18366 0x142422d8448909b 0x2b0e5438a26952f)) (q (w 0x1fec3a387eb09e1 0x82563c597158b 0x82564c12d0246 0x48c458c8a51162) (w 0x22da565c129025a 0x2b2c4728981146a 0x238451a88b4959b 0x15445634a3592fa))) (q (q (w 0x2b3e3b08398958f 0x10b2568c0410b59 0xde41e48ad388aa 0x2b5626a84d70892) (w 0x2b5456bc3cd09d1 0x3dc0104ad58772 0xee456a8ad9820e 0x2b6e03d814c95ab)) (q (w 0x27341b382931515 0x2b7637d870d13a6 0x22dc06481450321 0x6540d3819f10de) (w 0x2b861ec84e895bf 0x2aa41ea850d0a81 0x2a5c2744aa989d2 0x55c50a4a9795b2)))))) (q (q (q (q (q (w 0xb663b082d8942b 0x2b662698a9709f9 0x1604517869b0df1 0x2b9622b85a895c7) (w 0x2b22573c3071259 0x2aa626981411552 0x2b2617d83071245 0x1a92574c2fb1291)) (q (w 0x2b6409182c70d9e 0x1d1c5494aeb89a6 0x2bb61b382da9527 0x2bbe07f80f30041) (w 0x2bc61b38acf05b5 0x2bce3bf883b0f69 0x120457ac5150b09 0x2b5257bc1910312))) (q (q (w 0x171402e81cb07de 0x2be61e685ac95ab 0xcbc57dc1a515e1 0x1d0c3f884ee95fb) (w 0xd9c2a882db0f4e 0x1fb641d87ec95ff 0x2c0e2778b0190a6 0x2c160cf836b0739)) (q (w 0x1ffc3e6c83b0f99 0x1bc2584c417160f 0x20ec3d14b0b8d76 0xb6c587c853161b) (w 0x18f2589c6df1623 0x2c562d485ad04ae 0x1dfa58bc34f0479 0x2c66415877f9076)))) (q (q (q (w 0x1e7a58bc341162d 0x154c171859714a6 0x2c52171c19f06ca 0x15442774a5387b2) (w 0x2c7631b85a89637 0x1a9258fc6370b55 0x8f2162c2c50d7e 0x16aa1a1c34306a6)) (q (w 0x295436f435383ba 0x62c18e838c9643 0x1cec39c4b238322 0x1cee15f80e08e73) (w 0x215c592ca730b1d 0x2ca65118559164f 0xf12595c8050fe1 0x1f541e2c72b0f7e))) (q (q (w 0x1ac45644b2d886a 0x2cc61b38b12965f 0x16b2599c6bd0d49 0xdc45894b35877e) (w 0x1e9c16d4b378ab2 0xe6259cc7f10e86 0x164a59dc59314ea 0xd7416d4a6f94de)) (q (w 0x1d1e3a3879f167b 0x164a59fc4a10b31 0x1fc42794b4194da 0x2d0e17087a70e86) (w 0x1fc43a187a705bd 0x9bc10d82008e87 0x2d16361823c8fe3 0x1e0c3e8c8050fa1))))) (q (q (q (q (w 0x2d261098417168f 0xa4c2f38b4b8942 0x2d3e2538596969b 0x325a8c48f0b31) (w 0x79a397c7310e5e 0x1e4441247318086 0x2d5607184e096a7 0x1ea23c2c7450f09)) (q (w 0x2d5e16d87a98e8a 0x105a0fbc1f70479 0x1e7220bc4a10bce 0x2c1c2cc479d8e8a) (w 0x2cd60e88b3496b3 0x8a25adc4a10821 0xd7437c478b8f16 0x10d25afc2db16bb))) (q (q (w 0xcec11e47d98fb2 0xd3419f823c8677 0x20b6417882c96c3 0x2d9633e8b639002) (w 0x1c0c5004b678b32 0x1c345014b698df6 0xb125b5cb691412 0x1d1441942c589b6)) (q (w 0x2bb23a2c7bb0cfa 0x1f3a586c7b5161a 0x37416347cf905e 0x2dbe1928af096db) (w 0x1cf639e87e709c1 0x323f3c6390b55 0x24f2395c72b0e52 0x1d0c2794b718d62)))) (q (q (q (w 0x1e06417878096e7 0xf1600683c50e51 0x1be2394c61f1689 0x22825a2c6c10af6) (w 0xb825bac88715fe 0x2d0458d4b7786ca 0x1aec3794b418aa2 0x1fc60e587f096f3)) (q (w 0x2d4a5bdc35d05c1 0x1b7c135864d06c2 0xf7458d4b7d8db6 0x2e0626984fc96ff) (w 0x13ca5c1c3d90b59 0x43c2794b858fd6 0x2e261c386f8970f 0x25625c5c54709f9))) (q (q (w 0x1abc4b94b8d8d5e 0x13d45368596971f 0x144c2c24b918aa2 0x2482373c4810dce) (w 0x3825c9c9110aa2 0x2e5e07d8b9582ae 0x13225ccc3810df1 0x6e406080c90122)) (q (w 0x2e7653a85989737 0x2e6c44281a5073a 0x2d34030806710c6 0xfcc1fc892b0942) (w 0xa4c57f8367125e 0x1bec13b8939127e 0x24f410089250e1a 0xc341858a7d0fe2))))))) (q (q (q (q (q (q (w 0x7a417d8ac9060e 0x1741ee86b30396 0x45c1714b9f8b16 0x21ec06481af1186) (w 0xb8e5a6806100ce 0x2e7e2e28b9f0d71 0x30a5d0c6b11385 0x19c5a64ba380e6)) (q (w 0x2c7c39885a8974b 0xf6c2d64b1f8c6e 0x1a94163801103ce 0x2e9e58f84490d7a) (w 0x32406084590991 0x2e9c26c84489753 0x213c3bd4b1f963e 0x2c7a5d5c79f174f))) (q (q (w 0x8ac11a823715d6 0xfe435c830d0402 0x171402e83b90396 0xbec5cf82c90b8e) (w 0x241457f891095d7 0x273457f8954963f 0x2ebe03c80c8975b 0x22ac197836b0735)) (q (w 0x6540dc81af16ea 0x18403388650192 0x2bfc4a38b4d0942 0x219614986d90aa2) (w 0x252c35c8adf15b9 0x12041ee8bad10ca 0x1a52432c48508f2 0x9d44328add8e1a)))) (q (q (q (w 0xc341008b1f04de 0x17141ee81cb03d2 0x11e417d8b9f0b92 0x1741dc8aeb0802) (w 0x2b7e358896290cb 0x45c4564b1f8e22 0x2dd60ca81af1722 0x31c0398537012d)) (q (w 0x10dc1ee8b750192 0x2d2a5bac48508f2 0x2dd44338067052a 0x25bc25085e7163e) (w 0x1c444b289611282 0xee420083dd03d2 0x81c100826f0456 0x28ea58fc05d0396))) (q (q (w 0x2c7c35c4a3b86e2 0x81c100826f15ba 0xee420084790396 0x1acc4328a4f00ba) (w 0xbec5cf85c90b8a 0x1ac44e2486595d6 0x248413782e2949f 0x26cc250830d0402)) (q (w 0x29445b589d312b6 0xf740e581e90df6 0x1004242847905f6 0x219435c805d0772) (w 0x2522171c5c515d6 0x2b7657f88658d62 0x2e7c575c6b11369 0x80411b8ad507e6))))) (q (q (q (q (w 0x1740e582fb061a 0x2b5452783dd15ba 0x1740e58201046e 0x171435c830d0df6) (w 0x7a45cf82fb05c6 0x80411b8ad515be 0x72c171830d0616 0xb8e17d8b9f00ba)) (q (w 0x4a40c48a150299 0x69c4608879142b 0x11b43264add833e 0x23042ac86e10b2e) (w 0x1e24422881d142a 0xa2419388790452 0x2b741ce8af10522 0x1741dc81cb15de))) (q (q (w 0x27441b389f711f6 0x1fec3d883dd15fe 0x20ec429879f109e 0x1e8e0f48aed0f46) (w 0xe7450ac29110f1 0x227c3d181950372 0x98413b827515fa 0x1ec41868201123e)) (q (w 0x2bb4337879f109e 0xc2c4b9872306ce 0x1740e581e90db2 0x2a2a3cfc9590b16) (w 0x21e4460829706ca 0x21e23d1c1b90356 0x2d3403080671736 0x1fc4100891f04ee)))) (q (q (q (w 0xfcc1fc89b1061a 0x1741ee81cb03d2 0x28243818b6b0b16 0xb8c2d9879f14a2) (w 0x622545cb9f05f6 0x534460837902ae 0x7a45b9810f022e 0xee402e8aef07ba)) (q (w 0x32443c43798396 0x2d345d2847900c2 0x9d41bc89b10802 0x1fc4100891f04ee) (w 0xf740e581e9061a 0x29445b5805d0772 0xbec4ac85b30f3e 0xb8c54589d1173e))) (q (q (w 0xde40ca87a286f3 0x2dac528895903d2 0x2e7c17d82e30f3e 0x11042a043798b66) (w 0xee420087a3886e 0x2e82545c58b00ba 0xde44fc8a8b15aa 0x2e82545cb9f05c6)) (q (w 0x2a2c1fc814315b2 0x27e402e83b90396 0x21e2545cb9f05c6 0x2d345d280611752) (w 0x1fc4100891f04ee 0xfcc1fc89b1061a 0x1741ee81cb03d2 0x28243818b6b0b16)))))) (q (q (q (q (q (w 0xb8c2d9879f14a2 0x2b765458b9f05f6 0x2db40b280df0d49 0x6440c486e70af6) (w 0x2e1408781171182 0xa4c1cf87b1109e 0x247c11a827704ea 0x1741ee81cb0402)) (q (w 0x2b7418689d112b2 0x227c19781a51516 0x28245288b6b06f2 0x162c2e385b30f3e) (w 0xbec1718b9f0592 0xb6a171c5c50d72 0xfe456c437986ca 0x29b42c746e78772))) (q (q (w 0x294635782e28f3f 0x2e62536c0891745 0x1ee41cf46c38d86 0x200e2cc8803100a) (w 0x1be2545c291073d 0x9d43738a971552 0xbec1868201046e 0x1741dc81cb09a6)) (q (w 0xb8c364858b0b92 0x2cdc4544a9787f2 0x1b9c564893f0252 0x24dc356892d152e) (w 0x1740e581e9060e 0x13a2373ca5105c6 0x51c0dc8097007e 0x18434d80c9018a)))) (q (q (q (w 0x2e945a686f910c6 0x24ac21b848108f2 0xf740f48ad50802 0x24dc2e4805d0772) (w 0x1ab44964a97924a 0x1c0c49c8a971553 0x9dc13a8aff127e 0x24bc10089250456)) (q (w 0xc341858a7d0fe2 0x7a417d8ac9060e 0x1741ee86b30396 0xb8e3738a5105c6) (w 0x6440c7811f02c9 0xcee1a2833a8dcf 0xd6a1a2c2ad175d 0x1ae21abc357045e))) (q (q (w 0xe72171c5c505c6 0x171435c42d985b2 0x29463578a0886b7 0xd6c17189e10e1e) (w 0x2c5439885aa952f 0xc1c49f47318c7a 0x84a54bca9715ab 0x1dc2164ad99632)) (q (w 0x16b42d481e708ae 0x2a241cb4add8796 0x100457188b906ca 0xcc4398843715ba) (w 0xee40e581e91262 0x81c4ef89d900ba 0x9d418389db0526 0xbec4a682010456))))) (q (q (q (q (w 0x171c2e2805d0396 0x1c0c10386fb0b92 0x1c14171870712ce 0x277a2e2c35b152e) (w 0x1c1437d85c78d5e 0x1726171835b152e 0x24c2383c4d309d1 0x171448985c9060a)) (q (w 0xd6c54b870505c6 0x158c1b586de86b7 0x172608b8b428b8b 0x1b6a398c0a30191) (w 0x54c54f4a978c82 0x213433d4add82a2 0x2b8e41d8852909b 0x173a577cb010dc5))) (q (q (w 0x13ea57ec5ef0b42 0x136c27f4b198ad6 0x1fae5d387ea963f 0xcee1a389f90675) (w 0x19aa5a5c5750de9 0x20ec4154b758906 0x2a7a5c2c80d0cee 0x18941b6836f0ab6)) (q (w 0x1b7436d846b089a 0x209c429867b0cee 0x2024406884f1076 0x2e4632081ef0b7e) (w 0x5925ccc8270cf5 0x2e142dd4b9b8a1e 0x285e2b18a16970b 0x203441d88530dc5)))) (q (q (q (w 0x19ea5cfc5bb0dc7 0x181c4d94ba5881e 0x2b8e571880c9753 0x24a449b8a2b1151) (w 0x203e417880e9457 0x167a5d6c4af0b3d 0x15ac2cf4baf8ade 0x2e9c4044bb1895e)) (q (w 0x268430689be9013 0x2ece2d284e8974f 0x2ed631f83dd0ba5 0x274450485631181) (w 0x2ee650e8836976f 0x13c25ddc1590645 0x18fc2e54bbd9602 0x17a42ef89a6977f))) (q (q (w 0x2f0e35489c29783 0x1641004bc58d4e 0x1b5a174c27505d2 0x1b5c4fc4bc78c5a) (w 0x2f2e30f86191793 0x2f364df86411371 0x173a50bcbbd142d 0x151c0c84bcf80aa)) (q (w 0x2f4e08484e897a3 0x1ce40064bd589a6 0x5d40408adc8e73 0x1402040c19702e6) (w 0x9442d74add8ada 0x2f5e033841884a3 0x1a5a5ecc3e11685 0xe145584bdb8c06)))))))) (q (q (q (q (q (q (q (w 0x2ac654386e0870b 0x4f25eec3f70855 0x19da09ec011001e 0x18fc37c4bdf8c82) (w 0xa4c148887497c3 0x1eee3de87ba97c7 0x2ef62b18bbd0b89 0x28025f2c0a50919)) (q (w 0x20325f3c879052a 0xcf411e480d9076 0x16842e5483b8692 0x2fae01c84e897d3) (w 0x2fb6433829512dd 0x1ca23b7c7bd0edd 0x2fbe37b86f50cb6 0x26b25f8c7bb0739))) (q (q (w 0x2fba5f9c5e90bca 0x45c4ac4a5b94b6 0xe0437a4bf59182 0x28925fbc729047a) (w 0x72c1744a258916 0x80e0e5820285d3 0x1b1a163c1cd058d 0x186c33646c78c3e)) (q (w 0x199e30d86668cdb 0x19a2203c3b9080d 0xee420146698c36 0x10061dc84008807) (w 0xf6a26ec3bb09b9 0x72c10043db876e 0x8160e582048403 0x19aa202c3b90809)))) (q (q (q (w 0x186431e466b8c36 0x79e0e481e68c7b 0x2dd25b6c31f16d9 0x18543154b758c36) (w 0x18a630a86288c57 0xf1a0fac1c703e9 0xed41f443c78766 0xfae1da83ea87d3)) (q (w 0x1942327c6170c9d 0x185c32646518c2e 0x75e0e281d68c9b 0x2a0a0ecc1c503b1) (w 0x6e45364a83826e 0x2dde08b8b7694db 0x2e42239c55f08e5 0x1cd40064b918bb6))) (q (q (w 0x1cb6396800c8e6b 0x33a006c7330019 0x1e1c11440cf8eb6 0x1d6e3c482288e67) (w 0x9b2114c78d0451 0x1eac18a426d8f26 0x1e1e3ea8434862b 0x10d23c4c7d70869)) (q (w 0x1f7421a478d8fb6 0x10d63ef84348f27 0x11da228c7e108a1 0x1fd428344778fc6) (w 0x141e3fb85068f57 0xc5223bc84f08ed 0x212c22843159096 0x1eae42587aa88a3))))) (q (q (q (q (w 0x1d623abc82f0ead 0x20143b64759900a 0x33e40280ce8edb 0x9b23b5c7bd0ed5) (w 0x210c3e0426d8f7a 0x1cce42187328f7b 0x1cb23c3c8430f0d 0x21143ad472d908a)) (q (w 0x1e2642287888eb7 0x1f123bac8350ee9 0x208400647c1906a 0x8a64108228801b) (w 0x1d3a3c6c8210f19 0x1fe43a9474f8ff2 0x1d7e3fc875e8ea7 0x1e4a39ac7f90e69))) (q (q (w 0x1ebc3bc47938ff2 0x1d2e3d7874a8ef3 0x823d7c98f0041 0xeec010443f887e) (w 0xede1db80208777 0x821d8c3b10041 0xef401043b98772 0x10e621c8020877b)) (q (w 0x82222c4450041 0x25e401047c59216 0x1f5e4be80208fab 0x823edc95f0041) (w 0x267c01047dd9336 0x1f864c980208fbf 0x823f1c9810041 0x262401047f5928a)))) (q (q (q (w 0x1fe64c280208fef 0x82402c9290041 0x2234010482190d6 0x7e00f84488043) (w 0x1122417c8d90891 0x6c2244015802a 0x1126478882e8037 0x2db23d7c8f10f5d)) (q (w 0x235c1d8482f839a 0xef60e783bc8763 0x1f523e2c8c70f89 0x23843eb47d591ba) (w 0x1f6e46987da8faf 0x1f7a3eec8fd0fb9 0x23d43f047df9202 0x1f8e47287e28fc3))) (q (q (w 0x1fda3fac8cf0fe9 0x23a43fc47f791da 0x201646588048ff3 0x82410c85f1041) (w 0x1d841ca40219102 0x227a41ac365145a 0x265a421c32f0662 0x27d400a801b003e)) (q (w 0x13041e8842c908b 0x4844cb484b8c06 0xd94516484f8256 0x21643d482dc90bf) (w 0x223655b839890d7 0x236607b81070f89 0x242e49583e11265 0x17e62fc86530d1d)))))) (q (q (q (q (q (w 0x2c2c37a827d0715 0x190449949298d76 0xd944ad49459272 0xcd4442495f86d6) (w 0xd944a349798662 0xcbc41a497d9166 0x4ac0908804906b 0x174c31f86dc9303)) (q (w 0x9ec06049858d32 0x128420c498984e2 0x264e5ac8418931f 0x8f24cdc6bb0de9) (w 0x1b7a14ec2a5053a 0x127421a42a58a96 0xaf45dd499f892a 0x2eee149839e96db))) (q (q (w 0x2fe630a86170ced 0x2fee0e381c5041d 0xafc26d813301c1 0x18aa5fec0f902ae) (w 0x164a40cc7931032 0x2ffe2a582a514aa 0x266a600c54b0b25 0x15dc4224c038b02)) (q (w 0x301e05280c6980b 0x8a619c82290f59 0x16f219cc37b1335 0x156437047ad83de) (w 0xfc42124c0986e2 0x15fc2bc88449817 0x6c00f87da981b 0x7b416f4c0f802a)))) (q (q (q (w 0x5400d87de9823 0x12742cc4c1393fa 0x305e09b8a80982b 0x1b7a60cc76f0305) (w 0x15fc2804c1b9462 0x307e3808a7e983b 0x266a610c6fd1615 0x1bf44cd4c23870e)) (q (w 0x309e02685bc984b 0x11d623784750b71 0x2302613c04b184d 0x2572614ca090b02) (w 0x30ae4cc89910e2a 0x1b7a616c6170db5 0x1c044b74c2f86c2 0x1c545014c318dfa))) (q (q (w 0x2822618cc3112ea 0x30c450089730e16 0x30ce1f985ca9863 0x1c9a61ac043076d) (w 0x30de37a86f90ca6 0x29e261cc6530df1 0x1f4441f4c3b89a6 0xd1c47e833a987b)) (q (w 0x30d60e48c348677 0xe7c55bcab70d69 0x31062a38500987f 0x3102607c96d181d) (w 0x155436f4c4187ba 0x13a422d85409887 0x311e32c8b0a988b 0xd3c624c63514fd))))) (q (q (q (q (w 0x29425980c69897 0x216c29b8878989b 0x314600f83b8989f 0x1e3a629c8250c99) (w 0x173262ac2830512 0x312a62bc65703f6 0x6c3f14c598dfa 0x316e4e5801f002a)) (q (w 0x165c583cb070831 0x317e579821298bb 0x29545424c61873a 0x312c1c286f498c7) (w 0xe62632c6bb0dfa 0x2c242cc4c678f76 0x31a651886e09613 0x2112635cab10739))) (q (q (w 0xb72636c5390a4a 0x29cc2cc4c6f9442 0x31ce1fc85d298e3 0x211263ac8090421) (w 0x30a63bc4ab096e 0x2942598541035a 0x1afc36b4c798882 0x2c2c13e8bf698f7)) (q (w 0x1b5a625cc4b1336 0x31f611e8b170c6a 0x173263fc01b1869 0x1c0c32986f10d32) (w 0x1a642e54c818bea 0x320432982e30de2 0x204a640c7030bea 0x152c3c94c838f52)))) (q (q (q (w 0x152c3ec4c858aaa 0x2a4c3bd454b8aaa 0x2bce57983949527 0x304e4fe801f1825) (w 0x22d2634cc690ff5 0x22ca643c9c50b02 0x164a644c9b30b02 0x16044574c8b94ea)) (q (w 0x1bec53f4c8d933a 0x324624186f8991f 0x8f2649c4790991 0x27f2153c2a7053e) (w 0x325630d861f0de2 0x325e281869f0b9d 0x163a64cc3ff09fd 0xfd46284b07960e))) (q (q (w 0x6c3f04c5187da 0x1ec264dc9f1003e 0x2d8c2ca4c9d98de 0xfcc2804c9f8cfa) (w 0x328e036842a9943 0x802652c36718dd 0x329e2e785cb04f2 0x32a621580390845)) (q (w 0xd9c65287b10739 0x32b60f782d89957 0x3f42744caf86ca 0x32ce0f78c609963) (w 0x19a265aca310db9 0x266c5858cb784fa 0x32ee2308c8e9973 0x1b1a561cac30739))))))) (q (q (q (q (q (q (w 0x136c1dd46c78a1a 0x164c52a86da997b 0x196c1c486f294ab 0x15641b58c6a997f) (w 0x330e38186b89983 0xb4a662c1770185 0x11f43354cc789ce 0x104423785969993)) (q (w 0xd9416e446f8922 0x11d623a85969997 0xb6a027c04f07d1 0x16e21f4c36303e2) (w 0x11a623a846d08d2 0xed41d9841112ed 0x32401980c688db 0x33362bb84fa88eb))) (q (q (w 0xd6e2e5835b0b99 0x120c2014ccf8db2 0x10ec29f4cd18b86 0x29cc41f453f8a8a) (w 0x334e25185968a8b 0x31c0648033012d 0x33560d285928067 0x15cc66bc4a90b3d)) (q (w 0x62c13d80ae99b3 0x2be2208569031a 0xec231817b012d 0xee06180c9049e) (w 0x1bc20bdc82d0ce9 0x154201427b99a2 0x29ee0948a7a99b7 0x164a5e7c053179d)))) (q (q (q (w 0x4bc27e4ac5958a 0x337e2a2859699bb 0x2de2670c6390dad 0x28745074ce38e02) (w 0x339e03883ba99cb 0x13f4674c4810805 0x33b626d84ff19d7 0x1564677c6410dc1)) (q (w 0x2d8c2cc4cf186d6 0x245267ac67b19e7 0x32a67bc90d0bba 0x2a642df4cf9811e) (w 0x33f6355890299f7 0x16aa67fc63f0d85 0x246a680c63103c2 0xb8c2e64d038bc6))) (q (q (w 0x190457742e38b96 0x154c2cb4aef941e 0x16842d54d05833e 0x34262d085a89a0f) (w 0x134c27f4d0b8bde 0x43407e87c49a1b 0x43657185ba81fb 0x13d2687c48f0d25)) (q (w 0xa0433b4d1187c2 0x16841714d138c7e 0x11cc23b4d158bde 0x11ce50e864707be) (w 0x343223bcae30db9 0x71c16d413b8276 0x34662d086a49a2f 0x346e4cc86ad12f5))))) (q (q (q (q (w 0x266268ec6b112f5 0xc1c4934d1f8d5a 0x348e35889269a43 0xec2692c305124d) (w 0x34c1d84d2787b2 0x15441b3873e9a53 0x34b630386b89a57 0xc1c697c6af124d)) (q (w 0x3452699c9991a63 0x34de3708d358c7e 0x1bda69cc55119a9 0x9fc0c84d3b8cb6) (w 0x41c6944d3d8dee 0x1aac17f89269a53 0x350635589949a7f 0x26626a1c6a912f5))) (q (q (w 0x1aac4934d458d4e 0xed42f18b5a9a8f 0x2ee435a4d498766 0x28de1da8a369773) (w 0x193c2e08c39130d 0x267421883b51322 0x352e35d86f89873 0x249c6a6c1e505a5)) (q (w 0x59418f83190d56 0x35c6a7c3b1063f 0xc7e008831e9aa3 0xa5c1468b531871) (w 0x83a146c98b11aa 0x20944848c390bca 0xb4c3c8830303a2 0xa341cf83250666)))) (q (q (q (w 0x287455e84f305ae 0x210441b87bb0f0a 0xd744c588d5076a 0xa361af836706c6) (w 0x235c37e8d3b18f9 0x172a5a9c6bb131a 0x354e32f8c3987de 0x261c4bb8d558b42)) (q (w 0x2d4c4c885d70bc6 0x1ad42ea8533003e 0x5743558927051a 0x263418f83b101ba) (w 0x267435d8d2906ba 0x266429b888b06ce 0x7a146c97b0d4e 0x2946a7898d0a66))) (q (q (w 0xa3443481af0322 0x266429b8d5106ba 0x6944bd8d290d4e 0x1a9c4cc85371116) (w 0x14dc445428d92f6 0x151c537831f834a 0x25ec3538999051a 0x5c2146c6a9076a)) (q (w 0x1d3c3af808501e2 0x262c46a8c550522 0x16217800b000a 0x14042c3031211) (w 0x222c1978329124e 0xe641ce82410a6e 0x53c42087bb0ed6 0x194c378400589be)))))) (q (q (q (q (q (w 0x26444c386fd01e3 0x21435d85e50bbe 0x1435586b5124e 0x2c6c2a8873e800b) (w 0x151c5374085876a 0x26746a183b5000a 0x350c18f828d010a 0x35144a1850f12ba)) (q (w 0x45c60c87f282e3 0xd940cf8a370aa6 0x250c0a78171115e 0x1d4c3ca417192ba) (w 0x19cc105809d0532 0x1ad412082630166 0xe7416d81850b2e 0x1dbc3fd88370732))) (q (q (w 0x1fcc50e87bb0f52 0x67c1b280090862 0x1aac1818926813b 0x20fc53985928167) (w 0x82c131c6b5030b 0xe74059890905b6 0x67c1b287bb0f52 0x2cc40385928167)) (q (w 0x144bd40b3833e 0x267435386a91332 0x67c05985470ab2 0x25744c188af06ca) (w 0x4743b1878a800b 0xa362698a2e8167 0xfa412083290165 0x1ea41cc839d05ba)))) (q (q (q (w 0x177435a88410f76 0x15fc28083f9130e 0x222c1d88977003e 0x14dc22d83d9079a) (w 0x26644bd892717aa 0x263435386a90d56 0x2c004898b11aa 0x264bf81290302)) (q (w 0x3fc005c0730299 0x21a40ab83b10167 0x6540d281a71116 0xa346a142998252) (w 0xa640048367133a 0x25fc4ae8983000a 0x143c4a1898302e2 0x6ec0d98162800b))) (q (q (w 0x19642b886f68013 0x7c00a83b082e3 0x105218fc4af0533 0x14a44bd442f80c2) (w 0x10c635386a91332 0x11fc0c84005800a 0x95c0f346738b3e 0x1d3e0ab888a8e7f)) (q (w 0xc7a3afc3b50f59 0x34fc002431f8976 0x1d8e61e86b4800b 0x1bda3cac62d14fd) (w 0x160c37b48d58aea 0xd2436b498b8cb2 0x16e25a9c6390d76 0x22ba60cc64108ee))))) (q (q (q (q (w 0x160c00a474f8e9e 0x8d418c8bf71976 0x235c0b28163045e 0x25fa61ec6fb131a) (w 0x349c27484d31682 0x222c61e81a5133a 0x14a44c181070a6e 0x348261ec3b1076a)) (q (w 0x18044c84d218d62 0x34a63dd839e9a4f 0x25ea6a7c6bb197d 0x257461e8d519a42) (w 0x30f62878005132a 0x30f26abc4b10b3d 0x30f600289950616 0x356627e848109fd))) (q (q (w 0x330a6adc1af15b5 0x6943a74d5d8c1a 0x14cc4bd474f833e 0x3586185895c9abf) (w 0x24226b1c3b51681 0x1bec4cd4d658c12 0x35a62fd86b89acf 0x14a44c1874f1ac5)) (q (w 0x1d3e18389271a3a 0x1ae46b1c5a309d1 0x1aec35286b112f6 0x249c3a7899d0df6) (w 0x37406f80d3060e 0x34846af40d392ba 0x13f427f8481003e 0x263418580d312fe)))) (q (q (q (w 0x143c61e80d701be 0x13a2069c005132a 0x34c69940dd88b6 0x2422002c005132a) (w 0x34ba069c9870ebe 0xfe450d43018602 0x30f657e89868e9f 0xe62690c5e10ebd)) (q (w 0x235c52d4d5f993a 0x67c2c94a5b931a 0x35b6148839c9ad7 0x24244ae81ef06f1) (w 0xde26b7c30d0616 0x2b3e1b28331159e 0xc7a6b8c30d1211 0xc7437a431f931a))) (q (q (w 0x1c1435c43218642 0x2b8e57185b89ae7 0x2a5a60cc3b51831 0x349c1da864115c6) (w 0x34be1828d2e95c7 0x1ae26bac5f50d71 0xc044cc4d778bde 0x35e62f789868603)) (q (w 0x13f26bdc6af1331 0x32326bec4fb00b6 0x40c0b1818115c6 0xfec4c3801b01ba) (w 0x13fc2a3851507fe 0x4b468d84d31afa 0x17540028017131a 0xecc1da8b5a8303))))))))) (q (q (q (q (q (q (q (q (w 0x346e1fd850095c7 0x14b40b1801b026e 0x13644c680170a62 0x25dc57189831afa) (w 0x175430086071322 0xd940cf839c9aff 0xc2c576895c9b03 0x35fc0f78d6f191a)) (q (w 0x204c40887a90fa2 0x18242ea89090ebe 0x250c0c085ef130e 0x305c4574181800a) (w 0x25745718cf112ee 0x1c3438889831322 0x215440887d10e1e 0xc146914ae3901e))) (q (q (w 0x33c62698d7c991b 0x19042ed8ae30b81 0x1c3437d8991133a 0x24240f786b9076a) (w 0x1706678897b191a 0x347a571c5db1831 0x1706678897b0b82 0x19041b386e30b71)) (q (w 0x1bec4c8895d133a 0x3062371c70d0e22 0x176c4844c1986ce 0xed43714c8d9322) (w 0x1b8c1868c8c8dc7 0x34c44cc86b90e1a 0x144a185c10a8e 0x121c33545c18302)))) (q (q (q (w 0x1b8e2e785cb03fa 0x140423d84d90035 0x1642158aaf09fe 0x1c6435c4aaf80a6) (w 0x2b7428086e3191b 0x33c61ff85cf00b2 0x1ae44bd870d1a3d 0x16aa68fc4ff09a6)) (q (w 0x1bac35c4d238c5a 0x16468f85010dc6 0xffc2d085cf0b96 0x140c085c1130e) (w 0x17063828d768303 0x16b4371c63b03cd 0x6c1e985a91a3f 0x20bc352851709ba))) (q (q (w 0x197c372830d060e 0x5c4c685a11a2a 0x260c0c08005001e 0x35be6bb85ef0b82) (w 0xc026bfc63f0ba1 0xd9c69b43018e22 0x2cac42b830112ba 0xc061da8b1b0aa2)) (q (w 0x260c69bc70f1a65 0x35bc6bb899d0602 0xc060c0897f1286 0x26444ae85d91831) (w 0x1c1438c871d133a 0x35be30086b89833 0x34746c1c5291305 0x64268ec307124e))))) (q (q (q (q (w 0xc7400b8009024a 0x58c0b285730156 0x25ec293852b0036 0x5c4c6850f0d5a) (w 0x2668e89991306 0x34763788cb70de9 0x12571c36715c5 0xf342d440098012)) (q (w 0x361e0f78afe9b0b 0x2dca042c3670109 0x93c52d4d8983de 0x6bc06180c90642) (w 0x267443489910142 0x12840308547115e 0x28dc58d848f0946 0x2cac2088415141e))) (q (q (w 0x178469088110fa2 0x266252dc3b3076a 0x296c6b84d2f9a5e 0x25fc0028d2d12ee) (w 0xc044c389430302 0x15445424a5b8012 0x1c6c4ce895d1b17 0x267458d8b010e06)) (q (w 0x2a5a6c6c3b50e06 0x1bec6974d8f8aa2 0x2c6c5808d8e9a5f 0x36344c88d2f133a) (w 0x1bec6994b01876a 0x2cac58d899d1a5f 0x26442ed875f1022 0x296c58089091b1a)))) (q (q (q (w 0x25fc18089870012 0x264a183b50302 0x6066a485e30ec5 0x6044c886fd1a89) (w 0x1a9c615430192ee 0x1fbc3e78d49010a 0x25dc180899d1636 0x80c02f4301876a)) (q (w 0x2ac1f885f1024a 0x6c2d48163046a 0x1b4429b853302ca 0x2f4c181869f0a2e) (w 0x26644bd8927079a 0x263435386a90d56 0x26540028301002e 0xc0403889430012))) (q (q (w 0x250c0048995000a 0x1d8e1e687068603 0x26523f7c57f0035 0xfec2814a5b8d52) (w 0x1afc28c81649603 0x6c1fd8c1c8a33 0x42406e850f02c6 0x134c29b86ab124e)) (q (w 0x5c4c686a912f6 0xe3c390897f025a 0x58a6a4c58b132a 0x14cc28085150fde) (w 0x25da3f7c01707ea 0x25ec29b87ef0302 0x26343648c2b0d52 0xeb40a64d8d825a)))))) (q (q (q (q (q (w 0x35246c68d44875b 0x1fba6a4c97f132a 0x35123f7c12d0a6e 0x13f428a81630a6e) (w 0x4b400b84d3051a 0xc044bf8d491a86 0x58e0048995000a 0x3512180c3191735)) (q (w 0x1b5a18cc98d0fde 0x14dc28c862d0602 0x6044c886a71332 0x350c00b831912ee) (w 0x58c0048995000a 0x160c299801a8603 0x2144ce83210a2a 0x26340b282ff12ba))) (q (q (w 0x143c3538999002e 0x266429b86ab124e 0x2572042c97b0d4e 0x154c51b809d1a7e) (w 0x25fc52d8085115e 0x2654002814f0602 0x160b189430012 0x163a042c8370d69)) (q (w 0xfdc214409d891e 0x350c0028d8282c7 0x35f2002c009132a 0x146a243018d36) (w 0x1092002c009132a 0xc6625a80098796 0x38218fc01b063d 0x48c07a82bf09b6)))) (q (q (q (w 0x28f455c801a81c3 0xa6600d82988643 0xc7a28cc62d18f5 0xa6218fc4af131a) (w 0x9c43494299931a 0x28de0968d1a8fdf 0xc82425c0771095 0x1c409683f50632)) (q (w 0xc8612e863c8633 0x2b5a52dc10f0299 0x16842d64ab989ae 0x31ee1b383969737) (w 0x346e23d847d0ded 0x35ea69fc3cd0845 0x182435c4d498e1e 0x32ae1498caa9af7))) (q (q (w 0x26526c1c36705b9 0x22ba6c6c4310d72 0x250c4ae83791582 0x1d7c40987a90616) (w 0x26546c685d503de 0x26746b289430862 0x22be21889951b1a 0x363421886091329)) (q (w 0x24245718d609b23 0x22bc21889951b22 0x129433d48af9286 0x22bc6bc4d61852e) (w 0x22be21889951b1a 0x26544578d6f1321 0x96c31e48af8862 0x265469b88ae84b7))))) (q (q (q (q (w 0x13646be48af8862 0x35e607b83b09a6f 0x84c69081e91879 0x1f4c3e48785157a) (w 0x179c14a80670826 0x11e44c8897710d2 0xa6418f84a90962 0xc7e24783b3076a)) (q (w 0x22bc18f851b1aa1 0xc7e4a18431132a 0x1f4e18f8d911211 0x26543e98d491a49) (w 0xc7e18f89090862 0x1f4e40887d108d9 0x261a408c5d90b72 0x2af46908c3d9a16))) (q (q (w 0xed403384130f92 0x35ec48485e70766 0x123c21889951286 0x12d44bb845708a6) (w 0x12f443484bb1322 0x30f2209c8af063e 0x115c4bb84131832 0x22bc18f84b508a6)) (q (w 0xc7e21889951286 0x17bc4c387d31a41 0x25dc25085d51286 0x359418f89830c0e) (w 0xa4c33d44138d72 0x1b6c69a89868863 0x13bc59588571b1e 0xc7c4c18551076a)))) (q (q (q (w 0x1f4e2f38d708977 0x12ec4ce8d2f0825 0x22be55e85bc8977 0x2abe57e8aaf194d) (w 0x2aba53cc4db14f1 0x1684557c5fb07e6 0x25fc4c6830d1833 0x2b8c6b844bb8976)) (q (w 0x1c444ae84bb130e 0x266420986fb133a 0x204225dc9431a62 0x20464bb83b50c82) (w 0x250c4c6c3670db9 0x11b43e48a311a6a 0x20444c3871112ba 0xc7c4c189770942))) (q (q (w 0x266437d899d0976 0x1b82209c4131a62 0x1f4c209446d94ae 0xb72209c4bb12ee) (w 0x183435c44bb821e 0x104c69347d38e1a 0x26443868d329023 0x104e40886b90826)) (q (w 0x204625f80910195 0x257635d8351178d 0x1a3a571c4ab0d29 0x353a61ec69708fa) (w 0x175435a4d218dfa 0x312e37e8c4a9a4b 0x351a684c3cd1a11 0x25dc1e68d2797aa))))))) (q (q (q (q (q (q (w 0x265418f89830302 0x180c69f4d2f8826 0x2652698c3ed0956 0x13fa693c4131a4e) (w 0x249c070843f025a 0x265400288d70d56 0x2af43af48d78826 0x1ad44848987106e)) (q (w 0x250c2ea86050bda 0x30fa3afc413132a 0x34fe0d28d33865e 0xa0461585dd124e) (w 0x1a44346898701c2 0x120c23c83f90762 0xf643af88d707f6 0x18b469889771a4e))) (q (q (w 0x265418f8983000a 0x14dc44586c90826 0xa64697899109a6 0x1a32002c5330a42) (w 0x267424786fd0cb2 0x28743e88b1b0822 0xed435a8837107e 0x265418f89830766)) (q (w 0x351a1d8c62d0826 0x261c2d085ab03ba 0xec42f485dd1212 0x1d7c20989950c5a) (w 0x35e456b43b19322 0x1a7c1f8803711af 0x16a42d88423085a 0x12ac3168987879a)))) (q (q (q (w 0x26443af83b112ee 0x1d7e0d283988763 0x2b5c01b80711af1 0x16c423c869f0852) (w 0x261e1e689870b52 0x1c403b8a2911ad 0x108c214847b08fa 0x120c37848d7879a)) (q (w 0x1aec46b89918902 0x1ec256842c91af 0x26745a081a310d2 0xf344c386d111ae) (w 0xec40c08977076a 0x14dc445800512fe 0x260c29985210532 0x21a62098995063e))) (q (q (w 0x175430585f101a5 0x175435a8837157a 0xec40c0897710d2 0xc7c4c1800512fe) (w 0xa644a18413132a 0x1092002c5330a42 0x140403880d388f6 0x41c5704181825a)) (q (w 0xc7e038814c8533 0x104c4ca80051a89 0xec668d8692800b 0x104c4ca80051a85) (w 0x104e10085cc800b 0x16a2434c4d909f9 0x1cfc2d4488b8d3e 0x235e34f873f8b5a))))) (q (q (q (q (w 0x249a4a1c4c10859 0x25de17782fb1a82 0x2ae24bfc32f0731 0xa4c694498781ee) (w 0x25de4bb80049573 0x1bc25f8c35d17e1 0x15c46234c2b8ada 0x349e12a81e6988f)) (q (w 0x1092694c38705d5 0x7c3eb407580ea 0x34be4de801b002a 0x2d845b6c38116d9) (w 0xaa4150823d0e52 0x3d408287d69a83 0x13f41ff8cbc9a87 0x10c0f34cbd8a02))) (q (q (w 0x351e2d482531a8b 0x2f926a4c3511111 0x67c42e4be5895a 0x178c35a4d4f834e) (w 0xc7618e81649aa3 0x6a6b2c6ff1695 0x279a6b8c4a9096a 0x2de26bcc5dd0bc6)) (q (w 0x5464d4d7b870a 0x175457c4c9b93e2 0x333626c8ccc9b1b 0x62a6c7c125154d) (w 0x30440eb4d91863a 0x1e2c39a87750232 0x122c3344d938f1e 0x15442784d9584fe)))) (q (q (q (w 0x16f44048bfa9b2f 0x23ac47983e10526 0x71c2ea85ef0c02 0x1e9c59584f09013) (w 0x366e51681171b33 0x23226cec6ad11bd 0x134c6ce4d9f8d5e 0x151c2a888e309fa)) (q (w 0xbec46683671626 0x5326cec8d1038e 0x8341ce8061032a 0x1e9451087810f62) (w 0x23341498aed06ce 0x71c18682fb118a 0x23440718da1838a 0x367447d870d11e6))) (q (q (w 0xc1c6cf4d9d8616 0x23fc37d8da391f6 0x23fa6cecd9d1b4b 0x1c6438288f31b42) (w 0xc2c4688d9d11ce 0x1ec41cb4d9d81c6 0x1ea442c8a269b43 0x36a618388c89b4f)) (q (w 0x1e9c5958d971b49 0x368a6d2c1c705be 0x238c6d288e70e1e 0x43c0938129119a) (w 0x23cc0cf8caa9b47 0x1c3c38688ff11ce 0x233435788fb0df6 0x32ae18682fb118a)))))) (q (q (q (q (q (w 0x228a6d2c6af11f5 0x23440878da31956 0x32ae6ce8da90616 0x164a6cec5590dbd) (w 0xf842de4da38ab2 0x1a9c47b4da9838e 0x36b635488de9b57 0xe626d7c6a711f5)) (q (w 0x13142164db18332 0x207e3e0881e9b67 0x36ba55fc713157d 0x29a446f4daf8c5a) (w 0x29a635386a911f6 0x36d626381bf0191 0x17946dbc29317f5 0x1aa429488de9b73))) (q (q (w 0x341a6ddc30711ee 0x177447581dd0c5a 0x203c2dd4dbd8baa 0x36f44794dbf8f4a) (w 0x28840424dbd8bc6 0x36b26e0caed010b 0x23ac2d081dd15f2 0x36f42f488c49b5b)) (q (w 0x179417e88c49b7b 0x1d0e3a184f09b87 0x23fa6e2c1e10fcd 0x18fc320835d16f2) (w 0x29a26e3c5bb1a2e 0x177c46d88eb0b42 0x29a635a85d51b7a 0x23ca6e4c3cd17a9)))) (q (q (q (w 0x1e0441b8db914d2 0x23ca6e5c7a51442 0x29a635a8a690bca 0x1a26e6c65316f1) (w 0x193c14888250e96 0x16f41f2821117f6 0x23ac2ef8da90b76 0x2af46dc88f31b9a)) (q (w 0x29a442088370f0a 0x23fc4518c0311c6 0x345c576835d06ca 0xbfc46288d11b96) (w 0x1c00181c70606 0xc1c47b8227038a 0x237a001c2ef119a 0x36bc46288db149a))) (q (q (w 0x29a42ea8dbd0d52 0x36b446240078d6a 0x1662113c5d711b6 0x193e25383e5834e) (w 0x23444798db71189 0x23dc388870d060a 0x28843c088370d6a 0x30ca182c0030f4a)) (q (w 0x68c5a748a38b42 0x289c320810c949b 0xd9c17f88d094d3 0x2312601c2ef119a) (w 0x21043c28db90606 0x1bec46888f70d6a 0x345c60188ff0e02 0xc17788cd060a))))) (q (q (q (q (w 0x23446e088fe860b 0x1c3438a86fd11ee 0x23340e3830511e6 0x1c92182c00305de) (w 0xc6dd88f7000e 0x2bb45108837060e 0xbbc466838f038e 0x370c47b400791fe)) (q (w 0xc38a871111e6 0x17942f182269807 0x1bf437d88f311ee 0x175460188d1000e) (w 0x1bda001c003060a 0x89e31f80078a8e 0x140a182cb0f0db9 0x2a5a601c6f90d36))) (q (q (w 0xc1c6d54c338a8e 0x1662001c00311f6 0x12842c74d178946 0x367e0018d9e9b53) (w 0x2b8a6d5c4830801 0xf745c34ae38cb2 0x16a422b842c970f 0x36be3298cce9b5b)) (q (w 0x2f1a3e1c7c307d5 0x202446d4db78dfa 0x36e638786b89013 0x365a6ddcd9f11f6) (w 0x71c5984d2b9a56 0x36f417d88cc9b7b 0x1ae437d88ff0aa2 0x36ec4738d9f11f6)))) (q (q (q (w 0x1824473c30b11a2 0x239c303880891ff 0x202418588d09013 0x20ea404c8ff118a) (w 0x123c2cb48e78cb6 0x23de35588f691ff 0x202600188c91012 0x36ba6ddc10f09e1)) (q (w 0x1c346d24daf8bea 0x36966b780031192 0x10a26decd9f11f5 0x371c4664dc187ba) (w 0xb3417d88eb1956 0x288455e879b0bde 0xcbc5fd877b0f02 0x231418588d10526))) (q (q (w 0x71c29b887f0c12 0x23cc00188c9038a 0x71e6de85d51b4a 0x23ec197853710fd) (w 0x23240e28d9f059a 0x306447541c58006 0x2fec2f385db11b6 0xa4c0e2879b0f02)) (q (w 0xbec4688cab118a 0x71c35c830b061a 0x23cc40488e311de 0x1ac446f41c59b4a) (w 0x71600188c9038a 0x19b20e3c12314f1 0x2026347869708fa 0x167a43fc04307b5)))))))) (q (q (q (q (q (q (q (w 0x3112462c1bf098e 0x71447b48cd820e 0xc82001c0031192 0x1c045a941c588ca) (w 0x232637e8dcc8643 0x2572468c1091a85 0x66441a48db8dfa 0x237e00b8cec906b)) (q (w 0x2062471cd8d17e5 0x67c66048198c2a 0x23be21b8c7891d7 0xae2239c55f08e5) (w 0x133a15bc2b70456 0x11ca15cc4d1086e 0x34458f44738926 0x134600f8c7e899f))) (q (q (w 0xf122afcbc119ed 0x1bfc58543c58006 0x23de0f782de91e7 0xb6a47dc45b10fd) (w 0x9942dd495d8622 0x29e61f085b884cb 0x2c7e09681230fbd 0x5925a9c3e109e5)) (q (w 0x64e0c881930356 0x19425fdc11305bd 0x1d740764c7984ce 0x762076c0030e56) (w 0x154c4e94c7f8ee6 0x15444614cab8ab2 0x27d2655ccab116e 0x198437c4cc18d4e)))) (q (q (q (w 0x5400f882099db 0x2c2a67bc8730036 0x4640764d438df6 0x90c40c4d8d8226) (w 0xe5a121c6750cf6 0x209a6cfc367193a 0x12c08e4da5996a 0x1402025c2dd05b6)) (q (w 0x32f2028c05100aa 0x74008856f0266 0x213642686e09b7b 0x370e1b8811705c1) (w 0xfaa03ac3cf00e9 0x12c400a47c78f8e 0x1bfc6114dc7897a 0x373638686b89b97))) (q (q (w 0x2025bec00316f9 0xc5c840818006 0x1cae001872a9723 0x1cb2006c0030019) (w 0xc39c472d8006 0x1cbe001872e8e73 0x1e3a39ac0030e69 0xc3c8478f8006)) (q (w 0x1e2e001878a8f23 0x1d6a399c0030e65 0xc54f475b8006 0x31560018c54953f) (w 0x364a114c0030451 0x14242c340038006 0xa0424786969b27 0x3ee07d87c49b9f))))) (q (q (q (q (w 0x37464e1870d137d 0x36721cdc4a10735 0x14242c44d9d86d6 0x228e2f888a29ba7) (w 0x37564d884a310f1 0x954348848b0189 0x319c42c4dd78c6a 0x67c1b58d9d18cf)) (q (w 0x95c12586909b3b 0x1d2639587489bb3 0x19ea426c4a11099 0x15443704ddb8942) (w 0x5400d87f89bbb 0x1a326efc9d9003e 0x10d26f0c633096e 0xd7c62a4de38e72))) (q (q (w 0x1ad26f2c399073e 0x37a64158de79072 0x20dc6f5cabd0b75 0x37be35a8ded83de) (w 0x1092473c8e719c5 0xf2406e803508aa 0x7de0e581f68793 0x37c606f851702c9)) (q (w 0x37ce09680510299 0x46a6fac12f1701 0x8d41aa411b8e5a 0xffc2e7472d8456) (w 0x33407641f983f2 0x153c2a487d881db 0x37e61c286f89bef 0xd9416e87611419)))) (q (q (q (w 0x325664a80149bf7 0x174a6fec3c11bc5 0x1aac4fa4dff8402 0x186430f86d69c03) (w 0x16a443f85aa9c07 0x381635489f490ff 0x187430c843d10fd 0x2f2e3538bca90ff)) (q (w 0x187430c85f11b09 0x382602a84009c0f 0x27e2705c5ed0b99 0x1742e54e0d8d4e) (w 0x383e30e861b0b9a 0xfaa703ce071355 0x2102708c7d90f82 0x384e35a8b5796ae))) (q (q (w 0x27e270ac6a91379 0x1aac49b4cc19982 0x2eae5d582129c2f 0x7bc16d4e1985b6) (w 0x187430c8d849c37 0x385270fc9ab1c3b 0xd1c36b4e219c3a 0x1a9c35589f9126e)) (q (w 0x388e4fa86190c3e 0x27d2712c3bf09c1 0xeac7114e219c42 0xdc41704e238616) (w 0x4bc45d895303de 0x84a713c10f0252 0x87c2d54e2983de 0x187430c8223043f)))))) (q (q (q (q (q (w 0xcec3808e029c57 0x387219dc23713f2 0xf842084e1d8c16 0x187c26986a49c5b) (w 0x26f2717c2bb0c3a 0x17bc4f24e1d9c3a 0x1f1e39c87c69c63 0x38ce4fc85371131)) (q (w 0x35162d58d450b51 0x38d630e86190462 0x13c271bc5ed13e1 0xf742774e398226) (w 0x1c64263868c9c77 0x186430d82e313b2 0x1c4c7064e3d8c3a 0x186c71fc4c70d1a))) (q (q (w 0xacc71e89f50c32 0x388c11b82310562 0xe740cf88ba9c83 0x1a3437e8e0c9c87) (w 0x186c2e54e45898a 0x7a42e64e478c3a 0x276430e861b15fe 0x391c1ee896d1c82)) (q (w 0x2bfe711895313fa 0x2bfc4e583ff0825 0x391c30e82370c36 0x104c1778e348827) (w 0x2bfe60d87b08827 0x39142004c1b873a 0x27d430c844309d6 0x391630d8e0f1c7a)))) (q (q (q (w 0x53407f80f30771 0xcd44fc4e498372 0xe741cf835d1192 0x4bc7248899034a) (w 0x1eec3c2821300c2 0x26ac2f486b51082 0x80472289cb07e6 0x104c2e68e0f03d2)) (q (w 0x27d472089d91c8e 0x1874478861b1c7a 0xac448c896d0502 0x8dc71182310566) (w 0x8dc11882b30bda 0x7a416d44139c46 0x18641a948f18b9a 0x1aac49b83538c3a))) (q (q (w 0x40444c4e0f8826 0xd9c37c89fc9c7b 0x390630d861f06ba 0x383e20985f31c1d) (w 0x27d42fe821b0b99 0x104c30e861b1c1e 0xab451389f08437 0x28c410d89e510e6)) (q (w 0xcbc1988e328827 0x27f42c086f88bfb 0xd741b283671176 0x387a707c61b0c3e) (w 0x187c6154e1f8bba 0x186410f4c2b8c36 0xcb43c8421f8c3a 0x1ec2154327864e))))) (q (q (q (q (w 0x39161838e349c67 0x3912178c2f11c69 0x7bc5764e47843e 0x393642087a91c97) (w 0x186430d8e3f13b1 0x8dc11882b30562 0x388c72389f5043e 0x38867238e209c7f)) (q (w 0x38d617582bb1c69 0x17f443f4e4f86ba 0x393c1cb82ef126e 0x1ea414087bb1c4e) (w 0x177c71086b51082 0x391c4fa821f1232 0x86c4f28e2312da 0x17f472589528bfb))) (q (q (w 0x177c35a88410f52 0x87c10d89e51232 0x388c4b68e4713ea 0x272c2a88a0e8bfb) (w 0x1ad441b8a1d0bfa 0x177c71f8e211356 0x86c4f28e4713ea 0x390a2fec21f1232)) (q (w 0x25b4140835d070e 0x4bc2c3487f9c46 0x38d42238443024e 0x21043dd887f0df2) (w 0x186c30f858b0d6a 0x279410f89190bbe 0x38862fe89fd0436 0x186c26387090d19)))) (q (q (q (w 0x18642d54e278c32 0x2cf44a94e358c3a 0x83c0e88e34967b 0x254c42081ef0f0a) (w 0x177c1408e210d6a 0x276410d89e51232 0xacc2fe89fd1c4e 0x8dc118821f0562)) (q (w 0x1d240344e219c46 0xf9c08c84f28e93 0x388466189f49c4f 0x87c15985fd13fa) (w 0x87e71182370462 0x8c410382b30c02 0x2cf22fec2371c46 0x279443f895303de))) (q (q (w 0x21043d487bb0436 0x187c379487f8d6a 0x27d443f8b3d8c36 0x17f610f85d50bfa) (w 0x38f243fc6031355 0x182c48c4e21834a 0x27e271ac21f0bfa 0x1284701867d0d96)) (q (w 0x69c43982ad13e2 0xd741cb839d064a 0x20f43dd882d167a 0x38d44d586b51082) (w 0x1754711896d0502 0x1b2e10f85fd1232 0x2464365860913e9 0xaca2fec21f0bfa))))))) (q (q (q (q (q (q (w 0x1a2c11882370446 0x17f6711821f0bfa 0x3302365c7750f15 0x17f44ec87050dfe) (w 0x3306111821e967b 0x24dc1778e1b12a5 0xc9470189f90662 0x388c4b68281072e)) (q (w 0x13ba71ac21b13ca 0x187c37885471772 0x30ac4e583e10c36 0x180c4d5821b13ca) (w 0x8dc1188cc10566 0x2cf410f85d51c46 0xaca2fec5fd13b2 0x27d43048b3d8c02))) (q (q (w 0x388c11b82310bfa 0x8c459e45fd843e 0x2cf610f8e23046e 0x2cf25dcc1290a01) (w 0x2d5a59ec21f0c12 0x34944fa4c2b83de 0x38d2660c21f167a 0x330442087bb0f52)) (q (w 0x88c48c82b30d16 0x87c11b823106ce 0x17f44fe8e2312da 0xc941988bc89983) (w 0x5325e4c6190c3e 0x26f266dc4ff19b6 0x1aac35489371c5e 0x2cf44fa8cc112a6)))) (q (q (q (w 0x43c5a9887e9983 0xe5c1928bca90ff 0xa0443f82eb06ba 0xacc345821b13ca) (w 0x1eec11b82310446 0x1ad441b8a1d1082 0x87c2ea8cc11396 0x388c4b68b3d13ea)) (q (w 0x1ad4209883690ff 0x8dc15a80b10566 0x388c10f85d50462 0x17f44fe8b3d13ea) (w 0x27f443f895306ce 0xad6711896d0bfa 0xad615a8605043d 0x2464209ce4d0d69))) (q (q (w 0x175443f8953056a 0x27d410d89e5043e 0x27f4711896d167a 0xaec70b42b58bfa) (w 0x246435a8e4d12a6 0x86c4f2821f0baa 0x388c4b68b3d13ea 0x88c15a85fd13fa)) (q (w 0x874102421f843e 0x17409d421d80a6 0x20da09dc2050406 0x87c0f486b5115e) (w 0x27944d583e10bba 0x38ac09d42238436 0x86c11b82231396 0xf34212413b843e))))) (q (q (q (q (w 0xac4262821d0447 0x81402e82310566 0x388c10f82370276 0x1e44412413b8436) (w 0x3854715813a843b 0xac63228a9e8277 0x4ec4fa868b05e1 0x80c71182310566)) (q (w 0x86c10f82371c56 0x4ec35c89f48437 0x8c415986010436 0x27d411b8e2b1c46) (w 0xa4c6d0413b8276 0xc34722421b9442 0x8c61a98918843f 0xad610f860113e1))) (q (q (w 0xbc625085510b1d 0x15021a9ca9914f1 0xe7a2fec4e90206 0x21ac542487f9916) (w 0x2c0e5818a96967b 0x2c0a406c80d14f1 0x386c7184a7987c2 0x2c0e1cb87b11442)) (q (w 0x246449b82931792 0xbec186830712a6 0xd7415a830b12da 0x186c30f89fd0de6) (w 0x32ca15ac21f0d6e 0x369c70d4bcb86ce 0x289c54383969917 0x32ce02b8402950f)))) (q (q (q (w 0x2c0a660c601043d 0x2f2466089f10526 0x254c48c893706ce 0xbec186830712da) (w 0x87c35b82b50616 0x2e5a15ace01043f 0x2c0e26b82c30262 0x38525cbc21f1c09)) (q (w 0xad449b4bc98a52 0x349614983969983 0x2f2610f8bc913e9 0x1e2a226c44d0c55) (w 0x16c2004da18c92 0x38065cb8e1c9b4f 0xe62702ca31152d 0x2f244fc4e1d86ba))) (q (q (w 0x2f26013872e93f3 0x87c4fa86a713f1 0x388e0358d8e93f3 0x8c24ecc9f913b1) (w 0x175410f89f50bd2 0x27e65188a848463 0xbbc4a94e2b906e 0x27d44fe86b51c56)) (q (w 0xbfc4b64e2b843e 0x27644fe85511c56 0x38ae10f89f51c2e 0x385644c85371c29) (w 0x87c4fa82ef1c2d 0x38560d28e149c5f 0x38c64ec821f13ea 0x38c42c985471c81)))))) (q (q (q (q (q (w 0x254c35a883f14e6 0x276410f89f51c5e 0x38bc70a839c9c5f 0x1ad442087bb0526) (w 0x38564ec821f13ea 0x2264717c1a50b31 0x1a4c701848f06a2 0x186c70a89f10dfa)) (q (w 0x24dc715813b0c32 0x27d435a883f14e6 0x246470689d9043e 0x25b4181821f13ea) (w 0x1a9c19d4619926e 0x87c4fa89370c32 0xd74003433b9c56 0x27d4355833a800f))) (q (q (w 0x223435a433b843e 0x12c00687648c33 0xf7420b8e36801b 0x7bc4f285d30b9a) (w 0x276430e861b03d2 0x276471085928097 0x69c56d88728ecb 0x27642c989d9032a)) (q (w 0x24dc41f8a730eca 0x22404e80ca8ecb 0x22ec44c8bfd0f5e 0xffc0ca819f034a) (w 0x19c2e9839d10e6 0x12c4f280610412 0x187430d81e903de 0x1eec48c89d90276)))) (q (q (q (w 0x254c70787d11082 0x29cc19d89cb05de 0x21043d482db107e 0x24dc17789531c1e) (w 0x1d944d5833b1396 0xbbc4a98e0f0976 0xcec4e588410f52 0x87c4fa86b5126e)) (q (w 0x25b415a89370606 0x92433e404b85fe 0x27d40258e16813b 0x1a8c6a6404b843e) (w 0xad60d38d6c8277 0x151c30d861f0df1 0x15c0c5461b8096 0x2e5c5c089bc8c3b))) (q (q (w 0x12c2a3833b1396 0x156430d89fc8c3f 0x8ec11b88bb0716 0x383211bc04b13b2) (w 0x1ebc2a38c950e02 0x10f4221812d0246 0x22ec2ac89fd088e 0x4a411b89d90096)) (q (w 0xcec4e5861f025e 0x381a025c21f13ea 0x26f470f89e50bd2 0x175410f89f5172e) (w 0x380448c421f8096 0x8c4660421f843e 0x12e025821f1356 0xe5a10fc5751b95))))) (q (q (q (q (w 0x1bfc4cd416d82da 0x8de122878e8463 0x352211dc7090ded 0x102c1e2433b868e) (w 0xcbc16643c58052 0x110e1778946887b 0x2f6a223c0710fb9 0xbbc4a6461b8c5a)) (q (w 0x1d960ec820e8c3f 0x25523d7c29317f1 0xb410a487385de 0xbbc4ac488d804a) (w 0x74c19682cc9133 0x13043018422865b 0x24661b686de9177 0x17a49bc6390b5d))) (q (q (w 0x194c5f449538142 0xa143c5496d8bda 0x180c2d8428b8516 0x9a404f49ab8c5a) (w 0x5ae0b5839484d3 0x2a82176c2ed12b5 0x94c5f78b0b062e 0x1aec5e389ab0392)) (q (w 0x1c544b349bd8096 0x113c33e49cb8e26 0x279601e8d2693b3 0x267e4cf89d90869) (w 0x1c044a08b891159 0x194c70549d98d76 0x18c20a49f18b42 0x7bc2df49f587c6)))) (q (q (q (w 0x2a8609587dc93fb 0x16a25cbc8991279 0x44c16e4bdb8bda 0xc40148210992b) (w 0x24e2014cbfb0e72 0x1ce649f893313e2 0x19f2660c63903cd 0x16845ed4d278526)) (q (w 0x24cc521893917b7 0xdd602583749a93 0xdca11ec04b0479 0x12c52943738096) (w 0xd0e025834294a7 0x2c525b0c04b16c1 0x12c1c24b158096 0x20ee025883a870b))) (q (q (w 0x2fda58bc04b162d 0x12c00a4bf78096 0xa76025829c802b 0x7a00dc04b0035) (w 0x12c632401f8096 0x312e0258c4a98cb 0xa9a63ec04b18f9 0x12c62842a78096)) (q (w 0xc66025831898a3 0x35ea557c04b155d 0x12c60c4d4d8096 0x35060258d409833) (w 0x371a6b8c04b1ae1 0x12c2684d7b8096 0x371e0258df889a3 0x239a0fbc04b03ed)))))))))) (q (q (q (q (w 0x68c2cc404b8096 0x372e12381d891cf 0x46e4bb80cd0235 0x19d432882850cf9) (w 0x372e6e5820e9bf3 0x24c2700c11f0fb9 0x544024e038c3e 0x382e17788869c0f)) (q (w 0x1fd2706c3630f1d 0x1f72707c015003e 0x35c400a8e15803e 0x1fda70bc4b50952) (w 0x387e00a801f0036 0x381a710c3dd09e5 0x1f12703c01f0036 0x2fda715c015003e))) (q (q (w 0xe2469d4cbf997e 0x38c662c8cbe9a77 0x24a271ac3890479 0x36440c84e37857a) (w 0x29fa055c1250156 0x2240224d918c72 0x2e6e2f98b9a9c7b 0x385600a801b1c29)) (q (w 0x13ca71fc65b162d 0x36540c84e4187c6 0x34f61c48d3c9c87 0x34f458b8ce117ed) (w 0x338637f86bb0366 0x26f2722c3890ded 0x370427949bd8dfa 0xe246764e47821e)))) (q (q (q (w 0x1be43618e3499db 0x394669e8bf69c9f 0x216a720c1191c81 0x2172729c1ab035e) (w 0x394e729887d0372 0x395607980ff0ff1 0xa8e14d82a30479 0xdf61c1837d0479)) (q (w 0x101a72bc60b0851 0x121c2c349919322 0x2c5a72cc99b16f2 0x378436b869704e6) (w 0x303a6f0c633096e 0x8272dc57b0b06 0x397600a801f0036 0x109a5a7c1a7169d))) (q (q (w 0x160c6ef4e5f88ae 0x2a844ac4e618af6 0x31e41b182da9543 0x6c7154e638ca2) (w 0x383e00d8e0e9c57 0x37f2732c6450cf5 0x4d43fc4dfd8786 0xecc59641318262)) (q (w 0x15a42b98e06826b 0x19263248676965b 0x1732123c2470cf9 0x7140224e6796ea) (w 0x19ea735c5b11cd3 0x242c2774b6396c6 0x1cdb 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,421967749017640905964235219188644524998660),(2,1491011),(3,1153061708312076351),(4,936861435925414024),(5,720658413684662405),(6,6287759922768338584451925302886404),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(20,556753465871342752221904209435695251767302),(25,515044718053547161499015979150),(29,7674566192526900969608),(37,77078356138407532741238946),(39,12027664488512367419431),(40,122060220211335),(55,9150202127933975830577),(58,7859249834636969386117),(64,386578382675346380550001040468561434411025),(66,20871848040),(78,111225344837124888237309997),(85,549711271537550549223010877575),(87,557139212270719285252192338054),(89,720662262109577349),(103,1932058535269662739),(105,8228180212511533465736),(110,117112082899092),(112,118209647952019),(118,19949194611138482535448580),(120,9445881521099398504670),(125,64381498707634834069553192),(126,7859128219301800099880),(134,1724939137402593318),(141,1992383480595245744132),(152,8264965591174996852832),(154,32039854985043498058162180),(157,950362887616102533),(158,963870386419851397),(177,8560329692229227577479),(181,792301272474824569175759085589),(182,96716463925149483609071637),(184,9445881516150522241214),(189,15680241429891399876688),(192,7933032307332180639879),(194,207264452165664),(201,549711270910478344306795102350),(226,138554573168781),(227,127008023060627),(235,1315075283132653572),(236,1315079681447600132),(243,810742502202318980),(250,10847144912193109417990),(251,1040433780048076967),(252,8560329705974398263431),(256,819750800968704134),(257,1035927981531660455),(258,1035923583082487942),(269,11474383756343523115049),(270,1652879341253935148),(271,1148557008301383839),(273,959381083329708168),(275,1153061705090981983),(276,307041168527758110209454997532),(280,1148557008301703358),(283,14905446626656816316453),(285,9408924975959052632254),(286,102266259734690),(289,61147003104704681136571173945312116802),(291,111225344837124887364870181),(296,1017921279804940452),(301,1135039063399170237),(305,544992736026804256),(306,13208337187765423038502),(308,9961593115210722435078),(310,130870278536229392593764366),(317,633902378359536630985406341254),(325,14610330271413866733609),(326,140202162692255),(332,14295908485),(334,869296994543485073),(337,1085469776657326242),(338,1720444883154198590),(339,1085473625552068770),(344,18777597050402363529304283675741339692),(346,11806353092076256960529),(347,1080969475564830864),(348,1080987069898621072),(354,1139534964968611987),(355,837769598330101906),(364,19647332212727234408218646),(369,9187550532977523703905),(372,105014636109975),(374,1144020420371922998),(376,12987079847173117632585),(384,138003609215111),(386,170982581846078),(394,1878035133500973082),(396,123709488177287),(398,981889732597473426),(399,905311496099233927),(400,140204712665261),(403,15089914069593136472110),(406,11363487112520941248532),(412,9445881522747390566559),(413,1139514621720789020),(417,1139514621251829917),(418,8892267485169968095374),(425,13614192579538177417289),(427,1135012671898681500),(429,9187550532977523703934),(441,869299742987010207),(442,1148524020670759074),(444,1396151622304055327),(446,860288145685758111),(450,1148522920622260386),(461,2292152473992710400025981692018720),(470,1157531217173840008),(472,633902378027517763353822347440),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(482,22972210321121080456060934),(483,1459212463857246212),(484,7859258844035449143429),(493,954875284611965060),(498,1585320400517603345),(500,1396172513696210991),(501,12027736546106405347334),(512,963883583378350214),(513,1035941177416278150),(514,1035945575462789254),(515,1035945575865442438),(521,38387859353261304466300969),(523,99136086609449551411879944),(535,12101681162681919782980),(536,111225344864159681416273961),(538,15053020595190753755202),(540,923326993851793540),(542,11363487112520337170452),(543,932334193106534532),(545,109963310071862),(546,986377388634980484),(547,9298064316948259307644),(548,119860593524899),(550,1639378441399312428),(552,15385070990219155111948),(564,108211847831768195266109472),(566,38387453493361538668937248),(567,871608923411475773052359835680),(569,15237582624165011775561),(570,7674638256168252850309),(571,197370860912702),(605,170434436251703),(615,118210788761747),(616,981897982156251301),(622,981902380739747986),(643,230903750811674),(652,1153060609002537147),(671,138553499222172),(674,3088737),(677,119688342092277903713206338),(687,1035937876733272169),(736,140204444541153),(738,1720444882482896927),(739,138553498271797),(740,3210048754887929675807),(764,77380661380311127124476073),(766,76170591758968490735272132),(780,4464580475937247166496),(781,9445872508950126600368),(782,67102725513416617487417479),(783,123157449801782),(788,1639378441600868396),(789,1639378441399271468),(798,1135039063399170220),(804,111225861386506744799559727),(806,13503521126143398363182),(807,1585329197751476241),(808,13503584176538181550126),(819,1144046262788341966),(820,1080995317645164718),(821,1144046262788145326),(822,1144045712428351662),(825,633893310382754741953678794902),(865,1148548761762881695),(867,139654890217658),(869,1319612968828518444),(881,8744680027829260558468),(883,549711270910478344857154977934),(899,118211795779732),(916,1148555905367113890),(917,1751936540138848260),(918,864795044384989340),(919,1787965337157812228),(920,62870636662092569238446216),(921,1751958533056086060),(922,1823994134176776196),(923,3318039),(924,6641575533350331662388),(925,7748447747163028619411),(926,229253879201812),(927,8560307171481238175876),(928,1544791853705510950),(929,423386197419933718),(930,11843318661460032880688),(931,227061969379366),(932,21763099804354644795244548),(933,3350793),(935,1148544913002610895),(937,3318031),(939,3481873),(940,3514641),(941,1769972931565568044),(943,11806353092076257116189),(944,2629943),(945,118211795820692),(946,6004316231097827095129925926305796),(947,1153060608666992819),(949,3547421),(950,3514655),(951,3547423),(954,3252517),(956,3350823),(959,3449129),(960,3481897),(962,3547433),(963,14352044320389790793794),(964,14499618272979467206722),(965,1783483730447679532),(966,14794766178158820032578),(967,1819512527466643500),(968,1842030525603495980),(969,14942340130748496445506),(970,1153061709319905468),(972,3416373),(974,3547445),(975,188572754493520),(977,138553499181212),(980,3547447),(981,229254483370010),(982,13208337187766832390185),(983,13577312603838974795817),(989,3547457),(990,3187015),(992,3252551),(993,14462706763836066160646),(994,756685010740740136),(995,252563344724350999821138575364),(998,3449161),(999,3481929),(1000,3514697),(1001,139104932995273),(1002,900800198816596040),(1003,954843394345042004),(1004,14610298737421724516418),(1005,864771401797632064),(1006,1134987379439861884),(1007,1143994578694602878),(1008,1080944183911415920),(1009,963850593599782998),(1011,1139538264241578148),(1013,2810153),(1014,3449175),(1015,77380144857966262831538351),(1016,100067437764742),(1018,819735405523927094),(1019,1035908187637710950),(1020,1008886589873487968),(1025,3579028674007997480992),(1026,810728206269186100),(1028,633902075796053850299794063534),(1030,15532653963203970785353),(1031,3481959),(1032,72845344589573134576918664),(1036,37480722203628425615786028),(1039,3006791),(1040,657604719426961424),(1046,3481969),(1047,100067639189659),(1050,26296534901074886576562205),(1052,3449209),(1053,1139516821281816738),(1057,1134992872366907445),(1058,1117012568181407864),(1060,3416445),(1061,132506252288133),(1062,2576145827361938038853907807453232),(1063,1116993323036344440),(1071,1396163717603188767),(1074,116560446799925),(1076,122060489285782),(1077,210560637919254),(1081,131953542955062),(1087,3579091724402780667936),(1093,129757943062724),(1094,10920940892388331790341),(1100,138550612820022),(1105,130857387614409),(1111,1860043827621445670),(1112,711649014467035166),(1117,1085491218744918212),(1122,1153054010859307153),(1124,1148557009375518910),(1126,76170591758968490734878853),(1128,99515802632276),(1130,9445881514501254660255),(1131,8560239617486827618436),(1132,959359089606967336),(1133,1148557009375109277),(1135,1035946125218201747),(1137,72543888064555955904127017),(1139,1585320400517308433),(1141,4685968444011913281567),(1143,623994625845537117522585813128),(1144,93700532715274969096372279),(1145,1148557009174143198),(1147,1396172513025007638),(1149,116561655931045),(1151,1585381974309847072),(1157,8486403092793753395252),(1164,1720444882952609847),(1172,633902378470167539338148495518),(1179,1139534963693428900),(1185,8892375602350102446216),(1186,8855473082259450224692),(1193,59847953106111429574983815),(1198,1396149423549374502),(1199,1144014365272825887),(1206,140203907670214),(1211,67),(1212,810733703222796349),(1214,7379517371482253041727),(1215,11806208975238309609501),(1216,824257697989820468),(1218,115461677079162465094197310),(1219,14295834771),(1220,7047444454062500708488),(1221,9445881516149314142367),(1222,1720444884026400823),(1223,99136086640987943144554504),(1224,77380661420840224095264902),(1225,31435650338658765123092488),(1227,1116972980930379896),(1229,1153061709319749822),(1231,555401969594952438438998576675246869856304),(1237,1139543210366369956),(1246,9408979020803647021252),(1253,1157564208629153856),(1260,636378258548810373966470758430),(1266,98967322140813),(1272,140203907670182),(1274,99135754523020228232028167),(1276,1860056471401144375),(1278,108202919607636518030991401),(1285,11806208974138932199455),(1286,11806208974138932191261),(1287,1540287703718486089),(1288,1139547059461750812),(1289,76473708635018550927925301),(1290,9297807599670038765609),(1291,4685896380919645986838),(1292,6383316631413488566420),(1293,1148536116574019782),(1294,3383639),(1295,31133308234815862091358230),(1296,3383607),(1297,1720444883153903647),(1298,131401304367238),(1299,1720444884228038718),(1300,1153061708313116883),(1301,8302039248048467902494),(1302,1396163717401862175),(1303,140202162667679),(1304,3383679),(1305,56826191963905616159858828),(1306,954846142989500446),(1307,122060220784775),(1308,572008835561537558),(1309,69824827285535),(1310,1013428127551529110),(1311,959382182841196677),(1312,8053588008),(1313,1067452076055724084),(1314,1067469668241768532),(1315,1157564209166024768),(1316,1157562001754161216),(1317,4295393320),(1318,12987016787982039621649),(1319,139652204838965),(1320,139654889193525),(1321,76171182117836391251017861),(1322,572017632325910560),(1323,1724931989905735712),(1324,12147687464),(1325,87970863448087),(1326,140204713124072),(1327,54407196473381263413510174),(1328,9445881521098123124895),(1329,1157494381789249600),(1330,3416405),(1331,1139543212446990532),(1332,4685981958661636341798),(1333,1062973770363863209),(1334,936835043887792261),(1335,436900846740488224),(1336,8560329705974398525606),(1337,3514721),(1338,2892097),(1339,1445708813008764960),(1340,4685981958111276752969),(1341,123709488251039),(1342,8053489704),(1343,1153061709319864508),(1344,999917328266346631),(1345,1148536115969646727),(1346,1720444882952658999),(1347,38387564200831634563891248),(1348,176475777458214),(1349,11806208974137992675345),(1350,7010478906672380297358),(1351,81919253839900),(1352,8191070527389791600782),(1353,163281637924902),(1354,756686656652083240),(1355,1720444884228038750),(1356,3023207),(1357,1400655222401269792),(1358,1143996227424780340),(1359,262470492037476332793191841836),(1360,9297839136966555172918),(1361,7933005284632488460420),(1362,1441256888481480736),(1363,716158662482231432),(1364,116560313163828),(1365,29319919473864323361013792),(1366,3624304680),(1367,75264155684704446714396840),(1368,1445725306757038142),(1369,118210789007510),(1370,88521222914078),(1371,21542936680),(1372,15975389310328519335968),(1373,1013428126947205270),(1374,3383655),(1375,9335137999664684212432),(1376,1153061707440586911),(1377,38387564200831634563792928),(1378,436900846740176918),(1379,4685909891720205828118),(1380,16710549556),(1381,118207634505758),(1382,83021986971678),(1383,37781330187413863065190431),(1384,1044959371518451845),(1385,1044947826982289544),(1386,139654687866932),(1387,117112082866324),(1388,13614165527149926465544),(1389,905311496099233937),(1390,1148541614467629206),(1391,116561117970485),(1392,117112082432133),(1393,77380661380308926490812592),(1394,1044959372391325892),(1395,136903425425460),(1396,136903425425462),(1397,117661971955765),(1398,1396185707835744294),(1399,38387564200847579160322110),(1400,4685765761687045324832),(1401,10957658747848140128288),(1402,9371954918370892693659),(1403,5152286701149998147341654684778638),(1404,1044959372659728548),(1405,38386973733881740769148957),(1406,136904701427878),(1407,176480139853886),(1408,8191322758109539254407),(1409,959367336615452819),(1410,11806488217657465503775),(1411,31435650401713008532815880),(1412,31435650338658765257310216),(1413,1153061709319880926),(1414,1445725303736819750),(1415,3137847),(1416,210560637919270),(1417,572008833883758630),(1418,9298240004618700030148),(1419,1139514621721690274),(1420,1013428127752904902),(1421,1540300898059345990),(1422,1139538264241840324),(1423,1144032512986611838),(1424,194072325898302),(1425,5152281742740121736583994464714894),(1426,235851754487888),(1427,210562987049040),(1428,572010484359159839),(1429,3514711),(1430,8302039248048468779060),(1431,16710803510),(1432,572008834085085222),(1433,1139534965237235890),(1434,127558515990565),(1435,572010482681298975),(1436,188570405363750),(1437,3579091724402914983968),(1438,4685896368825488039958),(1439,1585329197751541792),(1440,572010484829044768),(1441,3210048754887929675798),(1442,1148548761561579679),(1443,2695465),(1444,257515709381291302889053274120),(1445,9445881521098324426911),(1446,279803768023161519357078847496),(1447,12987016787982039916561),(1448,193528073035808),(1449,1540287703248609302),(1450,186926976639044),(1451,207262103035942),(1452,180876172984352),(1453,99136086640987943144570948),(1454,1148555359906676799),(1455,93701159985642116536000550),(1456,851279847053607069),(1457,13023910283276955811888),(1458,13023910282177444184112),(1459,34156139369260888378179616),(1460,1157565308677881968),(1461,1157562001888608368),(1462,77078245219249011094184093),(1463,6973441252752705765408),(1464,138550545711189),(1465,391851654179504150),(1466,1144046262788087982),(1467,11437373174605322436639),(1468,1153061709319880894),(1469,1396220891536605206),(1470,7748194939218750706909761958846508),(1471,1540340482491293783),(1472,122060220833942),(1473,1044959372659425413),(1474,34156213174255431560069158),(1475,188029844250711),(1476,9408965508355497320607),(1477,118211594076255),(1478,138550679355445),(1479,138551350526005),(1480,172884213875445638383925584918761343156265),(1481,9371909852130196578344),(1482,63475173286816934754680979),(1483,138546787041332),(1484,15200626083974682902576),(1485,127006747730084),(1486,176478126473248),(1487,38387453524891684802379814),(1488,138552693194805),(1489,7674566190327676371077),(1490,911158025127196106314228301833),(1491,9187528003976283455560),(1492,1144051210187161672),(1493,11474343214599618478088),(1494,9445818456959444705440),(1495,9445746393866908729503),(1496,9445818456958974943392),(1497,1049455825259896980),(1498,1040455769877504071),(1499,9372081014208897974367),(1500,122060220711071),(1501,11806425149670160670752),(1502,572004985794191382),(1503,1044962122311188591),(1504,1035937873579024425),(1505,138552693194873),(1506,16913170553),(1507,1153060609606951100),(1508,14647012052442963582982),(1509,2576123542324171682469133957726216),(1510,8855473099851636269140),(1511,1044962122310688903),(1512,7010483411371250794591),(1513,117112082825397),(1514,118211795779765),(1515,99135754491495030840434705),(1516,31133049917342388060471318),(1517,132506990731460),(1518,8560329696077853819015),(1519,111225861386506744800010288),(1520,1148555358832672879),(1521,1080943079768596521),(1522,71939277553794800009076881),(1523,9298239956233342033961),(1524,130857454854342),(1525,959382179284066437),(1526,8855301925678172479529),(1527,77380661380303427791585442),(1528,1950163646374346784),(1529,1080973869852729385),(1530,9297978755151536250903),(1531,77380661294708645384437919),(1532,1657386792460812336),(1533,1396163716931960851),(1534,968373436358566035),(1535,572010485097414688),(1536,1585336894333083680),(1537,77077802650529023699435670),(1538,77078171589914098054824056),(1539,62871780364728738858016908),(1540,14093884489946423025695),(1541,7674777890300112208007),(1542,9150589481488032718968),(1543,981897982156210240),(1544,1396146123806261255),(1545,1144034165945630846),(1546,1585329197751574560),(1547,999917328266420359),(1548,9187518998432269648040),(1549,4685896368825487982624),(1550,968387732626989206),(1551,1148557009039663292),(1552,1148557009375576286),(1553,9445881522747390484639),(1554,1148557009375445182),(1555,1612345848115683335),(1556,9298163434072474353694),(1557,1697913688528707625),(1558,210015244607582),(1559,1720444882952659003),(1560,1157494381789184064),(1561,1720497661725778023),(1562,108312969494662),(1563,5172638446277990141194655717916862),(1564,8781695141208057831625),(1565,1040449725718405270),(1566,9445818463007429746864),(1567,4464580475937112850464),(1568,118207567093831),(1569,1720444883154100286),(1570,76170591758968490734878868),(1571,9445881522748665897167),(1572,9445881522748665594029),(1573,77078356138423475055640735),(1574,72845418376549429549342860),(1575,959345893788844048),(1576,65894390187793823386845316),(1577,15053047628335000698926),(1578,14905446628855839596585),(1579,8892375605650314944687),(1580,1148557009375109293),(1581,981902380337037398),(1582,257520848090832965900827885576),(1583,11843278096073809510408),(1584,257511175503540295367743766536),(1585,1589840493758914615),(1586,77078356138423475190014114),(1587,1724914395572043808),(1588,1589840494832894014),(1589,38387453479834795660148768),(1590,1139547058992291960),(1591,227053312335894),(1592,235851754373152),(1593,8781690634858913194150),(1594,13245230641827243393032),(1595,9150670547930928717944),(1596,13503584176538181550119),(1597,11806488200064943972400),(1598,633901773896662832675353378978),(1599,1747425245675167748),(1600,9408961006405741690977),(1601,2941239),(1602,122408425186410819356295234),(1603,8228216247351033626654),(1604,8228216240753963761694),(1605,4685981958109129007145),(1606,136905372795105),(1607,1148557009912430780),(1608,9408965499558397796542),(1609,8855446076609772716231),(1610,1396163717401862163),(1611,70126220933327874010955926),(1612,1040449725516660871),(1613,1080983771162443888),(1614,176475777458198),(1615,279807093712985205292776423456),(1616,1040453574143320214),(1617,8560226109437932347527),(1618,1860056469454905366),(1619,70126220951332925597876358),(1620,1044949476249747589),(1621,1144031963700273247),(1622,255035295425001063863829135382),(1623,255035295166715117785609134102),(1624,959382182505652371),(1625,1035941177416278159),(1626,227057674862654),(1627,1080995317645164735),(1628,77380661434356521609445582),(1629,1148557009912176828),(1630,8523395679379461947524),(1631,633902378359572659780545953951),(1632,9335119953376042066052),(1633,140204444623080),(1634,62870046285214667521507464),(1635,7859200287893102149796),(1636,1144046262788169902),(1637,1396151622303997974),(1638,140202431144134),(1639,9408961004756541432034),(1640,1076488417469587590),(1641,12986944728737324990481),(1642,1585320401457127453),(1643,9445746397715132653728),(1644,9445746389468392456351),(1645,569517405582639575214889025684),(1646,122060220809399),(1647,1697910392141512736),(1648,631425892895669297297103249558),(1649,1148557009173881022),(1650,1860043277261791305),(1651,7785431311700773118084),(1652,1035950523265114246),(1653,69521167673658758919274630),(1654,9408965504507206557855),(1655,14093884491596093440062),(1656,75264192600716641195188359),(1657,202866405539872),(1658,34156213156237183216386080),(1659,981897982155816976),(1660,62870636653085369849487496),(1661,13614192579538177277990),(1662,98967321780264),(1663,1148539963320819823),(1664,1085495068713197741),(1665,8855193826645483528232),(1666,12986944724889504325663),(1667,129757943226532),(1668,1062977070912151753),(1669,136905037242564),(1670,118211795796118),(1671,9445818464107209556049),(1672,12618036868861838041110),(1673,13577880095875534782568),(1674,136905171460193),(1675,1585320400047570961),(1676,137454457340082),(1677,1153061706366836926),(1678,77380661420845722727334094),(1679,586853704657659565798866616452),(1680,1148557009375060127),(1681,1139543212446990500),(1682,11806425149670295044137),(1683,111225344855152482161532969),(1684,9408663734191356371094),(1685,4685909891719199383574),(1686,17181909193),(1687,981901280825409620),(1688,1085485721992159433),(1689,36573843258872980180303901),(1690,136904700715105),(1691,122060489285767),(1692,12987079838376353341469),(1693,9445881516150320652447),(1694,77380661294709194334920854),(1695,36573843402994765661601821),(1696,631422264494694302494345109649),(1697,1148557009912447198),(1698,8707908162161353261224),(1699,71335183664430754255143077),(1700,7231934393004308873268),(1701,1148557009174118590),(1702,77380661434355418943291554),(1703,711647912471830561),(1704,206716307120201),(1705,9408884439714182586569),(1706,1148545463832142025),(1707,9445746397715132317841),(1708,118211594543254),(1709,905310946343420049),(1710,140204444623049),(1711,2398355985748178763798),(1712,111225344864159680946511889),(1713,1049463522042986644),(1714,9408979025751650582687),(1715,1148557009912316094),(1716,140754200355017),(1717,1585320401457127455),(1718,11806208975237504303121),(1719,17181909233),(1720,1013429776953188487),(1721,140204444549345),(1722,140754200436967),(1723,17181909223),(1724,1080990362527146057),(1725,1013429776952729733),(1726,122060220809351),(1727,1044962120431878255),(1728,11806353092075787255839),(1729,1396185707835744278),(1730,1062977070576607433),(1731,314467903397401868480129982505),(1732,3800421130838347161622),(1733,14093884482798926438455),(1734,215421516141055859897210675204),(1735,716158662347915399),(1736,1153061709319471277),(1737,1008928926440472734),(1738,131957436235919),(1739,1540300898059345942),(1740,170980367065110),(1741,423386197889835039),(1742,572010483352567839),(1743,4685765761687045406742),(1744,119688342123810798424244268),(1745,1585336894332600351),(1746,202868419051582),(1747,963883583378350231),(1748,1585329197751713865),(1749,1076477972109123718),(1750,8560307176430450016392),(1751,1148554810352263394),(1752,11806208975238779363357),(1753,8892375589155626950792),(1754,8892344050210917433480),(1755,1148557009979580604),(1756,139104932921569),(1757,188026622558295),(1758,1040455223410417811),(1759,1400679964231917606),(1760,1044945627622998087),(1761,11437553330685045162015),(1762,1139538264241643693),(1763,77078245444448234050519202),(1764,118211795820725),(1765,6004316232610902849048475720794116),(1766,139104932995304),(1767,9445818463007428714545),(1768,9482747966750479745108),(1769,1144037465621381278),(1770,9298059812248247607377),(1771,42041724001879494541936253008205717640),(1772,8892402627796626940069),(1773,111225344864159682557190192),(1774,14093884489946423287870),(1775,1008926177124515936),(1776,5192923331761462132455273691259042),(1777,262470492037476332790507159556),(1778,1000352269719158943043713048608),(1779,28253823080),(1780,24764162152),(1781,1860047126223708198),(1782,13909340484717529980969),(1783,4464607518978239553577),(1784,116010960257179),(1785,999917325514866823),(1786,122060220833975),(1787,119687567288493311217205314),(1788,61151911480016112704235382378603331625),(1789,2398346975798534316054),(1790,2150158272886700121074969509773318),(1791,589329282504743889796995547270),(1792,9297875168512487489660),(1793,123151745204276),(1794,1860056472676524126),(1795,981897982156111924),(1796,963883583378350217),(1797,99516271738908),(1798,122105418783589787358388268),(1799,981897982156128310),(1800,2150187984958800258232302042628102),(1801,544992733677674534),(1802,1135026966690889852),(1803,9298172442926567202940),(1804,31434358953969869062979592),(1805,1396172513494884393),(1806,1441256888481579040),(1807,1035947774888738918),(1808,188029843726358),(1809,716158662347989127),(1810,186930197864468),(1811,1540287703248461831),(1812,89464348038150891925479432),(1813,981897982156013608),(1814,99135754595085519656919108),(1815,1585320400517603357),(1816,5192928284428645720622413093552287),(1817,1044949476249747601),(1818,9408699767386824523935),(1819,5192928284427612482255913385091230),(1820,1540282755446136851),(1821,188029843783767),(1822,59243416400319521383055493),(1823,77078356138432821441503394),(1824,1540278906215915527),(1825,594283460661206683532781674646),(1826,9445881514501053210783),(1827,103371717771632283044872279),(1828,60150036978055297937506438),(1829,11437553339481809412137),(1830,13909417045358889328681),(1831,77078245444448233312239775),(1832,633902377326244210292368334998),(1833,88512699531280),(1834,1008892638194090080),(1835,905332389907341448),(1836,633902378470176560832933511326),(1837,9408843892471847182400),(1838,981897982155915292),(1839,71637415024765417651994760),(1840,9408848406517640323168),(1841,906265805156997957200971833399),(1842,111225344837137533896097839),(1843,628946084066479763372562038950),(1844,623994324093648022934819766405),(1845,623994323909180582197724250245),(1846,103371643980143588660666420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601304,get4 s2601304 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601304 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9a5f0c54717c1 0x4944cb4e6f83b6 0x9d40c84e71823e 0x12f44224e7384ee) (w 0x1ca45b64e758962 0x69c68b4b6d847a 0x154c0cf8ac49a2f 0x15cc4224e77822e)) (q (w 0x2be0af80ae9cf3 0x211273dc65d0d25 0x15d411d4e7d8af6 0x18b430285aa8477) (w 0x3a065a989e89cff 0x2ef2741c2710321 0x117431e4bbd822e 0x3a1e2d685ab1d0b))) (q (q (w 0x1732744c7bb1065 0x7c42dd4e8b8c7e 0x1ab44ef4e8d8c8a 0x3a4608f88049d1f) (w 0x2492749ce890739 0x18721a5c8850696 0x1aec6b2461d80b6 0x3a56143839c9acb)) (q (w 0x2c5274bc6650df1 0x1aa453e4e9987b6 0x197c4794e9b840e 0x18bc1e585b09d3b) (w 0x159c2b888449d3f 0x39fe2d08e7e9d43 0xa8a73ec5831cf9 0x14b470342a38702)))) (q (q (q (w 0xa1c3244ea38a3a 0x38060928e008c93 0x10a42168479080d 0x6446ca86f89d4b) (w 0x3aa60ab89969d4f 0x3a6a406c80d10a5 0x47c3ef4e9b8d62 0x154c6b54eab824a)) (q (w 0x3abe0f482de9d5b 0x154c6828ce50ff5 0x366e1b28d9a9d63 0x3ace250879f141d) (w 0x211275ac55114f1 0xe0c1754eb7895e 0x3aee0868a969d73 0x347275eca3b117d))) (q (q (w 0xf746bf4ebf88fa 0x3b06253867a9aff 0xe72761cd9910bd 0x322762c1a7052e) (w 0x29dc7624ec7814a 0x2112762c4a7034e 0x2112764c51d0a5a 0x26bc2968cd90a3a)) (q (w 0x7cc1f38b729d97 0x3b3620085d287cf 0x2de2706c35f1c19 0x3b2a767c6610712) (w 0x33ba765c9dd0366 0x4943ed4ed186d6 0x2dd468a4ed3823e 0x3b5e17d894e9dab))))) (q (q (q (q (w 0xf9a33cc82d0cf1 0xf8c5b94ed98232 0x15c2004edb83da 0x121c2458b229dbb) (w 0x2bdc57e4edf8cc6 0x19ac13c827d04fe 0x3b8e2518bd69dc3 0x266a772c32106e9)) (q (w 0x3b9e35d86f3090e 0x24cc4988eb51271 0xc2c18389249dd3 0x3b82776c6b11dd7) (w 0x36ac6534ee19dbe 0x317403388669b57 0x37f61d98dfc98bb 0xe2458b8d9117ed))) (q (q (w 0x19542e84d919336 0x29fc31a83749ddf 0x2a411e4ef19192 0x3bd628488449de7) (w 0x1d0a5b2cb6505e1 0x24ea77bc11903da 0x1aa417f8ef98d62 0x9bc2e84efb9dda)) (q (w 0x16a466085ac9dfb 0xf440f285ac9983 0x3c0602c85ce9dff 0x16a40f2845b07b5) (w 0x168431685ab1e07 0x10242ea85e713fe 0x3c1e31f868e9e0b 0xf2c26884ab0d2d)))) (q (q (q (w 0x16ac2d486bd054e 0x3c2e28c82a69e13 0x17540e481cf1a45 0x3c3e5f9890c9e1b) (w 0x3c4644185e51135 0x2f1c28c86991e11 0x17945014f098c5a 0x19846714f139242)) (q (w 0x3962671cee51076 0x266e772899b0a12 0x396649c85e51205 0x279a73fc1dd1cfd) (w 0x2e6a78ac9150bca 0x2a5a5cdc3d103be 0x3b2c75e4f1790b2 0x3c6676588be9d7b))) (q (q (w 0x2060ba80830101 0x3c22041c63714fd 0x36fc16f4f098c06 0x186e260861a9b7f) (w 0x3c362f28f0d11e9 0x7c00a801b0fa9 0x3c7678489b29e37 0x27a2339c5730ce5)) (q (w 0x303a782c5e11e0a 0x2f1c34786bd0caa 0x16a4129824b08b6 0x18b42d085ab1a8a) (w 0x17942ef896f12d2 0x3bba78fc5d5040e 0xf2c58e4eef87de 0x195c255868c963b)))))) (q (q (q (q (q (w 0x146435e823d181e 0x3c8631688d3178e 0x1a34347841b1df9 0xf2c7908b170cae) (w 0x25a42d08dc50b52 0x234c2f485df12c2 0x25c277ec62d0baa 0x3bb477d8f218d52)) (q (w 0x3bee1c0823c9ddb 0x3c8e31a824d0d1d 0x30e2398c2a10e61 0x9bc3474c398caa) (w 0x3c9e2558e069e4b 0x1bd2792c2791e49 0x35341c286591dea 0x23e453f86350c66))) (q (q (w 0x79a77ac6fd0d76 0x1c346b74f29801e 0x35fa796cef91e57 0xe0471a4d7f83d2) (w 0x3cbe1f08d869c6b 0x2bb431f81e90ba1 0x28c458d86e107ba 0x17b46834f31943a)) (q (w 0x3cce25680c29a0f 0x3c6a79ac66916f1 0x38aa79bc57b0b06 0x1fac1064f398af6) (w 0x386c5878cee841b 0x2c3e7708d148fd7 0x16b2677c7611c35 0x253a79dc039006e)))) (q (q (q (w 0x3cf631f86411a2a 0x3cfe3588d2d1255 0xd741b28b4b1151 0xd9c0f78b9e9e83) (w 0x251449989230bb6 0x6bc5874f4385f6 0x3b14454810f10c6 0x2b241b38a3b1a56)) (q (w 0x3bb41c784eb05f6 0x24fc49885511272 0x154449c8eed1e86 0x1bec49f870f1262) (w 0x3cb435889031e7e 0x3cd67738f34961f 0x350a79fc31706a9 0x3afe2ba8ac11d7e))) (q (q (w 0x33020fdc1fb1d71 0x3d0e0078eb987b6 0x185c5fc835313c5 0x11cc3238b9886a7) (w 0x1bec6bb49e38926 0x3ace75989329733 0x248c4138abd13f9 0x22a431f83870862)) (q (w 0x151c2a98d431ace 0x1024499890b1d66 0x2e64250893f0bce 0x22a2759c93f1dda) (w 0x7bc5a181171d7e 0x24cc4858ac91e82 0x24fc37d86bb0812 0x24e47598d771262))))) (q (q (q (q (w 0x24fc37d89031dda 0x2d0e7968b0f0d62 0x18fc42683671591 0x154477682931a2a) (w 0x24e42f3858b1dd2 0x3afe3878d769d67 0x1ac44818eb31262 0x3d063c2888c9dd3)) (q (w 0x1c3c2cf852d1659 0x2a642184f458366 0x3d14491848f13fa 0x29e42b188a905f6) (w 0x3ba44a289331216 0x179c5a18eb31262 0x102435889391206 0x29e67968eed161e))) (q (q (w 0x2e22158c6430561 0x2a661c381271c86 0x27740cc85311139 0x2d0e53c8ef8961f) (w 0x31b2721ca77073d 0x2b440a64eb38b06 0x16ba568c07707a2 0x25412a809307b6)) (q (w 0x37c28b84dc812b 0x1376035899681bf 0x2b4054827f1d99 0x145e3018e9e8153) (w 0x311a74fc5f71ddd 0x17943d74c478dfe 0x186e389861a8f5f 0x2f7a61cc5f71871)))) (q (q (q (w 0x177c7144bdf8bae 0x1d264bb87489c53 0x3522076c97701d9 0xed43e34d498d92) (w 0xf161da83c48f8f 0x2ba5b6cb6116d9 0xed470840af802e 0x384615d8e36876b)) (q (w 0x3b7a055c0170155 0x185c1584e378cbe 0x2a613b80a88563 0x375a132c1f104c9) (w 0x3bf478f42778552 0x33862ba8ce09baf 0x267a5becc2d16f9 0x51472343b38766))) (q (q (w 0x11e02383c4933f 0x9da055c4410155 0x2fe41d942778966 0xf161838a788767) (w 0x2b2253cc77f041d 0xe0463e4e478592 0x3b7e2ba8d909d9b 0x34b22e4c3650b91)) (q (w 0x6cc66c4ee98e1e 0x2e7e3208b9e9ddf 0x378a5c2c6211709 0x279a6f1c49b00ca) (w 0xf1277ec5e70bc2 0x3b842e64f1f861a 0x360c576810f03d2 0x3b862d086d9071e))))))) (q (q (q (q (q (q (w 0x39e277ccf1f1df1 0xa8c37b4e798ad2 0x369a151c65915c6 0xbbc77c4ae38906) (w 0x3cb678f89571b4f 0x19327a2c0710855 0x28401d481f903e 0x130c07a8105132e)) (q (w 0x4160d9807b1ab6 0x27a474f85391089 0x149458981e903de 0x3be4181891d06ce) (w 0x3c7c50385511e5a 0x318c69c4f479dda 0x3bb42a88f47113a 0x318e7968f1f140e))) (q (q (w 0x318c4ee87131d79 0x3cb478f8409140e 0x14e471b884498c7 0xf7444e85d10a4a) (w 0x27a42778d390be2 0x7a40f787ed14e6 0x2a14589885310ae 0x3b140878877035e)) (q (w 0xd9c4ee85511a56 0x318c4ff8a3b117e 0xb5477c8303123a 0x3cb45038eed071e) (w 0x14b400f4d2b9e3e 0xfbc1fb8997015e 0x16842f885d115a2 0x1b740f489e90c7e)))) (q (q (q (w 0x288451882db144e 0x21dc0d0839d0f62 0x27fc1498367020a 0x22740d98303123a) (w 0x17c44f441058a62 0x2cac42c899f144e 0xb741e887a70f52 0x34ac082810f1ce2)) (q (w 0x318c4ff8a3b117e 0x3bb479683671df2 0x341a082cf1f140e 0x18b42f685a11e06) (w 0x2b4664185bc933f 0x1784631c1ef05b6 0x267c48e89e907c2 0x3be426f89ff0606))) (q (q (w 0x281c7768f2d06ce 0x320e78f8105135e 0x1cd410a8313046d 0xf0c6fe840b0f56) (w 0x1fb41cb84ef09c2 0x7ac3dd878514ca 0x44c42c885110a6 0x28e477b8a851626)) (q (w 0x3cb41b3899513e6 0x179c776829313c6 0x281c08289af1906 0x1cf43d042379e3e) (w 0x10446f184148787 0x1cf43e5440b8bce 0x4642768dfd0816 0xc4c0aa47ab8226))))) (q (q (q (q (w 0x1e34067876902d2 0xf046fe839d072e 0x1e9c51083c30f62 0x156c3d582dd1db6) (w 0x179c14989e3046e 0x28ec1b3899513e6 0x26bc7968eed1906 0x33e78f8a07020a)) (q (w 0x3c7c0678e9b1239 0x3bd471f8d4c819f 0x41662c86fd11f2 0x378462c8e7d197d) (w 0x23e437e85d502ab 0x39dc77642378d76 0x3be4067810512ae 0x3b0c77643139e3e))) (q (q (w 0x26bc11b88bf022e 0x3be4067810512ae 0x299471243c39e3e 0x7bc5bb87a1137a) (w 0xf0c2a380f113d2 0x1aec7768237117e 0x33c08289570dfa 0x8de78f89af1df2)) (q (w 0x1aec47c860302a9 0xf0e45f81558dfa 0x3be406789ff0626 0x3c62189cf1f135e) (w 0x217c1e14769822e 0x1da427887f30f52 0x255c37e8eed0626 0x3be406789ff020a)))) (q (q (q (w 0xf0a189cf1f135e 0x3be40828957022e 0xf0e78f80cf135e 0x22fc31f8e350ded) (w 0x316447c85531b7e 0x27a477c810512ae 0x1aec37e854701e2 0x26ba3c6cf1f019e)) (q (w 0xefc45d415582aa 0x1e841ee8a6509c2 0x55445f8b770b92 0x7bc1e1878d13ba) (w 0xc4c2a380f113d2 0x1aec77689af046e 0x27fc08289570dfa 0x55678f8ef9019e))) (q (q (w 0x1aec7678ecd1191 0x1d0450742378dfa 0x8dc4f483e103de 0x255c47c84df1e0a) (w 0x3c7c77c80cf020a 0x287c4cf89e88627 0x137c18988bf022e 0x3be4067810512ae)) (q (w 0x22fa189c4091e3e 0xf840f785c91c62 0xc4c2a380f113d2 0x1aec77688f902aa) (w 0x27fc08289570dfa 0x296478f8ef9019e 0x197c5f241559df2 0x1bfc3b443138b06)))))) (q (q (q (q (q (w 0xe240c943c393ba 0xaf40b083228327 0x2c5c11e87418702 0x2c7473e884519da) (w 0x27a42d08d531b8a 0x1aec47c85d50bb6 0xb5c02382128ed3 0x1e14532839d09c2)) (q (w 0x164c40387fd0f76 0x112c44e81a514de 0x44c1498e7d1d66 0x45c45f87691dda) (w 0x3c7c77c80cf02aa 0x8f43a08844808f 0x354c6e28b1d162e 0x23e42f885a119da))) (q (q (w 0x9c00147418d76 0x84c107835f0666 0x1e141ce839f07d2 0x164c40387bb0f52) (w 0x8a23c6c1ef034a 0xfa4107835f048a 0x1ea43c2839d073e 0x7bc2c988070f76)) (q (w 0x12b46628a908f57 0x1ec0d58c6d014a 0x22743d581a710ee 0x11c3a089e90f1a) (w 0x26544f986c90ed2 0x24741498ef90592 0x45c45f8113021e 0x33c4d78f2d0786)))) (q (q (q (w 0x11e77681551e3e 0xeca3c6c35d0569 0x299441384e10052 0x202c55e87a90f0a) (w 0x27a40f785bd1026 0x153c2a487690e82 0xf0c023854709da 0x3cb408b8119117e)) (q (w 0x26bc0678ef9132a 0x3bb478f891d0526 0x1d044f4404782aa 0x22743a18eb303de) (w 0x33c77c8ac5034a 0x22fa1e1cf1f1dda 0x1fcc3dd83c31b02 0x5541498f1f09e2))) (q (q (w 0x176c10743c39dda 0x1a40d38c148e87 0xecc013874b026a 0x29cc2708213041e) (w 0x1e9c5328781105a 0xb7c1f387a10f4a 0x1da43a089e903de 0x154c2a78549117e)) (q (w 0x3be44f983c30a8e 0x247414989af019e 0x11c0aa8eed1e3e 0x332c45f40699e5a) (w 0x1fcc3d48ecb026b 0x3cb40238eed09e2 0x33c03489dd0dfe 0x1bfc76543c39e3e))))) (q (q (q (q (w 0x3c7c067806913ba 0x7ac3ad87c287cf 0xca419981ed03de 0x28741ca8b7709e6) (w 0x1fa43f287bb0f52 0x52c2cf474b86ca 0x21141df84a9084a 0xf7428e852d09c2)) (q (w 0xb743d38b2b09e6 0xd942b08b0f0e96 0xf0c2a383e7117e 0x277437f8531113a) (w 0xa4c0238f2d00d2 0x33c77689f3123a 0x11e78f89af02aa 0x11e02383031df1))) (q (q (w 0xd8c1ef821d0ca1 0x376c693824906be 0xe7c1ce8a0f09de 0x20043dd8a1d105a) (w 0x179c2cb88070ff6 0x2a42034c4a10526 0x55c04880bb1cfa 0x1ac03989971466)) (q (w 0x21dc1a88101029a 0x6540d281a7113a 0x37f45ac840a8123 0x1a4276854f0a92) (w 0x26544f984a10122 0x44c0878eed0db2 0x2ee08b88bf0232 0x22fc05d8ce113b9)))) (q (q (q (w 0x43c6d38957022e 0x33c77c8f1f11f2 0x13c210ec04702aa 0x1e421e1c4a10f3e) (w 0xecc124835f06c6 0x20b41cf839d09c2 0x1ff440087bb14ca 0xece2cc8b67100e)) (q (w 0x61c061847d0df1 0x224636817f014a 0x39c41a8810100e6 0x69c048889d10ee) (w 0x22fc1d98195034a 0x151c2a9854f0a92 0x3be44f984a10786 0x11c2f380cf0d76))) (q (q (w 0x8740aa8eed0526 0x2467968f1f123a 0x1fcc3d48edf0269 0x87477688f909e2) (w 0x277437f8f2d123a 0x3c7c77c80cf0122 0x1bfc47c8ede826b 0xf840f785c882ab)) (q (w 0x14b44228e9d13d2 0x151c0aa88bf0a3a 0x3cb404889dd026a 0x3be47768f1f123a) (w 0x11e74d8047019e 0x3b22048c15b0319 0x6fc46280c90912 0xa04148887700f6)))))))) (q (q (q (q (q (q (q (w 0x335a067c4c10e26 0x1bfc4d78ec90ae2 0x51c169413593ba 0x1e943c0820f03a2) (w 0x27a40f785db16ee 0x27fc7088ec91d3a 0x22fc35d8bc70b3a 0x25c40df88770522)) (q (w 0x1bfc17789570382 0x7060f78afa82b7 0x201c5b387851b95 0x7f457e421d8eee) (w 0x7bc5a643b387ee 0x5b60b6839c87cf 0x7a458d82810419 0x38dc74f83eb0d22))) (q (q (w 0x205442287bd08ce 0x16cc2d085eb163a 0x180c204862d0cde 0x2c44370420d98ee) (w 0x27a40f78d870b6a 0x28e408c810f041a 0x22fc0d5855106ce 0x3bb41c789571476)) (q (w 0x7a4589420d8a4a 0x168458e88451d3e 0x180c77683670aa2 0x2a4c10844e18a4a) (w 0x83427089e903de 0x59c076802d004a 0x28e408c82c9008e 0xbbc4ab855106ce)))) (q (q (q (w 0x31540b6402d9dda 0x201c59d87bb0652 0x3ac69c81a50e6a 0x14e41ed420d8aa2) (w 0x27a42f685a10b52 0x18b401689af1e5e 0x3b4011889d09be 0x27cc4ca80cd041a)) (q (w 0x28e402381190592 0xbbc2a8895706ce 0x17c754402d9dda 0x9c41378af70312) (w 0x30c064808f0566 0x14e442280a5095a 0x2232270c1ab00f6 0x12842f38419168e))) (q (q (w 0x149443b84e1135e 0xb44ff82931d8a 0x3b4011802f004a 0x46445f820d113a) (w 0x28e451d810f019a 0xb24177895706ce 0x1544776838f1686 0x265448e89dd140e)) (q (w 0x11c27583c513e6 0x2db473e8e44804b 0xe2474b402d91f2 0x38340b6402f8b06) (w 0x21fc40383330f76 0x1cbc39a8df70b26 0x9d44f840ed834a 0x142437b420d9192))))) (q (q (q (q (w 0x3784347853d04e2 0x196c46d862d0c06 0x1bf435d8bc7162e 0x172469088be89c3) (w 0x7bc27089af07c2 0x255c58b820d13d2 0x137c37e8105178e 0x41647c8eed0d76)) (q (w 0x2a2ceceb30e81 0x1be41ed82b7030e 0x197c2d7825f02fe 0x14e436881e1012a) (w 0x36446768b6d18da 0x26bc05d83c30a8e 0x1aec26f81ab0b3a 0x255c08289ff11f2))) (q (q (w 0x247402380e305de 0xd44776838f078a 0x2562d080251686 0x164c6c68f41100d) (w 0x22bc3bd425f958a 0x7bc6c684ed111a 0x23c13982b2856f 0x21dc03d80c30192)) (q (w 0x365467a848f094e 0x24744f485db0c7e 0xd7454d43c393fe 0xadc1e186f905be) (w 0x2654164838f04be 0x39dc45f81ab02ce 0x27a42ed81ef0526 0x3cca12fc9ff123a)))) (q (q (q (w 0xade636808f014a 0x39c41e881e51c79 0x2db41c480a30322 0x69c43b807b056e) (w 0x23e435d8eb304be 0x255c73b88bf0356 0x11c0718b4305de 0x2ec5b9425f9dda)) (q (w 0x26ba05dc1ef07c2 0x2544f480bb04be 0xbbc4ab8e77117e 0x2d0c48e810513fe) (w 0x2561e28eed004a 0x1d042f88b1d1cf9 0xd740b640bb8b42 0x201c31f87bb0df2))) (q (q (w 0x1a42cc8cf50a8e 0x2ec4d785e70942 0x27cc35d86d9008e 0x6941498e77117e) (w 0x127410e40699dda 0xa4c0768735182a 0x3b640d280e701d6 0x1a44f481ef0bb6)) (q (w 0xbbc4ab8095113a 0x265448e810513fe 0x2d0c16483c513e6 0x9601280471dda) (w 0x16842f7865f199d 0x941e289dc80d3 0x45c6cc8dc2804b 0x37f420540958ac6)))))) (q (q (q (q (q (w 0x3b60f78bd88177 0x3cd4082c3170715 0xd9c3f5421d8e5a 0x7bc2b087c684bf) (w 0x2ddc27884f303da 0xe543d88a21143a 0x3a0c59142b7864a 0x3b2473c8bac872b)) (q (w 0x60a1e1c1b30a5a 0x1db43d8816b82d6 0x217c0cc87a71442 0x158c4d7891d019e) (w 0x2bb2067c371022e 0x920c1c1ef15a2 0x921e1c3c50786 0x2ea0aac3c502aa))) (q (q (w 0xb7436f855b09da 0x287451887cd1c82 0x5b43d887b51442 0x2ee177895706ce) (w 0x278c298889d01ce 0x179c5a18155140e 0x3bb41e189ff0526 0x942c580471d96)) (q (w 0xf1448e899513e6 0xf0e13886f682ab 0x15c425786590d26 0x23e453f8ec9162e) (w 0xbbc4ab440b8c5a 0x14c444e80cf0ac3 0x252067c40b140e 0x27a4177895703de)))) (q (q (q (w 0x281c0678409133e 0x9402384df0816 0xf140aa88bf123a 0x56a04aceed1686) (w 0x45c2c58135056e 0x5aa067c8bf06ca 0x13c43f987bb0ede 0x3a7476441358332)) (q (w 0x3b44f481350a8e 0x3ac0738199019e 0x255c44e811706ca 0x9402382ef0a62) (w 0xa4c5a18155117e 0xf1448e809513fe 0x28ec2b040959dda 0x22fc04a8a07019f))) (q (q (w 0x2565a183c502aa 0x92075c82d0f49 0x2b410040ed8a62 0x38dc1f7848d0ba2) (w 0x265c057801f0952 0x39c473c8d5b063e 0x16842f88eff163a 0x27a2057c2ef0366)) (q (w 0x1ec451880af144e 0xbbc4ab836702da 0x24744b8829301c6 0x179c4f180ba815f) (w 0x26544f980af135e 0x25c414986ff140e 0x1c4c4ff891d0e2e 0x39c5a18025012a))))) (q (q (q (q (w 0x11c1e280ed113a 0x11c06788be808f 0x9404a86ff140e 0x35d2012cb43078a) (w 0xc0c01240478e1a 0x177c4ea40259df2 0x177c48d40959226 0x17944ed40af8bae)) (q (w 0xe1446440bb9226 0x177c4f640cf98b2 0x340c78740e79242 0x3c3446340ed97e6) (w 0x2d5c6bf86e0826b 0x28c450e85511636 0x114c1ed4155906e 0x196c346415b8836))) (q (q (w 0x13845e384c1162e 0x5ae31686bb0dfa 0x341a012c6a90049 0xee20b6c5a11a8e) (w 0xd7437042b787ee 0x1744350863f05d6 0x13c41ee810f0b9e 0x154450e8a311636)) (q (w 0x27c410b85f8863f 0x85e3168d070dfa 0xf1649c85d71265 0x494748440b8d56) (w 0x26b42eb89a68837 0x167626b8b9489c3 0x1ae42dac6d10b51 0x14cc71545c9879a)))) (q (q (q (w 0x2d8c2cb45eb8a42 0x1c5e03689528bf3 0x24aa3a0c6ab1249 0x1aac6a4892d079a) (w 0x220429b87d68e97 0x1da600e80130032 0x1d2a3b6c6ab1259 0x24fa3b7c6b50bca)) (q (w 0xd741c3897512fe 0x1e86355893e8f3f 0x1dbe35a85e90edd 0x7fe0ff83f70e2d) (w 0x1c5e38986fd13c1 0x15cc3d5c0a50321 0x14742968d2e8f7b 0x16842f88af88f87))) (q (q (w 0x64423d80c88f8f 0x1aac49847cb814a 0x148429988448fcb 0x1fce138823c8fd3) (w 0x3972134c269016d 0x2e0a405c5210a66 0x224240ac5a103be 0x1e3a428c5290a62)) (q (w 0x141a457c3290666 0x3b9c3f445078ab6 0x22ee50e8d968ab7 0xeda4bfc6ab13b9) (w 0xf4c224801b003e 0x1aac4e0499f87b2 0x35442508cde937b 0x23fe3fd88fe93c7))))))) (q (q (q (q (q (q (w 0xb5400281d30005 0x28ce35589fe8007 0x2e2251cc5831a85 0x14cc7034a598c7e) (w 0x30a549c5211523 0x3ba54dc03f0072 0x3be4bb872b0eba 0x19f433d86271b41)) (q (w 0xa2e3ec828b0936 0x3cc208dc11b09e1 0x189e1b385511442 0x390a395c2931a7d) (w 0x34623aec4a10526 0x14a44bf4ad189aa 0xa4c14b886095f7 0xdac0cc8c1a961f))) (q (q (w 0x14a44984b118ac6 0x2840614afb95f6 0x2d1e35589969687 0x24c25a6c1191821) (w 0x1e44629497f92fe 0x2d6629b889496af 0x2d8e1858967065e 0x22e451085ef1dc1)) (q (w 0x367c1cb81170f62 0x2d8c17d894d06ce 0xc34489829309d6 0x11c4ed830b12ce) (w 0x18fc2f38d6096c7 0x17bc2e485cd134a 0x7a40d788710b42 0x20b45168aed1172)))) (q (q (q (w 0xe743d887b71442 0x65417d894d06ce 0xc34489829316c6 0x24c44f089db12ce) (w 0x2bec023830b1d7e 0x2bec4de892c95f7 0x2bec4db8ebf004a 0x181c52e4afb804a)) (q (w 0x2d9e185897496c7 0x2b5a5cac6011985 0x18b41e686031116 0x2eb67728ee69117) (w 0x75a5ecc5830fd1 0x338c778402b8056 0x3046687859083af 0xec42c34c538daa))) (q (q (w 0x320e37b85210daa 0x12242c24cbf8cb6 0x5b2244c18d0312 0x32fa2c2c62d0bda) (w 0x32fe41d8375054e 0x1f2c0c48af50321 0x232c65f41898146 0x162c1a38349067a)) (q (w 0xbfc4654af589d6 0x1aec57a8bc6997f 0x240450f8f1c95eb 0xbf44904cc5822e) (w 0x8f2662c347198a 0x14643478dc50cae 0x18b42d085ed1e16 0xd1c4808cc513da))))) (q (q (q (q (w 0x287c4b04cc5927e 0xa6c34689070c06 0x45c2758c831a36 0x303c316865b115a) (w 0x258214dc5330a42 0x1fec3018a1d1a22 0xa6c1388c530d1e 0x66c2a9858b0c5a)) (q (w 0x22b408b85371112 0x234c4928b170cb6 0x8344b4429b92de 0x25bc4698b170536) (w 0x25bc35d8bc7124a 0x8f42bd8d3a841b 0xd2419e88cb1c0e 0x1e541bd898b068e))) (q (q (w 0x3b9c64d429b8a66 0xdec14d85210a66 0x314e66385ae8537 0xbfc49f4c8383c2) (w 0x262a665c29b198f 0x335e63e8c0f0702 0x12a66fca2110bd 0x1a92025c34906ea)) (q (w 0x9343494ce189aa 0xcbc4434ce38c6a 0x11ec6714d039282 0x12e025879499c7) (w 0x1e561c08387058d 0x23b2690ceaf0b9d 0x39ea695c1cf1b5e 0xa9e19e883b054e)))) (q (q (q (w 0x19646a68ce31615 0x3c62b380f099c7 0x21c269cc5831a75 0xa443498d3f8966) (w 0xdec4c54d478502 0x14842998dde9a93 0x23a47728ee71a9b 0x24e26b0c96713c2)) (q (w 0xff42e94d7f8d56 0x13820fec66303fa 0x18046dc43fd9af2 0x35e6149883489c3) (w 0x269a6c3c4490775 0x363677e89ad0bb6 0x2bd26ccc5711d39 0x34e477d4af58536))) (q (q (w 0x33144614d9f9316 0x19bc2758ccb1956 0x332e1508032998b 0x22bc6f24da18456) (w 0x36be24c85989b4f 0xd8c6dcc2830739 0x19bc57a4da79b4e 0x396c69d8cd695eb)) (q (w 0x1aec337820d0a42 0xb2457a88d30a66 0x335e0528032841b 0x1aec4c58d391d99) (w 0x240c45385eb1b87 0xfaa6e5c8c71242 0x16dc1338471103e 0x46437082db1636)))))) (q (q (q (q (q (w 0x99e2a88d9706ce 0x99a08dc88d0235 0x99e5108a1d1462 0x20dc35a820b1625) (w 0x15441b38c1b04ce 0x11c61b48db887d7 0x33f22dbc34719f9 0x24fa40fc90705fe)) (q (w 0x2236355892515ea 0x234c6078ce31281 0xb2457a820d14fe 0x25d466282ec841b) (w 0x223431682c9041a 0xca106c5210a66 0x381a063c0c704b2 0xa9e1a388cb054e))) (q (q (w 0x3c2c0e48c531195 0x1a7436d863f0d26 0x18b41538bc70d32 0x8f2153c5330a42) (w 0x146434c869d1906 0x2946d08b17178e 0x68c0cd8867115a 0x234c4928889181e)) (q (w 0x65424786ab054e 0x148429985930b1e 0x20fc5188a730a6e 0x154431686b5106e) (w 0x5b4499420d841a 0x1a3a0b6c62d068e 0x3c2c2af8f1b0caa 0x14cc355816d1e12)))) (q (q (q (w 0x17a46eb81350a42 0x207c10685d50bbe 0x2b5c4b0416d8c5a 0xa045398c10841b) (w 0xa9e35a8c3f107e 0x3ab44828cdf0ff5 0x24846e585eb19c6 0xd741d842ed918e)) (q (w 0x177c61f86190502 0x381c2c286591266 0xec6192862d127e 0x175430c8007054d) (w 0xef458b85a90cb6 0x6c00a801f0892 0xc94316899f1826 0x19644808b16800f))) (q (q (w 0x2d4434942a78cba 0x30fc41f828114e6 0x174407345858d6a 0x9c413784791a36) (w 0x4d4347868d162e 0x1c15385850baa 0x14cc290862d0762 0x1e35582ed064a)) (q (w 0x1da44058dc310f9 0x67c0d288a1110a 0x180c4d941358a6e 0x123c54f868d0932) (w 0x29cc2c985990a92 0x161441f83330652 0x9c64ce89fb0d6a 0x39c7928e9f1365))))) (q (q (q (q (w 0x197413885d50bd2 0x119c0f0823d04c2 0x2284609893f18a6 0x1a6434e89211202) (w 0x1c5e3851914fe 0x14dc3168025026a 0x1e35585330a42 0x1ad42ea8f070db5)) (q (w 0x1ffc1408a311072 0x15442c9887f0ff6 0x12cc15080c6826b 0x21f46278b17015a) (w 0x69c44287691016 0x4d40ca819f034a 0x14dc01286c9064a 0x172c2af41358a66))) (q (q (w 0x2d042d483dd079a 0x18fc41c86b50baa 0x15442c98a550ffe 0x7846d0823c84e3) (w 0x313c62984b3014a 0x22143b4880b10fa 0x6540cf81a5034e 0x146434c869d04e2)) (q (w 0x1aac0038135178e 0x1b240b685370a66 0x25fa003c62d004a 0x4d600386b305fe) (w 0x370c45c81171bf5 0x23a4671894d064a 0x14dc6a688950fca 0x4d44b3862d14fe)))) (q (q (q (w 0xa8411e416d800e 0xbb6084888a854f 0x17a434684ab1349 0x12cc6d043b18baa) (w 0xe7c0ca81a110e2 0xec435a88410f76 0x351c58888b9015a 0x22543f28b170cba)) (q (w 0xc9429b85331a9a 0x259c48988e90c5a 0x1c0b689e1026a 0x25432a83b08b0b) (w 0x4c417543b19226 0x4c61ae8367129a 0x68443884b31995 0x2b4098839d032a))) (q (q (w 0x171410788b903d2 0x1eec3c28a311a8e 0x8f442088370cba 0x7440f281e10d6a) (w 0xec4355893118a6 0x14dc2998d4d112a 0x2f1c28c86990d3a 0x259c0b689e10b0a)) (q (w 0x1c4748913026a 0xe2445640078c5a 0x4c62a385530dee 0x4d62c9819b114d) (w 0x29e14e80a70065 0x20ec1ba86650ded 0x29c41d416d8692 0x3912053c349067a))))))))) (q (q (q (q (q (q (q (q (w 0x164c0cd88ad1cb6 0xeba098c6650262 0x22b21a4c37b0362 0x66c2478867180e) (w 0x164c2c781950346 0x1ec71d842486eb 0x161613586768763 0x241a2e8c819153e)) (q (w 0xd1c6bf45b78b6e 0x31a32ec00712de 0xd2a0dac29d036a 0x5b4703433b8676) (w 0x2c5a0b6c3471196 0x234c4928c0f0262 0x1aac19d816d0263 0x20fc53985930a8e))) (q (q (w 0x6d21a5c5e50d6a 0x304c43d833d014a 0xd2c4ba89011956 0x164c2cc848f094e) (w 0x13ac35a883f14e6 0x14dc29085330bca 0x22a20dac5b70cba 0xd1c0b68e070b06)) (q (w 0x1aac19d819b0262 0x179435a883f14e6 0x1b9a098c5330a42 0x28c053837708f6) (w 0x68c0cd887b1186 0x2284609833d1076 0x14cc09889751202 0x6d40ca85370a42)))) (q (q (q (w 0x17aa053c5b70cba 0x241c4908ee51dce 0xa041a44131918e 0xdec37b863f0cee) (w 0x6d603d842482db 0x21744598481079a 0x66c0d184eb1b26 0xcee2a3858f091e)) (q (w 0x33dc03d83b90849 0x6c00a899f003e 0xcec2c18f370892 0x151c2c7848f0942) (w 0x344c37b433b8346 0x5b44528ee5075e 0x18dc310819b0676 0x5b60ca852114fe))) (q (q (w 0x5b440587691759 0x266a0b6c537004a 0x13ac47a896f0536 0x266a14dc6ab000e) (w 0x154c19c84eb114a 0x20fc53985930a8e 0x4c414d85e50d6a 0x154c6c888ac8673)) (q (w 0x20fc53985930a8e 0xce446989250d6a 0x4c414d85e50d56 0x29cc416816c8673) (w 0x179435a883f107a 0xce405381310536 0x22b472d8d908263 0x234c49288890336))))) (q (q (q (q (w 0x14dc35583390262 0x29e0538a7f0c6e 0x25d4098c6ab198d 0x1ec21640a7814e) (w 0xa6e1e683b082db 0x356a19ccb25107d 0x24e219dc9611b76 0x98a19ec6ab05fe)) (q (w 0x2dfc21243498bca 0x218c1e6807b0697 0x129c24782ff1256 0x29cc17885510b1e) (w 0x1ad441b883f143a 0xcf43558a4b0bca 0xcea1d7c0a7000e 0x22b403d80a50076))) (q (q (w 0x129c4b0819b10ce 0xbc44448c0f091e 0x14dc29085330b1e 0x29cc2c98195143a) (w 0x179435a8837107e 0xebc483896f0aa2 0x3b9a053c007014e 0x2cec64d83af86ba)) (q (w 0x29c00385210a66 0x199472245b7864a 0x1aac49c865d962e 0x22f429085331936) (w 0x23d42db85470aa6 0x226a2dbc0071406 0x1b9e0d2868f8a6e 0x16da3b4c1ef1b7d)))) (q (q (q (w 0x16de00380a70dce 0x238a43fc55104c5 0x2bc78a85a1059e 0x246c355893910fe) (w 0x29c00385b70dce 0x2434247829a8b6f 0x2cea14dc9e30b2e 0x17aa1d7c5eb075e)) (q (w 0x229c1c486f70cca 0x2c5c1d785470aa6 0xc9405386ab1206 0x30fa1d7c921118e) (w 0x9c243fc2930bca 0x240c5e986d50d3e 0x278c48683cd0d56 0xebc192887f0aa2))) (q (q (w 0x16dc19280a710fe 0xebe29b888284e3 0x223635585371109 0x2232471c5371141) (w 0x1284123488d834a 0x9c39787490f16 0x38a4713820f17f6 0x3b3c1af889703de)) (q (w 0x21f411e8e0b04c2 0xd3c1a088a11102 0x6940cf888d0a6e 0x1e143d48977034e) (w 0x1eec1cb8837143a 0x20b45fc83251082 0x179414986b5107a 0x29c4468270848f)))))) (q (q (q (q (q (w 0x7ec702889684c3 0x221c58b82bb024e 0x98429b888110fa 0x91c63d8551106e) (w 0x179435a88410f76 0x67c0d283af0526 0x29c2db832504e2 0x151c6c88d7e83f7)) (q (w 0x29cc7568593117a 0x69447a86b5107e 0x91e50185371136 0x2bc0768d551e29) (w 0x148464d82470baa 0x91e5018a7f0c6e 0x9864aa82ef1afd 0x1ad441b8a31150a))) (q (q (w 0x1c0fd82470aa2 0xfac1304271814e 0x91c13885e90dce 0x7ec05380071236) (w 0xacc13983c2848f 0x9840d7803284c3 0x160c0528599091e 0x3ab444188a7034a)) (q (w 0x18dc29b85eb10c2 0x248453f864f0c72 0x1ad441f8a73071e 0x19dc113859284e3) (w 0x1742113ca7f0c42 0x16642a78549093a 0x1ebc36483330b26 0x238c4bb82930622)))) (q (q (q (w 0x21fc149835d044e 0xa4c42087bb073a 0x20fc539883d105a 0x123c01942278d6a) (w 0x188431c82611a4e 0x21f40528a7f0b06 0x14cc4058c4f1142 0x69c1c786c90a6e)) (q (w 0x89c0ca819f034a 0x1ad441e882d04e2 0x91c0fd80a7000e 0x16846a985ea8067) (w 0x3c4c05780ed1e2a 0x1c01985d50bca 0x287414d4033848e 0x29cc5a78861106e))) (q (q (w 0x7ee2a886b5107e 0x7ec113c1a5075d 0xfbc5df8a5483f7 0x9862d085510bd6) (w 0x9840d285371e21 0x175405780ed1e2a 0x15441a441fb83f6 0xec6dd814c84c3)) (q (w 0x223c25680a500f6 0x202c62782f110fa 0x9840ca81a50a6e 0x28745398b05169e) (w 0x210441b883f0f76 0x7ec14985e50d6a 0x29c12380330aa2 0x30fa019c0070d92))))) (q (q (q (q (w 0x19743f240a7864a 0x22540cc88b90b06 0xa4c05385371a9a 0x244c47489e11ac2) (w 0x1c01989db0176 0xcc1a387e4814f 0x91e01987e483f7 0x91c55b8c7b0c3d)) (q (w 0xa4c05383250176 0x1c4ed81fb12ce 0x22e2053c0331226 0xd742c1839d0332) (w 0x19dc31f86f31616 0x210441e87bb105a 0x358435a82930d76 0x1c4ed80bb1226))) (q (q (w 0x22546a68a7f0c42 0xcc05389e10a6e 0x259c17f893083f7 0x98601982478d56) (w 0x26941e683ef0369 0x21c42838a9f0936 0xccc19481a102d2 0x20e43dd8397073a)) (q (w 0x119c4eb89831082 0x2f7c4ea86b5091e 0x37a414986491a4e 0x9c630f862106ce) (w 0x2624056811f0321 0x22e42a3843f10e2 0x7f40ca81a100c2 0xe7410a85c5150a)))) (q (q (q (w 0x1eec3c28a3113aa 0x23a442088371c9a 0x25c30f86b506ce 0x7440f081e5047a) (w 0x1a6434e86bf18a6 0x14cc6a682710dae 0x23a40b386ab1262 0xa4c0fd80a70176)) (q (w 0x244c00389db04c2 0x1e0198b590066 0x3832019c3ab0191 0x29e1cf8399051e) (w 0x163a05dc0a10065 0x30b44fd41fb893a 0x9863d789ee83fb 0x3682138c8731271))) (q (q (w 0xa241cf429b8146 0x154467242bb8666 0x30c42a88592868f 0x162c00386c90cde) (w 0xd2635a883f14e6 0x9ae36d826b0c99 0x13bc278804d0769 0x104403283c6876b)) (q (w 0x20621e1c4a1082e 0x8966fc8651044a 0x1efc40e83c307c2 0x90c30b87870f12) (w 0x31c441f43c38942 0xeac23a43c78d6a 0x10943ef8407090a 0xf344c3807b0176))))))) (q (q (q (q (q (q (w 0x32ac4d9887b0362 0x2f2410745b78e02 0x7bc3388bfb1c52 0xf744a089fd1c4e) (w 0x1ec0d784251532 0x22b443386bb079a 0x129c2db872512c2 0x13ac2d983c7091e)) (q (w 0x1e143d4858b0d66 0x20dc55e8a1d1082 0x30c41e185530a8e 0x1f4441e882d0aa2) (w 0x1b2401286b5107e 0x98c2a785490fb2 0x89412145d192ee 0x17c41e6816c844b))) (q (q (w 0x16dc4d9887b02db 0x17c421642438e02 0x219c0b689688b6f 0x123c253824312c2) (w 0x1e2440e85d1044a 0x152461883c309d6 0x25dc13185510a9e 0x20fc3e8883d105a)) (q (w 0x5b636480250d6a 0x5b44b5870113f5 0xf0a0b6c2630aa2 0x20b441f87d112ee) (w 0x24aa112c6b5107a 0x22221e1c2ff0d56 0xd240b645d18a6e 0x5b640f858b000e)))) (q (q (q (w 0x164c2a88c151861 0x1ad441f8a7302da 0x5b62c580070d92 0x3c541e685a10b69) (w 0x25a21a4c5d501da 0x1c5431689611a12 0x177c2f483490b6b 0x1c40f816d0baa)) (q (w 0x1c5419e416d8b16 0x20fc5398da8867b 0x168430946498d6a 0x18840e885af0b62) (w 0x2f5c33e8215077e 0x1946204829500ce 0x162c00386490679 0x20942de8df8867b))) (q (q (w 0x4c2324c9770052 0x1c380833d0aa2 0xce435a433d8b16 0x250416b81548cbb) (w 0x103c10881e9063e 0x17b468381d10cba 0x13bc50784f112d2 0x20dc50e88410f0a)) (q (w 0x18b44b78c310d6a 0x162c00386c912de 0x29cc6d4833d103e 0x192218fc6b5107e) (w 0x2504031844f03de 0xf8454c84170822 0x197633789750b66 0x174c4ec81e90051))))) (q (q (q (q (w 0x19d46fc863f104a 0xa63648c31089e 0x18e433a8cff0479 0x19c635d8ced0c42) (w 0x303c055865f1bfd 0x33b40b382d50a42 0x19d645689750d76 0x276432f8521181d)) (q (w 0x168422583dd0cea 0x89435d865d12d2 0x1f4440f854f0a92 0x1e1441b8abd107e) (w 0x940ca88410f52 0x30c44ba8553115a 0x162c00386c90aa2 0xc7c2a3816d0b1a))) (q (q (w 0x1ad441e882d067a 0x82432489d88ceb 0xa42d4867d0b86 0x104403183bf089e) (w 0x16843388675082e 0x1ea40ca865d12d2 0x151c46988410f0a 0x25d435d8553115a)) (q (w 0x153c2a48225067a 0x1b242a88c31004a 0x5b42c6858b000e 0x20b44bb881f063e) (w 0x2af441f87d1107a 0xcf42e886b5106e 0x123c05280328053 0x1ec299858f1936)))) (q (q (q (w 0x68c0cd8875117a 0x1ad441f8a73032a 0x1c543648c310aa2 0x1c544d6868f0a42) (w 0x9541ba8c0e8067 0x79c44485330496 0x148402081090206 0x25bc1e689ab1116)) (q (w 0x30c42a8803312c2 0x5b42c580070d92 0xa435a883f14e6 0x12e42568e2a8067) (w 0x12e42568c128413 0x41c08783ac863f 0x2ec1ee83b909ea 0x1ec290831f084a))) (q (q (w 0x21ec46183cd130e 0x2ee38089b31202 0x141c1ae814f0911 0x12541da8505054a) (w 0x7f42c584eb0b1e 0x38140a7c4f1021e 0x287441c81951166 0x20dc51887010336)) (q (w 0x1ad441f8a7303f6 0xcf63558932854b 0x53c24781b510b9 0x13bc1ee8e050b1e) (w 0x7ec05d82a5079a 0x29cc5188839032a 0x28740148033107e 0x1c38086b5106e)))))) (q (q (q (q (q (w 0x5b40cd81a30b16 0x21ec290831e8177 0x2ec2a882431366 0xa40b684eb0346) (w 0x2ee2c580070e02 0x202c03d84ad0695 0x28743648537189e 0x129c2c7414f879a)) (q (w 0x20fc53983c3029e 0x238c35a88370066 0x162c00387010176 0x2ec47185510052) (w 0x2ee2c580070e02 0x2a6472d84b90761 0x1f6c769830f03fe 0x1acc19d8109020e))) (q (q (w 0x1aec4b08987079a 0x7ee34f85ae829f 0xec3ed820d007a 0x12b405280ab0186) (w 0x151c29986d1181e 0x219c456807b029e 0x6540b381a30336 0x162c00386b30e4a)) (q (w 0x25841e68521130e 0xcc33780bb0ba2 0x1ad441b8a1d02da 0x154470240298052) (w 0x2ee05783488067 0x53e2c580070e2a 0x177c2f485b512dd 0x17540a789070bca)))) (q (q (q (w 0xa62c580070052 0x3ab20a7c1d11a0d 0x5b635a883f14e6 0x25543cf81270321) (w 0x2940d78da710e6 0x22f464d88750f26 0xe3c37e891b13de 0xa0c45741ff92ee)) (q (w 0x6441ae8619073a 0x6bc6d3895b024e 0x304c43d8793014a 0x7fc5c98cab13f6) (w 0x12442a385510a92 0x16642c984a10946 0x36bc0b685210a66 0xa42c5800709d6))) (q (q (w 0x20fc53988410f76 0x164a0b6c9770d6a 0x20642c2420d8a92 0x24ac6d384428487) (w 0x26b460a872b0f26 0x15442a789b30dfa 0x5b448689a904c6 0x21043dd858b000e)) (q (w 0x20fc539820d12ee 0x9c20b6c0290d6a 0x1e4c1488da71a66 0x27bc48d897703fe) (w 0x2e1c6ad41ff8dfa 0x6bc052803b084a 0x7fc24f887500f6 0x14cc2cc8c9b091e))))) (q (q (q (q (w 0x162c00386fd117a 0x20dc50e88410f76 0x148441f8a73041a 0x153c2a88547079a) (w 0x1ad40b681850aa6 0x10f454e41ff8052 0x26ac44581d101c6 0x9c61e6838f0e4a)) (q (w 0xac414381f104d9 0xccc19488af1c1a 0x241471380a70136 0x10b42f88a99122a) (w 0x1ec0d782090ea2 0x229c43087930f12 0x26e4bb87bb122e 0xe741998243115d))) (q (q (w 0x984149887f0f26 0x7fc60a864f0136 0x154c13886bb0dfa 0x6142a385510a9e) (w 0x8340b683cd0a42 0x1c35980250d92 0x1e743dd80290b16 0x29cc41b8a1d1082)) (q (w 0x1ad441e882d107e 0x1bf4347409b92ee 0x5b604d858b000e 0x5b4131855111c5) (w 0x14dc447416d8136 0x29cc0b68b3f03e3 0x5b604d86b5107e 0x13a20ffca99061d)))) (q (q (q (w 0x30c01d803d03f6 0x2ac052807b0042 0x202c627887d095a 0x193c72985370da2) (w 0x154c47186fd0d1e 0x261c0c285470aa2 0x1b2404d816d079a 0x29cc014858b000e)) (q (w 0x89c01dc6b5107e 0xa840c4409b8052 0x225c0a7821482db 0x315427783e1081e) (w 0x21043c288a1185e 0x20dc51881fd143a 0xbbc485414f8d6a 0x83c0e88d07129e))) (q (q (w 0xcb4412877903ea 0xda41c9811b0c9a 0x1b7c36d8a8516fa 0x28c4420879d0f0a) (w 0x283c219862d033e 0x287427784f1009a 0x53a026c6b5106e 0x119c24c804d0f26)) (q (w 0x14dc405858f1142 0x25dc0d2883f14e6 0x18b404d80290076 0x162c00386fd03fa) (w 0x7c435a88371462 0x136014803b034a 0x14cc03882770035 0x40c1de81e710b6)))))))) (q (q (q (q (q (q (w 0x14842d48109020e 0x261c30189ab1116 0x694316804d079a 0x1a3c014803b034e) (w 0x136014803b034a 0x30c127802f0565 0x294256807b0192 0x202c627887d111e)) (q (w 0x1c9435d8da90a6e 0x1acc364804d0cde 0x29cc1c7858b000e 0x67c0ca86b5107e) (w 0xa401d81a7034a 0x154437e88e2809b 0x1be40f48b7a8137 0xf8444b85a10ba6))) (q (q (w 0x104444383dd09da 0x89431f844f1712 0x21f444d84311a4e 0x1f4442087a91106) (w 0x1ad441e882d107e 0x15242a785510a8e 0x53e31f8b5c8237 0x9436485370235)) (q (w 0x163404d87250d76 0xec0cf81a5009a 0x1c3598029071e 0x2fec3a4411b8b16) (w 0x225c7138e2903de 0x10fc1f788870046 0x202c5f28b890156 0xa4c21889870c7e)))) (q (q (q (w 0x21f444d888f10b6 0x1e143d488831102 0x20b441b8a1d1082 0x14dc35d86b5107a) (w 0x1acc04d87250236 0x6541c7858b000e 0xa40d381a5033e 0xec026858d0a8e)) (q (w 0x1aac3138aac8077 0x10242af85930ff6 0x1bf4490803b0baa 0x220c0d2858b000e) (w 0x1aac54a404d8052 0x94026890d1116 0xfac221892a809b 0x26e2f489b30d56))) (q (q (w 0x940c282ed0edd 0xa404d803b0bbe 0x162c00386fd0cde 0x223a04dc03b009a) (w 0x26c0d288971a12 0xa402685df0bd2 0x14dc316803b0baa 0xec2c580070176)) (q (w 0x16846c289b28053 0x18b45c980e70bd2 0x154405d85d50dfa 0x1c275803b0052) (w 0xc0c49f40298b16 0x13618189388077 0x232a04dc3031151 0xd8c74a40bb8606))))) (q (q (q (q (w 0x39e3c980a7115e 0x46e3a083090051 0x6940f8c0290606 0x1bf434a41f584c6) (w 0x22842598659055a 0x1b2429b880b189e 0x55473641fb8c0a 0x69c0fd83670d56)) (q (w 0xa4302830303e2 0x102435a8837143a 0x22120fdc26303ea 0x36a402641fd8606) (w 0x29cc01481fb0d56 0x2ab20fdc6b5107e 0x82601486ab040e 0x182c21641fb83f6))) (q (q (w 0x123c112c3cd00fa 0x89e29b858f111e 0x12e429084ad1cb9 0x90e447885b044a) (w 0x29cc01481f5044d 0x7d60fd86b5107e 0x7ee18183091249 0xc942cc8dcf187d)) (q (w 0x18b435d86fd178e 0x89c2a286b4844f 0x181418181fb127e 0xf1c250804c844f) (w 0x154401486ab044e 0x13b4690422783ea 0x14dc0fe424f87ba 0x7ec136c1a503fb)))) (q (q (q (w 0x7ee11380290d56 0x24aa01dc6ab0075 0x381a113c8dd1896 0x183c37e83030546) (w 0x26c11385210176 0xc0c49a409b8a66 0x7f460a80e68177 0xa404d804d0176)) (q (w 0x15242a7854712ee 0x1eec0fd81f50aa6 0x1ad441f8a731082 0x1aac13686ab03e2) (w 0xa401d802903e2 0xee10481f50aa2 0x2be2026c0a10fbd 0x175c6bf409b8c16))) (q (q (w 0xf3415b84288177 0x7d640a807d130e 0x234c2ea85e312c2 0x1484793822483f7) (w 0x177401486ab1256 0xec05d85330076 0xa410b833c8177 0x1f1c0e481f483fb)) (q (w 0x7d42f1892a8413 0xcf435588cb1272 0xa405d81fd03eb 0x89205dc03b0baa) (w 0x24ac2a8826711fe 0xa43558923127e 0xec2ee85d70236 0x103458d41fd8176)))))) (q (q (w 0x1fec42985970fda 0x15443a58627150a 0x1aac491893f1266 0xec2ea80250cde) (w 0x7d40fe80bb0236 0xec2ea802903fa 0x2ec18180288177 0x46e17e89688177)) (q (w 0x25ba0faccdf106d 0x25ba0fec5d705fa 0x7f408d41fb83f6 0xa429b82428237) (w 0x69c0d2833d0bba 0xc0c0f8803b0176 0x1fd8052 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,421967749017621098016838501415330152333316),(2,1491011),(3,77380587516760990008942679),(4,936861435925414024),(5,720658413684662405),(6,6287759922768338584451925302886404),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(18,16979255381),(20,9335011860384760733783),(21,1315075283132653581),(22,42540468493656437207782447438632296568),(23,1148555357825917087),(25,15237582624166085664855),(29,9335011834545096630359),(35,139104932995303),(37,9445881522748665634978),(38,76772656267749662018011262),(39,12027664488512367419431),(40,122060220211335),(52,140204444541135),(55,9150202127933975830577),(58,7859249834636969386117),(64,386578382675321619935310031556661039235089),(65,1153061709319610556),(66,20871848040),(72,67103463518288104782012566),(74,8486511172590022500448),(77,1017930627264356516),(78,111225344837124888237309997),(83,1000352269977598010409483690016),(84,69823804974946434722029711),(85,8191286701821508419719),(87,1080956277666685031),(89,720662262109577349),(93,76472417223322354714337312),(99,515044718533180521813973803150),(103,77078356138428422992339106),(105,8228180212511533465736),(110,117112082899092),(111,117661972979867),(112,118209647952019),(115,435580207154399965940830382033066233430045),(117,3023159),(118,1080973873006977129),(119,3099179116718851145732),(120,77380661420846272550281435),(125,64381498707634834069553192),(126,7859128219301800099880),(130,7084410015749359648926),(134,1724939137402593318),(141,72544035494396106283753536),(152,139650929770617),(154,106391670943718207530532893),(157,950362887616102533),(158,963870386419851397),(167,1148555358832025663),(170,933476915841682148304714448951),(173,954878033323925636),(177,8560329692229227577479),(181,631425893486010160697130262690),(182,345766932328836146454681658844254324269192),(184,9445881516150522241214),(189,15680241429891399876688),(192,7933032307332180639879),(193,38387232159441056772317225),(194,207264452165664),(196,345764107516461582118808967110381446242440),(201,5172564160201938812958670295548046),(218,936859236700815505),(224,314467903397302783790098489373),(226,138554573168781),(227,127008023060627),(235,77380661434357071432130722),(236,1315079681447600132),(243,810742502202318980),(248,9335011834544626786368),(250,1697904892637011999),(251,1040433780048076967),(252,8560329705974398263431),(253,594281042182243036231996612672),(254,76473044552265986002919511),(255,347129557664857373799567438221907598770335),(256,819750800968704134),(257,1035927981531660455),(258,1035923583082487942),(260,1044962121438797993),(262,1585320401255981088),(269,11474383756343523115049),(270,348491518001450541242993035496662464970908),(271,1148557008301383839),(273,959381083329708168),(274,117111948648617),(276,307041168527758110209454997532),(280,1148557008301703358),(283,77078356138428422857965727),(285,9408924975959052370079),(286,102266259734690),(291,123153423269952),(295,767592950577887046731829927991),(296,1017921279804940452),(301,1135039063399170237),(303,38387564200847577683779625),(304,13577884568688433569833),(305,544992736026804256),(306,13208337187765825708079),(308,370272078277624695139476920105880151719942),(309,945896811412502722554310017087),(317,633902378359536630985406341254),(325,4416048466056957611287766147088211074752135209),(326,140202162692255),(332,14295908485),(333,596749970605233053198351302801),(334,869296994543485073),(339,8892168410377017901201),(344,279808000370424893023302664236),(346,11806353092076256960529),(348,1080987069898621072),(349,11806208965891655467037),(354,1139534964968611987),(355,837769598330101906),(364,19647332212727234408218646),(369,9187550532977523703905),(372,105014636109975),(376,12987079847173117632585),(384,138003609215111),(386,170982581846078),(393,77077544328550300773507217),(394,1878035133500973082),(396,123709488177287),(398,981889732597473426),(399,9371927889075674161278),(400,140204712665261),(403,15089914069593136472110),(406,11363487112520941248532),(412,207264452165712),(417,1139514621251829917),(418,8892267485169968095374),(419,15237582618668124790857),(425,69517404073944176476626992),(427,1135012671898681500),(429,9187550532977523703934),(441,869299742987010207),(444,1396151622304055327),(446,860288145685758111),(450,1148522920622260386),(458,5152281742740121750094793346826382),(461,2292152473992710400025981692018720),(470,1157531217173840008),(471,1139527814987710492),(473,1121523314298577031),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(482,8855473082259047522356),(483,544992736026689568),(484,7859258844035449143429),(493,954875284611965060),(498,1585320400517603345),(499,2292167330179876211819899431231496),(500,1396172513696210991),(510,1080990367828877417),(512,963883583378350214),(513,1035941177416278150),(514,1035945575462789254),(515,1035945575865442438),(517,1080990366486700137),(521,38387859353261304466300969),(523,99136086609449551411879944),(525,810735354235617332),(535,12101681162681919782980),(536,111225344864159681416273961),(538,15053020595190753755202),(540,923326993851793540),(543,932334193106534532),(546,986377388634980484),(547,9298064316948259307644),(548,119860593524899),(550,1639378441399312428),(552,15385070990219155111948),(564,108211847831768195266109472),(566,38387453493361538668937248),(567,871608923411475773052359835680),(568,11806488200064071442464),(569,15237582624165011775561),(570,7674638256168252850309),(571,197370860912702),(605,170434436251703),(615,118210788761747),(616,981897982156251301),(622,9150242665829321703544),(624,139104932995297),(643,1891581668591591450),(651,132504910110884),(652,1153060609002537147),(671,138553499222172),(677,119688342092277903713206338),(685,77380661434360918514843768),(687,1035937876733272169),(688,136351589531702),(718,64381867651527906635710611),(731,1040445876622360712),(736,140204444541153),(738,1720444882482896927),(739,138553498271797),(740,9335174025162765541577),(757,1139527817538895912),(764,279807698175895012607363776544),(766,76170591758968490735272132),(780,4464580475937247166496),(781,1139543211977023664),(782,8191250673024489439367),(783,123157449801782),(788,1639378441600868396),(789,1639378441399271468),(798,1135039063399170220),(807,1585329197751476241),(808,4103783616181501405192226932197174527572385809),(819,1144046262788341966),(820,1080995317645164718),(821,1144046262788145326),(822,1144045712428351662),(825,77379554422519023688474774),(828,128452537793670347789828144),(865,1148548761762881695),(867,139654890217658),(869,1319612968828518444),(881,8744680027829260558468),(899,118211795779732),(907,1157564208629399648),(916,1148555905367113890),(918,864795044384989340),(919,1787965337157812228),(920,72845455265533977341075592),(921,1751958533056086060),(922,1823994134176776196),(923,3318039),(924,6641575533350331662388),(925,7748447747163028619411),(926,229253879201812),(927,8560307171481238175876),(929,89464680079540369936924708),(930,11843318661460032880688),(931,227061969379366),(932,2656412220204165152772),(935,1148544913002610895),(937,3318031),(939,3481873),(940,3514641),(941,1769972931565568044),(942,279803768797938281253037219872),(943,11806353092076257116189),(944,2629943),(945,118211795820692),(946,6004316231097827095129925926305796),(947,1153060608666992819),(948,4058752127205888040982),(949,3547421),(950,116560313131092),(954,3252517),(959,3449129),(960,3481897),(962,3547433),(964,14499618272979467206722),(965,1783483730447679532),(966,11806776448033617158161),(967,1819512527466643500),(968,1842030525603495980),(969,14942340130748496445506),(970,9408699764088759378066),(972,3416373),(974,3547445),(976,139650057355385),(977,138553499181212),(980,3547447),(981,67103020796430335752716433),(982,13208337187766832390185),(989,3547457),(990,68009715161141307633746065),(992,3252551),(993,1139534415011627092),(994,756685010740740136),(995,127007888842916),(997,512564606734553706001419346056),(998,3449161),(999,3481929),(1000,3514697),(1001,139104932995273),(1002,900800198816596040),(1003,954843394345042004),(1004,14610298737421724516418),(1005,864771401797632064),(1006,1134987379439861884),(1007,1143994578694602878),(1008,1080944183911415920),(1009,963850593599782998),(1010,123157382897760),(1011,1139538264241578148),(1012,1139547059462455416),(1013,38387564200847577482453033),(1015,77380144857966262831538351),(1016,100067437764742),(1017,860289795288826018),(1018,819735405523927094),(1019,1035908187637710950),(1020,1008886589873487968),(1025,3579028674007997480992),(1026,810728206269186100),(1028,633902075796053850299794063534),(1030,14130701413602044862537),(1031,3481959),(1032,72845344589573134576918664),(1036,37480722203628425615786028),(1040,657604719426961424),(1046,3481969),(1047,100067639189659),(1050,26296534901074886576562205),(1052,3449209),(1053,1139516821281816738),(1057,1134992872366907445),(1058,1117012568181407864),(1060,3416445),(1061,132506252288133),(1062,2576145827361938038853907807453232),(1063,1116993323036344440),(1064,139103321096220),(1071,1396163717603188767),(1074,116560446799925),(1076,122060489285782),(1077,210560637919254),(1094,76472417214315155459416097),(1100,138550612820022),(1105,130857387614409),(1111,14905446628856040898589),(1112,711649014467035166),(1117,1860056471602651158),(1122,1153054010859307153),(1124,1148557009375518910),(1126,76170591758968490734878853),(1128,99515802632276),(1130,9445881514501254660255),(1131,8560239617486827618436),(1132,959359089606967336),(1133,1148557009375109277),(1135,1035946125218201747),(1137,1144053407868239900),(1139,1585320400517308433),(1141,4685968444011913281567),(1143,623994625845537117522585813128),(1144,93700532715274969096372279),(1145,1148557009174143198),(1147,1396172513025007638),(1149,116561655931045),(1157,8486403092793753395252),(1164,1720444882952609847),(1172,633902378470167539338148495518),(1179,1139534963693428900),(1185,8892375602350102446216),(1186,8855473082259450224692),(1193,59847953106111429574983815),(1198,1396149423549374502),(1199,1144014365272825887),(1206,140203907670214),(1211,67),(1212,810733703222796349),(1214,7379517371482253041727),(1216,824257697989820468),(1218,115461677079162465094197310),(1219,14295834771),(1220,7047444454062500708488),(1221,9445881516149314142367),(1222,1720444884026400823),(1223,99136086640987943144554504),(1224,77380661420840224095264902),(1225,31435650338658765123092488),(1227,1116972980930379896),(1231,119861063303365),(1237,1139543210366369956),(1246,136353669611573),(1253,1157564208629153856),(1265,4464621025928227135520),(1266,98967322140813),(1272,140203907670182),(1274,99135754523020228232028167),(1276,1860056471401144375),(1278,108202919607636518030991401),(1285,11806208974138932199455),(1286,11806208974138932191261),(1287,1540287703718486089),(1288,1139547059461750812),(1289,76473708635018550927925301),(1290,9297807599670038765609),(1291,4685896380919645986838),(1292,6383316631413488566420),(1293,1148536116574019782),(1294,3383639),(1295,31133308234815862091358230),(1296,3383607),(1297,1720444883153903647),(1298,131401304367238),(1299,1720444884228038718),(1300,1153061708313116883),(1301,8302039248048467902494),(1302,1396163717401862175),(1303,140202162667679),(1304,3383679),(1305,136355548889141),(1306,954846142989500446),(1307,122060220784775),(1308,9408979025202767323295),(1309,69824827285535),(1310,1013428127551529110),(1311,959382182841196677),(1312,8053588008),(1313,1067452076055724084),(1314,1067469668241768532),(1315,1157564209166024768),(1316,1157562001754161216),(1318,12987016787982039621649),(1319,139652204838965),(1320,139654889193525),(1321,76171182117836391251017861),(1322,572017632325910560),(1323,1724931989905735712),(1324,9408965499556786856047),(1325,87970863448087),(1326,140204713124072),(1327,54407196473381263413510174),(1328,9445881521098123124895),(1329,1157494381789249600),(1330,3416405),(1331,1139543212446990532),(1332,4685981958661636341798),(1333,1062973770363863209),(1334,936835043887792261),(1335,436900846740488224),(1336,8560329705974398525606),(1337,3514721),(1338,2892097),(1339,1445708813008764960),(1340,15532626910815719833636),(1341,123709488251039),(1342,8053489704),(1343,1153061709319864508),(1344,999917328266346631),(1345,1148536115969646727),(1346,1720444882952658999),(1347,38387564200831634563891248),(1348,176475777458214),(1349,11806208974137992675345),(1350,7010478906672380297358),(1351,81919253839900),(1352,9335034403127614144564),(1353,1139527817538994228),(1355,1720444884228038750),(1357,7674732831760427630725),(1358,1143996227424780340),(1359,262470492037476332793191841836),(1360,9297839136966555172918),(1361,7933005284632488460420),(1362,1441256888481480736),(1363,716158662482231432),(1364,116560313163828),(1365,29319919473864323361013792),(1367,75264155684704446714396840),(1368,1445725306757038142),(1369,118210789007510),(1370,88521222914078),(1371,21542936680),(1372,15975389310328519335968),(1373,1013428126947205270),(1374,3383655),(1375,9335137999664684212432),(1376,1153061707440586911),(1377,38387564200831634563792928),(1378,436900846740176918),(1379,4685909891720205828118),(1380,16710549556),(1381,118207634505758),(1382,83021986971678),(1383,37781330187413863065190431),(1384,1126026915134218418),(1385,1044947826982289544),(1386,139654687866932),(1387,117112082866324),(1388,13614165527149926465544),(1389,905311496099233937),(1390,1148541614467629206),(1391,116561117970485),(1392,117112082432133),(1393,1076477972109123735),(1394,1044959372391325892),(1395,136903425425460),(1396,136903425425462),(1397,117661971955765),(1398,1396185707835744294),(1399,38387564200847579160322110),(1400,4685765761687045324832),(1401,10957658747848140128288),(1403,5152286701149998147341654684778638),(1404,1044959372659728548),(1405,9372085527155850346583),(1406,136904701427878),(1407,176480139853886),(1408,8191322758109539254407),(1409,959367336615452819),(1410,11806488217657465503775),(1411,31435650401713008532815880),(1412,31435650338658765257310216),(1413,1153061709319880926),(1414,1445725303736819750),(1415,756683909819277361),(1417,572008833883758630),(1418,9298240004618700030148),(1419,1139514621721690274),(1420,1013428127752904902),(1421,1540300898059345990),(1422,1139538264241840329),(1423,1144032512986611838),(1424,194072325898302),(1425,5152281742740121736583994464714894),(1427,210562987049040),(1428,572010484359159839),(1429,3514711),(1430,8302039248048468779060),(1431,16710803510),(1432,572008834085085222),(1433,1139534965237235890),(1434,127558515990565),(1435,572010482681298975),(1436,188570405363750),(1437,3579091724402914983968),(1438,4685896368825488039958),(1439,1585329197751541792),(1441,62870046294216368882516103),(1442,1148548761561579679),(1443,1116972980930379829),(1444,257515709381291302889053274120),(1445,9445881521098324426911),(1446,1396163716931985415),(1449,1540287703248609302),(1450,186926976639044),(1451,277332120402588641210264829996),(1453,99136086640987943144570948),(1455,93701159985642116536000550),(1456,851279847053607069),(1457,140204713124041),(1458,2576145826757475129042745399255088),(1459,139654687866944),(1460,1157565308677881968),(1461,1157562001888608368),(1462,77075699505508196780597405),(1463,6973441252752705765408),(1464,138550545711189),(1465,391851654179504150),(1466,1144046262788087982),(1467,11437373174605322436639),(1468,1153061709319880894),(1472,122060220833942),(1473,1044959372659425413),(1474,71633024271780577488011302),(1476,9408965508355497320607),(1477,118211594076255),(1478,138550679355445),(1479,138551350526005),(1480,172884213875445638383925584918761343156265),(1481,9371909852130196578344),(1482,17114800369),(1483,138546787041332),(1484,140204713124071),(1485,127007083274373),(1486,176478126473248),(1487,38387564205356127059689510),(1488,138552693194805),(1489,7674566190327676371077),(1490,911158025127196106314228301833),(1491,9187528003976283455560),(1492,1144051210187161672),(1493,11474343214599618478088),(1494,9445881522746383933602),(1495,9445746393866908729503),(1496,9445818456958974943392),(1497,1049455825259896980),(1498,1040455769877504071),(1499,9372081014208897974367),(1500,122060220711071),(1501,11806425149670160670752),(1502,572004985794387999),(1504,1035937873579024425),(1505,138552693194873),(1506,16913170553),(1507,1153060609606951100),(1509,2576123542324171682469133957726216),(1510,8855473099851636269140),(1511,1044962122310688903),(1512,7010483411371250794591),(1513,117112082825397),(1514,118211795779765),(1516,77078356169949224350507128),(1517,132506990731460),(1518,8560329696077853819015),(1520,1148555356684542047),(1521,1080943079768596521),(1523,9298239956233342033961),(1524,130857454854342),(1525,959382179284066437),(1526,8855301925678172479529),(1527,77380661380303427791585442),(1528,1950163646374346784),(1529,1080973869852729385),(1530,9297978755151536250903),(1531,77380661294708645384437919),(1533,1396163716931960851),(1534,968373436358566035),(1535,572010485097414688),(1536,1585336894333083680),(1537,77077802650529023699435670),(1538,77078171589914098054824056),(1540,14093884489946423025695),(1541,7674777890300112208007),(1542,9150589481488032718968),(1543,981897982156210240),(1545,1144034165945630846),(1546,1585329197751574560),(1547,999917328266420359),(1548,9187518998432269648040),(1549,4685896368825487982624),(1550,968387732626989206),(1551,1148557009039663292),(1552,1148557009375576286),(1553,9445881522747390484639),(1554,1148557009375445182),(1555,1612345848115683335),(1556,9298163434072474353694),(1557,1697913688528707625),(1558,210015244607582),(1561,1720497661725778023),(1562,108312969494662),(1563,5172638446277990141194655717916862),(1564,1085494518957596873),(1565,1040449725718405270),(1566,9445818463007429746864),(1567,4464580475937112850464),(1568,118207567093831),(1569,1720444883154100286),(1570,76170591758968490734878868),(1571,1148557009375469775),(1572,9445881522748665594029),(1574,72845418376549429549342860),(1576,65894390187793823386845316),(1577,71334962244954524896084132),(1579,8892375605650314944687),(1580,1148557009375109293),(1581,981902380337037398),(1582,261360786008815655985687623694267218993184),(1583,11843278096073809510408),(1584,257511175503540295367743766536),(1585,3837386676580274069545),(1586,77078356138423475190014114),(1587,1724914395572043808),(1588,1589840494832894014),(1589,38387453479834795660148768),(1590,1139547058992291960),(1591,227053312335894),(1592,235851754373152),(1593,8781690634858913194150),(1594,13245230641827243393032),(1595,9150670547930928717944),(1596,13503584176538181550119),(1597,11806488200064943972400),(1598,633901773896662832675353378978),(1599,1747425245675167748),(1600,9408961006405741690977),(1602,122408425186410819356295234),(1603,8228216247351033626654),(1604,8228216240753963761694),(1605,4685981958109129007145),(1606,136905372795105),(1607,1148557009912430780),(1608,9408965499558397796542),(1609,8855446076609772716231),(1610,1396163717401862163),(1611,70126220933327874010955926),(1612,1040449725516660871),(1614,176475777458198),(1615,279807093712985205292776423456),(1616,1040453574143320214),(1617,8560226109437932347527),(1618,1860056469454905366),(1619,70126220951332925597876358),(1620,1044949476249747589),(1622,255035295425001063863829135382),(1623,255035295166715117785609134102),(1624,959382182505652371),(1625,1035941177416278159),(1626,227057674862654),(1627,1080995317645164735),(1628,77380661434356521609445582),(1629,1148557009912176828),(1630,8523395679379461947524),(1631,12953346100),(1632,76473118397796776538341508),(1633,140204444623080),(1636,1144046262788169902),(1638,140202431144134),(1639,9408961004756541432034),(1640,1076488417469587590),(1641,12986944728737324990481),(1642,1585320401457127453),(1643,4219253766397522424581977686638737),(1644,9445746389468392456351),(1645,569517405582639575214889025684),(1646,122060220809399),(1647,1860034479222349855),(1648,1126024166355148978),(1650,1860043277261791305),(1651,7785431311700773118084),(1652,1035950523265114246),(1653,69521167673658758919274630),(1655,1445712109395959849),(1656,75264192600716641195188359),(1657,202866405539872),(1658,34156213156237183216386080),(1660,62870636653085369849487496),(1661,13614192579538177277990),(1664,1085495068713197741),(1665,7084369465202650300469),(1666,12986944724889504325663),(1667,132506990731428),(1669,136905037242564),(1670,118211795796118),(1671,9445818464107209556049),(1672,12618036868861838041110),(1674,136905171460193),(1675,1585320400047841297),(1676,137454457340082),(1677,1153061706366836926),(1678,77380661420845722727334094),(1679,586853704657659565798866616452),(1681,1139543212446990500),(1682,11806425149670295044137),(1683,111225344855152482161532969),(1684,9408663734191356371094),(1685,1148554810351706214),(1686,17181909193),(1687,981901280825409620),(1688,1085485721992159433),(1689,36573843258872980180303901),(1690,136904700715105),(1691,122060489285767),(1692,9445881516149314019487),(1693,9445881516150320652447),(1694,77380661294709194334920854),(1695,8892339564757392293904),(1696,631422264494694302494345109649),(1697,1148557009912447198),(1698,8707908162161353261224),(1700,9445881516149314166943),(1701,1148557009174118590),(1702,1139533865322922080),(1703,711647912471830561),(1704,206716307120201),(1705,9408884439714182586569),(1707,9445746397715132317841),(1708,118211594543254),(1709,905310946343420049),(1710,140204444623049),(1711,2398355985748178763798),(1713,1049463522042986644),(1714,1148557008301441183),(1715,1148557009912316094),(1716,140754200355017),(1717,1585320401457127455),(1718,11806208975237504303121),(1719,17181909233),(1720,1013429776953188487),(1721,140204444549345),(1722,140754200436967),(1723,17181909223),(1724,279800745413397017013308874781),(1725,1013429776952729733),(1726,122060220809351),(1728,11806353092075787255839),(1729,1396185707835744278),(1731,65894242622850078675615876),(1732,3800421130838347161622),(1733,14093884482798926438455),(1734,1080990367828746281),(1735,716158662347915399),(1737,1008928926440472734),(1738,131957436235919),(1739,1540300898059345942),(1740,1148557008704381135),(1741,423386198091161631),(1742,572010483352567839),(1743,77380661380295180246335647),(1745,1585336894332600351),(1746,202868419051582),(1747,1000352269719158940293994381341),(1749,4848070369274782622717381442863238),(1750,8560307176430450016392),(1751,1585320400316342304),(1752,11806208975238779363357),(1753,8892375589155626950792),(1754,8892344050210917433480),(1755,1148557009979580604),(1758,1040455223410417811),(1760,1044945627622998087),(1762,1139538264241643693),(1763,77078245444448234050519202),(1764,118211795820725),(1766,139104932995304),(1768,9482747966750479745108),(1769,1144037465621381278),(1770,9298059812248247607377),(1772,8892402627796626940069),(1773,111225344864159682557190192),(1774,14093884489946423287870),(1775,1008926177124515936),(1779,28253823080),(1781,1860047126223708198),(1782,13909340484717529980969),(1783,4464607518978239553577),(1784,116010960257179),(1785,999917325514866823),(1786,122060220833975),(1787,119687567288493311217205314),(1789,2398346975798534316054),(1792,1134994527406293116),(1793,123151745204276),(1794,1860056472676524126),(1795,981897982156111924),(1796,963883583378350217),(1798,14905446628856175190060),(1799,981897982156128310),(1801,544992733677674534),(1802,1135026966690889852),(1803,9298172442926567202940),(1804,31434358953969869062979592),(1805,1396172513494884393),(1806,1441256888481579040),(1807,1035947774888738918),(1808,188029843726358),(1809,716158662347989127),(1811,1540287703248461831),(1812,89464975227449398050234376),(1813,981897982156013608),(1814,99135754595085519656919108),(1815,1585320400517603357),(1817,1044949476249747601),(1818,1148522919883980959),(1819,591805161882311353947127013526),(1820,1540282755446136851),(1822,59243416400319521383055493),(1827,16711589942),(1828,60150036978055297937506438),(1829,11437553339481809412137),(1830,13909417045358889328681),(1831,77078245444448233312239775),(1832,633902377326244210292368334998),(1833,88512699531280),(1834,1008892638194090080),(1835,905332389907341448),(1836,8855247895680609230900),(1839,71637415024765417651994760),(1840,9408848406517640323168),(1841,906265805156997957200971833399),(1842,111225344837137533896097839),(1843,628946084066479763372562038950),(1844,623994324093648022934819766405),(1845,623994323909180582197724250245),(1847,1139538264241578153),(1848,1116980128896811128),(1849,8191142590481790394518),(1850,9150598490336890331256),(1851,436896996973273119),(1852,9150598493085333971064),(1854,9408956492908697215096),(1855,1139543212379513001),(1856,103372308198005245206929430),(1858,1135039063399112876),(1859,9298240004618699767972),(1860,3023169),(1861,1044962122310926447),(1862,13208377720715449131055),(1863,138553498271829),(1865,1661864000788758560),(1868,623994323909315716578583052420),(1871,1085494517682479270),(1872,9408956494009484279928),(1873,1139534414608760884),(1874,70126184003803232857030790),(1875,5172633491494854327299237135769750),(1877,1144001726661034110),(1878,1585320400987365407),(1880,31133418915284153847521311),(1882,4685981958111478079561),(1883,74962293160180313788874872),(1884,5132024102214232180264296217116804),(1885,38387564232378275183968294),(1887,139104932913377),(1888,111225344864159682556985361),(1891,62871780364728738858016904),(1892,1139547060267761784),(1896,115457101755155197461012511),(1897,864778549764063296),(1898,76775977105068577468563553),(1899,136904633532470),(1902,963883583378350223),(1905,99135754568056224505733137),(1906,1148557006153965730),(1907,1153061709319626942),(1908,139104932864201),(1909,16710631476),(1911,1153045213558153375),(1913,6862963503626974257287),(1919,1044959371854258309),(1920,8560329705973257265287),(1925,77380587593311189900599458),(1926,1139500324043431977),(1929,9372026945722454581353),(1931,1945624865596563550),(1933,981897982156275784),(1936,136352327442496),(1937,77380587593335931865112749),(1940,810742502202318983),(1941,16980582641),(1943,314467903397401870129397424169),(1946,77380661434356521609183406),(1948,77077249176143169047486504),(1949,127558516547717),(1950,75262347457872778935148598),(1951,7084410015749225414812),(1953,5132024102214232180264296217116807),(1954,1044949476249747591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601304 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39fc05d888d03e1 0x6a0f8c02903fa 0x10a423c84070a66 0xf3403e82250a42) (w 0xa408d840a83fb 0x226a08dc1f10076 0x7ea10bc88f0bc6 0xec014811b0612)) (q (w 0x7f41fe411b83e2 0x14dc10b41fb8baa 0x7ec0d285d50412 0xec0f880bb0236) (w 0xeea01dc4eb0052 0x17744d940bb802a 0xbdc01d411b93da 0x104c38b40298052))) (q (q (w 0x244c04a894d1396 0x14a401489d5000e 0x25601487e48077 0x1cd445741f185de) (w 0x14a40f8803a83f7 0x380c1f087ac8077 0x1ad441b8abd0052 0x244c4d280950592)) (q (w 0xec076802913aa 0x85e2a38a0e83e3 0x244a0f8c52903e1 0x91a113c0290a52) (w 0x160c0ff42438052 0x34cc0ca81991172 0x7fe1c786b31262 0x109423d847d16bd)))) (q (q (q (w 0x1dec03883f11442 0x7440f2820f0ff2 0x7bc351869f18a6 0x1c940ff861f17a6) (w 0x2254121838f0526 0x353436886d30d9e 0x1acc1e689870a6e 0x1c11380af03e2)) (q (w 0x14a4014803b13b6 0xec29489d48077 0xcbc6d8403b8052 0x7c608b8ca4815f) (w 0x7fe25584b70029 0x89e32c8f231e7d 0x24c2123c3d90ff1 0xa401d86ab0606))) (q (q (w 0x1940fd403b8a52 0x31ec107821503d6 0x34fc34841fb8bd2 0x27d40fd82810522) (w 0x16a40e88c95077e 0x17b432a8d0706ce 0x275c4c185a10e2e 0x21043c287a90f76)) (q (w 0x17a435a883f0fa2 0x2ac15f824683f7 0x7840ca8c530b5e 0x1b0c1ae823d073a) (w 0x22e4730802f0df2 0x1c94149865f10be 0x1b3c44a81fb13b6 0x14cc6a686d10da6))))) (q (q (q (q (w 0x1684359861f0a6e 0x25400388e90076 0x21043d487bb071e 0x244c2f482430d6a) (w 0x252014c029134a 0xa629480290606 0x2560f283d90b5d 0x16a429486d1000d)) (q (w 0x17c410485a1079a 0x25c2003c0290076 0x1052014c70d0e2a 0xd8454f403b8f92) (w 0x281c1b3856083f7 0x24841b389048487 0xfcc2ff85ce848f 0x9b62698ae084cf))) (q (q (w 0x9c64f986ab1269 0x9c213bc4d309f5 0x9c64a882fb05de 0x2fa2143c291187d) (w 0x19b46ec42a18caa 0xa8e1158437096e 0x2dac46088431b39 0xa96357866f12e6)) (q (w 0x2dac4e88d791181 0x256448f8973113e 0x18fc2d088f0856f 0x24e451386dd1266) (w 0xd943828719127e 0x24cc3758d1485db 0x24b449781ef1702 0x1ab442f82db021e)))) (q (q (q (w 0x24c4511893f05ba 0x1ec45108a3105da 0xbb619a8365141a 0x1b744958b3f0e71) (w 0x3454685863f079a 0x7a40f786211266 0x212453982db0d9a 0x1ecc3dc8a211462)) (q (w 0x1ab449683990f62 0x24cc7108afc85fb 0xc260f481ef05ae 0x74449585e7041d) (w 0x168468585ab079a 0x84c013820e8677 0x1cd419d89330bb6 0x1894706830917f6))) (q (q (w 0x1dfc5a686cd0c42 0x1ed45108a1d1092 0xa4c1cf87b10f66 0x1c0c1468939125e) (w 0x24b417e8367127e 0x24d435b89770d5a 0xc34481830b124a 0x69418388a91592)) (q (w 0x240c56482ed066a 0x1adc1858925061a 0x43c73942fd860e 0x7a402e82e10402) (w 0x18fc2d085cb0b9a 0x28c454286dd0a8e 0xe5c49987b11442 0x24e41b38293150e)))))) (q (q (q (q (q (w 0x1c1438c81b3127e 0xbb445482fd1262 0x24f44818ac9066a 0xc341858885124a) (w 0xbb618382fb0d6e 0x1b8413e827f17a1 0x2bf42e6863f16ea 0x360c576810f03d2)) (q (w 0x168438281b31412 0x1abc4ef88c113d6 0x386c518866f0d6e 0xa4c1cb87b11442) (w 0x31aa13fc2ed1086 0x2e042e685470c7e 0x360c576810f03d2 0x66438289c31412))) (q (q (w 0x27ac4e885a10d62 0x28b435b889f13be 0x210c1cb87b11442 0x288470d827f0d5e) (w 0x210c14983970f62 0x1c64500427f85da 0xbb413f86af13be 0xc26357891e84ff)) (q (w 0x9fe176830d04fe 0x1adc1768d730b8d 0xbb413f836714a2 0x9fe17682fb171a) (w 0x26c419dc5e71bb5 0x27ac68a8c190c7e 0x1edc510882d1c36 0xa4c1b28a0d0f62)))) (q (q (q (w 0x227c5b588c1056e 0x2e3442186af123e 0x1b6418682fb05da 0xc2c13f858b0e46) (w 0x9fc176830b054a 0xade0d38596854b 0x17342e5805d0401 0xd2637f8cb8867b)) (q (w 0xd2e4b1800712c9 0x1db21bace891a4d 0x256a1d8c94905de 0xed64ba88c31416) (w 0xf0e4968025125d 0xfae00380250fad 0x265a1fec3ed09f5 0x120c349440b8d52))) (q (q (w 0xff62b583fc881b 0x34ba207cca90775 0x174a219cc5b004a 0x100a21ec4fb0d3e) (w 0x255a221c4790036 0x1aa449d44898d52 0x13b60338e188973 0x13be496830b1379)) (q (w 0xc2c27784b90d62 0x15ac6ab44ef8a52 0x13be17f84ee8a8b 0x20122b0c6a90ed9) (w 0x14442c445858d62 0x38b2288c50109fe 0xd9c6af458d8bb2 0x170e3578a048b6b))))) (q (q (q (q (w 0x24ea118c56d0461 0x1ec49545d19dd6 0x1744f845dd90c6 0x14ac18e45e392da) (w 0xeec27d431d8a1e 0x1c646bb460f8772 0x11242bf818c8c3f 0xa34290838d02ca)) (q (w 0x8b41ac86a90fae 0x116c1db82390466 0x1a9c3ee44498252 0x112622483510c4f) (w 0x1a9c3ee8f0d0d69 0x67c1cc87b51072 0x19263e283b706ca 0xd644108f0d050d))) (q (q (w 0x11240ca8179035e 0xedc11c822d064a 0x1aa43eb41798fb6 0x19240bc88b0850f) (w 0x1f6c3e287e3064a 0x944a441798fea 0x129432844499296 0x1e4440d862a8c93)) (q (w 0x193657f83988c57 0x16b2328c32f1b39 0xcc46ce465d8bde 0x19c57982148cdb) (w 0xcc41cb46718522 0x176c67d833a8ceb 0x9400389b68d1f 0x15f42bb8e068d9f)))) (q (q (q (w 0x24bc00383c28da7 0x1b9e300873e8db7 0x6418386af1009 0x23f438bc01d0026) (w 0x19043f0860d1b9a 0x1cae00c8013003a 0x16b42d583cb0c79 0x73c0e4822d14ba)) (q (w 0x1fda39ccd5d0c0e 0xc3417d8aaf0e56 0x73c00c8013003a 0x386a395c7391202) (w 0x1fd43fb8367060a 0xc3417d87c5155e 0x4c00e87db039e 0x1ce4480872b0032))) (q (q (w 0x1cae35788fc860b 0x8b436485ef1d0d 0x23f239fc1cf0392 0x23b4695873f1732) (w 0x1d2e66885008e83 0x29742c081291a86 0x1dbe3008f348edb 0x297437d876d0716)) (q (w 0xbec18282390466 0xe2e3a085b30032 0x1ec43008d2511e9 0xcc41b283791442) (w 0x1a6c3a586f08edb 0x22945668a2f0b02 0x1f1427586b70eda 0x1fd41838805061a))))))) (q (q (q (q (q (q (w 0x7400c801305f6 0x16ac6618e848e97 0xe2c47e874b0b5a 0x1f143fa874103de) (w 0x724116830d05f6 0x4c00e87db039e 0x1fd21c5c3050032 0x4c00e874185f6)) (q (w 0x3b5457e474b8032 0x10c23b6c2330396 0x1fdc3208e1b01d6 0x4c00e84a10eda) (w 0x179c48083670032 0x2e942df40eb91ea 0x1e04407882d0426 0x19040f78e1b0f4a))) (q (q (w 0x23a43878d770fee 0x23d42f3829301d6 0x1f143a5890106ce 0x7400c8013061a) (w 0xe2c38b88fd1e56 0x743ed83050faa 0x1caa075c0190026 0x72430085ab0c5a)) (q (w 0x23e41838805039e 0xc1600e80130032 0x1f121c5c30d11f1 0x1d2c1b3838b1916) (w 0x7400980190fb6 0xe2e47c830511ea 0x19d447e82171a85 0x1f541f085bf0c7e)))) (q (q (q (w 0x203c59587b10e72 0x386c3d287a71442 0xe2c3ef80eb11ca 0x7bc47c8307100a) (w 0x743ed82930bb6 0xc1447a80190026 0x85e37d8f3481d7 0x8cc075835d0e56)) (q (w 0xe2c3ef85b3060a 0x7447c8307100a 0x231a075c0190026 0x1d0447c80eb061a) (w 0x74009801911f2 0x2bf452e8e6681d7 0x23b439f88fd0bde 0x72c47c830501d6))) (q (q (w 0x341a075c233039e 0xb743fa41cb8c5a 0xfac35388fc839f 0xc160cf86188467) (w 0x8ca1c5c56d11e5 0x3ac009801d0032 0x37d467484fe8467 0xd6230cc4d3025e)) (q (w 0x5e447485290a56 0x2f4c18182d305de 0x134c35588cb11a2 0x7240e6822d0fae) (w 0x4c00e87e30472 0x18dc2d741798032 0x73635d8db68393 0x644242848b1805))))) (q (q (q (q (w 0x8cc3548178845b 0x68c66940eb81d6 0x741858b4682f3 0x8ce07580190026) (w 0x32fa11cc4790805 0x376a119c0eb0466 0x352c39343599d26 0x1a9c4cb47178dee)) (q (w 0x1ce632088ea8e57 0x13e2dd804f0b71 0x1faa39fc56d1701 0x35cc5ba474186e2) (w 0x1d2e2f78afd0b9a 0x1fda3b6c6c11a39 0x18fc32081e90ba6 0x4e43fa86dd05c2))) (q (q (w 0xee41de8503021e 0x2aea3bcc2330776 0x8cc30747878252 0x1ebe2b6860e8f3f) (w 0x43c0978b3d0fe9 0x151c2b687df09fe 0x8cc1dd83b90f3e 0xeec1dc84fe8f7f)) (q (w 0x67c56687d58466 0x10fc22287bf1bbe 0x1efe27582330872 0x1fd4458813909fd) (w 0xee43ef836706d6 0x1f8e3df82330776 0x22c456685810a05 0x1fae275819f0fcb)))) (q (q (q (w 0x9dc3ee86ad0fad 0x1fac6ef856d0462 0x11143df835d0fc6 0xeec21c843f0772) (w 0x8cc3d747bf8466 0x43c09781ce8f5f 0x151c42085030f52 0xc344cb89e31aa2)) (q (w 0x1f1411983bb0772 0x377c3df839d0526 0x111421c843f0f5e 0x184452e47e38466) (w 0x1f143f18f1b0816 0x10fc3df839d0526 0x1f8e11984450872 0x2f54010832f1009))) (q (q (w 0xedc3f187d70a6e 0x8611987bf0732 0x13fc08782e5039d 0xeec1dc83bd0d4a) (w 0x1ec451086bb0466 0x86421440218042 0x1f143fb8af904ce 0x17542f285d71e36)) (q (w 0x11141de86b51aa2 0x10e421f83b9076e 0x4bc27f42198466 0xb9611983bb0772) (w 0xe643d88a21039d 0x14ea0e7c10f0662 0x843d783b717aa 0x1ebe1198439088a)))))) (q (q (q (q (q (w 0x13fc09781cf09fd 0xeec1dc87af100a 0x8cc01087dd0f7e 0x160409485028043) (w 0x1fd41b287e4839f 0x13ac1dd83b905ca 0x189a010c0210466 0xb9635487d70a52)) (q (w 0xe74149830d0f89 0xb944228ca50f62 0x4a409785890fea 0xeec1dc84ff021e) (w 0x10e401087df0f7e 0x1e7c1198445087e 0xdac56684fe85cb 0xee401087df05ca))) (q (q (w 0x8627582330776 0x4bc56683710fe9 0x19aa172c7d509d6 0x16262e785cb04f2) (w 0x1e7e3ec87c1009d 0x303a3d7c7a91e2d 0x111421f802105ea 0x1b7a17ac2330872)) (q (w 0x13fc08787bf90d6 0x1fd417283bb0772 0x162217ac23305ea 0x183a3eac7f70bde) (w 0xbd611982f50a8e 0xa1a395c7dd0e56 0x1cac17a89970a52 0x1de42ea8084850f)))) (q (q (q (w 0x190445887f70b96 0x1b742a385590c7e 0xb941dc83bd0dbe 0xbd44cb82871bbe) (w 0x8cc222843f0872 0x175c2c487f6810b 0xee41de866f0baa 0x265c36c8233087e)) (q (w 0x28c4042428785ea 0xbd44cb86b5106e 0xc2c6074085850e 0x10e4222843f0042) (w 0x6d441040218466 0x123c25084a71e36 0x10fc1dc83b7088a 0x102a0dac2330872))) (q (q (w 0xce410c42878042 0x6d401089970a8e 0x2143ef856d1bbe 0x8cc2228439087e) (w 0x1f72010c2870fae 0x8427d40858d5a 0x8611983bb0772 0x5fa0dac5fb194d)) (q (w 0x181c58a4219811e 0x19bc3538845050f 0x1b2414342e5877a 0xedc21c83bd0cde) (w 0x181c66043398466 0xedc1de83390fba 0x2d1c11982070592 0x10e421f84451e36))))) (q (q (q (q (w 0x1f472b43398466 0x1f1478d83b9076e 0x111421c843f0672 0xedc17243398466) (w 0x10e421f84451e36 0x10ca172c6c90466 0xedc17287dd17a6 0x10fc22280210776)) (q (w 0xce440282330872 0xedc1dd8bd285cb 0x10cc04243398466 0x10fc01083390fae) (w 0x21611984450872 0x92c12843398b0a 0x14a435787dc84a3 0xce43eb8085100a))) (q (q (w 0x1f7c75a87d48b0b 0x316c1dc83bd0cde 0x10fc2c28ddf0042 0xb9411984450872) (w 0xedc36485fc85cb 0xce43eb85850776 0xce611984450872 0x85c11a82fb058d)) (q (w 0x17bc68e85870f2a 0x1aec37d8cc10d4a 0x161417283390fba 0xef43378085061a) (w 0x10fc01083bb076e 0x189a042c233088a 0x316c042899707d6 0x111421f84390042)))) (q (q (q (w 0x6cc05540218466 0x15ac6be40858ae6 0x943568a0485cb 0xfae3608ce08673) (w 0x2c5221cc3391381 0x109a222c42315ca 0x95c22b81e7006e 0x13a2213cb150b52)) (q (w 0xa641de4585820e 0x1a7c27e8d7d0246 0x1ecc42486cc8533 0x175e0d38a8a8b0f) (w 0x189e148819d073d 0x2022150c3f90541 0x1cae115824b04ae 0x1e0419a87b71775))) (q (q (w 0x1e5656a8a068ef3 0x2daa3eac5ef13d9 0x235a3ecc6af1776 0x180439547df879a) (w 0x32c23f80c08e57 0x1f963578b6a8fc7 0x2ea43efc7df15ad 0xf8408e47eb9366)) (q (w 0xb3406685bd184e 0xcbc4718a08819b 0x2ecc35c411d8662 0x1abc50486d70d36) (w 0x4740e882cd01c6 0xb240f3825704a6 0x1d0a08ec30b12ea 0x1cac50185bd8526)))))))) (q (q (q (q (q (q (q (w 0x7bc08e879b0f02 0x24840e88d7713da 0xb240f3830b12ea 0x33407187ea823b) (w 0x24840f782c9059a 0x33419788e2819b 0xb7c1bc8e0d0e6e 0x1e645108abd05b6)) (q (w 0x176c107877d0ef6 0x27ec50187230526 0x33649081ef12ea 0x53406080f70099) (w 0x19bc3f2404d835e 0x3362c580cd0e57 0x382439bc57910d1 0x2f3c71b8ca7133e))) (q (q (w 0x52e1e685a10296 0xbec71b872b0cd5 0x20b419d87e48e57 0x228419785d70f6e) (w 0x21ec148872b0356 0x25d4490814b009a 0x345431f86b705f6 0xd62026c3cd1366)) (q (w 0x2dac1acc2930bce 0x1cae0cf895f0d5e 0x1cac4618eab0099 0x342c31f83cd1366) (w 0x47406689ed1a2a 0x8fc125825704aa 0xb240e881e70456 0x256c18589751242)))) (q (q (q (w 0x2e742eb404d85f6 0x21ec19780cd8946 0x6540d581af1142 0x2d4c12789ec823b) (w 0x92e5108a1d09e6 0x1f64250833116d5 0x92c3d887fb0b32 0x23bc00a424b958a)) (q (w 0x21ec29b85350e46 0x25d40d281a71142 0x47452d424f8b16 0x1154266424b8496) (w 0x10b41f781ff063e 0x92c4d984291d4a 0x162c4ba86b7049e 0x1a7c00782fb12b6))) (q (q (w 0x13a426989d309aa 0xf845b9424b820e 0x43c3ea824f83de 0x1ae45d4811d029a) (w 0xbec4ad89210496 0x41c27484d313a6 0x2bc450411d92ea 0x288450487b10a6e)) (q (w 0x230c4af885f0d5e 0x13a426989d3023a 0x41c01b8043007a 0x25d417d895b009a) (w 0x14a44f040378616 0x256a01bca51006e 0xa4c33a404d85f6 0xc3401b8a06823b))))) (q (q (q (q (w 0x1042744037940e 0x1e52125c4d30086 0x282201bc9c5006e 0x1e8218fc6a70a52) (w 0x26cc2f4892103ba 0x304c6988f12899b 0x24fc290853303ba 0x133435386ab1412)) (q (w 0x133601b89c50d6a 0x19d601b86ab1539 0x110a395c9c50ec6 0x1d0e2cf851b0a4e) (w 0xc7e4e2831f006d 0x15341ce8265153d 0x22841b283290666 0xed44f6811b1186))) (q (q (w 0x32f40d781b912b6 0x12642a3887b1bea 0x16642c9846b0946 0x20fc3dd8abd14e6) (w 0x6542668841106e 0x26744fd8901029a 0x134c2748043163e 0x19d409889751366)) (q (w 0x278401b89c50e56 0x14242684131863e 0xf743488501090e 0x10541408a03091e) (w 0x1f4410a898f0832 0x1334420883f0f0a 0x2ecc06e81d11242 0x10c58f85a7077e)))) (q (q (q (w 0x19d44d984d309d2 0xc7c4f089c50e56 0x4c4110813100c2 0x1424240899e8263) (w 0x46c110ccbd09fe 0x13a40218b1f0262 0x271426980371202 0x88208dc6750e56)) (q (w 0x121c27d413189a6 0x1a9c50442218b96 0x120c243850084cb 0x1044620858e863f) (w 0x10567808ca6876b 0x5fa235c3f91631 0x32c2266c0d101ae 0x189436644d189ae))) (q (q (w 0x1c1324337866e 0xdc4e2811b13a6 0xcd40d0839e806f 0x9962d0865c8237) (w 0x161232ec579133d 0xf6471e4585879e 0xd6e2d0835a8ceb 0x3c03b85b7080d)) (q (w 0x1cae50c81e68b6f 0x247c0f78b3909ed 0x13de1f081170ac6 0x1e3a2b1c19d1ad9) (w 0x13fa3bec471190a 0x69c2ee478f8246 0x31441f680148f2b 0x201416281f68f43)))))) (q (q (q (q (q (w 0x2e6c0fc8e6f04ce 0x175472c83c50b42 0x16406d840e83ef 0x162418f822108fa) (w 0xfcc68a85a115fa 0x175433788cb00b3 0x176c53e40db9276 0x1c3c49880db1266)) (q (w 0x7dc49d86b914ba 0x36e2ea866f0786 0x142423d84551c0d 0x7e6068876283ef) (w 0x3182133c367150d 0xd7443180670342 0x146c7038d1b0962 0x2b04696892b0a4e))) (q (q (w 0xa4c2ed8267127e 0xb166bb893303de 0x167c257851b1c0d 0xb1449c8527165a) (w 0x6cc364897905da 0x14ac3598a7d110a 0x14a449e8ac91dd6 0xcac36581d8858b)) (q (w 0x1b34013824507d2 0x1e144248213041e 0x349c41988290f52 0x9162ed81ef0526) (w 0x7643b98e8d0e65 0x2af4109820f004e 0xa4c41988270f0a 0x381a1e2c5db03de)))) (q (q (q (w 0xb82207c4bd0962 0x6741c8809f0092 0x28843ac80b9016a 0x21c107877b0f06) (w 0xe44134404983b2 0x28843ac8e1b06ca 0x84c000877b0f06 0x103c43180670092)) (q (w 0x1d343b98d2d1256 0x14143ad87330ea2 0x10c415886430c8a 0x24d4493832b078a) (w 0x123c2ed81ef0526 0x22a431f88d48003 0xe5c313843106ba 0x1e043c287b71066))) (q (q (w 0x12614980670426 0x124431851f081d 0x99c49f8d2d1256 0x91431186250002) (w 0xa4c0b38935091e 0x35dc49985db03de 0x15c45cf893e8003 0x151c5158e0706ca)) (q (w 0x42cf852f0a3e 0x35dc49981ef0bb6 0x60dd82fb1246 0x1ec41cb804992f2) (w 0xc3448182931442 0x3472043c6011272 0x1a6c5148cd107f6 0x43c2b684fd0a02))))) (q (q (q (q (w 0x21c5bb82e1125e 0xc3448181ef06ca 0x35dc49982fb1246 0x1db2043c6070c02) (w 0x115400085430882 0x22a42ba82c51582 0xc344818d77010e 0x636486011272)) (q (w 0x449f804904cd 0x248c18689030526 0x24e46bb893305f6 0x635985d10c02) (w 0xf0a024c6b30ba1 0x21e000893d0a52 0x28dc2cf82390a01 0x3a8c49e40b58ad6))) (q (q (w 0x218c0338bca8173 0xe2c0ca81bf127e 0x24ac499831f016a 0x2eaa05ac9390526) (w 0xd9443182e100ce 0x4a40a188a90a8a 0x21c05c80b5021e 0x449e80490526)) (q (w 0x180430389391256 0xc3448181ef0baa 0x35dc49982fb1246 0x392c53e40018d72) (w 0xd9c51388590f52 0x24fc38c89390d66 0x438e89250e0a 0x147c70340879592)))) (q (q (q (w 0x33c465383f90a5e 0x17bc17d85a1061a 0x1c3c043893305da 0x8ac19e40b58002) (w 0x16ac241863d0173 0x2c541e88c350802 0x442d0841500b6 0x1332122c52f03b3)) (q (w 0x16ac22e81c504b6 0x201406b872b04ca 0x10540a0805b048a 0xbec2d0830d0e32) (w 0x24cc17681bb0bde 0x2d4000870f010e 0x107429583da81af 0x1622122cbcf194e))) (q (q (w 0xfdc19e842b08fa 0x3cc1ed88050766 0x2c54122814d0206 0x168418687050e32) (w 0xbb40dd85ef05f6 0x438780871266 0x8ac3a5424581ae 0x11742008d4500ba)) (q (w 0x10dc2d085ef0796 0x96c68f8d0a84b7 0x1c6412284370b12 0x17bc18680010e0a) (w 0x2d404389330b42 0x3fc79d814c816b 0xbb40dd80d7016a 0x21c49985ef0b42))))))) (q (q (q (q (q (q (w 0x532000c0010e1e 0x161c08d408781fe 0x4b40918804816b 0x105402d880481af) (w 0xbb2122c69f09ae 0x99e290825b8a46 0x91420a8ad715c5 0x35c68a85ef0b42)) (q (w 0xc3400089311302 0x2b4a134cae1048b 0x120c703840107aa 0x134c26a841505c6) (w 0xbec0a282690d3e 0x3c18680011262 0x2c842ca4245848a 0x9162f7824484d3))) (q (q (w 0x350c2bd85831521 0x1a3c758863f1152 0x242c0f782930942 0x24c43038a7d1256) (w 0x24cc359800114ba 0xb1649e86fb1aee 0x359c77385771521 0xdd2176c93d0df6)) (q (w 0x67c53f839d0c42 0x24c4454821d0942 0x417d828d0a6e 0xd7477289250526) (w 0x24e4481892b05da 0x18042f786090c0e 0x1bec35c85d51196 0x89c5e342ed927a)))) (q (q (q (w 0x249416289390c02 0x14dc5498ee71dca 0x24f437d86bb1196 0x248a113c2ed125e) (w 0xe6a113c22705f6 0x347449582930a8e 0x16c430086071272 0x249421b845b1a16)) (q (w 0xbb61498cf4858b 0x350c5bc85810209 0x17bc33441058df6 0x14f422086b90c02) (w 0x240a162c58b058a 0xd74162832b861a 0x41419286fb0d76 0x2b2416a81670e5a))) (q (q (w 0x24f411383c3191e 0x342c3b785b0820b 0x3b9c2bb8e0708b6 0x1bec39681051ace) (w 0x24f464782270786 0x122082c30b02ce 0x350a082c105034a 0x1494703857d0cca)) (q (w 0x41444285390686 0x89c1e188cb191e 0x17640bd4105927a 0x1a42cc89331002) (w 0x5ee25085251c0e 0x11042858d19196d 0x22a40cf817b0a7a 0x249411e8bf70636))))) (q (q (q (q (w 0x350c772863f04fa 0x18dc31c86d31ace 0x232c310862d1486 0x162c49586fb0d76) (w 0x24f411383c316c6 0xc5c13e823c82f7 0x3cd2162cd671a86 0x1bec41d8f3f1ade)) (q (w 0x1b4c22d8d0b0a72 0x323c0828253058a 0x24f411383c31196 0xc2c396431b82f6) (w 0xb1436985390636 0x5ec647810504a6 0x24f411383c31196 0x5ee0008930820b))) (q (q (w 0x14947034105820a 0x31ac149832a844f 0xdac3038059128a 0xf0c3e989391196) (w 0x156449e892b09be 0x34b2129c105127e 0xc6e49e82c58e22 0xc6c492819f04a5)) (q (w 0x4a427f42539256 0xc6e1f98aaf0d3e 0x28c418d8a271265 0xb541b3839d0f62) (w 0xa4c1038105127e 0x24f41e187d31272 0x1f042a58a9686eb 0x10c424e8495009e)))) (q (q (q (w 0x1edc55e8a31105a 0x9449a89270f62 0x137c3e9893901b6 0x41449f893d1256) (w 0xf7455982ea809f 0xe462dd85b903d2 0x1274124877d152d 0x2af441384310cee)) (q (w 0xd7449a89270722 0x24fc06d8ac306c2 0x24e41498105073e 0xe4649e83c30fa6) (w 0x19dc24e82490c55 0xe4442a882d0862 0xd841b4804f073e 0x24d449989451586))) (q (q (w 0x24e414980db127e 0x4141ba89230272 0x94c454892b0fa6 0x13e49e84df0786) (w 0x232c02785fb00b1 0x137c1e187d3020a 0x11da027c93d1256 0x11a43cf413986ce)) (q (w 0x32d43fd4249982a 0x4e41b38bff0492 0x24d44938933128a 0x1f4c49c80db004a) (w 0x41449f82f91246 0x137c495804f1206 0x240c3088059127a 0x1f4c08288cb009e)))))) (q (q (q (q (q (w 0x24f449584df0786 0x305c2a38b9e809f 0xd9c49982f503de 0xc6c48180f301fe) (w 0xc340948adb1246 0x69c44282fb10c6 0x24fc0278195034a 0x1f4c082893901b6)) (q (w 0x24f449584df0786 0x2492027c2531152 0x24ac49e804f058a 0x13c7748930809f) (w 0x2e02027c92b127a 0x1544454892f0252 0x176c5cf88eb0a8e 0xd9c49c89450526))) (q (q (w 0x24cc0f780011262 0x41449f893d1e56 0x2494481804f125a 0x34d463540599592) (w 0x154429b8885034a 0x24c45648367125a 0xa4c082893f0002 0x24f402780471272)) (q (w 0x30ec0a0824481b7 0x249402c80db125e 0x240c027892d1256 0x24e2027c30d0616) (w 0x41449f8eb51e56 0x213202cc04f127a 0xd9c49c85e70526 0x3bac31f870d1592)))) (q (q (q (w 0x1644998d151aee 0x24fc2a8804f1206 0x166186893d020a 0x32f409b81330c1d) (w 0x3ce083826c81b7 0x1284218413381ae 0x24cc2f08939128a 0x926795893c8273)) (q (w 0x24e44a284a105d9 0x240c49985e10492 0x694082893f061a 0x2214027830b124a) (w 0x94e69a8cf48493 0x24e42f384a10526 0x24940d28249008e 0x13c49e88850616))) (q (q (w 0x94a124c30d1206 0x128418689030bce 0x342a129c04f1272 0xed41df8d770da2) (w 0x20ac41887cd14e6 0x22a40948d350862 0x24bc49e8253033e 0x13c25085e700b2)) (q (w 0xc3448189390526 0x195429c822684a7 0x24f412482531a2a 0x27f456440498092) (w 0x24bc094850107ba 0x12449985e100b2 0x166027830d1206 0x2b2402c854704bd))))) (q (q (q (q (w 0x209c4758abd1152 0x24e44a281390526 0x13c18689031e56 0x24940248933127a) (w 0x5ec082893f0616 0x13ec11c859e8093 0x24e2027c56b05ca 0x35dc49940599ade)) (q (w 0x4e6353893c820b 0x24ea0bdc6ad0091 0x5ec49d42278616 0x94e5ca89388493) (w 0x24ea162caa90091 0x1972176c9310002 0x43436e42f58afe 0x173402e87f0821b))) (q (q (w 0x1b6c09c42f98b96 0xa7c41d8f0a8637 0x13f428986a4853f 0x1a92068c0d101aa) (w 0x13a4286813101b2 0x3462d084d301a2 0x267c06ac62f17b5 0x4c6549813881b3)) (q (w 0x13fa1b4c01101a1 0xdd640283ff01ae 0x100a1c8c6d309f9 0x8e21cdcccd1a6e) (w 0x4465e85010842 0x55c2a043b5802e 0xf0e20d818b02be 0x24fc64080690991)))) (q (q (q (w 0x1fec4858a310b8a 0x123c0cf8ead1612 0x89c492845503ee 0xf16498892b1276) (w 0x2fc03583c31009 0x11540fb80bd00e6 0x2fe34f85fc817b 0xefc48585f505c6)) (q (w 0x12436489931612 0x69c498892b1276 0x132c220847d0a76 0x115424788630572) (w 0x1b244988227124a 0x22a21e1c93b0092 0x1841e180bd078a 0xf0e49d80490d92))) (q (q (w 0x201446580d70769 0x24fa1dac06b00e6 0x24e451886530b8a 0x179c3fd89331a2a) (w 0x24bc1e18ead0bc2 0x24ec1138925076a 0x240c498892b03ee 0x2f445486a700f2)) (q (w 0x3cc2b04079927a 0x1b6c0fb850101ae 0x2a4c2b043b588f2 0x178c20043b5876a) (w 0x106c0c543c392da 0x5de0dc808902ee 0x4e21e2ca291435 0xbb61768139876a))))))))) (q (q (q (q (q (q (q (q (w 0xed623e84790789 0x35dc35c86011a39 0x24ec220850d078b 0x2aa21eac1f70272) (w 0x362c56443fb8a46 0x22a2201c7fb1462 0x21a449181291652 0x1664201892f19ba)) (q (w 0x10760948868881f 0x103c0d283fb1109 0x123c28583d5127e 0x24ec02482ed03ee) (w 0xf5609c8227124a 0xf6449f8a290bf9 0xa04499890b1722 0x30453e841b048a))) (q (q (w 0x12b40bb8939029a 0x24d449384b3017a 0x381c23f847d03ee 0x14ec17d89230206) (w 0x162c1ea85410356 0x124364845505da 0x29f205ec1391276 0x24fc68d835d056a)) (q (w 0x249440384030f76 0xbb41ea8e07044e 0x166409c893b08aa 0x89c492848f034e) (w 0x22a20bbc13905da 0x5dc43180bd1cee 0xbec4918227124a 0x2f609c893b05da)))) (q (q (q (w 0x7dc05e8277125d 0x1b24176858b0a76 0x11e409c893b0092 0x2f622a83d51c0e) (w 0x24ea0bbc63117b5 0xf56491813905f6 0x100e2a88b271b15 0x381a207ce35031d)) (q (w 0x4e449d804907f6 0x99c29f43fb88aa 0x1b2422a8e0707f6 0x24ec02482ed0b16) (w 0xa1a133c0bd0272 0x40c56b83cd0d3e 0x1e8c33780490d92 0x115413384410a76))) (q (q (w 0x12436482ed0b16 0x24ca143c1391276 0x534087824516a6 0x28740dc810300f2) (w 0x24ac15c85990ff6 0x1e8c247866f050e 0x162c13384410a76 0x124364845505da)) (q (w 0x24fa143c1391276 0xbb424787030806 0x4e411389251276 0x2fa15cc3d5017a) (w 0x1adc20d8a5307b2 0x12b40818079029a 0x69c0cf88631152 0xae449c8287032a))))) (q (q (q (q (w 0x99c22087a30a76 0x1b24113892508aa 0x162c09c893b0092 0x14ea03cc0bd05da) (w 0x1154220847904ee 0x92412d892c817f 0x1e449780bf1c0e 0x1b24176858b017a)) (q (w 0x115409c893b0092 0x1c5414f407983ee 0x2fe3808bac817b 0x16842f882790b9d) (w 0x4e6333866b07e6 0x339a0fbc56d0691 0x15f4610424980ee 0x17b4150425b8cb2))) (q (q (w 0x9ae13586de84cf 0x11b2143c06b1685 0x1e4111429f86e2 0x88e49583f500e2) (w 0x1c1a150c10717d5 0x35e06b813f0072 0x3dc3838509133d 0x13fc6ac8055100a)) (q (w 0x35c2698b810542 0x134c6ac813081af 0x2a3c55341318266 0x2e5449f413f910a) (w 0xae6098893b0543 0x54415884310655 0x20b40b9833702a6 0x1ff4400876b1092)))) (q (q (q (w 0x17642508595100e 0x24cc11182b91272 0x3dc1ba83b9066a 0x3740718107151e) (w 0x297c1c8819f0896 0x13ac4658927127e 0x2e042a384ff09be 0x449884d30266)) (q (w 0x89c492893b0092 0x97c08241538262 0x1c8c17d892314fa 0x2e042a386c91272) (w 0x89c49280010266 0x24ec02481530db2 0x4fc6e941058262 0xbf46b7417389be))) (q (q (w 0x54c36c810502e6 0x2e040008d591262 0x4cc098893b0092 0x35aa06bc4d301ae) (w 0xad2082c5591642 0xd9c534413186ce 0x3240dc80968267 0x117c1ed4097818a)) (q (w 0xc3448f403f807e 0xc5c12687f282a7 0x88e2f486b482e7 0x93639988170c51) (w 0xac61648365172d 0x1ec4510885f172d 0xae4158839c8573 0x280448f82930592)))))) (q (q (q (q (q (w 0x120464842b1800e 0x20d44e842ed8802 0xd2635689c0866f 0x1f821bac6a9140d) (w 0x1aa44ff40218042 0xf5626c8b328723 0x79400a83d70391 0xfee35389728393)) (q (w 0xb4a201c6a7123d 0x25c21a7c1e1069e 0xfac00d43fb87f6 0x1aa448743eb8cbe) (w 0x108635489628837 0x112e48780251221 0x2fb2234c1e1126d 0x67445c447797c6))) (q (q (w 0x267c2d4419d90e2 0x12f635789d0893b 0x2802265c6af1361 0xce44e744cd8d5e) (w 0x944e745059382 0x1ac44e0450b9382 0x127437182648a1b 0x144e2f785a1133e)) (q (w 0x117e232845f1a15 0xfdc1e58e5f1a15 0x11962d085ef179e 0x41e07b8107087d) (w 0x147e28d85271c55 0xcd4198813f1151 0x5de1e681768a5f 0x10a229dc5b703cd)))) (q (q (q (w 0xee41db80210bee 0x12de25b842c8a7f 0x18b45ed88fb0395 0xd6e2f7835a8a87) (w 0x151631686030b55 0x21122a5c1e105a5 0xce22c3c51b0a4e 0x1c2c6a443398d52)) (q (w 0x173e29487c28b77 0x35d22e8c5291a99 0x15e420e45f78e06 0x6de0db87bc883b) (w 0x3122104c60b0411 0x136c3c745798dfa 0xed62be83b48c13 0x8b20ebc70103ad))) (q (q (w 0x42c33a422d8b06 0x8861fc82208c1f 0x2d5a126c6150499 0x8cc72846118c2e) (w 0x5ae301816a8c2b 0x1d2a0fec20903f9 0xcd405a42098b42 0x188e6ac8cda816b)) (q (w 0xd5a066c1a70199 0x65c040421d843a 0x65e2f3828a8103 0x2802145c2070c91) (w 0x3521abc91f0bca 0x9bc19e40d58796 0x3c2137c6910b9a 0x2fba078c7090d82))))) (q (q (q (q (w 0x12bc24645cd870a 0x189e00a80208c4b 0x18a64d885e9123d 0xa7a315c7091581) (w 0x1abc4f5429f8ab2 0xc4618882dc8c63 0x190e2d085f114e1 0x9ba322c56d1af9)) (q (w 0x172c0f281dd02b6 0x17b45ed8d070b42 0x7763008c8c82b7 0x2eba137c1a11ad9) (w 0x1c4dc45cb88aa 0x1aa44f44649804a 0x8bc11a82b28cbb 0x247c003890e8567))) (q (q (w 0x149c2878e148ccb 0x6cc384818d1316 0x23dc4ac46678aea 0x24233ac10f024e) (w 0x3852365c57b0356 0x2b045a586c108aa 0xd741b386731412 0x174c4f546d38366)) (q (w 0x54c23e84791c36 0x1a6634c86c11c2a 0x1a64378847d0789 0x7a42ba8ac108aa) (w 0x1221e2c6d305b6 0x4403f4699860e 0x41c0c5814d063a 0x11fc2588673010a)))) (q (q (q (w 0x385c2cd84551c2a 0xc3447e81b30a36 0x2f9c13b8336863b 0x227c25784b108f2) (w 0x115428d852b1c2a 0xbec4ac88c10b36 0x24f4185897302a6 0x18346464337860e)) (q (w 0x50c19b859e8b37 0x15b43828b81051a 0xed42cf46739742 0x19ce33986988da7) (w 0x27aa36dc7051a59 0x285441a46df9aee 0x2302371c89f037e 0x1c562a385751b36))) (q (q (w 0x1c545048a3b1181 0x1c7635886988e2b 0x385438e85271385 0x15a638a85690ae6) (w 0x280238ac4611a15 0x149c3208e15095e 0x203c28d859f0b7e 0x386c46087a50366)) (q (w 0x7bc2f083e109ee 0x162c13f8d7713d6 0xd9c2b48153040e 0x363a27bc9c30a56) (w 0xc1c5b84569979e 0xf1227bc4f70e57 0x54c42f88c10cea 0x14ac18e43c58e0a))))))) (q (q (q (q (q (q (w 0x1a645d0831d9582 0x13a431f8a288ceb 0xf844e185bf07b2 0x26c40a085d50e56) (w 0x47c3ee8d2d1ae6 0x7bc2ba8675024a 0xf143d2880f02a6 0xf162938e148283)) (q (w 0x16fe2cf85710ace 0x1b7a33ac3370286 0x256418589730282 0x1cac4e182fb0cea) (w 0x16fa0a0c67313a2 0xcde0a0831d066e 0x25cc19b81bb0dc5 0xc744ac830b1182))) (q (q (w 0x274434c815305f6 0x270a0a0c1410ce6 0xf120a0c1410e56 0x336439589c30a36) (w 0x11e470a41538366 0x1e1c20e85cb175e 0x13dc4b941bb8366 0x26c417d830b12b2)) (q (w 0x6ec4e881411412 0xbec4ac415382a6 0x25645fa8a168377 0x27445db82fb1182) (w 0x5060a981411412 0x11ac02781431ab1 0x181c28d85271c2a 0x2e840a084d30d72)))) (q (q (q (w 0x4ca027c307127a 0x54e2ed814183de 0x9fa043c077010d 0x292438e89c30a56) (w 0x1622027c58b009e 0x9b44e1431d8802 0x9b60278a050d52 0xcde35487631385)) (q (w 0x9f4200805b15ed 0x2a65ba84830152 0x329c21b800f1d31 0x329a1e2c5a10b12) (w 0xa543a444018802 0x111a108c211041e 0xa44630444780ee 0x16fe395833889ef))) (q (q (w 0x19ce360857b0de9 0x4864ac81211541 0x1f7233aca3b1411 0x2b5a34cc07300d6) (w 0x38543ee84d50082 0x10b421484ab07ee 0xf343e38987088e 0x27ac2df89c301aa)) (q (w 0xd5c314891f0bbe 0x1b1456846df8baa 0x30e411e8e150582 0x5dc2d088fd18ae) (w 0x168461d841501aa 0x27442ea8bc307e6 0x247c2ef89eb0dbe 0x109a0bbc62906ae))))) (q (q (q (q (w 0xb062d087c7079a 0xd5e09681230fb9 0x7d60bb81f50d69 0x27441818307140a) (w 0x48470088c106ae 0x282432c86908243 0x169c51d8e150b4a 0x1344293851b05a6)) (q (w 0x131c0a68699057e 0xc9443c8281037e 0xac4506826f073a 0x270c1b281990572) (w 0x22642df82c9123e 0x6da15cc2ff12e6 0x38540ae829b071a 0x146c26b873b0a4e))) (q (q (w 0xbbc26386990c56 0x5760d9814d05fe 0xd741b386671411 0x26c44c38446871b) (w 0x64404c80b7094a 0xd741b38a090aea 0x1d543da81a104de 0x25cc50082931bce)) (q (w 0x6cc0a6806105fe 0xc1c50281770212 0x26644c8303123e 0x264213c52b113d) (w 0x38d4192854a8133 0x167c1ae871f072e 0x267c2588573036e 0xafc268873b02be)))) (q (q (q (w 0x26443c869909ae 0x28041498de70f6a 0x247c17f897311fa 0x6cc0a6830302ee) (w 0x2660848307140a 0x576084852b02b9 0x379c3da826f084d 0x22641c6815d10f2)) (q (w 0x5dc48f82ff12e6 0xe361838a050606 0xd9c50486530475 0x14ac44f826f06ba) (w 0x19c1488e2913d6 0x247c17f89731132 0x1ad442087850f76 0xc1c50281771362))) (q (q (w 0x360c504423b8606 0x8ec43c84c70c56 0x43c35a88410f52 0x226417f8973071a) (w 0xc1c502830302ee 0x3bbc3458db48477 0x1d470a8943090a 0x51411d8527079e)) (q (w 0x131c0ae851b1c02 0x57655b826e80eb 0x14ac504889f06ce 0x21e411d84c10c56) (w 0xbfc4b9889900ea 0x28141818177123e 0x1f441454075860e 0x20ac420883f0f0a)))))) (q (q (q (q (q (w 0x28045028de70d6a 0x79473480948477 0x4241e78a3f0d3e 0x1d404c81451c02) (w 0x13a46f8840e871b 0x2a6c38f82b30116 0x2942cf80c91746 0x146c70a8d7b0ae6)) (q (w 0x8ec43c85270a56 0x38040a2838d1362 0x23f40d980750132 0xc0c0bb891f05fe) (w 0x1d61838a050212 0x2b8204cc1210571 0x1c242b886591452 0xac404c88c10cea))) (q (q (w 0x146c2938e150212 0x13c50283031132 0x25cc03a88c10332 0x277c295889f05fe) (w 0x140413683568133 0x15ac4f58c6307ba 0x2644e884d308d6 0x247c0bb88c106ca)) (q (w 0xbfc181807512e6 0x13c50281091132 0x277c28d85271c2a 0x2661b2830480eb) (w 0x2a7c27e810f0621 0x11bc24c85470a9a 0x134c1df85990b26 0x2744144828317aa)))) (q (q (q (w 0x67c04c81f5073a 0x5dc4cc89f706ca 0x21043d487bb1132 0x88c41f8a730fa2) (w 0xbfc4b98303123e 0x4861838a0500ea 0x13a211dc3d91c01 0x3804084823b0276)) (q (w 0x4ee4d881211182 0x13540be808d0a81 0x21e41ec84e9008a 0x4ec19282cf0bae) (w 0x162c08481451c02 0x247c11188410f76 0x1d417f89730606 0x4844608307140a))) (q (q (w 0x55c622413b9362 0x57e26b873b02be 0x1a6443c8dd507c9 0x230409d814d02be) (w 0x88c41f8a730242 0x247c2c581091362 0x281403a82ff12e6 0x111a090c303060e)) (q (w 0x162c084814d02be 0x28a209dc12100ea 0x11543938e1508fa 0xf742a3842503fe) (w 0x365c27984f11412 0x1ad426a8837143a 0x4a41e78a3f13a2 0x4ec08781451c02))))) (q (q (q (q (w 0x5dc03a82ff0b16 0x4841838a050606 0x7d419b89d08277 0x2814090813b1182) (w 0x226417f830712e6 0x2742090c1090606 0xbfc4b981f51b92 0x22641818307140a)) (q (w 0x29cc5c585928277 0x88c4e8883f09a6 0xc1c4b98a0503ea 0x4840ca807505fe) (w 0x247c460813b1362 0x4840a183031132 0x57e0a181208277 0x127c24b820d153d))) (q (q (w 0x29cc15a8363078e 0xca4420883f0f76 0x5dc61f86b50666 0x26644fb8307140a) (w 0xa4444f819500ea 0x25cc0d58303123e 0x4ec0d788790362 0x31120bbc8990242)) (q (w 0x5dc4e884d30e6e 0x48409d81ab02be 0x1d603a858b0212 0xc1c50241219786) (w 0x1ab42df41218242 0x163c5f0867a8277 0x20f4416883f14e6 0x46e14b811a82bf)))) (q (q (q (w 0x4320bbc3f71945 0xaa4153410d83de 0x12406b8aa882fb 0x7fe35b827a83eb) (w 0x3922082c36b0209 0x4c211dc3f500f6 0x1402136c8590f76 0x1e4216427b8476)) (q (w 0xb140308607079a 0x4fc297875e80f3 0x2164454810f0f76 0xd9c6c58a3b0f7e) (w 0x330c491893f0aa2 0x89c492804905f6 0x7d449780610d66 0x18040bd80011262))) (q (q (w 0x166455c8806827f 0x69419a88028507 0x9141278932854f 0x2a3c0dc814d021e) (w 0x218c56482a7110a 0x128419580670526 0x5ec496813f1272 0x12403080791256)) (q (w 0x24c43598227124a 0x1e60fa892f0002 0x2494499890b07cd 0x24bc0008931044e) (w 0x1acc53e807903ea 0x329a09fc4091592 0x263a0bdce09179e 0x1e143e68215166a)))))))) (q (q (q (q (q (q (w 0x18fc19d88331056 0x4fc2f785a11a2a 0x1e400089310bce 0x29f411389250526) (w 0xf34162413f8d66 0x95c22b853a8563 0x9946858b15088a 0x1c8c32f82b10567)) (q (w 0x89c6bb85a11a2a 0x449880490d92 0x181c337830d03ea 0x1e546e042b98d66) (w 0x2af430385990f5a 0x84c3c18a730ef6 0x1e41498ac903de 0x24ac15c89330bb6))) (q (q (w 0x24940008931027e 0x1e63598a7d044e 0x123c25385dd0859 0x24ac30382b100f2) (w 0x1e60008931027e 0xac443185dd1b65 0x362c42c87bb0262 0x44988d5d127e)) (q (w 0x7d44978227124a 0x29f449586071592 0x9b46c542b18d66 0x1e4158893884db) (w 0x94e03c82528563 0x24cc72982450299 0x28ec136892d151e 0x94c49f86ad1e5e)))) (q (q (q (w 0x249402480011262 0x29f40fa892f044e 0x9161588ac90d66 0x135c274814b1a29) (w 0x17d4039806b100a 0x24b449988a910c6 0x1ab47978a3b04da 0x249402480011262)) (q (w 0xc340fa892f044e 0x2b2417d86b314fa 0x9141508149028a 0x1e603c89390562) (w 0x34b20a5c3670ebd 0x4498807905fa 0x4fc02c41f58092 0x1e417e81f51256))) (q (q (w 0x602480011262 0x12606f882f0d49 0x24ea02cc54914dd 0x12e203cc0010636) (w 0x12442cb40018002 0x24b406b807881bf 0xd8c39940018002 0x35e2f882c080f3)) (q (w 0x26d209fc4851965 0x11ec05541f58d52 0x32406084590992 0x612060c0a100d6) (w 0x1abc0004185833e 0x9161b3810c844f 0x3402129c4a1078d 0xc52150c5a10bda))))) (q (q (q (q (w 0x15f460242b186da 0x10445da867a8573 0xb1617780008583 0x4ea167c12d1931) (w 0x16fc4e1413b804a 0x1ac44df42ef93a2 0x2be402086e685fb 0x10630683cd15ae)) (q (w 0x26da182c65306b5 0x1abc02743118d62 0x26dc0128e8e862b 0xcae2a88ac48637) (w 0xcde0038025137d 0x821c6c30b1465 0xf3e043814d00e2 0x21f2c57710d1))) (q (q (w 0xe361c683e785fe 0x1092207c3e51889 0x271202ec05d00a6 0x1aa444844278d52) (w 0x111e3538e14888b 0x26da22ccc7d0001 0x1a9c4ef446b8d52 0x10fe01a843e88df)) (q (w 0x271a24bc6491391 0x2e34000449f8d9e 0x16ac1e9863c8963 0x79c2f785a104ca) (w 0x8047a283c48973 0xcf41048b751992 0x1c1438c85ef0b42 0x391c25842099aee)))) (q (q (q (w 0xffc20a8c98867b 0x267c2688512878b 0x233c3fa80d11c1e 0xc3426983c50442) (w 0x2e0a110c5a10bde 0x17bc2d082210496 0x329c08185688443 0x6540d280a9110e)) (q (w 0x251c2f384a10bf2 0x22ac2d082e30b92 0xc34482829311d6 0x250438689551e7a) (w 0x8844a585510e22 0x1c3c4a68b2f1292 0xcf452e895b1aee 0xb1c1ea42218bde))) (q (q (w 0x19ac1158d448497 0xbe617c869485c7 0x168452983d90e29 0x18f46a2433d8bde) (w 0x12c635689be87ab 0x242110c2fb0441 0x3c18e40918af6 0x2c5412b81e7086e)) (q (w 0x17bc2d08d0b04ca 0xf5e1eb8014863b 0xf52264c04f13bd 0x132222ecd4508ba) (w 0x9444944d18d5e 0x15fc28144f19122 0x188464744f387f2 0x156453b8b048a07)))))) (q (q (q (w 0x6f60de8ba28a5f 0x14ee29285391a5d 0x3322054c0a90b11 0x9e4029842b0d02) (w 0x88416a8afd036a 0x117418e42798b42 0xb54104861f0456 0xc762f785a10442)) (q (w 0x92a22ec13b13a5 0x10dc7a1424b8022 0x16845ba866b194e 0x15a618380008a97) (w 0xc3449045718d62 0x2cc03583ba8ae7 0xc1c1634589829a 0x88416a8ca7002e))) (q (w 0x2dd43638d19061a 0x1b4431e822b045e 0x16842f7835b0b56 0x15c44e284e3006e) (w 0x341a22dcd7708b6 0x1abc56a44e38c42 0x116c3378d7516d6 0x116e2b8803704ca))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,421967749017621098016838501415330152333316),(2,1491011),(3,139102516093015),(4,936861435925414024),(5,720658413684662405),(6,6287759922768338584451925302886404),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,131951194325124),(18,16979255381),(20,1157564208629350464),(21,1315075283132653581),(22,42540468493656437207782447438632296568),(23,1148555357825917087),(25,15237582624166085664855),(27,139649050722388),(29,15200585531234789654536),(31,116561655931021),(32,616566985683638861807098429608),(35,139104932995303),(36,75566202618122520841584795),(37,9445881522748665634978),(38,139654687866934),(39,138555177050236),(40,122060220211335),(44,436899197473046560),(46,936859236566360199),(52,140204444541135),(55,9150202127933975830577),(58,138552760770684),(60,117571946960034927953240108),(64,47189743978921096183509524786616369169),(65,1153061709319610556),(66,1013423726283423879),(67,905311496569012357),(72,77077101530108795473338518),(74,1062973771169046661),(75,515044718053547153251739172996),(76,36573843402994766131421215),(77,1017930627264356516),(78,111225344837124888237309997),(83,1000352269977598010409483690016),(84,2832521351001025704998980674548210253939605663),(85,8191286701821508419719),(87,11806208975238309601309),(89,720662262109577349),(90,4612172442924493283345),(92,71939646596776408078721192),(93,65894242622850079749456006),(94,1139543209829343394),(95,1148557007093506210),(96,4868332962466785707419261637632135),(99,515044718533180521813973803150),(102,3578997148810605830161),(103,77078356138428422992339106),(104,69823546725040148368744580),(105,8228180212511533465736),(106,132506654974153),(107,623994323872363675588291362984),(108,8892371094902989766861),(109,8523395679379462021252),(110,117112082899092),(111,12986944728737727979552),(112,118209647952019),(115,435580207154399965940830382033066233430045),(117,1573027),(118,1080973873006977129),(119,3099179116718851145732),(120,1148550411634614491),(121,14430150789),(125,64381498707634834069553192),(126,7859128219301800099880),(130,69825498456095),(131,959380530956247174),(134,38387453524891682654838825),(141,11806479219254303629329),(142,96718677764131257546350633),(144,16912916604),(152,96718751479049957876768785),(153,38387564205356125113475110),(154,106391670943718207530532893),(156,9372026984761090752713),(157,712789),(158,963870386419851397),(159,126457260597391),(160,38387564205356125113475113),(165,96718751479049958212427805),(167,1148555358832025663),(169,4685981958109330333737),(170,933476915841682148304714448951),(173,72846562344937013403631797),(174,36573843258877927512842257),(175,7647099845561589291394584344657968),(177,8560329692229227577479),(181,77078356138417978839834786),(182,345766932328836146454681658844254324269192),(184,9445881516150522241214),(185,105016045478050),(187,8560329696077853892743),(188,12986944728737324965905),(189,4706091024657542326584348369027209),(190,1085469776657268881),(192,7933032307332180639879),(193,38387232159441056772317225),(194,1697910392141389855),(196,345764107516461582118808967110381446242440),(201,5172564160201938812958670295548046),(203,539068416266718458408634578121970246172713),(206,8264852992934283845665),(218,616563963369035775440288284806),(219,8301967182756440096913),(221,138555176222774),(222,7674714809115379597445),(224,314467903397302783790098489373),(226,138554573168781),(227,127008023060627),(228,9335070434673412186245),(229,139104396042404),(230,140204713058492),(231,1148536116573946015),(235,9408979020804250935458),(236,41875550220003727987996160065677746309),(238,16712081633),(243,810742502202318980),(248,15237582609869884022815),(250,117661972242518),(251,77078356133924276428005582),(252,968391031363133587),(253,21103644591356310488466182758950354988),(254,9335097454072623079593),(255,631424987086797864001720606854),(256,819750800968704134),(257,1035927981531660455),(258,1035923583082487942),(260,623997043955511857745703059624),(262,1585320401255981088),(264,49183728013840390285115098396371238916),(267,77078356174462170967818414),(268,56825896815999337094086801),(269,11474383756343523115049),(270,42540468473846978284891310308854055068),(271,1148557008301383839),(272,16711999542),(273,206716306792489),(274,117111948648617),(275,1474685),(276,307041168527758110209454997532),(278,77076954032733892203765910),(280,1148557008301646014),(281,163),(283,77078356138428422857965727),(284,1035942826683719814),(285,64987179291709346206105745),(286,102266259734690),(289,9372062981665896013887),(290,38387453524891682856165417),(291,9371765736939972976680),(292,950370033166598281),(293,626465972267852926118792691845),(294,4575296993365510701100),(295,3800421132487614603286),(296,124257968726189),(297,4464621029776719159328),(301,1148557009375387855),(303,38387564200847577683779625),(304,13577884568688433569833),(305,544992736026804256),(306,136904701411492),(307,132506655056079),(308,4685909895568496771104),(309,115465919361877773749305422),(310,38386973832963681350393873),(311,11806208975237504278545),(312,876598),(315,122060220833990),(316,5213208216942887131774112260210856),(317,67103315993876210384027793),(319,9482761497892474323009),(321,34155733432787282182873120),(323,7674566198024459092103),(325,61151141169391593414181528538412556305),(326,140202162692255),(332,124809469681877),(333,596749970605233053198351302801),(334,869296994543485073),(335,38387453493353840409575455),(336,132506654777517),(337,628946386297930151885490462885),(338,9482761497892609032257),(339,4612122911576070422557),(344,15385156547615750807578),(345,2810232856133857735115243752903492298366943400),(346,11806353092076256960529),(347,12986944728737795022865),(348,9408956492909435781240),(349,11806208965891655467037),(352,500950147141244817284760284631219472728112),(354,1499188),(355,837769598330101906),(359,127008023134343),(364,19647332212727234408218646),(369,5152326322788406900350809693126824),(370,1013428127752904839),(372,105014636109975),(374,77078245336349749439611014),(375,138552828133500),(376,12987079847173117632585),(378,1004420928699408543),(380,633898146676441623364185489590),(382,131955623329845),(384,138003609215111),(386,1148554810352263294),(388,138549739823144),(392,123159530176565),(393,77077544328550300773507217),(394,138555177050165),(396,123709488177287),(397,123159530176599),(398,42208100649955162517843550657039466664),(399,131406069620886),(400,140204712665261),(403,15089914069593136472110),(405,572010484828733462),(406,11363487112520941248532),(411,1139542655241158743),(412,16643711061),(413,111225344864155832655675433),(414,9298280541413728493701),(417,1139514621251829917),(418,8892267485169968095374),(419,15237582618668124790857),(420,136353669947512),(421,9335016377178527531072),(423,1139510223473844372),(425,69517404073944176476626992),(427,1135025313731870844),(428,279807697917532493240246542368),(429,136905171460222),(436,8523382168584002486419),(441,869299742987010207),(442,139654620758101),(444,1396151622304055327),(446,860288145685758111),(450,1148522920622260386),(453,1148557009174143191),(454,16107708528),(456,136355548889173),(458,5152281742740121750094793346826382),(461,77077507502626044510847176),(470,1157531217173840008),(471,1139527814987710492),(472,116556353404982),(473,1121523314298577031),(474,1153061706769506511),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(481,9408924972110023606472),(482,574474002033395903085571014791),(483,544992736026689568),(484,7859258844035449143429),(487,72542965488657643831722130),(490,623994323909315712178925699240),(491,119860593467525),(493,954875284611965060),(498,140202431144086),(499,1581108),(500,1396172513696210991),(501,631421661876679606973020651655),(509,138555109670976),(510,1013428127752904905),(512,4706091024657542326584348369027206),(513,138549740380200),(514,1035945575462789254),(515,1035945575865442438),(517,1116972980930379861),(518,77380144848943670346965168),(519,5172638438418754747518206948327572),(521,38387859353261304466300969),(522,70126220951332925597876375),(523,99136086609449551411879944),(525,116559507824680),(526,14698602655),(528,116561118437440),(531,139652204839033),(535,12101681162681919782980),(536,111225344864159681416273961),(537,9335034403677772824780),(538,15053020595190753755202),(540,136353669906519),(542,8781690632659889864870),(543,7637681711578803675270),(545,8486484173537817460935),(546,116558702518300),(547,1135026966690889849),(548,1139528367697477686),(549,1139528367697362984),(550,1639378441399312428),(552,15385070990219155111948),(556,633901773896662832674883518516),(557,139654688727166),(558,139652339056725),(559,136904701485197),(562,1121523314567225479),(564,1139534963693494445),(565,123159530381408),(566,38387453493361538668937248),(567,138553498476640),(568,11806488200064071442464),(569,15237582624165011775561),(570,7674638256168252850309),(571,1080969473349263401),(580,136351656353846),(587,1139537163924217958),(590,8707908162163903733966),(591,1139533865389334624),(600,131955623436400),(603,8892375591354986168456),(604,5111783786803857598217099603673220),(605,170434436251703),(606,138552827101237),(612,138555176222816),(613,138551887462453),(614,138554572144693),(615,118210788761747),(616,138555175993397),(622,9150242665829321703544),(624,139104932995297),(625,132506654638189),(630,257513593355211053671976845329),(631,16980385985),(632,1139528367697264668),(633,8523364151436311257238),(635,257511175503508768520681955336),(641,1148557009912037485),(642,136353804877944),(643,1891581668591591450),(645,1139547059529613432),(646,136353669906485),(648,76775054655261157344133270),(649,5050891985501732191076794517225604),(651,132504910110884),(652,1153060609002537147),(655,1013427027972522024),(663,38386973801438483488964639),(669,1139527267782991956),(671,69822882403525879189782660),(673,1139543212379766984),(674,1139543212044132516),(677,2832539045850401072616811608894097696153256104),(685,77380661434360918514843768),(687,1035937876733272169),(688,14228553849),(689,11806208975237504294929),(692,2039860),(696,2039893),(697,139654687866920),(700,1148557009375166637),(706,117112082866309),(707,1117016416941883512),(708,522459663977790119690865098897),(710,99136086636478846428848196),(717,136905372737737),(718,64381867651527906635710611),(730,4685765761687045275670),(731,64685206122769361533436037),(733,1148550410023739551),(734,89464680079549715785760804),(735,138546787311701),(736,140204444541153),(737,138555109081141),(738,1720444882482896927),(739,138553498271797),(740,9335174025162765541577),(741,9445746393866707402911),(742,77380661380303427321823394),(743,139103322095700),(744,139102516789344),(747,11806353092076122742801),(753,140203907670151),(757,1139527817538895912),(763,140204444623079),(764,279807698175895012607363776544),(766,76170591758968490735272132),(772,14430027923),(775,7859051652060552429701),(776,33854018585804027250196524),(778,77380661294707545067479190),(780,8486470664937690030214),(781,1139543211977023664),(782,8191250673024489439367),(785,69521167673658756302028948),(786,72846562295392469364818062),(787,8855419053362740609158),(789,1148550411231821983),(792,138553900974133),(798,1135039063399170220),(801,127008023060646),(802,1148541614467727495),(804,1139537157682937943),(806,4685896368825488080928),(807,1585329197751476241),(808,4685909879623765975069),(814,136354877718613),(818,6198664521646495924264),(820,1080995317645164718),(821,1144046262788145326),(822,4686035998006323879967),(824,2109551357672841624852033526038545),(825,1153061707037786271),(828,128452537793670347789828144),(839,2292184663154700393794777030926374),(865,1148548761762881695),(869,9408825870374541697174),(873,77380661308245835431665824),(877,140204444491977),(883,75264524619575474135564420),(899,118211795779732),(907,631424382291869182459486142654),(916,1148555905367113890),(919,1787965337157812228),(920,72845455265533977341075592),(922,1823994134176776196),(923,120410952949910),(924,38387564200849226951163935),(925,7748447747163028619411),(926,229253879201812),(927,1148541614467752086),(928,38387564200847577012576287),(929,633894821650777291323883446432),(930,11843318661460032880688),(931,227061969379366),(932,2656412220204165152772),(935,1148544913002610895),(937,3318031),(939,3481873),(942,279803768797938281253037219872),(943,11806353092076257116189),(944,2629943),(945,118211795820692),(946,6004316231097827095129925926305796),(947,1153060608666992819),(948,4058752127205888040982),(949,3547421),(954,3252517),(956,89767354301347138382331933),(959,3449129),(960,3481897),(962,3547433),(963,123709488152735),(964,14499618272979467206722),(965,1783483730447679532),(966,11806776448033617158161),(968,1842030525603495980),(969,14942340130748496445506),(972,3416373),(974,3547445),(976,8043748802220925706402),(977,138553499181212),(980,3547447),(981,67103020796430335752716433),(982,13208337187766832390185),(983,1400689310684733534),(989,3547457),(991,572008833883758614),(994,756685010740740136),(997,512564606734553706001419346056),(998,3449161),(999,3481929),(1000,3514697),(1001,139104932995273),(1003,954843394345042004),(1005,864771401797632064),(1006,1134987379439861884),(1007,70125556755946384825417860),(1009,7637744768020833730696),(1011,1139538264241578148),(1012,1139547059462455416),(1015,77380144857966262831538351),(1016,100067437764742),(1030,14130701413602044862537),(1032,72845344589573134576918664),(1036,37480722203628425615786028),(1046,3481969),(1047,100067639189659),(1050,26296534901074886576562205),(1052,3449209),(1057,1134992872366907445),(1058,1117012568181407864),(1061,132506252288133),(1063,1116993323036344440),(1064,139103321096220),(1071,1396163717603188767),(1074,116560446799925),(1076,122060489285782),(1077,210560637919254),(1105,130857387614409),(1111,14905446628856040898589),(1117,1860056471602651158),(1122,1153054010859307153),(1124,1148557009375518910),(1126,76170591758968490734878853),(1128,99515802632276),(1131,8560239617486827618436),(1132,959359089606967336),(1133,1148557009375109277),(1135,1035946125218201747),(1139,1585320400517308433),(1141,4685968444011913281567),(1143,623994625845537117522585813128),(1147,1396172513025007638),(1164,1720444882952609847),(1172,633902378470167539338148495518),(1193,59847953106111429574983815),(1198,1396149423549374502),(1206,140203907670214),(1211,67),(1214,7379517371482253041727),(1218,115461677079162465094197310),(1219,14295834771),(1220,7047444454062500708488),(1221,9445881516149314142367),(1222,1720444884026400823),(1224,77380661420840224095264902),(1227,1116972980930379896),(1231,119861063303365),(1237,1139543210366369956),(1265,4464621025928227135520),(1266,98967322140813),(1272,140203907670182),(1276,1860056471401144375),(1278,108202919607636518030991401),(1288,1139547059461750812),(1289,76473708635018550927925301),(1293,1148536116574019782),(1294,3383639),(1295,31133308234815862091358230),(1296,3383607),(1298,131401304367238),(1303,140202162667679),(1304,3383679),(1306,954846142989500446),(1307,122060220784775),(1308,9408979025202767323295),(1309,69824827285535),(1310,1013428127551529110),(1312,8053588008),(1314,1067469668241768532),(1315,1157564209166024768),(1318,12987016787982039621649),(1319,139652204838965),(1322,572017632325910560),(1323,1724931989905735712),(1324,9408965499556786856047),(1326,140204713124072),(1328,9445881521098123124895),(1329,1157494381789249600),(1330,3416405),(1331,1139543212446990532),(1333,1062973770363863209),(1334,936835043887792261),(1335,436900846740488224),(1337,3514721),(1338,2892097),(1339,1445708813008764960),(1340,15532626910815719833636),(1341,123709488251039),(1342,8053489704),(1343,1153061709319864508),(1344,999917328266346631),(1345,1148536115969646727),(1346,1720444882952658999),(1348,176475777458214),(1350,7010478906672380297358),(1351,81919253839900),(1355,1720444884228038750),(1359,262470492037476332793191841836),(1361,7933005284632488460420),(1362,1441256888481480736),(1365,29319919473864323361013792),(1368,1445725306757038142),(1370,88521222914078),(1374,3383655),(1375,9335137999664684212432),(1376,1153061707440586911),(1379,4685909891720205828118),(1381,118207634505758),(1382,83021986971678),(1383,37781330187413863065190431),(1387,117112082866324),(1388,13614165527149926465544),(1390,1148541614467629206),(1391,116561117970485),(1395,136903425425460),(1396,136903425425462),(1397,117661971955765),(1398,1396185707835744294),(1399,38387564200847579160322110),(1400,4685765761687045324832),(1403,5152286701149998147341654684778638),(1405,9372085527155850346583),(1406,136904701427878),(1408,8191322758109539254407),(1409,959367336615452819),(1411,31435650401713008532815880),(1413,1153061709319880926),(1414,1445725303736819750),(1415,756683909819277361),(1417,572008833883758630),(1418,9298240004618700030148),(1419,1139514621721690274),(1421,1540300898059345990),(1422,1139538264241840329),(1423,1144032512986611838),(1425,5152281742740121736583994464714894),(1427,210562987049040),(1429,3514711),(1432,572008834085085222),(1435,572010482681298975),(1437,3579091724402914983968),(1441,62870046294216368882516103),(1442,1148548761561579679),(1443,1116972980930379829),(1444,257515709381291302889053274120),(1446,1396163716931985415),(1450,186926976639044),(1453,99136086640987943144570948),(1456,851279847053607069),(1457,140204713124041),(1458,2576145826757475129042745399255088),(1459,139654687866944),(1460,1157565308677881968),(1461,1157562001888608368),(1462,77075699505508196780597405),(1463,6973441252752705765408),(1468,1153061709319880894),(1472,122060220833942),(1473,1044959372659425413),(1474,71633024271780577488011302),(1476,9408965508355497320607),(1478,138550679355445),(1479,138551350526005),(1480,172884213875445638383925584918761343156265),(1481,9371909852130196578344),(1482,17114800369),(1486,176478126473248),(1488,138552693194805),(1489,7674566190327676371077),(1491,9187528003976283455560),(1495,9445746393866908729503),(1496,9445818456958974943392),(1500,122060220711071),(1501,11806425149670160670752),(1502,572004985794387999),(1504,1035937873579024425),(1506,16913170553),(1510,8855473099851636269140),(1511,1044962122310688903),(1513,117112082825397),(1514,118211795779765),(1516,77078356169949224350507128),(1517,132506990731460),(1518,8560329696077853819015),(1521,1080943079768596521),(1528,1950163646374346784),(1529,1080973869852729385),(1533,1396163716931960851),(1534,968373436358566035),(1535,572010485097414688),(1536,1585336894333083680),(1540,14093884489946423025695),(1541,7674777890300112208007),(1542,9150589481488032718968),(1543,981897982156210240),(1546,1585329197751574560),(1548,9187518998432269648040),(1549,4685896368825487982624),(1550,968387732626989206),(1551,1148557009039663292),(1552,1148557009375576286),(1553,9445881522747390484639),(1554,1148557009375445182),(1556,9298163434072474353694),(1557,1697913688528707625),(1558,210015244607582),(1561,1720497661725778023),(1562,108312969494662),(1563,5172638446277990141194655717916862),(1566,9445818463007429746864),(1569,1720444883154100286),(1570,76170591758968490734878868),(1571,1148557009375469775),(1574,72845418376549429549342860),(1580,1148557009375109293),(1582,261360786008815655985687623694267218993184),(1583,11843278096073809510408),(1585,3837386676580274069545),(1586,77078356138423475190014114),(1587,1724914395572043808),(1588,1589840494832894014),(1589,38387453479834795660148768),(1590,1139547058992291960),(1591,227053312335894),(1592,235851754373152),(1593,8781690634858913194150),(1594,13245230641827243393032),(1595,9150670547930928717944),(1596,13503584176538181550119),(1597,11806488200064943972400),(1599,1747425245675167748),(1602,122408425186410819356295234),(1603,8228216247351033626654),(1604,8228216240753963761694),(1607,1148557009912430780),(1609,8855446076609772716231),(1610,1396163717401862163),(1611,70126220933327874010955926),(1614,176475777458198),(1615,279807093712985205292776423456),(1616,1040453574143320214),(1619,70126220951332925597876358),(1620,1044949476249747589),(1622,255035295425001063863829135382),(1623,255035295166715117785609134102),(1629,1148557009912176828),(1630,8523395679379461947524),(1632,76473118397796776538341508),(1638,140202431144134),(1639,9408961004756541432034),(1642,1585320401457127453),(1643,4219253766397522424581977686638737),(1647,1860034479222349855),(1650,1860043277261791305),(1653,69521167673658758919274630),(1655,1445712109395959849),(1657,202866405539872),(1658,34156213156237183216386080),(1660,62870636653085369849487496),(1665,7084369465202650300469),(1666,12986944724889504325663),(1669,136905037242564),(1670,118211795796118),(1671,9445818464107209556049),(1672,12618036868861838041110),(1674,136905171460193),(1675,1585320400047841297),(1676,137454457340082),(1678,77380661420845722727334094),(1681,1139543212446990500),(1682,11806425149670295044137),(1683,111225344855152482161532969),(1684,9408663734191356371094),(1686,17181909193),(1687,981901280825409620),(1688,1085485721992159433),(1689,36573843258872980180303901),(1692,9445881516149314019487),(1693,9445881516150320652447),(1694,77380661294709194334920854),(1696,631422264494694302494345109649),(1697,1148557009912447198),(1698,8707908162161353261224),(1703,711647912471830561),(1705,9408884439714182586569),(1708,118211594543254),(1709,905310946343420049),(1710,140204444623049),(1711,2398355985748178763798),(1713,1049463522042986644),(1714,1148557008301441183),(1715,1148557009912316094),(1716,140754200355017),(1717,1585320401457127455),(1719,17181909233),(1720,1013429776953188487),(1723,17181909223),(1726,122060220809351),(1728,11806353092075787255839),(1729,1396185707835744278),(1731,65894242622850078675615876),(1732,3800421130838347161622),(1733,14093884482798926438455),(1734,1080990367828746281),(1735,716158662347915399),(1737,1008928926440472734),(1738,131957436235919),(1740,1148557008704381135),(1742,572010483352567839),(1743,77380661380295180246335647),(1745,1585336894332600351),(1746,202868419051582),(1747,1000352269719158940293994381341),(1749,4848070369274782622717381442863238),(1750,8560307176430450016392),(1751,1585320400316342304),(1755,1148557009979580604),(1758,1040455223410417811),(1762,1139538264241643693),(1763,77078245444448234050519202),(1766,139104932995304),(1768,9482747966750479745108),(1769,1144037465621381278),(1773,111225344864159682557190192),(1774,14093884489946423287870),(1775,1008926177124515936),(1781,1860047126223708198),(1782,13909340484717529980969),(1783,4464607518978239553577),(1784,116010960257179),(1785,999917325514866823),(1786,122060220833975),(1787,119687567288493311217205314),(1789,2398346975798534316054),(1794,1860056472676524126),(1798,14905446628856175190060),(1799,981897982156128310),(1801,544992733677674534),(1802,1135026966690889852),(1805,1396172513494884393),(1806,1441256888481579040),(1807,1035947774888738918),(1809,716158662347989127),(1811,1540287703248461831),(1812,89464975227449398050234376),(1813,981897982156013608),(1815,1585320400517603357),(1817,1044949476249747601),(1818,1148522919883980959),(1819,591805161882311353947127013526),(1820,1540282755446136851),(1822,59243416400319521383055493),(1830,13909417045358889328681),(1831,77078245444448233312239775),(1833,88512699531280),(1834,1008892638194090080),(1841,906265805156997957200971833399),(1842,111225344837137533896097839),(1845,623994323909180582197724250245),(1848,1116980128896811128),(1850,9150598490336890331256),(1851,436896996973273119),(1852,9150598493085333971064),(1854,9408956492908697215096),(1856,103372308198005245206929430),(1861,1044962122310926447),(1871,1085494517682479270),(1872,9408956494009484279928),(1874,70126184003803232857030790),(1875,5172633491494854327299237135769750),(1882,4685981958111478079561),(1883,74962293160180313788874872),(1884,5132024102214232180264296217116804),(1885,38387564232378275183968294),(1887,139104932913377),(1888,111225344864159682556985361),(1891,62871780364728738858016904),(1892,1139547060267761784),(1896,115457101755155197461012511),(1897,864778549764063296),(1899,136904633532470),(1902,963883583378350223),(1905,99135754568056224505733137),(1906,1148557006153965730),(1907,1153061709319626942),(1908,139104932864201),(1909,16710631476),(1913,6862963503626974257287),(1919,1044959371854258309),(1936,136352327442496),(1940,810742502202318983),(1941,16980582641),(1943,314467903397401870129397424169),(1948,77077249176143169047486504),(1950,75262347457872778935148598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2601304 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163e66f87fb1a09 0xf8e08c83e309e9 0x263227ac58101b5 0x7a464b45a59462) (w 0x169e6c18aed021e 0x35da2eec12d0041 0x36ac05c45f5948e 0x2142d085ef07aa)) (q (w 0x146c2958527181e 0xb2438c822105aa 0x303c1f780d68173 0x2e4164851b0a4e) (w 0x16da05cc7191dd6 0x9940f381b5086e 0xecc1ea84b50796 0xc1c2d082090456))) (q (q (w 0x35e11082d50bf6 0x2e406b83070639 0x342a05ccd770e32 0x1f6c607846107ae) (w 0x1e1c6de83ff07f2 0x22b42fa80b9083a 0x116c1b3837112ce 0x11542cf40b98442)) (q (w 0x40c024818c81af 0x5ec2008d8f024a 0x3c0598a2482f7 0x82609484f50322) (w 0x21c0c687df0091 0x76422a85b68093 0x51408f853f07a2 0x5ec0da8e550092)))) (q (q (q (w 0x88416a85a10bde 0x4943658dde8093 0x8240bd804908ca 0x9fc37586e5156a) (w 0x16842f7806906b6 0x259c36c82d50592 0x1c0c37d88b90442 0x259c1b28d770ad2)) (q (w 0x8841ae80b90b82 0x12618580eb061a 0x42f78a5d09a1 0xc1c11340b9860e) (w 0x225429b831082f7 0x259c1838001065e 0x377c31b8d0a836b 0xfe44348cbd07ae))) (q (q (w 0x8844b385a70976 0x3a2c37041d98bde 0xc1c57d420983d2 0x151c1048aec844f) (w 0x17bc11389c703b2 0x28c4510845b0b42 0x276c14983970f62 0x244c4b381b5008e)) (q (w 0x2e40bd84c90442 0x12418580eb061a 0x12475f84d08093 0x2e62ee8cbc8093) (w 0x52024c0490ad1 0x351431b8eb90496 0x152c11582350cc6 0x88416a8c190a6e))))) (q (q (q (q (w 0x258a0dac5ef0b42 0x6d44b280250a6e 0x29740248d15061a 0x6d62f7830712e6) (w 0x7660ca81af18b9 0x3b4c0ec8e370151 0x28ec66088ad077e 0x36ac25085e7001e)) (q (w 0x15444b185c912c2 0x88416a8965004a 0x25bc18689070b16 0x12468a85ef0b42) (w 0x8ac31b8d448153 0x4a418f866b181e 0xa7a0ecca5d083a 0x12840ec88ad0336))) (q (q (w 0x22240548c1912c2 0xc1c31f8a63036a 0x17bc68a8d7714ba 0xb5435989730b42) (w 0x25bc024830d0442 0x17ec18382b28153 0x6d603483cd0b42 0x3ca20ecc22f058d)) (q (w 0x2c5420083070c76 0x17bc0348d0b04ca 0x1a611082d50b42 0x2a4104c6af1dd5) (w 0x2e40918cbc8153 0x11c10489728173 0x4a460e40a98152 0x2a618580a88413)))) (q (q (q (w 0xc4a113c10f1ab1 0x6bc143424b87de 0xa1e34180ca84ff 0x12e40ecc1d907d5) (w 0xc1c35c867f0e46 0xb5413285ab07b6 0xe3c2c5830d0442 0x34542f785a10152)) (q (w 0x2f72132c0170092 0x36ac66742b3979e 0x163a188c22105aa 0xa3425843138942) (w 0x2e419e8ba0863b 0xc1c52e86eb0002 0x17dc2f78d151aee 0x2a41c780eb0092))) (q (q (w 0x5c0ec435b82f6 0x1a418884b907a6 0x297417781b5067a 0xc3411082d5060e) (w 0x34542f785a102f6 0xd6c36c83050092 0x179c6d28dda80d3 0x116c024829306ce)) (q (w 0x18fc11080a900d2 0x154406d89a2836b 0x38dc007819518d6 0x16842f78415194e) (w 0xa4c47581b51166 0xc341c780eb05aa 0x1a422d822106ce 0x121c31f80490152)))))) (q (q (q (q (q (w 0x8245c941b58906 0x6540d78b0f18d6 0x116c1b3838f1c6e 0x18fc02480a900d2) (w 0x88416a85a1082a 0x76618685ef0906 0x764453819f053d 0xc340da890d0942)) (q (w 0x2a4034845b0442 0x1f9a0dac63f0092 0x2f8c062809704aa 0x8244e640978502) (w 0x38dc0ca8c6b0aa2 0x3c04b88eb117a 0x2bf420a8ca700a6 0x280448d85a10bde))) (q (q (w 0x122c241847d036a 0xe3c16a863f0caa 0x8841b3817b061a 0x124054806908b6) (w 0x14e0248d15086e 0x17f204bc19f0a5d 0x127426986d108c2 0x1684024858b133e)) (q (w 0xb8a0dacd770bde 0x270c31b81d9808e 0xc3418381b51a5e 0x1684029806902f6) (w 0x6d60248d150bde 0x1eec13f813110d9 0x28ec42c8453116a 0x112c31b8ddd1a16)))) (q (q (q (w 0xd9c0bd82ef136a 0x18fc054806908b6 0x17bc20080491a2a 0xb54029830d0b42) (w 0x144a12ac45f0442 0x3c00d8255060e 0x88416a81b50802 0x17bc2d08053061a)) (q (w 0x168418381d880a7 0x15c402941b58bde 0x38542e4843280a7 0x2c7406a872283b3) (w 0x35dc13c848303b2 0xb542d08d151832 0x1242c5830d0442 0x17ec0bd80a9071e))) (q (q (w 0x2c52029c06900a6 0xf3426a85c90082 0x1ac445a40418876 0x6d636881b483b3) (w 0x35a4183804105de 0x1104034817b061a 0x34542f785a100a6 0xb1c68c40418092)) (q (w 0x3ae433584d5046a 0x88416a80470d7a 0x17bc2d0843b0882 0x4c413f8878808f) (w 0x216451d87bb1182 0x9946ee868113ca 0x11c4e8891f0e46 0xe3c2c58d77060e))))) (q (q (q (q (w 0x1a422d836702f6 0x345431f843b0152 0x100400780170092 0x11042d085ef0082) (w 0x88416a830d00a6 0x110403481b48083 0xc340248d1500a6 0x3441ed40479aee)) (q (w 0x16ac6858043186a 0xf1402387230cfe 0x10460c84d91aee 0x10ec2d085ef1a2a) (w 0x88416a806900a6 0x3ac024858b061a 0x63a020c0a9071e 0x862021c0a30712))) (q (q (w 0x55c0218b6d16c2 0x23c5b6404781f2 0x3492024c04302fe 0x35c405d4053866a) (w 0x10a2034c4b50952 0x361a054c3f7179e 0xcd444940bb802a 0x6c31340d192ca)) (q (w 0x19542e740f9803e 0x197c2be8b0a82f7 0x63e4ae822882ff 0x387205dc01b0175) (w 0x31a42c941b58f76 0x8862d287b08433 0x95665d850901f1 0x996292853901f1)))) (q (q (q (w 0x9e6290853301f1 0x26e213fc4b501f1 0x7bc2de429f8d5a 0x1e61af8078858f) (w 0xc1c752800f0fbd 0x181c02084e90492 0x3022171c987079a 0x241412388a710d6)) (q (w 0x244c320812f0252 0x1c3c48389211236 0x247c38886fb0e1a 0xc160878041122a) (w 0x7fc24187d31a39 0x7fe0208d430d76 0x167c06b84791c55 0xc140a184f90a3a))) (q (q (w 0x67c6d140d78d92 0x1e9c53980d71226 0x2414453836505ba 0x1acc52082fb0252) (w 0x1ae40ff8921021e 0x13e402d86c9060a 0x7fe0be847481af 0xc16359838f1481)) (q (w 0xc1e020874304ed 0x2a5a188c61d080d 0x120c585433d964e 0x17ac1adc57d1436) (w 0x1c04003891109a6 0x1d8a1d9c305123a 0xecc20143c591b2 0xece182891d1242))))))) (q (q (q (q (q (q (w 0xf5618286a71239 0x243c18286a91239 0x1a9c33243b38766 0x40c56b43d79222) (w 0x1a9c354866487d7 0xfde2c18f3887df 0x8221ffc5830f55 0x17ac201440187da)) (q (w 0x19941e289108807 0xf5426f8305123a 0x6061f68180878b 0x247c2f583c5079a) (w 0x24741ea86651222 0x157a1e2c4df060a 0x207413543d584ce 0x15640c244158f12))) (q (q (w 0x3ee08580fa830b 0x3741e484cf0f89 0x34c715410b89a6 0x4b43e2810b006a) (w 0x134c27d8707099e 0x139c3b140359a1a 0x134c27d8509006a 0x137c1eb840307da)) (q (w 0x18b44cf8bda806b 0x196c3f786f281a7 0xc2618485688217 0x21e4c54f01bd) (w 0x6bc00541018202 0x11042bb839a8017 0xafe15f80008737 0x19ca1ebc6af14f9)))) (q (q (q (w 0x1c4dd43ed870e 0xbfc2b0440393ee 0x59c42842ff800e 0xd361a680008877) (w 0x2084c1090001 0x3d400042d385a6 0xb46168800081eb 0xd52181c3030001)) (q (w 0xaf400043558592 0xcfe19f8000857b 0x21a0c3410001 0x79400041e183c2) (w 0xc3e164830e83cb 0x20f3c2c903cd 0x2d84000435186a2 0x114e164882e8897))) (q (q (w 0x222dcbd30001 0x2c5c000445f97aa 0x11d65fe800088cb 0x224ecc650001) (w 0x3f400044b198b2 0x386070800081fb 0x225ac8d10001 0x1cec00044b991b6)) (q (w 0x133e16488d68977 0x226ccd410001 0x371400044e796da 0xb6016800089eb) (w 0x211bc2370001 0xb2410e44f99dfe 0x33e0678000843b 0x2bea0b5c16b0001))))) (q (q (q (q (w 0x25400045138592 0x90e1218000812b 0x2792297c2c90dcd 0x72400042c98592) (w 0xd3e1a780008393 0x2234c4690001 0x484000415b82b6 0x1d603a80008243)) (q (w 0x2150c2a10001 0x1240004047808e 0x270402089b88003 0x3fe07f8e3c8093) (w 0x14fe291853501f1 0x27222a5c2fb139d 0x9fa2b0c049004a 0xcfc169427f8952))) (q (q (w 0x2af43d6433f857a 0x163e16289568953 0x255c0f78c750f59 0x16f62c08bb88b4f) (w 0x17fc21e82e90df1 0x1a6c2808d530cbe 0xba61f984fb0d3e 0x600080430895)) (q (w 0x10e28484551089 0x1c5a21ec1ef15e1 0x31bc1ae8e810cbe 0x1fa42c18a1d071e) (w 0x27fc25085990ff6 0x27740d2832b140e 0x7c0fc8a3c8657 0x10fa0fcc5270a36)))) (q (q (q (w 0xf3456b842500a2 0xe344b7443f89a6 0x1e842b5843e8897 0x146c11980f904fe) (w 0x34c40fcc1f90a4e 0x10fc2238586887f 0x146c29381f90b36 0x177c70941f98a52)) (q (w 0x359445a443f83de 0xd741b38365138a 0x111c17f8962888f 0x111e6cc85ce85ff) (w 0x270a27dc6ab07cd 0x26fc38588e10096 0x15dc378404b8d4e 0x942df45878d82))) (q (q (w 0x16fe09c88a28b37 0x368a2e0c56d0da5 0x2ec476445c98336 0x17be1978d5e8bbb) (w 0x17d635c870d0979 0x2cda2fbc3e712c9 0xc2c4b245fb83de 0x12f42948aea8bfb)) (q (w 0xd0a2ffc9cf0ad2 0x1aec36b8265005e 0xd0e18689ce805f 0xa4c1b28cef0739) (w 0x187e69689a28c3b 0x10c2313cb0d0261 0x187c4e746298c82 0xcec6f588268c3f)))))) (q (q (q (q (q (w 0x7bc2ff89c70c3e 0x152c4a580411392 0xa4c4e789d30df6 0x18ee1a18911139a) (w 0x128419285030cf9 0x20b43d8861f1a4a 0xd7470d87a51442 0xa4c31d863f16f2)) (q (w 0x271c02089c9139a 0x252c1a189110bfe 0x273c4e986fb0a96 0x140c3008a5c8a07) (w 0x17d2281c9cf13a6 0x140c09989cd0c02 0x27242a5894b03de 0xd0c48889cf0082))) (q (q (w 0x17d44e64133897a 0x272409985d50bb6 0xd0c48889cf0082 0x11c415d81fa8267) (w 0x15a20fdc1a50ebe 0x273c2fe89cf0266 0x16721a1c6a70267 0x1b5431e4503857e)) (q (w 0x3440e689d08a97 0x1aac16240d1864a 0x17d61d6830e8b3b 0x17d409e837b061d) (w 0x16bc12e8044827b 0x371c09e404583c6 0x78e4c8813d8df2 0x17f639285290e3d)))) (q (q (q (w 0x21dc50282951721 0x27cc4e789e912ae 0xdc0de85ff8d56 0x137c31e85af0592) (w 0x134c34f804512ee 0x2d340018210837b 0xdbc1b6877b17f6 0x154408680330f5e)) (q (w 0x281c4ee864103de 0x27cc4e789e912ae 0xe340de85290d56 0xf742ea8409078a) (w 0x1a6c26981e30046 0x41c1dc869f008a 0x120c240848507e2 0x180c2f88437084a))) (q (q (w 0x924112842d0c0e 0xc3c11983cd130e 0x8941e6842d0c0e 0x6f611989870492) (w 0xcbc5dd80330f61 0x14dc4ee889d034a 0x25c450385c30a52 0x273c4f4891d13fe)) (q (w 0x1140f186030d56 0x120408383b90d3e 0x181c2f8848307e2 0x8941e68425085a) (w 0x1a6c26989870492 0x6f60de82f30466 0x79404a854b05a5 0x41c1dc8045037a))))) (q (q (q (q (w 0x1a7c351843707e2 0x9242168603084a 0x6f61e689870466 0x25c444e8779058d) (w 0x27a44ab891d13fe 0x6541f381d10d4e 0x11840a680750b5e 0xb1408485350a66)) (q (w 0x180c30382250d3e 0x101c02d84d50176 0x10b42f884d3037a 0x8cc12483cd084a) (w 0x17fc01b41e3930e 0x6c41d28d930dee 0x137c2fa830f078a 0x13940a684d312ee))) (q (q (w 0x84417983fa8423 0x2c6c4ef42118896 0x1ec450e86af13a2 0xe1c1ae80370732) (w 0x210c18781c305d6 0x19a40628211071e 0x6540f3822b04a2 0x149c230814d0b5e)) (q (w 0x137c27285350a66 0xf7430186070d46 0x15c02d805d0b6e 0x10b42f884d3080e) (w 0x8cc12483cd084a 0x6f405d81e308c6 0x89434f898709aa 0x31622a854080bb)))) (q (q (q (w 0x261c26a805d00d2 0x115c31e41bd8466 0xc3453581db18ee 0x135434f83cd0136) (w 0xb8c2e1409b80ba 0x134c11981bd0206 0x11e400a409b8136 0x70e1428e64837b)) (q (w 0x2ea04dc6ab0135 0x29ac214845708f2 0x135434f83cd0c16 0x1744c382330492) (w 0x133c58e81bc83b7 0x4320dec69f0852 0x190445f895706e2 0xeb45318e71109e))) (q (q (w 0x4ac02f41e3871e 0x386c107895703d2 0x1ed41ae8a210efe 0x284c2eb86f90f62) (w 0x1b240f189710bfa 0x1a6c1dd89ff052a 0x19042a885f88257 0x78c09e8a0683c7)) (q (w 0x68c14a812b008a 0x27fc4f48877113a 0x1aac099891d13ba 0x1a7c2d781d109a6) (w 0x11634d853709ca 0x22740d1829503c5 0x27744ff89e910ee 0x1aac095c133123a)))))))) (q (q (q (q (q (q (q (w 0x14dc0228b0b006e 0x134c34f84df0b5e 0x1be43c68a62808b 0x1eec0198a071616) (w 0xa5433e8833104e 0x27744ff89e910ee 0x18843558133123a 0x11fc256847b008a)) (q (w 0x17c420f827908fa 0x6f42ea86070c06 0x1a6c1e6809b0d92 0x1a4247824909a6) (w 0x261c26a823300ba 0x45c16c403383b6 0x38d44ab88bf03de 0x1be46e38a6306ba))) (q (q (w 0x4ac0d18a071616 0x1b242348537113a 0xa544f489dd0266 0x11648e89ff10ee) (w 0x69c37881e3140d 0x1141f389710e4e 0x27a44ee8133091e 0x24744ff8877052a)) (q (w 0x1c3538074808b 0x1904122894a8137 0x27244e689d3058a 0x26e04d85f71222) (w 0x1ed40e881ef14f1 0xad42d7894b08ee 0x1b446e3891110de 0x11a40038497093e)))) (q (q (q (w 0x1c9a09ec38f0e4e 0x4f42fb800707ce 0x26c37886f906ba 0x10a42ea85f1008a) (w 0x11f4256847908f6 0x115417180bb0956 0x1a40ed80330212 0x1354269824900ba)) (q (w 0xf34119869b0d3e 0x302c07c4033930e 0xf3428d85271ae2 0x16144c3802100e2) (w 0x12b460540458066 0x1a62f8816280bb 0x109413c85090189 0x4b41fa81810a02))) (q (q (w 0x1aac22d409b80e2 0x170a05dc3cd0066 0x116c30581fd061a 0x261c01080450136) (w 0xf3401983eb0b0a 0x34b42e140c58176 0xc2c1528b8e827b 0x51c0c5813d0b86)) (q (w 0x9e407c85090a1e 0x116c23c805b00ae 0x16144c3802115ae 0x115405d83cd07d6) (w 0x9e42e140578066 0x80c11a819280b7 0x307c4b8413d9712 0x70c0408325065e))))) (q (q (q (q (w 0x2004310876b105a 0x154c2ca8c9f100e 0x2060d1829513e6 0x22fc738813d00bd) (w 0x4ac50386bb0102 0x1e8c23e847f10ee 0x110423384ad08f6 0x27a444e891d00b6)) (q (w 0x175430389dd13fe 0x25dc24780570852 0x1a456b80e308b6 0x26c05d813300e2) (w 0x16144c38021008a 0x3141e6803307d6 0x15e25388e6808b 0x109430383f100b5))) (q (q (w 0x1c405d8045085a 0xf3422d89870042 0xee2022c0330b0a 0x16e216842300e2) (w 0xef4214807d0a5d 0x261c11983b9132e 0xcc2c283cd08b6 0x259a02fc0450c06)) (q (w 0x250445689690bf6 0xc4401b82a5120e 0x1ae434281470b62 0xc2c6ae82fb061a) (w 0x130456b83eb09be 0x1484287850900d2 0x16c25584550036 0xcc11989870b0a)))) (q (q (q (w 0x180c038842907ea 0x14842e183cd008a 0x115422d805f0036 0x1614301805b0956) (w 0x8cc1e689870066 0xcc22d86ab008a 0x14a424f4033879a 0x11624f846e806f)) (q (w 0x123436180ad0479 0x17202dc6590b06 0x14a42e1405d80da 0x22fc3808a6080bf) (w 0x69452a40698d76 0x364715406d8c82 0x1d203ec55f07aa 0x1d635586a70a52))) (q (q (w 0xb4a040c70902e1 0x128c15b409b83c2 0x13640448c4c815b 0x244403e80ec8177) (w 0x14dc48f407d87de 0x96c2f540c58d4e 0x134c6ac85ea81db 0x229c09486a7123e)) (q (w 0x1d448986b5030a 0x2412095c3ef1222 0x151c2a680e71bea 0x246c45389e30aae) (w 0x4ac49080ed051a 0x20fc3dd8a731b5e 0x242448b86b51082 0x1a9c48f83ef1222)))))) (q (q (q (q (q (w 0x1d448981a5121a 0x1f2095c0c51106 0x1f6353891f0a42 0x4d62a3857f0269) (w 0x8240a683dd085d 0x172445381290362 0x28dc0838707077e 0x29cc1d985eb026a)) (q (w 0x4ac41f89070fa2 0x314441807d0d6a 0x1d448988c7121a 0x1a9c48f83ef1222) (w 0x15fc2f54035806a 0x13f2062c27700fb 0x134c062807d01ae 0x247203ec035123a))) (q (q (w 0x220a062c0351e56 0x241c07d80fd0ca2 0x35e01a891d060a 0x128407dca571da1) (w 0x67c2ac80c51236 0xc144838041122a 0x1f44538035123a 0xd6c13c40c5921a)) (q (w 0x248407686fb01fb 0x134c2948913018a 0x2472062c035123a 0x2b5a083c03516c6) (w 0x244c083892101ae 0x229c26980c503f2 0x1742f540c580fa 0x19044758b0f079a)))) (q (q (q (w 0x41c48d89131242 0x10448a87d303f2 0x1f44538305120e 0x17601a891d018a) (w 0x24340cf84a108d9 0x246c320805d06d6 0x35f42a38041122a 0xc1448384d3018a)) (q (w 0x1f44538035123a 0x244c172851e80bb 0x3cac06284d300ba 0x9e202ec035123a) (w 0x17449080ed0afa 0xc2426980c51afa 0xf5a02ec035123a 0x14a4027407d806a))) (q (q (w 0x1f601a891d00fa 0x3161b281170bdd 0x35e2e2836b18cd 0x114c46c8d630d49) (w 0x1aec0c580ab1be2 0x29746a185eb0916 0x359c1c08a7d05f6 0x2ae01a891d0612)) (q (w 0x6bc4308b0f1d81 0x229c3db882d0156 0x17bc062875f021e 0xbec53e8905065e) (w 0x1744888a5d0baa 0xc1448381a502ce 0x246c31f8d6706ba 0xc246a185eb0cb2))))) (q (q (q (q (w 0xd448e807d1226 0x3cac036891a8157 0x241c1848041122a 0x2e4c01a891d060a) (w 0x248403e891300ba 0x247418483af0156 0x314453406d806a 0x14cc44183f7034a)) (q (w 0x244418289070a6e 0x1b401a891d00ba 0xd417d891c80fb 0x24841238aee8157) (w 0x1b42a38305120e 0x1744888033121a 0xd448e8041122a 0x1f4489405d8156))) (q (q (w 0x247402e85690a52 0x1760558905006a 0x17ac23d84870d19 0x1c3403686010c5a) (w 0xd448e805d1236 0xd601a891d0612 0x15c448e405d8836 0xd601a890f00ba)) (q (w 0x166a02ec03f0195 0x2d54169406d8d5e 0x2ae01989c480fb 0x273a076c4db07f9) (w 0x387a083c9af1a22 0x2112095c8450082 0x5ec24b41358aca 0x10fc38984c70d26)))) (q (q (q (w 0xa4c1c98337148a 0xd2c00386c90502 0xb7209ec4ef004a 0x21043d4800705fe) (w 0x13c20a3c0250446 0x2a7a0b1c1a10a62 0x11cc28384190936 0x111c39a89c50062)) (q (w 0x22bc0b483330652 0xb5c0e58397137e 0x84c0e8849703d6 0xb5400282151c52) (w 0x17a43648403000e 0x1e143dd8839106e 0x88c41f87d11082 0x44c27780250696))) (q (q (w 0x13c409e81470232 0xc600380250876 0x1c018816310d9 0xc627780250696) (w 0x17b424b83e113f9 0x131c34986970c7e 0xcdc522886d0e26 0x1b2414082930522)) (q (w 0x20dc55e85e9000e 0x13bc012834b0446 0x9400382fe827b 0xccc0f58764828f) (w 0x1dc40f881a9115e 0x1cbc4e285130eee 0x19403184470e6a 0x10fc018849700ce))))))) (q (q (q (q (q (q (w 0x51c64a839d072e 0x1eec3d48785027a 0x17a41118841106e 0x1c2c582d5000a) (w 0x941a586c90806 0x1aac181403189de 0xc60188063806a 0x1ec209ec1990189)) (q (w 0x14a4285414793f2 0x3060d780c082c7 0x58a0b4c6fd0ab5 0x14dc285416389d6) (w 0x174a0bdc4eb02e3 0x16c50341818b42 0x72c4f484051e5e 0x2e8c01a822f007a))) (q (q (w 0x294259834503fe 0x23e420487e90656 0x58c4ee84eb0a16 0x43c0bd889d035e) (w 0x49c4ab81251ce2 0x4b454089ae807b 0x4a401e89ce80b7 0x58e03384f6807b)) (q (w 0x274a0bdc6ad0091 0x25220c9c9c5004a 0x9443741a98d52 0x14e41aa41bd90da) (w 0x8ac11a825501f2 0x85c7738d670ce6 0x8820edc6fb0082 0x1acc09941e18c82)))) (q (q (q (w 0x7f60fa89ce83c7 0x1eaa0ffc52903c6 0x1ab40904211835e 0x85e35489dc8427) (w 0x886091812d132d 0x28dc05c83011a39 0x201c3dd8d80844b 0x69c45f84a30b22)) (q (w 0x21dc2de8547135e 0x154028807100de 0x146162895700d6 0x84a02ac3351675) (w 0x21da037c69b1b6e 0x22743dd81b9056a 0x6546b58055100e 0x1c60e6812080ab))) (q (q (w 0x151c45f836500a9 0x1c403784fd145e 0xf9c4b88051029a 0xb144ab8a7d025a) (w 0x2a8c00440518266 0x129c4d7887700f6 0x29cc2ca848f0942 0x22fc0cf8d810f72)) (q (w 0x3ac2a385810572 0xb144ab800f002e 0xf9c4b889ff0526 0x22fa004c13314fa) (w 0x187431f84f51c9e 0x6540f7868f0c26 0x1a7c1ee8aa30e4e 0x16c1808df313d2))))) (q (q (q (q (w 0x2e427e8501044a 0x1444ff82930012 0x5c1f3897101d6 0x29f4181812d001e) (w 0x162c09982c512ae 0x37415c84fc8013 0x19c2d3401789a6 0xb4c2f0887703a2)) (q (w 0x1a8c1ee89e9037e 0x2b7465e805b1be6 0x3c075856d0c8a 0x1461628a7d025a) (w 0x2704028800913b9 0x4cc09683e7002e 0x5e18180348013 0x1cc426c8cf909cd))) (q (q (w 0x26dc2a988b480a3 0x16e0f78b4880ab 0x1be020812311bd 0x6a038c033128d) (w 0x1e42075c5330a42 0xe641cf83610512 0x22d2091c471064e 0x1aa443642258d52)) (q (w 0x67c43e422b90ee 0x353c0ce4235834a 0x91e3538120833b 0x9462608603157d) (w 0x9564a580070891 0x3e62bb857d01f1 0x383a059c1b90165 0x14ea142c5390a4a)))) (q (q (q (w 0x181453342b78a6e 0xb5e11983b68593 0x84164852f168d 0x116c3ee82d7077a) (w 0xb2611983bb05ae 0x9fa16cc59b0805 0x11ec021427f8982 0xb7624b85608087)) (q (w 0xba206cc43701b1 0x1cc07f42e38afa 0xb960208d1c81ff 0xc1a0b5c03302d5) (w 0x8cc05c41f983f2 0x70e2ed81c28173 0x90a174c041186d 0x7402342438082))) (q (q (w 0xbae0208716808f 0x162217fc5df0489 0x6b400043018372 0x2ee00980ba8003) (w 0xa017c233005d 0xc3401a400383aa 0x7561558034835b 0xd2155c6050069)) (q (w 0xab401a43038be6 0xbde17b8034855b 0x80a01ac1df0069 0x81c10041df840e) (w 0x80e10382048403 0x184a0f3c20703cd 0x81c03f4205840e 0x81e337828a80ff)))))) (q (q (q (q (q (w 0x18b42d486010815 0x1f5c01082d7077a 0x1a9c145c7dd0592 0xa2e356828a8593) (w 0x16a42d6825703cd 0x2584019896284af 0xc1e13a8200860b 0xc2616481ad132d)) (q (w 0xef416b82570ad1 0x180418482c9132e 0x95e01082c9132e 0xb262758031093d) (w 0xb5e020830b12d1 0xa4c70d87611b01 0x15ac09a430986ca 0x80e0508202826b))) (q (q (w 0x95a186c0071341 0x4e423e82b31952 0xfcc45185f10b42 0x49408f82568273) (w 0xde43b0811c823f 0x1ec408e412586ca 0xb7c45c8a2106ca 0x1bc208ec10f0252)) (q (w 0x160409482e5063e 0x21c26d82568567 0x22e455a8a2f1506 0x277c0f7811d024a) (w 0x2e5437d894d13b6 0x2754696856905f6 0x277418589670082 0x47629b84c8810f)))) (q (q (q (w 0x1742001c35f0005 0xb1a16fc4d30e9e 0xb6c5fd83e90006 0x1e5c3cd8a210f02) (w 0x86c70d400383de 0x20d445c81db06ba 0xcbc4ed8293138e 0x86e4b3804113aa)) (q (w 0x11ba07ec4d301f9 0x32bc4a642df85be 0x276c6fa810f0526 0x174412d857d1ab2) (w 0x66416f89d508de 0x2254269828d1172 0x15a44ee83e712ce 0xc3e1ec845e85bf))) (q (q (w 0x2e0a188cceb1a19 0xd618185a1006a 0x642181c1c70271 0x79a192c501027e) (w 0x180c25b41e78546 0x134c18842a38796 0x56477982568623 0xc9e0c6819102ae)) (q (w 0x2252195c0330635 0xc2c4ef811d0436 0x13ac5ca85690d5e 0x253208ec31b035a) (w 0x47608e821b85f6 0x27541f085e10305 0x4744f0821b0082 0x259c0d6832b134a))))) (q (q (q (q (w 0x12cc17c411d8616 0x1120c1c5a10bda 0x11608e89dd09d6 0x4761448e0d05b5) (w 0x42a144c4790819 0x18cc041846508aa 0xcc4d9410b8d76 0x2fe05f827885b7)) (q (w 0x5400d801f04ad 0x7e296851d002b 0x7a17cc4ef12c5 0xb140ad417f82fe) (w 0xc6412b431b8c5a 0x28c10143199096 0xcae02289c68407 0x57a04ec2410139))) (q (q (w 0x128435d835d0726 0xa1614288868483 0x521a2c8110029 0x52048c22d0122) (w 0xf9400a422d8216 0x521aac4010252 0xd6e12d85390a4a 0x6bc36583ff0029)) (q (w 0xefc350807c86c3 0xa2a03ec5b10b56 0x4e00e80130032 0x238200cc1a50419) (w 0x1bfc0bf40138026 0x42c2c38014803b 0xf1a085c25b0dfa 0x366400f417f834a)))) (q (q (q (w 0x1c24623822c841b 0x12542a78596845b 0x69400c8c1501ce 0x147413f8ac08033) (w 0xc442f89a1116a 0x45c1b28c9c8063 0x14041ee84a881cf 0xa2e0cc8d3284ff)) (q (w 0x7da1b5c10f04fd 0x19da0fbc6ff0b82 0x18fc40b8431089a 0x6541ae8ea686db) (w 0xd3a1b7cbbb1a4a 0xde61fc81cf0d46 0x8f410781d1067d 0x5213ac1e904ea))) (q (q (w 0x149429c84e706f2 0xdb437c433f8202 0xe7415d835d00f2 0x53c3b4436d8526) (w 0x1ad442087a905c2 0x31cc132414f83de 0x26e1a6809a85c3 0x53e2ef836b029d)) (q (w 0x7a1a6c6a90761 0x268200fc38b063e 0x166475384a11942 0x1b64643839d06ba) (w 0x193c43681af0252 0x22d435d883f14e6 0x1ad442087bb1b02 0x18c4df82930bca))))))))) (q (q (q (q (q (q (q (q (w 0x63a1b5c6a9069a 0x8fc4dc81ef0386 0xe2471a8d25067e 0x26841b084a10482) (w 0x694448827b0a72 0x321c436812906d6 0x20b46c0864f116a 0x20f43dd87a914e6)) (q (w 0x1b6435a8841107e 0xd342f289bb0026 0x270c03189bf0526 0x63e35489b70d56) (w 0x70e378869d0135 0x258a0c7c6a7031d 0x63e354818f09f6 0x168405486610401))) (q (q (w 0xf2c45186430be2 0x7bc5c28a7e8153 0x18fc13e89b908ca 0xe2c118820d0526) (w 0x4c4e186ff05f2 0xd3435489bf0bca 0x1a9c355818f00c6 0x8362bd8014831f)) (q (w 0x1634693844f1bed 0x1d2439784a119ca 0xb1c7148bfb004e 0x1ea414981ef1c4e) (w 0x20dc50e88410f0a 0x20f4416883f0fa2 0x2ca013c5e50d6a 0x11c0008257030e)))) (q (q (q (w 0x388c15b815f0b06 0x22d443680130942 0x2a3c1498d811ca6 0x21043dd80191122) (w 0x29cc327859d1292 0x1aec2f286b5107e 0x1aac1f389631386 0x26fc0c789b5136e)) (q (w 0x1aa403189bb12f6 0x268412582b68003 0x224401389b90002 0x25246c08019116a) (w 0x270c327886d0b3a 0x26dc4da897b1376 0x29cc42087bb0526 0xf9c4b186b5107e))) (q (q (w 0x26fc2f2818f0d56 0x635380630d52 0xa4c14588910a62 0x18c4df85e505f2) (w 0x1aa4000821f116a 0xc44a44019858a 0x1bfc0c789b50032 0x1ad442087a905f2)) (q (w 0x1aa44df85e50002 0x1a9c35489c300c6 0x6603c8c7e8003 0x9e4f885e3060d) (w 0x734085865b08c9 0x1b042bb82e88063 0x9c0ad862f002a 0x2ba023c65304ce))))) (q (q (q (q (w 0x309445a889106ba 0x1bf4611835b093a 0x25240008bc50026 0x1ad442087bb0d52) (w 0x151c6b58c8680f3 0x1ad441f8a7300f2 0x1e635489b70db2 0x2f14610863f1bd9)) (q (w 0x2ce03186b50002 0x2cc64383651855 0x18c35486d90d6a 0x1e635489b900f2) (w 0x308c45a80551ad5 0x26d44db80010dfa 0x1ad441f8a730d52 0x1aa44a48bc500f2))) (q (q (w 0x22d429c820c80ab 0x98c0d2819f1122 0x270c37e85471dce 0x343a059c0010d52) (w 0x22d44368d0502fa 0xe141c382b50c6a 0x4c1ae837f0dde 0x270c059815f8dfa)) (q (w 0x21043dd86a90002 0x18c35a883f14e6 0x26dc4a480550d4e 0x15603c86a9136a) (w 0xc8c04181610029 0x119471a8d9f057a 0x34ec35584b108b2 0x400986bb0dfa)))) (q (q (q (w 0x20dc02a8cdf116a 0x1aa403c89b50d6a 0x2ec039834480ab 0x15602a8bc48107) (w 0x400986ab02d5 0x151c67289a1178a 0x26d435a883700aa 0x15635489b900f2)) (q (w 0x26d4057835b1121 0xd741c3815f116a 0x1bf406788c91616 0x29cc5e286530026) (w 0x26dc0008055107e 0x18c35a88410f76 0x1e635489490d52 0x4c4da810b008d))) (q (q (w 0x15432986a9071e 0x18c03c82d50002 0x8dc5e240478d56 0x1aac0238cdf116a) (w 0x400986b5106e 0x11e03c80550d52 0x2f1411685670939 0x11c00080130d56)) (q (w 0x173a02ac6a91292 0x18c70d835d0102 0x21043d486a90002 0x8b203cc6a91386) (w 0x1e44dc80f10d56 0x11c35480131386 0x1a9c02a86b50002 0x9c4648bc48027)))))) (q (q (q (q (q (w 0x177c4dc80010b3a 0x4e35480630026 0x1aa4009804b12c5 0x2c02000c0010cde) (w 0x148400a4013826e 0x12e299825b008f 0x156269874f04f1 0x279a03cc0f30171)) (q (w 0xefc5ad8955029e 0x413b845f07ba 0x20fc3e888370bd2 0x48435d80630446) (w 0x15409040818d56 0x20604080010d56 0x4040804b0241 0x43c65640818d56))) (q (q (w 0x25f411a84fd134e 0x134c14680550a6e 0x12c4d68293128e 0x404089b112c2) (w 0xf9c0008df500c6 0x1a9c00080330d56 0x429b82de8097 0x11bc02586ab00c6)) (q (w 0x12e00080750096 0x15f42bb85330029 0x1aac09080010096 0x18e0dc88108097) (w 0x372025c6a70095 0x91a03ac4d30212 0x66c45640818d56 0x52057c2351112)))) (q (q (q (w 0x263413840b38966 0x128431440bb8c2e 0x23c71a8326819f 0x11b2078c2330112) (w 0x42e2aa84910c96 0x270206cc0d91089 0x52a09bc6b10a6e 0x95a0a7c95703c2)) (q (w 0x3de26980f7059e 0x51e19781470295 0x3620afc6af1741 0x2e5407c40d984ce) (w 0xa4c250809681f3 0x5ae0a9821a812f 0x30a092c1ef0249 0x255a061c13f0472))) (q (q (w 0x15643a0418785e6 0x7861108d58831f 0x356427e85151089 0x86e61e87e8841b) (w 0xa40ea82ab0c5a 0x148c00a41d5871e 0xcc286421f8a6a 0x8c612d87e8845b)) (q (w 0x8f211ac7370029 0x8cc1b942378466 0x8f611987288473 0xa7211fc23308c9) (w 0x8cc1dd42418466 0x92e11987a0848f 0x136212dc2331979 0x8cc1be42638466))))) (q (q (q (q (w 0x75e11981d684e3 0x36a13bc2331dc9 0x8cc1b440db8466 0x9f61198e3484f7) (w 0x2f2124c2330491 0x8cc0b940bd8466 0xa2e11985cc82e7 0x8ea0bec23302f9)) (q (w 0x8cc180423b8466 0xade1198aa2853b 0x367a028c23300a1 0x8cc05f42df8466) (w 0x9d61198274817f 0xcea018c2330061 0x179c32081ef15b2 0x134c6ac82788467))) (q (q (w 0xc064e0812905d3 0x9a2183c27b04ad 0x22fc2ac83710336 0x27744d784a10602) (w 0xcf2134c18713fe 0x1ac413443238a8e 0x281c05f850c84d3 0x2fe4b8889d04d2)) (q (w 0xc441cd88cd0441 0x3dc207426989a6 0x134c13480350442 0x8b405f85c2806b) (w 0xcbc17b814e817f 0x89c6fd40f793d2 0x134c14688bf04f2 0x53e358832f1382)))) (q (q (q (w 0x134c30c8d5901d5 0x255c358812f1382 0x277407b8a07029e 0x2fc44e85c313fe) (w 0x227419781a50506 0x27fc4d784a1017e 0xc0450240f793ba 0x194435786b1117e)) (q (w 0x15602a89c0829f 0x15426982cf0069 0x53c50386b11382 0x3dc4ee80bf113a) (w 0x16542a38078806b 0x1ac43dc89c114e6 0x3dc01a8293073e 0x6944ff89af0942))) (q (q (w 0x277405f889d065e 0x14a44e04035845a 0x1563578a050d62 0x29cc6d14035806a) (w 0x1e61b88e1b0f4e 0xc7c28080430d25 0x2f431682210512 0x1484299884501e6)) (q (w 0x27044b880350052 0xc1a021c6b10b86 0x134c16780d901e6 0x74414c8d22817f) (w 0x1e640a382cd0a8e 0x366197814b0f66 0x3607280e90019 0x288400682ab01b1))))))) (q (q (q (q (q (q (w 0x52c57887b103e6 0x8c4503865106ce 0xcbc01a899509d6 0x281a006c89d034a) (w 0x2814118800d087a 0x69419780350d5e 0x36021850d113a 0x27a4006805513b9)) (q (w 0x356407585c2801b 0x255c30c812f09a6 0x2702006c50d001a 0x3401a86b1017e) (w 0x79a006c50d0066 0x180c151851700ee 0x19c14a8232806b 0x170c09b800c8087))) (q (q (w 0x11e44a98996801b 0x55c4c480c90112 0x8440c58b23072a 0x4a40d5857f014a) (w 0x67c2ac80fa80ab 0x188c26d829c80ef 0x454088872e81b3 0x3ce0f78ace81cb)) (q (w 0x1e143e6882d040d 0x3de40387ff1002 0x2de207dc63904f9 0x201c31f87bb154a) (w 0x26e2088c59919ea 0x1bec07e41158d62 0x4be020811481fb 0xc920a7c1ad0019)))) (q (q (q (w 0x219c09481af0646 0x43402188ad06ba 0x363417d8941031e 0x1044b486410942) (w 0x10e18589750616 0x9e40d282270bdd 0x134c0208537112e 0x1044f683670c62)) (q (w 0xba43578c2882af 0xc2446181291702 0x2e020abc15702a6 0x209c0948a311866) (w 0x253c03b80cf1156 0xbec250804112b6 0x10c0208d8d02ae 0x33e0a98a4e80ef))) (q (q (w 0x10e03b8043025e 0x10c0abc6b115d1 0x5ac4f0404380ee 0xc2c02189d512ce) (w 0x6cc19240438082 0xdc445681290ade 0x1de4b4810d06ba 0x190403b82fb1281)) (q (w 0x1de185804112d2 0x1e1c5d785cb0885 0xc2c03b8974821b 0xc5203bc0411b1a) (w 0x10408a816b8a52 0x13c09288c2831f 0x54c269852914f6 0x4360d9810c83cf))))) (q (q (q (q (w 0x63c0a981e7149d 0x1de006814f00ee 0x10c03b816b02ad 0x52a021c00d029e) (w 0x14dc17e4077865e 0x28843d880771136 0x1abc0f78a0115da 0xc2c4b7804113ce)) (q (w 0x5ae17d895482af 0x55e50189db02ae 0x3418a852905f9 0x53c006804302ae) (w 0x14f410e8cba8087 0x2b7a0abc6fb0082 0xc2c5c7830b01fa 0x129433c87a4831f))) (q (q (w 0xd644ea88711c36 0x29b4647819d0c42 0x8431f8d95062e 0x28dc6a1892906ba) (w 0x99407c8ee7076a 0xacc07e81570a72 0x1bc18586bb0df6 0xa4c020839b1b1a)) (q (w 0x104318402185aa 0x22e409289de80df 0xc2435788c081f3 0xa3403780f9051a) (w 0x55e14f89ea81f3 0x1dec1b782cb058d 0x160434d827f0f62 0x6766c68129145e)))) (q (q (q (w 0x67445a86ad1181 0x3e40ab85c70612 0x860c780410042 0x22ac250819f0221) (w 0x1bec17d82b3129a 0xbec5c640f98d76 0x3634149802101f2 0x7a010c041031e)) (q (w 0x7e200fc1f70286 0x1c142b6873f0286 0x8400f831481f3 0x3f417e40218082) (w 0x67c07940fd8042 0x3cc18e88bc81e7 0x276c07e8a0113ce 0x2554185896f0082))) (q (q (w 0xbf207ec02105f6 0x10c01080fd01f2 0x251a010c14f001a 0x26cc0a9804385f6) (w 0xc2c4b08041134e 0xcc44d840f9935a 0x1ec4159836f0df6 0x4a4517827f0d36)) (q (w 0x363418488b31912 0x25844d68041134e 0xbec4a386d90616 0x7c09289b081fb) (w 0x2694382810d1166 0xe6c17d894701fa 0x269c4d6896101f2 0x104185814f0042)))))) (q (q (q (q (q (w 0xf2c6d64021801a 0xd5434f84db0492 0x1ac418240f9945e 0x4ba07ec30b0812) (w 0xcc067410d8066 0x2eec0d28284819f 0xf742dc88130f76 0x5458e869f09fe)) (q (w 0x22ac0948401083a 0x33c4ad8f3d0e72 0x176c149860705f6 0x4962008264819f) (w 0x54c18488a11186 0x162c39180cf065e 0x22aa097c30b1a5a 0x256c6818739024a))) (q (q (w 0x162c39180cf025e 0xa4c69682fb0616 0x27840a9894c819f 0xbec06784c91dd2) (w 0x434357803305fa 0x762067c0fd035a 0x219407c80330612 0xbec0678607022a)) (q (w 0x1040d680fd0066 0x255407988bc821b 0x21c08a810d16d2 0x1b6c37d80f9054a) (w 0xbec6968607019e 0x3f40d680410066 0x2e3a010c00d0042 0x21e18586011b9a)))) (q (q (q (w 0x33e02085fb12d1 0x28244ac8147113d 0x40c07582fb0d5e 0x35642a3801b01ba) (w 0x1042698b810622 0x6e20e8129010e 0x6c3008dcd02bd 0x23040cf80788037)) (q (w 0x19b44ac40798d5e 0x1e631880791156 0x28244ad80f31185 0x3cac17d807913da) (w 0x6c0d680870082 0x6c79584d08037 0xd400a401b972a 0x22b401ac401083a))) (q (q (w 0x25d402081ad019e 0xc2c4a0801b0616 0xf441ab407985f6 0x1314719842d0476) (w 0x1dc43c889f00f6 0x2bb451087b10262 0x1abc4f58a0903de 0x6c30687d30082)) (q (w 0x22aa043c1ad00f2 0x256c4ac866d006a 0x6b417d8079010e 0xd600d87d30082) (w 0x6c01a87d309a1 0x360068021172a 0x6e17382030321 0x142a010c745073d))))) (q (q (q (q (w 0x281a01ac00d0066 0x128400689cf158e 0x154c0344079935e 0x1a600689cf0a8e) (w 0x1c043f482771dcd 0x2814285897100f2 0x3b7203cc9ff001a 0xbc2043caf7090a)) (q (w 0x344e788bb0ff6 0x156a067c9ff135e 0x33c5038a6306f6 0x34502850b12e2) (w 0x22fc0cd8a10819f 0x28142858079019e 0x28142858033001a 0x7544b84079801a))) (q (q (w 0x86a067c00d0a16 0x2f605e862d0bda 0x142c50f80dd93d2 0x61c4d7800d139e) (w 0xd400689cf0aa2 0xcc0348106806b 0x255c47b87a71656 0x281c0eb89e905e6)) (q (w 0x1e401480cf006a 0x25c40068a050a16 0x3dc52640358d5e 0x273c2a889af0bce) (w 0x19ac0c04069801a 0x3040c487cb0402 0x2d9203cc1b1010e 0xeac35f86d70c42)))) (q (q (q (w 0x1e414082410752 0x128450282f30b16 0x281c75a89e90bce 0x1e64d789ff139e) (w 0x28c436b84791309 0x2943fd825d0192 0x8043f482f10fc6 0x8e41d083a30182)) (q (w 0x1e41ae8377074e 0x162c44e806910ee 0x22fc0d88a41021e 0xd41798957022e) (w 0x27a4502850b12e2 0x344e78a071d6a 0x281203cc9af13fe 0x14dc03c4087826e))) (q (q (w 0x1e60068a050a16 0x30627483bf160d 0x3260358073048d 0x21dc04380691139) (w 0x52406084d70192 0x281c2a8807900c2 0x344e78a050a16 0x26bc4ff85e70942)) (q (w 0x2f6430a40699482 0x43c03487010642 0x255c08b88bf0362 0x142c4b8803505e6) (w 0x1a600689cf140a 0x142c3fd8ce501b9 0x26bc00689cf140a 0x1fa42598ec680f3)))))))) (q (q (q (q (q (q (w 0xea043c2af0a16 0x17541f08ce5077e 0x135c10d89e909d2 0x52412b862d017a) (w 0x21c035807300c2 0x1e40bc8877055e 0x26bc0d88a070aa2 0x142c29b889d139e)) (q (w 0x1fa201dc00d140a 0x1a4014803b0b76 0xbcc4ab8117117e 0x2814285803512e2) (w 0x142c019800d139e 0xa6357800d140a 0xd60d28a7700ed 0x193201dc551028d))) (q (q (w 0x5c4502406986ce 0x273c01d889d00f3 0x1abc5038029001a 0xcbc3ae82f6810f) (w 0x1e205ec551034a 0x27fc05e889d0d5e 0x21c4ab8a070052 0x2f600689cf135e)) (q (w 0x21c060c2f712ad 0x273c1a389ae8193 0x10d2067ca07001a 0x48c6d78c010792) (w 0x3760d287b10ff6 0x2b60568a750bad 0x36bc60083c90829 0x37451881a50aa2)))) (q (q (q (w 0x9ac1ef8b1a81d7 0x28c409188250aa2 0x3ac40387bb143a 0x2f433780dd019e) (w 0x26bc064899513e6 0x273c5038029034a 0x1cc26e40cf801a 0x3ce477821e81d7)) (q (w 0x3ca07bc38302d9 0x56454640f38b16 0x265c13882370142 0x14dc0798089011e) (w 0x270458180eb01ee 0x21dc72981270276 0x15446ce80ad117e 0x26bc0438957140e))) (q (q (w 0x2f42c5800d139e 0x33c44e80290192 0x21c1988078810f 0x33c44e800d0052) (w 0x6d44034079845a 0x1bf43f48d171316 0x1ee45398056810f 0x21c4ff8297073e)) (q (w 0xa419781a500f2 0x1fa202bc5c3135e 0x2e741cc40898422 0x27fc250808906ba) (w 0xf42a3832f034a 0x1b44e0805710ee 0x344e789af0052 0x2260638578807b))))) (q (q (q (q (w 0x1fa416f84b3014a 0xf415686fd0a66 0x21dc0d7816700f2 0x273c03689c100ae) (w 0x58411b403d801a 0x6440c688450146 0x335a02bc1af0422 0xf42e1408f8966)) (q (w 0xb340158174807b 0x1cd43c580e90eea 0xf8c1b1835f051e 0x29c3af839f1c72) (w 0x1eec3ce876b143a 0x12842cb88070ff6 0x262a015c32f034a 0x1bf43f48b3b06ba))) (q (q (w 0xac053c9ff0b86 0x1e44f98995007a 0x1b44e0832f034a 0x273c4d7802912ae) (w 0xb1c731403d801a 0x1e2440c881d03a6 0x20b4539833b1b5e 0xa9c0108a210efe)) (q (w 0x1ec43da87b70f72 0x12845dd82930bce 0x222010c32f034a 0xb7c25980a50552) (w 0x21c43b87e9035e 0x170c4e086fd0a66 0x15242a7802113fe 0x1e436c89f3132a)))) (q (q (q (w 0x1b419781a502ce 0x344e789af12ae 0x29a043c029007a 0xf404380898eba) (w 0x26bc03c806d1382 0xcbc0d2800d139e 0x1aec52c403d8052 0xa9c4168a050676)) (q (w 0x12845dd82930f6e 0xa1c5c44087834a 0x15c11e808d097e 0x6bc0c880a30516) (w 0x2360398387024e 0x32c1f686811689 0x8bc154808b02ca 0x6340088073011a))) (q (q (w 0x461c38127035e 0xb0c69483c30035 0x644050801104ae 0x33443b81af07fe) (w 0xe1c0b3808713fe 0xcbc01e82f7024e 0x344d7802900f2 0x442a380888023)) (q (w 0xf417b806d1382 0x344e789af00f2 0x46014832f034a 0x4445f813d0181) (w 0x6e00689cf0052 0x2cea01ec1a514dd 0x1abc502816906ba 0x1d7403689ff1382)))))) (q (q (q (q (w 0x4445f85530036 0xa403c81a5065e 0x4600689cf135e 0x170c00881371139) (w 0x2772008c50d0066 0x1b44e0801100be 0x3ada008c00d139e 0x6e31585270a36)) (q (w 0xa62f083e100b5 0x231202dc19901ad 0x17e38485271d42 0x225c4508eb5111d) (w 0x3ad44b0406d9136 0x6b2039c96f12d2 0x1e62a4854f0042 0x3ad425080351dad))) (q (q (w 0x4cc2a880110082 0xec0b54035801a 0xc2c0208073006a 0xd600681330022) (w 0x25d44fd897700f1 0x1d7401540798616 0xcbc4fd897700f2 0x280c026830b12ea)) (q (w 0x44020806d006a 0x25d2015c00d0266 0xec099403580e6 0xac4d98043001a) (w 0x1b41858035034a 0x44020800d0266 0xae0068133008a 0x6b42ea82930221)))) (q (q (w 0x279c16b86b90942 0xd600880410df6 0xd7470d8c710f4d 0x93c08b88ad03b6) (w 0x340f1830b1482 0xd640d640438022 0x359c6a1835d0c7e 0x151c3ae81ac809b)) (q (w 0x10c197804d809a 0x10e25080110056 0x10c4a08d030099 0xac01a80110616) (w 0x87 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17114497145),(1,6267544374017579297857590547357737),(2,1491011),(3,139102516093015),(4,631424380373002425892116021300),(5,716154814057291909),(6,14429388853),(8,16643981365),(9,8191322758109539328135),(10,14631420108),(11,426024),(12,262462935697606835859867607044),(13,77078171670984389375025272),(14,1148557008704381143),(15,9408979020254428274903),(16,11510585530380419750598320479263254050956061777949),(18,16979255381),(19,9408924972108479905833),(20,255041945181172799619887079432),(21,76775644991600611342352437),(22,42540468493656437207741907895025860660),(23,77380661434356522011582621),(24,1148557009375387700),(25,1745097),(26,5172640919131031215401582014668832),(27,1139528367764086880),(29,38386973832963681350492189),(30,3579091736498079801373),(31,116561655931021),(32,2040039),(33,23112671034644961221713058292330231780062924111901),(34,15033172055),(35,139102516789452),(36,116556286443604),(37,17114521721),(39,138555177050236),(40,5172611198900157805622016743637044),(41,96718677764131257546252317),(42,2832532236048576030862349203718168373806301304),(43,5030587288745284311781628219367544),(44,436899197473046560),(45,4685864843627962032157),(46,524949448179206132652487876744),(47,77078171670984389374910584),(49,8892253978219175354504),(52,4685896368825353822240),(55,138555176042549),(56,117110202761270),(58,118211795853364),(59,96718751479049957876867101),(62,102767402575384749407903796),(63,7379346223155702169641),(64,2064505),(65,42374030966153729269544127122904227892),(66,1013423726283423879),(71,4888573283318027548572236979077265),(72,631414407325475580490993082518),(74,1062973771168653364),(75,38387564173814435047350303),(76,36573843402994766131421215),(77,801735851965055028),(78,13577312602188096708653),(84,77077544364581297017241641),(85,139651466641492),(87,864778000343506977),(89,1085487370991141009),(90,4612172442924493283345),(92,1080990919061856388),(93,210015244607553),(95,9150670555078157049976),(97,569512871704780454913102643334),(98,26296534901074885502820381),(104,77077913294952021734637629),(105,9335137995815453892814),(106,132506654974153),(108,569517405213497504517667848337),(109,1040453574142976132),(110,560806444330315277978652228222634265223197),(111,12986944728737727979552),(112,118207835955252),(114,14647012062339440762884),(115,1445703313504264223),(117,1116972981668618360),(118,1013428127551529107),(119,3099179116718851145732),(120,631416521322206814367288270989),(122,10000425012),(125,1148557009106755743),(127,882795697455374469),(128,10537312308),(130,69825498456095),(132,14295408692),(133,38387195238936259928244256),(141,11806479219254303629329),(142,1000349247404609903721594560550),(143,10671546500),(144,16912449588),(149,981897982155620454),(152,96718751479049957876768785),(153,14362280022),(154,9150598493086072537208),(156,9372026980363044200594),(157,712789),(158,3210026233041367851037),(159,126457260597391),(160,38387564205356125113475113),(165,96718751479049958212427805),(169,4685981958109330333737),(170,933476915841682148304714448951),(173,72846562344937013403631668),(174,36573843258877927512842257),(177,257513593465923039463133675537),(185,12819341489),(187,8560329696077853892743),(189,116556622135398),(190,132503634845841),(191,4464580493530641211421),(193,77380144857963513985286289),(194,1697926885017133087),(201,1144053407936053374),(203,539068416266718458408634578121970246172713),(212,116560447348790),(214,2039848),(219,8301967182756440096913),(221,138555176222774),(222,1139528367697166352),(224,314467903397302783790098489373),(225,633902377916765206679555047476),(226,138554573168781),(227,127008023060627),(228,9335070434673411792948),(229,139104396042404),(230,140204713058492),(231,1148536116573946015),(237,631425893781194083677647396917),(238,16712081633),(239,1035927981531652137),(240,9150553449942435790968),(241,16711860310),(242,11074052148),(248,15237582609869884022815),(250,117661972242518),(253,3568292112821534100119627774984186879459794973),(254,136353804877910),(255,139103322161238),(258,9150666052579047833641),(259,7464738912279246670979978561396753),(260,118211393142943),(262,74961333861926786275917944),(265,16912130100),(267,136354475016277),(268,4685968444013859553312),(271,14295875741),(272,1117010915222388856),(273,206716306792489),(274,116558836736030),(276,307041168527758110209454997532),(277,136353670103056),(282,968387183273828502),(283,12483674284),(287,139100905914420),(289,9371986386933435064372),(290,38387453524891682856165417),(293,981902929958609095),(294,4575296993365510701100),(296,1139543212849635529),(297,4464621029776719159328),(298,1139528365683712054),(299,9798992004),(301,1040453574142902404),(303,38387564200847577683779625),(304,13577884568688433569833),(305,77077913128300693647663156),(306,139104328728733),(307,132506655056079),(310,38386973832963681350393873),(311,11806208975237504278545),(314,49185310210178036726575789556455833641),(316,139104328786126),(317,1040451924875976851),(318,140200551743647),(319,1022605575765488267806602879017),(333,596749970605233053198351302801),(336,132506654711860),(337,132504910110856),(339,4612122911576070422557),(344,15385156547615750807578),(346,11806353092076256960529),(347,968384434159108228),(348,9408956492909435781240),(349,11806208965891655467037),(350,12550823988),(351,12013690932),(352,500950147141244817284760284631219472728112),(354,1499188),(355,89464680079549716725309476),(356,9334597489634342150199),(359,127008023134343),(360,11074183220),(361,846774597487591476),(363,16710942784),(364,68177841971287),(365,139652271947848),(366,1139537163924963430),(368,626470204209269931708352086173),(369,1148544913002586313),(370,77380661420850671200747726),(373,631421964366411451708906930366),(374,77078245336349749439611014),(375,138552828133500),(376,12987079847173117632585),(378,1004420928699408543),(380,1139534415010627648),(383,38387859380282902230523945),(385,1144046262251348169),(386,105558754000960),(388,34155954870277360027246623),(390,9334953287748799856712),(391,118211795263540),(393,34155733464316877956636703),(396,1085491219684466834),(397,9335137999664616996916),(405,15034138720),(406,11363487112520941248532),(411,1139542655241158743),(412,16643711061),(416,139100906020916),(417,14362320982),(420,136353669947512),(421,9335016377178527531072),(423,1139508573870653492),(424,139100905775156),(425,69517404073944176476626992),(438,275399525375771354362797125775750491606459893850308637),(442,139654620758101),(456,136355548889173),(458,5152281742740121750094793346826382),(481,9408924972110023606472),(483,544992736026689568),(487,72542965488657643831722130),(493,954875284611965060),(499,1581108),(511,77076658808251026444042385),(512,118211393167519),(514,1035945575462789254),(521,38387859353261304466300969),(523,99136086609449551411879944),(528,116561118437440),(531,139652204839033),(536,111225344864159681416273961),(537,9335034403677772824780),(540,136353669906519),(542,38387195094810625283792928),(545,8486484173537817460935),(546,116558702518300),(548,1139528367697477686),(549,16107044928),(552,15385070990219155111948),(558,139652339056725),(559,118211795779636),(565,123159530381408),(568,11806488200064071442464),(570,968361341596360756),(580,136351656353846),(587,1139537163924217958),(596,15237479035874883067945),(602,81922609545268),(604,1148557009374912564),(605,7748326147773932134452),(606,138552827101237),(612,138555176222816),(613,138551887462453),(614,138554572144693),(616,138555175993397),(624,139104932995297),(625,132506654638189),(630,257513593355211053671976845329),(631,16980385985),(632,1139528367697264668),(633,8523364151436311257238),(636,1044959371853865012),(641,64381166666242057993084980),(642,136353804877944),(645,1139547059529613432),(648,76775054655261157344133270),(651,132504910110884),(652,1153060609002537147),(671,131955691208861),(673,1139543212379766984),(674,1139543212044132516),(689,11806208975237504294929),(692,2039860),(697,139654687866920),(711,136347495350324),(717,8322211925),(722,1860056472474886199),(730,4685765761687045275670),(735,9372026980363044241609),(740,1585336894332592157),(750,633901773822875877823273500792),(753,140203907670151),(772,14430027923),(775,7859051652060552429701),(776,33854018585804027250196524),(778,77380661294707545067479190),(781,1139543211977023664),(786,72846562295392469364818062),(787,38386973733878991050555409),(792,138553900974133),(804,1139537157682937943),(814,136354877718613),(824,2109551357672841624852033526038545),(839,2292184663154700393794777030926374),(865,1148548761762881695),(922,1823994134176776196),(923,120410952949910),(926,229253879201812),(931,227061969379366),(937,3318031),(939,3481873),(942,279803768797938281253037219872),(943,11806353092076257116189),(945,118211795820692),(947,1153060608666992819),(959,3449129),(962,3547433),(969,14942340130748496445506),(980,3547447),(989,3547457),(991,572008833883758614),(998,3449161),(999,3481929),(1000,3514697),(1009,7637744768020833730696),(1016,100067437764742),(1030,14130701413602044862537),(1046,3481969),(1058,1117012568181407864),(1064,139103321096220),(1105,130857387614409),(1111,14905446628856040898589),(1164,1720444882952609847),(1193,59847953106111429574983815),(1206,140203907670214),(1211,67),(1227,1116972980930379896),(1231,119861063303365),(1237,1139543210366369956),(1296,3383607),(1303,140202162667679),(1304,3383679),(1306,954846142989500446),(1308,9408979025202767323295),(1309,69824827285535),(1312,8053588008),(1314,1067469668241768532),(1330,3416405),(1337,3514721),(1346,1720444882952658999),(1348,176475777458214),(1359,262470492037476332793191841836),(1365,29319919473864323361013792),(1368,1445725306757038142),(1376,1153061707440586911),(1381,118207634505758),(1382,83021986971678),(1395,136903425425460),(1396,136903425425462),(1398,1396185707835744294),(1414,1445725303736819750),(1417,572008833883758630),(1423,1144032512986611838),(1425,5152281742740121736583994464714894),(1432,572008834085085222),(1437,3579091724402914983968),(1441,62870046294216368882516103),(1457,140204713124041),(1459,139654687866944),(1461,1157562001888608368),(1463,6973441252752705765408),(1473,1044959372659425413),(1478,138550679355445),(1479,138551350526005),(1482,17114800369),(1486,176478126473248),(1489,7674566190327676371077),(1491,9187528003976283455560),(1501,11806425149670160670752),(1502,572004985794387999),(1504,1035937873579024425),(1506,16913170553),(1510,8855473099851636269140),(1517,132506990731460),(1528,1950163646374346784),(1529,1080973869852729385),(1535,572010485097414688),(1536,1585336894333083680),(1542,9150589481488032718968),(1549,4685896368825487982624),(1558,210015244607582),(1569,1720444883154100286),(1570,76170591758968490734878868),(1583,11843278096073809510408),(1585,3837386676580274069545),(1590,1139547058992291960),(1596,13503584176538181550119),(1597,11806488200064943972400),(1602,122408425186410819356295234),(1607,1148557009912430780),(1609,8855446076609772716231),(1638,140202431144134),(1642,1585320401457127453),(1650,1860043277261791305),(1655,1445712109395959849),(1657,202866405539872),(1676,137454457340082),(1681,1139543212446990500),(1683,111225344855152482161532969),(1692,9445881516149314019487),(1694,77380661294709194334920854),(1697,1148557009912447198),(1708,118211594543254),(1709,905310946343420049),(1719,17181909233),(1728,11806353092075787255839),(1729,1396185707835744278),(1732,3800421130838347161622),(1733,14093884482798926438455),(1747,1000352269719158940293994381341),(1751,1585320400316342304),(1768,9482747966750479745108),(1769,1144037465621381278),(1783,4464607518978239553577),(1784,116010960257179),(1794,1860056472676524126),(1798,14905446628856175190060),(1805,1396172513494884393),(1815,1585320400517603357),(1819,591805161882311353947127013526),(1830,13909417045358889328681),(1845,623994323909180582197724250245),(1848,1116980128896811128),(1850,9150598490336890331256),(1851,436896996973273119),(1852,9150598493085333971064),(1854,9408956492908697215096),(1871,1085494517682479270),(1882,4685981958111478079561),(1885,38387564232378275183968294),(1905,99135754568056224505733137),(1936,136352327442496),(1941,16980582641),(1943,314467903397401870129397424169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2601304 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x76c1ae8cef0731 0xcbc06281ad117a 0xd4021895512de 0x340f1830b0056) (w 0x1843f140358022 0x1f3c0b98259082e 0x18e43d28279191e 0x76c1ae827d1c36)) (q (w 0x250443383e11482 0x2bc4b7896912c6 0xd40ca81a50346 0xc2c012802b0082) (w 0xd6008800d03c6 0x1a3c31f8a3904f1 0x6b443e829303de 0x222444383e10626))) (q (q (w 0xd4278889b112e 0x78c01582fb0616 0xd60088041001a 0x7bc3d8874703b5) (w 0x3140d68bbb1166 0x223c4b0832f034a 0xd44a389a7135a 0xac020830b05f6)) (q (w 0xcac008800d03c6 0x3425e4035801a 0x1361858b8e8087 0x82036c1ad0021) (w 0x1d741a985490a9e 0x134197806d0526 0x44020806f0bb2 0x69402640218db2)))) (q (q (q (w 0x10c002802b0042 0xd42668011006a 0x4417d8035171a 0x84357889e8043) (w 0xd42654021806a 0xd426840218042 0x78a010c0210022 0x2aa015c011001a)) (q (w 0xb7201ac59b0aa2 0x44020800d0066 0xd9c55880768087 0x4452085730c82) (w 0x1fec2c9404d8086 0x2aa037cb671c0a 0x134037c06f02a6 0x1362cd80110086))) (q (q (w 0x1344f5806f0359 0x166c00880350082 0x1340388948809b 0x27aa026c59b0812) (w 0x10e00880410086 0x136010804d0055 0x280c4aa832f00d1 0x8401a804d0896)) (q (w 0x7bc75d40358056 0x2502026c5db0c82 0x1544520804d0616 0x69416b844b16ce) (w 0xd6008802b006a 0x445b1803305dd 0xd60108035001a 0xd4026c2fb0021))))) (q (q (q (q (w 0x1a61858962806b 0x224201ac6af0069 0x34449859b0066 0xcac01a80210d5e) (w 0x14a417c4021801a 0x3426481e3004a 0x8435780110b16 0x10429482dc804b)) (q (w 0xb9201ac011001a 0x15d45608d4308fa 0x54c45a81930d76 0xd42948449027a) (w 0x13242cd870f035a 0x34099858b0022 0x13401280210d5e 0x166c29489be804b))) (q (q (w 0x1abc008858b0992 0x840068133004a 0xd61858010804b 0x162c264859b10a1) (w 0x84008800d1126 0x25ca010c6af004a 0x1a401a80210a6e 0x3400881e30b36)) (q (w 0xcb47068c62804b 0xc03280ef0e6a 0xa4c08c80290226 0x12841f085db12ee) (w 0xd629b80208007 0x27ac1f08d890375 0xc0dd404d8082 0x27ac2cd8167009a)))) (q (q (q (w 0x26c2001c9f70082 0xcac01a80030066 0x440f1802100da 0x76a001c025001a) (w 0x22d437d802f01f6 0x1b40a983090326 0x270c16e89b715d2 0x166c01080410006)) (q (w 0xe3c006801103c6 0x14dc4df4003804a 0x166c01080031402 0xe006801103c6) (w 0x440018531009d 0x25ca001c6af0042 0xaa010c70d0e36 0x203461640258276))) (q (q (w 0x8435c402b8c2e 0x1abc00180110c02 0xbe67280dc8043 0x253c01d8537112d) (w 0x34099802105f6 0x10431880110082 0x14dc4ac40358022 0xec01788868077)) (q (w 0x17840158f2f12ee 0xbec00681330aa2 0x1b401a86af0022 0x3cbc574402b8042) (w 0x4401580411372 0x34099802100da 0x19bc5b58d6e8043 0x8435780110006)))))) (q (q (q (q (q (w 0x4cc2a882da8043 0xc2c182402b801a 0x10c4d3402f8022 0xb6a01ac0110082) (w 0x1b40f780211662 0x84015802f006a 0xac17d80708057 0x2e5435780110042)) (q (w 0x1a32015c0110006 0x2914436863f098a 0x1ec442c81310dc2 0x2bb46e88a210f52) (w 0x27142a883670d5e 0x3409980030cde 0x1044dc8ae903de 0x2e9c4d08b950022))) (q (q (w 0xc2c036802b12c6 0xc33780110042 0xc27084c88043 0x1abc006832b0022) (w 0xe35580250042 0x270a006c49713d5 0x7fc4e8401185f2 0x22dc02588c28043)) (q (w 0x271c02589e0804b 0xbe12a89588057 0x300464280df0f25 0x1b3201ac1a51b5e) (w 0xee24c8411089e 0x11a021c26701a5 0x444db40478a66 0x343b189b8809b)))) (q (q (q (w 0x12c501404f934e 0x4c12b406d939a 0x268c2cd89a08027 0x1ce18689a280df) (w 0x1de4d1804b1365 0x1e6450804b1125 0x4e2043c0011389 0xcaa044c5bf01da)) (q (w 0x11744e240218042 0x100411a408b8002 0x121c451408d8252 0x3c096825b0a22) (w 0xfe4104400f87e6 0x28e01988b28143 0x225a053c003002d 0x2ae5e088870826))) (q (q (w 0x82405185591625 0xd9c0f78c6307ba 0x42426f8071009e 0x13e0018121008e) (w 0xd4038c8af03f5 0x29cc23880bb1802 0x20fc24c87bb1462 0x1ad41e38841106e)) (q (w 0x25dc05581a5009e 0x48402384670a6e 0x3562027c0031782 0x11c269804f163e) (w 0x28e001804b0242 0x294055c29b1645 0x22b425982f5035e 0x3b8c2e488671596))))) (q (q (q (q (w 0x1ad441f87d114e6 0x28c4b089751112 0xf9c02180a71782 0x14dc18780750066) (w 0xefc09080470a42 0x28e001804b08be 0x25344f0841313a9 0x10c0518bc112ce)) (q (w 0x12c29085290066 0xc1f38121014e 0xfe430482568087 0x69412940a3859e) (w 0x13c03c82db1406 0x12c090853709d6 0x37ba027c0031782 0x25bc4ba89690c82))) (q (q (w 0x2f04025804f1282 0xbfa027c00307ce 0x27844ed89d50c82 0x10c0278967129a) (w 0x29c294803307ce 0xc3c09080470146 0xb14001804b09a6 0xc2b440438006)) (q (w 0x11c02181e10097 0xc09084d3061e 0x13e2f484128087 0x14dc0238281011d) (w 0x4240a68061042a 0xf4c5668003035e 0x72c5ed809503a2 0x13c00685a10542)))) (q (q (q (w 0x61409888b710de 0x1eec3168021005e 0xb1435a88410f0a 0x1cc2f483e70696) (w 0x1c00b803309be 0x3600180430242 0x8fc0238d39116d 0x1bf406881cd0132)) (q (w 0x8400689d30972 0x1cc2f483e70696 0xbc00b803309be 0x10c0908007058a) (w 0x5fc449400d8006 0x1cc2f484a10a6e 0x137c1a58007139a 0xf9c00b800d006e))) (q (q (w 0xc02180330242 0xc2b489ae800f 0x18443dd8470801b 0x119c1998329100e) (w 0x11c59d82190b26 0x154429b889d034a 0x3479783670cde 0xb12006c0a70066)) (q (w 0x342c740178006 0x2aaa006c0030096 0x27a444e8243034a 0xa4c2508eb50a6e) (w 0x29c01989af13fe 0xc00685510db2 0x22fa006c0030ad2 0x8fc0238e771a72))))))) (q (q (q (q (q (q (w 0xb1437e81cd12ae 0xc006804b140e 0xde04a8e70805f 0xe7415d8019058d) (w 0x166440387bb0f0a 0x19429b889d034a 0x128414989f30052 0x27fc01989af014e)) (q (w 0xc1628957005e 0x201c5f882ea8033 0x11c2cc8e7d0cbe 0x14dc44e81a50a66) (w 0xc4c45f801913d2 0xa4c25082c512ae 0xf9c4d789ff140e 0x342c580a70066))) (q (q (w 0x15a40018133005e 0x14a4195400d8006 0x15a44b8400d801a 0x4840218007001a) (w 0x1462003c00307ce 0x25c2006c0030682 0x356410f40198d4e 0xcd40e0402f89a6)) (q (w 0x10c017889c8087 0xc3c11080bf13d2 0x1c3538003000e 0x10e3538006805f) (w 0x2e40518c0d1ba5 0x27fc2f3814113d2 0xc3c0178043135e 0xcc36c84d300ea)))) (q (q (q (w 0x29c1a180030b16 0xbe0038019000e 0x95c13d80a3133d 0xc3c22f84d3059e) (w 0x2ac45f40478006 0x6540d0819910ee 0x4fc4ff8335087a 0x17840a0889d0886)) (q (w 0x27a4295851b0a02 0x26bc4ee81350442 0x1d418780470d4e 0x1c01986d905aa) (w 0x29c00383430006 0xbe0038019005e 0x60a023c0030a05 0x1960d7821f1c6e))) (q (q (w 0x1ce00181e50c1d 0x162c39082d500c9 0x19600386c90db2 0x227403282f113fd) (w 0x29cc7978cd513d2 0x26bc45f8877021e 0x1a9c13687bf10ae 0x28ec2a883671b16)) (q (w 0x1c00c80070066 0x2940d088768033 0x2142028625087a 0xcd402d88bf1cf2) (w 0x91431f852b113a 0x146c00a84eb13d2 0x2d40e884e280cb 0xcd40d082910ce2))))) (q (q (q (q (w 0x2c8c343803680f3 0x21dc052808f0536 0x6cc73c859f00f2 0x227419a805b117e) (w 0x1942d082a10a56 0xd9c00386d905aa 0x12bc0198043135e 0x114293851b002a)) (q (w 0x1fa032c0030032 0x43c310814d012a 0x68414885b5016a 0xcd401981090162) (w 0xe5203cc003000e 0x2940478687006e 0x2142cf807910ee 0x16c45f81b31cf2))) (q (q (w 0xa84295889d066a 0x1942f089e90b42 0x1b6416a8007095e 0x114293851b002a) (w 0xcc02189af0032 0x1e443b40378006 0x39e4042859f1cea 0xcd402d88bf0366)) (q (w 0x27a42d0852b113a 0x1c7c4ff85e70282 0x1b2402189af006e 0x5401980070db2) (w 0x6402285270a36 0x6402189708033 0xc1f380a7005e 0x14403180b28033)))) (q (q (q (w 0x47c023825700d6 0x6ac08482630106 0x39aa017c0030a46 0xafc68c403787b2) (w 0x62c12b86e91be2 0x294084800b07fe 0x2e001865f0d86 0xc3c15c822109f9)) (q (w 0xc09984d300ea 0x13ac73b832a80a3 0x27fc029889c80b7 0x158c43b805f0a56) (w 0x39c00183e712e2 0x25c402d8a0706ca 0x14e001800707ce 0x128c03382910051))) (q (q (w 0x7bc544875e80b7 0xf842f084a880bf 0xaec01d8a9e80c7 0x18c3d888470f92) (w 0x153c02f836306be 0xcd40d2803d00b2 0x16c43b802f113a 0xb5400285e107c2)) (q (w 0xf9c4b88a0713e6 0x7945c1402f8006 0x11c622403b8006 0x1a6c01d8e71132e) (w 0xf0c2f682ed0882 0x16844b685e3004e 0x1c364802f13d2 0x281c4d7810905aa)))))) (q (q (q (q (q (w 0x13ac1958053117e 0x254a013c0030066 0x77c5a185351926 0x14fa017cd3d01e2) (w 0x11c12b802f0b06 0x21dc03080731ce2 0xb542d9805b0052 0x6ac36487270212)) (q (w 0x26bc25082a7113a 0x1c275832b0066 0xf9c4b889ff0526 0x70c01640298006) (w 0x87c21b85830cbe 0xa9c44e802913d2 0x1c9c4ff82930942 0x1c364832b004e))) (q (q (w 0x25c401989af0212 0x22fc2758a0707ce 0x317a013c00300a6 0xa4c2f3811b00ce) (w 0x5140f280368053 0x123437681b71ce2 0x21dc73a80a51582 0x7bc10284050052)) (q (w 0x26bc00386c90b66 0x39e41f389710066 0x21444e801b13fe 0x42429388450a56) (w 0x208a016c0030a36 0x10c404f8c790ea6 0x7ac3ab882d016e 0x68401487b703da)))) (q (q (q (w 0x179c08d84a500ce 0x7145d140298526 0x2b040058e71012a 0xa443b8e75014a) (w 0x21401689e90b42 0x27fc233852b113a 0x6c0d98e79108a 0x22fc013851b0a4e)) (q (w 0x281c02884eb00a6 0x29c02189af12e2 0x1c36483e70066 0x1692003c0030032) (w 0x1c2c7400b8c7e 0xc2b480030086 0x6610989c0800f 0x13e4046800f04ad))) (q (q (w 0x180c2d080d5038e 0x13c4dc400f8006 0xd2200dc9c51342 0xc00381210102) (w 0x140409488b4804f 0xf7458985470ab2 0xd9c2ef81ef18c6 0xa635489c51372)) (q (w 0x6a42c5800f000e 0x2c41b402d800e 0x268400d82230636 0x2e0018007138a) (w 0x6e0d280351b4d 0x2a017c0070a85 0x11c4038400b8d52 0x69401a8daf1802))))) (q (q (q (q (w 0xb400581a88067 0x38415b400b800e 0xf44110820d09fe 0x151428b89ab0d3e) (w 0x189c43b402d8006 0x136c28784ba806f 0xa8c21582b70496 0xc301807b098a)) (q (w 0x7941688221006e 0x3c4f481ef005a 0x3e0018a070b16 0xe443b81b90fc5) (w 0xfc1ed87cf1dc6 0x14e463687a5077e 0x2bb469185af0d16 0xd4416986a10ece))) (q (q (w 0x1c4d7862d0202 0x1a2402e402d8006 0x348c2d780eb02fa 0x1a8415f82bd0ece) (w 0xde001862d000e 0x1e4c3fe83c10e79 0x6945ff8da70036 0x38c586803986ce)) (q (w 0xc01b82d28077 0x21dc0d7803b16de 0x42c08288bf02c6 0x27cc016889d034a) (w 0x7bc00389c106ce 0x362016c9af0bc2 0x69c0b140378372 0x88416880368077)))) (q (q (q (w 0x21dc002802d03ca 0x27a40f785e10076 0x281c1b389af005e 0x114201bc00312ae) (w 0x1ff40b783c10932 0xe41948793049a 0x369c15d801b08e2 0xd9c0d28bff0296)) (q (w 0x83c01a811c8037 0x1ee4510877f14e6 0x42c00d87b10f6a 0x74401b889d034a) (w 0x27a40f785e1005a 0xd9c007802f135e 0x27044f98957140e 0x1c01386c90016))) (q (q (w 0x2e33780a7000a 0x2c00080310031 0x1c0fe8003000e 0x6ac23a83ce8017) (w 0x3e00181290202 0x1c00083030051 0x1c0fa800b014e 0x168417088908037)) (q (w 0x7a431f8bcd0066 0x2bb436e8c431342 0x21043d487bb0d52 0x20fc53988371462) (w 0x1ad441e882d04c2 0x141b3800717e6 0x29c005801b0102 0x15fc0f28012804f)))))))) (q (q (q (q (q (q (w 0x1b5c13282d30d36 0x4041a884750ece 0x5fc45040138006 0x349c01286210026) (w 0x1dc14984a11b02 0x439280271406 0x20b442087bb0b16 0x1c5f986b5107a)) (q (w 0xe3c005801b0102 0x6a400381f5014e 0x3334095401b800e 0x27a417180a907e6) (w 0xc0038018804b 0xc0c0a989e88033 0xdb2013c9ff0db2 0x22743d88827034a))) (q (q (w 0x1604094800f04fe 0x1aec2ed8309117e 0x1b240138a07004a 0x255c4f980a70032) (w 0x2c00d89ff139e 0x1543c28274801f 0x303400a883300ae 0x188431c86371a4e)) (q (w 0x11d4009852501d6 0x21dc0d2889d0202 0x27fc1498131073a 0x1b64392895706ce) (w 0xc094858b071e 0x4c717889c8033 0x20b45398d270c42 0x48400c87b70f72)))) (q (q (q (w 0x25c39288bf0d5a 0x179c1c7858b0db2 0x27fc25080071382 0x1a8c51740138006) (w 0x4a40d586150136 0xc08089cf0b02 0x67c5ce8d808033 0xa9c44e8019117e)) (q (w 0xe3c2c581210e4e 0xc4ff89af0942 0x13cc07580c28033 0x24c3518877039e) (w 0xd7413e82d3056a 0x95c00a809103ca 0x11d40d580090a72 0x4a408083510a4a))) (q (q (w 0xdb2012c003139e 0x9444e81a519e6 0x27cc6c088bf0b02 0x12842f38293139e) (w 0x9635d86c9135e 0xefc2d182c10409 0x79407f807d0fe2 0x3c412b80150fc6)) (q (w 0x4a4004853901d6 0xd4429284750b02 0x67c44e88bf0202 0x18842cc8195034a) (w 0x29cc1038d2710ee 0x29943e6877f105a 0x1ecc3da87b70f72 0x4c5038019004a))))) (q (q (q (q (w 0x3c4d785e70942 0x255c4e789ff0526 0x29c005801b1382 0x1082004c003000e) (w 0xc005c00707ce 0xc004800a801f 0x4e1f389708017 0x2600180090016)) (q (w 0x1ad472681550c91 0x1494278400b86ce 0x3a7c60d8433034a 0x35458981e90416) (w 0x180c00585df0c92 0x1a9c17783670aa2 0x2a00ac00709d6 0x3cbc2f486490bda))) (q (q (w 0x1a9c177801500de 0x1c0d484eb000e 0x1c27580a70116 0x27411440158012) (w 0x1bc63d89190942 0x6943dd8a31105a 0x20dc41e81eb0be2 0x2c4c0058c1b1082)) (q (w 0x179414986490d6a 0xbbc16c833704be 0x13ac00386a706ce 0x6a421380030aa2) (w 0x40048015014e 0x240038439000e 0x24009800f0013 0x1c57340098006)))) (q (q (q (w 0x15a4004400b8006 0x166c0f140098006 0x29c2ef8412801f 0x1c1f38963010e) (w 0x195c18d40138006 0x484389800d046e 0x1a9c00182a1000e 0x2c4e080131372)) (q (w 0x2400389bf136e 0x4e00180f48017 0x13e200ac003057d 0xc0e440198006) (w 0x96001834e8037 0x482013c00302b5 0xc15040298006 0xbe00184b4805b))) (q (q (w 0xc2019c00307cd 0x9411b40038006 0x3413980150026 0x1c4c30d82510632) (w 0x1772009cf2b042e 0x563898f2b037e 0x5443b829109d9 0x85c35489af0bc2)) (q (w 0x3cac0f783670026 0x24005859b0042 0x3cac79080a70052 0x4e00580290066) (w 0x1aa400ac04b13fd 0xdd2009c00b0026 0x166c0108f2b0006 0x4c00580290012)))))) (q (q (q (q (q (w 0xc03680148007 0x1ab4005859b0026 0x10410b40038016 0x2c004801393aa) (w 0x195c11b40158006 0x1974003802d004e 0x18b4389800d03ba 0xc00586ad0052)) (q (w 0x1041c8400d802a 0x2c001800d13ce 0x24003846a8007 0x36354804c8017) (w 0x7742444015800e 0x25344aa80071292 0x4a001c0090006 0x6b44ee401382a6))) (q (q (w 0xa010c0090016 0x8400389b70026 0xc2c4ee40138012 0x2400989670016) (w 0x1c35489a08017 0x26e45e682fe8027 0x19bc00386a90043 0x1c00680a70006)) (q (w 0x12c4f4400d8012 0x29c0a98002804b 0x9c0258970804f 0x2c01484ef004a) (w 0x1324502400d801a 0x36c39b801a804b 0x1684094856f0142 0x1b6404480128037)))) (q (q (q (w 0x4e001866f0016 0xe740cc86a910a1 0x2c11188410f76 0x29c001829306ce) (w 0x4e00680290026 0x34003801b0449 0x4e01480130016 0x360a013c1510561)) (q (w 0x2e40cb802301ca 0x19bc54285470aba 0x20b43d88a311442 0xd9c0cc839d0f6e) (w 0x191c21840238526 0x9a016c5e70926 0x20b401680230652 0x6641ce87b30f6e))) (q (q (w 0x6c45f8531113a 0xa400989f3135e 0x340448041000a 0xd9c337800b0db2) (w 0x1605380030526 0x25c2009c009002a 0x14009802509de 0x2c004800d0082)) (q (w 0x5ec006c6a7000b 0x14053800702a6 0xc2c4e040138006 0x1ab4002401592c6) (w 0x1c009800d002a 0xbbc007850a800b 0x5dc017400d8d5a 0x6f4007c4c31ab6))))) (q (q (q (q (w 0x28d4298844504de 0xd9c3d88bbd116a 0x5741154013936a 0x28d42988445001e) (w 0x6400981f1116a 0xd9c01085a10be2 0x2c33782ef0022 0x29c00185e50d66)) (q (w 0x1c4d08005136a 0x1a2007c6a90d4e 0x2704009c04902a6 0x1c0064015800e) (w 0x14053800f002a 0x140fa400d8006 0xb245e2400f800e 0x340048007001e))) (q (q (w 0x3600280070a0a 0x166c008815305b9 0x340f1804105de 0xc0058005014e) (w 0x1acc0094005800e 0xc053800d0d5a 0x2702002c005000e 0xac4ee400b810e)) (q (w 0x273c00089d2801b 0x1c354800a8003 0x1ab4014400f800a 0x36022800c8023) (w 0x19bc2d9801f0021 0x2400680070016 0xe0028a070006 0xc4f4801d0021)))) (q (w 0x1c005800f140e 0x40048005001a 0x2c19c8007000a 0x60258007000a) (w 0x1c4a4804b0911 0x170002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h44 h58 h59 h64 h76 h92 h108 h110 h114 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2601304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z983,Z4163,Z983,Z983⟩,Z1813,(R u114 Z2684 114)⟩,⟨⟨Z261,Z3942,Z261,Z261⟩,Z1182,(R u101 Z1995 101),Z2893⟩,⟨⟨(R u76 Z497 76),Z4016,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u92 Z1433 92),(R (R Z2221 u108 108) u123 123),Z3294⟩,⟨⟨Z724,Z4084,Z724,Z724⟩,Z1595,Z2427,Z3512⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 Z1029 92),Z1851,Z2753⟩,⟨⟨Z331,Z3960,Z331,Z331⟩,Z1218,Z2028,(R u121 Z2943 121)⟩,⟨⟨(R u76 Z541 76),Z4033,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u85 Z1493 85),(R u110 Z2361 110),Z3313⟩,⟨⟨Z791,Z4103,Z791,Z791⟩,(R u92 Z1633 92),(R u121 (R u114 Z2516 114) 121),Z3574⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1078 21),(R u101 Z1895 101),Z2811⟩,⟨⟨Z400,Z3979,Z400,Z400⟩,(R u121 Z1274 121),Z2054,(R u121 Z3143 121)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4050,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1533,(R u110 Z2379 110),Z3335⟩,⟨⟨(R u76 Z822 76),Z4121,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1723,(R (R Z2620 u49 49) u59 59),Z3642⟩⟩,⟨⟨⟨Z141,Z3900,Z141,Z141⟩,Z1129,(R u110 (R u101 Z1939 101) 110),Z2850⟩,⟨⟨Z455,Z3996,Z455,Z455⟩,(R (R Z1366 u28 28) u59 59),(R (R (R Z2139 u41 41) u44 44) u46 46),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z660,Z4067,Z660,Z660⟩,Z1557,Z2400,Z3424⟩,⟨⟨(R u114 Z927 114),Z4140,(R u114 Z927 114),(R u114 Z927 114)⟩,Z1773,Z2657,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3784,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z995,Z4167,Z995,Z995⟩,Z1818,(R u114 Z2688 114)⟩,⟨⟨Z284,Z3946,Z284,Z284⟩,Z1193,(R u101 Z1999 101),Z2902⟩,⟨⟨(R u76 Z501 76),Z4020,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u92 (R u76 Z1437 76) 92),(R u110 (R u101 Z2304 101) 110),Z3298⟩,⟨⟨Z771,Z4090,Z771,Z771⟩,Z1599,Z2432,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1868 u108 108),(R Z2775 u50 50)⟩,⟨⟨Z343,Z3964,Z343,Z343⟩,Z1224,Z2042,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u76 Z545 76),Z4037,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1503,(R u110 Z2367 110),Z3317⟩,⟨⟨(R Z799 u12 12),Z4108,(R Z799 u12 12),(R Z799 u12 12)⟩,(R u92 Z1643 92),(R (R u114 Z2588 114) u122 122),Z3579⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1085 21),(R u101 (R Z1904 u69 69) 101),Z2815⟩,⟨⟨Z404,Z3983,Z404,Z404⟩,Z1288,Z2058,Z3158⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4054,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1541,Z2383,Z3351⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4126,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1749,Z2639,Z3652⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3904,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1143 21),(R u37 Z1959 37),Z2855⟩,⟨⟨Z476,Z4000,Z476,Z476⟩,Z1384,(R (R Z2167 u108 108) u122 122),Z3241⟩,⟨⟨Z674,Z4072,Z674,Z674⟩,Z1562,Z2412,Z3446⟩,⟨⟨Z936,Z4151,Z936,Z936⟩,Z1787,Z2667,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3791,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1013 u28 28),(R Z1839 u44 44),Z2693⟩,⟨⟨Z288,Z3950,Z288,Z288⟩,Z1199,Z2016,Z2908⟩,⟨⟨Z524,Z4024,Z524,Z524⟩,(R u21 Z1449 21),(R u101 Z2313 101),Z3303⟩,⟨⟨Z775,Z4095,Z775,Z775⟩,Z1609,(R (R Z2457 u44 44) u46 46),Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1064 85),(R u37 Z1878 37),(R u114 Z2792 114)⟩,⟨⟨Z353,Z3968,Z353,Z353⟩,Z1229,Z2046,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z550,Z4041,Z550,Z550⟩,Z1513,(R u110 Z2371 110),Z3322⟩,⟨⟨(R u76 Z809 76),Z4112,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1659,(R (R u114 Z2593 114) u122 122),Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),(R Z1931 u46 46),Z2832⟩,⟨⟨(R u65 Z434 65),Z3987,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1328 92),Z2063,(R u110 Z3198 110)⟩,⟨⟨Z621,Z4059,Z621,Z621⟩,Z1545,Z2388,Z3384⟩,⟨⟨Z883,Z4131,Z883,Z883⟩,(R u114 Z1754 114),(R Z2645 u123 123),Z3658⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3909,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1157 85),(R u37 Z1970 37),Z2869⟩,⟨⟨(R Z483 u12 12),Z4008,(R Z483 u12 12),(R Z483 u12 12)⟩,(R u92 Z1424 92),(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3258 u123 123)⟩,⟨⟨(R Z693 u46 46),Z4076,(R Z693 u46 46),(R Z693 u46 46)⟩,Z1572,Z2416,Z3471⟩,⟨⟨Z954,Z4155,Z954,Z954⟩,Z1798,(R u114 Z2676 114),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1018,(R Z1844 u44 44),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z300,Z3956,Z300,Z300⟩,Z1205,Z2022,(R u121 Z2939 121)⟩,⟨⟨Z532,Z4029,Z532,Z532⟩,(R u85 Z1481 85),(R u101 Z2322 101),Z3307⟩,⟨⟨Z780,Z4099,Z780,Z780⟩,(R (R Z1629 u28 28) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3564⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1069 85),(R u101 Z1890 101),(R u114 Z2797 114)⟩,⟨⟨Z379,Z3972,Z379,Z379⟩,Z1234,Z2050,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z557,Z4046,Z557,Z557⟩,Z1525,(R u110 Z2375 110),Z3327⟩,⟨⟨(R u76 Z814 76),Z4117,(R u76 Z814 76),(R u76 Z814 76)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2615 u49 49) u59 59),Z3618⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1110 85),(R u101 Z1935 101),Z2840⟩,⟨⟨(R u65 Z446 65),Z3992,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1362 u25 25) u28 28),(R u121 Z2102 121),Z3211⟩,⟨⟨Z647,Z4063,Z647,Z647⟩,Z1550,Z2392,Z3397⟩,⟨⟨(R Z908 u50 50),Z4136,(R Z908 u50 50),(R Z908 u50 50)⟩,(R u114 Z1758 114),Z2653,Z3665⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3916,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1168 85),(R u101 Z1985 101),Z2882⟩,⟨⟨Z491,Z4012,Z491,Z491⟩,(R u92 Z1429 92),Z2214,(R Z3263 u123 123)⟩,⟨⟨(R u110 Z713 110),Z4080,(R u110 Z713 110),(R u110 Z713 110)⟩,Z1588,Z2421,Z3506⟩,⟨⟨Z972,Z4159,Z972,Z972⟩,Z1808,Z2680,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z984,Z4164,Z984,Z984⟩,Z1814,(R u114 Z2685 114)⟩,⟨⟨Z262,Z3943,Z262,Z262⟩,Z1187,(R u101 Z1996 101),Z2894⟩,⟨⟨(R u76 Z498 76),Z4017,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u92 (R u76 Z1434 76) 92),(R Z2222 u123 123),Z3295⟩,⟨⟨Z747,Z4085,Z747,Z747⟩,Z1596,Z2428,Z3514⟩⟩,⟨⟨⟨Z35,Z3824,Z35,Z35⟩,(R u92 Z1033 92),(R Z1865 u108 108),Z2767⟩,⟨⟨Z334,Z3961,Z334,Z334⟩,Z1221,Z2029,(R u121 Z2944 121)⟩,⟨⟨(R u76 Z542 76),Z4034,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1496,(R u110 Z2362 110),Z3314⟩,⟨⟨Z792,Z4104,Z792,Z792⟩,(R u92 Z1637 92),(R u114 Z2570 114),Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1080 21),(R u101 Z1896 101),Z2812⟩,⟨⟨Z401,Z3980,Z401,Z401⟩,(R u121 Z1277 121),Z2055,(R u121 Z3144 121)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4051,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1536,(R u110 Z2380 110),Z3337⟩,⟨⟨Z827,Z4122,Z827,Z827⟩,Z1727,Z2626,Z3644⟩⟩,⟨⟨⟨Z151,Z3901,Z151,Z151⟩,(R u21 Z1130 21),(R u110 (R u101 Z1940 101) 110),Z2851⟩,⟨⟨Z459,Z3997,Z459,Z459⟩,(R (R Z1367 u25 25) u59 59),(R u110 Z2148 110),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z666 u69 69),Z4068,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1558,Z2401,Z3425⟩,⟨⟨(R u114 Z928 114),Z4148,(R u114 Z928 114),(R u114 Z928 114)⟩,Z1774,Z2664,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3786,(R u1 Z16 1),(R u1 Z16 1)⟩,Z996,Z1822,(R u114 Z2689 114)⟩,⟨⟨Z285,Z3947,Z285,Z285⟩,Z1195,(R u101 Z2000 101),Z2903⟩,⟨⟨Z503,Z4021,Z503,Z503⟩,(R u92 (R u76 Z1439 76) 92),(R u110 (R u101 Z2307 101) 110),Z3299⟩,⟨⟨Z772,Z4091,Z772,Z772⟩,Z1600,Z2435,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1060 85),(R Z1869 u108 108),(R Z2778 u50 50)⟩,⟨⟨Z344,Z3965,Z344,Z344⟩,Z1226,Z2043,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u76 Z546 76),Z4038,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1504,(R u110 Z2368 110),Z3318⟩,⟨⟨(R u76 Z804 76),Z4109,(R u76 Z804 76),(R u76 Z804 76)⟩,(R u92 Z1650 92),(R (R u114 Z2589 114) u122 122),Z3591⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),Z1905,Z2823⟩,⟨⟨Z405,Z3984,Z405,Z405⟩,(R u58 Z1306 58),Z2059,(R u58 Z3176 58)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4055,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,Z1542,Z2385,Z3359⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4128,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u114 Z1750 114),(R Z2641 u123 123),Z3653⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3905,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1144 21),(R u37 Z1960 37),Z2856⟩,⟨⟨Z477,Z4003,Z477,Z477⟩,(R Z1393 u123 123),Z2170,Z3245⟩,⟨⟨Z677,Z4073,Z677,Z677⟩,Z1563,Z2413,Z3458⟩,⟨⟨Z941,Z4152,Z941,Z941⟩,Z1788,(R Z2668 u50 50),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1014 u28 28),Z1841,Z2698⟩,⟨⟨Z290,Z3951,Z290,Z290⟩,Z1200,Z2017,Z2909⟩,⟨⟨Z528,Z4025,Z528,Z528⟩,(R u21 Z1455 21),(R u101 Z2316 101),Z3304⟩,⟨⟨Z776,Z4096,Z776,Z776⟩,Z1614,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3543⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3832,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1065 85),(R u37 Z1879 37),Z2793⟩,⟨⟨Z363,Z3969,Z363,Z363⟩,Z1230,Z2047,Z3052⟩,⟨⟨Z551,Z4043,Z551,Z551⟩,Z1514,(R u110 Z2372 110),Z3323⟩,⟨⟨(R u76 Z810 76),Z4113,(R u76 Z810 76),(R u76 Z810 76)⟩,(R u37 (R u1 Z1666 1) 37),Z2594,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),(R u101 Z1932 101),Z2837⟩,⟨⟨(R u65 Z437 65),Z3988,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1339 u122 122),(R u121 Z2093 121),(R u110 Z3200 110)⟩,⟨⟨Z622,Z4060,Z622,Z622⟩,Z1546,Z2389,Z3388⟩,⟨⟨Z894,Z4132,Z894,Z894⟩,(R u114 Z1755 114),(R Z2646 u123 123),Z3660⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3913,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1159 85),(R u37 Z1971 37),Z2878⟩,⟨⟨(R u76 Z486 76),Z4009,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u92 (R u76 Z1426 76) 92),(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z3259 u123 123)⟩,⟨⟨(R Z694 u46 46),Z4077,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1582,Z2417,Z3488⟩,⟨⟨Z956,Z4156,Z956,Z956⟩,Z1799,(R u114 Z2677 114),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1020 92),Z1845,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z322 u5 5),Z3957,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1215,Z2023,(R u121 Z2940 121)⟩,⟨⟨(R Z533 u12 12),Z4030,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u85 Z1484 85),(R u110 Z2356 110),Z3308⟩,⟨⟨Z781,Z4100,Z781,Z781⟩,(R Z1630 u64 64),(R u110 Z2463 110),Z3568⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1073 85),(R u101 Z1891 101),(R u114 Z2798 114)⟩,⟨⟨Z380,Z3976,Z380,Z380⟩,(R u121 Z1265 121),Z2051,(R u121 Z3132 121)⟩,⟨⟨Z558,Z4047,Z558,Z558⟩,Z1527,(R u110 Z2376 110),Z3328⟩,⟨⟨(R u76 Z816 76),Z4118,(R u76 Z816 76),(R u76 Z816 76)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2616 u49 49) u59 59),Z3619⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3896,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1111 85),(R u110 (R u101 Z1936 101) 110),Z2841⟩,⟨⟨(R u65 Z447 65),Z3993,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u121 Z2106 121),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z648,Z4064,Z648,Z648⟩,Z1552,Z2394,Z3408⟩,⟨⟨(R u114 Z922 114),Z4137,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1760,Z2654,Z3666⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3917,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1169 85),(R u101 Z1986 101),(R Z2884 u64 64)⟩,⟨⟨Z492,Z4013,Z492,Z492⟩,(R u92 (R u76 Z1430 76) 92),(R (R Z2217 u108 108) u123 123),Z3291⟩,⟨⟨(R u110 Z715 110),Z4081,(R u110 Z715 110),(R u110 Z715 110)⟩,Z1589,Z2424,Z3508⟩,⟨⟨Z980,Z4160,Z980,Z980⟩,Z1809,Z2681,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z985,Z4165,Z985,Z985⟩,Z1815,(R u114 Z2686 114)⟩,⟨⟨(R Z270 u5 5),Z3944,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1189,(R u101 Z1997 101),Z2899⟩,⟨⟨(R u76 Z499 76),Z4018,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u92 Z1435 92),Z2276,Z3296⟩,⟨⟨Z748,Z4086,Z748,Z748⟩,Z1597,Z2429,Z3515⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1044 21),(R Z1866 u108 108),Z2768⟩,⟨⟨Z335,Z3962,Z335,Z335⟩,Z1222,Z2030,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u76 Z543 76),Z4035,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1500,(R u110 Z2365 110),Z3315⟩,⟨⟨Z793,Z4105,Z793,Z793⟩,(R u92 Z1638 92),(R u114 Z2583 114),Z3577⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,(R u21 Z1081 21),(R u101 Z1898 101),Z2813⟩,⟨⟨Z402,Z3981,Z402,Z402⟩,(R u121 Z1280 121),Z2056,(R u121 Z3150 121)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4052,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1537,(R u110 Z2381 110),Z3339⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4123,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1735 u50 50),Z2630,Z3645⟩⟩,⟨⟨⟨Z157,Z3902,Z157,Z157⟩,(R u21 Z1133 21),(R u101 Z1941 101),Z2852⟩,⟨⟨Z465,Z3998,Z465,Z465⟩,(R u92 Z1370 92),(R u110 Z2150 110),Z3239⟩,⟨⟨(R Z669 u69 69),Z4069,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1559,Z2409,Z3427⟩,⟨⟨(R u114 Z929 114),Z4149,(R u114 Z929 114),(R u114 Z929 114)⟩,Z1782,Z2665,Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3787,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1010 u28 28),Z1824,Z2690⟩,⟨⟨Z286,Z3948,Z286,Z286⟩,Z1196,Z2009,Z2906⟩,⟨⟨Z505,Z4022,Z505,Z505⟩,(R u92 (R u76 Z1440 76) 92),(R u110 (R u101 Z2310 101) 110),Z3301⟩,⟨⟨Z773,Z4092,Z773,Z773⟩,Z1601,Z2444,Z3522⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1061 85),(R Z1870 u108 108),(R u114 Z2790 114)⟩,⟨⟨Z346,Z3966,Z346,Z346⟩,Z1227,Z2044,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u76 Z547 76),Z4039,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1511,(R u110 Z2369 110),Z3319⟩,⟨⟨Z805,Z4110,Z805,Z805⟩,(R u92 Z1651 92),(R (R u114 Z2591 114) u122 122),Z3602⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),(R u37 Z1908 37),Z2829⟩,⟨⟨(R u1 Z408 1),Z3985,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1309 u25 25) u28 28),Z2061,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4056,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1543,Z2386,Z3372⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4129,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u114 Z1752 114),(R Z2642 u123 123),Z3654⟩⟩,⟨⟨⟨Z174,Z3907,Z174,Z174⟩,Z1154,(R u37 Z1961 37),Z2858⟩,⟨⟨(R Z480 u12 12),Z4004,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u92 Z1421 92),Z2188,Z3246⟩,⟨⟨Z683,Z4074,Z683,Z683⟩,Z1566,Z2414,Z3465⟩,⟨⟨Z944,Z4153,Z944,Z944⟩,Z1796,(R u114 Z2674 114),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1015 u28 28),(R Z1842 u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z293,Z3952,Z293,Z293⟩,Z1201,Z2019,Z2910⟩,⟨⟨Z529,Z4027,Z529,Z529⟩,(R (R Z1470 u25 25) u61 61),(R u101 Z2317 101),Z3305⟩,⟨⟨Z777,Z4097,Z777,Z777⟩,(R Z1627 u28 28),(R (R Z2459 u46 46) u64 64),Z3550⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1066 85),(R u37 (R Z1888 u5 5) 37),Z2794⟩,⟨⟨Z376,Z3970,Z376,Z376⟩,Z1232,Z2048,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z555,Z4044,Z555,Z555⟩,Z1516,(R u110 Z2373 110),Z3325⟩,⟨⟨Z811,Z4114,Z811,Z811⟩,(R u37 (R u1 Z1672 1) 37),Z2600,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),(R u110 (R u101 Z1933 101) 110),Z2838⟩,⟨⟨(R u65 Z440 65),Z3989,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1341,(R u121 Z2096 121),(R u110 Z3204 110)⟩,⟨⟨(R Z642 u5 5),Z4061,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1547,Z2390,Z3394⟩,⟨⟨Z897,Z4134,Z897,Z897⟩,Z1756,Z2647,Z3661⟩⟩,⟨⟨⟨Z180,Z3914,Z180,Z180⟩,(R u85 Z1166 85),(R u37 Z1972 37),(R Z2880 u64 64)⟩,⟨⟨(R u76 Z488 76),Z4010,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u92 Z1427 92),(R (R Z2195 u44 44) u59 59),(R Z3260 u123 123)⟩,⟨⟨(R Z697 u46 46),Z4078,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1583,Z2418,Z3491⟩,⟨⟨Z962,Z4157,Z962,Z962⟩,Z1800,Z2678,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3820,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1021,Z1848,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z323 u5 5),Z3958,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1216,Z2025,(R u121 Z2941 121)⟩,⟨⟨(R Z534 u12 12),Z4031,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u85 Z1487 85),(R u110 Z2358 110),Z3309⟩,⟨⟨Z785,Z4101,Z785,Z785⟩,(R (R Z1631 u28 28) u64 64),(R u110 Z2465 110),Z3570⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1892 101),Z2803⟩,⟨⟨Z386,Z3977,Z386,Z386⟩,(R u121 Z1268 121),Z2052,(R u121 Z3137 121)⟩,⟨⟨Z564,Z4048,Z564,Z564⟩,Z1530,(R u110 Z2377 110),Z3331⟩,⟨⟨(R u76 Z820 76),Z4119,(R u76 Z820 76),(R u76 Z820 76)⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2618 u49 49) u59 59),Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3897,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1112 85),(R u101 Z1937 101),Z2842⟩,⟨⟨(R u65 Z449 65),Z3994,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2112,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z656,Z4065,Z656,Z656⟩,Z1553,Z2398,Z3412⟩,⟨⟨(R u114 Z924 114),Z4138,(R u114 Z924 114),(R u114 Z924 114)⟩,Z1765,Z2655,Z3668⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3940,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1170 85),(R u101 Z1987 101),(R Z2885 u64 64)⟩,⟨⟨Z495,Z4014,Z495,Z495⟩,(R u92 Z1431 92),(R (R Z2219 u108 108) u123 123),Z3292⟩,⟨⟨(R u110 Z717 110),Z4082,(R u110 Z717 110),(R u110 Z717 110)⟩,Z1591,Z2425,Z3509⟩,⟨⟨Z981,Z4161,Z981,Z981⟩,Z1810,Z2682,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3764,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z989,Z4166,Z989,Z989⟩,Z1817,(R u114 Z2687 114)⟩,⟨⟨(R Z272 u5 5),Z3945,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1191,(R u101 Z1998 101),Z2900⟩,⟨⟨(R u76 Z500 76),Z4019,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u92 (R u76 Z1436 76) 92),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3297⟩,⟨⟨Z762,Z4089,Z762,Z762⟩,Z1598,Z2430,Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1049 21),Z1867,Z2769⟩,⟨⟨Z336,Z3963,Z336,Z336⟩,Z1223,Z2031,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u76 Z544 76),Z4036,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1501,(R u110 Z2366 110),Z3316⟩,⟨⟨Z797,Z4107,Z797,Z797⟩,(R u92 Z1639 92),(R u114 Z2586 114),Z3578⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),(R u101 Z1901 101),Z2814⟩,⟨⟨Z403,Z3982,Z403,Z403⟩,Z1282,Z2057,Z3155⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4053,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,Z1539,Z2382,Z3341⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4124,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1737 u50 50),Z2636,Z3651⟩⟩,⟨⟨⟨Z160,Z3903,Z160,Z160⟩,(R u21 Z1142 21),Z1958,Z2853⟩,⟨⟨Z466,Z3999,Z466,Z466⟩,(R u92 Z1375 92),(R u110 Z2161 110),Z3240⟩,⟨⟨Z671,Z4070,Z671,Z671⟩,Z1560,Z2411,Z3428⟩,⟨⟨Z930,Z4150,Z930,Z930⟩,Z1785,Z2666,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1011 u28 28),Z1825,Z2692⟩,⟨⟨Z287,Z3949,Z287,Z287⟩,Z1197,Z2011,Z2907⟩,⟨⟨Z512,Z4023,Z512,Z512⟩,(R u92 Z1442 92),(R u110 (R u101 Z2311 101) 110),Z3302⟩,⟨⟨Z774,Z4094,Z774,Z774⟩,Z1606,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1062 85),(R u37 Z1874 37),(R u114 Z2791 114)⟩,⟨⟨(R Z349 u69 69),Z3967,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1228,Z2045,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u76 Z548 76),Z4040,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1512,(R u110 Z2370 110),Z3321⟩,⟨⟨(R u76 Z808 76),Z4111,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1656,(R (R u114 Z2592 114) u122 122),Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1105 85),(R u37 Z1911 37),Z2830⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z3986,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u92 Z1325 92),Z2062,(R u110 Z3187 110)⟩,⟨⟨Z618,Z4058,Z618,Z618⟩,Z1544,Z2387,Z3378⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4130,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1753,(R Z2644 u123 123),Z3656⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3908,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1156 85),(R u37 Z1969 37),Z2859⟩,⟨⟨(R Z481 u12 12),Z4006,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u92 (R u76 Z1423 76) 92),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3257⟩,⟨⟨Z688,Z4075,Z688,Z688⟩,Z1571,Z2415,Z3467⟩,⟨⟨Z945,Z4154,Z945,Z945⟩,Z1797,(R u114 Z2675 114),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1016,(R Z1843 u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3954,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1202,Z2020,Z2911⟩,⟨⟨Z531,Z4028,Z531,Z531⟩,(R u85 Z1475 85),(R u101 Z2320 101),Z3306⟩,⟨⟨Z779,Z4098,Z779,Z779⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2460 u44 44) u64 64),Z3563⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),(R u101 Z1889 101),(R u114 Z2796 114)⟩,⟨⟨Z378,Z3971,Z378,Z378⟩,Z1233,Z2049,(R u92 Z3096 92)⟩,⟨⟨Z556,Z4045,Z556,Z556⟩,Z1520,(R u110 Z2374 110),Z3326⟩,⟨⟨Z812,Z4115,Z812,Z812⟩,(R u101 (R u65 Z1692 65) 101),Z2613,Z3617⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R u101 Z1934 101),Z2839⟩,⟨⟨(R u65 Z443 65),Z3991,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1358,(R u121 Z2100 121),(R Z3206 u122 122)⟩,⟨⟨Z645,Z4062,Z645,Z645⟩,Z1549,Z2391,Z3395⟩,⟨⟨(R Z906 u50 50),Z4135,(R Z906 u50 50),(R Z906 u50 50)⟩,(R u114 Z1757 114),Z2652,Z3663⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3915,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1167 85),Z1983,(R Z2881 u64 64)⟩,⟨⟨(R u76 Z489 76),Z4011,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u92 (R u76 Z1428 76) 92),(R (R Z2196 u41 41) u59 59),(R Z3262 u123 123)⟩,⟨⟨(R u110 Z706 110),Z4079,(R u110 Z706 110),(R u110 Z706 110)⟩,Z1587,Z2420,Z3495⟩,⟨⟨Z969,Z4158,Z969,Z969⟩,Z1801,Z2679,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3821,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1026 92),Z1850,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z326 u5 5),Z3959,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1217,Z2026,(R u121 Z2942 121)⟩,⟨⟨(R u76 Z539 76),Z4032,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u85 Z1490 85),(R u110 Z2359 110),Z3312⟩,⟨⟨Z787,Z4102,Z787,Z787⟩,(R (R Z1632 u28 28) u64 64),(R Z2486 u108 108),Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,(R u101 Z1894 101),Z2806⟩,⟨⟨Z397,Z3978,Z397,Z397⟩,(R u121 Z1271 121),Z2053,(R u121 Z3138 121)⟩,⟨⟨(R u76 Z593 76),Z4049,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1532,(R u110 Z2378 110),Z3333⟩,⟨⟨(R u76 Z821 76),Z4120,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1712,(R Z2619 u59 59),Z3632⟩⟩,⟨⟨⟨Z139,Z3899,Z139,Z139⟩,Z1128,(R u101 Z1938 101),Z2849⟩,⟨⟨(R u65 Z450 65),Z3995,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2117,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z657,Z4066,Z657,Z657⟩,Z1554,Z2399,Z3418⟩,⟨⟨(R u114 Z925 114),Z4139,(R u114 Z925 114),(R u114 Z925 114)⟩,Z1770,Z2656,Z3670⟩⟩,⟨⟨⟨Z190,Z3941,Z190,Z190⟩,(R u85 Z1171 85),(R u101 Z1988 101),Z2887⟩,⟨⟨(R u76 Z496 76),Z4015,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u92 (R u76 Z1432 76) 92),(R (R Z2220 u108 108) u123 123),Z3293⟩,⟨⟨Z718,Z4083,Z718,Z718⟩,Z1592,Z2426,Z3510⟩,⟨⟨Z982,Z4162,Z982,Z982⟩,Z1811,Z2683,Z3760⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
