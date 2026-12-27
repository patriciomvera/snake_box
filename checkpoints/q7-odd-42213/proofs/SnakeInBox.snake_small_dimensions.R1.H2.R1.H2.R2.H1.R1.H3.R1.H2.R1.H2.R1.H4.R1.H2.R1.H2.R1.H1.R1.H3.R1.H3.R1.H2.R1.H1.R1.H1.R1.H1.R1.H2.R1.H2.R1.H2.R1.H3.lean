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
private def s2601304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335363) (lf 57349) (lf 57349)) (lf 91882494582086001678942224) (lf 8855446076609906933904) (lf 139104127525053)) (node (node (lf 927837190414786694) (lf 13087801408) (lf 927837190414786694) (lf 927837190414786694)) (lf 35738221977645) (lf 139103322218653) (lf 3293461)) (node (node (lf 34636831121431) (lf 139653010145376) (lf 34636831121431) (lf 34636831121431)) (lf 12953575613) (lf 1612349146650951718) (lf 3260747)) (node (lf 11879653541) (lf 1679437) (lf 110621361574202983892762670) (lf 3473791))) (node (node (node (lf 873787397950718084) (lf 16912449571) (lf 873787397950718084) (lf 873787397950718084)) (lf 8855301943827497320592) (lf 188022327394326) (lf 1153061709118423230)) (node (node (lf 14161240211) (lf 14362001475) (lf 14161240211) (lf 14161240211)) (lf 139101174472885) (lf 69825498701855) (lf 3326247)) (node (node (lf 10625612834976808796176) (lf 138554572243056) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 11953832472922519257092) (lf 57731273269289) (lf 3211615)) (node (lf 1417261) (lf 15906480269) (lf 62129454063665) (lf 131951059927056))) (node (node (node (lf 4765048839) (lf 131952670539816) (lf 4765048839) (lf 4765048839)) (lf 12819292327) (lf 2040033) (lf 141304224686273)) (node (node (lf 10404369013426501156891) (lf 117661166649416) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 69823350956087) (lf 122609976598687) (lf 3522869)) (node (lf 99517413499013) (lf 127008023109831) (lf 16175145129) (lf 3178857)) (node (lf 15906218125) (lf 13893165199) (lf 9445818464106941382832) (lf 126454307012636))) (node (node (node (lf 95118293082253) (lf 138550545711156) (lf 95118293082253) (lf 95118293082253)) (lf 1116998272919437480) (lf 53332555816989) (lf 3449251)) (node (node (lf 51129505521685) (lf 138552693194836) (lf 51129505521685) (lf 51129505521685)) (lf 140200551866527) (lf 15638225093) (lf 3522881)) (node (lf 127005875298439) (lf 13490512069) (lf 16175177901) (lf 3539313)) (node (lf 16040583343) (lf 132505178595529) (lf 25233924200) (lf 123155906297886)))) (node (node (node (node (lf 548871) (lf 14227767331) (lf 548871) (lf 548871)) (lf 132504104607919) (lf 14698602707) (lf 1139548160517701820)) (node (node (lf 82209907429036952849055752) (lf 123158187999296) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 68723839311901) (lf 139103053652125) (lf 3391773)) (node (node (lf 104464276209806) (lf 136354877866086) (lf 104464276209806) (lf 104464276209806)) (lf 17248559281) (lf 131407143297191) (lf 3359055)) (node (lf 483373) (lf 7315497029) (lf 140203907735759) (lf 86871082516496))) (node (node (node (lf 4630585349) (lf 98967321215016) (lf 4630585349) (lf 4630585349)) (lf 12550856883) (lf 14430150857) (lf 141304359002353)) (node (node (lf 29139004465157) (lf 15435874371) (lf 29139004465157) (lf 29139004465157)) (lf 103915996946589) (lf 105785658223678075989245982) (lf 3506473)) (node (node (lf 1351843) (lf 139654889193596) (lf 1351843) (lf 1351843)) (lf 14295867589) (lf 66527500509225) (lf 3408225)) (node (lf 7315234853) (lf 6376005711) (lf 13577312605488242360368) (lf 86871887822876))) (node (node (node (lf 108862792384647) (lf 100067638165556) (lf 108862792384647) (lf 108862792384647)) (lf 16711606453) (lf 6376104027) (lf 9482770506747171569856)) (node (node (lf 120407194837147) (lf 15772221512) (lf 120407194837147) (lf 120407194837147)) (lf 69823216705567) (lf 8265145767599913156766) (lf 3473719)) (node (lf 6641602578041397330052) (lf 8486430125394151096454) (lf 893035) (lf 3309933)) (node (lf 4228259887) (lf 1712209) (lf 2056371) (lf 138548935098396))) (node (node (node (lf 918828891648401540) (lf 13087719478) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819341499) (lf 68725987057741) (lf 3383707)) (node (node (lf 85835946946058649289785356) (lf 14362173526) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 140200551768223) (lf 129757943185572) (lf 3162439)) (node (lf 1384489) (lf 647235) (lf 16980484269) (lf 3449251)) (node (lf 35737416622121) (lf 132505178595473) (lf 16980599003) (lf 136350046027806)))) (node (node (node (node (lf 1204357) (lf 15033720928) (lf 1204357) (lf 1204357)) (lf 106114751766673) (lf 6241820741) (lf 210015244632126)) (node (node (lf 936845489248256140) (lf 131954281152576) (lf 936845489248256140) (lf 936845489248256140)) (lf 95509714816837451367415836) (lf 9298167940976408625308) (lf 3244321)) (node (node (lf 122058542669966) (lf 16108052592) (lf 122058542669966) (lf 122058542669966)) (lf 581699) (lf 1071984270166769830) (lf 3408215)) (node (lf 1417379) (lf 14027432133) (lf 140203773452463) (lf 105562780467216))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (lf 12685058213) (lf 1843415) (lf 141304358969569)) (node (node (lf 10182981059645083369476) (lf 16107724912) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 7084401006900703232156) (lf 123710025162911) (lf 3244331)) (node (lf 29140078370853) (lf 1630279) (lf 16712016103) (lf 3514795)) (node (lf 12685025453) (lf 7449862223) (lf 141303419363505) (lf 100066027552796))) (node (node (node (lf 40134926016521) (lf 109963242962996) (lf 40134926016521) (lf 40134926016521)) (lf 12953493673) (lf 14832853147) (lf 3187075)) (node (node (lf 120409073901723) (lf 139651399532616) (lf 120409073901723) (lf 120409073901723)) (lf 106115691405471) (lf 12986944728738600452128) (lf 3277117)) (node (lf 56628540153895) (lf 57729796874311) (lf 1925347) (lf 3285391)) (node (lf 11879702695) (lf 53331750395977) (lf 137454121795762) (lf 92369580261406))) (node (node (node (lf 87420906365063) (lf 123157516910646) (lf 87420906365063) (lf 87420906365063)) (lf 16845856923) (lf 105181121517887267174711324) (lf 3293453)) (node (node (lf 121506572230797) (lf 138552827412566) (lf 121506572230797) (lf 121506572230797)) (lf 35738356260897) (lf 1892455) (lf 3408201)) (node (lf 57727649128457) (lf 1679555) (lf 69826572574823) (lf 3187075)) (node (lf 35737416605737) (lf 123709085556881) (lf 2072701) (lf 11275624488)))) (node (node (node (node (lf 1335431) (lf 16107044899) (lf 1335431) (lf 1335431)) (lf 132503030800529) (lf 1761367) (lf 141304358756543)) (node (node (lf 1204243) (lf 13422362691) (lf 1204243) (lf 1204243)) (lf 103916399665309) (lf 53332690001999) (lf 3309861)) (node (node (lf 35736342732817) (lf 16913358972) (lf 35736342732817) (lf 35736342732817)) (lf 1859779) (lf 62129454243913) (lf 3539287)) (node (lf 1532079) (lf 14832738501) (lf 9372026984762365821102) (lf 117657408552976))) (node (node (node (lf 107763146522757) (lf 123156577386536) (lf 107763146522757) (lf 107763146522757)) (lf 170428463505446) (lf 1843413) (lf 141304224751857)) (node (node (lf 47832447049751) (lf 16913031292) (lf 47832447049751) (lf 47832447049751)) (lf 35738356244511) (lf 140202699612375) (lf 3440941)) (node (lf 95119098552453) (lf 56630687948871) (lf 132506789404841) (lf 3424615)) (node (lf 11611185293) (lf 16040730831) (lf 9445818464107210014928) (lf 109961632350236))) (node (node (node (lf 9887797121270329483268) (lf 126455917625396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 2039989) (lf 9224371956933029675162) (lf 3293443)) (node (node (lf 33537319477275) (lf 14227955796) (lf 33537319477275) (lf 33537319477275)) (lf 140200686117039) (lf 15101321425) (lf 3408193)) (node (lf 88859811120685952352403462) (lf 12101532526851584983048) (lf 13429788193594314407980) (lf 3441009)) (node (lf 12819226791) (lf 53331750363153) (lf 1024085) (lf 10603749406))) (node (node (node (lf 113811198713999) (lf 136351656640566) (lf 113811198713999) (lf 113811198713999)) (lf 35738222026781) (lf 121510733455517) (lf 3522833)) (node (node (lf 120958896808090) (lf 15772418144) (lf 120958896808090) (lf 120958896808090)) (lf 1441187619047702576) (lf 1612349146718330950) (lf 3539273)) (node (lf 10920940892388331929608) (lf 1794255) (lf 69826572574767) (lf 3359103)) (node (lf 35737416572945) (lf 132505178546321) (lf 141304224768221) (lf 12215148598))))) (node (node (node (node (node (lf 286725) (lf 1597603) (lf 286725) (lf 286725)) (lf 97318524493969) (lf 8855446076609772716176) (lf 1153060609606910172)) (node (node (lf 1187857) (lf 109964048269376) (lf 1187857) (lf 1187857)) (lf 35738221977629) (lf 139103053717709) (lf 3211543)) (node (node (lf 86441664369572614550798358) (lf 15435915366) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12953575601) (lf 131407277777095) (lf 3293515)) (node (lf 15637815465) (lf 6241787981) (lf 140203907735783) (lf 3506559))) (node (node (node (lf 1089541) (lf 16912769148) (lf 1089541) (lf 1089541)) (lf 12282405043) (lf 1540282755446259734) (lf 1153061708313116862)) (node (node (lf 115460667555987) (lf 14362894422) (lf 115460667555987) (lf 115460667555987)) (lf 106115557073053) (lf 69825364451415) (lf 3375401)) (node (node (lf 10625756950164884652048) (lf 139654083887216) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 11953868503918561476612) (lf 66528037642313) (lf 3293535)) (node (lf 4094042157) (lf 8707854109071898083468) (lf 13577312605488510992464) (lf 136349106503696))) (node (node (node (lf 11208351879) (lf 136350717116456) (lf 11208351879) (lf 11208351879)) (lf 104465887019174) (lf 2040009) (lf 141304224555201)) (node (node (lf 10404369013426501148690) (lf 123158724870216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823350956079) (lf 140202699579551) (lf 3359031)) (node (lf 12148121765) (lf 118211393151111) (lf 16712016041) (lf 3342697)) (node (lf 8707709976289488437388) (lf 16040845519) (lf 9445818463007429755056) (lf 15771861020))) (node (node (node (lf 112710479126669) (lf 139650057355316) (lf 112710479126669) (lf 112710479126669)) (lf 4228358203) (lf 53332555767885) (lf 3482023)) (node (node (lf 51131384602653) (lf 139652204838996) (lf 51131384602653) (lf 51131384602653)) (lf 105015642808479) (lf 15906709669) (lf 3547567)) (node (lf 6715398561535624495238) (lf 14027399365) (lf 139104396091597) (lf 3252619)) (node (lf 16040452239) (lf 114912858284177) (lf 17249018089) (lf 126454441230366)))) (node (node (node (node (lf 548883) (lf 14228414548) (lf 548883) (lf 548883)) (lf 132503030849681) (lf 14430134419) (lf 1153060608667254972)) (node (node (lf 97316511015053) (lf 126456722931776) (lf 97316511015053) (lf 97316511015053)) (lf 33538661785629) (lf 9298167940976811344076) (lf 3522845)) (node (node (lf 122056462254222) (lf 138553901154406) (lf 122056462254222) (lf 122056462254222)) (lf 1153027620231151792) (lf 1071984270166999238) (lf 3293521)) (node (lf 385059) (lf 7315628109) (lf 140203907735727) (lf 92368640737296))) (node (node (node (lf 2483134469) (lf 100066832859176) (lf 2483134469) (lf 2483134469)) (lf 12282388627) (lf 16711868629) (lf 141304359002337)) (node (node (lf 46731190509573) (lf 876611) (lf 46731190509573) (lf 46731190509573)) (lf 139100905971885) (lf 140202833862875) (lf 3522857)) (node (lf 1368227) (lf 117111747289221) (lf 13282196226605860044872) (lf 3440993)) (node (lf 7315365933) (lf 7449747535) (lf 13577312604388730732592) (lf 10940022812))) (node (node (node (lf 40133315338247) (lf 105565196386356) (lf 40133315338247) (lf 40133315338247)) (lf 1581239) (lf 6241869851) (lf 9482770504547611443392)) (node (node (lf 120407060603027) (lf 131954818023496) (lf 120407060603027) (lf 120407060603027)) (lf 69823216672815) (lf 1843297) (lf 3506487)) (node (lf 1368103) (lf 8486466154191170060422) (lf 909419) (lf 3342701)) (node (lf 7449485359) (lf 53331750412361) (lf 1859795) (lf 139648446742556))) (node (node (node (lf 918828892453707908) (lf 109963377180726) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685107355) (lf 53332555702301) (lf 3178761)) (node (node (lf 85837127537679366701088780) (lf 15772336214) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 7084410014100092207262) (lf 127558517031076) (lf 3227975)) (node (lf 26940786663433) (lf 745551) (lf 15906480301) (lf 3473785)) (node (lf 62125695688745) (lf 132505178579145) (lf 16980598971) (lf 138549069316126)))) (node (node (node (node (lf 1335429) (lf 15435874339) (lf 1335429) (lf 1335429)) (lf 132504104607917) (lf 1531274456545656852) (lf 210015244501054)) (node (node (lf 936845489248256140) (lf 136352327729216) (lf 936845489248256140) (lf 936845489248256140)) (lf 106115557187765) (lf 1826911) (lf 3326241)) (node (node (lf 35736342749213) (lf 16643981419) (lf 35736342749213) (lf 35736342749213)) (lf 1614019) (lf 1071983720075411622) (lf 3424599)) (node (lf 1532077) (lf 14832771277) (lf 131407143362735) (lf 9664225296))) (node (node (node (lf 11074117765) (lf 109962437656616) (lf 11074117765) (lf 11074117765)) (lf 103366241173668) (lf 1761481) (lf 141304358969537)) (node (node (lf 47830836371475) (lf 16643981379) (lf 47830836371475) (lf 47830836371475)) (lf 9298023808194401697964) (lf 140202833862863) (lf 3260715)) (node (lf 29139809902597) (lf 47834058006599) (lf 15638257865) (lf 3539297)) (node (lf 11879686285) (lf 100949364644900102929432590) (lf 141303419314385) (lf 105563585773596))) (node (node (node (lf 9740061023700435124228) (lf 116560312827956) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1581237) (lf 14967070875) (lf 3195139)) (node (node (lf 981886983818403986) (lf 117661971955796) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200686117051) (lf 1585320401457348640) (lf 3326271)) (node (lf 56628540203047) (lf 44535120453641) (lf 2056427) (lf 3309935)) (node (lf 12819243183) (lf 62127843418185) (lf 1024121) (lf 98966650126366))) (node (node (node (lf 113809185431687) (lf 126456051843126) (lf 113809185431687) (lf 113809185431687)) (lf 9224227824150620029082) (lf 139103322218715) (lf 3293455)) (node (node (lf 121508719730829) (lf 139652339056726) (lf 121508719730829) (lf 121508719730829)) (lf 35738356162593) (lf 61029942616135) (lf 3424585)) (node (lf 10920688686960707141640) (lf 1794253) (lf 62129856897103) (lf 3219847)) (node (lf 62125695672361) (lf 132505178579089) (lf 8389500989) (lf 12080021539)))) (node (node (node (node (lf 1597575) (lf 16107462768) (lf 1597575) (lf 1597575)) (lf 132504104607889) (lf 52232641372183) (lf 140203773386943)) (node (node (lf 1543675923) (lf 13423370312) (lf 1543675923) (lf 1543675923)) (lf 139100906021045) (lf 69825498701911) (lf 3211559)) (node (node (lf 53328528777233) (lf 17046683755) (lf 53328528777233) (lf 53328528777233)) (lf 1613893) (lf 62129454243881) (lf 3391835)) (node (lf 1925295) (lf 15906480325) (lf 9372022478413690945710) (lf 123154966773776))) (node (node (node (lf 1105927) (lf 126455112319016) (lf 1105927) (lf 1105927)) (lf 170428463505430) (lf 1745097) (lf 141304224751841)) (node (node (lf 47832446984199) (lf 17046683715) (lf 47832446984199) (lf 47832446984199)) (lf 69823350956091) (lf 122610245099679) (lf 3309873)) (node (lf 11611218085) (lf 56630687883271) (lf 136904835915945) (lf 3457383)) (node (lf 15906218149) (lf 14027448463) (lf 9445818464107210014896) (lf 116558702215196))) (node (node (node (lf 86321394720901) (lf 15772057652) (lf 86321394720901) (lf 86321394720901)) (lf 1581225) (lf 1810525) (lf 3326211)) (node (node (lf 51129505521691) (lf 15772319828) (lf 51129505521691) (lf 51129505521691)) (lf 140200686117023) (lf 17248821457) (lf 3440961)) (node (lf 127005338443943) (lf 12101532530700077023240) (lf 13429788191944845393964) (lf 3457393)) (node (lf 11745419407) (lf 62127843385361) (lf 1024053) (lf 109961766567966))) (node (node (node (lf 96217938911367) (lf 138550679928886) (lf 96217938911367) (lf 96217938911367)) (lf 68723839311931) (lf 139103053766813) (lf 3391763)) (node (node (lf 990895282651873420) (lf 131956428636256) (lf 990895282651873420) (lf 990895282651873420)) (lf 1441187619047702560) (lf 1612349146718330918) (lf 3162443)) (node (lf 10920940892388331913224) (lf 1925327) (lf 69826438291535) (lf 3383707)) (node (lf 62126769446953) (lf 132506252353681) (lf 141304224768189) (lf 12885426211))))) (node (node (node (node (node (lf 548869) (lf 13422362659) (lf 548869) (lf 548869)) (lf 132503030849705) (lf 14698586323) (lf 1153060609606910140)) (node (node (lf 44533509398543) (lf 116561118134336) (lf 44533509398543) (lf 44533509398543)) (lf 68723839311925) (lf 121510330736797) (lf 3277083)) (node (node (lf 86441664369572614550798350) (lf 15772467302) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 17248559295) (lf 128108608413863) (lf 3342667)) (node (lf 1044931881915957412) (lf 7315529805) (lf 132507192058063) (lf 3539327))) (node (node (node (lf 1409359877) (lf 17046683683) (lf 1409359877) (lf 1409359877)) (lf 12550840499) (lf 14967038151) (lf 1148555359906676926)) (node (node (lf 29139004465171) (lf 15033172035) (lf 29139004465171) (lf 29139004465171)) (lf 139101174472877) (lf 69825364418639) (lf 3424553)) (node (node (lf 303139) (lf 138555109113976) (lf 303139) (lf 303139)) (lf 13758963909) (lf 66528037642281) (lf 3318163)) (node (lf 7315267629) (lf 1695823) (lf 13577312605488510992432) (lf 138548129792016))) (node (node (node (lf 13355835527) (lf 138549740404776) (lf 13355835527) (lf 13355835527)) (lf 12953510069) (lf 1117015867253227720) (lf 141303956250849)) (node (node (lf 87421711769747) (lf 126457259802696) (lf 87421711769747) (lf 87421711769747)) (lf 69823350956063) (lf 140202699514015) (lf 3408183)) (node (lf 11611185285) (lf 127007486173319) (lf 15638012073) (lf 3178861)) (node (lf 1433647) (lf 16040714383) (lf 2056419) (lf 131951865233436))) (node (node (node (lf 95118293049477) (lf 105565330604086) (lf 95118293049477) (lf 95118293049477)) (lf 4094124059) (lf 68725987057749) (lf 3514795)) (node (node (lf 33537050976269) (lf 123159664394326) (lf 33537050976269) (lf 33537050976269)) (lf 140200551833775) (lf 15906414757) (lf 3178821)) (node (lf 8486322024707362447522) (lf 647245) (lf 139104396091565) (lf 3375481)) (node (lf 8781505959783715618958) (lf 132506252353743) (lf 2105593) (lf 15771877406)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362001443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318390276241) (lf 14698569875) (lf 2089087)) (node (node (lf 96766755192972) (lf 12885778496) (lf 96766755192972) (lf 96766755192972)) (lf 68723570810925) (lf 8265136760400524181660) (lf 3522847)) (node (node (lf 122058542669978) (lf 139653412798566) (lf 122058542669978) (lf 122058542669978)) (lf 1597507) (lf 1071984270166999206) (lf 3391829)) (node (lf 10994736881380318609442) (lf 6241755149) (lf 132507191861423) (lf 98965710602256))) (node (node (node (lf 2483200005) (lf 105564391079976) (lf 2483200005) (lf 2483200005)) (lf 1482805) (lf 1761493) (lf 141304359002305)) (node (node (lf 10182836931262867980292) (lf 1925187) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 139100905971869) (lf 123710025195679) (lf 3162411)) (node (lf 1859747) (lf 14295801989) (lf 13282196226605860044840) (lf 3473761)) (node (lf 90673421238059478307602444) (lf 7449731143) (lf 141303419363565) (lf 92369446043676))) (node (node (node (lf 40134925950983) (lf 12080144436) (lf 40134925950983) (lf 40134925950983)) (lf 1499305) (lf 1558297154291458074) (lf 9482761497348356702400)) (node (node (lf 102815008776339) (lf 136352864600136) (lf 102815008776339) (lf 102815008776339)) (lf 69823216672799) (lf 53332689952801) (lf 3522871)) (node (lf 30239724216359) (lf 1646665) (lf 1941739) (lf 3211631)) (node (lf 7449468967) (lf 62127843434569) (lf 1859763) (lf 10603487262))) (node (node (node (lf 1171471) (lf 116560447045686) (lf 1171471) (lf 1171471)) (lf 12819325083) (lf 68725987057693) (lf 3211529)) (node (node (lf 85837127663781805736230924) (lf 131955757547606) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9371810785588751548590) (lf 129757540286628) (lf 3293511)) (node (lf 57727649128487) (lf 12175328519692063703106) (lf 9298240007368015970476) (lf 3506553)) (node (lf 35737416622097) (lf 114912724066449) (lf 17114816731) (lf 139648580960286)))) (node (node (node (node (lf 1597573) (lf 15436374118) (lf 1597573) (lf 1597573)) (lf 132503030833297) (lf 14832804037) (lf 1720444884026638398)) (node (node (lf 114361021636750) (lf 138551351017536) (lf 114361021636750) (lf 114361021636750)) (lf 106115557187741) (lf 53332690034775) (lf 3178789)) (node (node (lf 53328528793629) (lf 16644923512) (lf 53328528793629) (lf 53328528793629)) (lf 1630403) (lf 1908841) (lf 3473751)) (node (lf 1925293) (lf 15906513101) (lf 140203773255855) (lf 109960827043856))) (node (node (node (lf 13221601413) (lf 116559507521576) (lf 13221601413) (lf 13221601413)) (lf 1499191) (lf 2040023) (lf 141304358904033)) (node (node (lf 47832446984211) (lf 16644595832) (lf 47832446984211) (lf 47832446984211)) (lf 1564735) (lf 123710025097375) (lf 3309867)) (node (lf 10773096719422698307588) (lf 56630687899719) (lf 15638257833) (lf 3359079)) (node (lf 15906250925) (lf 14027448519) (lf 141303419314353) (lf 10469531676))) (node (node (node (lf 9740205138888510980100) (lf 117659824472116) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1482921) (lf 14698569883) (lf 3227907)) (node (node (lf 981886983952621714) (lf 123159530176596) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200686117047) (lf 1585320401457250336) (lf 3350935)) (node (lf 56628540137479) (lf 12101532530700077023300) (lf 1941613) (lf 3342703)) (node (lf 11879702671) (lf 62128917192781) (lf 991317) (lf 100066161770526))) (node (node (node (lf 96217938927759) (lf 15772074038) (lf 96217938927759) (lf 96217938927759)) (lf 1548349) (lf 123709890977949) (lf 3457297)) (node (node (lf 103364630364300) (lf 126458870415456) (lf 103364630364300) (lf 103364630364300)) (lf 35738221944865) (lf 61029942616103) (lf 3457353)) (node (lf 10920940892388331929636) (lf 1925325) (lf 62129856897071) (lf 3375485)) (node (lf 35737416605713) (lf 132506252353737) (lf 68726792364093) (lf 12080930868)))) (node (node (node (node (lf 1335443) (lf 16643981347) (lf 1335443) (lf 1335443)) (lf 7084346957107568115856) (lf 188022797295686) (lf 1153061709118554334)) (node (node (lf 1234000593027235859) (lf 14227767363) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 139100906021021) (lf 53332690001951) (lf 3227943)) (node (node (lf 53330676293661) (lf 17047576702) (lf 53330676293661) (lf 53330676293661)) (lf 46734412161093) (lf 66527500755017) (lf 3440987)) (node (lf 1925307) (lf 13758931085) (lf 1974385) (lf 126453501706256))) (node (node (node (lf 4764803079) (lf 11275165736) (lf 4764803079) (lf 4764803079)) (lf 170427993604118) (lf 2040021) (lf 141304224751809)) (node (node (lf 10256632915856606773254) (lf 17047249022) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 35738356211759) (lf 140202699612319) (lf 3375413)) (node (lf 12148088997) (lf 98531217785703672605851654) (lf 16712081641) (lf 3506535)) (node (lf 12684992653) (lf 14966972615) (lf 8892402629997261095088) (lf 117658213859356))) (node (node (node (lf 95117487743109) (lf 131953475846196) (lf 95117487743109) (lf 95117487743109)) (lf 2040001) (lf 53332555817045) (lf 3350935)) (node (node (lf 33537051025429) (lf 131955623329876) (lf 33537051025429) (lf 33537051025429)) (lf 105015911309471) (lf 1153045214564942032) (lf 3473729)) (node (lf 127005875364007) (lf 12101532530700077006856) (lf 16980517101) (lf 3482023)) (node (lf 16040452263) (lf 62128917192721) (lf 696373) (lf 116558836432926))) (node (node (node (lf 113810124955783) (lf 139650191573046) (lf 113810124955783) (lf 113810124955783)) (lf 33539064504349) (lf 139103322218709) (lf 3490067)) (node (node (lf 120958896808076) (lf 136354475212896) (lf 120958896808076) (lf 120958896808076)) (lf 1441187619047604256) (lf 1612345848116068390) (lf 3195211)) (node (lf 97318121824421) (lf 1794243) (lf 110620845065368920025317422) (lf 3408255)) (node (lf 62125695639569) (lf 8855446076609906966728) (lf 141304224653533) (lf 12886237248))))) (node (node (node (node (node (lf 286727) (lf 13423108168) (lf 286727) (lf 286727)) (lf 106114751783057) (lf 14295916691) (lf 1153060609606779068)) (node (node (lf 82209907429036952849072136) (lf 117660629778496) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35738221912093) (lf 139103053717661) (lf 3293467)) (node (node (lf 122608365592731) (lf 131956831289446) (lf 122608365592731) (lf 122608365592731)) (lf 12953559217) (lf 127008828350631) (lf 3391821)) (node (lf 385069) (lf 6241755205) (lf 132507192058031) (lf 85771570872336))) (node (node (node (lf 2483101701) (lf 17046986878) (lf 2483101701) (lf 2483101701)) (lf 12148170899) (lf 122060220809414) (lf 141304359002361)) (node (node (lf 46731190509587) (lf 15033983072) (lf 46731190509587) (lf 46731190509587)) (lf 139101174472861) (lf 69825364418591) (lf 3457321)) (node (node (lf 319523) (lf 139654620758136) (lf 319523) (lf 319523)) (lf 14295834821) (lf 62129453998121) (lf 3375457)) (node (lf 4094009381) (lf 5436465223) (lf 13577312605488510795824) (lf 139647641436176))) (node (node (node (lf 13356032135) (lf 139649252048936) (lf 13356032135) (lf 13356032135)) (lf 1499317) (lf 1794139) (lf 141303956250817)) (node (node (lf 102815008792731) (lf 13422649416) (lf 102815008792731) (lf 102815008792731)) (lf 69823216705591) (lf 9371954918371161194702) (lf 3424567)) (node (lf 12148056197) (lf 7896134315035445444742) (lf 9150666052579047833768) (lf 3195245)) (node (lf 3288719399) (lf 8781650092566125265038) (lf 2056403) (lf 136349911810076))) (node (node (node (lf 112711552966797) (lf 12214362166) (lf 112711552966797) (lf 112711552966797)) (lf 1414164371881811994) (lf 53332555767837) (lf 3547567)) (node (node (lf 51129237020685) (lf 126458199326806) (lf 51129237020685) (lf 51129237020685)) (lf 140200551833759) (lf 129757943185604) (lf 3227973)) (node (lf 8486285992611741450374) (lf 630851) (lf 16980484301) (lf 3424633)) (node (lf 1450033) (lf 123709085573265) (lf 17114833147) (lf 131951999451166)))) (node (node (node (node (lf 1106053) (lf 14362632278) (lf 1106053) (lf 1106053)) (lf 132503030833321) (lf 1744981) (lf 210015244632158)) (node (node (lf 114358941237388) (lf 15772155968) (lf 114358941237388) (lf 114358941237388)) (lf 95509714830349899919622172) (lf 9298167940976811344028) (lf 3211553)) (node (node (lf 999903581552459918) (lf 16107044971) (lf 999903581552459918) (lf 999903581552459918)) (lf 565315) (lf 1044962122311188646) (lf 3359063)) (node (lf 1433773) (lf 100344827939109294114897932) (lf 140203773452495) (lf 100065222246416))) (node (node (node (lf 4630683653) (lf 11274838056) (lf 4630683653) (lf 4630683653)) (lf 1387141674136010772) (lf 16711950551) (lf 141304358969585)) (node (node (lf 10182981046450943836164) (lf 16107044931) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 139100905906333) (lf 140202833862871) (lf 3195179)) (node (lf 1351717) (lf 7822338331541218279556) (lf 16175145191) (lf 3490145)) (node (lf 11879686309) (lf 5302181903) (lf 141303419363537) (lf 98966515908636))) (node (node (node (lf 40134925950981) (lf 13087703092) (lf 40134925950981) (lf 40134925950981)) (lf 2039991) (lf 14967087323) (lf 3162371)) (node (node (lf 120407194820755) (lf 138551887888456) (lf 120407194820755) (lf 120407194820755)) (lf 96114251522628260181950494) (lf 1585320401457348688) (lf 3391803)) (node (lf 30239321546759) (lf 40136939708425) (lf 1958123) (lf 3244399)) (node (lf 7449600047) (lf 62128917192783) (lf 1728691) (lf 10940039198))) (node (node (node (lf 9961593105863934074886) (lf 117659958689846) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12550824091) (lf 105181121531399715726917660) (lf 3326217)) (node (node (lf 103914386186381) (lf 136353804124246) (lf 103914386186381) (lf 103914386186381)) (lf 1581121) (lf 129757942939812) (lf 3375433)) (node (lf 26940786647049) (lf 1695949) (lf 1957999) (lf 3539321)) (node (lf 62126769446959) (lf 132506252353741) (lf 17114816699) (lf 11274616867)))) (node (node (node (node (lf 1204359) (lf 1925283) (lf 1204359) (lf 1204359)) (lf 132504104607913) (lf 120960574963908) (lf 1720444884026638398)) (node (node (lf 114361021636748) (lf 139650862661696) (lf 114361021636748) (lf 114361021636748)) (lf 139101174472891) (lf 69825498701915) (lf 3227941)) (node (node (lf 53330676293663) (lf 16912449643) (lf 53330676293663) (lf 53330676293663)) (lf 1728707) (lf 66528037642343) (lf 3490135)) (node (lf 1433763) (lf 14027432077) (lf 8855513644349823500462) (lf 116557896908816))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (lf 34638307581975) (lf 16711950549) (lf 141304358904001)) (node (node (lf 47830836371463) (lf 16912449603) (lf 47830836371463) (lf 47830836371463)) (lf 35738356244535) (lf 140202833862815) (lf 3326251)) (node (lf 10773132750418740527108) (lf 47833655336967) (lf 132506789404873) (lf 3408231)) (node (lf 12684992677) (lf 14966989007) (lf 141303419117745) (lf 13087506460))) (node (node (node (lf 1155085) (lf 123157382692916) (lf 1155085) (lf 1155085)) (lf 16711590057) (lf 16846119067) (lf 3252619)) (node (node (lf 1286173) (lf 126458065109076) (lf 1286173) (lf 1286173)) (lf 106115691307167) (lf 1585320401323032608) (lf 3375425)) (node (lf 88859811084653856798556166) (lf 12101424440460528091144) (lf 62129722466349) (lf 3375473)) (node (lf 16040468655) (lf 62128917192777) (lf 991285) (lf 105563719991326))) (node (node (node (lf 113810124972175) (lf 131953610063926) (lf 113810124972175) (lf 113810124972175)) (lf 35738222026805) (lf 139103053766869) (lf 3490065)) (node (node (lf 120956816408716) (lf 15033262176) (lf 120956816408716) (lf 120956816408716)) (lf 11806208975238779502624) (lf 61029808136231) (lf 3490121)) (node (lf 10920940888539839889416) (lf 1695939) (lf 69826572574799) (lf 3416479)) (node (lf 62126769446957) (lf 123709085524113) (lf 1711436585126035516) (lf 12214255651)))) (node (node (node (node (lf 1597587) (lf 16644333688) (lf 1597587) (lf 1597587)) (lf 8855301943827497320616) (lf 188022797295638) (lf 1153061709118554302)) (node (node (lf 12013756563) (lf 14228676692) (lf 12013756563) (lf 12013756563)) (lf 106115557138605) (lf 69825498701903) (lf 3309863)) (node (node (lf 53330676293649) (lf 136355548954736) (lf 53330676293649) (lf 53330676293649)) (lf 46734143692805) (lf 66527500754985) (lf 3277149)) (node (lf 1053944579064430754) (lf 15906611405) (lf 62129856946257) (lf 15771762704))) (node (node (node (lf 4764917767) (lf 15771959336) (lf 4764917767) (lf 4764917767)) (lf 1396149973036613654) (lf 1843401) (lf 141304224686305)) (node (node (lf 1269787) (lf 116561655005256) (lf 1269787) (lf 1269787)) (lf 35738356211743) (lf 140202699579599) (lf 3391797)) (node (lf 11342749829) (lf 127007486189767) (lf 16175145161) (lf 3539303)) (node (lf 15906349229) (lf 16040714439) (lf 9445818464107209818288) (lf 123155772080156))) (node (node (node (lf 112709673787525) (lf 136351522422836) (lf 112709673787525) (lf 112709673787525)) (lf 2039977) (lf 68725987057755) (lf 3416479)) (node (node (lf 33537319477269) (lf 136353669906516) (lf 33537319477269) (lf 33537319477269)) (lf 140200551866551) (lf 1892579) (lf 3506497)) (node (lf 127005338427527) (lf 114912455614661) (lf 16175177933) (lf 3506545)) (node (lf 12819226767) (lf 101553901283135817486237712) (lf 2039929) (lf 117658348077086))) (node (node (node (lf 113811198828687) (lf 12885450816) (lf 113811198828687) (lf 113811198828687)) (lf 68723570860085) (lf 139103322218701) (lf 3178773)) (node (node (lf 1302559) (lf 138553498501216) (lf 1302559) (lf 1302559)) (lf 1441187618913386528) (lf 13208364209916567142438) (lf 3244363)) (node (lf 11879653543) (lf 1053962173398220994) (lf 110621361578709332567638062) (lf 3441023)) (node (lf 62126769446929) (lf 8855378520966094717072) (lf 141304224522429) (lf 548899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24ae08982bf05f5 0x1f1a496c3350839 0x9d41418609090e 0xb4c16c819e925f) (w 0x35425a811085a7 0x1a216cc19903a6 0x1dec3874931873a 0x198c39d84fc9267)) (q (w 0x54421186638e2a 0x1b0a49ac3350a42 0x53411c49378ef6 0x4d40c682cb8596) (w 0x194432b86950d62 0x24e6006864f0caa 0x1842040c1e30101 0x1574301493b8ae2))) (q (q (w 0x3f413580d4927b 0x1dfc30940d581ee 0x8ea330c7130cc2 0x179c301493f8172) (w 0x250e3bd87789283 0x10824a2c0c501e9 0x198420f49478172 0x252e05c84a71293)) (q (w 0x2536449825f1059 0x218443186271281 0x1574430494f90be 0x1574470495190ba) (w 0x94c416495391ba 0xb5c0cf495584aa 0x110c45f495785a2 0x10ec46f4959887a)))) (q (q (q (w 0x13ba4acc959119a 0x230a4adc327027a 0x23324aec4430882 0x25764ae88fd087e) (w 0x214a344c7770d11 0x181a4afc8510876 0x25324b0c5e70c5a 0x189c44a496384ba)) (q (w 0x18f444b46338c66 0x2502319c6331252 0x259e44889658aba 0x21124b4c895112e) (w 0x2596420884712ca 0x210a4b5c7730df9 0x25364a6896304b6 0x25824b6c5e70c0d))) (q (q (w 0x1dec393496f8542 0x13544b9c77912e3 0x95412c884292eb 0x25e6174819e92ef) (w 0x25ee461843b11a9 0x25ec21f8439117d 0x184427a85e092f7 0x25f616d862089eb)) (q (w 0x2494493862d1125 0x1d7438a497f8c66 0x1ddc38649818e76 0xc9c2ae84e69307) (w 0x220c21d8884930b 0x25c64b8870e930f 0x1cc43974989883a 0x13544c6c6df1317))))) (q (q (q (q (w 0x20a412f885e931f 0x179c302499192ee 0x21ac21d886c9327 0x265e1608612932b) (w 0x25b24ccc77b0dad 0x1a0c05e499b8c56 0x1a0e49b86d6817b 0x110c42f499d8472)) (q (w 0x1b0c11c499f90a2 0x116c2aa86089343 0x26963bd87569347 0x157430549a78e6a) (w 0x26ae2e486049353 0x20a24d6c68305f9 0x25564aa884b04b6 0xdb435a87250e05))) (q (q (w 0xebc20e49af831a 0x63432e86b6875f 0x26c615686068d6f 0xbf24d9c5eb033d) (w 0x21224dac4d5131a 0x20aa4dbc829049a 0x26dc12a89b9848e 0x26ee0d7819e936f)) (q (w 0x8235fc7770d7d 0x182a45ac81f116a 0x23ba4dec4890ac6 0x23024dfc4330886) (w 0x27064df88cd086a 0x270e24385e71361 0x1de24e2c2df033d 0x173c20b49999332)))) (q (q (q (w 0x1d9e3b48766938f 0x1dec39a49c98db6 0x272e0a580488e6b 0x1de235ac6b50319) (w 0x12044d84779934a 0x10340658458934b 0x19a4387841e8197 0x13544e7c727139b)) (q (w 0xcfc46049d18936 0x1a0c17d49d38682 0x275e2aa84e893ab 0x27661c8839509cd) (w 0x21224edc25910a5 0x21b24eec24f04b2 0x19a44d049df849e 0x278616082389343))) (q (q (w 0x275616089d50471 0x278e35287690db5 0xef44f2c453098d 0x13aa4f3c1110212) (w 0x1c5c20e49e9864e 0x126c11c86cb0cca 0x1da438949eb8582 0x10744f6c77f0e27)) (q (w 0x45c16282fc93df 0x19a4387841c93e3 0x27d63b486f293e7 0x27de26a835b0e56) (w 0x1b1a4fcc5e70c39 0x8e4363c77f0ed2 0x15b24fec61313f7 0x27fe27384eb0376)))))) (q (q (q (q (q (w 0x1a92500c2ab033d 0x5d43ac86a58ed2 0x13ac2aa812f0b56 0xa6c5004a0389ce) (w 0xd544f986ee9403 0x19a4361823c940b 0x282624d841c940f 0x282e064847b08b1)) (q (w 0x13a2506c56709cd 0xabc0cf4a0f8ace 0x284e07e8a11853a 0x184a50ac13d09d1) (w 0x9b41764a1792e6 0x196a50cc1110216 0x89c051465b8cba 0x286e4c584ce8cbb))) (q (q (w 0xc8250ec7310e2d 0x1bec190c6510dca 0xad43094a1f86da 0x288e16089fc9443) (w 0x134c512c98d05f5 0x26264c484d2944f 0x1b0c514c2b50471 0x25c426946698cd2)) (q (w 0x109621286228d87 0x1b2c33287170841 0x1b2c11e4a2b847e 0x58a332c7170cca) (w 0x67a38bc1d102fe 0x1cc437b4a2d8bde 0xd6c354c6a90def 0x149c1eb8a2f82f2)))) (q (q (q (w 0xf7426a4a3183f6 0x28d61e484d69467 0x195632b86550019 0x1d5232bc0c70219) (w 0x199c3554a378d6e 0x1b3633386cc8d57 0x56c0cf4a398472 0xf5c293835a9477)) (q (w 0x3ee06380fa947b 0xd52360c6670d81 0x1ac40c64a3f87ae 0x290615a86248d63) (w 0x67a37fc6ff06d9 0xa640cf42938526 0x1d743ad4a438552 0x16ac522c72d0eb7))) (q (q (w 0x2482524c4d7148f 0x248a525c6270c5e 0x292e52589290c72 0x12f422cc0c908b1) (w 0xdc1974a4d8bda 0x29462ee8828949f 0x1d82529c6f706a9 0x199e37085ab0cce)) (q (w 0x275237ac75d0de9 0x16c07e49d584ea 0x197c386841294ab 0x1c362b486088cbf) (w 0x3252bc56909d1 0x2182328c6510c9e 0x19942104a598bba 0x1a9e3ae86a694b7))))) (q (q (q (q (w 0xc8600683210c9d 0x28b2327c46709a5 0x12f43124a2d8aa6 0x1b0c5044a5d8bda) (w 0x179c30f46c38936 0x1c5e095871694bf 0x28da530c2b5047d 0x184c0e7857d0576)) (q (w 0xf5c4764a638c1e 0x299e19684ea94cb 0x21ea534c2e70c49 0x31407c4a6b8bb6) (w 0xd0453289d294db 0x29962ed889493a7 0x29be211897109a9 0x29c641b849b108d))) (q (q (w 0x29ce203822b0ba1 0x8ac53ac0c50145 0xb843124a77880e 0x25403183fc94f3) (w 0x263426b4a7b811a 0x14404a87a694fb 0xf5c5374a7f9462 0x2a0e0288a309503)) (q (w 0x254046839707f9 0x2a1e3bd86a2950b 0x2a2641589eb106d 0x2a2e47689eb10ed) (w 0x28c402880950f1d 0xcba3c7c9eb10d6 0x1e640488a03006a 0x28c4293843d00a2)))) (q (q (q (w 0x7ec3c788c113a6 0xdbc18a83311516 0x1702048c3c1076a 0x744048878f8c72) (w 0x52c12f81631512 0x141c28283310256 0xd1c1da824f0a12 0x2460238315086a)) (q (w 0x1f5c4a5c2cd1295 0x97444388650222 0x4ac0b4816303b2 0xc541a383c1077a) (w 0x177c0488963008e 0x29fa048c435049e 0x97c0b1884703a2 0x189c3198a4b11a2))) (q (q (w 0x93c198812b0296 0xc541a383c1076a 0x2a0c3d34633808e 0x211c3c780951246) (w 0x97438b88d1112e 0x24431989f904be 0xd1c1de83b50782 0xc54198814b086a)) (q (w 0x93c2848505008e 0x18ce06480f88123 0x1faa048c4430121 0xef452d81110172) (w 0x23c41a381db03b2 0x97c21a844302c6 0x4ac0a5809110f6 0x93c02383150662))))))) (q (q (q (q (q (q (w 0x1e3e22183468123 0x258e12e89eb1109 0x1c824b8c971099d 0x1c86254836d12d6) (w 0xaca4b5c05b011d 0x17bc53c42b384d6 0x1cc436f82fe93a7 0xbfa397c4d70e5e)) (q (w 0x17644294a0383f2 0xa4e14f82929463 0x58a14fc2190129 0x11c0958a4b84be) (w 0x183c3bc85a494f3 0x2a0e2bc81eb14ff 0x15b44ff8a4f09d1 0x258a4ffc34706de))) (q (q (w 0x10f443683310296 0x293e21a88d292c7 0x1e3a4b1c43d12c6 0xc542128623077a) (w 0x10f44b188e2884b 0x11c0ec84250bb2 0x14242f2824f14f2 0x110448040918122)) (q (w 0x7641278a4a8f1f 0x11c095878f084a 0x24a2212c5090122 0x244480863b0bb6) (w 0x1aa41ac4509884a 0x142412c88628f1f 0x10f422189fe8a13 0x23e40238315086a)))) (q (q (q (w 0x4ac1278163031e 0x189c2838505008e 0x18c4048862f02d2 0x23fa282c4250a12) (w 0x142431886270bb6 0x215a283c091084a 0x141441c850704ae 0x109428486310122)) (q (w 0x129c1628612884b 0x141e05c8a2a8a0b 0x252284c3db06b5 0x15c4307496380ea) (w 0x292e3bc85a893ff 0x185a53cc7690efd 0x18407e461793da 0x2a2e2c8819e9513))) (q (q (w 0xa4a387ca870e1d 0x67a149c2a11232 0x188214ac2950546 0xefc2cc42a3896e) (w 0x2a3626f850c950f 0x16943b4c7690eb1 0x1d5c2d44a8f8e72 0x2a3e54784fa9523)) (q (w 0x1cea39cca790e71 0xcc4289473b8eba 0x1bca549c56f14f3 0xd742d586f38ed2) (w 0x7923b4c05107b6 0x24cc3b24a9580ea 0x2a660638272952f 0x3e254dc9ed083d))))) (q (q (q (q (w 0x147c4624a9d818e 0x17544704a9f8a52 0x1812551c5d31543 0x181448c4aa58aba) (w 0x2aa62a9854d154f 0x2aae46e857111ad 0x2ab647683351195 0xd724ddc1d31375)) (q (w 0x196c0064aaf87b6 0x2ac6028835c8cb7 0x1f9a559c3351455 0x44255ac8770172) (w 0x1c404a4ab780ea 0x271617289c49573 0x16a24ccc9990c29 0x15c42d246f38de6))) (q (q (w 0x2af62b786249577 0x2afe0fd81f90f41 0x3f2370c6e30dc1 0x2a6c2824ac18066) (w 0x6bc10f4a9b894e 0x2b1603b83c69587 0x67a021c0430119 0x142a563c2a5052e)) (q (w 0x1442844ac989be 0x1a36371868c8a13 0x28b2565c9c905f9 0x2b3631186210b16) (w 0x232a567c6e105f9 0x2b32568c5290a4a 0x1714276497992f2 0x67c170862095a7)))) (q (q (q (w 0xf140404ad5945a 0x24c601a89308103 0x166a0b2c12b02c9 0x153c2cb459b8a9e) (w 0xd2618a83488b2f 0xcba1a3c315068d 0x4ac0b1432f8626 0x59e095816682c7)) (q (w 0x166218ac3150695 0x15342b6434b8a9e 0x52609481488adb 0x2a1a2ccc1291375) (w 0x15242ad49bb8a9e 0x15662a485588ab7 0x55a0acc12702b1 0xc3c1914157824e))) (q (q (w 0xcf6188833c8647 0x16022bfc54b0afd 0x152c2be45818a96 0x4d609281348afb) (w 0xeba09bc125026d 0x7f43b443af894a 0xb660ea82d88ed3 0x3249cc1251271)) (q (w 0x194c00646598cb2 0x194e33d809c801b 0x63204ec67d0139 0x1abc0c6467b8d5a) (w 0x636359818c8cfb 0x99a0d6c6b90359 0x1bec1b642678d9e 0x1abe37e836c8d5b)))))) (q (q (q (q (q (w 0xdb2359c70106d9 0x1c141b646b98e06 0xe3e383838e86db 0x11321d9c7090765) (w 0x1c7422646cf8e36 0xece3bd83b2889b 0x99a329c7770ca5 0x1ddc1c742678eee)) (q (w 0x1b3e3bb86ce871f 0x19da33ac75d0ce9 0x1cc404e46778e62 0x1a2e371868a813b) (w 0x1ba233cc6e30cf1 0x1dc433d46e38ee2 0x1ab63b886ac8cf7 0x32374c7730e8d))) (q (q (w 0x1dcc33e400d8ee6 0x1abe3b986ae8cfb 0x1a7234bc7630d2d 0x1d8c373469d8ec6) (w 0x1bae3b186ea8dcf 0x1aca0c6c7510319 0x1c9433846b38ea2 0x19ce39286728ce3)) (q (w 0x1a1a340c7250d01 0x1c9437646878e4a 0x1bee392870a8ddb 0x196237ec7250e45) (w 0x1c9435c46598e4a 0x1b4e36a86d28d73 0x19ba350c6d50d41 0x1b54349466f8daa)))) (q (q (q (w 0xdde1bb80208d27 0x8218bc3170041 0xc3401043138626 0xc6618c8020861b) (w 0x821b8c3710041 0x20c4010437d86fa 0x1c0644d80208dab 0x82381c89f0041)) (q (w 0x22e401047059102 0x1c2645e80208e0f 0x82385c8b10041 0x21a4010471b9146) (w 0x1c8e45380208e3b 0x82392c84f0041 0x7c1bf40218f6e 0x1cc6401837e803f))) (q (q (w 0xdfa00ac01506fd 0x205c398401b8036 0xc36400830c86ff 0x1b5218cc12d0631) (w 0x201c38046d58fe2 0x1c0e40587028e03 0x1c1a382c7fd0e09 0x209c38447079046)) (q (w 0x1c2e40d870a8e13 0x1c7238dc80f0e35 0x2044391471d8ff2 0x1c963fa87248e47) (w 0x1da2010c7ab0041 0x5c16c47318a4e 0x6c00f88b485b3 0x24fa3a3c915002a))))) (q (q (q (q (w 0x83c1584751857e 0x182c30185c30bd6 0x181a107c5410aba 0x272417d475d837e) (w 0x214419a88588ec7 0x14e42c185ba8ed3 0x21742b888588ee3 0x1f6c15f886a8ee7)) (q (w 0x144c2b786108eef 0x77c046477b8b8a 0xf5c1ae47b783a6 0x181c0da89b28ff3) (w 0x179c31041b58c16 0x844103819e9007 0x205e24b86128423 0x20c61e783d506d9))) (q (q (w 0x16aa427c5c90c11 0x2a62434c4d71346 0x7ec17f4881844a 0x15242a585a49137) (w 0x49c0928174913f 0x12ec2048a0a9147 0x102c05144098bd2 0x156a051c0c5044e)) (q (w 0x134a205c6b90e92 0x125c40b874992e6 0x125c26948a788ba 0x22e60ac81749163) (w 0x1d1a45ec4c31005 0x262c43449a38972 0xbf436e86df0eb6 0x282e2f586069367)))) (q (q (q (w 0xa46148818d0da1 0x200a543c0710221 0x11844584ad785b6 0x2b661ce806a9163) (w 0x181a56dc15109f9 0x11dc3a34add873e 0x179c4c98607073e 0x130425d8746873f)) (q (w 0x6c00f870495bf 0x53c11e4ae1802a 0x5400d870895c7 0x16c04b4ae5923a) (w 0x2ba6316880295cf 0x184a575c3d509ad 0x152c2d142c98592 0x1a340814aed8a92))) (q (q (w 0x2bc64a1861295df 0x22d2579c2b50615 0x185255ccae71572 0x264a0e4c1c90396) (w 0xb8c54a4ae78c5a 0x2bd631489f8952b 0x220a57bc2e71005 0x18a44014af987b2)) (q (w 0xf7e37d83de95f7 0x1bee49484c30fd5 0x21da57ec3cb0dfd 0x2bfe43d88650c82) (w 0x22dc457864110fd 0x8cc2e486069603 0x2c162a5860e9607 0x2242583c2bb0c25)))))))) (q (q (q (q (q (q (q (w 0x248a584c6290c5a 0x2c2658488970c82 0x248444a86371251 0xeac3074b099612) (w 0xc4a585c49f09aa 0xae417d4b0d806e 0x160c326427b84f6 0x189215cc6210c4a)) (q (w 0x1bdc3b64b0f8b06 0xa8441182929623 0x2c360948b0c8527 0xbfc4e4c9c90bc1) (w 0x2b864478ae09627 0x27e258ac49f0c25 0x15944c94b178b12 0xe6401c4b198556))) (q (q (w 0x1dc1f480929637 0x1e1c24387a4963b 0x25b6314896c8f0f 0x1ad258fc7550af9) (w 0x1432590c1e903e2 0x2c62591c58702ba 0x6c38d4b258c52 0x2c9e475801f002a)) (q (w 0x278e17e89e302f1 0x25cc4cb4b29857a 0x2c644e286209657 0xbea58cc5e70c52) (w 0x2c1c4d74b2d8dc2 0x2cc64a18614965f 0x1d1a4ccc99905f9 0x1822599c48908f6)))) (q (q (q (w 0x24dc11d4b358bd6 0x2ce64c584d6966f 0xc2a59dc3410a25 0xfac3a34b3d8436) (w 0xfa40474b3f87c2 0x17ac3024b4180ee 0x1d263a486129687 0x67c50085650c09)) (q (w 0x2d1e00d8b0c968b 0x1ae25a4c6cd0e7d 0x1a8a24bc49f092e 0x7c57249a19342) (w 0x2cc43934ae5923a 0x238c26187dc9663 0x2d364c684d29697 0xff25a7c6271325))) (q (q (w 0x11b42694b51876a 0x84c104819e96a7 0x7c00d870a8427 0x2cdc36b4b559222) (w 0x2cde1608b3696af 0x143c28581dd02c5 0x2d6e4a1861096b3 0x183a56ecadd169d)) (q (w 0x3f24b9c4d312e6 0x120c4a04b5d80c6 0x1d40494b5f8ac6 0xba430f40938416) (w 0x26625b1c58b16c3 0x23a5b2c4a1058a 0x1a740ab40f181e2 0x2d9e15f823a8d3b))))) (q (q (q (q (w 0x8e25b4c33106ad 0x13e20a9c2bd02a6 0xd525b5c3ab074e 0x10942864b6d8662) (w 0x123a212c60d0a16 0x1db2247c49106e6 0xf6426a44919316 0x193e08e864e96df)) (q (w 0x13524e7c9cf09a5 0x15a43024b718922 0x2dd62b4860a96e7 0x24b25bbc62d14bd) (w 0x15c430a4b799266 0x2df652284d696f7 0x2e420f4b7f8b52 0x20cc28e883a9703))) (q (q (w 0x2e1603080969707 0x20a25c3c9a709fd 0x15bc4e94b898bae 0x15840a184e89717) (w 0x2e3629188408ac3 0x1432272c4e5082d 0x185a048c50b0122 0x135230bc92d0ae2)) (q (w 0x18825c7c117093a 0x137c2744b9185d2 0x2e5626f84e69727 0x7440464b978a62) (w 0x13ea5ccc16300ea 0xf242df47398e72 0x2e7619a84229737 0x2e7e153848712c1)))) (q (q (q (w 0x2e862b781e70b49 0x2e8e29884df0121 0x15dc19983af0765 0x1de42d143af9266) (w 0x1de649984208767 0x273a5d2c6ef06b5 0x8e25d3c45f092a 0xb0445d4ba9824e)) (q (w 0x10ac2ee889c9757 0x2eb612c884c8857 0x3243ec442b8856 0xb043304baf8f6a) (w 0x1d443ec4bb18936 0x96443f82b10192 0x1c64366826b04ba 0x11443038603037e))) (q (q (w 0x2e443ec4bb388ae 0x108450480b91176 0x6fc135819f1766 0x200418886030c0e) (w 0x11442298457115a 0x2ece2ed884c9723 0x2e445dac8b704b2 0x2e46433842b1142)) (q (w 0x2ede30a856f1745 0x287430b87831152 0x22ec504849b0582 0x18e4313887f115e) (w 0x2e442ec88b70c7a 0x110422188a51132 0x10f444e88a10622 0x134a215c8670856)))))) (q (q (q (q (q (w 0x126c3274b91823a 0x2ee62c586228c9f 0x2eee31181e30221 0x2ef62eb82531099) (w 0x22725dfc5d71165 0x2f0e21c8bc18baa 0x22ca5e2c5d3116d 0x21325e3c42b177a)) (q (w 0x148c51f4bc98bae 0x226251fc30f0622 0x1bdc51f8bcb8876 0xc9c44c4bcd8eda) (w 0x105c5e685e10a46 0x114422a8bc1179f 0x18a45d582fa97a3 0x2eae304860304ea))) (q (q (w 0x2ebe08b811d175d 0x280445485871519 0x213428a814b09ea 0xb042eb85e10472) (w 0x22ec49b89430ece 0x2eac31486d70db6 0x22b440086090c06 0x22bc5d784f58aba)) (q (w 0x22dc228845717a2 0x2a3654b85e088af 0x219c22b8bc31149 0x2f1c43f842b1166) (w 0x251e188894688af 0x10ac45985d308ad 0x140458788a88857 0xda418888af0afe)))) (q (q (q (w 0x1d450944579176 0x1406456880100b6 0x202509c5e70c49 0xc3450981110a02) (w 0x22ec15a80c5090e 0x51c11940818582 0x9bc13585d7109a 0x1406186826f81a6)) (q (w 0x115a137c01104dd 0x1ffc0ff81f5146e 0x14940ba41f59156 0x4bc3aa882f08ae) (w 0xa1c11986b704aa 0x8dc0fa82ff04ea 0x1aac49987350842 0xc443b787650dc2))) (q (q (w 0xaf415a88ab0ffe 0x22ba0fac2b70582 0x13d65e7845789ea 0x20043148bb91689) (w 0x142a51bc5e7115a 0x137c54bc58f067e 0x148c4548899161f 0x7c51b88af0a2e)) (q (w 0x178428a84f50906 0x3342eb884d03ea 0x9bc18680a1013e 0x22ec2f382b5115a) (w 0x22dc04087b50582 0x13d204fc89d0ba6 0x22b4050801f0906 0x44403b8501019b))))) (q (q (q (q (w 0x179c15a809f0f26 0x22dc04082c11176 0x1ed408e889d0ba6 0x22742e988b70102) (w 0xab452a830c8103 0x1ed43c980c5090e 0x283a04fc11d023e 0x13d400a81470b96)) (q (w 0x2624066845b061a 0x17844268515013e 0x107449987650bae 0x179c0408493098a) (w 0xc4444e85d3116e 0x175416088bb115a 0x18a45e688ae8103 0x3aa0fac5e70c0e))) (q (q (w 0x19c434080590162 0x22ac3ff8b2103f2 0x161b3800b000a 0x14005c255105d) (w 0x1ed41418279109a 0x68c0fa845b090e 0x1a2c17d82fd04ea 0x103c05f876f0dc2)) (q (w 0x1662c1861c800b 0x147c45788a90c52 0x213400585e70a4a 0x2e00285d70bc2) (w 0xc44504849b0cc1 0x51c2e58a668163 0x33422d830d09ea 0x131442685151312)))) (q (q (q (w 0x2c2eb85e10926 0x179c5e08311000a 0x1604080b11176 0x2f04002809f1791) (w 0x2f14433842b10fe 0x2e45778718800b 0xafc08b8947093a 0x219c05f80050fb2)) (q (w 0x19cc35d400590fe 0x16840b6806f0402 0x17840d181c7010a 0xbf411c810509aa) (w 0x1a34393876505f6 0x1c6449986e10d9a 0x45c15f800906d2 0x1754216889c8013))) (q (q (w 0x14037c8a10017 0x165e08439114a 0x2062c484b30c45 0x21600f80150619) (w 0x1204fc31115b5 0x2c442f04005977a 0x3ae2ae8992819b 0x4162c484c50c45)) (q (w 0x18120fac4870c11 0x8062b485e7054a 0x9be13584830c0d 0x20045a282e9146d) (w 0x1822186c5e7115a 0x17745d643698ace 0x13d62f38b628857 0x10ae21e842b1139))))))) (q (q (q (q (q (q (w 0x442002c0051166 0x189c401450185d2 0x19c62c385bc8b43 0xbea339c521013d) (w 0x20044bc468196ae 0x45c26946bb915a 0x20060fc82fc8fff 0x1882455c25f105d)) (q (w 0x2eca138c27104da 0x45c17e497984ae 0x15742744a0f857e 0x15ae2b58148946f) (w 0x2eda577c56f0a21 0x1e0c12e887f0582 0xc4424d8a09143a 0x11044524b119142))) (q (q (w 0xd52588cb111757 0xf5c29381fb0de6 0x2e8c2b78583115e 0x97412f887f105e) (w 0x110c2208899114a 0x2c4445d830f0622 0x139a379c867086a 0x5444f54b11864e)) (q (w 0x2c616080b0975b 0x1aea5d7c15114b5 0x23c04a82710366 0x22ec3c988af00e2) (w 0xf641eb84930fb2 0x24b44a38a090792 0x1cf437b8a1d06aa 0xc3c18885210ce6)))) (q (q (q (w 0x19ce4bc88b684e3 0x110c44c82711155 0x219c21a88a1000a 0x9c65d586f31152) (w 0x21fc35dc49b132d 0x27b431786471176 0xc4431788bb1412 0x1e4e24d89fe8c8f)) (q (w 0x1e4a339c6270ce5 0x19cc45d8a0913da 0x19ce1888647115e 0x282445d86271769) (w 0x146c04f873d143a 0x19cc4178647115e 0x1bcc4548bab04e2 0x219c18884351142))) (q (q (w 0x28fc29180cc84e3 0x22bc3148bc4819b 0x2c02323c899019a 0x1bd451f80b10ba6) (w 0x191c45d8a090e2a 0x2272323c3111132 0x22cc32385d50876 0x22ca323c86704e2)) (q (w 0xd0c21346738baa 0x1be03788b28de7 0x1ba005c00b1165 0x2a037c2710c8e) (w 0x9bc00d464784e2 0x5c22984c501a6 0x9ac186426f8bce 0x270c2ae826f0c0a))))) (q (q (q (q (w 0x33445d88af0bce 0x21fa135c8ad0162 0x2134135826f84a6 0x22642e985d7116e) (w 0x21fa135c89d0876 0x12744a38009177a 0x2284339826b0fb2 0x22cc00280bf0c8e)) (q (w 0x16037886704e2 0x22ca004c7650bc1 0x10e4452406f978a 0x9c44598bc1000a) (w 0x9ae10b85c2800b 0x2d0a042c01b0109 0x22b404242718aba 0xc360e985be810b))) (q (q (w 0x188a323c2c105f1 0x22ca339c3b70772 0x16a23c9cbc30882 0x1cd427e47d983f6) (w 0x22b616086109157 0x25a4a3c9750c29 0x26a24bac3f300c6 0xab45524979855a)) (q (w 0xee42dd4a3f8bce 0x18a427a4b438b86 0x2e561938b9489eb 0x22a43b28735013d) (w 0x150429785e1105e 0x10ac45988670a2a 0x2eae1418b12813f 0x16242dc4bb3823a)))) (q (q (q (w 0xd5445d83c90c52 0x1db449986f71412 0xc3c18885e10eca 0x10ac4598793114a) (w 0x4f45e44bb58aba 0x20bc45484df09d2 0x15745da85290a3a 0x22bc04f842b1166)) (q (w 0x47417d409f9796 0x27c0668bca9153 0x11dc042842d1142 0x22cc3c988a50906) (w 0x10ac4598bc50856 0x27e33985be810b 0x10ac45980851781 0x1be215806e810b))) (q (q (w 0x115a5dac42b177d 0x227421d8899019a 0x2294433811d0baa 0x179c21588b30f26) (w 0x2134037896f10fe 0x3e2066c085176a 0x1bc0028457855a 0x160428bb5109a)) (q (w 0x1600280cd0f69 0x1445d80b104dd 0x22944338bb5109a 0x10ac00540058f26) (w 0x2132002c0051142 0x2e123824f177e 0x16aa037c28305f5 0x2c630480858aaa)))))) (q (q (q (q (q (w 0x180a005c00b0009 0x3362f3855d0c52 0x1872137c2b5159d 0x12cc58b442b895e) (w 0x1ed617382428f27 0x6c00a801f0e05 0xb84440484d91b6 0x67c5168a4310cf)) (q (w 0xd2a440c2150416 0xdc0a4489983ae 0x2b3e27381b71143 0x26a430185c509d2) (w 0x1eca58bc6390aba 0xf8c5624bb5855a 0x47c08b8788958b 0x67c5088b34976f))) (q (q (w 0x2efe29185e0977b 0x34a5e0c4070cb9 0x18ac1514bc384da 0x2f164e28a5e8547) (w 0x6fc5e3c269033d 0x2d525e4c6070c06 0x27a25aac911002a 0x2f0c0854bcb8a2a)) (q (w 0x2ec57181349787 0x1ad435886590d2e 0x78c1e28596979b 0x2f461d3833c979f) (w 0x27aa5e9c49b083d 0x287420f49eb866a 0x24fc05c8bd58d96 0x1b343c2893a927f)))) (q (q (q (w 0x2f664a1850497af 0x13f25edc4a10c25 0x20725eec127066a 0x17544044bdf8ba6) (w 0x2f8e2e9882097c3 0x16f25f2c11305f5 0x1bac3a74be787ea 0x2f8e2ae8be28dd7)) (q (w 0x175441089851011 0x126c30749858ba6 0x2fae0fd88a297d3 0x15745c94bed8a4a) (w 0x145428e8813027a 0x1b2439d84fa97df 0x207421c8be097e3 0x2fbc40c4bf38882))) (q (q (w 0x24dc0044bef8a46 0x27a45f0400993c2 0x2f8640984df027a 0x2fbe5f785290fdd) (w 0x2fd629282510fdd 0x295a332c665083d 0x137c4c24bf78286 0x2fbc28f88051026)) (q (w 0x20644c2c5e10a2a 0x24dc353876517da 0x149440c4bf98d92 0x297a4c2c5e1130a) (w 0x19bc02a4bfb8b06 0x228c2bf81f90eaa 0x13ec27e833902ee 0x2fec409851f17ba))))) (q (q (q (q (w 0x1aac39a8bed1032 0x20344c2876f0eca 0xafc41287cd117a 0x2fe45d489e1056a) (w 0x95412987ef0ff6 0x4940038003024e 0x1fdc12c881d0316 0x256c4044003848e)) (q (w 0x17545f187ef100a 0x17844c2851517de 0x20145f087ee800f 0x9d430441258a2e) (w 0x16ac589845b0aaa 0x7fc1ee811f09ae 0x20645f587ee8317 0x18f431c82570ff6))) (q (q (w 0x1a9c3b285e1103a 0x95e00186c9126e 0x1ce219cc11b1465 0x1fea39cc93b0ae2) (w 0x91c3fb82c104a6 0x2fb412a87ee8f9b 0x20742f0876f0d56 0x209431686270ff6)) (q (w 0x1fdc12b8ba90f9a 0x209212bc003048e 0x18a440e87fb0012 0x95c40c86390c82) (w 0xc12387f7024e 0x2074003864a8013 0x1d9412c800317e6 0xbbc09389e1126e)))) (q (q (q (w 0x1e41282470fee 0x18f440c8bf51039 0x492093c0030c82 0x206440e85250a46) (w 0x1fec00386290c4e 0xc0048515024e 0x1e24986228007 0x171c21340098ade)) (q (w 0x31432e41258c4a 0x9645ef4127880e 0x135a001c0031042 0xefc1a3425787b2) (w 0x1f362b785a28c7b 0x1fbe00185dd0fe5 0x2a923fbc46315d5 0x10f440447fb8c52))) (q (q (w 0x171c20b47ef8fde 0x20265d88bd2900b 0x258a406c58b158d 0xb1417d48138406) (w 0x20861c184709033 0x1352114c2291531 0x175c40e48258792 0xe00187f30fde)) (q (w 0x182a01bc037065d 0x18b410047ef8aca 0x1fce3148bfa8403 0x2b7240ec629147d) (w 0x2f2c56848a38bce 0xb661bc82d8917b 0x102a4adcb0912d1 0x45c5b2440b8a92))))))))) (q (q (q (q (q (q (q (q (w 0xebe25283ae92d3 0x1006201836f0801 0x2c5a201c6271145 0x126c30b48a38a7a) (w 0xebe1e683ae8c2f 0x13924bcc48112f1 0x181c3058b030b8e 0x2616156848709cb)) (q (w 0x2e0a51fc01f168d 0xc1904a99953e 0x2a7e31589f88643 0x26c256ec1510479) (w 0x182a575c5e908f6 0xe6401b4b178736 0x8e25b2c4e9168f 0xcd427c4b8384c6))) (q (q (w 0x27ce4f9876489f3 0x2ea62b282ab0c15 0x16025d8c0b50479 0x19fc0564bcb839a) (w 0x4da056c0030ca2 0x127447946958d2a 0x126c3f64bdd8942 0x24525eecbdd0fbe)) (q (w 0x16443124bdf8ba6 0x2e4253841e97c3 0x144c2a78a8a97c7 0x2fae31389f89517) (w 0x2fb605a80bb0159 0x168c2d481a50815 0x77c0de8bc6834b 0x43408580f701f2)))) (q (q (q (w 0x2d6e5ad875683bf 0x8fa525ca4b0c29 0x183a11fc2cd0172 0x18ac57b4bc78946) (w 0x172e2e5841697df 0x2fce26a838309a5 0x1942531c00314c5 0xc00646518006)) (q (w 0x196e001865a801b 0x196232ac0030ca9 0xc35a46598006 0x1ade00186b68d6b) (w 0x19ea358c0030d61 0xc33e467b8006 0x636001818c8cfb 0x26ba597c003165d))) (q (q (w 0xc59049af8006 0xa4600182909643 0x170a001c0031799 0x23ba5e6c1e70792) (w 0x23725fac43d085a 0xb145ed4bf9887a 0x2fee359871e97b7 0x2dc20f48219042)) (q (w 0x177c5fa8a4e816f 0x233c1ec87a4949f 0x2f6c596878497fb 0x16f2596c117058a) (w 0x19aa0ddc1bb035e 0xf5c525466b8ca2 0x2f6e1eb85a89497 0x1c8a5ffc49b0c29))))) (q (q (q (q (w 0x23e400f80150036 0x158c1f585b89803 0x301632d836c9807 0xbec17f82b71641) (w 0x2d4e08e8b52980f 0x30263ac87670bc1 0x5443b2873509f5 0x2c5e1cc8b1689f7)) (q (w 0x180a406c80d16ed 0x6fc07e4c0b8b92 0x4ac51d41bf8382 0x11540694a3b8a22) (w 0xccc20e40a18142 0x2f2252c4a508ab 0x26c05640bd801a 0x126424a86fe815b))) (q (q (w 0x72e0e5857c981b 0xafc11d86831255 0x303e18e8c049257 0x29e2608c4650ffd) (w 0x58c2894a798296 0x30562eb89149827 0x305e2a685530c09 0x3066273803709d1)) (q (w 0x306260dc5d51229 0xdd62a8854d06ea 0x2aa260cc14b0a25 0x14cc5884aa98ba6) (w 0x143260ec5510a9a 0x174c48c4c1f8a5e 0x1434023850a9843 0x30962a8854f1847)))) (q (q (q (w 0x1dba60ecc1d1191 0x309e2f08a399472 0x2462614c5d511b5 0x175c42d4bdf97be) (w 0x30b60a882389857 0x30be2a8854d1621 0x30bc6144c319192 0x216c15086049867)) (q (w 0x154c2e985d71232 0x245261ac9150a9a 0x11f44a04c339866 0x9741848c34986f) (w 0x286e50d875e986b 0x5e261cc61f1239 0x26044964c3b82a2 0x24641498c169303))) (q (q (w 0x6042744c3d8336 0x15442a681830303 0xa4c3168c16987f 0x30ba149c19b1232) (w 0xcd41aa4c2f8a8a 0x30be61788da9883 0x1f0a621c5311209 0x180a622c91903ea)) (q (w 0x139a623c54d0aa6 0x654624c4e91142 0x107a625c5510a9a 0xfec2dc4c4d816a) (w 0x153c04888f90c8a 0x30a2048c5510a9a 0xd842734645885a 0x15442a6837b068e)))))) (q (q (q (q (q (w 0x87c04889150c8a 0x309461a8195043a 0x45c3f240918336 0x153c285436185fa) (w 0x2bc436b437b8aa2 0xdea612c2fd0fcb 0x2b2c2f040918122 0x87c297809086f7)) (q (w 0x24661a819b032a 0x28562a8854d1429 0x2b2e04885d710b6 0xad416086251239) (w 0x2b2a627c54f0aa6 0x1432565c0910a6a 0x2b2c48a853b02fe 0x24604885510a9e))) (q (q (w 0x1e7c10c893b1221 0x5fe4a18091120a 0x9d414182851889 0x30c229dc54d0aa6) (w 0x154c215493b8a3a 0x15340c0442b8a9e 0xa0435b41818aa2 0x311c48c4acb84ee)) (q (w 0x311612c8c4a9863 0x3112124c2491895 0x27ac4754c518302 0x92443a8151086a) (w 0xfec1fc88f91192 0x15342a785e50b72 0x20fc0488905111e 0x30d40ca821f043a)))) (q (q (q (w 0x5444f045e58336 0x314e3b786cd13d7 0x312a619cc511865 0xad4625c2430446) (w 0x216c29d837498ab 0x1b8462a82f9048e 0x30cc2f0876f03ce 0x24540c0883f0a3e)) (q (w 0x241461a888f18a2 0x27ac43a43758122 0x17843b786cd06ea 0x244482883f0a3e) (w 0x223c62889150302 0xb9c1b04375986a 0x30d444781e7056a 0x1dbc3708c4b06c3))) (q (q (w 0x60441f851f0bc2 0xdd448e8091120a 0xfec31a85b88a77 0x13a24f5c54d0a9e) (w 0x21d22a8c5510a9a 0x4bc2a84a299452 0x1dbc0a886ab02ea 0x79c29d85e110ea)) (q (w 0x244482883f0a3e 0xdd448e89eb11f2 0x6540c0821d043e 0x15229dcc350336) (w 0x2ec21045518cd6 0x1194618466b8676 0x24b44754c3188b6 0x6740cd82eb0986))))) (q (q (q (q (w 0x2444828493186a 0x1c9c37083611266 0x124c30f84cf0e66 0x30c42a785530c3a) (w 0x16e41e4843d11b6 0x23242a7854d0c5e 0x245431785b907f2 0x24744f588f90a76)) (q (w 0x60410e821f06ea 0x15340cd854f032a 0x87c29e8181986a 0x66c61a819502d2) (w 0x21d40a88a28833b 0x1b84048890506c2 0x8762f0876f0d9a 0xbae2a785530c3d))) (q (q (w 0x14540ce8915043a 0x151441f419d8302 0x246210ec181033a 0xf5c60b85ab0be6) (w 0x47c3cf82191222 0xad417c82fd04ea 0x1dac370875b05d6 0x87446485e10ede)) (q (w 0x145461a888f03ce 0x8760c0819d107e 0x20fc10e85431229 0x87a0cec181033a) (w 0x16d40ca819b0306 0x67661a8181033a 0x23e4318862b17bd 0x60c0c0421d833a)))) (q (q (q (w 0x124c546841c85d7 0xcd42a785530c3a 0x244482842b11d6 0xdd63b785e086c3) (w 0x87c29f83611191 0x30d40cd819505d6 0x23e410e81810a2a 0x14f410f419d833a)) (q (w 0x67448a8543043b 0x60461a819b032a 0x66c0ca821c833b 0x6042a18181186a) (w 0xbae0a88a38843b 0x154c13a8285154d 0x9d455443618a9a 0x79c12182b505f2))) (q (q (w 0x6540c1821f0b6a 0x17843b786e10336 0x87448a81810a2a 0x1d92215cc35111e) (w 0x20c10f85e102fe 0x14540ca819b0442 0x87448a8c350302 0x21d4160819d123a)) (q (w 0x223c0ce891d0856 0x15040c04083986a 0x314c2f040838106 0x21d4041883f02ff) (w 0x24140c085150856 0x223c10e89150122 0x20e0ce891d186a 0x314c43a82231855))))))) (q (q (q (q (q (q (w 0x60428a883f0bc2 0x87448a8091120a 0x67448e8c35111e 0x20e0c081830106) (w 0x17840c0c8ab0ec9 0xcd428e80830296 0x60e04889051192 0x10ec0c1842d11d5)) (q (w 0x67635b87548307 0x9220c1c1831851 0x87c0c189150b6a 0x30fc0b28c35032a) (w 0x87604880830336 0x154c12085e51871 0x66c61f81650a9e 0x60c48a80910106))) (q (q (w 0x65410f853d043a 0x24540cd8c3f186a 0x97c62240838306 0x60e50a883e8123) (w 0x656048853d1221 0x66e1eb849b099d 0xbfa10ec9a709f1 0x27bc4ff4221969a)) (q (w 0x30b46214241866a 0x92617c86d7126e 0x20fc42d81fb06c2 0x93c12f825910ea) (w 0xad40ca825d111e 0x153c2a9891d0c3e 0x30b20cac0910bc6 0x1141a4442b97ae)))) (q (q (q (w 0x14ee29e809089f3 0x14ec48881fb0491 0x20fc42d82c106c2 0x97c12c888f10ea) (w 0x178c0ca825d049e 0x65660a80918122 0x135a124c0911835 0xd861e8835d070e)) (q (w 0x30a229dcc371851 0x19522a1c60908fa 0x183a2a2c6b1029e 0x65442d459f8b3e) (w 0x178e0fd82f8832b 0x24542a6862b0a75 0x11f4623453b8122 0xe161c2855a8bcb))) (q (q (w 0x30ba2f9c5790d61 0x250c4ff46318492 0x1c861d887208f3f 0x16aa34dc67d0d35) (w 0xad417d49a78706 0x1a6e34d815693d7 0x27be16182bb0d69 0x285648c86431879)) (q (w 0x154c17c82750a85 0x150e04889150a9a 0x150c0fd8255107d 0x285444789190dc2) (w 0x2441ba89148a87 0x91c43a82c10a86 0x30a21baca15111e 0xdd4488863f0bca))))) (q (q (q (q (w 0x174c48c8091122a 0x23e46158091122a 0x30821bac091122a 0xdd448e88f90a76) (w 0x60a1bac091122a 0x145404889150a52 0x15342a78be68a77 0xdd428a88f90106)) (q (w 0x244429281828a87 0x245429d88c90a86 0x30ac1ba85150122 0x265a0c1c091122a) (w 0x150e3b283759286 0x17842a1824710e9 0x150e0488915123a 0x126c2a18253111d))) (q (q (w 0x24546158183123a 0xeac4d745438122 0x17960fa8c288757 0x91c61548f98f86) (w 0x179248cc091122a 0x154c08e87c3055a 0x60c04889150a9a 0x124c62745e590b6)) (q (w 0x9d4304845b09a6 0x15342a985e51626 0x21d42f0876d1316 0x60c04889151232) (w 0x47447c45e583f6 0x179417c82fd04ea 0x1b842a6855303f6 0x24448a85e10ede)))) (q (q (q (w 0x47426b45e58306 0xab422d87c310eb 0x16fc60b86030792 0x154c2f289110c52) (w 0x150c041854d0a9e 0x17843b6898b10b6 0x30840c18091122a 0x9540488915107e)) (q (w 0xa4a041c85b111e 0x245442d80830ba6 0x1a041c5430122 0x175c0414007856a) (w 0x1782041c091122a 0x191447541838ec6 0x20e04889150106 0x2002149c1ab0b55))) (q (q (w 0x14a460e4543823e 0x92446d893b120a 0x20c28a8091122a 0x244318883e8123) (w 0x232429d81948123 0x16a2041c0830122 0x2fba048c3b10752 0x37c17c4195896e)) (q (w 0x926315880281bf 0x183a1d4c1a70d69 0x11ba29dc41d075a 0x2ed2237c6b30e3e) (w 0x71c0ac454d8542 0x2ba22a7c17702f6 0x18fc4bc455385b6 0xab42f387ca8bcb)))))) (q (q (q (q (q (w 0x5ea318c9a9127a 0xd3c1904645834e 0x31c08443218052 0xa3c0c686d08e3f) (w 0x1b46123886a851f 0x21923b1c24710e1 0x200642587c3848e 0x227a41fc13702e9)) (q (w 0x91c43e485b83f6 0x23261238876911f 0x236e012802d02f5 0x122475c24710f5) (w 0xa0411748f980e2 0xb1c30949058262 0x245609889389223 0x2b2248cc2630c25))) (q (q (w 0x1ac248ec52f0b06 0x156a49cc1f303d6 0x1a840ac493b8716 0x25e6199833506da) (w 0x23fa06ec0dd05ed 0x2856480885712de 0x21724b3c9671129 0x28a64318861019a)) (q (w 0x23ea122c24510f9 0x1892546c62b0c52 0x2222553c111078a 0x16aa554c63f0c82) (w 0xe2c4d34ae98712 0x11be048844908de 0x269e4188ae906d9 0x18b44328a690fad)))) (q (q (q (w 0x2bdc3eb4ae98bce 0x2d42104b4d90ca 0x137c2c18c1e976b 0xcdc026835897af) (w 0x2f9e0a884fe97bf 0x2a7a5f7c5c509cd 0x14bc2734c158b22 0x306e05a823a982f)) (q (w 0x196c018802902ed 0x15a40a44c1d9762 0x30860fd85aa983f 0x217460bc4df182d) (w 0xb4a4a8c85912a2 0x20c0cf42d38106 0x255e0418956833f 0x290a508c0831421))) (q (q (w 0x20c14a4a438106 0x16660418598852b 0x2b1a4e2c0831389 0x20c5004ac78106) (w 0x2b560418ad49403 0x6d200ac0830029 0x20c10841b58106 0x6e041801a8423)) (q (w 0x2c6200fc083003d 0x20c5a24b198106 0x84e0418212968b 0x2f125e4c0831791) (w 0x20c4404bc58106 0x2ef60418bbc9103 0x28fa0efc08303bd 0x20c51d4a3f8106))))) (q (q (q (q (w 0x20e041880c9477 0x1f4c425855310c5 0x203608d84d68aa7 0x4da45cc1a71171) (w 0x26c05e41378352 0x7ac2d54c298016 0x5d2615c5a30b02 0x1d8c42b4137826e)) (q (w 0x30c600a8724985f 0x5d2619c2470f61 0xaf435a4c35846e 0x285650a8888986f) (w 0x57410585871529 0x30e600f8706952b 0x30c600f801b1861 0x30f600a801f0da9))) (q (q (w 0x2ee261fcb6315a9 0x310e5008bb985d2 0x67a622cb25187d 0x2f0c0884c4785d2) (w 0x15a44c94bc380fa 0x313e02d80389897 0x30e600a801b1871 0x314613b82810d69)) (q (w 0x108262ac58b1401 0x2f3c0884c57866e 0x2eee1748bba98b3 0x2eec5008b7315a9) (w 0x316e3158b738bce 0x2f8262ec2e90c45 0xba45084be185d2 0x317e2f3812d0c4a)))) (q (q (q (w 0x2b52630c56f0c45 0x2ec62b4ad59776 0x18a4621896c98af 0x318e5dd8a009887) (w 0x2f22632c0750119 0x31c0cf42e585ca 0x284407e80f900c2 0xb8c16e819e98cf)) (q (w 0x297c1e184c885bb 0x75c5004c699006 0xfac60186050b86 0x131457043eb8ac6) (w 0x91c4144c03897a 0x1d40844c6b9056 0x3e40ef8a110c32 0x31be0df860898db))) (q (q (w 0x5400f801b0041 0x31ce06281de98e3 0x31d625e84c51801 0x179c47d8a8d1279) (w 0x2f2c15e8238951b 0x6c61e4c778b02 0x31e623387ca987b 0x67a63dc5750b51)) (q (w 0x31f65088a9d953a 0x287a607c31f181d 0x746394a1f861e 0x18fc1f284dc98e7) (w 0xb7432b819e98ff 0x320e2bc85a49903 0xb8c16e8a1118dd 0x31be2e285cd0486)))))))) (q (q (q (q (q (q (q (w 0x24f42a0855d17dd 0x32160d485aa97df 0x1072643c2130615 0x124c55e4c898ed2) (w 0x4ee09d8a56957b 0x219a52bc5870a19 0x95a433c19f145a 0x45c4e74257823e)) (q (w 0x1d1a645c0b9093a 0x12d463f4c8d896a 0x323e2c685be98ff 0x1f1a648c4bd0e8d) (w 0x26c622d84671362 0x13a2649c1ff0f45 0x67a64ac55d0a82 0x74c0884c978ad2))) (q (q (w 0x2a6e05c8a9a9933 0x13ac274839b0ad9 0x326e37087608adb 0x3276308856f0a19) (w 0x28aa64fc5d910f5 0x23fa650c33b02aa 0x326c17e4ca38bb2 0x1ebc153884a9937)) (q (w 0x329e2888908994b 0xbf2151c5e70545 0x16543124ca983de 0x5a42ea89909957) (w 0x2db61e48b6c9323 0x3252656c58f153d 0x13146484caf89be 0x320e0f78c829923)))) (q (q (q (w 0x32c60888bcf0c49 0x2642659c0c51169 0x274c0cf49918bba 0x32de24e87fe996b) (w 0x24fe24e82bf127d 0x25c61eb89711259 0x195a120c49b0481 0xb8c121465785c2)) (q (w 0x32ee06480f69973 0xbf2577c33115dd 0x25265ec11f03fe 0x263c65e4cbf80ee) (w 0x1d1a660c3dd023e 0xd52661c47308fe 0xcec52d4cc58792 0xd1c289415582aa))) (q (q (w 0x30de15b8c368677 0x331e2c882e914bd 0x195c5088c4b033d 0x9c1174c4b9776) (w 0x332e0d3828e9993 0x181a666c24f10e5 0x291426a4ccf9422 0x325440d4a458b46)) (q (w 0x4cc48a4c958252 0x334605d8154922b 0x334e0a7833714b5 0x286266ac045068d) (w 0x335e2c983c3078a 0x2ac2557c051155d 0x8041694cd987b2 0x33760288a3c99b7))))) (q (q (q (q (w 0x179c30f83c31005 0x215c120885c99bf 0x26045f34ce190b2 0x187c401856f0926) (w 0x212a4c0c3350bce 0x338e2ee825d04b2 0x303a31ec63d16b1 0x16142884c0f861e)) (q (w 0x339e2b282d299cb 0x13a415282a11141 0x339c4c94ce989ce 0x1ec0cf4ce78fe6) (w 0x33b6227874699d7 0x1992523ca470335 0x217a0a7c0bb029e 0x17541298cef8bba))) (q (q (w 0x119c3e34cf199c6 0x33d60e8851099e7 0x307e2738c1f09d5 0x139c0a38b17065d) (w 0x247c26f855d09d2 0x33de1a685150a4e 0x170a67cc56f0b75 0x84c1928a3f07c2)) (q (w 0x28fe27484e70bd2 0x28da67dc2710425 0x33f628a8129025a 0x28fa67fcad11065) (w 0x157455282710b8a 0x211c2928922947f 0x2b1c2c88b769a03 0x113c6344b7799b6)))) (q (q (q (w 0x31a666d89611006 0x340e42e85251051 0x241a657c13d195d 0x2ae2682c83b0a4a) (w 0x314031874707c6 0x2ae607c80fd0192 0x28fa683c5671325 0x2fc411e4a3f8a7e)) (q (w 0x149467e881a97e3 0x321e4ab8c8699fb 0x7c00a801b0e01 0x342e51f88d09a13) (w 0x33de2908cf71211 0x16ec2f4858515c1 0x6dc0d78b17154a 0x137c2748c4909ce))) (q (q (w 0x147c448888b0aba 0x343628a81690a4a 0x2832672c33f19c9 0xf842dc4a0d864a) (w 0x17a40cf8ae10b0e 0x15743fe8aa504e2 0x16ec1af8cf49a1f 0x343c50085870b72)) (q (w 0x137c5fb84e7064a 0x14a428f88831116 0x33d62ae85150ffa 0x338c67885d51125) (w 0x17ac23d860699c7 0x161c2c2819f0e8e 0x2b92678c9bd103e 0x67a687c5830b0a)))))) (q (q (q (q (q (w 0xb840cf4d118aca 0x15940d885ba9a27 0x345e10589629a2b 0x16b62d685871779) (w 0x18245de85c51645 0x32403387469647 0x2ccc68cc0f901fa 0x34760e885ba9a37)) (q (w 0x8a40cf4a5794ae 0xabc2c58bc48453 0x77468e4d1f9422 0x162467686209a3b) (w 0x15942b18bc5138a 0x179c40f89930c0e 0x6bc2e14ced8c52 0x2e5c62484e906c6))) (q (q (w 0x2e5c5b2853d09be 0x28421b1c53d09be 0x15742f3899316c6 0x267e2ee899e96c7) (w 0x6be62481af09d1 0x2d962f4847b0c11 0x311a577c14b15dd 0xcd45d64c4785c2)) (q (w 0x15bc0a585109a43 0x282430a833113c2 0xda691c9331286 0x171427384e9162e) (w 0x14f42ae8639154a 0x349611a89dc806f 0xf2418d8a530e79 0x15bc2e184ef17ce)))) (q (q (q (w 0xac468a81b1036e 0x28ac05c87d316c6 0x218c4c082b504d2 0x54422088571a42) (w 0x1da42908d251092 0xdc2ee87f510b2 0x157429e88a306c6 0xd3467182ef081e)) (q (w 0x33bc5288639133e 0x6de2978b92806f 0x29fa1b1c3e3011d 0x297a39ec60b0aaa) (w 0x7144d745978b2e 0x17ac64b48a3874a 0x28ae63a8af69303 0x18242b482dd0451))) (q (q (w 0x159c24486028453 0x12f42628d0894a3 0x180c2e28c4894a7 0x5ce387817294ff) (w 0x1b1e61686c716f5 0x16aa387c6831859 0x181c2aa845b1436 0x182a50dc5e7169e)) (q (w 0x260650886071302 0x30822cbccdf0b2d 0x57465c4b638aaa 0x2e4e1978c1e96f7) (w 0x152c44f821d1205 0xebc2bb8a90843b 0x7bc62843cd879a 0x284408e87ae9523))))) (q (q (q (q (w 0x189c3fa8a1b09aa 0x1ebc08e82fc9437 0x124c2d08c4b056a 0x262c3a887d31436) (w 0x1d843af86e10d9a 0x15bc2c887d913ba 0x189c0fd87f51746 0x1d6c5b1894e9437)) (q (w 0x10744b8871508b6 0xd343b483d70a4e 0x1cd45f3494f90b2 0xb9c3ec88490eae) (w 0x2fac2d087d30ade 0x1da44a78493093a 0x149c1a685f110b2 0x286a4a7c3d710c6))) (q (q (w 0x253c67183d70a4e 0x215a4a7c86319c6 0x21744a789718882 0xdc4cf85dd1052) (w 0x292c16089dc929f 0x338c0fd8ba30ade 0x149c2658ce10936 0x1aa43fc49dd90ba)) (q (w 0x292e24089809437 0x236a4b8c9dd12e1 0x25c44a749dd8d56 0xdc4cf85dd1052) (w 0xb9c62c8a68929f 0xfb403183a292e3 0xe8e2b383250912 0xbfa1f6c94f19dd)))) (q (q (q (w 0x312e08f899f931e 0x18243d1827507ba 0x324459985670746 0x31662f38493098a) (w 0x13b264bc1170fd1 0x19c0dc8065065e 0x1ec0f1833a80cf 0xd456c41b980fe)) (q (w 0x14de29b8ce483c7 0x216a3c9c62b0f25 0x4b464a485b8a4a 0x2aee28b8aba95b3) (w 0x154261dc51f1875 0x2c05e45518016 0x2b600580ac817b 0xc824a8c5f112a1))) (q (q (w 0x290c43343218622 0x2abe2938aae90cf 0x28aa64ac6291a3d 0x5c5e14a2b832a) (w 0x2f0e2c78cd6802f 0x6e2650c0bb1941 0x33d468641b983b6 0x25e619b897883b7)) (q (w 0x298a62dc4b718b5 0xc3c4d34a63960a 0x11be44f846e861f 0x5a01ec03d0641) (w 0xc444bc401786f2 0x8a650882288643 0x31ba187c89f061d 0x331c5004979825a))))))) (q (q (q (q (q (q (w 0x253e12c894e934f 0x2dca637c2e11689 0xafc2834cb9896e 0x138e271860a8a0f) (w 0x3012547c555151d 0x253a602c3d3009e 0x17ac6884cd784be 0x2844670c6070c16)) (q (w 0x33d61cc860299cb 0x90a677ccd719dd 0x12b46464d0d8b92 0x34465dc8ce4991b) (w 0x324462c83a31925 0x324e1238cee98b3 0x320268accd710f2 0x15f2640c2dd156e))) (q (q (w 0xe8c3a346eb8dd6 0x24242a185370f46 0x1e140a581510dc2 0xab45b2899713fa) (w 0x33bc12a88430582 0x249c24d855d1a2a 0x193a68fcce319ae 0x126c68f87c71656)) (q (w 0x345466b892719c6 0x1d1a595c34d12ba 0x144457583a31786 0x193c29983310f8e) (w 0x1c4c4c58909083a 0x1dfc3c1814b02a2 0x33043d1899713fa 0xb0447e864b0936)))) (q (q (q (w 0x2cac48f894b0fd2 0x8d467782551086 0x34544938ce305de 0x16b2595c43f19ae) (w 0x2fdc5e18cf11666 0x14bc26f82ad0a22 0x193c19889090f8e 0x1c4c4c5841d125a)) (q (w 0x27f43bf87830296 0x207c4a587e9132e 0xb0411a8cef05de 0x338c59588cd1a2a) (w 0x335c49388fd0936 0x143c27182328b5b 0x26c43e385c9055a 0x66c327833108b6))) (q (q (w 0x137c389898b083a 0x265c0a5877f0f06 0x192c24d8cef13fa 0x247c30b890905de) (w 0x345416088fd0b5a 0x249c59588cd19c6 0x161c50044e399ae 0xcbc1f78b170b72)) (q (w 0x137c0db84e7028e 0xfbe2ae863f0a5e 0x8e42d6cb4909f9 0x242419a852102a2) (w 0x9541f788430c2f 0x33bc40f840f123e 0x249c6718d150582 0x138c66b8b2b119a))))) (q (q (q (q (w 0x5ec13283a89363 0x303c1a786cf0cb2 0x22d218fc411063e 0x31402d834f91f2) (w 0x1e8c3e380f901fa 0x104c557845b01c6 0x107413a8331063e 0x1c4c4fa82fd05f2)) (q (w 0x53437086ab1306 0x1e143be877f0296 0x53c4cb89fd016a 0xb0445989131292) (w 0xf3468a894b0fd2 0x26c42938ce303f6 0x335c4938b2b119a 0xbe4071846e829f))) (q (q (w 0x1b5c18fc41305fa 0x1b2449b89830eb6 0x30141ac43a98d8a 0xc7a1acc52706aa) (w 0x1bdc37089830ebe 0x303c1ac86f90de2 0x149c05a80bb0836 0x994060431f83f6)) (q (w 0x1acc04e868501b2 0xc7460782fd05f2 0x1b2c49b83a90dae 0x128c18f823b19a6) (w 0x149c0fd83cd029e 0xb0445989130be2 0x26c44a584e30996 0x2cac4668d1519c6)))) (q (q (q (w 0x210a04eccd7124e 0x27666b809d1322 0x207c6768c551789 0x30fa0a7cb250c52) (w 0x9961f58b251922 0x53c43c893f19c5 0xc7e66b8cef013a 0x179c40f853f04c9)) (q (w 0x247c18f87e90c52 0x335c4668cef013a 0x269c484426592ba 0xea640f852119ee) (w 0x179c6638c6f0fe5 0x116c06644118c52 0x544331892c88df 0xea42088909066a))) (q (q (w 0x21e4314881f081e 0x335c677809d029e 0x23f41f789088753 0x1fa405c831f126a) (w 0x21e440f840f0752 0x335c677809d029e 0x31143f4431f869a 0x242419a81510a0e)) (q (w 0x99418f849300b2 0x18a42f38ce3103e 0x27448f814f10f2 0x33bc4bb8cd719de) (w 0x13142c78ac484cb 0xea603f8500863f 0x3242b4874710ce 0x3f407c86090742)))))) (q (q (q (q (q (w 0x119c3e382ad18b2 0x138e2f3881f08b6 0xb8411280d104e5 0x2f84500819f0cc7) (w 0x2fdc5068c910e8e 0x146c48484df152e 0x1ace2f3881f0a2a 0x104c11b803d02f1)) (q (w 0x1b84355898305fa 0x262426987330e52 0x31641c087c7023a 0x138c05a81fb1922) (w 0x2e43f486b319c6 0x335c677809d04ca 0x67c3318746807b 0x2a5c5fb8a0d1402))) (q (q (w 0x207c29984df17c2 0x9c00146638bce 0x5e40ba82b7050e 0x1aac17e82ff02a6) (w 0x134c39986e10d9a 0xa42367c151023a 0x54c0ba82b7034e 0x1b3435582fd05fe)) (q (w 0x54426987330dc2 0xf8c078810a82a7 0x1402078cb3300ee 0x2ae42b4821f03aa) (w 0x47c3d180f10c12 0x1b3c3e382ad02a6 0x1acc01e86631212 0x22cc48985f109c6)))) (q (q (q (w 0x179c677822d05de 0x2d442181fb0b3a 0x34544ae80b90fd2 0x99466b809d119a) (w 0x3074187403d99c6 0x1aac4c187570826 0x1cfc39b87350d9a 0x198c484815109fa)) (q (w 0x126424a84e30d66 0x257401e84930836 0x345405c80bb0fd2 0x233404e8cef1166) (w 0x338c66b884303f6 0x198c484403d84ca 0x1f1c3328c5902a2 0x33bc27189cf023a))) (q (q (w 0x335c6718265013a 0x3c450787e881e3 0x335c20f87190dc2 0x3c6671826503f6) (w 0x1fda0a9c51b02e9 0x19bc50f8055023e 0x5e40ba830f004e 0x1a9c3ad898b0826)) (q (w 0x1b1436486cb1306 0x24240a8823d02aa 0x1fa435984e30cc6 0x124c24e8499092a) (w 0x274677891301e2 0x335c42181fb119a 0x345401e826519c6 0x1565b387e8807b))))) (q (q (q (q (w 0x33ba01ec03d12b9 0x160201ec03d04aa 0xaf419980f1833a 0x2f6c61081ab056e) (w 0xbfc17e892d083a 0x1cb437089330eb6 0x149c26a87330e4e 0x11120aac3d703f6)) (q (w 0xd3420784190996 0x69c62d88fc834f 0x324c43c80b90fd2 0x2746778cd7103e) (w 0x69c01e41ab807a 0x32e402a41d599ae 0x207c20f87190d9a 0x18ac68a81ab19c6))) (q (q (w 0x33bc04e81d511fa 0x207c65c405599ae 0x544283430f8c56 0x1d1c6568909066a) (w 0x9d44cd847308fe 0xafc0898b5705ee 0x154249830f0fd2 0x23f431589a50f8e)) (q (w 0x7ec0d58d1503aa 0x33bc6718cd71086 0xf4132809d0bce 0x324086403d9322) (w 0x2924355813680ab 0xbf204ec6990e66 0x79c0b940df81be 0xcf42de814b1412)))) (q (q (q (w 0x1b8c1d28bc30a6e 0x14ac50687410e8e 0x15742ce84f109be 0x4de59f853f069a) (w 0x2eb427989fb0c29 0x2ec09b890902a2 0x1fa424d82c11292 0x338c17788791296)) (q (w 0x27f209bc55d16ca 0x28343a385370296 0x338c160849b09be 0x5ce2ae8b650a7e) (w 0x24240a889a102ed 0xb4012813702e6 0xf406b82ad015a 0xb044a480bb045a))) (q (q (w 0x338c12388790936 0x9e459080de805b 0x19643998a270dc2 0x2ac327811d08ce) (w 0xe7407e41378936 0x137c273832f0912 0x233469089090a5e 0xab4207855d005a)) (q (w 0x4dc05680230f8e 0x8b448988b30136 0xb044a4803d0176 0x338c123849b10f2) (w 0x4240248cb2805b 0x87c0e981d113ce 0xf8c047809500c2 0x5ce1d1874700ee)))))))))) (q (q (q (q (w 0x149c1ae86a911b5 0x1e8c0b988cd07ae 0x192c0fd8cc115d6 0xbc012802d123e) (w 0x4dc3e380ad0046 0x252c04d80bb0fd2 0x91c43c82c11292 0x338c17783ed045a)) (q (w 0x210c47e89270936 0x10644a789131166 0x286c0bd402d807a 0x219c6488c5c805f) (w 0x29f465e40ad903e 0x32aa09bc11f07ba 0x37a0b9c4c505d2 0x1ccc14386e1186e))) (q (q (w 0x196460684d30442 0x2f5a0d5c11d0caa 0x188a0eac7f303b2 0x16ec24681d3089e) (w 0x24f42ae853f07d6 0x2a94500858b103a 0x1fa2132c6290bce 0x233419a850709ea)) (q (w 0x754484815104ca 0x53c55288791402 0x338c2f3840f0c52 0x3164331414f903e) (w 0x247c2078419088a 0x338c4a78843029e 0x1cca17bc02d07da 0x273c2698bed13ba)))) (q (q (q (w 0x236c45586a28747 0xfae0a88bed0836 0x25403081d7043d 0xf241ee87a3011e) (w 0x146c2b78bcf16fe 0x104e48f88431212 0x189411e82b51359 0xbbc1d183eb0826)) (q (w 0x7ec06b88b3045a 0x210c484851b02a2 0x1dc1b143a3923e 0x2ada1b1cd1b00c2) (w 0xd8c43383eb85d2 0x31641d1811f0f46 0x1fa4156881f0bce 0xfb41238879127e))) (q (q (w 0x138c671891f007a 0x1fa417b81a7119a 0x247c1238879127e 0xb41f68843029e) (w 0x32420d3c94f19c6 0x137c3318533141a 0x189415a80de85ef 0x124c399856f0dc2)) (q (w 0xf5c0aa84d716fe 0xf417b88cd0a4e 0x1fa448985e70c1a 0x338c08e81fb127e) (w 0x15588ce 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,421967749017640905964235219188644524998660),(2,1491011),(3,1153061708312076351),(4,1153061705090981983),(5,67),(6,1769950938648330244),(10,119860593524869),(11,999912927401312391),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(22,76776124606928933188460629),(23,2292169806059954773563903186337800),(27,76473450232009123261243477),(30,1139476682261569556),(33,792725353370058887),(42,999919526551478429),(44,9445881521099398504670),(51,71334962240457521801437325),(55,11806208975238309609501),(64,9445881516150522241214),(65,77078356138407532741238946),(66,13577871053491303743536),(72,13577312602189103489072),(73,8892267488468435869836),(78,36906852577957751119458449174029951698099731955716),(79,633902378027517763353822347440),(80,116010960257179),(81,968373436358566035),(86,42540468493656437207782447438632296568),(88,7464553207369674258477302384558128),(91,1540282755445940231),(94,1992383480595044417540),(101,9224371956933029240979),(102,140204713058524),(106,8117549264022925361292),(110,792301272474824569175759085589),(111,11806208975237974040597),(117,1153061709319905468),(120,311994441502579288907440308268),(125,8117414171977157157004),(130,9445881516149314142367),(146,9408911456363406213310),(147,959366237103825043),(154,1315075283132653572),(155,4169401060404111065105),(157,1139538264241578153),(164,810742502202318980),(167,42374274429365022852563068989723025449),(169,89464680079540369936924708),(170,23295503726827372498061154517389260968579219922973),(171,10847144907794660253702),(172,10847144912193109417990),(177,819750800968704134),(178,1035927981531660455),(179,1035923583082487942),(185,1148555357825917087),(191,38387859353261304466300969),(192,1697914241036107814),(193,4464580475937247166496),(197,61151627840759837748313717404443615249),(198,1806001728584532012),(202,1148557008301383839),(205,106390158108042179981795401),(206,1652879341253935148),(207,102266259734690),(210,61147003104704681136571173945312116802),(211,626465365923113978217854853205),(213,79327478240851791800793904115776160385115810353430532),(214,126941195826498353548787724),(215,8707908162161353302184),(218,77380587498732848208527522),(219,132506990731428),(220,69823804974946434722029711),(221,8892402627796626940069),(223,130306893258909),(228,1720444882952527919),(229,13503521126143398363185),(234,1148557009375518895),(237,633901773564400727227611217961),(239,8191345249716175872154),(241,108313439338637),(250,9335178530960543547549),(256,140204712665261),(263,5192923329040604166977722955145372),(264,869296994543485073),(265,1085473625552068770),(270,69517404073944176476626992),(272,29319919527907518755242016),(276,626473225859519980254772060317),(287,11437553330685045162015),(288,4685981958111478079561),(290,1144020420371922998),(292,1148557008301703358),(299,12986944727637813633041),(306,631425893485974131900111298722),(307,1878035133500973082),(309,77380144848956864553558185),(311,1950163646374346784),(312,1153060609002537147),(317,11806479192865621934111),(327,307041168638452088749129302044),(328,307041168527758110209454997532),(329,111225344837124888237309997),(330,869298643609600157),(335,1085481870748164238),(337,1148557008301441183),(345,9298023808193998979227),(348,5172638446277990141194655717916862),(356,1720444882952609823),(357,1396185707164590121),(361,1148524020670759074),(364,8301967175610688299143),(366,860288145685758111),(370,633902378470293655521213210786),(373,1697913688528707625),(390,77380144857966262831538351),(391,77078356169950321714651256),(393,887298196832829572),(394,1035945575462789254),(395,950348591616016516),(396,124804368744580),(399,77077544328550300773507217),(400,2150158273491089243907087965470759),(401,1459212463857246212),(407,954875284611965060),(412,12987016787982039621649),(413,589329282504815960586917822598),(414,12027736546106405347334),(419,963883583378350214),(420,1035941177416278150),(421,1144046262788145326),(423,614078107438654725580517310584),(428,3657476037802967013552518815928230494878187526),(432,871608923411475771952847912968),(436,1139548159443837116),(438,15053020595190753755202),(440,923326993851793540),(442,1860056471401144375),(443,932334193106534532),(445,4464580475937247068192),(446,986377388634980484),(447,119860593524899),(450,1639378441399312428),(455,126034501605920164077404172),(463,633902378470284644474674446456),(468,1148539964663128223),(469,2251609936497483573855380341899308),(471,15237582624165011775561),(473,14130714927699797540944),(486,38387564205347329960124464),(495,122407871671488170749919248),(501,1148539962515513489),(502,9334863241596990316629),(503,626470506182443389038359912610),(512,1080987069898621072),(513,1148557009912176828),(516,1139531116677685405),(517,37480722203628425615786028),(520,77078356138428422857965727),(530,9408961004756541432034),(533,4685981958109129007145),(550,1891563526716874778),(554,1540282755446333513),(555,1139531664151781530),(556,75566055071195379098968221),(567,140204713058397),(583,1135030266232471708),(584,3088737),(587,122408425186410819356295234),(594,1540300897388191817),(626,9445872497405589946549),(634,1148557009375060127),(636,1035941177416278159),(637,13909340484717529980969),(642,1720444882482896927),(644,99136086640974748803473425),(667,1085494517682479270),(669,14094852773211955454031),(673,11806353092076256960529),(674,17613609726801645310645872814238875652),(678,1139514621720789020),(679,6004321182859828938078344638955526),(680,2656412220204165152772),(681,76472749255711228795715614),(684,1639378441600868396),(685,1639378441399271468),(688,1085495068713197741),(693,8744680027829260558468),(694,9298240004618699767972),(702,13503521126143398363182),(703,13503584177088541343790),(704,13503584176538181550126),(715,77380661434356521609183406),(716,105015844151461),(717,1144045712428351662),(719,14093884491596496093265),(720,1148557009912316094),(726,1400676665629655078),(741,124809335447748),(753,11806425149670295044137),(754,1139543211976859805),(761,119688342123810798424244268),(779,614087777147786888521720455209),(792,77380587593326032837394460),(793,990912327162519709),(798,4848070369274782622717381442863238),(802,89464347848995859083894792),(803,11806488200064943972400),(808,1751936540138848260),(809,1878015339741216787),(810,1787965337157812228),(811,1148539963320819869),(812,1823994134176776196),(813,1842008532686258180),(814,115460868882579),(815,1878051627853185044),(816,188574767759422),(819,11843318661460032880688),(820,227061969379366),(821,1540287703248461831),(824,72846488539946319787458735),(825,1153061706366836926),(826,3481873),(827,3514641),(828,3547409),(829,1751958533056086060),(830,1769972931565568044),(832,2398355985748178763798),(833,2629943),(835,3318043),(836,3416349),(837,3547421),(838,3547423),(841,3350817),(842,1747425245675167748),(843,3252517),(845,262474118076930293647676858374),(846,14647174186978827886598),(848,3350823),(850,3449129),(851,3481897),(853,3547433),(854,14352044320389790793794),(855,14499618272979467206722),(856,1783483730447679532),(858,1819512527466643500),(859,1842030525603495980),(860,14942340130748496445506),(861,14093884482798926438455),(863,3416373),(864,3547445),(865,4685909894469454970912),(867,38387564200847577482453033),(870,3547447),(872,109963310071862),(873,3350847),(874,756685010740740136),(880,3547457),(883,3252549),(884,3219821),(885,12064675088394053337134),(886,3318087),(889,999917328870793351),(890,3481929),(891,3514697),(893,9298163434072474353694),(894,3318111),(895,14610298737421724516418),(896,900800198816596040),(897,954843394345042004),(898,864771401797632064),(899,1134987379439861884),(900,1143994578694602878),(901,1080944183911415920),(902,1139548159443697837),(903,1445712109395959849),(905,3449175),(907,100067437764742),(909,963850593599782998),(910,819735405523927094),(911,855786744209186958),(912,2555858464788871334371309776289822),(913,1008886589873487968),(914,810728206269186100),(919,29319845686888028388589600),(920,4169450589554852831249),(922,3383655),(924,4685981958661636341798),(925,3481959),(926,42540427859497473290610255070610833456),(931,1117012568181407864),(932,4685909895569302077472),(936,1396163717603188767),(941,3481969),(942,9445872513899875238061),(945,123157449801782),(947,3449209),(948,8486403092793753395252),(952,77380661380311127124476073),(953,8855473082259450224692),(955,7379517371482253041727),(956,227054990180374),(957,115461677079162465094197310),(963,8154420226473410658320),(967,10957834394281592782856),(969,1148557009375469775),(975,1860056472676524126),(986,1148518522240155807),(987,105015105691788),(993,105565263495222),(998,13577880060690827116624),(1004,111225344864159681416273961),(1010,176480139853886),(1015,9445872508950931800237),(1017,1148557009375518910),(1019,12987016787981436035104),(1020,99136086640987943144554504),(1021,1148557009979580604),(1023,12986944728738600329247),(1024,105557411676212),(1025,1153061709319749822),(1026,138003474981060),(1028,4685909891719199383574),(1030,12986944727638283100177),(1033,936844941103194257),(1035,1720444883154198590),(1036,11806488200064943783967),(1038,1148557009375109277),(1040,20605184100368234344513846969725632540),(1042,1585381974309847072),(1048,123314603042287727034376258),(1055,6004316231097827095129925926305796),(1062,981901280825409620),(1063,1139540462862303411),(1069,13577348635934729969705),(1075,77075699505508196780597405),(1076,500954135271504611083693451522241779335200),(1082,12986944727638283395101),(1088,631422264494694302494345109649),(1095,139650124464182),(1100,1144046262788145329),(1101,11806425149670160670752),(1103,1657386792460812336),(1104,887308094182588581),(1105,512560070679870683213390626860),(1107,4685909893919564873760),(1108,11806353092076257116189),(1110,1720444884026400823),(1112,12987079838376621506589),(1114,1116972980930379896),(1116,402943173672859393384863905456401867415558),(1118,72543888064555955904127017),(1124,131953542955062),(1133,10920940892388331790341),(1141,138550612820022),(1148,891803996355960967),(1154,11363487112520941248532),(1160,1720444882952609847),(1162,421971238626495623837783361260723659489286),(1164,1720444882952626235),(1166,140203907670214),(1173,2398346975798534316054),(1174,1540287703718486089),(1175,5132068674705623946038599567777845),(1176,108313439240333),(1177,3383639),(1178,31133308234815862091358230),(1179,3383607),(1180,14610330271413866733609),(1181,1639378441399410732),(1182,1153060609606951132),(1184,1153061709319864540),(1185,3383679),(1186,846764151657357452),(1187,38387453493361538668937248),(1188,572008835561537558),(1189,69824827285535),(1190,8053588008),(1191,9335173989971278880853),(1192,9334935305787561263156),(1193,1067469668241768532),(1194,4295393320),(1195,869299742987010207),(1196,8053751880),(1197,8117432152838212812864),(1198,8053850184),(1199,98961684234292),(1200,1148557007965921468),(1201,936845491261661329),(1202,77379369779402714337116200),(1203,77380661285711338512711744),(1204,4685968444011913281567),(1205,936835043887792261),(1206,1148557009375428796),(1207,1148557007965921461),(1208,77078245453459833969107103),(1209,4685968444013859799072),(1210,1085480221950582929),(1212,76472933903327293913424029),(1213,6443139144),(1214,9445881521098123124895),(1215,1157494381789249600),(1216,9445872497402972487837),(1218,1153060607123431581),(1219,105558754000960),(1220,3579091739247999762464),(1221,3514721),(1222,2892097),(1223,1445708813008764960),(1225,1153061709319864508),(1226,100061195862070),(1227,1720444882952658999),(1228,38387453479834795660148768),(1229,1148557008301686972),(1230,176475777458214),(1231,29319919473864323226796064),(1233,77078171589914098054824056),(1234,9445872513899069612189),(1236,1153060609002799292),(1237,1153060608666992819),(1239,262470492037476332793191841836),(1241,344407297512230815017006220990160308666400),(1242,29319919473864323361013792),(1243,3624304680),(1244,99517077045288),(1245,1144046262788087982),(1246,9445872508949925167261),(1247,13489864790),(1248,8053768264),(1249,9445881522746786488477),(1250,1148522920622260386),(1251,120960574849203),(1252,21542936680),(1253,108861181714471),(1254,227055460081686),(1256,4685909891720205828118),(1257,1148548761762881695),(1258,6973441252752705765408),(1259,127558516768877),(1260,127558517137613),(1261,136903425425460),(1263,136903425425462),(1264,1396185707835744294),(1265,257511175503540295367743766536),(1266,9371954918370892693659),(1267,76775054650753708889202830),(1268,1044959372659728548),(1269,1441256888481579040),(1270,3137879),(1271,14905541226988472623148),(1272,11806488217657465503775),(1273,207264250781766),(1274,3449161),(1275,257520848090832965900962103304),(1276,1153061709319880926),(1278,572008833883758630),(1279,1720444884228038750),(1280,1139514621721690274),(1281,11806208974137992675345),(1282,31435539689723368883929156),(1283,227052842434582),(1284,1540300898059345990),(1285,1153060607593251003),(1287,11806353092075787255839),(1288,1139514621251829917),(1289,1148557009174118590),(1290,67707963033333395198836788),(1291,194072325898302),(1292,76774980764688875326267534),(1294,3514711),(1296,210019539738718),(1297,572008834085085222),(1298,1589806406750928928),(1299,29319919527907518889558048),(1300,8117378109642684366900),(1301,77380661434336727245512800),(1302,1148555905367113890),(1303,257515709381291302889053274120),(1304,116560313163828),(1305,12987016787982039646225),(1306,1585381974309830688),(1307,1139543212446990500),(1308,207262103035942),(1309,71939646596761015184359593),(1310,99136086609449551411879944),(1311,77380587593315588282744994),(1312,1148555359906676799),(1313,851279847053607069),(1314,279807698323500492044639010848),(1315,21103786612797236257140692157595197488),(1316,279807093712985204193264795680),(1317,9445872500151751557277),(1318,9408830389920510238877),(1319,16710811732),(1320,1153060609606656157),(1321,9408843892472384053320),(1322,990895282651799685),(1323,633898146676459638312786477231),(1324,138550545711189),(1325,391851654179504150),(1326,1148548761561579679),(1327,1153061709319880894),(1328,1396220891536605206),(1329,945824577541333385854440710188),(1330,138551350526005),(1331,1044959372659425413),(1332,9408965508355497320607),(1333,138550679355445),(1334,990895282786115731),(1335,29319919505397767626555414),(1336,9371909852130196578344),(1337,1126024165952250003),(1338,945853788954271891),(1339,959367336615452819),(1340,1071983720074371111),(1341,594278926303840326246733062286),(1342,1445708812874547232),(1343,633901773380113484906470146216),(1344,279803768798001336046537932822),(1345,38387564223371075324862505),(1346,72543814246074258574942350),(1347,999903581552386183),(1348,990895283725639825),(1349,631419243840446821342454792354),(1350,9408979011457663238240),(1351,71633024271780577488011302),(1352,122105677222655503727239217),(1353,1040455769877504071),(1354,8892371075658985758865),(1355,9408884439714182586569),(1356,1035937876733272169),(1357,572004985794387999),(1358,66497856838297223435640989),(1359,1148557009174143198),(1360,138552693194873),(1361,16913170553),(1362,1153060609606951100),(1363,9408965499558397722783),(1364,1157564208629153856),(1365,8855473099851636269140),(1366,8855401035659521876039),(1368,99135754491495030840434705),(1369,31133049917342388060471318),(1370,8855256897381701705751),(1371,999903582626242705),(1373,111225861422538290866479152),(1374,1148555356684542047),(1375,1080943079768596521),(1376,990895283188768901),(1377,8855301943827497287845),(1379,1139516821281816738),(1380,130857454854342),(1381,15089914069593136472110),(1382,77380661380303427791585442),(1383,71335183664430754255143077),(1384,1080973869852729385),(1385,138004548583588),(1386,9445881505701604638879),(1387,9445881522747390566559),(1388,139099563647088),(1389,13208337187766832390185),(1390,1396172513025007638),(1391,9150589481488032718968),(1392,981897982156210240),(1393,1396146123806261255),(1394,1144034165945630846),(1395,1148557009039663292),(1396,636378258548810373966470758430),(1397,1153060607526084765),(1398,1657386792460812368),(1399,1044962114592628775),(1400,227057674731582),(1401,1153027620096835647),(1402,1148557009375576286),(1403,9445881522747390484639),(1404,7379562373944026071057),(1405,1148557009375445182),(1406,980480551227314684194674253890),(1407,9482446177196128600118),(1408,1157493281471881280),(1409,9445872497403912167588),(1410,210015244607582),(1411,1720444882952659003),(1412,1157494381789184064),(1413,14094897809208430420000),(1414,108312969494662),(1415,1148545463832142025),(1416,1062977070576607433),(1417,4464580475937112850464),(1418,1720444883154100286),(1420,77078356138423475190014114),(1421,995408228597727365),(1422,8892262985418564313228),(1423,15053047628335000698926),(1424,14905446628855839596585),(1425,344405803104585886079212463322358718152861),(1426,1148557009375109293),(1427,981902380337037398),(1428,2109531547609381942350203314241544),(1430,572010483352567839),(1431,519972560299795235629690440237428496515116),(1432,1589840494832894014),(1433,9335169515514481582200),(1434,1139540462862303419),(1435,1860056469454905366),(1436,1932097572630560800),(1437,8781690634858913194150),(1438,9445818439365111021713),(1440,1085481320321261708),(1441,9445818463007429746864),(1442,633901773896662832675353378978),(1443,995412079304810661),(1444,2941239),(1445,8228216247351033626654),(1446,633902378470167539329960165406),(1447,1148557009912430780),(1448,8855446076609772716231),(1449,12987070831177568362525),(1450,1080983771162443888),(1452,70126220951332925597876358),(1453,202868419051582),(1454,990904630581108881),(1455,9445881522748665798861),(1456,9445881521099196719263),(1457,111229919670200760267186217),(1458,1139540462795194525),(1460,12101960372664677203976),(1461,1612345848116158543),(1462,12102005474083973177412),(1463,12986944728737324990481),(1464,1697910392141512736),(1465,77380661434346622715969695),(1466,1153060607593250989),(1467,9408979015304142626978),(1468,1860043277261791305),(1469,1040432131183337631),(1470,1661881594988331040),(1471,279807698175895011507852148768),(1472,1540282755446136863),(1473,1396149423549374502),(1474,936845491127427217),(1475,13614192579538177277990),(1476,98967321780264),(1477,1148539963320819823),(1478,8855193826645483528232),(1479,12986944724889504325663),(1480,12986944728738600329245),(1481,5132024102214232180264296217116804),(1482,1062977070912151753),(1483,136905037242564),(1484,55012323650662952535687302),(1485,9445818464107209556049),(1486,12618036868861838041110),(1487,1148557007496159389),(1488,13577880095875534782568),(1489,136905171460193),(1490,15200585535083281694728),(1491,4612122917624860639254),(1492,9445872508950931742893),(1493,36573843258872980180303901),(1495,3800421130838347161622),(1496,1396163716931960851),(1497,36573843402994765661601821),(1498,1540278906014588947),(1499,711647912471830561),(1500,9445881516150320652447),(1501,1153061707238989983),(1502,76473265944715673285705885),(1503,206716307120201),(1504,117110136324243),(1505,8818584112559428124831),(1506,77380661434355418943291554),(1507,1720444884026613847),(1508,77380587633858430155210914),(1509,13503584176538181550119),(1510,9445818463007428714545),(1511,131957436235919),(1512,12027736547755672788998),(1513,1540300898059345942),(1514,170980367065110),(1515,140203907670182),(1516,1860056470931382303),(1517,111225344864159682557190192),(1518,1144031963700273247),(1519,99135754523020228232028167),(1520,9408965504507206557855),(1521,1540300897387995167),(1522,11806208975238779363357),(1523,108202919607636518030991401),(1524,1720444884026662999),(1525,1148557009912447198),(1526,215421516141055859897210675204),(1527,9445872508950931865769),(1528,4058752127205888016406),(1529,1585320401457225760),(1530,14295171158),(1531,1139538264241643693),(1532,136905304703060),(1533,12876304794493026664514),(1534,9298059812248247607377),(1535,14093884489946423287870),(1536,1008926177124515936),(1537,9408843892471847182400),(1539,1000352269719158943043713048608),(1540,24764162152),(1541,1153060608667254963),(1542,119687567288493311217205314),(1543,262470492295739760873408970758),(1544,106390084249006641368277023),(1545,589329282504743889796995547270),(1546,9408979015306290380975),(1547,132506990731460),(1548,1071983720075411495),(1549,1396163717401862163),(1550,556753465871342752221904209435695251767302),(1551,76473118397796776538341508),(1552,111225344855152482161532969),(1553,1071984270166999175),(1554,4685896368825487982624),(1555,544992733677674534),(1556,1992383480595245744132),(1557,61151911480016112704235382378603331625),(1558,1396172513494884393),(1559,123151745204276),(1560,981897982156111924),(1561,99516271738908),(1562,732891937652792580756763607063),(1563,14905446628856175190060),(1564,1135026966690889852),(1565,89464975227449398050234376),(1566,981897982156013608),(1568,99135754595085519656919108),(1569,631425893485965129097560735903),(1571,1148522919883980959),(1572,8707908162161353261224),(1573,29319919473864323226796049),(1574,1540282755446136851),(1575,882795697455374469),(1576,14905446628856040955950),(1577,13909417045358889328681),(1579,1540278906215915527),(1582,9445881514501053210783),(1583,631425893375307183753488752797),(1584,1153061707239112815),(1585,633902378470167537688545345695),(1586,792729752356135052),(1587,76472675441733133778788497),(1588,5192928284427686368317447809024158),(1589,92362601037864),(1590,5213210694031190230582930982518929),(1591,42540468506039465743199196474737180831),(1592,981897982155915292),(1593,999920074226901139),(1594,9408848406517640323168),(1595,906265805156997957200971833399),(1596,9371648620262064889941),(1597,111225344837137533896097839),(1598,76472675441738631538270365),(1599,9335137992517053178015),(1600,67102135271651103913255057),(1601,111225861386506744799698991),(1602,111225344837124887364870181),(1603,633898145016036473604085661855),(1604,103371643980143588660666420),(1605,3579082729298489434143),(1606,9150598493085333971064),(1607,77380144848943670346776751),(1608,9408956492908697215096),(1610,77078356138405333248000157),(1611,9150296695278269898785),(1612,999896435800662158),(1613,1661864000788758560),(1614,115460976102903057294024766),(1615,138550679609398),(1616,463918594536169479),(1617,138553498271829),(1618,9334903780586948034588),(1619,74962182511230070920511590),(1620,11806425149670294937632),(1622,9408979015306290381007),(1623,1139543212379513001),(1624,77078245453459833969164447),(1626,77077802650506481966006431),(1627,12986944727638753157151),(1629,990912325216346252),(1631,936862533759000721),(1632,4169401061503622692881),(1633,9335169517714511872120),(1634,12102005421855090458692),(1635,9445881522747994398879),(1636,11363464594521126412293),(1637,307041168638452088749129244700),(1638,136904633532470),(1639,77380587633858429014261917),(1640,56630687752199),(1642,963883583378350223),(1644,99135754568056224505733137),(1645,1148557006153965730),(1646,99136086609449551411879953),(1647,1153061709319626942),(1648,77380587593326033307549858),(1649,696384),(1650,77380587593326032367927453),(1651,633902378470253129172015087778),(1652,76473265998787457525981352),(1653,6862963503626974257287),(1655,1139509669825011797),(1657,9150287688079015387221),(1658,9445872513899808006341),(1660,9445818463007429492847),(1661,77380587593311189900599458),(1662,1139500324043431977),(1663,8855337967673156640840),(1664,9372026945722454581353),(1665,8855247895680609230900),(1666,8855473075661977755750),(1667,1153061709319610556),(1668,981897982156275784),(1669,5192925808548234892277061436555336),(1670,138001461469350),(1671,8892407130847169839230),(1672,5192928284428313593659592614863005),(1673,9408699760789754757279),(1675,1085481871150932113),(1676,614084758006532751171282772088),(1678,9445818463007429484711),(1680,314467903397401870129397424169),(1681,562197982444318001863881122544606683578423)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601304,get4 s2601304 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601304 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19643fb83d50139 0x29c05581fb0356 0x146c6688467023a 0x1f1c0aa890902a2) (w 0x247c1238879034e 0x244c4598843029e 0x338c1f6822d129e 0x23f2016c02d007a)) (q (w 0x8fa016c02d129e 0x27625380b917aa 0x2aca055cc0f06b1 0xb04363414f82a2) (w 0x69e2bc899882ab 0x40a0d5cc991431 0x323426e40dd81ba 0x12dc63189928207))) (q (q (w 0x5442d689e0847f 0x8fc493824710f2 0xfbc4848521066a 0x207c20780370aba) (w 0x2574671834d1086 0xde4a7802d0996 0x8fe4a7830f0059 0x1a408183e70e8d)) (q (w 0x182c07e81470ace 0xab4575818f1606 0x40e40f84811496 0x184c251841b0155) (w 0x250c4fa8c570476 0x1b5c36d89371266 0x91c43c82c101be 0x40c3e380a70157)))) (q (q (q (w 0xfb411f8927079a 0xdc48f81fb0a4e 0x132c01e895d19c6 0x210c4598913005a) (w 0x74c3114037929e 0xf942c485bf01bf 0x264c6618a010966 0x40e2ae881f019a)) (q (w 0x257211fc24710f1 0x54404e42f78996 0xfbc484824710f2 0x40c49382f7069a) (w 0x210c40f802d081e 0xfb44a780370fd2 0x1b8434680dc813b 0x376089841f0e32))) (q (q (w 0x32b43108cc31791 0x242406e8493182a 0x2e415f82f7029e 0x91c4d288790f8e) (w 0x207c016803d0bce 0x7ec1f680370fd2 0x253c421809d123e 0x252c11f409d99c6)) (q (w 0xdc3f4809d124e 0x1a8a01bc3ed129e 0x25245f688db15e2 0x15a4033409d8a4e) (w 0x3763ad86c880cf 0xf6c2aa823b1842 0xd45f687a309da 0x22cc011814700b6))))) (q (q (q (q (w 0x40e29380d7045a 0x303c012878f11b5 0x26e04d8bed0836 0x1c543d186f50a11) (w 0x144c1988421012a 0x18fc48f852709b6 0x4440f081d30136 0x22d401d807b02be)) (q (w 0x137c033819f0206 0x31407e881f081e 0x120415680f9018e 0x128c2498527079a) (w 0x1fa421f88cd013a 0x91c43c82c11296 0x7ec1f6822d01ae 0x18fc48f86431126))) (q (q (w 0xf448988b31086 0xb401b862b124e 0x26c0a7403b929e 0x128c01d89091942) (w 0x233429383cd013a 0x91c43c82c1087e 0x22cc489803d01ae 0x224c0fd862b124e)) (q (w 0x18fc48f88430c86 0x8b44a7802d006e 0xf34055403b87da 0x244c21f88cd0a4e) (w 0x7ec31589271166 0x247c42186431126 0xfb401680370c7e 0x253c01d87c7014e)))) (q (q (q (w 0xb66778255007a 0x23d201bc2c10c29 0x210201dc8390a3e 0x23ea01ec5170a3e) (w 0x1fca033c8390a4a 0x243203dcb25138a 0x33fa04dc8470a3e 0x1fc204ecad1171a)) (q (w 0x2bbc30a40a799fa 0x24cc24d8a091472 0xcba055c7651286 0x16e2081c35f0722) (w 0x2a941fa8a010b16 0x15742f3862904ca 0xb62ea802c829f 0x6da132c2c10155))) (q (q (w 0x185217bc4df159e 0x17342b78243056a 0x2824198850f0a22 0xc3e24d89331286) (w 0x282420f803f0179 0x1d94499849b04ca 0x2f5c0be8770817b 0x5f62ae81b70c52)) (q (w 0xd665008a0b033d 0x69e4f781a70d69 0x10721afc40714e9 0x30f21b1c6ed17a2) (w 0x337a1d1c4770906 0x12742a942d585aa 0x25821e6c4930936 0x2b0460f43e596ee)))))) (q (q (q (q (q (w 0x121c299832713d2 0x81c0da43ed89be 0x175c42441b58616 0x179c3ae894087df) (w 0x104e2eb884a87eb 0x2544429832710a1 0x121c38144218bae 0x7400980190f56)) (q (w 0x1236104830a887f 0x108225bc5d710a5 0x218a271c5e10a4a 0xad4173889700de) (w 0x13ce13b8b2080df 0x138a280c5d710c5 0xc8a271c5e10a52 0xc445044507870e))) (q (q (w 0x18fc31489008a13 0xbec54882fc8a2f 0x1dc088452b93de 0x11cc23f884c8aa7) (w 0x4441db80948b5b 0x175c42b464380ee 0x11dc24187468c9f 0x19960e9819e8cc7)) (q (w 0x19be23b848318e1 0x2502346c1f713dd 0x12043dd46a98ace 0xa1c35a46b388fa) (w 0x1a3417f46c584f2 0x128c226468d85f6 0x9f414586b4889b 0x1a340c38c508d8f)))) (q (q (q (w 0x14ae24d83630a56 0x2c613a82f50161 0x198a367c3e71099 0x1bb61f286e399be) (w 0x99237cc93317a5 0x14e6306864b0a72 0x108a39bc3d71841 0x10605d823d0082)) (q (w 0x144a11ec487199d 0x171464e45938b26 0x250c5108d0c8e7f 0x1d762eb88fc8e83) (w 0xdfc00d801f0625 0x237a189c32d0652 0x5744c047718bae 0xc46188841c8efb))) (q (q (w 0x3f402d80c50e05 0x19e4399478f81f2 0xf5c5b846798112 0x5743a047f7977e) (w 0x17a420284589157 0x4c40014459890e 0xa1c13c81a68007 0x1c9a0d3c68d03f6)) (q (w 0x14001468d8df2 0x331c11e4003846a 0x32c00f423d8bce 0x24fe64a89bc8197) (w 0x80c03a82e903c9 0x796633859102b6 0x29a24a7c4c517d5 0x19fc05749518ade))))) (q (q (q (q (w 0x17ca057c00b0ca2 0xf4c2d585a90aae 0x19522abc6ff1272 0x9405740b7816e) (w 0x13544588afc804b 0x30a420f40af97e6 0x126c49b8d228be7 0x7ec5d9467f8582)) (q (w 0x257623589ae9273 0x25de1eb81fb133d 0x260e0fd81ff0f15 0x181c4c082e31a19) (w 0x3241e184c69323 0x279c08481110a26 0xabc50882dd0372 0x1d721e1c9791322))) (q (q (w 0x1440bc49918872 0x44c612499f83fa 0x215a253c4a7058a 0x23a4c8c9910872) (w 0x2e44a449a180e2 0x175c45a4949859a 0x269e05d8ae2934b 0x67a3aec75d10ad)) (q (w 0x1adc58f49ad96f6 0x17ac2b28c869363 0x26424e7c6070c16 0x1dc44294991887a) (w 0x2354220802d1322 0x26b24c8c02d1322 0x181c2b485c90bd6 0x10ec3dc49ad8c16)))) (q (q (q (w 0x116c4f4c19b13bb 0x26b63d587a9135a 0x181c3a0812b0ef9 0x4ae24d89ad090e) (w 0x1aa23a0ccdb19bd 0x1aa62628c910cc6 0x339a09ac02b0269 0x2e6c268477d96ee)) (q (w 0x1322268c45b0c02 0x188c23b8601013e 0x18062c580cd0993 0x26b62ae852f05ed) (w 0x16fa4e7c487139d 0x1bb24fdc7a707d2 0x84c30046ed903e 0x2312300cac705a6))) (q (q (w 0x442505c79d07b2 0x1d4321810913ca 0xa5c3fa860093cb 0x106426582a1054a) (w 0x283612987f48c03 0x18062f386011549 0x2e441389351a15 0x286c12888469437)) (q (w 0x161c0cf42518542 0x33ec13885bb17ee 0x24342ae84df0a5e 0x218c150882704a2) (w 0x14fc49a888284a3 0x19cc10285b9105a 0x1f5c05c84190992 0x11dc570855d0b16))))))) (q (q (q (q (q (q (w 0x2e74441420596be 0x16ec393853f1266 0x157410281d309a2 0x127426585f112ce) (w 0x2e44c287b3022a 0x212c500858b0fae 0x222a102c8910ffa 0x1ff4500820503aa)) (q (w 0x179c552884b1122 0x12f45dc41d59122 0xa5c3fa8c31033e 0xb6c08282a1054a) (w 0x2d52102cb5f01d6 0x25bc23b848319be 0x81616d820510ba 0x218a264c1430465))) (q (q (w 0x259e10284d184a6 0x2d1457082e10209 0x286e49b875085c3 0x20e15282d30105) (w 0x287e2b281b10b7d 0x288643282830f61 0x3aa50fc3b7143d 0x16244a740838106)) (q (w 0x179c1748bc881d7 0x2fbc2f483129497 0x84c6474a75927a 0x27e2548c297158e) (w 0x287e2c48bc5143e 0x2ee202cc4ab00b1 0xfa43cd4aaf898a 0x79c0fc85bf1567)))) (q (q (q (w 0x2b065638ce09573 0x3002562c2db0209 0xf1a567c4770906 0x175c50a4315862a) (w 0x336c66f85f1159e 0xf1e44489011022 0x140250ac5d710b9 0xad463045018542)) (q (w 0xc5e1bf831695c7 0xd62577c4b31959 0x2d2461643599752 0x2bf62b782b517ce) (w 0x344a300c2050c01 0x310a581c105155e 0xa9c4e74b17897a 0x2c7e4968832939f))) (q (q (w 0x1fb2595c6b91641 0x10644b38bdd04a2 0x82c04a42518b3a 0x24b40e6869c92cf) (w 0x2ec30a8a39015e 0x1eb459b82c1023a 0x106441e884714e2 0x262c3b289431266)) (q (w 0x1b1460340af8eda 0x2cfe23584d68d3b 0x7a417e4b4987a2 0x1a7634e82bd16af) (w 0x1ff40ea8c031885 0x2d7c116859d12de 0x18062ce860092df 0x11dc6018bb905c1))))) (q (q (q (q (w 0x179c2ce896f03aa 0x8b430087fd16be 0x4145578c6e83ab 0xe8c58b42e18bce) (w 0x1f445af82e1187a 0x25be3f888471052 0x7341d686eb0679 0x185411c8a0909ee)) (q (w 0x126c5e982c10176 0xcf646d85f2839b 0x24dc49989430399 0x17840b689fc839b) (w 0xb0461281cd0eca 0xb0c5ab43ad8936 0x236e1508b888dd7 0x2c5e41682531711))) (q (q (w 0x256c06685011351 0x218a5abc59d0be2 0x2d9e2eb884b0c02 0x1ff45708a1f10c9) (w 0x8b430081d51326 0x225c128824483ab 0x2d9c2ae822d03aa 0x7565ab84770906)) (q (w 0x16fc42887691989 0x105c109853f0636 0xa944d687f514fe 0x171c4d4855d0542) (w 0xc4a109c93d0bd6 0x82c20b85bf07d2 0x1e42122c11b0f22 0x16e4105853f15f2)))) (q (q (q (w 0x91426a83c90b7e 0x1ff442583590a9a 0x183c2b785d70426 0x24f44d485c70bd2) (w 0x250c0ea849b0aba 0x1db44c586f70eca 0x2a4461842138bc2 0x1fd2122c2a10fea)) (q (w 0x16fc67d81290466 0x2a942e4860f0ade 0x120c23b855d048a 0x1724264819e848b) (w 0x259c5008aa504e2 0x4543c887d700ee 0x212c3d98ae10236 0xf242eb82450ffa))) (q (q (w 0x11dc24184d3099e 0x262c109845b090e 0x17843b2876d1286 0x33a20eac1d50936) (w 0x157449e89a90b8a 0xa8417b88588427 0x16142dd42458aba 0x28fc67d8a991a12)) (q (w 0x11dc24185d7048a 0x14a40ed80a70426 0x2c5c0ea85150a3e 0x4443c441d58aba) (w 0x76e1dd83b707d2 0x2c4c0f381f913f5 0xc4c468858d0a52 0x18c408e8417064e)))))) (q (q (q (q (q (w 0x2594431882706b2 0x3342ae859d0be2 0x9d449e85e90b8e 0x20942df42139352) (w 0x2c4c3b681e71316 0x295c54c42458bc2 0x4742c682450a2a 0x105c3d683270626)) (q (w 0x1fc4414898506b2 0x17a42e385c50aba 0x126c4d48275127a 0x257a264c5d70426) (w 0x147c2f0876516f2 0x126c4d489ad10b2 0x132401685d70426 0x91408e8c328993))) (q (q (w 0x250c30789970ade 0x18c624d85e10eca 0x2a641ac858514ad 0xc4c3188515014e) (w 0x13244c28417064e 0x17a413a85d70426 0x24f44d485c50b8e 0x286c39342138aba)) (q (w 0xe8c50f8cb71056 0x116c3f8884712de 0x79c15a809e8993 0x216428f8b130306) (w 0x218c61889ad0b12 0x91204fc2750aba 0x162c28a8183000e 0xdfc18c8a0109ce)))) (q (q (q (w 0x2b9400d8015003e 0x1e13a855d0626 0x16342c488271401 0x262c51a85be848b) (w 0x1784589876d03ce 0x19cc288809a8633 0x28040e981d1076a 0x145405385bb0b72)) (q (w 0x27c00382450632 0x120c23b845b0aba 0x84c2eb84c904ea 0x19bc17087a8800f) (w 0x4743e587af087e 0x234204fc487022e 0x26bc2dc83d10a7e 0x134c26b84950792))) (q (q (w 0x1db414382791316 0x22ec48d85e10632 0x347429b88d083a7 0x74c28a85290136) (w 0x50c0cf81c50b1a 0x2b944318233074a 0x172442388270f96 0x1c55282711326)) (q (w 0x116c2ae802d013e 0x84c2418477090e 0x33e430740078bae 0x250c3b385e10a2a) (w 0x884393872b03ce 0x259a04fc49b09a6 0x280403f81d387d2 0x10fc33787a90f0e))))) (q (q (q (q (w 0x45c08e811f0f5e 0xb42f88275013e 0x2a6204fc48708b6 0x139c19883270a16) (w 0x1d9c2f085150d86 0x134c4b9872b0ade 0x259c0cf42218936 0x8cc1f480770286)) (q (w 0x10fc33787a90f0e 0x45c08e811f0f5e 0x9c42e285c90442 0x175c003809f154a) (w 0x754109845b090e 0x1e2ae802d0be2 0x1c2ef82530eb9 0x1f8405c892a813f))) (q (q (w 0x287c438827505c2 0x2b3c3df864f1022 0x16745468993090e 0x1c04f88890aba) (w 0x84e105819e83ab 0xad40ed80930f35 0x2ae417f82f90232 0x1b844a185050fc2)) (q (w 0x14a42f0876f0eca 0xc9c18988c30b1a 0x280420b87bf03c6 0x175c42b89851752) (w 0x157449e85c70bd2 0x27c44488391022 0x9d400381d51202 0x16e41f088c283b7)))) (q (q (q (w 0x1e6a110c5150a52 0xbfc0e9c11903a6 0x8842f0876f0dc2 0x2ae425387e100fe) (w 0x1efc3278a010b1a 0x9d40ed8487159e 0x222441c88110aba 0x1c0ea8901013e)) (q (w 0xec2c2822083b7 0x90c43842219072 0xbf2121c2b50582 0x52c03f824303a6) (w 0x2ae428281750fc2 0x163437086ab1286 0x17840cf876f0eca 0x215c119812f0286))) (q (q (w 0x2b3c3df82210bae 0x9c44d485c9090e 0x75448081db154a 0x204441c809f1112) (w 0x1f5a003c55d000e 0x124c24e862305d2 0x84403c8094813f 0xb4c2ca862283a7)) (q (w 0x2b1a0eac2a5158e 0x31720e9c29703a6 0x134c08a87d71806 0xc2a0edc595013e) (w 0x73c2d2422185b6 0x91620589af0487 0x2fcc0d388b10d71 0xa4434f88b8834f)))))))) (q (q (q (q (q (q (q (w 0xb4e01f852b06c6 0x2852170c8db1059 0xc6600388910542 0x84452f8bcf0129) (w 0x1e3414b8cdb16ee 0xf242eb884b0fea 0x1db44c584d507ba 0x220a193c5250bc2)) (q (w 0xc9c150837f8876 0x140444b43278fee 0x252193c32707c3 0x106c5f844c98422) (w 0x175c1e6450197ce 0x15bc0a88500879b 0x67c663809f1116 0xa6c3fe8b4d0fae))) (q (q (w 0x1cd41fa83cd0542 0x124c29285e10eca 0x329204fc3e1093a 0x27c19343cd8a9a) (w 0x27e00382e10632 0xa843fa81d51861 0x2b840ed8a0083ab 0x7540edc7fd1096)) (q (w 0x134c24985d7079a 0x14942f0876d1316 0xa5c03b84c8864f 0x209c5ee8ae50f4e) (w 0xf241ee8327112e 0x1db44c584d309ae 0x120c29284190bc2 0xc6404f845b08ee)))) (q (q (q (w 0xff404a409f85c2 0x19cc21d83fc864f 0x2b1c1088075012a 0x1fd43c687d319b6) (w 0x25042b382970542 0x188c1eb87cc852f 0x10ec6018a4b1106 0x45414b87fd0fae)) (q (w 0x159c2eb83cd0236 0x1dac3ad89410aaa 0xa5e1f085250bc2 0x75461884c50fa5) (w 0xf3408a81db0542 0x17843b6898b0bae 0x120c23b845b0a4a 0xb5c1db811083ab))) (q (q (w 0x1e9c3f6807503a6 0x2b94563811b022a 0x75444b88270f96 0xa5c24384770906) (w 0xb8418c809f000e 0x258466f83a2813f 0x1fc4416884719b6 0x16940f3822083a7)) (q (w 0x75616d86230ade 0x76e08a843b0fb5 0xf5c0ed843b14a5 0x76e22d8493099e) (w 0x336c1858ba10c45 0x4540ed81d50f9e 0x181c4c985670aaa 0x10fc3a041d58bce))))) (q (q (q (q (w 0x121c01681d50cde 0x31a20eac5e70c0e 0x106440d8891040a 0x76e2eb809f000e) (w 0x2b5c20c87cf18d1 0x262c2698493093a 0x181c22d85e10eda 0x74c0ed85250bce)) (q (w 0x2dcc3eb4205813e 0x262c2698493093a 0x1ff442585e10eda 0x179c303845b040a) (w 0x74c0ed85250bae 0x1d6c0ea4205813e 0x17843b6876b1316 0x27c0e981db0a4a))) (q (q (w 0x300c5b941d3840a 0x212c3d981150fae 0x175c10281d30ffa 0x264c3038567090e) (w 0x234204fc09f0bce 0x175c26841d38876 0x27e04f889703ab 0x25240edc24b1091)) (q (w 0x8144b187d2840b 0x28cc1e4878d040e 0x17843b6898b09aa 0x21743fa8d03158e) (w 0x816150849b0bae 0x886306841913c9 0x25214bc43b10a1 0xb5c110430b8792)))) (q (q (q (w 0x2b1c3c687d3040e 0xf343fa811b022a 0x27c10282a10bae 0x5741e14205800e) (w 0xd7460c8c1c8443 0x222c32a84df009e 0xcc419a83370ade 0x27cc0d286ff06da)) (q (w 0x118421d8883075e 0x223443f84cf08d6 0x1bdc3b786ab0d9a 0x1dac3ad876d1316) (w 0x1d94499849b189a 0x261c1eb87c30633 0x17842eb83cd1096 0x2244292802d0be2))) (q (q (w 0x27c00382e1040a 0x175c129885c840b 0x184c0f38af285c3 0x116c30585550b56) (w 0xf0e24d83d70336 0x257a1e6c02d1329 0x1d6c1e1802d04a6 0x1db43b589431316)) (q (w 0x255429285e10eca 0x27c00382e10bae 0xf5c18c43c3840a 0x212c4c287b3130e) (w 0x222c45588650bae 0x15a42f589ff033e 0xb42f8860b0c0e 0x1d944a187fd0936)))))) (q (q (q (q (q (w 0x261a18cc5250bc2 0xb418c845b0336 0x14942f0876d1316 0x8141e1882d1122) (w 0x232204fc007013e 0x11841e586b9180e 0x262c26984d517e6 0x17843b7876d0dc2)) (q (w 0x10ec3e2809d1196 0x27c2eb885d130a 0x210448788af04ea 0x292c3104205800e) (w 0x317218cc5e71036 0x21741e1ca010b2a 0x11dc2418b550bae 0x124c24e87e70632))) (q (q (w 0x1c491881b040a 0x1f144e18a14840b 0x27c4918205023a 0x2c2c35c4205800e) (w 0x250c4c58bf31162 0x7c44f787650eda 0x126c58981830bc2 0xf86123885c8633)) (q (w 0x341426f82311179 0x26143e28319007a 0x22bc13a85d710ba 0x285221fc841121e) (w 0x10fc08e87c5130a 0x81604f8007040a 0x1fdc21fc43b1065 0x10ec2b383268993)))) (q (q (q (w 0x2c4c1d189831282 0xf45e781d70b2a 0x331c174883b0c46 0x1324249849d0fa2) (w 0x1c2eb88291402 0x1fc41028275013e 0x14945894327908e 0x126c26444d183f6)) (q (w 0xc9c13a84d10993 0x81413a809f09a2 0x1eb44c28b88864f 0x21645bc88508a03) (w 0x1fd43d7823d0876 0x1d942eb88630fa6 0x260211ec5250bc2 0x1f2c3d38487156e))) (q (q (w 0x15bc31188270fda 0x8f424984cd0fb2 0x1d6c08f811d022e 0x1b8417c82b50ed6) (w 0x7ec29285e10ede 0xf5c642423d84ea 0x9c32a85510d62 0x30ec33581751762)) (q (w 0x331c15b87c102a2 0x1ea40cf8c33038a 0xaac14d87cb0f56 0x47408b823d130a) (w 0x1aac366800b023e 0x1b8417c87651266 0x1d6c44f82750ede 0x14940fd85e10ed6))))) (q (q (q (q (w 0x2f6c1108772847b 0x2844243843b10a2 0x1f4c3fa87af1092 0x1dac3ad84190bae) (w 0x1b8411e86470c1a 0x7ec29285e10ede 0xc9c08b811d0a02 0x27c102800704ea)) (q (w 0x2dec3cf87c08443 0x1ea43d88a010446 0x1d9411089850f56 0x1b8411e86470936) (w 0x7ec29285e10ede 0xc9c08b811d0a02 0x81604f820504ea 0x1f9c2498b731429))) (q (q (w 0x1db44c58cb709a6 0x47422d881b0bc2 0x179c30384870f8a 0x2c3c68242219246) (w 0x88428a803d013a 0x181c2b3847716aa 0x88649185e71326 0x88e43b82471429)) (q (w 0x17843b28943132e 0x1c10282210936 0xeb4111423d813e 0x1f144c283ec864f) (w 0x14a46828327023a 0x88411e803d013a 0x81404f80071082 0x87c0eb80de8443)))) (q (q (q (w 0x135c1e4809501bf 0x1f4408e84c500ee 0xe8c3c58cb70f5a 0x62c2b4845b090e) (w 0x211c2f389930c0e 0x1d6c3b6898b05de 0x134a0ebc5e10ed6 0x155422d85a50012)) (q (w 0x262f389930c0e 0x126424a83d50489 0x139422d84d309ae 0x17c449c828710c6) (w 0xad4004826310b6 0x234211ec00b03f6 0x182c21d85550e6e 0x2411e87cb090e))) (q (q (w 0xbf426881fb056a 0x1d6c0fd876f0dc2 0x17843b6898b0ed6 0x30841eb81d28013) (w 0x182c30385550bce 0x37c1858c20847b 0x264c26285550ad2 0x1e1c3e587a900ee)) (q (w 0xbbc2f884870cde 0x45c08e811f047a 0x1dac3ad81d70012 0x81404f80070bc2) (w 0x2a5c1d140098442 0x179c682860709be 0x1494680803d013a 0x81400380090a2a))))))) (q (q (q (q (q (q (w 0x47428040098442 0xb4c20e403d8992 0x167c0d38abb083e 0x309426a82c1079e) (w 0x17c426886eb0fee 0x1dbc35586e103f6 0x1dac3ad876d1316 0x2c1458389330a12)) (q (w 0x14942f087651286 0x10ec46240df8936 0x265c1eb83cd0256 0x1cf42aa85711842) (w 0x1d6c3b289430c16 0x1dbc37089f10ed6 0x17843b6898b03f6 0x37c08e849b0a4a))) (q (q (w 0x116c24389e88257 0x262c06f811d0256 0xf429285e10eda 0x27c10282210012) (w 0xf613a8b128013 0x178419a81510301 0x10ec66388c311ea 0x28ac438864f1402)) (q (w 0xf440881130fc2 0xf1c41c88fb03f6 0x25042b3800700ce 0x193a04fc0091202) (w 0x27c06fc7bf130a 0xf0c327409f8012 0x1efc08987e1098a 0xf404f8487159e)))) (q (q (q (w 0x204448083c703f6 0x2447d80671072 0xa84327403d800e 0x24327409f8012) (w 0x272432387628257 0xf413a80670256 0x23ec04f888903f6 0xf60048839000e)) (q (w 0x131417e81130fc1 0x15bc30f89f9056a 0x1dac370875b0b4a 0x17840fd85e70ede) (w 0x23ec0338839078e 0x2b3c4c98555000e 0x179c30384870f7e 0x27e004803d1202))) (q (q (w 0x175c444825310ad 0x25ea0c0c0090257 0x36422689af07a6 0xbe417e828704f2) (w 0x22943b787670dc2 0x30842f083a511ee 0xb0460481fb1906 0x4420d3c7630aaa)) (q (w 0x124c3cd87b700fe 0x14144cb81190fc2 0x1d94370894305fa 0x1d8c2f082c10ede) (w 0x50c0a3819f00d6 0x18142e485eb0466 0x116c2418acf034e 0x35c2eb885709ca))))) (q (q (q (q (w 0xf40338811005a 0x23ec0c081fb013e 0x37c0048839000e 0x7dc61b40078012) (w 0x21a2004c2ff05f6 0x2413a86c503de 0x126424a803d8d72 0x20cc1eb87f71692)) (q (w 0x47441e882f0876 0x1ae1ea8b3e80cf 0x6c04fc3e90129 0x29b406486d500c6) (w 0x37e07c8a5501fa 0x2de20f80b3016d 0x8ba0c0cbfb08e1 0x196a0d3c0e301c2))) (q (q (w 0xc443b786cd0082 0x1063b28933189a 0x75e1ea846b099d 0x262c3b289431615) (w 0x82c4f241ef8eda 0x319c110c2e3040b 0x1fd43e98849090e 0x246a11ec7af0f1a)) (q (w 0x216c4874245960a 0xb4e10586708543 0x262c37588b1165d 0x7bc14386e11286) (w 0xc643b787650eda 0xc2e08e849b0bc2 0xc463bf87131411 0x126c26a8b0b074e)))) (q (q (q (w 0x24cc4a1853a8633 0xc6624d83190e4e 0xc9e14381f105fd 0x6bc307856f0b79) (w 0x6be2ae852f09be 0x132c00386410825 0xe9e24d8b788747 0x8dc20f43c39612)) (q (w 0x2ac020804f02ee 0x1d94499876f0d56 0x2bfa1e3c49b0bc2 0x4bc1e383cd848e) (w 0xf0c445852f036e 0xdb41d1843b1106 0x15743b28b171162 0x7bc320888d1602))) (q (q (w 0x1c2f8859d1612 0x17843b6898b0996 0x6ec1058bbc8747 0x222c29781b70b7a) (w 0x261c1ec892d0f22 0x1ecc4108bc70ade 0x250c499802d0746 0x1ff4580855d0eca)) (q (w 0x116c0f78641111a 0x126c26a83c909a6 0x1c2f8859d1612 0x17843b6898b0996) (w 0x183c0e7857c83df 0xd5402783228747 0x102a1e1c3d7147a 0xcd46158581030e)))))) (q (q (q (q (q (w 0x1abc372874d0786 0xf5c0d2854b0d5a 0xf1e31681d2830f 0x1db437b800b030d) (w 0x61e2f0876b0eb6 0x1fdc1bfc3c706fd 0x192a1e3c5f11612 0x177c265860d05c2)) (q (w 0x262c26a83c707ae 0x132c00381ef0eda 0x175c42843ed8bc2 0x132621d825308e3) (w 0xf1c306864b07da 0x132c00381ef0bbe 0xdfe24d837e83df 0x126424a8b09030e))) (q (q (w 0xb42f881ef0936 0x7be58b84cb000e 0x2ba444b824b10f9 0x30ac3a6800d1762) (w 0x2f7c027816b066a 0xd9c1b2836106aa 0x16ac1c3849d0926 0x135c1c585a30ade)) (q (w 0x2fcc24d8b0907aa 0x7bc5f9837f0be2 0x1b3437b898b0eb6 0x17843b7876d0ed6) (w 0x7be58b84cb000e 0x222a1b3c43b0139 0x19042ae8883172a 0x147c294836706ff)))) (q (q (q (w 0x1c58b81ef0a2a 0x190417041ef8996 0x118422a818685c3 0x133c3b2893303ae) (w 0x17843b6898b07ae 0x307411b8af0878f 0x1b34020804f0ff2 0x1bdc1d7841f06da)) (q (w 0x24cc3b786ab0eda 0x76a1eac5e10eca 0xfb62eb81db84a6 0x1b941e1833707aa) (w 0xb40eb84610d5a 0x18b4122800b0dee 0x262c1eb84cf1286 0x17843b283af0eda))) (q (q (w 0x13c0f9817883af 0x4821e1c00d0cfa 0xb1c1e1868f133e 0x4040058c4d046e) (w 0x13bc26f85468203 0xc6c2aa812f09da 0x14455885ab02f6 0x28e21e1c34d03fa)) (q (w 0x24cc3b786ab0202 0x2dc2ab43d58eca 0x8bc0ed44e58592 0x30a4347867d1232) (w 0x13c1ea84e50242 0x15e40f9816f02d6 0xe1c2d185ab0ff2 0x1dbc36081810716))))) (q (q (q (q (w 0x107c20e83370016 0x262c1eb84cf075e 0x1dac3ad862d048a 0xb44a1876d0dee) (w 0x17843b289330be2 0x73c08083ec82df 0xf0c0b78817178e 0x75c20e841f066e)) (q (w 0x91417083d703aa 0x1dbc35581ef0bbe 0x1bdc3b289431266 0x17843b5875b0eda) (w 0x1c320862d162e 0x13f461541018996 0x5be0058c1d0eaa 0x18b4080849b03a9))) (q (q (w 0xf32080c4cb000e 0x13c1b6884b0082 0xd74230846b034e 0x1bdc3b786c1099e) (w 0x2c2f0876d1316 0x8dc0554041911a 0x5dc0a5830f10ca 0x4bc18d804106a6)) (q (w 0x14bc26f81b709ce 0x1074496841f1116 0x24cc3b786ab094a 0x224458485e10eca) (w 0x48432a86908083 0x69e0058949189a 0x1f0c0d785af0a15 0x224429785f11612)))) (q (q (q (w 0x13c0bb41d589be 0x7540558237034e 0x139c097831b19b2 0x222c29784df036e) (w 0x24b420f8331066e 0x22442ae8041083a 0x132c00385f11612 0x24cc3b786ab03de)) (q (w 0x1db437b87651286 0x1060808b170bc2 0x300c011815f06e1 0x6645f0800d1516) (w 0x484633868f031e 0x2c05c8c4d0fae 0x1ecc3c885e70ffa 0x69c2eb8800834f))) (q (q (w 0x1fe418d8417080e 0x27cc19b83310dee 0x262c1eb84cf08b6 0x107c496888b0eda) (w 0x17c4016860d078e 0x7562f087651266 0x69c13081270fad 0x1ecc2ef82350172)) (q (w 0x1a4c05b8120824f 0x48600587550e9e 0xa74508815d1515 0x30ac2aa8609055e) (w 0x13c09388650242 0xcdc44584df03aa 0x24b420f83310666 0x116c1e387b313e6))))))))) (q (q (q (q (q (q (q (q (w 0x133c1e1860d0bce 0x1042ce83d70c96 0x1c2ef802d0be2 0x1dbc35581ef0996) (w 0x262c37b87651266 0x17843b5875b0eda 0x10608087fd162e 0x1341c4815102dd)) (q (w 0x25c451e835510ca 0x167444b84f1066a 0x2ba40a58c1c8243 0x30ac2b787550a26) (w 0x17c458483890b46 0x168c5c5819e824f 0x179c5f085550ad2 0x5c2c78c12834f))) (q (q (w 0x2804304847715c2 0x1ff411a85d71096 0x225c2f38be101ae 0x6f40cf41d58fae) (w 0x11dc06880970c12 0x16a457083fd03ce 0xb9c2b7858f021a 0xcc40ea886515d2)) (q (w 0xf0c3c88381069a 0x2f8426f85df0b3a 0x179c090888b034e 0x2c5c24c8495030e) (w 0x1d9439a876d0dee 0xb43b786cd0d56 0x2c2444b849d0fae 0x132c00385f10936)))) (q (q (q (w 0x10424981ef099a 0x1dac3ad81010ffa 0x5bc57441d58bc2 0x139c2d5850302d6) (w 0x13418d8389024e 0x69c0ea8a3d06aa 0x1b34090888b09be 0x124c3fe876f0d56)) (q (w 0x225c2f3849d0fae 0x126424a81870202 0x17c424d8b09005a 0x7bc26684cb000e) (w 0x1d6c0058b170082 0x1cd43b686f70ed6 0x2b82090c5e10eca 0x121c22c8c670752))) (q (q (w 0xf0c3c881210f66 0x61c3eb859d0702 0x12742668b09112e 0x124c24d8499092a) (w 0x2c5c08087fd0082 0x1c2ef802d0be2 0x1dbc35581ef0996 0x1dac3ad876d0dee)) (q (w 0x175c42c40418bc2 0x261c02084c88203 0xd9a020c041005a 0x48626580070c82) (w 0x147c294837f1121 0x1454090882d0a4a 0x10626580070082 0x2de42a7813307c1))))) (q (q (q (q (w 0x1a7c05b8001009e 0x210448786b90dfe 0x2c49980cd10ee 0x72c30a4121893a) (w 0x211c58f82c5094e 0x6da093c9431266 0x24342a7816b825e 0x49c1858b79009e)) (q (w 0x1a7c3a980b70002 0x9142ae86b90dfe 0x11841e581210c96 0x32dc5c787f708b6) (w 0x132c2ef849d1436 0x24cc3b786ab05de 0x2d2400587651286 0x62f0876d1316))) (q (q (w 0x2de35c869d0445 0x1b840668841121e 0x1fdc5a4800b0ede 0xf2c02084d308c2) (w 0x17843b6898b09aa 0x20ec12381ae8243 0x2bc423882b125a 0x2c3b289431266)) (q (w 0x18242f48d0e815f 0x228419482f70376 0x137c0db84e7048e 0x2de443e890d0a5e) (w 0x1ae4057830b0d3a 0x48432582450aba 0x135423083c90796 0x132c00385df09a6)))) (q (q (q (w 0x1dbc370804105de 0x35c00587651286 0x17843b6898b1692 0x29a4033882a815f) (w 0x1f441eb81a50ade 0x1b8402085f11082 0x1d6c3b6898b0ede 0x179c00585e10ed6)) (q (w 0xa8405b4067819a 0x17c40668067030e 0x1dbc3708041005a 0x2d24005876b0eb6) (w 0x124c2f0876d1316 0x2bc24a84990936 0x91c2eb8a2880cf 0x167435c869d10fa))) (q (q (w 0x19c3258a711236 0x2bc24d8499092a 0x1c2ef84190be2 0x1b8402082ef0996) (w 0x262c5a4800b0ede 0x442033c5e10eda 0x1a74464887700de 0x2d543d086b900ee)) (q (w 0x18a4420890f0fce 0x1b12037c00b05de 0xad40c182fd03d2 0x1e9c35c80770222) (w 0x29c45ee891b15ca 0x124c24d849500de 0x134c1eb83d90796 0x116c23b848309ae)))))) (q (q (q (q (q (w 0x10645a4800100ce 0x1b8402084cb000e 0x17843b6898b0ede 0x118426940018016) (w 0x102c1214067892a 0xbf414382790d6e 0x7ec2688831079e 0x1dac3ad876f0dc2)) (q (w 0x1db44c58bf309aa 0x18a4468406f8bc2 0x2fcc03788cb0616 0x1db44c580670be2) (w 0x1b42037c8c70bc2 0x24e435c88510d3a 0x234431488cb00d6 0x231c037849b0932))) (q (q (w 0x132c00380011066 0x19c005876f0dc2 0x1042f0876d1316 0x58402440018876) (w 0x18c3858b5500e6 0x2ad453980d500b6 0x25ac0af870a80df 0x6640dc80c51516)) (q (w 0x1bc6338c6d031e 0x107c198890709be 0x1e84223841d125a 0xf241ec83cb1042) (w 0x17c426984d517e6 0x1d94499802d0832 0x179c005876d1316 0x121c487881b1196)))) (q (q (q (w 0x319a037c6290f8a 0x2be3d0807387d6 0x241a05bc81b07b2 0x1e8419a8c6717c2) (w 0xd841c3805106aa 0x1f9c05b84d70302 0x124c24c8495093a 0x243c3e2848700de)) (q (w 0x18a446588411036 0x1c01685f10bce 0x1db44c586f70996 0x1be000800b0bc2) (w 0x20ec4cb89b9035d 0x18459140b7908e 0x24344d6852f01fa 0x223c3e588270f4e))) (q (q (w 0x250c50d850510fa 0x14bc16940d58aba 0x1fb43d3890d18ce 0x4862ae87cb104e) (w 0x298c0f886451625 0xd4c05b80d50242 0xf641e5841d125a 0x4499876f0d56)) (q (w 0x1c2ef82ef0c96 0x116c3b289430996 0x13541e4804109a6 0x3562f0876d1316) (w 0x734435824708e1 0x17843b280d503a6 0x319a06ac04100de 0xf241ec87a71a2e))))) (q (q (q (q (w 0xfa40904127904e 0x1441aa87a7066a 0xe041b0838715ca 0x121c09384d70302) (w 0x23443e5891b08b2 0x125424e8a7117ba 0x354249849b0932 0x10642f8806f0c96)) (q (w 0x132c00385df005a 0x262c37b804105de 0x400585e10eda 0x13dc099817480df) (w 0x214462883630cb2 0x3fc0598777048e 0x73c01f88c70016 0x1f6c52985528167))) (q (q (w 0x159c2d28d090166 0x7d420f841d0aaa 0xbf413a8447056a 0x1e540fd84d11042) (w 0xf3c41988c70f72 0x134c26a8bf30fee 0x1aac370802d0be2 0x2c3b289330ede)) (q (w 0x192c2f3818b0002 0x1c2ef82ef0b3a 0x1db44c5806f0996 0x1042f0876b0eb6) (w 0x319c5f0883a8167 0x1eb43c587d1066a 0xe1c61083550fe2 0x35622d85e70716)))) (q (q (q (w 0x3540c0854b0349 0xb42f883d709ae 0x121c03940d58016 0x201c3dc87950fb6) (w 0x126424a849d01aa 0x179c0c580b30926 0x177c037859d0c96 0x10417784cb000e)) (q (w 0x1d6c3b6898b0dee 0x10ec00085e10ed6 0x1be5f08c7c8003 0xab44d6892d1075) (w 0x1d94499820b01be 0x1d421d88330bc2 0x1eb43f8848718ce 0x1e2c08b87d1023a))) (q (q (w 0x2ce0208001023e 0x2a2c0b981d114f5 0xcd441d80d589be 0x192c2f389f30662) (w 0x63c0cc80750166 0x121c21d8c671066 0x1fc43d687d10f16 0xbbc26580070bbe)) (q (w 0x47c08e81170bc2 0x602059c0410002 0x584010412788aa 0x1ec41968099061e) (w 0x137c13284e7017a 0x1d943e587c10a5e 0x5841874021866a 0x139c04c87d5161a))))))) (q (q (q (q (q (q (w 0x137c0db80bd04ca 0x1d943f687e30a5e 0x27940ec8510817b 0x16dc2d785b318ce) (w 0x48441387a7121a 0xb7410241618c52 0x20543ce822902df 0xabc15689ad04c2)) (q (w 0x8f20d2c55d03ea 0x6b4482812f0466 0x298c17982f10be6 0x17242fd8613132e) (w 0x8405e8161034a 0xd741988335009e 0xe341c38bdf06aa 0x133c09383650716))) (q (q (w 0x177c01684190be2 0x1dbc360876705de 0x1db44c586f71266 0x2c08f811d022e) (w 0x157405980410002 0x132c0038629048a 0x862f087651286 0xd4c3e0816b02f5)) (q (w 0x2c1c590841d066a 0x24cc3b786ab0f96 0x17843b28943048a 0x15f401b8320817b) (w 0x282c3f18c67038a 0x5ec09781b7102a 0x4845838b2102f2 0x1dbc355833506a6)))) (q (q (q (w 0x1d944a182450aba 0xf441e583c90bc2 0x1ae405e841d0ea6 0x24cc01083cb07a2) (w 0x2c08f811d022e 0x157405980410002 0x132c0038629048a 0x862f087651286)) (q (w 0x1e9c1f983e915c9 0x91c3b440378242 0x5d409781b710e6 0x24143aa86a102b2) (w 0xb0c179833d0afa 0x184c307899714c6 0x250c3b786c10d56 0x24b41b5855d022e))) (q (q (w 0x24cc20e841f007e 0xdc01fc5e10eca 0x24cc0108447125a 0x47408b85e10eca) (w 0x2cc0208001023e 0x8626580070c52 0xf4401f86b90179 0x19bc26787cb074a)) (q (w 0x262c010845b090e 0x4005811d0eda 0x9142ae80b30082 0x250c26580070c52) (w 0x5ba010c5e10eca 0x121c633886b031e 0x201c3ed8795039a 0x106401088d10f72))))) (q (q (q (q (w 0x47408b85e10eca 0x18a40208001023e 0x8621d84cb000e 0xcc455680d5120d) (w 0x63c0cc807513e6 0x1e842f3848718ce 0x10ec3e2881b0fce 0x177c20c80210c96)) (q (w 0x178417784cb000e 0x408f811d022e 0x30d416740218082 0x1b4c49d81890352) (w 0x16043a687550dd2 0xdac0e7841f125a 0xe2c058812705f2 0x2f6c2678c2108b6))) (q (q (w 0x45c01685f107ae 0xfe0fd800b023a 0x2f630482ad08e1 0x2f42b38a530221) (w 0x1e54633807505d2 0x47c08b88070fb6 0x192c30685e7007e 0x177c26582ef0b3a)) (q (w 0x262c3b5875b10b6 0x1aac3b289330eda 0x10ec2f0876f0dc2 0x179c01f811d13ba) (w 0xbbc2ce864b0c1a 0x216c26580070bbe 0x1d6c00080b30042 0x24cc3b6898b0ed6)))) (q (q (q (w 0x1dbc37086ab0eca 0x87a05ec0410bc2 0x25404781b302e6 0x1ea43dc807707c6) (w 0x2f4243866f0f0e 0x192c30685e7007e 0x2cc010859d10b6 0x132c00385df0be2)) (q (w 0x1dbc35586e105de 0x1db44c587651266 0x45c2f0876b0eb6 0x104000811f023a) (w 0x172c2d984e68043 0x82c1aa831b012a 0xdc633833500ea 0x209c3d38459090e))) (q (q (w 0x15745ee81d30f96 0x126c24984190c52 0x18940a58a60807f 0xcd43e084df0a26) (w 0xd543d883310836 0x61c2b7838914d2 0x1ea43e287d91842 0x1bdc3b786cd0f5a)) (q (w 0x17843b5875b0eda 0x125424c849b0926 0x1f44039878a8167 0x1f9a039c4870fe2) (w 0x2902057c81b015e 0x1f6405882f90ade 0x121c03980af03f6 0x1b8401685f10166)))))) (q (q (q (q (q (w 0x124c3b5875b0ede 0x133401f864b0bce 0x45c08e811f0042 0x17843b686f70002) (w 0x1c2ef804105de 0x317c62440738996 0x2f840fa8547055a 0x319c2b78555031e)) (q (w 0x1f6c3ca87d91842 0x10ec41988cb100e 0x179c03989dd090e 0x1c2ef803f0c96) (w 0x1db437b82ef0996 0x45c2f0876b0eb6 0x124c020811f023a 0x60008021099a))) (q (q (w 0x1f442eb8a9b136d 0x6dc11882f68043 0x6ec0cf403f8aba 0x1dc1f4858512ce) (w 0x18242f585e90626 0x137c27381b7007e 0x19fc4db403f8aba 0x1e2a039c7270bae)) (q (w 0x135422d83d9007e 0x2a64010807309a6 0x40538515069a 0x132c0038629108e) (w 0x10fc02087ad023a 0xeb436888508043 0x10ec29488d10bae 0x1c314859d0082)))) (q (q (q (w 0xfe00080210996 0x4743e08b950f71 0x8428f8529007e 0x157400085150082) (w 0x2a6c2eb8c6a8043 0x10744f680b6807f 0x2be26a83c906a2 0x82c62482ad01bd)) (q (w 0x1e2c633818f00ea 0x1f4403980af023e 0x1044238833007e 0x132c0038629014e) (w 0x10ec54c84df09e2 0x14542ae8021090e 0x250c531403f8002 0x138c62487650342))) (q (q (w 0xc641d6886b048e 0x167428a8041005a 0x2a6426f84f10aba 0xfc29481d30876) (w 0x132c00386290002 0xfa45b28d0880e7 0x161c62485bd055a 0x1e54633818f0416)) (q (w 0x1cc08b811f0fb6 0x139c194803f0a52 0x121c21d8a9909be 0x1454020855d0042) (w 0x41b38001014e 0x137c58888d08043 0x1574538809b0a52 0x126c1b385150c52))))) (q (q (q (q (w 0x1c20c80010042 0x180412840018996 0x2852010c5d70c82 0x319a01fc2530fee) (w 0x1ecc3c880419026 0x116c4cb87fd0fae 0x26e12a886280e7 0x1f4a053c25510b9)) (q (w 0x95442840af84aa 0xaf465440b18876 0x2ce35c80090d8a 0xfa058c0b10001) (w 0x286c4a4895b0042 0x134c22d87f70be2 0x104c320826a816f 0xf242a0855d04aa))) (q (q (w 0x2f63b6898b09aa 0x1fdc05e803f1121 0x166a01fc5e10002 0x16f414f881300ee) (w 0x1e3443182190a72 0x33410785d70fa6 0x177c2a0855d04aa 0xbbc06b85e10996)) (q (w 0x2f42eb80a6817b 0xf6422d80b7007e 0x135426987f70792 0x1db44c587650002) (w 0x96c000403f8bc2 0x95406ac413017b 0xfc08e80df8002 0x111c5bc8036807f)))) (q (q (q (w 0x334122882100e6 0x401685f1017a 0x2fcc01f89430016 0xf2c1e48765016e) (w 0x134c22d84d507b2 0xde2f0876d1316 0x1f143d080410fcd 0xf6422d8ad9006e)) (q (w 0x134c3fb80b70792 0x262c3b2800109aa 0xde01f85e10eda 0x843d9848712b5) (w 0x16742f881171292 0x16bc51d890c8043 0x27cc53a8331066a 0x63c0cc881307d2))) (q (q (w 0x1fb43e587a718ce 0x167456c8541019a 0x86431485c08083 0x1e1c3e583e90b12) (w 0x17c402084870cde 0x2ac64440418a82 0x47c02082c10bae 0x150412a802101be)) (q (w 0x17843b289330002 0x8601b803f069a 0x1eba020c9331701 0x994431407384aa) (w 0x1e343b481e50a6a 0x1cc12a87f50fa6 0xf5c267845b13e6 0x37c08f85d7014e)))))))) (q (q (q (w 0xfc01b80210082 0x1db44c587650002 0x26da010c34d0bc2 0xde00085d702d2) (w 0x175c05840218042 0x96c42540218042 0x2d2401e403f84aa 0x2f34589403d87ae)) (q (w 0x2a9422d827509ae 0x15742f380cd0c52 0x2de24885e08083 0x95401f88630082) (w 0x7943b440418a82 0x1cc12a87f50f1a 0xf40c0838706aa 0xd34005802d0be2))) (q (w 0x2bb426b845b0bce 0x1d6c37b80a70316 0x1db44c580af0ed6 0x17843b786e10082) (w 0x127424d85d7007e 0x40108499092a 0x3d8bce 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9335011860384760733783),(1,421967749017621098016838501415330152333316),(2,1491011),(3,77380587516760990008942679),(4,1000352269977598010409483690016),(5,67),(6,1769950938648330244),(10,119860593524869),(11,999912927401312391),(13,119860593524871),(15,119860593524883),(16,76472416948593431595958359),(18,3099179116718851170310),(22,16979255381),(23,2292169806059954773563903186337800),(27,9335011834544626786358),(29,8486511172590022500448),(30,347130055415176789200085914993786194681888),(31,11341922356),(32,5132046367904573173768549418041376),(33,792725353370058887),(42,999919526551478429),(44,77380661420846272550281435),(51,12986944727088997072925),(53,12987016787980898795549),(55,42374274434313760621544246199348093085),(57,92919201955868),(61,77078356138428422992339106),(64,9445881516150522241214),(65,9445881522748665634978),(66,13577871053491303743536),(72,13577312602189103489072),(73,8892267488468435869836),(77,139649319157812),(78,1080973873006977129),(79,1085481321462112398),(80,116010960257179),(81,968373436358566035),(83,131952737648692),(85,933476915841682148304714448951),(86,42540468493656437207782447438632296568),(87,92919336173598),(88,76472416948589582633992244),(89,435580207154399965940830382033066233430045),(91,23690420328),(101,75566055071188231870718099),(102,140204713058524),(106,76472417214315155459596352),(110,3023159),(111,9335011834544626786368),(117,9408979025202968649887),(120,311994441502579288907440308268),(125,8117414171977157157004),(128,126455917781094),(129,954878033323925636),(130,9445881516149314142367),(146,9408911456363406213310),(149,123153423269952),(154,1315075283132653581),(155,4169401060404111065105),(157,1139538264241578153),(164,810742502202318980),(167,631425893486010160697130262690),(169,89464680079540369936924708),(170,38387564200847577683779625),(171,10847144907794660253702),(177,819750800968704134),(178,1035927981531660455),(179,1035923583082487942),(185,1148555357825917087),(190,1148557009375518889),(191,38387859353261304466300969),(192,2515281262251981731506388558430236),(193,4464580475937247166496),(197,61151627840759837748313717404443615249),(198,1806001728584532012),(202,1148557008301383839),(205,106390158108042179981795401),(206,1652879341253935148),(207,102266259734690),(213,76774980764688875527594126),(218,633901772789642017670159417489),(219,132506990731428),(220,69823804974946434722029711),(223,130306893258909),(228,1720444882952527919),(229,13503521126143398363185),(239,8191345249716175872154),(241,108313439338637),(242,5172640916414637771860323215843473),(250,9335178530960543547549),(256,140204712665261),(264,869296994543485073),(265,8892168410377017901201),(270,69517404073944176476626992),(272,628946386002710177015726858385),(287,136351589531702),(288,4685981958111478079561),(292,1148557008301703358),(299,12986944727637813633041),(307,1878035133500973082),(311,1950163646374346784),(312,1153060609002537147),(317,11806479192865621934111),(327,307041168638452088749129302044),(328,307041168527758110209454997532),(329,111225344837124888237309997),(330,869298643609600157),(331,117110068543540),(336,13577884568688433569833),(337,1148557008301441183),(345,9298023808193998979227),(348,5172638446277990141194655717916862),(356,1720444882952609823),(357,1396185707164590121),(362,9445881522746383933623),(364,8301967175610688299143),(366,860288145685758111),(370,633902378470293655521213210786),(373,1697913688528707625),(390,77380144857966262831538351),(392,1724948482781536326),(393,119861063303365),(394,4827783005190447967763901656973446),(395,65894242622850078675615876),(399,77077544328550300773507217),(401,1459212463857246212),(403,11806208965891655467037),(407,954875284611965060),(412,12987016787982039621649),(413,589329282504815960586917822598),(419,963883583378350214),(420,1035941177416278150),(421,1144046262788145326),(423,614078107438654725580517310584),(428,77380587593326032837787810),(431,959364587836383379),(432,871608923411475771952847912968),(436,1139548159443837116),(438,15053020595190753755202),(440,923326993851793540),(442,1860056471401144375),(443,932334193106534532),(445,4464580475937247068192),(446,986377388634980484),(450,1639378441399312428),(455,126034501605920164077404172),(463,633902378470284644474674446456),(465,945896811412502722554310017087),(467,15237582618668124790857),(469,2251609936497483573855380341899308),(471,15237582624165011775561),(473,14130714927699797540944),(481,4103783616181501405192226932197174527572385809),(495,122407871671488170749919248),(498,9408979015305954599074),(503,100067638714422),(506,1153061709319733421),(512,1080987069898621072),(513,1148557009912176828),(516,1139531116677685405),(517,37480722203628425615786028),(520,77078356138428422857965727),(528,76471199463488965147525192),(530,9408961004756541432034),(533,4685981958109129007145),(550,15495837029652341907482),(555,1139531664151781530),(556,9335052420825128099997),(567,140204713058397),(582,9445818439365111021743),(583,1135030266232471708),(587,122408425186410819356295234),(594,1540300897388191817),(603,116560313131092),(616,4464621008333759127584),(633,122105418783588687511167017),(634,1148557009375060127),(636,1035941177416278159),(637,13909340484717529980969),(643,1459217412196442116),(651,1157564208629399648),(667,1085494517682479270),(673,11806353092076256960529),(674,17613609726801645310645872814238875652),(680,2656412220204165152772),(681,999912929481711761),(684,1639378441600868396),(685,1639378441399271468),(688,1085495068713197741),(693,8744680027829260558468),(694,9298240004618699767972),(703,13503584177088541343790),(704,13503584176538181550126),(713,8523413689382341042342),(715,77380661434356521609183406),(716,105015844151461),(720,1148557009912316094),(726,9335065932723455115348),(741,124809335447748),(753,11806425149670295044137),(754,1139543211976859805),(779,614087777147786888521720455209),(793,990912327162519709),(798,4848070369274782622717381442863238),(801,932349588282794129),(803,11806488200064943972400),(807,123157382897760),(808,1751936540138848260),(809,1878015339741216787),(810,1787965337157812228),(811,1148539963320819869),(812,1823994134176776196),(814,115460868882579),(815,1878051627853185044),(816,188574767759422),(817,9335169515514951745656),(818,860289795288826018),(819,11843318661460032880688),(820,227061969379366),(821,1540287703248461831),(826,3481873),(827,3514641),(828,106690655276233193636855816),(829,1751958533056086060),(830,1769972931565568044),(831,1022608598670229528097451417655),(832,2398355985748178763798),(833,2629943),(835,3318043),(836,3416349),(837,3547421),(838,1589840493960421398),(842,1747425245675167748),(843,3252517),(845,262474118076930293647676858374),(846,1000352269719158940293994381341),(848,3350823),(850,3449129),(851,3481897),(852,633902378470284649972702109816),(853,3547433),(855,14499618272979467206722),(856,1783483730447679532),(857,1139534415614607388),(858,1819512527466643500),(859,1842030525603495980),(860,14942340130748496445506),(861,14093884482798926438455),(863,3416373),(864,3547445),(866,14905446628856040898589),(867,14905446626656480772125),(870,3547447),(871,68010121088617062100770900),(874,756685010740740136),(880,3547457),(881,633902378470284648873190735992),(883,3252549),(885,11806488200064071442464),(886,5192928284428571888605174984851576),(889,999917328870793351),(890,3481929),(891,3514697),(892,1860056471602651158),(893,9298163434072474353694),(894,3318111),(895,14610298737421724516418),(896,900800198816596040),(897,954843394345042004),(898,864771401797632064),(899,1134987379439861884),(900,1143994578694602878),(902,1139548159443697837),(903,1445712109395959849),(905,3449175),(907,100067437764742),(909,963850593599782998),(910,819735405523927094),(911,855786744209186958),(912,2555858464788871334371309776289822),(913,1008886589873487968),(914,810728206269186100),(919,29319845686888028388589600),(920,4169450589554852831249),(922,3383655),(924,4685981958661636341798),(925,3481959),(927,115461677083684206663426110),(931,1117012568181407864),(932,4685909895569302077472),(936,1396163717603188767),(941,3481969),(945,123157449801782),(947,3449209),(952,136353669611573),(956,227054990180374),(957,115461677079162465094197310),(958,77380661434357071432130722),(967,544757697290698826678812065876),(969,1148557009375469775),(986,1148518522240155807),(987,105015105691788),(1004,111225344864159681416273961),(1010,176480139853886),(1015,9445872508950931800237),(1017,1148557009375518910),(1019,4464621025928227135520),(1020,99136086640987943144554504),(1021,1148557009979580604),(1023,12986944728738600329247),(1025,1153061709319749822),(1026,138003474981060),(1028,4685909891719199383574),(1030,12986944727638283100177),(1035,1720444883154198590),(1036,11806488200064943783967),(1038,1148557009375109277),(1040,20605184100368234344513846969725632540),(1055,6004316231097827095129925926305796),(1062,981901280825409620),(1063,1139540462862303411),(1075,77075699505508196780597405),(1076,500954135271504611083693451522241779335200),(1082,12986944727638283395101),(1088,631422264494694302494345109649),(1100,1144046262788145329),(1101,11806425149670160670752),(1105,512560070679870683213390626860),(1107,4685909893919564873760),(1108,11806353092076257116189),(1110,1720444884026400823),(1112,12987079838376621506589),(1114,1116972980930379896),(1141,138550612820022),(1148,891803996355960967),(1160,1720444882952609847),(1162,421971238626495623837783361260723659489286),(1166,140203907670214),(1174,1540287703718486089),(1175,5132068674705623946038599567777845),(1176,108313439240333),(1177,3383639),(1178,31133308234815862091358230),(1179,3383607),(1182,1153060609606951132),(1183,633902378470253114877692625053),(1185,3383679),(1186,846764151657357452),(1187,38387453493361538668937248),(1189,69824827285535),(1190,8053588008),(1191,9408979025202767323295),(1192,9408965499556786856047),(1193,1067469668241768532),(1195,869299742987010207),(1196,8053751880),(1198,17614238568165740544017971682778382365),(1200,1148557007965921468),(1204,4685968444011913281567),(1206,1148557009375428796),(1208,77078245453459833969107103),(1210,1085480221950582929),(1211,279803768797938281253037219872),(1212,76472933903327293913424029),(1213,6443139144),(1214,9445881521098123124895),(1215,1157494381789249600),(1218,1153060607123431581),(1220,3579091739247999762464),(1221,3514721),(1222,2892097),(1223,1445708813008764960),(1224,139100301295703),(1225,1153061709319864508),(1227,1720444882952658999),(1228,38387453479834795660148768),(1229,1148557008301686972),(1230,176475777458214),(1232,936836143399403655),(1233,77078171589914098054824056),(1234,1116972980930379829),(1235,1396163716931985415),(1237,1153060608666992819),(1239,262470492037476332793191841836),(1240,277332120402588641210264829996),(1241,344407297512230815017006220990160308666400),(1242,29319919473864323361013792),(1243,3624304680),(1245,1144046262788087982),(1246,9445872508949925167261),(1247,13489864790),(1248,8053768264),(1250,1148522920622260386),(1251,120960574849203),(1253,108861181714471),(1254,227055460081686),(1255,633901773564495342406030581917),(1256,4685909891720205828118),(1257,1148548761762881695),(1258,6973441252752705765408),(1259,127558516768877),(1260,127558517137613),(1261,136903425425460),(1263,136903425425462),(1264,1396185707835744294),(1265,257511175503540295367743766536),(1266,628941247698933843128195735697),(1267,76775054650753708889202830),(1269,1441256888481579040),(1270,3137879),(1272,11806488217657465503775),(1273,207264250781766),(1274,3449161),(1275,257520848090832965900962103304),(1276,1153061709319880926),(1278,572008833883758630),(1280,1139514621721690274),(1281,11806208974137992675345),(1282,31435539689723368883929156),(1283,227052842434582),(1284,1540300898059345990),(1286,12953346100),(1287,11806353092075787255839),(1288,1139514621251829917),(1289,1148557009174118590),(1291,194072325898302),(1292,76774980764688875326267534),(1293,1860034479222349855),(1294,3514711),(1296,7084369465202650300469),(1297,572008834085085222),(1298,1589806406750928928),(1299,29319919527907518889558048),(1302,1148555905367113890),(1303,257515709381291302889053274120),(1304,116560313163828),(1307,1139543212446990500),(1308,207262103035942),(1309,71939646596761015184359593),(1313,851279847053607069),(1314,279807698323500492044639010848),(1315,21103786612797236257140692157595197488),(1316,279807093712985204193264795680),(1318,9408830389920510238877),(1319,16710811732),(1320,1153060609606656157),(1322,990895282651799685),(1324,138550545711189),(1325,391851654179504150),(1326,1148548761561579679),(1330,138551350526005),(1331,1044959372659425413),(1332,9408965508355497320607),(1333,138550679355445),(1334,990895282786115731),(1335,29319919505397767626555414),(1339,959367336615452819),(1340,1071983720074371111),(1341,594278926303840326246733062286),(1342,1445708812874547232),(1344,279803768798001336046537932822),(1345,38387564223371075324862505),(1346,72543814246074258574942350),(1347,999903581552386183),(1348,990895283725639825),(1351,71633024271780577488011302),(1353,1040455769877504071),(1354,8892371075658985758865),(1358,66497856838297223435640989),(1359,1148557009174143198),(1360,138552693194873),(1361,16913170553),(1363,9408965499558397722783),(1364,1157564208629153856),(1365,8855473099851636269140),(1367,9445881516149314019487),(1369,8892339564757392293904),(1371,999903582626242705),(1374,1148555356684542047),(1375,1080943079768596521),(1376,77380587593326033643094178),(1377,8855301943827497287845),(1378,9445881516149314166943),(1379,1139516821281816738),(1380,130857454854342),(1381,15089914069593136472110),(1382,77380661380303427791585442),(1383,9335061429123894853728),(1384,1080973869852729385),(1385,138004548583588),(1386,9445881505701604638879),(1388,139099563647088),(1389,13208337187766832390185),(1390,1396172513025007638),(1391,9150589481488032718968),(1393,1153061707238465599),(1395,1148557009039663292),(1397,1153060607526084765),(1399,1148557008704381135),(1402,1148557009375576286),(1403,9445881522747390484639),(1405,1148557009375445182),(1406,72240364846641241030844457),(1409,77380661380295180246335647),(1414,108312969494662),(1418,1720444883154100286),(1420,77078356138423475190014114),(1421,995408228597727365),(1422,8892262985418564313228),(1426,1148557009375109293),(1427,981902380337037398),(1428,2109531547609381942350203314241544),(1429,2150158270771006118245676664365097),(1430,572010483352567839),(1432,1589840494832894014),(1433,9335169515514481582200),(1434,1139540462862303419),(1435,1860056469454905366),(1436,1932097572630560800),(1437,8781690634858913194150),(1438,9445818439365111021713),(1440,1085481320321261708),(1441,9445818463007429746864),(1442,633901773896662832675353378978),(1443,995412079304810661),(1444,12986944719391476154397),(1445,8228216247351033626654),(1447,1148557009912430780),(1448,8855446076609772716231),(1449,12987070831177568362525),(1452,70126220951332925597876358),(1453,202868419051582),(1454,990904630581108881),(1455,9445881522748665798861),(1456,9445881521099196719263),(1457,111229919670200760267186217),(1458,1139540462795194525),(1460,12101960372664677203976),(1461,1612345848116158543),(1462,12102005474083973177412),(1463,12986944728737324990481),(1466,1153060607593250989),(1468,1860043277261791305),(1469,1040432131183337631),(1470,1661881594988331040),(1471,279807698175895011507852148768),(1473,1396149423549374502),(1474,936845491127427217),(1475,13614192579538177277990),(1479,12986944724889504325663),(1480,12986944728738600329245),(1481,5132024102214232180264296217116804),(1483,136905037242564),(1484,55012323650662952535687302),(1485,9445818464107209556049),(1486,12618036868861838041110),(1487,1148557007496159389),(1489,136905171460193),(1490,15200585535083281694728),(1491,4612122917624860639254),(1493,36573843258872980180303901),(1495,3800421130838347161622),(1496,1396163716931960851),(1498,1540278906014588947),(1499,711647912471830561),(1500,9445881516150320652447),(1501,1153061707238989983),(1502,76473265944715673285705885),(1504,117110136324243),(1505,8818584112559428124831),(1508,77380587633858430155210914),(1509,13503584176538181550119),(1513,1540300898059345942),(1515,140203907670182),(1516,1860056470931382303),(1517,111225344864159682557190192),(1518,1144031963700273247),(1519,99135754523020228232028167),(1520,9408965504507206557855),(1521,1540300897387995167),(1522,11806208975238779363357),(1523,108202919607636518030991401),(1524,1720444884026662999),(1525,1148557009912447198),(1529,1585320401457225760),(1530,14295171158),(1531,1139538264241643693),(1532,136905304703060),(1534,9298059812248247607377),(1535,14093884489946423287870),(1541,1153060608667254963),(1542,119687567288493311217205314),(1544,106390084249006641368277023),(1547,132506990731460),(1549,1396163717401862163),(1551,76473118397796776538341508),(1552,111225344855152482161532969),(1553,1071984270166999175),(1554,4685896368825487982624),(1555,544992733677674534),(1558,1396172513494884393),(1559,123151745204276),(1563,14905446628856175190060),(1564,1135026966690889852),(1565,89464975227449398050234376),(1568,99135754595085519656919108),(1571,1148522919883980959),(1573,29319919473864323226796049),(1574,1540282755446136851),(1575,882795697455374469),(1577,13909417045358889328681),(1584,1153061707239112815),(1586,792729752356135052),(1587,76472675441733133778788497),(1593,999920074226901139),(1594,9408848406517640323168),(1595,906265805156997957200971833399),(1596,9371648620262064889941),(1597,111225344837137533896097839),(1598,76472675441738631538270365),(1599,9335137992517053178015),(1600,67102135271651103913255057),(1605,3579082729298489434143),(1608,9408956492908697215096),(1610,77078356138405333248000157),(1611,9150296695278269898785),(1613,1661864000788758560),(1615,138550679609398),(1617,138553498271829),(1619,74962182511230070920511590),(1623,1139543212379513001),(1624,77078245453459833969164447),(1626,77077802650506481966006431),(1629,990912325216346252),(1631,936862533759000721),(1632,4169401061503622692881),(1636,11363464594521126412293),(1637,307041168638452088749129244700),(1638,136904633532470),(1642,963883583378350223),(1644,99135754568056224505733137),(1645,1148557006153965730),(1646,99136086609449551411879953),(1647,1153061709319626942),(1650,77380587593326032367927453),(1653,6862963503626974257287),(1657,9150287688079015387221),(1658,9445872513899808006341),(1661,77380587593311189900599458),(1667,1153061709319610556),(1672,5192928284428313593659592614863005),(1675,1085481871150932113),(1676,614084758006532751171282772088),(1680,314467903397401870129397424169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601304 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a05ec3d7014d 0x175c02080bd007a 0xdc010849b0002 0xf62eb89b6806f) (w 0x14c3368bb50019 0x19ac1aa835b0052 0x2162014c00b066a 0x9543fa878d03ca)) (q (w 0x1bdc0148073090e 0x17843b2876d1266 0xfc057811d023e 0x127400081690bae) (w 0xa60108037099a 0x401485d70135 0x5a401e80210936 0x862eb80b10002))) (q (q (w 0x134a014c6291a21 0xde3b6898b08de 0xf628e85d7052d 0x5f4080403f8042) (w 0x148c42840418002 0x175c42e80538876 0x8401f804100e7 0x1c4c1a88a088083)) (q (w 0x265c393877f09aa 0x216424d84210cfe 0x16742eb884910c6 0x3540108515005a) (w 0x84039803f0082 0xfc12a8000807f 0x10650d8764807f 0x954010803d0201)))) (q (q (q (w 0xc444cb403d8002 0x6642c38a3b0662 0x1ebc24d8487177a 0x137c09d85d710c6) (w 0x40be855d15b2 0x4742ce80210a2a 0xf401f80df07de 0xf6000803d195e)) (q (w 0x9542eb8053014d 0x9340008021007a 0x5fc28b40018002 0x20e401d88711552) (w 0x10e400088f5000e 0xee000864e8043 0x1964362403d848e 0x10e401e8020807f))) (q (q (w 0x30bc19a8ada8043 0x17843b287350002 0x20e4461803b045a 0x8404e800111ea) (w 0xf6249892c8043 0x8621d84390041 0x2932029c0010255 0xa0c5f24073880a)) (q (w 0x29e05c8b368137 0x13fa057c32d0e45 0x2c639a8779046e 0x842eb825510ad) (w 0x2802010c4390002 0x57c5cc40bd98ca 0x18242f5873f033e 0x79c0fc879b017a))))) (q (q (q (q (w 0x2f628b88391022 0xfe0a6804f007d 0x2f40ba817b05f2 0x4bc18d81e317be) (w 0x13a427387e11836 0x15745f182c117ee 0x8426f85170a5e 0xec00388f7114a)) (q (w 0x1dbc35586cd0dc2 0x1bdc3b289431266 0x20e429485e10eda 0x2f611a80d70002) (w 0xc4c20b80a10211 0x5cc5f081b9097a 0x106414d8a0105d2 0x401d881109be))) (q (q (w 0x32d2050c0210bce 0x16942b78c7517c2 0x18242aa85670ad2 0x179c3a887e10142) (w 0x2f447d864b03f6 0x1c40880210bbe 0x1d6c3b786cd05de 0x14a402985e10ed6)) (q (w 0x35c00088c31072 0x29b40af87228143 0x1f8463e81470e7e 0xb045fb84e903ea) (w 0x145c297855d17c6 0x843b1881109be 0x2f600087bf055a 0x1d443f08c7500dd)))) (q (q (q (w 0x179c0fa85670ad2 0x1efc15680bd0c96 0xbbc40885df0142 0x250c499876f0d9a) (w 0x14a402985e10eca 0x230c01d87631072 0x1be0008021000e 0x191c0ba803f02f5)) (q (w 0x2acc2de403f8a52 0x2f7c01f81e703f2 0x139c0978c1b0636 0x14bc2c281b70582) (w 0x23dc45284df0a2e 0x1dbc35586cd0dc2 0x14a42f0876d0dee 0x5c11380ae807f))) (q (q (w 0x67c0a1823309da 0x1f8463a817313a6 0xfc325858f0ea2 0x17f42ff85f90f7e) (w 0x1bc2438483159e 0x8426f85df0ec6 0xbbc01d80071022 0x14c2f0876f0d9a)) (q (w 0x446188390a52 0x412a803a8003 0x224a000c43b0872 0x26ba003c6390c82) (w 0x2a5463340218576 0x249c160823e8077 0x14e228848a807f 0x1512037c5851591)))))) (q (q (q (q (q (w 0x149c5ed40a1829a 0x2f608f84d4815f 0x1434285804702c5 0x2214000888681ab) (w 0x21b412384b681bf 0x4860f082ec8203 0x49e2b282a50c15 0x4ae429802d10a9)) (q (w 0x4ee000802d0e05 0x21320acc5d51169 0x21e20b0cb27005a 0x175442f416b8baa) (w 0x5f62ea884c82df 0x1ca0c3c5d5096d 0x1464620407388f2 0x6962ed89248313))) (q (q (w 0x192a0d3c4af0491 0x6a630586090bce 0x6b648e804717ad 0x1c1a0d7c1c70471) (w 0xb443641b38ba6 0xf6c1e141bb90de 0x1adc3a5855a838f 0x73e3f282fa839b)) (q (w 0x33720e9c53109d5 0xa1417c41d593ea 0x146c5c380ae83af 0x78e19a8a8083b7) (w 0x23520f2c4a31259 0x4aa0f7c02d0002 0x208a0f9c8550002 0x14c42b642058bb6)))) (q (q (q (w 0x4b409481910be2 0x83e127871c8323 0x87e00c8013003a 0x14f4274855d0409) (w 0x964392812d0252 0x740098019103e 0x4b612f881e8253 0xb04096842b0da9)) (q (w 0x4c00c8705043e 0x207c094881b003a 0x208c01e8bea825b 0xcd427f856f03ae) (w 0x287436b84430e02 0x1b2436589370e76 0x1c2421a880f185a 0x207c12c8725025a))) (q (q (w 0x1c140fd851b02a2 0x206c00c8013003a 0x189c2cb403d8252 0xf415a820503af) (w 0x1c242788129032e 0x207c12c8725025a 0xf600c8013003a 0x207c01e825f0fe1)) (q (w 0x4c00c881f041e 0x10f4381403d803a 0x20540c88823005a 0x10d44078129007a) (w 0x64009801d103e 0x4a62ae81b6807b 0x4b609d85d31045 0x2a7a0c8c1170305))))) (q (q (q (q (w 0x640964197895e 0x4b601e8013003a 0x7438d842d0e05 0x1fea102c0190026) (w 0x12241b4420f8bce 0xf041e28124843f 0x175410241258222 0x2dba01ec03d025a)) (q (w 0x9744d2412d8236 0xf400c8013003a 0x661da83488027 0x4e01e80131419) (w 0x193200ecc9b17b5 0x1c0a102c6231426 0x566216843502b2 0x302c3058b7b1421))) (q (q (w 0x8a626184268447 0x143c28581dd0695 0x5842ec870683bb 0xddc0ac843d0e06) (w 0x8f6009837d06e2 0x8f445a813b0365 0xddc1b88159164e 0x249209dc01306fa)) (q (w 0x237c0acc02d0bb2 0x8f6293891e8367 0x1ae211fc11f1405 0xd0403742438932) (w 0x25c1dd808c80df 0x54e0fd8152848b 0x9260fd85270039 0x9461ec8a7d047d)))) (q (q (q (w 0x96e0a8833514b5 0x249a132c24f10f9 0xf2c537426b887a 0x9ac47142978932) (w 0xa7621688e284d7 0x23cc00085d31251 0x9ae13588e3053a 0xa7607b82b301f9)) (q (w 0x313a0e9c4df03a5 0x74447c429f865a 0xa9603889e713ca 0x218421e84350255) (w 0xabe2e988608257 0x5de0bb82370c25 0x142c28680470e2d 0x7ce0f982ae808f))) (q (q (w 0x8261048ac719f5 0x305a157c0c701e9 0x2dc26b42b38abe 0x24740d68346816f) (w 0x4ac21e8a308587 0x128416286148257 0x8263208208859f 0x2b02169c39b19e9)) (q (w 0x12fc57a42e18c82 0x31c2cc42ed8b12 0x1ba178c10b0222 0xe8c309406f8a5e) (w 0xb36166894685ef 0xc2e2508a170ffd 0x3ea187c4791975 0x3ee1038211052a))))))) (q (q (q (q (q (q (w 0x27e2103c62916bd 0x179c3108bc903c2 0x150a188c629052b 0x9b433243198582) (w 0xcf616087388643 0xd601a839d065d 0x6c613481b10cc9 0x9a610882d10e3d)) (q (w 0x1562168c5290bc1 0x237a1a4c67b0e8a 0x12b408543518bb2 0xaac11943538192) (w 0x175441a43638286 0xd9e2ea888486cb 0xda641a802d106d 0x23c21b5c31309cd))) (q (q (w 0x176c46743718bb6 0xdf62ed892086ef 0x274421823d1199 0x237c0ac88ee813b) (w 0x237c01688ee847b 0xe362ee88de86ff 0xc4c1b5856b03a5 0x2e5a0e9c53109be)) (q (w 0x4a21cdc3a1073a 0xe762ae8c17168e 0xe86240862b0529 0xb040e581af0339) (w 0x5662ea8158833b 0x2b120d7c62d05a9 0x11f42d641cb8c6e 0xe8e316877c85ab)))) (q (q (q (w 0x4921d4c641139d 0x15240e64125898a 0xd262a48348839b 0x2b521d6c54b1361) (w 0x14fc0a743bb8026 0x87e2f3821e829f 0x208214bc333052d 0x47c12843838706)) (q (w 0x71e0b481c684a3 0x352159c3250565 0xc962de850d03a2 0x16631a85ed00b1) (w 0xf0e23a84ad09b9 0x4ea1e3c9c51599 0x32406283cd802a 0x233c294884487ab))) (q (q (w 0xb3625082cc87b7 0x3f21f0c5db1215 0xc921f1c481055a 0x142c0a3813d0206) (w 0x14bc60b81b709be 0xb400088d68207 0x6de2e584ea827b 0x20d2192ca1103e9)) (q (w 0x1521f5c8450002 0x12640c04055897a 0x96452c43ed892a 0x146c0a8833c87df) (w 0x104e2eb8860867b 0x1c1c063840d0cb9 0x1dc038819f1872 0x18c030882300ea))))) (q (q (q (q (w 0x314c252819c881b 0x233c61c84bb11e2 0x245c2ce83f907d2 0x7c4499876f0d9a) (w 0x124c3b289431222 0x18540fd89211a2e 0xba424982f91252 0x18c08481df056a)) (q (w 0x1b8441180ef01e6 0x9d43b289430ede 0xcc44f940ef80ea 0x1bec38388f111f2) (w 0x44432380c50926 0x1edc0f381d10212 0x290c03a80ef011a 0x1dbc370882304ea))) (q (q (w 0x8c401c40ef8fd6 0xe4c1c880fd01de 0x8cc2e4861c81e7 0x6ac08882f10362) (w 0xfa41db83b90c9a 0x4220cec8231872 0x67406480f50362 0x177c411826101e6)) (q (w 0x132c11a82ef108a 0x17843f5808f011a 0x30e40a08b1a81e7 0x1c1c06380c9033e) (w 0x290c4a280f501fa 0x1dc03a84131046 0x279a0a0c7eb00e2 0x6764dd81b903c2)))) (q (q (q (w 0x278a0efc34716b1 0xfbc0ac42f183f2 0x17b425e8620868f 0x2dc1b083ec87df) (w 0x1e945fe811f09aa 0x1bdc46788b7122e 0xf6c2f0876d1316 0xd1c21d88e086c3)) (q (w 0x10a455043ed87b6 0xf6e1ed83ed11e2 0x1061ed80410bc1 0x6421f6c43911fd) (w 0x11ac1214191857e 0x262c05b84d50892 0x26ba121c5e10eda 0x90c0f483cb00ce))) (q (q (w 0x1a745a482fd04f2 0x1b8408e88a9064e 0xb443b6898b0ede 0xf6c0a080f283d3) (w 0x13c0f88c3a81e7 0x15fc3a6800d0cfa 0xec4311864d0b3a 0x2c45bc8bb10ade)) (q (w 0x132c19a81510cd6 0x24cc3b786ab0d9a 0xb0415a82d10eca 0x352006c2b7057a) (w 0x24a449085830a5e 0x193463040b19216 0xf6c058859d17b6 0x242c15c85c5124a)))))) (q (q (q (q (q (w 0xb0449482b50996 0x58c19d40b1912a 0x248403880770b06 0x2c40fc81fb0f4a) (w 0x242c15c85c50372 0xb040888929001a 0x132c45b8917056a 0x225402087eb07b6)) (q (w 0xb443b5875b11e2 0x364928845119e 0x2540ec83b511f1 0xc840cf8c390e0e) (w 0x44413680c9018a 0x16c030840d0216 0x1e943e480f300c6 0x245c006854303d2))) (q (q (w 0xf6c1238823116e 0x23ac44a80410fd6 0x1dbc370842d11e2 0x233c1f6825305a2) (w 0x249412a88450876 0xef447c400d887a 0x11e451c8c390296 0x41c5e080f90e0e)) (q (w 0x67c26282a48163 0x3140638c390e0e 0x3bc058810908a6 0x18c02d8061081a) (w 0x7a43d287c901e6 0x208c45b89170a86 0x1043f583db0996 0x10b447888eb112a)))) (q (q (q (w 0x94c168876f0dc2 0x211421d88cf07da 0x3421e892504aa 0x35603180f28163) (w 0x134c1e58461135d 0x47434e8243064e 0x1e94028836081df 0xe0407787c901aa)) (q (w 0x24a426284bd1872 0x2c416082bd056e 0x1b844c5800d0926 0x1043b7876d0fd6) (w 0x225442283db05a2 0x245c475825304aa 0x24941f6840f116e 0x23c421d88cf087a))) (q (q (w 0x2492006caa1085a 0x134a006c00d04b2 0x17641a3404197ba 0x133c55e85a88163) (w 0x1dac3ad876d1316 0x3be10a821281ab 0xc62079c2c50615 0x1cba083c7850dc2)) (q (w 0x50608e828908da 0x22a2083c1070d75 0xccc4fb41b98582 0x12544c441e98796) (w 0x4ac0f9885e8427 0x4ae095816e83e7 0x7ca0b7c3cb09a9 0x4ae0958853085a))))) (q (q (q (q (w 0x13e20f9c2bd0cf5 0x175446942438782 0xff41db801684db 0x1c404a808d072e) (w 0x13540d183aa802f 0x72440b82c917e6 0x250c4c58819059e 0x1dbc3b2876d0dc2)) (q (w 0x2361628117184a 0x15820e4c5db0255 0x99a152c4df0a5e 0xb6404a4267858e) (w 0x11e431942c987ce 0xb6625f89a2859f 0xc2e1aa8a930b51 0x2c2123c2470255))) (q (q (w 0xd1c47040b1805a 0xcee2ed832191e2 0xd8646a802d1945 0xe5e000802d11b9) (w 0x238a1d5c2530255 0x2d1409543b18baa 0x157410485c287b7 0x23521f6c6410a5e)) (q (w 0x174c47f43f98baa 0x104e09e88e6881b 0x6ea0f7c1ef11c9 0x21b464f843d086a) (w 0x11e02385c0883b 0xff220ec43d0839 0x93c20e44218772 0x10a622088fe883b)))) (q (q (q (w 0x29b409d442b8bb6 0x2a0c4d7443f94aa 0xece1d98be8888f 0x11463dd802d0f79) (w 0x11561a084c1084d 0x11be250898f13e1 0x11c623d84891099 0x23ca029c05301e9)) (q (w 0x96409544758162 0x9ac240c5dd08fb 0x124621e88e284d7 0x128e50d8727171d) (w 0x108a252c1ff1895 0x1a02253c0bb066e 0x22b2256c0b9057e 0x176421444b79286))) (q (q (w 0x10f447288d5005a 0x722214c441086a 0x2c444341c984b2 0x97421e8885086a) (w 0xc7e19f831e8977 0x109219fc5b1012d 0x109620e82350c7a 0x307a251c3d70945)) (q (w 0x189c12c8b9305a6 0x1094190800f0bce 0x137c2988443087a 0xb4e21a81c904be) (w 0xb042938b5b17b5 0xb4c135842903f6 0x10962b7841d0976 0x25a42128bc30fb5)))))))) (q (q (q (q (q (q (q (w 0x1074177823503f6 0x10a425d82d304d6 0xbbc5e144258ade 0x12fe20e82350976) (w 0x12fc3e881170599 0x97c212883307ae 0x12ec169826b083a 0x2afa166c56f0852)) (q (w 0x1f9a212c1e7012a 0x210421289691786 0x16141e283b9059a 0x97c17782350ade) (w 0x12ec169826b083a 0xb362148ba30852 0x1e5a1dcc11708dd 0x1f7437089a10632))) (q (q (w 0x2e5c4a587850722 0x234c1b4856717fe 0x9ac16081c90642 0x2e8c2b784bb05a6) (w 0x137c29881df0852 0x107411a82cd04be 0x9640e9439b8736 0x77c007801b0736)) (q (w 0x97c20e8235086a 0x120429884df059a 0x7543cc41d38886 0x126c36d88c111da) (w 0x2eda0eac99905fa 0x25421281d5033a 0x22642108331008a 0xcbc5cb855d03ba)))) (q (q (q (w 0x3c21e832106d2 0x132c11a844303be 0x9ac16081c904be 0xde425d841d05a6) (w 0x14c426f81d306e6 0x10d42148ba30ade 0x1d4174810e808b 0x3d40308866821f)) (q (w 0x5418b40f5821e 0x221c14487bc802b 0x7c00d83cc833b 0x3dc02d83fe803f) (w 0xd6207bc00f07aa 0x7262c2858705aa 0x520e9cb830521 0x1b844f540158036))) (q (q (w 0x75659884d28037 0x100c303844f003d 0x7a0eec5e70c4e 0x7a0efc47b0912) (w 0x54a12cc4770906 0xadc0f9415382a2 0x174c2ea83ea83e7 0xb362628aa684d7)) (q (w 0xbda169c4c50aa5 0x23218bc6af0e9a 0xc3430f408d8942 0x117c109430d8b16) (w 0xcbe24c816e8427 0xfba113c2270255 0x446c435985ce 0x94c0c34369922e))))) (q (q (q (q (w 0x190409341878002 0x94e05c825a824f 0x26f403180931421 0x18fc63f83c3109a) (w 0x35c359880b07f6 0x175c22b812a8127 0x3241e1863b11be 0x4aa1b9c0d70d66)) (q (w 0x1dc21bcc06307c6 0xb243c7439b8c76 0x1acc4058c6701f2 0x213403b82ad01ae) (w 0x13741cd812b06f2 0xde61f886ce8593 0x12d400f80631341 0xde4164c2c906f2))) (q (q (w 0xdca1cdc0d70d66 0x4ac1cd8aeb09b6 0x1acc09582ad0f1e 0xdcc164439b81ae) (w 0xde2164c0d70d66 0xb2603882c906a6 0x17a406580f70275 0xf9c1fb84d906f2)) (q (w 0x24c06b86b307e2 0x175c1cd40938592 0x1acc26e863b11be 0x234a049c09301ae) (w 0x8b404984b11322 0x4aa049c4cb0736 0x8cc09540cb8552 0x8ce12a812a81ef)))) (q (q (q (w 0x4aa12ac22d0561 0xa640954225844a 0xa6e14d812a8533 0x4aa0a1c1430255) (w 0x8b41304147828e 0x526116814884c3 0x4aa118c2310255 0xaac09542a9855a)) (q (w 0xab6521812a8557 0x4aa158ca010255 0x2c6409540a38146 0xd4e592812a8593) (w 0x4aa1b9c81d0255 0x179409543799102 0xf0e575812a8737 0x4aa1e2c9850255))) (q (q (w 0x2b409543cd90ce 0xf56208812a815b 0x4aa03dc07b0255 0x8b44c8414f829e) (w 0xfe01f812a87c7 0x4aa116c22d0539 0x40c095429d86c6 0x36006812a8207)) (q (w 0x4aa152c2a50255 0x72409540f581ea 0x237c02288d68257 0x5e453c835a8393) (w 0x11e4242801e86b7 0x1f7401687de86c7 0x72401688e687cf 0x17bc11285d087d7)))))) (q (q (q (q (q (w 0xab454483cc87e3 0x89414c80f687ef 0xffe39a8ada8533 0xab2201c24710f1) (w 0x237a07ac0f5021e 0x147c613410f8882 0xa8c3ee441182a2 0xad416082bf11c6)) (q (w 0xa8c0c388848547 0x2bbc16a899a830f 0x10762eb83aa8547 0x18dc405808311c1) (w 0x1872041c5d311ba 0xd1a210c5ed0972 0xa0c3404347805a 0x77c0b98a10884b))) (q (q (w 0x10a62f386030c0a 0x760ff811f0039 0x1f62221c5dd149d 0x110c477444f8ae2) (w 0x1bac19380208887 0x1ef2010c11d1152 0x110c23e4457823a 0x11be2e9844391de)) (q (w 0x23c2113c22706bd 0x67613a819d041e 0xe21afc5d7048d 0x5160a284ed0382) (w 0x257223bc1eb18f5 0xf74406447988c2 0x101c20280148943 0x10360f7840c802b)))) (q (q (q (w 0x12c60a58151194d 0x179c3f4862d12f9 0x3a4015822e896b 0xb92015c6890d7e) (w 0x202074c5e70c32 0x50c07b40818c6a 0x2f61ec80bc85cb 0x20da25dc48516b9)) (q (w 0x1092135c26b085a 0x210a212c2bf0172 0xd94135c26b087a 0xd94240884286cb) (w 0x25a135c26b106a 0x176c1a34365806a 0xd41cc80528903 0x2e744774053891e))) (q (q (w 0x9741bf4399919a 0x123e21c85d70862 0xeaa25fc43911bd 0x4ac209448f891e) (w 0x104431f83fb0b7e 0x7ec179839712a6 0x440585f103ce 0x4ae247802d01be)) (q (w 0x1b3400081870475 0x8ee01682d10ede 0x11441cd81c711b9 0x26ba08cc02d0232) (w 0xebc226835d07a6 0xa8c32c88e30062 0x38c06c828704f2 0xbe446e82750d8a))))) (q (q (q (q (w 0x104c0a682370252 0x5ec61d8179025e 0xda40008235000a 0x1d9c3b285290be2) (w 0x1bdc3b786ab0dc2 0xb406f82d10eda 0x8ec05d80b5091e 0x3642eb812a81b3)) (q (w 0xf9c016809308a2 0x24e000823b0172 0x24c3cb85d70231 0x1aac29480010bbe) (w 0x1d6c3b686f70ede 0xb406f82d10ed6 0xcd45f34093891e 0x170c2b7852f0826))) (q (q (w 0x1e5c31f83fb0b7e 0x7ec0fc839712a6 0x14a400085f103ce 0x37c16887650e6a) (w 0x61a06cc48f005a 0x20fa08cc02d0002 0x48c3628287029a 0xf8c34c8691014e)) (q (w 0xa8c32c865511c6 0x104c028804f009a 0xbe4208809304ea 0x36408c8c1b05fa) (w 0x1d9437086cd0d56 0x1429482d10ede 0xda400084cb046a 0x123c01680df0be2)))) (q (q (q (w 0x9ac2eb8232809b 0x1092026c04d0127 0xdd436b40a78226 0x33431486e281b3) (w 0x48e26f85128233 0x722095c05105e1 0x5e6278804519e6 0x61e471802d11e5)) (q (w 0x95211bc5d510d9 0x6640ee801f14a2 0x337c2d083ef031e 0x189c2f3804503ae) (w 0x7762ef844283af 0x77411dc26d11dd 0x176400642558872 0xbc62ea88fc8547))) (q (q (w 0x289a1bac42d06a1 0x83c006439b8512 0xf5c4c78a0e87a7 0xf8e08b891f03f6) (w 0x150c0f389750f45 0x1ccc3e386e1141e 0xf4c2328c110736 0x100c08b82bf07c6)) (q (w 0x1fa416c84931126 0x8cc13542d98986 0x1d1a16cc2d90737 0xdd422143e387d2) (w 0x2b8c17e437587a6 0x9ac04e81fb17b6 0x1cb437082330eb6 0x247c1eb84d70e66))))))) (q (q (q (q (q (q (w 0x26841c9848a87a7 0x3d403083f70192 0x1e8c64b83bb1776 0xf4c08e811f0f8e) (w 0xf42f884650c9a 0x23f446f82d91126 0x10c56180f681eb 0x109c02480610b9e)) (q (w 0x4441a18173188e 0x102411980710e8e 0x1f1c3f487a3043e 0xf408e8117023e) (w 0x26ca01ec5e71126 0x27408881fb056a 0x10e119807104d6 0x330422e84630e41))) (q (q (w 0x1d7a00ec01d026e 0x15bc04387d90cee 0xad4088862500da 0x9ac04e8051003a) (w 0x8cc0ff83d70c1a 0x224c00580430f46 0x179c48f83d71226 0xdd407a800d007a)) (q (w 0x270421688df05b2 0x110c21888fd0866 0x26ca00ec7e90756 0x8cc135809d03f6) (w 0x179c01e801d057e 0x247c1eb80f5001a 0xb64123887906ea 0x10b44e088fd11be)))) (q (q (q (w 0x224c22184310866 0x2e141e6401d8756 0x22d201ecd1706f2 0x12743ee4043950e) (w 0x544517404991aa 0xaec0f886b680db 0x1bac56582fb05fe 0x47408b87a8810f)) (q (w 0x3d62e9800c813b 0x4de43780010375 0x11c2119cad30c11 0xd1c1b442bb890e) (w 0xd0e20983ea85b3 0x53a1b4c01307d9 0x152c078414f8876 0xdd628d847681e3))) (q (q (w 0xfa15cc0450571 0x12640f4403f808a 0x816022820483d3 0x1292015c0a90055) (w 0x4c21443d387ba 0xe099800287bb 0x9aa017c527005d 0x834135425f84be)) (q (w 0x4e609c826a841b 0x9aa10bc21704d5 0x14d413543e78a82 0x86610c826a87d7) (w 0x9aa101c20304d5 0x56c135424d849a 0x4fe09f826a82b7 0x5920c2c18504d5))))) (q (q (q (q (w 0x5a40b1416582d2 0x59e0b4816682c7 0x151a0a4c1690291 0x5a4130426b82d2) (w 0x71e2ce81c682d3 0x7ba130c1d902c5 0x25a0f7c419009a 0x8121f6c05d041a)) (q (w 0x240a1f7c2e90b22 0x2d8a1fbc913008a 0x23f448f81a907ae 0x1a0c50743fb85de) (w 0x104615f81fb185a 0x59a213c629127d 0x445f416780e2 0x137c09f8a668853))) (q (q (w 0x33ac09d413f87d6 0x43408880c5018e 0xd8621e8360889b 0x137c29783e9008d) (w 0x23f420c840c808f 0x30dc11c436186c2 0xe4c18641f183e2 0x158c68386030562)) (q (w 0x11cc00f42398bce 0x123c442430d88fe 0xa5618682948727 0x40a186c7ef078d) (w 0x59a206c55d048e 0xd84472416780ea 0x68e0d1829288bb 0x6a426182a90f51)))) (q (q (q (w 0x15bc2aa845b0c4a 0xbcc5ed85ab01aa 0x1dac3ad85df056a 0x35608e83d70bce) (w 0x4960928055003d 0x7a149c239003d 0xb5406642f380ee 0x12e423d830c85ab)) (q (w 0xbb42138c95003e 0xb4c00f430d8c52 0x173407b405580aa 0x474033446389d2) (w 0x70c1ca83fc80cf 0x70e0308097048a 0x18a411c8421003d 0x47405b423985da))) (q (q (w 0x18ac577829485db 0x1e4c1494295895e 0x126426a42938c6a 0x19c03580b3079e) (w 0x1344bd4067823a 0x1ae255817c809b 0x2ce1bd84f30305 0x1692089c1131755)) (q (w 0x15bc3a287d9070a 0x8a42e7829c82fb 0x4bc14c41838682 0x52c0ec819f02ea) (w 0xf340c1801e8533 0x18920c1c409043e 0xc9c15a81f302fa 0x77a0bec1fb05fa)))))) (q (q (q (q (q (w 0xac40c1429d9676 0xb9606582e48307 0x4021a0c633003d 0x10cc45f41018baa) (w 0x134413a886907ae 0x1dac3ad876d1316 0x7ec29285e10bce 0xdee2ea809311ba)) (q (w 0x235c0a8837503a5 0x311c2f181830342 0x1541eb80d505d2 0xaa4219821f117e) (w 0x1e5c1bd811d0f76 0x1d6c507818b0fba 0x1dac37086cd1316 0x4c2f0876f0eda))) (q (q (w 0xbbc080852511b2 0x179c04988dd03f6 0x175446a85d711c2 0x18742e482e481ab) (w 0x3562e980d48307 0x175406a841d1109 0x544547899281ab 0x15bc0f088d70562)) (q (w 0x65c0d3829503f6 0x4c470862b0726 0x4042ea88dd0a4a 0x174c2eb80d50126) (w 0x40625e801e81ab 0x62461083891819 0x154432a83d716f2 0x54c61d8bb1004e)))) (q (q (q (w 0x1b340fd81510cd6 0x1d94499876f0d56 0x1dac3ad876d0dee 0x1112013c5250bc2) (w 0x65e06a85df069a 0x22fc18f82bb0681 0x87c01388d7032e 0x19c3ee87bb0552)) (q (w 0x1e5c1af886d141e 0x236447085e70316 0x7ec46a88d3113a 0x1db44c5876f0dc2) (w 0x22142f0876b0eb6 0x149406a85d70756 0x174c04985d511ba 0x2944259806a804f))) (q (q (w 0x9c31580130742 0x7ec08987bb0bce 0x24c46e85250726 0x175401381950fba) (w 0x1344364067848e 0x132c06a88d300ce 0x175447085d5004e 0x7cc34a40278ba6)) (q (w 0x2f5c0d68260809b 0x8e42c582b080cf 0x12e415c406b841e 0x40c2af801f0bda) (w 0x1be2c1806f00ce 0x1f743dd82b50135 0x2bdc18682c915f6 0x9c55180130c52))))) (q (q (q (q (w 0x1dbc37085d510da 0x33447040d58bc2 0x174c22d85d5004e 0x124c5a5811709a6) (w 0x17843b6898b01aa 0x3562ea88d50c1a 0x2a8c57a856f09f5 0x40e04985e1004e)) (q (w 0x40c5a582bf05d5 0x24c2ea860d0bc2 0x3562ea88d701aa 0x2fcc0598b6b07bd) (w 0x45c5c7892d0a86 0x200c3ee8049056a 0x4c3148af70592 0x235446c80270b3a))) (q (q (w 0x1b842ea88d311ae 0x1d9439a89330ede 0x3542f0876d1316 0x17544368aa30126) (w 0x238401b85e08093 0x40201bc0270baa 0x45c3dd87dd084e 0x4c66f8037023a)) (q (w 0x175447086290926 0x3bc5cd4037804e 0x15943ee8797171e 0x186c4e282e70a86) (w 0x18a400982b505be 0x9c47080370167 0x262c3b786e10baa 0x174c04985e10eda)))) (q (q (q (w 0x234c46a886d0092 0x7a01bc0d50baa 0x8941398d0701a2 0xf6c1588c471606) (w 0x18a45dc85d706a6 0x1f7401380130bce 0x17843b280371436 0x2a8c2ea80d511a6)) (q (w 0x4c2eb814e806f 0x2de445f8aa3004e 0x17843b280370926 0x175446b80d511a6) (w 0x26c18687ba806f 0xb9c05987dd11a6 0x1ec3f989f9056a 0x2a8c2c180130c52))) (q (q (w 0x9c01b876d1316 0x17843b786e111aa 0x175443685d50126 0x234c11c806e8093) (w 0x160c2ea82ef0026 0x12411a8027006e 0x2a8a037c5d70126 0x1bc50d87dd07aa)) (q (w 0x4c2f087650bae 0x12401b85d5004e 0xa4c25582c8806f 0x9c00985d71546) (w 0x1262ea886d006e 0x30b415a808105a9 0x1b342ea80270126 0x1be2ea88e10ede))))))))) (q (q (q (q (q (q (q (q (w 0x235c02c85d70525 0x175400988e100de 0x1242f08027006e 0x1fcc55140378ba6) (w 0x235c013835f00ce 0x175404980370a3e 0xdc0418884806f 0x9e013859d0baa)) (q (w 0x175c07a4037885a 0x1ecc08a87d68093 0x31e44714059813a 0x25d4179809480df) (w 0x2061f4801e80f7 0x1ee10c897500f6 0x9d417a80850c15 0x2161eb844e8107))) (q (q (w 0x2ba049c0130445 0x113204dc57903d6 0x4c02d8061188e 0xf2c2bd8946813b) (w 0x276400f40b3893e 0x170c2dd85c50b1a 0x177421688de81ab 0x4062c7820481eb)) (q (w 0x36614180d90371 0x40e0fd83d70771 0x9d4396875b07f5 0x149c265897709aa) (w 0x67a089c91f07ae 0xfbc32b8a110e1a 0x3d20a7c0130bce 0x63c63340f5886a)))) (q (q (q (w 0x157406a418b8026 0x6404740d5927a 0x80c63240198486 0xf9c2f480d4831f) (w 0x1c1708217127a 0xc419140d58026 0x65612588788063 0x65e35386f506b5)) (q (w 0xf9c2ae8b430cc5 0xbbc003821701aa 0x69e0098a9c81ab 0xe320d6cb1d0e8d) (w 0xd8c07d41d38876 0x4c134808b00ee 0x3ee009819e8117 0x28b20cfc01312ad))) (q (q (w 0x4c50841e18026 0x85e00982ac83e7 0xac2111c013158d 0x4c10842398026) (w 0x90e00983788423 0xb72130c0131779 0x4c1d142698026 0xa4e0098ce484e7)) (q (w 0x320214ac01318f9 0x4c64a42ad8026 0xae60098cda8563 0xb82164c01307c9) (w 0x4c63342d58026 0x6d600981b485bb 0xea16fc0130751 0x4c623403b8026))))) (q (q (q (q (w 0xbae009831085c3 0x6c2104c0130411 0x4c1e341b18026 0x3be00980ee85e7) (w 0x3a217ac0130649 0x4c01440e98026 0xf6009803c8053 0xa62186c0131605)) (q (w 0x4c03542998026 0xb2c06e809a8027 0x26e331812680d7 0x25402d83b5069d) (w 0x28640d580c50f6e 0x130403b85530216 0x3762ae8b64818b 0x63c0f982af01f5))) (q (q (w 0x83409c81c2855f 0x16c0c782af03e6 0x27d43ad81c6831f 0x1ccc395872d0d56) (w 0x1cb42b781968387 0x14408f825716fe 0x65e0fd852707ae 0x6e20f9c56905c1)) (q (w 0x93c43b42cb8506 0xc7e02283e08623 0x442191c24f10d5 0x11a4223416782ce) (w 0xd72192c49b08be 0x1aac4fa817b0062 0xd062d487610eb2 0xa21a7c66705fd)))) (q (q (q (w 0xac44b640299922 0x3d421d837e8563 0x23bc4e8892686a7 0xd6e46683d701ea) (w 0x23bc249849d0969 0xae466f435d81ea 0x78c48482c90cc6 0x224c1ad862d06ba)) (q (w 0x3d4477892506fe 0x3020f1c91f119a 0x196432980db0896 0x3060c686b50d0a) (w 0x36e4f383c119a9 0x281c62689110141 0x302050c9331286 0x2f4c3888661058e))) (q (q (w 0x4cc05087270336 0x286035849b0262 0x28411789cd0d79 0x8ba060c49b066e) (w 0x1b3436089a70142 0x126c06084230e32 0xb740af88f88143 0x3843e382a7087e)) (q (w 0x71c0cd87a308b6 0x1a8c37787270eae 0xcc437c80c18a4e 0x21e4050825b1212) (w 0x23bc49280ff0496 0x386459891301ea 0x198406082b501b5 0x242407084231266)))))) (q (q (q (q (q (w 0x28424d860d04b6 0x132c07f824b10f2 0x3d44778925119a 0x28648f88b31226) (w 0x249c4bf82db0dd9 0x21e412d89090142 0x24941bf88930496 0x78c07a88ef119a)) (q (w 0x252c0ca40a1929a 0x4543e38b9f124e 0x224c0f180a10fd2 0x3d4492837f11de) (w 0x3d4492837f0876 0xdfc06a88928143 0x105416a40c181ea 0x305c29785bb0b0e))) (q (q (w 0x35648482090aba 0x3d4477837f126a 0x23bc24d8195119a 0xe62070c35301ea) (w 0x1b2c50e843b06ba 0x2424125887915ba 0x304070892704e6 0x24941bf80a1000e)) (q (w 0x2862ed889301ea 0x233419a8baf0329 0x2e92070c0f511de 0x4ce19a852116f2) (w 0x233429381c30671 0x63607a88ef0936 0x190c0b1834b0245 0x48e06d801713ca)))) (q (q (q (w 0x6d42aa845b148d 0xc1c18485eb0c0a 0x132c09181e70422 0x149c1eb89250496) (w 0x23bc49382411212 0x1dea091c8cd123e 0x2544a18605076a 0x91403b87270382)) (q (w 0x2dd422d86630336 0xc04181801702c6 0xad416b8305033e 0x1f1c0c687a30246) (w 0x2e43f4894d0996 0x224c050824b10f2 0x904484892506fe 0x247c07a88ef124e))) (q (q (w 0x141c3984123919a 0x194411986e50aaa 0xce0118033065a 0x1a62b3856900d1) (w 0x1bc41c582670399 0x24c43fc87310342 0x1a40fa88050636 0x22cc3d180510066)) (q (w 0x149c1a380bb016a 0x3f4466894d00d6 0x23bc05080f9017e 0xdfc2438893054e) (w 0xb720b1c92501ea 0x24540bd418d93ca 0x1ca436686ab04ce 0x1440fe819b0e66))))) (q (q (q (q (w 0x244c45987a302c6 0x233429380bb016a 0x21e407c80bf129a 0xa9c47780a10496) (w 0x3d41bf84871126 0xb5c4f240bf924a 0x2fc045c08b05ba 0x1fa42658123090e)) (q (w 0x28412588790172 0x24941bf889311de 0x2fe493891f01ea 0x18b410086a90775) (w 0x2e43f480bf0247 0x224c050824b10f2 0x3d4477892506fe 0x1c9c5bc80d4817f))) (q (q (w 0x3d4477892506fe 0x27941114163919a 0x32fa0bdc21b167a 0x67c04d819587d2) (w 0x1e8c10d837f02f6 0x249c24d8163025a 0x1f1c26588ef119a 0x3d4492837f05be)) (q (w 0x198c5dc82d48137 0x26c10381cb1922 0x2e43f480bf000e 0x284449824b10f2) (w 0x3d4477892506fe 0x3d4492837f0876 0x28606783128137 0x4ca04dc5db0135)))) (q (q (q (w 0x27da05fc3d900a2 0x1ae2067c3350a42 0x1b1c2358461052e 0x68c147412d81c6) (w 0x1c54330875b058e 0x244c459812d083e 0x149c1eb849b0136 0x21e448f894d00d6)) (q (w 0x23bc46688930496 0x1a340cd892701ea 0x249c48f80f511de 0x17d4192412d919a) (w 0x4b62ed812c8267 0x135435c83af0e4d 0x38c363846b08c2 0x1e8a071c3d70936))) (q (q (w 0x237c4598a550066 0xc6c402403388b6 0x1440fe81f5005e 0x2332017c7a300d2) (w 0x26c13a80fd0066 0x1f44e5403388b6 0x98c18980db13fa 0x182c6658805060a)) (q (w 0x126c034802f03ea 0xcc09d80fd059e 0x4b405a80bb124a 0x1ac07187c714da) (w 0x116c4598913123e 0x132c4a6894b0fd2 0x2c446f809b04ea 0x2334449824b10f2))))))) (q (q (q (q (q (q (w 0x22c49380f511de 0x22cc22d80e30f8e 0x2c446f809b1226 0x1ac265894b0fd2) (w 0x23344a68927123e 0x23bc449824b10f2 0x5da017c92501ea 0x1ad40018659009e)) (q (w 0x250c3ad89110346 0x1c9c39686cd0d56 0xf5c24d819b0e66 0x2ec05a806b0a4e) (w 0x4cc2bb83b28007 0xbc13f828d0bea 0xf5c293812d0006 0x26c48988b3123e))) (q (q (w 0x3d44778927119a 0x224c1258879129a 0xb540cf848c8007 0xda430b402f824e) (w 0x23bc59e83e9056a 0x2fc06a403381ea 0xbc33180330f46 0x126c04d8275000e)) (q (w 0x1fa446680b111be 0x253412588791296 0x224c07a88ef124e 0xdfa001c1a50006) (w 0x3c2003c0f50246 0x24d45248a4503d6 0x1fa424e80b9022a 0x116c4a68527000e)))) (q (q (q (w 0x23bc573855512c2 0x1f1c145827d074a 0xe7c0d78879173e 0x26c13a860d12fe) (w 0x224c49280f506fe 0x233448f83d70006 0x242405c80e0800f 0x72c13980c10fd2)) (q (w 0xe7c0d78879000e 0x23bc492897f06fe 0x26c13a889301ea 0xe2ed80030c1a) (w 0x1e6398a550085 0xa017c36316b9 0x263c165400383a6 0x31cc09d4033823a))) (q (q (w 0x2a141da83b711f2 0x63c101815b012a 0x121c0b482dd00ea 0x1fa43d180330f8e) (w 0xf5c2518cc11212 0x8d424d88cd0482 0x24941bf89270582 0xbbc48f80f511de)) (q (w 0xdfc21d84cb0006 0x362021c0f5124a 0x289405e406b8936 0x941ab407d823e) (w 0x2de435e86ef045e 0x14b45024025866a 0x288c0ab86a10e86 0x9448485110662))))) (q (q (q (q (w 0xc6c1f38185025e 0x7641e48405082e 0x71468b807b0242 0x86416e818d0332) (w 0x8d424d807d0f46 0x10c2ce83470582 0x121c40480bb016a 0x1ac3e3892506fe)) (q (w 0x132c4a587e9119a 0xc17780f511de 0x7b434d4025924e 0x1b345bc82fd13c2) (w 0x2f439987270dc2 0xb3c03d87a3023e 0x9413a828104ee 0x2ec02182c10936))) (q (q (w 0x1f1c492837f1012 0x1fa448988cd00d6 0xc07a88ef1296 0x5240944025924e) (w 0xbbc0b480248087 0xdfc21d8003046a 0x962ed80f5124a 0x47414189770499)) (q (w 0x164c263407d8936 0xab44bc810908a6 0x1e8c06d815d00ea 0x6fc08f8269052a) (w 0x126c24380930226 0x90448482ef0c96 0x247c49381030fd2 0xdfc46684cb11de)))) (q (q (q (w 0x1f1c12685db124a 0x249c001891f00fa 0x23bc466802510f2 0x93443c407d81ea) (w 0x33a049c0250117 0x233204dc05107b2 0x249c07a88ef074e 0x22c4197836c816b)) (q (w 0x1b5c39380871692 0x263411f40bf823a 0xcbc18b40c1817a 0x47424d8b491162) (w 0x2822067c0bf1286 0x1d5424d82f70666 0x1b844998943010e 0x2fc05a80cf0e66))) (q (q (w 0x22cc489807d0b3a 0xc08e88cd0126 0x21e07a88ef124e 0xd8a050c0a1082d) (w 0x25d40d640b59682 0x2fe187822d042a 0x2fa067c48705b9 0x2d600182ef016a)) (q (w 0x9a407d80710e3d 0x2d402d8061116a 0x237c53b8221019e 0x3043f487a30162) (w 0x21e4493849b165a 0x3d447788cd004a 0xc049807d0996 0x19e202dc0870f8e)))))) (q (q (q (q (q (w 0xf6408f80bd03f2 0x3f43d1805700a2 0x7e41dc403b8076 0x184021405787b2) (w 0x15c3d18a5501fa 0x249c24d803b0fd2 0x1f4466802510f2 0x121c47782750126)) (q (w 0x16c142892506fe 0x21c3e380f50006 0x10e08f809a8077 0x33c07782e313c9) (w 0xdfc24380f9018e 0x7944f6881680c3 0x1c9c0208b8f0706 0x45c1628bd90166))) (q (q (w 0x10c3d180610fd2 0x24941a3803b1212 0x1f1c02d8275050a 0x233403e8093010e) (w 0xc26589131166 0x3d447789270936 0x960e9802510f2 0xfac26f89d70b4d)) (q (w 0xc40c4890918ee 0x303435786e70e9a 0x262c1178b49025e 0x24dc35f89f50eb6) (w 0x1b6436d86dd0dbe 0x22cc0ff82ff0dae 0x474012860d1226 0x125400188790506)))) (q (q (q (w 0xf6407a88ef0932 0x6c3994031919a 0x116c3318257020a 0x195200dc62905d6) (w 0x39c60680890096 0x19d44c584a11692 0x29405486dd0dbe 0x247c0ff803105fe)) (q (w 0x9448988b30036 0xa0c08e80f511de 0xf64249840f0006 0xb82018c1a5119a) (w 0x1c400b8111041a 0x237c09f8908802f 0xee07a88ef0902 0x91401c832b07f9))) (q (q (w 0x8341f6805d0272 0xe41708cb08073 0x1e8c2f3803b09e2 0x132c01284930062) (w 0x3d4477848111be 0x43433180a08073 0xd5a01dc4070aa6 0x195418d80a91992)) (q (w 0x2d2422d8c0d082e 0x1afc4fa898b09ae 0x106c36c86db0dbe 0xad434082fb0176) (w 0x22d404c84070076 0x247c1eb80170072 0x132c01289131166 0x124c141811d01ae))))) (q (q (q (q (w 0x120446f80310f46 0x23bc466800310f2 0x654331401781ea 0x9400b821905d6) (w 0x237c01887a30926 0x5e07a88ef0902 0x1d1c03a80d101f5 0xc62a98111021a)) (q (w 0x3b200bc0170349 0x8bc09a80c308c2 0x1ac4054802b0d2e 0xaf415b81f70cb2) (w 0xbfc62684a70d0e 0x1a2c49980091152 0x1ca439386e10d82 0x4741eb84d50e66))) (q (q (w 0xad4082402b8506 0xbac22d8663144e 0x69431482071922 0x5c0158039923e) (w 0x47401289131166 0x120446f80ff0506 0x23bc466800310f2 0x54c63b401781ea)) (q (w 0x1abc205874d0262 0x1d6c4c580af1692 0x5041a789370d4a 0x1b5c36d86dd0dbe) (w 0xf5c44d81fb0a4e 0x25201dc283023a 0xc341f48077042a 0x6c17587a30cc6)))) (q (q (q (w 0x69400dc8df0c52 0x125424c803b123e 0x183448988b30926 0x1204141811d004a) (w 0x3d447788cd10f2 0xe2020c003002e 0x5c020803992ee 0x2334012848111be)) (q (w 0xa0c08e80f511de 0x179c4a840178006 0x5043ad8925015e 0xf5c44d81fb0dba) (w 0xcfc5344041823a 0xc40f0805f07e6 0xb9c088807505e6 0xd642d78a5c8087))) (q (q (w 0x85402e80d3012e 0x43400880430326 0xb0c0b3401185ce 0x4409d822b0f6a) (w 0x1e8c169811100e2 0x6c492846d04a2 0x47406b8041123e 0x5c126848105ce)) (q (w 0x233400180250506 0xe2008c0f511de 0x120446f80110926 0x23340128017049a) (w 0xa0c08e80f511de 0x29c04540118006 0x23bc00180110fd2 0x11b44c4401781ea)))))))) (q (q (q (q (q (q (w 0x1624331401b823a 0x18a42f382eb0c3a 0x3a422d8a268073 0x249408c8039056a) (w 0x120448f88df0bb6 0x29c43c801712ee 0xa0c00887e9093a 0x23340018025023a)) (q (w 0x1d1a008c0f511de 0x7fc1c087a305a6 0x22cc00482ff0d72 0x40448440099226) (w 0xe041c387470312 0x27d44c584d70302 0x244c45986db0dbe 0x124c48f83d70996))) (q (q (w 0xc5200bc499092a 0x3c09f807f0b2a 0x1a43a38401052a 0x3f410f8007037e) (w 0x5c0048275125e 0x126424a84cb05de 0x1164243802d0be2 0x233425187e90926)) (q (w 0x179c477891f0006 0x1f1c07a837f004a 0x6fc17a40078022 0x179c00382e105d2) (w 0x1fa4012837f090e 0x247c00188cd0946 0x443e380f511de 0xaba003c879034a)))) (q (q (q (w 0xdfc243818b013a 0x128c3f481a50013 0x1f1c477891f119a 0xc07a80250022) (w 0x124c003811f0f46 0x1a2003c00310f2 0x30dc07e86590046 0x330413a8281125e)) (q (w 0x244c45987a307a6 0x129c626891f0006 0x179c24388ef119a 0x1f1c07a837f004a) (w 0x18c157400f8022 0x26004818b1922 0x941bf8487001e 0x233443c84a30fd2))) (q (q (w 0x3d4477891f0006 0x69400380110f8e 0xf5c26a87271266 0x1e00388cd123e) (w 0x6941bf84870011 0x1fa4003811f0f46 0xc01288790946 0x1f1c07a88ef119a)) (q (w 0x1e126891f0022 0xc00382ef02d1 0x1fa40a789708013 0x121c2658493093a) (w 0xe444e3400f8bce 0x18c0e8808f0f6a 0xb3403a805514f6 0x1e8c3f480cf05ce))))) (q (q (q (q (w 0x3c089811f022e 0xdfc24385e70012 0x23bc466802505de 0x443e384cb01ea) (w 0x1e0d28003000e 0x9d401484ad0fd1 0xdfc243820712da 0x1f1c00381a511de)) (q (w 0x21e407a80250022 0x1cc0d940098006 0x1f1c477802500f6 0x1e8c07a80070022) (w 0x2408b87e9023e 0xc17781690006 0x69424382b08007 0x1c00887c7004a))) (q (q (w 0xe3421d838d0006 0x23bc24084be8007 0xe00188fd01ea 0x1e290833500d9) (w 0x1f043e582410f71 0x90444140098f8a 0x97a007c8911116 0x4624a84990076)) (q (w 0x9041eb80331999 0x110c24d8003008a 0x1ac188401781ea 0x974022800f002e) (w 0x5e07a84430006 0x225c48d800b0021 0x25dc015401184ba 0x246c00584250022)))) (q (q (q (w 0x99412e88970506 0x11400480171246 0x4607a84430006 0x110a007c00f112d) (w 0x234419180f500d6 0x974007811d0022 0x11407a84430012 0x3d422183610006)) (q (w 0x3d421e83428013 0x2ce2007c003008a 0x30b41fa86cb08b6 0x1f5c0eb82b505c2) (w 0x189c4a6825b0172 0xc07a81dd04ba 0x15bc124825e8023 0x5e2d08beb056a))) (q (q (w 0x5c249897704bd 0x240088283002f 0x5a008c3d70006 0x97400888651442) (w 0x46004800f0006 0x75c15a870f05f5 0xa0c212825f0fce 0x3c00888771122)) (q (w 0x3d40ee825d0012 0x6f4122400f8006 0x15a412c8b4f0362 0x1e440eb82e107ea) (w 0x47408d8059110a 0xb40048627001e 0xc07a81dd04ba 0x15bc4a78258801f)))))) (q (q (q (q (q (w 0x54417081db07ea 0x97c3d481d703f6 0x1ecc3d883350946 0x3c22887c50f82) (w 0x24313824f04ba 0xc02280f503ba 0x1b5c33481d6801f 0x97c44d87db02a2)) (q (w 0x220c141811d084a 0x21ac46288cb0f72 0x11412e824f001e 0xc07a81dd0012) (w 0xdc2007c0f508ba 0x974532401181ea 0x8e12f8002802f 0x87424a84990075))) (q (q (w 0xa0c01181fb12ee 0x11418f8519002e 0x5a012c60d0006 0x140048025023a) (w 0xdf4001800f0022 0x93c0078a6b001e 0x176c3e440098006 0xdda004c00f0012)) (q (w 0x10aa004c009001e 0x260048003001e 0x3e00180f503b9 0x241a3834d12b1) (w 0x9744424009801e 0x262ed80088023 0x2600484410005 0x4400bc43d0005)))) (q (q (q (w 0xc0ee8347004b 0x7cc0eb402981ea 0x61c3ee862707ba 0x277c011833d0822) (w 0x5c470834311aa 0x7741a38009008a 0xa417780f50006 0xc0ee834717f2)) (q (w 0x176c001844101ea 0x13d415d82928013 0x2c4007402981d6 0x960128002801f) (w 0x11446b8d2113bd 0x940118003002e 0xa015c0f50886 0x235a015c02b0922))) (q (q (w 0xb60018045087a 0x245f58afd15f5 0xac249833b0006 0xb401183350a42) (w 0x110c001801713be 0x2e443dd403381ea 0x18bc066802908b6 0xcc5bc87270676)) (q (w 0x5c4ef82530fba 0xac0118025005a 0x3d422180090006 0x10dc001400992b2) (w 0x43c00480f508ba 0x3c07a800908ba 0x104c48540038bae 0x3e1c988e08013))))) (q (q (q (w 0x5e3ef80370fd9 0x8e47280371201 0x1ae2012c13710f5 0x2d24458849702de) (w 0xe242fb4029823a 0xae1e8846906aa 0x22fa016c6f30275 0x23a2019c8c1068e)) (q (w 0x10a4460403985b2 0x230401b88d08077 0x10601388e2806f 0x238a021c25508b9) (w 0x7a025c02708ea 0xe6a02ac2cf0976 0x1b1401040598006 0x16e001847c8043))) (q (q (w 0x154a02ec52902fd 0xdac07d849303b2 0x17a42f5873f132e 0x305c11884150c12) (w 0x14bc26f82a50252 0x1f7c3cc805d0012 0x2c160808d0632 0x157402180250072)) (q (w 0x1d944a1876f0dc2 0xeac06f82470bc2 0x10ec207803b0a52 0x10b400680010736) (w 0x98006 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516093015),(1,53),(2,1491011),(3,255041945181172799619887079432),(4,1085484616708489337),(5,67),(6,16912449588),(7,1013426472713093184),(8,136903425425472),(9,1148557009375387700),(10,117112150016204),(11,711638018477965342),(12,8486403103243006738566),(13,37782510954693659789369373),(14,77078171432244124859416628),(15,14631420108),(16,36906484634718120218743161653861130433190816981021),(17,1008875593884500054),(18,963870384137904182),(19,17114497145),(20,8215247437653889348809568935223325),(21,7708127775836175193176282562609212),(22,8191322758109539221636),(23,7859240829636066910353),(24,614085362395664588840530747512),(25,963886881912619080),(26,116561655931021),(27,900789202827526216),(28,117656066662507),(29,9335016381576574042184),(30,77077913267912282096148532),(31,9371986386933435064372),(32,116556689252436),(33,14362083414),(34,2040039),(35,77380144857963513985286289),(36,2064505),(37,117661972283513),(38,262462935697606835859867607044),(41,76170591772478739190423740),(42,7859240820288271917201),(43,38386973769913285627600913),(44,40),(45,249),(46,38387859348741212164513833),(51,9408924972108479905833),(55,9371900838335818244189),(57,1148538315798208669),(64,1085487370991141009),(65,61149680729428819949117457977223651361),(66,7464241205069784993407111455580201),(72,13577312602189103489072),(78,9408839364130859262093),(79,1085481321462112398),(81,968361341596360756),(85,933476915841682148304714448951),(86,42540468493656437207741907895025860660),(89,38387195238936259928244256),(91,4464580493531446640672),(98,345768095220773441267376611782002975318136),(101,103915459944500),(102,140204713058524),(110,1139543211574263965),(111,9335016377178527531072),(119,132503634845841),(121,572010485164548127),(123,103366039732276),(125,12483674284),(129,38387564173814435047350303),(131,38386973832963681350393873),(137,344406966260182092182035269975790447829024),(146,9408807863674694000797),(148,139104396042404),(149,257513593465923039463133675537),(157,9798992004),(158,1139537157682937943),(160,4612122911576070422557),(161,11611185204),(162,124257968693381),(163,11074052148),(169,89464680079549716725309476),(170,38387564200847577683779625),(172,16643711061),(176,9335034403677772824780),(178,1035927981531652137),(181,136351656353846),(185,1148555357825917087),(188,8523350610944776216669),(190,275399525375771354362797125775750491606459893850308637),(191,38387859353261304466300969),(193,77380661366792627768500276),(200,36573843402994766131421215),(203,4685796201497026346650945544593425),(205,106390158108042179981795401),(206,77077913294952021734637629),(209,13577312602188096708653),(211,8117414164831204008093),(212,626472622134718654160500687036),(213,76774980764688875527594126),(217,136353669906519),(219,1044956074124804260),(220,96718751479049958212427805),(221,1139528367697477686),(227,7464738912279246670979978561396753),(228,116556286443604),(231,4685896368825488080928),(234,38387453493361539474243616),(237,2292184663154700393794777030926374),(238,16711860310),(239,139103053660317),(244,31435650370187261385113608),(247,9334597489634342150199),(248,1000349247404609903721594560550),(250,9335178530960543547549),(258,631421964366411451708906930366),(263,140204713058492),(265,4612122917624860950560),(267,103915527053364),(271,1148557006959247517),(274,12550823988),(275,959354142341619764),(276,1148536116573946015),(280,12684927028),(283,116560447348790),(284,139100905914420),(285,136353804877910),(286,136353804877944),(288,4685981958111478079561),(289,77077913128300693647663156),(290,113811265822860),(291,1499188),(300,139103053717710),(303,2039848),(304,9335115471767049961629),(309,9150666052579047833641),(310,117661972242518),(311,1950163646374346784),(312,1153060609002537147),(317,11806479192865621934111),(328,307041168527758110209454997532),(332,6004066187765873623825390940586025),(333,139100906020916),(334,626469599488083186614915088541),(335,959356891120672901),(336,13577884568688433569833),(337,16912130100),(338,132506654711860),(340,139100905775156),(341,139100905906228),(345,132506654974153),(353,9408924972110023606472),(360,206716306792489),(364,68177841971287),(368,140200551743647),(370,97868145991732),(374,36573843403009610880655389),(376,136354475016277),(389,500950147141244817284760284631219472728112),(393,119861063303365),(396,96718751479049957876768785),(400,138552828133500),(403,11806208965891655467037),(407,12986944724889437282336),(414,4685981958109330333737),(416,441024725106299283905487396510387994435592),(417,1139537163924963430),(419,8322211925),(420,4575296993365510701100),(423,279807093712908628154850344992),(424,136353669947512),(432,15033172055),(433,121510330744989),(434,7822356345939727614097),(435,116561118437440),(441,1148557009374912564),(447,1139547059529613432),(455,126034501605920164077404172),(459,1139542655241158743),(461,426024),(462,9335137995815655211208),(469,1581108),(470,33854018585804027250196524),(472,139652204839033),(477,1153061707238965407),(481,1153060607525888052),(482,1153060607123234868),(497,74962293128650168258928760),(503,631421964108125508378056581279),(504,1148542163887808564),(507,8053940326),(508,123159530381408),(511,15237479035874883067945),(513,136347495350324),(516,1139531116677685405),(518,9335137999664616996916),(545,14362280022),(552,1139528367697264668),(554,1040449725517127839),(555,7895909078421643730977),(558,15034138720),(561,1062977068026069044),(567,14362320982),(572,2150175606465101724096830399414301),(574,2039860),(593,34155733464316877956636703),(600,614090199131996715687700930599),(603,1860056472474886199),(605,959379433189515409),(667,1085494517682479270),(673,11806353092076256960529),(704,13503584176538181550126),(753,11806425149670295044137),(803,11806488200064943972400),(815,1878051627853185044),(846,1000352269719158940293994381341),(850,3449129),(853,3547433),(860,14942340130748496445506),(861,14093884482798926438455),(870,3547447),(880,3547457),(883,3252549),(885,11806488200064071442464),(890,3481929),(894,3318111),(895,14610298737421724516418),(902,1139548159443697837),(907,100067437764742),(931,1117012568181407864),(932,4685909895569302077472),(941,3481969),(1019,4464621025928227135520),(1026,138003474981060),(1063,1139540462862303411),(1076,500954135271504611083693451522241779335200),(1082,12986944727638283395101),(1105,512560070679870683213390626860),(1107,4685909893919564873760),(1108,11806353092076257116189),(1112,12987079838376621506589),(1148,891803996355960967),(1160,1720444882952609847),(1166,140203907670214),(1179,3383607),(1185,3383679),(1189,69824827285535),(1210,1085480221950582929),(1213,6443139144),(1221,3514721),(1227,1720444882952658999),(1230,176475777458214),(1232,936836143399403655),(1237,1153060608666992819),(1239,262470492037476332793191841836),(1242,29319919473864323361013792),(1247,13489864790),(1258,6973441252752705765408),(1261,136903425425460),(1264,1396185707835744294),(1274,3449161),(1278,572008833883758630),(1287,11806353092075787255839),(1292,76774980764688875326267534),(1293,1860034479222349855),(1299,29319919527907518889558048),(1307,1139543212446990500),(1316,279807093712985204193264795680),(1334,990895282786115731),(1342,1445708812874547232),(1361,16913170553),(1365,8855473099851636269140),(1367,9445881516149314019487),(1371,999903582626242705),(1384,1080973869852729385),(1391,9150589481488032718968),(1414,108312969494662),(1418,1720444883154100286),(1428,2109531547609381942350203314241544),(1429,2150158270771006118245676664365097),(1433,9335169515514481582200),(1434,1139540462862303419),(1444,12986944719391476154397),(1448,8855446076609772716231),(1449,12987070831177568362525),(1454,990904630581108881),(1456,9445881521099196719263),(1458,1139540462795194525),(1460,12101960372664677203976),(1462,12102005474083973177412),(1470,1661881594988331040),(1491,4612122917624860639254),(1501,1153061707238989983),(1505,8818584112559428124831),(1509,13503584176538181550119),(1529,1585320401457225760),(1530,14295171158),(1547,132506990731460),(1552,111225344855152482161532969),(1553,1071984270166999175),(1554,4685896368825487982624),(1575,882795697455374469),(1577,13909417045358889328681),(1605,3579082729298489434143),(1608,9408956492908697215096),(1615,138550679609398),(1644,99135754568056224505733137),(1675,1085481871150932113),(1676,614084758006532751171282772088),(1680,314467903397401870129397424169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2601304 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x8e412c8aaf0fbd 0x67410780cd0322 0x2447983730c52 0x14a41d580df0086) (w 0xe6c21d840f0076 0x340008247004a 0x115a004c003085a 0xb0432582fd078a)) (q (w 0x17e00184cb0c1a 0x18600182a903e9 0x1bf422480910951 0x47434e87f7016e) (w 0x23cc2f380610f7a 0x283c610855500be 0x1dbc3b586e10eb6 0x14a42ef83d70bc2))) (q (q (w 0x447681fb0076 0x1172000c40f01be 0x24000803b8872 0xe41cd8247004a) (w 0x10b421d800d0756 0x11f446640018006 0x308c58640098006 0xaa41308a6d0b0e)) (q (w 0x1baa012c003090e 0x9e439983ad0dc2 0x75426983a5050e 0x47422d8259144e) (w 0x126c13a81ce8073 0x228a02fc11d0582 0x11ac230828704f2 0x1d240e7874701f6)))) (q (q (q (w 0x17c30485e90bd6 0x943e3811d0072 0xa940948c170652 0x24243f4852f09be) (w 0x15742ce849b0016 0x34841fb894b0582 0xc02c843b0012 0x9600182468013)) (q (w 0xc02d80090805 0xfc08e89b48013 0x9041e289090f8e 0x247c32581fb07ae) (w 0x16421d83ab119a 0x2424d860d0996 0x26001847d0006 0x9646458aaf0fd1))) (q (q (w 0x33443c823908b6 0x249c1238629041e 0xe6001800900b6 0x12ec07e8c910139) (w 0xfe00184870552 0x2924143827908f1 0x2ada02fc11d069e 0x6a4155823905c2)) (q (w 0x233426581130926 0x1f1c08e83ab0876 0x54a031c003007e 0x1aac17e8327009a) (w 0x116c26b87330dc2 0x47402f855500c6 0x15d43d1803f0f8e 0x76c02780510ae6))))) (q (q (q (q (w 0x2c19a8151000e 0xf5c0fd85271226 0x233402c84a30fd2 0x21e401c891f0876) (w 0xc0048927048e 0x15a40b981a68017 0x121c154821f0e8e 0xc2f3807300c2)) (q (w 0xfc42c78014807f 0x159c17080fb040a 0xfbc11c81a90e1a 0x179c26581130926) (w 0x81200ac00309be 0x32442c7873304de 0x116c241825909ae 0xfc3e3811d002a))) (q (q (w 0x128c3f4800b1212 0x7ec1eb824710f2 0xeac466891f124e 0x2426580590876) (w 0x11f400184430072 0x224a004c03b0006 0x10b4000800908fa 0x600183ab001a)) (q (w 0x26001829b04e1 0x2005c5d31125 0x10b423740158ba6 0xc11340398002) (w 0x345c4ba83e28077 0x42c50c81ab0192 0x1545e18046807f 0xc6c5b68510808f)))) (q (q (q (w 0x13ac2c3815f1a2e 0x23340238231042e 0xc29784df0876 0xc0a3829e808f) (w 0xd1425889e0809b 0x13e11a80551786 0xc6c28883c916d1 0x161c0af8d1702e2)) (q (w 0x8c410b82f909d6 0x14bc023804f04ea 0x18342658649046a 0x233416080010be2) (w 0x13409d84df0876 0x3082023c0030076 0xf5c0cd85e30bea 0x1f1c023891f0a4e))) (q (q (w 0x262c6908b531212 0x1b8436689f50eb6 0x1e0c46687e90f46 0x41c3c2877f0f02) (w 0x126c16086bb0ba6 0x2c000843b1296 0x10e41b0400b8002 0xeac02c80390016)) (q (w 0x25d4040400b8006 0xc0398243007a 0x20142c88b608073 0x1541898363042e) (w 0xbf201ec00300e6 0x2fcc13d832f1656 0x45c5d386d70e4e 0x1422e8a1b093a)))))) (q (q (q (q (q (w 0xafc05c8419046a 0x23341d588930872 0xc000843b1226 0x1440fc8006808f) (w 0x2674454400787b2 0x14841ff404f82a2 0xac4d74055866a 0x1b5c3ba86ef064e)) (q (w 0x13c15e82b700aa 0x47400d82130932 0x1e8c01c87c70512 0x142908335000e) (w 0x224c4938913046a 0x44200dc0030756 0x19c16183bd0782 0x400d8909123a))) (q (q (w 0x1fa449388cd046a 0x10ec20c845d008e 0x12ec5a888f88037 0x27410b81651342) (w 0x6da015c0031776 0xbc19484850462 0x4ec0158c91098a 0x9ac3d1804d0076)) (q (w 0x193411a84f1000e 0xf5c0a087c70be2 0x106422e843b119a 0x224c48f81fb0002) (w 0x1602003c0030756 0x1d4c1a08bcb1652 0x117c37f86b90dce 0x47c0cb81e908d2)))) (q (q (q (w 0x149c11a800500a2 0x2b2015c3d703f6 0xdbc262858f0306 0x137c01587a3007a) (w 0x5043e380071212 0x193448f81fb07ae 0x17c4207845d0036 0x10ec46689130002)) (q (w 0x106449383ab1126 0x10e400180470fd2 0x2c02c801517ea 0x1e2b784b68003) (w 0xc00a80010805 0x237a000c00308fa 0x17446b400b8546 0xd4200ac8e3117e))) (q (q (w 0xc000800d0092 0x103400387648037 0x238c45f801505a2 0x1a72003c0030002) (w 0x3ea00ac11d0052 0xa942c38231166a 0x41ce840d0252 0x1a015c0030aba)) (q (w 0x1bac01040078baa 0x4740148b491162 0x10cc00382368043 0x9143d140078002) (w 0xc6c01a86f519b2 0x13b42da8b330d92 0x26ac42789e1146e 0x157415480f70b9a))))) (q (q (q (q (w 0xbe0018001119a 0x13b407785b306c9 0x173411289ab146e 0xd6001855d0002) (w 0x1ae4394831d0cbd 0x229c233869d002a 0x3da01cc2c1023a 0x1e8c4ea8003006a)) (q (w 0xbc3e3811d0256 0x233429081510582 0x82c03c809e805f 0xd65ae8261003e) (w 0x1e8c01a845b01e5 0x4aa01dc8cd00ae 0x2b7c01f403d823e 0x4ec01a80710912))) (q (q (w 0x37401d87e90146 0x51c11881430aba 0x148401e87a3005e 0x2334015890902a2) (w 0xbbc43c89270582 0xf441c740358006 0xd2439480e5063a 0x1bac01c82790d72)) (q (w 0x6e434e8327002a 0xb0408e88a708ce 0x5d401481f0802b 0x1b7c49b86a51316) (w 0x2cc00a86d70db6 0x4bc01a87c7023a 0x24240a88521005e 0xb04219802b119a)))) (q (q (q (w 0x237c4898879124e 0x400d85f1000e 0x1e2ce8059000a 0x1c01380130015) (w 0x411d80030002 0x4219826c800f 0xbf414e80828017 0x178c1eb84df0f76)) (q (w 0x15bc555802103f6 0x2c5445f88dd0296 0x1b842ea89e10c22 0x1d944a1876f0d9a) (w 0x1d6c150876d1316 0x456885e10ed6 0x9c32580050582 0x2c02480010996))) (q (q (w 0x1602c82ef000e 0x171c26081470059 0x26ac30281df01ee 0xc15480a30352) (w 0x1f2c03782ec8027 0x308400b85550026 0xdc0fd83d7141e 0x9c32580051246)) (q (w 0x1d6c3b786e10996 0x456885e10ed6 0xbbc003800b0092 0x8dc000826d00b2) (w 0x2e4df80058002 0xc406286ab0531 0x308456f801f0ec2 0xf0c2aa85690ace))))))) (q (q (q (q (q (w 0x1e8c08e87c70026 0x247c0fd831905fa 0x183432588790582 0x5600184cb05de) (w 0x4c3e3817910e9 0x21461089090aaa 0x1b7436f875b1316 0x1fa42ec800d002a)) (q (w 0x132c30681030c96 0x446f852705de 0x4e001891f07ae 0xefc0a280531a31) (w 0x7430e82290276 0x32c2e485cd0b9e 0x130c05183bb05ca 0x5600188ef0002))) (q (q (w 0x1fa408b8a7d141d 0x11940a087c7002a 0xbbc265800d0c9a 0x23341eb800111be) (w 0x6200ac003123e 0x173c3d1822908aa 0xb8407b854300ca 0x7c0928147056a)) (q (w 0x28c00e821f0276 0xc47782a90812 0x4745be817c802f 0x130c00b87c708ce) (w 0x23bc4898a0f0fd2 0x446f852703f6 0x179c2f888cd07ae 0x119c15487c6802f)))) (q (q (q (w 0x6600184d710d2 0xc6c270830b04d5 0x51c62784630e2e 0x27409d801f048a) (w 0x28c261801d043e 0x1f1c3f482a90812 0x155400c811d022e 0x262c0e38c210f46)) (q (w 0x1b7c4fa86a50eb6 0x179c00b86db0dba 0xf5c0098927002a 0x7ec00588cd0a4e) (w 0x237c43c88ef123e 0x402c8007000a 0xeac1b340058006 0x2e00180078002))) (q (q (w 0x1e0018005000d 0x1c009c3ab1125 0x4f2002c003000a 0xb042f08c530156) (w 0x114413a8b64800f 0x1b840b0811d0c8e 0x5b43c28537184a 0xacc4fe89970296)) (q (w 0x14fc003851f027a 0xc842ae82c10936 0x5600084190ba6 0x14a409e852f000d) (w 0xc8400a80331a42 0x8dc20c80010ba6 0x106402c804b0002 0xa4200ac0050002))))) (q (q (q (q (w 0x191c48883d70346 0x1b844a1875b0066 0x1dac0a68533023a 0x1c612876f0eca) (w 0x7ec09e85e113fa 0xb641cb81550a4a 0x42e982c10642 0xec4001849b0832)) (q (w 0x1400a8059046e 0x40d98001004e 0x4c0058005800a 0x276a002c003000a) (w 0x12003c0030002 0x772002c00308fa 0x147c0bf400b868e 0xeac442804100b2))) (q (q (w 0x1032009c0030002 0x18fc00480fb0b0e 0xc1528001001a 0x237c00988d70ba6) (w 0x446e88d5000e 0x10c41784003800a 0xc1a38043086a 0xe00185d9000a)) (q (w 0x1e47a804505e1 0x26002800107f1 0x4436842f02d5 0x36002800310e2) (w 0x21b400681bb193d 0x1a001c0030002 0x97c47e4007867a 0xa006c0050012)))) (q (q (q (w 0x3400088d5000e 0x97447e4007800a 0x1400388890012 0xdfa004c431000f) (w 0x2e2ec83210016 0x362ea800512f5 0x460e4833d0021 0x2a009c00111be)) (q (w 0x16400680130002 0x9b2005c0030012 0x2a8a006c0010012 0x14000800d03de) (w 0x24000823d0016 0x3c19e83428017 0x7740228321068e 0x1c00480590016))) (q (q (w 0x42003c0010006 0x16400585d90bbe 0xe00380010006 0x23f2003c04111bd) (w 0x9c47940098046 0xd84004400b91de 0x2c00180050862 0x1c0ac80010006)) (q (w 0xe02d80010006 0x4436805b02d5 0x250006 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  intro h12 h28 h44 h58 h59 h64 h76 h92 h108 h114 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u108 (R u92 (R u76 Z601 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z607 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z610 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z611 76) 92) 108)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have good : Claims4 f s2601304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3991,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1205,Z2062,Z3204⟩,⟨⟨(R Z349 u69 69),Z4066,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1511,Z2371,Z3418⟩,⟨⟨Z730,Z4140,Z730,Z730⟩,(R u92 Z1633 92),(R (R Z2620 u49 49) u59 59),Z3666⟩,⟨(R u92 Z1026 92),Z1905,Z2832,Z3884⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4013,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1232,(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z3260 u123 123)⟩,⟨⟨(R u65 Z450 65),Z4083,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1539,Z2392,Z3506⟩,⟨⟨(R Z798 u12 12),Z4163,(R Z798 u12 12),(R Z798 u12 12)⟩,(R Z1735 u50 50),Z2657,Z3752⟩,⟨Z1076,(R u101 Z1941 101),Z2878,Z3914⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4030,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1372 92),(R u108 (R u76 Z2268 76) 108),Z3305⟩,⟨⟨(R Z642 u5 5),Z4104,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1560,Z2426,Z3570⟩,⟨Z926,Z1808,(R u114 Z2686 114),Z3793⟩,⟨(R u85 Z1112 85),(R u101 Z1997 101),Z2910,Z3954⟩⟩,⟨⟨⟨Z287,Z4048,Z287,Z287⟩,(R u92 Z1442 92),Z2333,Z3333⟩,⟨⟨Z684,Z4122,Z684,Z684⟩,Z1595,(R u114 Z2570 114),Z3619⟩,⟨Z982,(R u108 Z1846 108),(R u114 Z2792 114),Z3832⟩,⟨(R u85 Z1170 85),Z2043,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3995,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1217,(R u121 Z2102 121),(R Z3209 u122 122)⟩,⟨⟨Z379,Z4070,Z379,Z379⟩,Z1516,Z2375,Z3452⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z4151,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,(R u92 Z1650 92),Z2639,Z3680⟩,⟨(R u21 Z1046 21),(R u37 Z1911 37),Z2840,Z3897⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4017,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1274 121),(R u108 Z2251 108),Z3292⟩,⟨⟨Z476,Z4089,Z476,Z476⟩,Z1543,Z2408,Z3514⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4167,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u114 Z1755 114),Z2667,Z3759⟩,⟨(R u21 Z1083 21),(R u37 Z1960 37),(R Z2884 u64 64),Z3940⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4034,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,(R u92 Z1424 92),(R u37 Z2278 37),Z3313⟩,⟨⟨Z648,Z4109,Z648,Z648⟩,Z1569,Z2430,Z3577⟩,⟨Z930,Z1814,(R u37 (R u21 Z2710 21) 37),Z3816⟩,⟨(R u21 Z1131 21),Z2011,(R u121 Z2941 121),Z3959⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4052,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1475 85),Z2343,Z3341⟩,⟨⟨Z692,Z4127,Z692,Z692⟩,Z1599,(R (R u114 Z2589 114) u122 122),Z3642⟩,⟨Z989,(R u37 Z1878 37),(R u114 Z2797 114),Z3861⟩,⟨Z1187,Z2047,(R u121 Z3137 121),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4000,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1222,(R u58 Z2134 58),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z402 u68 68),Z4075,(R Z402 u68 68),(R Z402 u68 68)⟩,Z1525,Z2381,Z3471⟩,⟨⟨(R (R Z775 u75 75) u80 80),Z4155,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2645 u123 123),Z3718⟩,⟨(R u85 Z1061 85),(R u101 Z1932 101),Z2850,Z3903⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4021,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1325 92),(R u108 (R u76 Z2256 76) 108),Z3296⟩,⟨⟨(R Z483 u12 12),Z4096,(R Z483 u12 12),(R Z483 u12 12)⟩,Z1547,Z2415,Z3521⟩,⟨Z894,Z1765,(R u114 Z2675 114),Z3763⟩,⟨(R u85 Z1104 85),(R u37 Z1972 37),Z2894,Z3945⟩⟩,⟨⟨⟨Z160,Z4038,Z160,Z160⟩,(R u92 Z1431 92),(R u101 Z2311 101),Z3318⟩,⟨⟨Z660,Z4113,Z660,Z660⟩,Z1582,(R Z2457 u44 44),Z3602⟩,⟨Z945,Z1824,(R u101 (R u85 Z2745 85) 101),Z3823⟩,⟨(R u85 Z1156 85),Z2022,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3963⟩⟩,⟨⟨⟨Z331,Z4056,Z331,Z331⟩,(R u85 Z1493 85),Z2354,Z3378⟩,⟨⟨Z706,Z4131,Z706,Z706⟩,Z1609,Z2594,Z3653⟩,⟨Z1008,(R u101 Z1890 101),Z2811,Z3866⟩,⟨Z1193,Z2052,Z3158,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4009,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1227,Z2170,Z3247⟩,⟨⟨Z406,Z4079,Z406,Z406⟩,Z1532,Z2387,Z3495⟩,⟨⟨Z791,Z4159,Z791,Z791⟩,(R u101 (R u65 Z1704 65) 101),Z2653,Z3724⟩,⟨(R u85 Z1066 85),(R u101 Z1936 101),Z2856,Z3908⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4025,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u108 (R u76 Z2262 76) 108),Z3301⟩,⟨⟨Z531,Z4100,Z531,Z531⟩,Z1556,Z2420,Z3530⟩,⟨Z921,Z1782,Z2680,Z3787⟩,⟨(R u85 Z1108 85),(R u101 Z1987 101),Z2906,Z3949⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4043,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 (R u76 Z1436 76) 92),Z2325,Z3325⟩,⟨⟨Z674,Z4118,Z674,Z674⟩,Z1588,(R u108 Z2466 108),Z3615⟩,⟨Z962,(R Z1842 u44 44),(R Z2775 u50 50),Z3828⟩,⟨(R u85 Z1166 85),Z2029,(R u58 (R u57 Z2952 57) 58),Z3967⟩⟩,⟨⟨⟨Z336,Z4062,Z336,Z336⟩,Z1503,Z2362,Z3399⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4136,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2615 u49 49) u59 59),Z3660⟩,⟨(R Z1014 u28 28),(R u101 Z1895 101),Z2815,Z3880⟩,⟨Z1199,Z2056,Z3187,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3992,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1214,Z2063,(R Z3205 u122 122)⟩,⟨⟨Z353,Z4067,Z353,Z353⟩,Z1512,Z2372,Z3424⟩,⟨⟨Z747,Z4148,Z747,Z747⟩,(R u92 Z1637 92),Z2626,Z3668⟩,⟨(R u92 Z1033 92),(R u37 Z1907 37),Z2837,Z3885⟩⟩,⟨⟨⟨Z35,Z4014,Z35,Z35⟩,(R u121 Z1265 121),(R (R Z2195 u44 44) u59 59),(R Z3262 u123 123)⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4084,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,Z1540,Z2394,Z3508⟩,⟨⟨(R Z799 u12 12),Z4164,(R Z799 u12 12),(R Z799 u12 12)⟩,(R Z1737 u50 50),Z2664,Z3755⟩,⟨(R u21 Z1078 21),Z1957,(R Z2880 u64 64),Z3915⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4031,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1393 u75 75) u123 123),(R u108 (R u76 Z2269 76) 108),Z3306⟩,⟨⟨(R Z644 u5 5),Z4105,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1562,Z2427,Z3572⟩,⟨(R u114 Z927 114),Z1809,(R u114 Z2688 114),Z3800⟩,⟨Z1128,(R u101 Z1998 101),Z2911,Z3956⟩⟩,⟨⟨⟨Z288,Z4049,Z288,Z288⟩,(R u21 Z1449 21),Z2340,Z3335⟩,⟨⟨Z687,Z4123,Z687,Z687⟩,Z1596,(R u114 Z2580 114),Z3620⟩,⟨Z983,(R u108 Z1855 108),Z2793,Z3854⟩,⟨(R u85 Z1171 85),Z2044,(R u92 Z3096 92),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3996,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1218,(R u121 Z2106 121),(R Z3210 u122 122)⟩,⟨⟨Z382,Z4072,Z382,Z382⟩,Z1517,Z2376,Z3458⟩,⟨⟨(R (R Z772 u75 75) u80 80),Z4152,(R (R Z772 u75 75) u80 80),(R (R Z772 u75 75) u80 80)⟩,(R Z1656 u80 80),(R Z2641 u123 123),Z3694⟩,⟨(R u21 Z1049 21),(R u37 Z1913 37),Z2841,Z3900⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4018,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 Z1277 121),(R u108 Z2252 108),Z3293⟩,⟨⟨Z477,Z4091,Z477,Z477⟩,Z1544,Z2411,Z3515⟩,⟨(R u85 (R u65 Z868 65) 85),Z1756,(R Z2668 u50 50),Z3760⟩,⟨(R u21 Z1085 21),(R u37 Z1961 37),(R Z2885 u64 64),Z3942⟩⟩,⟨⟨⟨Z148,Z4035,Z148,Z148⟩,(R u92 (R u76 Z1426 76) 92),(R u37 Z2285 37),Z3315⟩,⟨⟨Z651,Z4110,Z651,Z651⟩,Z1571,Z2435,Z3578⟩,⟨Z936,Z1815,(R u37 (R u21 Z2716 21) 37),Z3817⟩,⟨(R u21 Z1133 21),Z2016,(R u121 Z2942 121),Z3960⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4053,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1481 85),Z2344,Z3351⟩,⟨⟨Z693,Z4128,Z693,Z693⟩,Z1600,(R (R u114 Z2591 114) u122 122),Z3645⟩,⟨Z995,(R u37 Z1879 37),(R u114 Z2798 114),Z3862⟩,⟨Z1189,Z2049,(R u121 Z3138 121),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4003,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1223,(R (R Z2139 u41 41) u44 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z403 u80 80),Z4076,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1527,Z2382,Z3475⟩,⟨⟨Z780,Z4156,Z780,Z780⟩,(R u101 (R u65 Z1692 65) 101),(R Z2646 u123 123),Z3719⟩,⟨(R u85 Z1062 85),(R u101 Z1933 101),Z2851,Z3904⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4022,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1339 u74 74) u122 122),(R u108 (R u76 Z2258 76) 108),Z3297⟩,⟨⟨Z525,Z4097,Z525,Z525⟩,Z1548,Z2416,Z3522⟩,⟨Z897,Z1770,(R u114 Z2676 114),Z3764⟩,⟨(R u85 Z1105 85),Z1983,Z2902,Z3946⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4039,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u92 (R u76 Z1432 76) 92),(R u101 Z2317 101),Z3319⟩,⟨⟨(R Z669 u69 69),Z4114,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1583,(R (R Z2458 u44 44) u64 64),Z3612⟩,⟨Z954,Z1825,(R u101 (R u85 Z2746 85) 101),Z3824⟩,⟨(R u85 Z1157 85),Z2023,(R u58 (R u57 Z2947 57) 58),Z3964⟩⟩,⟨⟨⟨Z333,Z4058,Z333,Z333⟩,Z1496,Z2358,Z3388⟩,⟨⟨Z717,Z4132,Z717,Z717⟩,Z1614,Z2600,Z3654⟩,⟨(R Z1010 u28 28),(R u101 Z1891 101),Z2812,Z3868⟩,⟨Z1195,Z2053,(R u58 Z3176 58),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4010,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1228,Z2188,Z3257⟩,⟨⟨(R u1 Z408 1),Z4080,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1533,Z2388,Z3500⟩,⟨⟨Z792,Z4160,Z792,Z792⟩,Z1712,Z2654,Z3735⟩,⟨(R u85 Z1068 85),(R u101 Z1937 101),Z2858,Z3909⟩⟩,⟨⟨⟨Z88,Z4027,Z88,Z88⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u108 (R u76 Z2264 76) 108),Z3302⟩,⟨⟨Z532,Z4101,Z532,Z532⟩,Z1557,Z2421,Z3550⟩,⟨(R u114 Z922 114),Z1785,Z2682,Z3789⟩,⟨(R u85 Z1109 85),(R u101 Z1988 101),Z2907,Z3950⟩⟩,⟨⟨⟨Z284,Z4045,Z284,Z284⟩,(R u92 (R u76 Z1437 76) 92),Z2329,Z3327⟩,⟨⟨Z675,Z4119,Z675,Z675⟩,Z1589,(R u108 Z2478 108),Z3616⟩,⟨Z969,(R Z1843 u44 44),(R Z2778 u50 50),Z3829⟩,⟨(R u85 Z1167 85),Z2030,(R u58 (R u57 Z2953 57) 58),Z3969⟩⟩,⟨⟨⟨Z343,Z4063,Z343,Z343⟩,Z1504,Z2365,Z3403⟩,⟨⟨(R Z721 u80 80),Z4137,(R Z721 u80 80),(R Z721 u80 80)⟩,(R (R Z1629 u28 28) u64 64),(R (R Z2616 u49 49) u59 59),Z3661⟩,⟨(R Z1015 u28 28),(R u101 Z1896 101),Z2823,Z3881⟩,⟨Z1200,Z2057,Z3188,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3993,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1215,(R u121 Z2096 121),(R Z3206 u122 122)⟩,⟨⟨Z363,Z4068,Z363,Z363⟩,Z1513,Z2373,Z3446⟩,⟨⟨Z748,Z4149,Z748,Z748⟩,(R u92 Z1639 92),Z2630,Z3670⟩,⟨(R Z1038 u68 68),(R u37 Z1908 37),Z2838,Z3886⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4015,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1268 121),(R u108 Z2201 108),(R Z3263 u123 123)⟩,⟨⟨Z465,Z4085,Z465,Z465⟩,Z1541,Z2399,Z3510⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4165,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u114 Z1750 114),Z2665,Z3756⟩,⟨(R u21 Z1080 21),Z1958,(R Z2881 u64 64),Z3916⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1421 92),(R u108 Z2270 108),Z3307⟩,⟨⟨Z645,Z4107,Z645,Z645⟩,Z1563,Z2428,Z3574⟩,⟨(R u114 Z928 114),Z1810,(R u114 Z2689 114),Z3810⟩,⟨Z1129,(R u101 Z2000 101),(R u121 Z2939 121),Z3957⟩⟩,⟨⟨⟨Z290,Z4050,Z290,Z290⟩,(R u21 Z1455 21),Z2341,Z3337⟩,⟨⟨Z688,Z4124,Z688,Z688⟩,Z1597,(R u114 Z2586 114),Z3632⟩,⟨Z984,(R u37 Z1873 37),Z2794,Z3858⟩,⟨Z1180,Z2045,(R u108 (R u92 Z3097 92) 108),Z3976⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3997,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1220,(R u121 Z2109 121),Z3211⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z4073,(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,Z1518,Z2377,Z3467⟩,⟨⟨(R (R Z773 u75 75) u80 80),Z4153,(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,Z1659,(R Z2642 u123 123),Z3708⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1914 37),Z2842,Z3901⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4019,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1288,(R u108 (R u76 Z2253 76) 108),Z3294⟩,⟨⟨(R Z480 u12 12),Z4092,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1545,Z2412,Z3517⟩,⟨(R u85 (R u65 Z875 65) 85),(R u114 Z1758 114),(R Z2669 u50 50),Z3761⟩,⟨Z1102,(R u37 Z1970 37),Z2887,Z3943⟩⟩,⟨⟨⟨Z151,Z4036,Z151,Z151⟩,(R u92 (R u76 Z1428 76) 92),(R (R Z2299 u41 41) u61 61),Z3316⟩,⟨⟨Z656,Z4111,Z656,Z656⟩,Z1572,Z2444,Z3579⟩,⟨Z941,Z1818,(R u101 (R u85 Z2736 85) 101),Z3820⟩,⟨(R u21 Z1142 21),Z2017,(R u121 Z2943 121),Z3961⟩⟩,⟨⟨⟨Z300,Z4054,Z300,Z300⟩,(R u85 Z1487 85),Z2345,Z3352⟩,⟨⟨Z697,Z4129,Z697,Z697⟩,Z1601,(R (R u114 Z2592 114) u122 122),Z3649⟩,⟨Z996,(R u37 (R Z1888 u5 5) 37),Z2803,Z3863⟩,⟨Z1190,Z2050,(R u121 Z3143 121),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1224,(R u108 Z2154 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z4077,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,Z1529,Z2383,Z3488⟩,⟨⟨Z781,Z4157,Z781,Z781⟩,(R u101 (R u65 Z1698 65) 101),Z2647,Z3721⟩,⟨(R u85 Z1064 85),(R u101 Z1934 101),Z2852,Z3906⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4023,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1341,(R u108 (R u76 Z2259 76) 108),Z3298⟩,⟨⟨Z528,Z4098,Z528,Z528⟩,Z1553,Z2417,Z3524⟩,⟨(R Z906 u50 50),Z1773,(R u114 Z2677 114),Z3784⟩,⟨(R u85 Z1106 85),(R u101 Z1985 101),Z2903,Z3947⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4040,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u92 (R u76 Z1434 76) 92),(R u101 Z2320 101),Z3321⟩,⟨⟨(R Z670 u69 69),Z4115,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1586,(R (R Z2460 u44 44) u64 64),Z3613⟩,⟨Z956,(R Z1839 u44 44),Z2753,Z3825⟩,⟨(R u85 Z1158 85),Z2025,(R u58 (R u57 Z2949 57) 58),Z3965⟩⟩,⟨⟨⟨Z334,Z4060,Z334,Z334⟩,Z1500,Z2359,Z3395⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4134,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,Z1620,Z2601,Z3656⟩,⟨(R Z1011 u28 28),(R u101 Z1892 101),Z2813,Z3873⟩,⟨Z1196,Z2054,Z3178,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4011,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1229,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z3258 u123 123)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4081,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1536,Z2389,Z3501⟩,⟨⟨Z793,Z4161,Z793,Z793⟩,Z1723,Z2655,Z3737⟩,⟨(R u85 Z1073 85),(R u101 Z1938 101),Z2859,Z3911⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4028,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u108 (R u76 Z2265 76) 108),Z3303⟩,⟨⟨(R Z533 u12 12),Z4102,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1558,Z2424,Z3563⟩,⟨(R u114 Z924 114),Z1788,(R u114 Z2684 114),Z3791⟩,⟨(R u85 Z1110 85),(R u101 Z1995 101),Z2908,Z3951⟩⟩,⟨⟨⟨Z285,Z4046,Z285,Z285⟩,(R u92 (R u76 Z1439 76) 92),Z2330,Z3328⟩,⟨⟨Z677,Z4120,Z677,Z677⟩,Z1591,(R Z2485 u80 80),Z3617⟩,⟨Z980,(R Z1844 u44 44),(R u114 Z2790 114),Z3830⟩,⟨(R u85 Z1168 85),Z2031,(R u58 (R u57 Z2956 57) 58),Z3970⟩⟩,⟨⟨⟨Z344,Z4064,Z344,Z344⟩,Z1506,Z2367,Z3408⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4138,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2618 u49 49) u59 59),Z3663⟩,⟨Z1016,(R u101 Z1898 101),Z2829,Z3882⟩,⟨Z1201,Z2058,Z3198,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3994,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1216,(R u121 Z2100 121),(R Z3207 u122 122)⟩,⟨⟨Z378,Z4069,Z378,Z378⟩,Z1514,Z2374,Z3447⟩,⟨⟨Z766,Z4150,Z766,Z766⟩,(R u92 Z1643 92),Z2636,Z3672⟩,⟨(R u21 Z1044 21),(R u37 Z1910 37),Z2839,Z3896⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4016,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1271 121),(R (R Z2222 u75 75) u123 123),Z3291⟩,⟨⟨Z466,Z4086,Z466,Z466⟩,Z1542,Z2401,Z3512⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4166,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u114 Z1752 114),Z2666,Z3758⟩,⟨(R u21 Z1081 21),(R u37 Z1959 37),(R Z2883 u64 64),Z3917⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4033,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 (R u76 Z1423 76) 92),Z2276,Z3308⟩,⟨⟨Z647,Z4108,Z647,Z647⟩,Z1566,Z2429,Z3575⟩,⟨(R u114 Z929 114),Z1813,Z2698,Z3811⟩,⟨(R u21 Z1130 21),Z2009,(R u121 Z2940 121),Z3958⟩⟩,⟨⟨⟨Z293,Z4051,Z293,Z293⟩,(R (R Z1470 u25 25) u61 61),Z2342,Z3339⟩,⟨⟨Z689,Z4126,Z689,Z689⟩,Z1598,(R (R u114 Z2588 114) u122 122),Z3635⟩,⟨Z985,(R u37 Z1874 37),(R u114 Z2796 114),Z3860⟩,⟨Z1182,Z2046,(R u121 Z3132 121),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3998,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1221,Z2117,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z4074,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,Z1524,Z2378,Z3470⟩,⟨⟨(R Z774 u80 80),Z4154,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2644 u123 123),Z3716⟩,⟨(R u85 Z1060 85),Z1931,Z2849,Z3902⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4020,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1309 u25 25) u28 28),(R u108 Z2255 108),Z3295⟩,⟨⟨(R Z481 u12 12),Z4095,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1546,Z2414,Z3519⟩,⟨Z883,Z1760,(R u114 Z2674 114),Z3762⟩,⟨(R u85 Z1103 85),(R u37 Z1971 37),Z2893,Z3944⟩⟩,⟨⟨⟨Z157,Z4037,Z157,Z157⟩,(R u92 (R u76 Z1430 76) 92),(R u101 Z2304 101),Z3317⟩,⟨⟨Z657,Z4112,Z657,Z657⟩,Z1579,(R (R Z2456 u44 44) u64 64),Z3591⟩,⟨Z944,Z1822,(R u101 (R u85 Z2742 85) 101),Z3821⟩,⟨(R u21 Z1144 21),Z2019,(R u121 Z2944 121),Z3962⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4055,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1490 85),Z2353,Z3359⟩,⟨⟨Z705,Z4130,Z705,Z705⟩,Z1606,(R (R u114 Z2593 114) u122 122),Z3652⟩,⟨Z1001,(R u101 Z1889 101),Z2806,Z3864⟩,⟨Z1191,Z2051,(R u121 Z3144 121),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1226,(R (R Z2168 u74 74) u122 122),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z4078,(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,Z1530,Z2385,Z3491⟩,⟨⟨Z787,Z4158,Z787,Z787⟩,(R u101 (R u65 Z1703 65) 101),Z2652,Z3722⟩,⟨(R u85 Z1065 85),(R u101 Z1935 101),Z2855,Z3907⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4024,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1358,(R u108 Z2261 108),Z3299⟩,⟨⟨Z530,Z4099,Z530,Z530⟩,Z1554,Z2418,Z3525⟩,⟨(R Z908 u50 50),Z1774,Z2679,Z3786⟩,⟨(R u85 Z1107 85),(R u101 Z1986 101),Z2905,Z3948⟩⟩,⟨⟨⟨Z247,Z4041,Z247,Z247⟩,(R u92 Z1435 92),(R u101 Z2322 101),Z3322⟩,⟨⟨Z671,Z4117,Z671,Z671⟩,Z1587,(R (R Z2461 u44 44) u64 64),Z3614⟩,⟨Z959,(R Z1840 u44 44),Z2769,Z3826⟩,⟨(R u85 Z1159 85),Z2028,(R u58 (R u57 Z2950 57) 58),Z3966⟩⟩,⟨⟨⟨Z335,Z4061,Z335,Z335⟩,Z1501,Z2361,Z3397⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4135,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,(R Z1627 u28 28),Z2613,Z3658⟩,⟨(R Z1013 u28 28),(R u101 Z1894 101),Z2814,Z3875⟩,⟨Z1197,Z2055,(R (R Z3182 u61 61) u64 64),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1230,(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3259 u123 123)⟩,⟨⟨(R u65 Z449 65),Z4082,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1537,Z2390,Z3505⟩,⟨⟨Z797,Z4162,Z797,Z797⟩,Z1727,Z2656,Z3746⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),Z2862,Z3913⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4029,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1366 u28 28) u59 59),(R u108 (R u76 Z2267 76) 108),Z3304⟩,⟨⟨Z618,Z4103,Z618,Z618⟩,Z1559,Z2425,Z3564⟩,⟨(R u114 Z925 114),Z1797,(R u114 Z2685 114),Z3792⟩,⟨(R u85 Z1111 85),(R u101 Z1996 101),Z2909,Z3952⟩⟩,⟨⟨⟨Z286,Z4047,Z286,Z286⟩,(R u92 (R u76 Z1440 76) 92),Z2332,Z3331⟩,⟨⟨Z683,Z4121,Z683,Z683⟩,Z1592,(R u121 (R u114 Z2516 114) 121),Z3618⟩,⟨Z981,Z1845,(R u114 Z2791 114),Z3831⟩,⟨(R u85 Z1169 85),Z2034,Z3052,Z3971⟩⟩,⟨⟨⟨Z346,Z4065,Z346,Z346⟩,Z1507,Z2369,Z3412⟩,⟨⟨Z724,Z4139,Z724,Z724⟩,(R (R Z1632 u28 28) u64 64),(R Z2619 u59 59),Z3665⟩,⟨(R u92 Z1020 92),(R u101 (R Z1904 u69 69) 101),Z2830,Z3883⟩,⟨Z1202,Z2060,Z3200,Z3989⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
