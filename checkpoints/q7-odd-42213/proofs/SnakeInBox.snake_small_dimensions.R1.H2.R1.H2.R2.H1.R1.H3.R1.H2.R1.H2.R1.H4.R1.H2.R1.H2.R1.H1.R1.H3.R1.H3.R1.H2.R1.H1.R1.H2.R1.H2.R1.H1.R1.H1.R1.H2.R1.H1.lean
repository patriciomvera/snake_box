import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2516024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548935098396) (lf 57349) (lf 57349)) (lf 3557187603) (lf 103367511432038939215052822) (lf 958547)) (node (node (lf 927837190414786694) (lf 16107724912) (lf 927837190414786694) (lf 927837190414786694)) (lf 69823350956079) (lf 123709890928797) (lf 9335178535360133824700)) (node (lf 34636831121431) (lf 57729796874311) (lf 123710025179297) (lf 3309867)) (node (lf 128104984289447) (lf 53331750412361) (lf 1007723) (lf 3342691))) (node (node (node (lf 11074084997) (lf 12080021539) (lf 11074084997) (lf 11074084997)) (lf 134153036538020) (lf 66526426865737) (lf 2056403)) (node (node (lf 3422740499) (lf 123159530176596) (lf 3422740499) (lf 3422740499)) (lf 11806208975238779502624) (lf 69825498701915) (lf 141304359002337)) (node (lf 35736342749201) (lf 8560262138234951729288) (lf 1892579) (lf 3506497)) (node (lf 7315267629) (lf 132505178595473) (lf 139104396091565) (lf 3359091))) (node (node (node (lf 40133315338247) (lf 13087703092) (lf 40133315338247) (lf 40133315338247)) (lf 12819325083) (lf 14967087323) (lf 2007253)) (node (node (lf 14563942537) (lf 15033368672) (lf 14563942537) (lf 14563942537)) (lf 13758963909) (lf 123710025195735) (lf 3350935)) (node (lf 303139) (lf 6241787981) (lf 108203214755541699262988326) (lf 3162443)) (node (lf 4228243495) (lf 6107603027) (lf 110620845065368920025317422) (lf 3506557))) (node (node (node (lf 24740957921293) (lf 14362001472) (lf 24740957921293) (lf 24740957921293)) (lf 95507501207548606221221916) (lf 53332555767837) (lf 17114833147)) (node (node (lf 120409073885339) (lf 17047576702) (lf 120409073885339) (lf 120409073885339)) (lf 56630687883271) (lf 8265145767599913156766) (lf 3277083)) (node (lf 1368103) (lf 6375989319) (lf 66528037642281) (lf 3424599)) (node (lf 62125695688721) (lf 102762974708232082422267924) (lf 13577312605488510992464) (lf 15771762704)))) (node (node (node (node (lf 1204357) (lf 13087522846) (lf 1204357) (lf 1204357)) (lf 12148170899) (lf 118761685926086) (lf 974899)) (node (node (lf 82209907429036952849055752) (lf 16913031292) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819325087) (lf 139103053717709) (lf 14093884496544902529086)) (node (lf 86441664369572614550798350) (lf 99135754527523827993837576) (lf 141302345474257) (lf 3375413)) (node (lf 1044931881915957412) (lf 62128917192781) (lf 2056427) (lf 3178857))) (node (node (node (lf 882795696314450053) (lf 11274813480) (lf 882795696314450053) (lf 882795696314450053)) (lf 1556646) (lf 14564384981) (lf 1728691)) (node (node (lf 29139004465171) (lf 138552693194836) (lf 29139004465171) (lf 29139004465171)) (lf 680003) (lf 53332690001951) (lf 141304291885280)) (node (lf 53328528777233) (lf 1695949) (lf 16443285669) (lf 3195205)) (node (lf 11879686309) (lf 132506252353741) (lf 15906480301) (lf 3408249))) (node (node (node (lf 110510650499207) (lf 123157382692916) (lf 110510650499207) (lf 110510650499207)) (lf 35738222026805) (lf 14967070931) (lf 8121147495)) (node (node (lf 1769608) (lf 15772467302) (lf 1769608) (lf 1769608)) (lf 13490495621) (lf 140202833862871) (lf 3547567)) (node (lf 1351717) (lf 6241755149) (lf 131407143297191) (lf 3293515)) (node (lf 12819243183) (lf 14430150867) (lf 132507192058031) (lf 3408255))) (node (node (node (lf 95118293082253) (lf 1925184) (lf 95118293082253) (lf 95118293082253)) (lf 103915996946589) (lf 51132995575837) (lf 17114816699)) (node (node (lf 981886983952629915) (lf 16912449656) (lf 981886983952629915) (lf 981886983952629915)) (lf 113812943986823) (lf 53332690051153) (lf 3440925)) (node (lf 127005338443943) (lf 7449731087) (lf 15638257865) (lf 3178845)) (node (lf 62126769446953) (lf 1098999269854716114) (lf 132507192107217) (lf 86871887822876)))) (node (node (node (node (lf 1597587) (lf 126454441230366) (lf 1597587) (lf 1597587)) (lf 1482805) (lf 53332287348821) (lf 811091)) (node (node (lf 6493974569610265067656) (lf 126457259802696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 17114325167) (lf 9298167940976811344076) (lf 141304358887615)) (node (lf 999887088878043278) (lf 110514274869385) (lf 9445746397716005191888) (lf 3522869)) (node (lf 1044931881915941000) (lf 62128917192721) (lf 62129722466349) (lf 3211631))) (node (node (node (lf 2617434119) (lf 11275165736) (lf 2617434119) (lf 2617434119)) (lf 8120606761) (lf 123709622493385) (lf 8121131093)) (node (node (lf 46731190509573) (lf 14362173526) (lf 46731190509573) (lf 46731190509573)) (lf 1728707) (lf 69825364451415) (lf 3187075)) (node (lf 88521357631633) (lf 1695939) (lf 1099005867595432100) (lf 3162439)) (node (lf 11611185293) (lf 123709085524113) (lf 69826572574823) (lf 3506553))) (node (node (node (lf 9731907717) (lf 131953475846196) (lf 9731907717) (lf 9731907717)) (lf 35738221977645) (lf 1810525) (lf 7986798679)) (node (node (lf 17044376608787) (lf 139653412798566) (lf 17044376608787) (lf 17044376608787)) (lf 14295801989) (lf 140202833862815) (lf 3522835)) (node (lf 11611218085) (lf 14832738501) (lf 1071984270166769830) (lf 3211601)) (node (lf 16040452263) (lf 14430134419) (lf 140203773452495) (lf 3539327))) (node (node (node (lf 112711552966797) (lf 17046683712) (lf 112711552966797) (lf 112711552966797)) (lf 851282596235411612) (lf 123709890978005) (lf 14020088513050675347516)) (node (lf 85837127663781805736280084) (lf 127008023109831) (lf 106389051217826615441096736) (lf 3522847)) (node (lf 11745419399) (lf 16040730831) (lf 128108608430249) (lf 3408225)) (node (lf 132503030849705) (lf 1761367) (lf 9445818464107210014928) (lf 13087506460)))) (node (node (node (node (lf 2483134469) (lf 10604183582) (lf 2483134469) (lf 2483134469)) (lf 103366241173668) (lf 66526963769431) (lf 2007267)) (node (node (lf 7674638256168252850312) (lf 13422755912) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35738356260897) (lf 9298154428528259072156) (lf 1153061709118423230)) (node (lf 1318945) (lf 114912455598217) (lf 9445746397715736690848) (lf 3375425)) (node (lf 1532079) (lf 132505178595529) (lf 16980517101) (lf 3375473))) (node (node (node (lf 11208351879) (lf 138549740404776) (lf 11208351879) (lf 11208351879)) (lf 94905178124558541550665754) (lf 1008925627905638600) (lf 7852433461)) (node (node (lf 47830836371475) (lf 139652339056726) (lf 47830836371475) (lf 47830836371475)) (lf 46734143692805) (lf 52232641437727) (lf 3260675)) (node (lf 10805813393) (lf 1925339) (lf 61029942616135) (lf 3424585)) (node (lf 15906218125) (lf 8855378520966094717072) (lf 69826572574767) (lf 3375485))) (node (node (node (lf 11342585993) (lf 548928) (lf 11342585993) (lf 11342585993)) (lf 68723839311901) (lf 51133398294557) (lf 8389615707)) (node (node (lf 87421711769747) (lf 1925240) (lf 87421711769747) (lf 87421711769747)) (lf 56630151028807) (lf 140202699579599) (lf 3227927)) (node (lf 12148121765) (lf 1695823) (lf 62129454243913) (lf 3490133)) (node (lf 1450033) (lf 51132995510293) (lf 9372026984762365821102) (lf 9664200720))) (node (node (node (lf 43432789811215) (lf 15033983072) (lf 43432789811215) (lf 43432789811215)) (lf 1564735) (lf 121510733455517) (lf 9445872513900345131228)) (node (lf 990879889489084556) (lf 8486466154191170060422) (lf 12986944727638820388896) (lf 3227943)) (node (lf 1384489) (lf 13893165199) (lf 132506789159081) (lf 3514795)) (node (lf 132503030800529) (lf 103367511432038939215151174) (lf 9445818464106941382832) (lf 126454307012636))))) (node (node (node (node (node (lf 155653) (lf 139648446742556) (lf 155653) (lf 155653)) (lf 11289668610479358230546) (lf 122610110881991) (lf 1007735)) (node (node (lf 927837191354310790) (lf 983107) (lf 927837191354310790) (lf 927837191354310790)) (lf 69823350956063) (lf 139103322218701) (lf 9445872510601273245884)) (node (lf 34636696870935) (lf 57729796874309) (lf 123710025113761) (lf 3326251)) (node (lf 128104447402121) (lf 62127843434569) (lf 1941739) (lf 3359079))) (node (node (node (lf 13221568645) (lf 524323) (lf 13221568645) (lf 13221568645)) (lf 12752142502) (lf 66526963769417) (lf 2056371)) (node (node (lf 82814444134824463330082835) (lf 14227955796) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1597507) (lf 53332690034719) (lf 141304358904033)) (node (lf 53328528793617) (lf 8560262142083443769480) (lf 15906660517) (lf 3522881)) (node (lf 3020201997) (lf 123709085556937) (lf 132507057627309) (lf 3391859))) (node (node (node (lf 40133315338245) (lf 109963242962996) (lf 40133315338245) (lf 40133315338245)) (lf 16845889723) (lf 14832853203) (lf 2007221)) (node (node (lf 1310856) (lf 138553498501216) (lf 1310856) (lf 1310856)) (lf 112713432342661) (lf 140202833862875) (lf 3416479)) (node (lf 319523) (lf 7315529805) (lf 108203214782563847118569510) (lf 3195211)) (node (lf 7449468967) (lf 5704933395) (lf 110621361578709332567638062) (lf 3539325))) (node (node (node (lf 42333143965709) (lf 15033172032) (lf 42333143965709) (lf 42333143965709)) (lf 103916399665309) (lf 68725987057741) (lf 16980599003)) (node (node (lf 102815008776339) (lf 16107110512) (lf 102815008776339) (lf 102815008776339)) (lf 98531217785703672605851654) (lf 9371954918371161129118) (lf 3293467)) (node (lf 56628003266567) (lf 7449731143) (lf 66527500509225) (lf 3473751)) (node (lf 35737416605737) (lf 102762974726248130400518164) (lf 13577312605488510992432) (lf 131951059927056)))) (node (node (node (node (lf 1597573) (lf 109961766567966) (lf 1597573) (lf 1597573)) (lf 1532083) (lf 122060287959238) (lf 1007715)) (node (node (lf 114908697059469) (lf 17047249022) (lf 114908697059469) (lf 114908697059469)) (lf 17114325179) (lf 121510330736797) (lf 14093884496544902398014)) (node (lf 122608365609119) (lf 99135754527527676485877768) (lf 123709890896033) (lf 3391797)) (node (lf 8560081976655523119240) (lf 62128917192777) (lf 1941613) (lf 3178861))) (node (node (node (lf 1105927) (lf 11274838056) (lf 1105927) (lf 1105927)) (lf 12752142502) (lf 123709622509769) (lf 1126034062429536434)) (node (node (lf 46731190509587) (lf 139652204838996) (lf 46731190509587) (lf 46731190509587)) (lf 811075) (lf 69825498701903) (lf 141304291786976)) (node (lf 53330676293661) (lf 1679555) (lf 1099008067021586628) (lf 3227973)) (node (lf 12685025453) (lf 123709085556881) (lf 139104127393965) (lf 3424633))) (node (node (node (lf 11342520455) (lf 126455917625396) (lf 11342520455) (lf 11342520455)) (lf 68723839311931) (lf 14967070875) (lf 8121147479)) (node (node (lf 14496825480) (lf 131956831289446) (lf 14496825480) (lf 14496825480)) (lf 14295867589) (lf 123710025162911) (lf 3383707)) (node (lf 10773096719422698307588) (lf 14027432133) (lf 1071984270166999238) (lf 3342667)) (node (lf 16040468655) (lf 14698586323) (lf 140203907735759) (lf 3441023))) (node (node (node (lf 112710479126669) (lf 16107044928) (lf 112710479126669) (lf 112710479126669)) (lf 139100905971885) (lf 68725718556701) (lf 2072701)) (node (node (lf 981886983818403986) (lf 17046683768) (lf 981886983818403986) (lf 981886983818403986)) (lf 127008023060679) (lf 53332690051105) (lf 3522845)) (node (lf 11342766215) (lf 100949364644900102929432590) (lf 15638257833) (lf 3211615)) (node (lf 62125695639569) (lf 1098997070630109380) (lf 141303419363561) (lf 92369446043676)))) (node (node (node (node (lf 106662426886276) (lf 10604077086) (lf 106662426886276) (lf 106662426886276)) (lf 33538661834773) (lf 48934106603593) (lf 679987)) (node (node (lf 7674566190327676371080) (lf 13422649416) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 17114325151) (lf 8265136760400524181660) (lf 141304358756543)) (node (lf 999903581619609754) (lf 119311039013063) (lf 8302034753247350751392) (lf 3391803)) (node (lf 10994736881380318609442) (lf 101553901283135817486237712) (lf 13429788193594314408012) (lf 3285391))) (node (node (node (lf 4764917767) (lf 15771959336) (lf 4764917767) (lf 4764917767)) (lf 8120705065) (lf 15101272277) (lf 8121131061)) (node (node (lf 46732801187861) (lf 15772336214) (lf 46732801187861) (lf 46732801187861)) (lf 1859779) (lf 52232909938719) (lf 3195139)) (node (lf 123705863954589) (lf 1794255) (lf 1099008066618687652) (lf 3227975)) (node (lf 15906218149) (lf 132505178546321) (lf 62129856897103) (lf 3539321))) (node (node (node (lf 92918464454789) (lf 12080578612) (lf 92918464454789) (lf 92918464454789)) (lf 35738221977629) (lf 53332555817045) (lf 13872496543863466164312)) (node (node (lf 32437673631771) (lf 16107044971) (lf 32437673631771) (lf 32437673631771)) (lf 7822338331541218279556) (lf 140202699612375) (lf 3178773)) (node (lf 99517145063557) (lf 15906480325) (lf 1071983720075411622) (lf 3375445)) (node (lf 12819226767) (lf 14698569875) (lf 140203773452463) (lf 85771570872336))) (node (node (node (lf 918828892453707908) (lf 13423370312) (lf 918828892453707908) (lf 918828892453707908)) (lf 1135011022429913244) (lf 139103322218715) (lf 14020088513050675216444)) (node (lf 85837127663781805736230924) (lf 127008023044231) (lf 12986944728738600517664) (lf 3178789)) (node (lf 15503581351) (lf 14027448463) (lf 16175145161) (lf 3440993)) (node (lf 132503030849681) (lf 52232641470535) (lf 9445818464107210014896) (lf 109961632350236)))) (node (node (node (node (lf 2483200005) (lf 138549069316126) (lf 2483200005) (lf 2483200005)) (lf 1098981675319574692) (lf 66526426882121) (lf 2007251)) (node (node (lf 7674638256168252833928) (lf 138551887888456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4362592305) (lf 9298167940976408625308) (lf 1153061708313116862)) (node (lf 18144022470673) (lf 8560262142083443769540) (lf 9445746396616225063072) (lf 3408193)) (node (lf 128655344124076) (lf 114912858284177) (lf 16175177933) (lf 3441009))) (node (node (node (lf 13355835527) (lf 139649252048936) (lf 13355835527) (lf 13355835527)) (lf 12819341499) (lf 6376104027) (lf 2072821)) (node (node (lf 47830836371463) (lf 126458870415456) (lf 47830836371463) (lf 47830836371463)) (lf 11953832472922519257092) (lf 69825364418591) (lf 3293443)) (node (lf 15100813469) (lf 1053962173398220994) (lf 61029808365639) (lf 3457353)) (node (lf 8707709976289488437388) (lf 8855446076609906966672) (lf 69826438291535) (lf 3391869))) (node (node (node (lf 13490069641) (lf 1597504) (lf 13490069641) (lf 13490069641)) (lf 68723570810925) (lf 68725718605853) (lf 8389615675)) (node (node (lf 102815008792731) (lf 16912449643) (lf 102815008792731) (lf 102815008792731)) (lf 56630687899719) (lf 122609976598687) (lf 3277079)) (node (lf 11611185285) (lf 5436465223) (lf 66527500755017) (lf 3539285)) (node (lf 35737416622121) (lf 102762974726248130400632900) (lf 9372022478413690945710) (lf 109960827043856))) (node (node (node (lf 87420906365063) (lf 15436636262) (lf 87420906365063) (lf 87420906365063)) (lf 35738356244511) (lf 139103053766813) (lf 9445872513900345131196)) (node (lf 990895282853224602) (lf 8486466157489704943750) (lf 123710025212121) (lf 3309863)) (node (lf 97318121824421) (lf 16040845519) (lf 893035) (lf 3539297)) (node (lf 1080961229026328720) (lf 103366625961301253300994070) (lf 9445818463007429755056) (lf 15771861020))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98966650126366) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1482931) (lf 999917878962176198) (lf 974947)) (node (node (lf 1187857) (lf 1597560) (lf 1187857) (lf 1187857)) (lf 69823216705567) (lf 123709890863261) (lf 2089087)) (node (lf 52228882915351) (lf 99135754527527676485877828) (lf 123709890961617) (lf 3522861)) (node (lf 97318121808009) (lf 62128917192783) (lf 1958123) (lf 3424615))) (node (node (node (lf 13221601413) (lf 983075) (lf 13221601413) (lf 13221601413)) (lf 1556658) (lf 123709622509781) (lf 1859795)) (node (node (lf 14161240211) (lf 15772319828) (lf 14161240211) (lf 14161240211)) (lf 565315) (lf 53332690001999) (lf 141304224686305)) (node (lf 53330676293663) (lf 8560262142083443753096) (lf 15637979301) (lf 3547567)) (node (lf 7315365933) (lf 132505178579145) (lf 16980484301) (lf 3252619))) (node (node (node (lf 9731907719) (lf 116560312827956) (lf 9731907719) (lf 9731907719)) (lf 9224227824150620029082) (lf 16846135515) (lf 16443416757)) (node (node (lf 14496825480) (lf 139653010145376) (lf 14496825480) (lf 14496825480)) (lf 14295834821) (lf 123710025195679) (lf 3449251)) (node (lf 417827) (lf 6241755205) (lf 108203214782563297027211302) (lf 3244363)) (node (lf 7449600047) (lf 6107619411) (lf 140203907735783) (lf 3359103))) (node (node (node (lf 9887797121270329483268) (lf 15435874368) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 139100906021045) (lf 68725987057693) (lf 16980598971)) (node (node (lf 120407194820755) (lf 138554572243056) (lf 120407194820755) (lf 120407194820755)) (lf 118211393167559) (lf 9371950412022486253726) (lf 3326235)) (node (lf 10846892702916925472774) (lf 5302181903) (lf 13282160193960348811304) (lf 3490135)) (node (lf 35737416605713) (lf 9003002018649834406084) (lf 13577312605488242360368) (lf 9664659472)))) (node (node (node (node (lf 1204359) (lf 117658348077086) (lf 1204359) (lf 1204359)) (lf 1466515) (lf 122060220809414) (lf 1007699)) (node (node (lf 114908697059465) (lf 116561655005256) (lf 114908697059465) (lf 114908697059465)) (lf 140200551866527) (lf 139103053717661) (lf 14093884496544365527102)) (node (lf 122608365592719) (lf 99135754527527676485861384) (lf 141302345441441) (lf 3424565)) (node (lf 1044928033423917192) (lf 53331750363153) (lf 68727060930637) (lf 3309933))) (node (node (node (lf 1543577607) (lf 13087604776) (lf 1543577607) (lf 1543577607)) (lf 4362510377) (lf 15101272279) (lf 2007157)) (node (node (lf 46732801122323) (lf 123159664394326) (lf 46732801122323) (lf 46732801122323)) (lf 1614019) (lf 53332689936415) (lf 141304157569248)) (node (lf 53330676293649) (lf 1794253) (lf 1099008067021586596) (lf 3293509)) (node (lf 15906250925) (lf 132505178579089) (lf 9298240007368015970476) (lf 3449251))) (node (node (node (lf 13490004103) (lf 12080472116) (lf 13490004103) (lf 13490004103)) (lf 68723570860085) (lf 14698569883) (lf 8523800679)) (node (node (lf 14496825480) (lf 15436021862) (lf 14496825480) (lf 14496825480)) (lf 117111747289221) (lf 140202833862863) (lf 3178765)) (node (lf 99517413531813) (lf 14832771277) (lf 1071984270166999206) (lf 3359055)) (node (lf 12819226791) (lf 14295916691) (lf 140203907735727) (lf 3473791))) (node (node (node (lf 112711552868493) (lf 983104) (lf 112711552868493) (lf 112711552868493)) (lf 139100905971869) (lf 68725718491165) (lf 68727732019261)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (lf 118210990497927) (lf 53332689952801) (lf 3359007)) (node (lf 15503532199) (lf 14027448519) (lf 132506789404873) (lf 3318163)) (node (lf 62126769446929) (lf 1098999269653364932) (lf 141303419363537) (lf 98966515908636)))) (node (node (node (node (lf 4630585349) (lf 15771877406) (lf 4630585349) (lf 4630585349)) (lf 4094074901) (lf 66526426882133) (lf 111830139851395718072385586)) (node (node (lf 7674638247921714299016) (lf 15772221512) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 140200551768223) (lf 9298167940976811344028) (lf 1153061709118554334)) (node (lf 999903581619609742) (lf 114912455614601) (lf 9445746397716005191840) (lf 3178813)) (node (lf 1433773) (lf 101553901350691461298487312) (lf 13429734148749316948012) (lf 3309935))) (node (node (node (lf 11208302727) (lf 131952670539816) (lf 11208302727) (lf 11208302727)) (lf 4094124083) (lf 14564368585) (lf 8389566549)) (node (node (lf 46732801122309) (lf 14362280022) (lf 46732801122309) (lf 46732801122309)) (lf 1613893) (lf 69825364451359) (lf 3227907)) (node (lf 10805829777) (lf 1925327) (lf 1099008067021340836) (lf 3375433)) (node (lf 12684992653) (lf 8855446076609906966728) (lf 62129856897071) (lf 3187075))) (node (node (node (lf 11342520453) (lf 138550545711156) (lf 11342520453) (lf 11342520453)) (lf 68723839311925) (lf 68725987057755) (lf 2056315)) (node (node (lf 50029859676187) (lf 16108052592) (lf 50029859676187) (lf 50029859676187)) (lf 1630279) (lf 122610245099679) (lf 3326229)) (node (lf 12148088997) (lf 13758931085) (lf 1908841) (lf 3391829)) (node (lf 16040583343) (lf 8043744303020015894674) (lf 131407143362735) (lf 86871082516496))) (node (node (node (lf 17043571204103) (lf 14228676692) (lf 17043571204103) (lf 17043571204103)) (lf 1135011022429847708) (lf 123709890977949) (lf 14020088513050138345532)) (node (lf 121508719730843) (lf 7896134315035445444742) (lf 12986944728738600452128) (lf 3227941)) (node (lf 15503515783) (lf 14966972615) (lf 16175145129) (lf 3473761)) (node (lf 97318390276241) (lf 52232641372183) (lf 8892402629997261095088) (lf 116558702215196)))) (node (node (node (node (lf 4630683653) (lf 139648580960286) (lf 4630683653) (lf 4630683653)) (lf 134153036538034) (lf 53332287332425) (lf 2007219)) (node (node (lf 1204243) (lf 139651399532616) (lf 1204243) (lf 1204243)) (lf 4362592289) (lf 1826911) (lf 1148555359906676926)) (node (lf 35736342749213) (lf 7969930299079227113608) (lf 1859683) (lf 3440961)) (node (lf 1417261) (lf 132506252353743) (lf 16175177901) (lf 3457393))) (node (node (node (lf 13356032135) (lf 12080119860) (lf 13356032135) (lf 13356032135)) (lf 12685107379) (lf 6376087579) (lf 16980549845)) (node (node (lf 1252017190627065862) (lf 15033262176) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 11953868503918561476612) (lf 69825364353055) (lf 3318163)) (node (lf 15100813457) (lf 1679437) (lf 108203214782563847118798918) (lf 3490121)) (node (lf 1433647) (lf 1728595) (lf 69826438291503) (lf 3416479))) (node (node (node (lf 13490266249) (lf 13422362688) (lf 13490266249) (lf 13490266249)) (lf 68723570810909) (lf 53332555767885) (lf 8523833435)) (node (node (lf 120407194837147) (lf 16913358972) (lf 120407194837147) (lf 120407194837147)) (lf 47833655336967) (lf 140202699579551) (lf 3293463)) (node (lf 12148056197) (lf 6376005711) (lf 66527500754985) (lf 3359063)) (node (lf 35737416622097) (lf 102762089264516544363790356) (lf 1974385) (lf 116557896908816))) (node (node (node (lf 96217938927759) (lf 1597547) (lf 96217938927759) (lf 96217938927759)) (lf 69823350956091) (lf 123709890928845) (lf 9445872513900345000124)) (node (lf 990895282853224588) (lf 1646665) (lf 123710025179345) (lf 3162411)) (node (lf 92919941079177) (lf 16040714383) (lf 909419) (lf 3228003)) (node (lf 1466419) (lf 103367511432038939215151126) (lf 1007733) (lf 131951865233436))))) (node (node (node (node (node (lf 1106053) (lf 10603724830) (lf 1106053) (lf 1106053)) (lf 12550840499) (lf 122060287959250) (lf 974931)) (node (node (lf 44533509398543) (lf 16912449603) (lf 44533509398543) (lf 44533509398543)) (lf 69823216607263) (lf 139103322218653) (lf 14093884496544902529118)) (node (lf 86441664369572614550798358) (lf 99135164195684672269221896) (lf 141302345474265) (lf 3309875)) (node (lf 792726454291169416) (lf 53331750395977) (lf 1925347) (lf 3457383))) (node (node (node (lf 13221798021) (lf 98967321215016) (lf 13221798021) (lf 13221798021)) (lf 1458342) (lf 119311441764553) (lf 1859763)) (node (node (lf 115460667555987) (lf 14228062292) (lf 115460667555987) (lf 115460667555987)) (lf 581699) (lf 69825498701911) (lf 141304291885296)) (node (lf 35736342732817) (lf 12175328519692063703106) (lf 15906414757) (lf 3178821)) (node (lf 90673421238059478307602444) (lf 114912724066449) (lf 16980484269) (lf 3375481))) (node (node (node (lf 92918464454791) (lf 117659824472116) (lf 92918464454791) (lf 92918464454791)) (lf 1548349) (lf 14832853147) (lf 8523817079)) (node (node (lf 1769632) (lf 15435915366) (lf 1769632) (lf 1769632)) (lf 117111478853765) (lf 123710025162959) (lf 3514795)) (node (lf 811043) (lf 7315497029) (lf 128108608413863) (lf 3260747)) (node (lf 11879702695) (lf 5839151123) (lf 132507192058063) (lf 3383707))) (node (node (node (lf 86321394720901) (lf 876608) (lf 86321394720901) (lf 86321394720901)) (lf 139100906021021) (lf 68725718556749) (lf 17114816731)) (node (node (lf 837756402579759250) (lf 139654083887216) (lf 837756402579759250) (lf 837756402579759250)) (lf 127007486189767) (lf 1843297) (lf 3391773)) (node (lf 11745435815) (lf 7449862223) (lf 16175145191) (lf 3359067)) (node (lf 62126769446957) (lf 990910679573217476) (lf 13577312604388730732592) (lf 139647641436176)))) (node (node (node (node (lf 1597575) (lf 123155906297886) (lf 1597575) (lf 1597575)) (lf 12550824083) (lf 1777753) (lf 1007667)) (node (node (lf 114909770817673) (lf 123158724870216) (lf 114909770817673) (lf 114909770817673)) (lf 12819226783) (lf 139103053652125) (lf 14093884494345342271550)) (node (lf 855771900802187406) (lf 114912455614661) (lf 141302345375905) (lf 3506485)) (node (lf 1044931881915957384) (lf 62127843385361) (lf 68727060930605) (lf 3342701))) (node (node (node (lf 1543626759) (lf 123156577386536) (lf 1543626759) (lf 1543626759)) (lf 8120705077) (lf 14564384969) (lf 8389599349)) (node (node (lf 29139004465157) (lf 126458199326806) (lf 29139004465157) (lf 29139004465157)) (lf 1630403) (lf 69825498701855) (lf 3162371)) (node (lf 10805829789) (lf 1925325) (lf 1062977070576468132) (lf 3342661)) (node (lf 12684992677) (lf 132506252353737) (lf 1957999) (lf 3473785))) (node (node (node (lf 110512261111943) (lf 15772057652) (lf 110512261111943) (lf 110512261111943)) (lf 68723570860061) (lf 9224371956933029675162) (lf 8523800663)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 13758931077) (lf 123710025097375) (lf 3457297)) (node (lf 95119098552453) (lf 15906513101) (lf 1044962122311188646) (lf 3178833)) (node (lf 11745419407) (lf 14698602707) (lf 132507191861423) (lf 3506559))) (node (node (node (lf 112711552835717) (lf 16912449600) (lf 112711552835717) (lf 112711552835717)) (lf 139100905906333) (lf 105181121517887267174711324) (lf 14020088513050675347548)) (node (lf 51129237069845) (lf 127007083520135) (lf 12986944728738600517712) (lf 3440927)) (node (lf 127004935774343) (lf 14966989007) (lf 132506789404841) (lf 3375457)) (node (lf 97318524493969) (lf 1098999269854716100) (lf 141303419117745) (lf 10469507100)))) (node (node (node (node (lf 1409392645) (lf 131951999451166) (lf 1409392645) (lf 1409392645)) (lf 93091568025196665124454420) (lf 53332287348809) (lf 2056437)) (node (node (lf 7674638256168252850316) (lf 131954818023496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1144019321196232862) (lf 9298167940976811278492) (lf 1153061709118554302)) (node (lf 999903581552459918) (lf 119311039013061) (lf 9445746397716005126304) (lf 3350935)) (node (lf 1532077) (lf 123709085573321) (lf 13429788191944845393964) (lf 3342703))) (node (node (node (lf 13355786375) (lf 11275272232) (lf 13355786375) (lf 13355786375)) (lf 4228341811) (lf 15101272265) (lf 8389566517)) (node (node (lf 10182836931262867980292) (lf 138552827412566) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 46734412161093) (lf 69825364418639) (lf 3252619)) (node (lf 15100813471) (lf 1794243) (lf 1892455) (lf 3408201)) (node (lf 15906349229) (lf 8265082710607389065360) (lf 69826572574799) (lf 3219847))) (node (node (node (lf 13490004101) (lf 139650057355316) (lf 13490004101) (lf 13490004101)) (lf 68723839311917) (lf 68725718605909) (lf 8523849851)) (node (node (lf 10404369013426366930962) (lf 983147) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 47834058006599) (lf 140202699612319) (lf 3211543)) (node (lf 11342749829) (lf 8707854109071898083468) (lf 66528037642343) (lf 3424597)) (node (lf 16040452239) (lf 1744981) (lf 8855513644349823500462) (lf 98965710602256))) (node (node (node (lf 25840603766799) (lf 14362894422) (lf 25840603766799) (lf 25840603766799)) (lf 1135011022027194524) (lf 139103053766869) (lf 14020088509751603462204)) (node (lf 846764701413228684) (lf 8486430125394151096454) (lf 12986944728738332016672) (lf 3211559)) (node (lf 1035923583082487942) (lf 16040714439) (lf 15638012073) (lf 3490145)) (node (lf 132503030833321) (lf 65427317907479) (lf 9445818464107209818288) (lf 123155772080156)))) (node (node (node (node (lf 4630814725) (lf 11274616867) (lf 4630814725) (lf 4630814725)) (lf 134152566751396) (lf 66526963769429) (lf 2056419)) (node (node (lf 1543675923) (lf 117661971955796) (lf 1543675923) (lf 1543675923)) (lf 35738221944865) (lf 53332690034775) (lf 141304359002353)) (node (lf 53328528793629) (lf 8560226109437932765320) (lf 13060772241828601151522) (lf 3473729)) (node (lf 4094042157) (lf 123709085573265) (lf 139104396091597) (lf 3482023))) (node (node (node (lf 1122313) (lf 12080144436) (lf 1122313) (lf 1122313)) (lf 12685107355) (lf 104576584825608357357961242) (lf 16980549813)) (node (node (lf 1252047976952643590) (lf 15772418144) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 117111747322053) (lf 105785658228184424664121374) (lf 3326211)) (node (lf 1008894837821505680) (lf 5436448837) (lf 108203214782563847118798886) (lf 3539273)) (node (lf 7449485359) (lf 5839167571) (lf 61029808201775) (lf 3441021))) (node (node (node (lf 15944059559941) (lf 14227767360) (lf 15944059559941) (lf 15944059559941)) (lf 68723570745373) (lf 68725987057749) (lf 8523833403)) (node (node (lf 120407060603027) (lf 17046683755) (lf 120407060603027) (lf 120407060603027)) (lf 56630687948871) (lf 140202699514015) (lf 3326231)) (node (lf 810742502202318980) (lf 7449747535) (lf 66528037642313) (lf 3408215)) (node (lf 62126769446959) (lf 102762974726248130400632852) (lf 62129856716849) (lf 126453501706256))) (node (node (node (lf 113810124972175) (lf 1925315) (lf 113810124972175) (lf 113810124972175)) (lf 35738356146207) (lf 139103322218709) (lf 9445872513899808129212)) (node (lf 1302559) (lf 44535120453701) (lf 141302345490649) (lf 3244331)) (node (lf 97318121824393) (lf 1712209) (lf 876643) (lf 3309923)) (node (lf 3959857203) (lf 103367511405016791359471638) (lf 958563) (lf 10469965852))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2236211841f1119 0x23be16d841707f1 0x23c6430841910c5 0x227e44f84191141) (w 0x227c20f84151159 0x1a0424687fe913f 0x882479c24704a6 0x89210cc2190c3a)) (q (w 0x195c3454221840a 0x23de1df83fc91eb 0x23e60d781b101ed 0x23ee303860d0d15) (w 0xfee200860707f5 0x100634186170cfd 0x1d7233fc4d90809 0x23f639a86838f8e))) (q (q (w 0x1dc447fc7bd0f75 0x240e279866f1203 0x1a5c482c1d10455 0x9bc0cd89078522) (w 0x14d2484c40104ce 0x202297c52f0c32 0x189c2a6453583ae 0x24362d886889217)) (q (w 0x19e2487c6210d29 0x244631e86630b32 0x244e26784c50675 0xf9e1f7861b07cd) (w 0xfbe31e86610cf1 0x24561df841307bd 0x1ee448bc7c70f89 0x12ec339868b1233)))) (q (q (q (w 0x102a48dc6570c9e 0x3aa48ec4c705ca 0x215248fc20d0416 0x23a2490c8510b32) (w 0x4dc06549238c7e 0x249e0aa818c924b 0x24a644c8435114d 0x24ae46084371131)) (q (w 0x2112373c7bd0dcd 0x1e9a496c843086a 0x1d4a497c7c50f8e 0x24ce3ae89318f8e) (w 0x21c4435859907dd 0x19f249ac85f10de 0x1f1c3b749378cc2 0x13dc49dc7c51273))) (q (q (w 0xfe449983e0927b 0x1b2c3d08614927f 0x250620c84f68f43 0x19f24a1c1371031) (w 0x2516350866104d6 0xf244a3c4dd080d 0x211c402884510ae 0x1e1c3cf87629293)) (q (w 0x253614982289297 0x1d524a7c2930449 0x254e3b889518f7a 0x2556414857710b9) (w 0x1d724abc5770a55 0x25661fc89399272 0x1dda4adc16d0a9d 0x13dc39087778ef2))))) (q (q (q (q (w 0x1ddc27a495d8542 0xbac204495f8f9e 0x258e3d6875692c3 0x132c20349658dd2) (w 0xfe4306868692cf 0x25ae15f83e492d3 0x25b642e843710c5 0x102a4b7c6610cf5)) (q (w 0x25ce26e897185da 0x25c24bac64507d1 0x1f1c38c49778992 0x25ee350893692f3) (w 0x2f24bec7c70f71 0x4bc08846d78dae 0x26062cc840092ff 0x229a35ec6bd0db9))) (q (q (w 0x18f442246dd8c7a 0x1db43a449838c7e 0x26160c983270e02 0x89a4c3c5cd0335) (w 0xda44b4498982d6 0x18041f1436586ca 0x1b0438143dd87ba 0xf241f447038326)) (q (w 0x262e0b5822892d3 0x2636136863f0cf9 0x3124c7c64f11d5 0x1e9436c4991825e) (w 0x264e09788188db3 0x1b7a4cac2050439 0x6a40cd46df8d82 0x1c2e3de870a932f)))) (q (q (q (w 0x1002442c8850025 0x266e24789998b3e 0x267644c842f1169 0x4a4cfc95309f1) (w 0x5b42a849a1841a 0x2696136821c9347 0x66a4d3c1670451 0x25e43e249a98516)) (q (w 0xf8e4cf83e292f3 0x218a4d5c7790eb1 0x4bc40749ad8276 0x1eb43d5480f8276) (w 0x26c64a887a8935f 0x3124b8c4c112e1 0x132c20549b38276 0x26de3e38782936b))) (q (q (w 0x89a4dcc65d0d15 0x120c28849bb8c52 0x1c063808192937b 0x89a4dfc3770bb5) (w 0x26860b682ef1342 0x24244e0c61d0cf1 0x270e4d886529213 0x17ea4e2c1f70321)) (q (w 0x4a4e3c5a103ee 0x6cc2f948099012 0x26924e4c5790322 0x1efa4d2c2050c7e) (w 0x119433949cb8f5a 0x273e16283ea939b 0x19ca4e8c4510ce5 0xb1429849d38c06)))))) (q (q (q (q (q (w 0x275e3d6876093ab 0x276e1fc89d98f96 0x1dcc4eec7ad0e71 0x1a524efc4f70616) (w 0x1ce418549e18cc2 0x1e9435a49e38d8a 0x16b24f2c0050dfe 0x279e29585310366)) (q (w 0x16b40d681b30321 0x994135819a93d3 0x27b6311869c93d7 0x27be36187bb0ce5) (w 0x13e44f8c9010ce5 0x27d625383f893e7 0x254c1ed49f78c9e 0x37423d844e93f3))) (q (q (w 0x27f62d2852a93f7 0x66a4ffc5a50a59 0x14b2500c26704de 0x24ec3454a0382aa) (w 0xa0c25784f7140b 0x1afe36086be940f 0x87414481af0335 0x1b061028221043e)) (q (w 0x1ee2504c20b0c55 0x1de43b24a0b8d06 0x1ac439382ba8ecb 0x66a506c3270e82) (w 0xa6447a4a0f8416 0x1ee43e584f30ce6 0x1d8436586c50ede 0xefc32783f90eba)))) (q (q (q (w 0xa6622f86350cae 0xf7a365c6570cdd 0x18e4230875d8166 0x284632b86728ec3) (w 0x13ca509c90109f1 0x254c279495992b2 0x27c64f884f2942b 0x6b62fc81ad0be1)) (q (w 0x66a50bc93909e5 0x1de439e4a198cd2 0x28761c884f69437 0xf7a4b1c9630f7d) (w 0x1d6450fc6730c1a 0x1c3c36286c70f7e 0x1ad400246c78e1a 0x18d436346b58d6e))) (q (q (w 0x1b143ab83de8d6f 0xf7c49989f48d8b 0x44a363c3bf0c9e 0xd1c337470d81b6) (w 0x1ac43c585948eb3 0x8924fac3270e82 0x86a510c173141e 0xe343eb4a23840a)) (q (w 0x289e0b4819a944b 0x64a364c6c90e21 0x564511471193ca 0x1bfe37f819293cb) (w 0x66a3a2c745064d 0x1fbc131c26904c6 0x18343394a2990d2 0x1b0c3aa87bb07b6))))) (q (q (q (q (w 0x1e763cf879c8d87 0x13e42f387bb8eea 0x135c06e844e9457 0x6bc10e4a2d8cce) (w 0x1cee3cf873a945f 0x14b2518c4610fd9 0x183c3454a338b4e 0x28de22e83da946b)) (q (w 0x1abe35886af0009 0xa62358c46109e5 0x9e41104299894e 0x28662c48a189473) (w 0x20f451dc2930441 0x27da51ec871100e 0x1a5a50bc4a7142e 0xefc4fb4a3f8cc2))) (q (q (w 0x290e16885309483 0x25a522c2930d39 0x24e427b4a4780d2 0x292e16283249493) (w 0x18aa526c2c507c9 0x29a527c3cd041a 0xf34528c20d01b2 0x29560b6882894a7)) (q (w 0x1b1a52bc23b0441 0x24a52cc63908c2 0x2cc52c4a5b80a2 0x297602c809894b3) (w 0x1d8252fc48d07d1 0x267e1df8461133e 0x217a530c12f018d 0xf242034a638256)))) (q (q (q (w 0x299e01f80c294cb 0x296a534c9d707f1 0x73c0404a5b80ce 0x29ae02e80cc8103) (w 0x1fba536c1ed0541 0x57410f4a6f84ba 0x29760fc8a5c82bb 0x9ce139819704ed)) (q (w 0x9de25d82830d15 0x2454538c9630ce5 0x18dc12e80b308d6 0x29d60e7808294e7) (w 0x29de1ff86110a79 0xf7a53cc205044d 0x195c2358a7194e2 0x1f404c4a7b8c6a))) (q (q (w 0x29fe2d8868694fb 0x2612540c46b07bd 0x1f2a06ac0d301aa 0x65c14b4a838f5a) (w 0x14842a74a85832a 0x2a262e9819a950f 0x1012545c4c70809 0x1022546c3cf0982)) (q (w 0x190c10e4a8f87a2 0x2a4e49983de9523 0x1e0a54ac38f0fad 0x1edc394478392fa) (w 0x150c4a583fe8e53 0x25f601e82269297 0x261254bc3770bb1 0x150254cc5bb0b7a))))))) (q (q (q (q (q (q (w 0x23f41844a9b8c22 0x2a76290854c91fb 0x5da3cdc7ad0f35 0x26ec1128a9f839a) (w 0x25f454f4aa18c52 0x2a7e2048227044a 0x104c48a893307fd 0x24561df865105b6)) (q (w 0x14f2499c5af0a85 0x11ac3394aa38c16 0x2a0e5418784954b 0x20123e2c9310f89) (w 0x244e420884f1226 0x14623c3c79f0f0d 0x332498c39d098e 0xb542a94aa780ae))) (q (q (w 0x5841134aa98b5e 0x1ce63cd87389557 0x1eaa556c1730445 0x194c33989cb9396) (w 0x2ac63178657155f 0xfec559c6830f4d 0x2ad620d82db0ca6 0x191c20a846b1561)) (q (w 0x2ae64978652956f 0xefc3298ab307f9 0x36c1224abb882a 0x191c55c88f4957b) (w 0x2afe2128a649573 0xf7a560c0210431 0x14ca4d8c6531362 0x166433d4ac38b16)))) (q (q (q (w 0x265e0e48996958b 0x194a563c0370a9d 0x1cf639e87790f62 0x270c54047798616) (w 0x2acc3294ac9882a 0x18c43258aba9567 0x1864313821a9577 0x1864313821e9597)) (q (w 0x19141e483ea959b 0x1afe35f8004959f 0x3c4079806101a9 0x132420540d58236) (w 0x576321815c95a3 0xa5a569c64f04ed 0x15cc2fd4ad58476 0xfe408280f095af))) (q (q (w 0x1ef43d6875f0dd2 0x246a374c7550eae 0xa444d447558506 0x246e1028a908eaf) (w 0x6bc4d4c643043d 0x814110823b04ea 0x31c48d813b0cd6 0x241e33089069237)) (q (w 0x81411081cd044d 0xa844bc868e95b3 0x2b640cd49798b62 0x2b761358adb84ca) (w 0x87448d88e911b2 0x246e48d8923040a 0x16c42f287390615 0x295c13a4739871e))))) (q (q (q (q (w 0x248e55983f884eb 0x295e1108ad915a9 0x2ace31883bf1591 0x87c0d7886915b5) (w 0x4ec13a8205043a 0x81410e821f035e 0x9d6321891b0466 0x81448dca2f043d)) (q (w 0x1eaa517c2210eae 0x1324203479b8f36 0x9d613a80c68f57 0x2b2625d828312f1) (w 0x58456ac2790451 0x2b7e2d885e295b7 0x2aca570c6431235 0x2b843ab4ab38c96))) (q (q (w 0x1d52570c8710442 0x2b8e12c846b0c6a 0xa84391c7250e45 0xa82573c7d115cb) (w 0x73c08a4ae98506 0x8720e7c28f0452 0x21a4102863f15ba 0x91c55b8a2895bb)) (q (w 0x2b744378ad91522 0x10b44308563040a 0x139c4b6843310be 0x88213ac27510da) (w 0x9d45704a298eae 0xff213ac20510d2 0x195c25d827713b2 0x1b0452b4a918c9e)))) (q (q (q (w 0x1b06102821d15b2 0x2364102891b1452 0x9d613a82330c86 0x252a52bc2db0611) (w 0x252e32785b105b6 0x2ade102890713d5 0x2b761d7856d0645 0xfa23c2c7ad0f09)) (q (w 0x82c11247ad88fe 0x2ae63178ab895c3 0x8c4575c2331079 0x2cc5404aed84ea) (w 0x14842a54aef8c72 0xfe416d88cc95e3 0x2bd616d83f895e7 0x29a63e584bb14d1))) (q (q (w 0x214c57bc22d10d9 0x9da13acaed04ea 0x193c141865715ce 0x1bc639286f095cf) (w 0x2b724c7c64b131d 0x195c13b4add85de 0x1a642e68a1884ef 0xa3434c4aed8d36)) (q (w 0x14d257cca190336 0xe453a453586fa 0xe601c808094eb 0xbea040c5850bb5) (w 0x16142eb42fb855e 0xbde15782f68baf 0xf5217ac2af05e9 0xab416943d58562)))))) (q (q (q (q (q (w 0x176e215891c85a7 0x176217cc2af05f1 0x160c2d645d98b0a 0x24762c289be8b5b) (w 0x2a5a4dfc429159d 0x15ec2c94a978b0a 0x165e2bd85968b27 0x5922cac57b0b29)) (q (w 0x51410141438286 0x59615282bc828b 0xb8a101c2a50575 0x15f42e142bb854e) (w 0xb8e2be85c0857b 0x52a28fc57f0a3d 0x18fc4a241418282 0x170621589768297))) (q (q (w 0x27522e1c63b13fd 0x18ec51949458c82 0x27562088a4092ef 0x290a4ffc13914b5) (w 0x19141f54a338c82 0x23be32888ee9483 0x1a2a521c64d1219 0x18d45404a5b8c8e)) (q (w 0x9de32782769503 0x2722558c6471561 0x104436349c983ee 0xa6620882988d8f) (w 0x267a4f4c58313d1 0x18f4479499f8822 0x268615789a091e7 0x2ad21b2c4b706c9)))) (q (q (q (w 0x19445644ab58ca2 0x25e632689789593 0x2a624a5c5591295 0x156439c4a998afa) (w 0x242633089088e73 0x1235dc6bb0009 0x1ae400246b38d66 0x28e36880a2800b)) (q (w 0x69a0c9c6fd0325 0x1c1c0a241a78e0a 0x8e63898238828b 0xc9a35cc741064d) (w 0x1d1c19346d18e86 0x1c163a483268dfb 0xdaa193c74b064d 0x1d9c21f436b8e9a))) (q (q (w 0x1c1e3be851e887f 0x147a389c7810a3d 0x1e8c30a451f8efe 0x1bb63e386ec8c2b) (w 0x10fa1b5c7c706d5 0x1ef411c443f8f8e 0x18563de86148473 0x1baa367c79f0d9d)) (q (w 0x1c9405146eb8e4a 0x69e39281a68147 0x64a392c7b50e61 0x1ed435c41938f6a) (w 0x1ace3db86b28d73 0x1bd2368c7b70da1 0x1e9437c46f58f4a 0x1cae3d2872a8df3))))) (q (q (q (q (w 0x1c1a398c7a50e65 0x1e4c00247078f4a 0x1bf63c986fc800b 0x1cb2371c76d0dc5) (w 0x1db435d472d8eda 0x1c163b687048d77 0x1b52372c7170dc9 0x21fc00946d58e2e)) (q (w 0xcc619880128e2f 0x4a158c2b10025 0x21f400942ad855a 0xa8e15180128e67) (w 0x4a157c2af0025 0xcac00942b38566 0xcde19b80128657 0x4a3a0c82d0025))) (q (q (w 0x21d4009474390e6 0x1d2642d80128e8f 0x4a3a5c8890025 0x2204009474d9116) (w 0x1db643b80128ecf 0x4a3bec87b0025 0x2104009477f90f2 0x4e3f880128f03)) (q (w 0xcea008c0110675 0x3c19d400b8016 0xcee0a38712801f 0x1c1a28fc1470a3d) (w 0x28841144147828e 0x1c4e2088a588e0f 0x281a1b2c64f06c9 0x156c55a4793824a)))) (q (q (q (w 0x1e8e0268adc8f3f 0x1e961d785731495 0x2c00780111109 0xb2419247b591b2) (w 0x9c23dbc573075e 0x19e42fd866503ee 0x15d431d85990802 0x2bbc37489148f7b)) (q (w 0xb6c1df80b304ba 0xea42f846e988d6 0x133400747c78b36 0x6dc33e47f18986) (w 0x7ee0e481fa905b 0x21060aa8209043d 0xfaa42dc7570449 0x15e41914873856a))) (q (q (w 0xb6c4254875875e 0x16c442548779086 0x54c10f487990a2 0x23da43dc63f040a) (w 0x1fb243ec64b082a 0xac243fc25504b2 0x1442440c9bb02d6 0x222e2668889873a)) (q (w 0x634111828b132d 0x17142b7890b031e 0x1944374428b82da 0x15bc48546e98826) (w 0x1e6c2f34a078b8a 0x28862af838f0ca6 0x292e2e2816d0a99 0x23ca52cc5750a42)))))))) (q (q (q (q (q (q (q (w 0xad41f648f38b16 0x2b3e3308698956b 0xc9a4dcc4a11371 0x13ca1c2c3850712) (w 0x81c55e43898946 0x15ec2be85e28947 0x13541e789fa95bb 0xf4405349fb8cc6)) (q (w 0x36457ec20915f7 0x1c143c6859695ff 0x26e449d84f29603 0xe22581c4530942) (w 0x23ec1ef438988a6 0x1dc43b78951122e 0x134c3da4b0589e6 0x2c261aa8072960f))) (q (q (w 0x1ed2585c48912d5 0x1d22586c4db09aa 0x2c3e005800f0022 0x236a142c2850d15) (w 0x2c462bd85810ce2 0x19ba130c71504c1 0x136c20547158b02 0x2c5632d86729627)) (q (w 0xa941ed424f849e 0xbac20242a98552 0xf242138406962f 0x2c6e34f89e09633) (w 0x278258ec293159d 0x7444f54b1f8b8a 0x15ec38a4b218b0a 0x67e0cf86768e2b)))) (q (q (q (w 0x150258ac24b1629 0x17e2591c0310066 0x15f43434b258b8a 0x197c52d4b278b02) (w 0x1a7c4354b2984fa 0x2cb643788711657 0xab2597c69f0ff9 0x6840cf4b31804e)) (q (w 0xf242138960833f 0x2cd650d87b09667 0x1a2a59bc5c50aa1 0x21a45874b3984f2) (w 0x2cee3148406961f 0x278259ec65f0d11 0x1e1c3d74b3f8b96 0x2d0e2d0896e9683))) (q (q (w 0x24da5a2c63f04d6 0x441574b478d3e 0x2d2e2c585fa9693 0x1c02388c2570e21) (w 0x15320edc1db03c6 0x2d120f1c5c902e6 0x3c3b64b4d8d3e 0x1db645980110016)) (q (w 0x10225a7c2ed0811 0x1d5c34c4b518792 0x2d16330869f168a 0x1a325a9c3c90819) (w 0x245c346c68f0c06 0x123c23d87b48d1f 0x2d5e332868096ab 0x2c5a5acc6630f69))))) (q (q (q (q (w 0xc8a58bc4270792 0x1ed25adc56d05d6 0x19ea5aec399074a 0x17242a84b5f8cca) (w 0x2d8e1e8840c96c3 0x2cc25b2c65713e1 0x12843a24b31801e 0x1a3c3b74b678956)) (q (w 0x2da622884f28d1f 0x23825b5c36d0769 0x2db62c285890d2a 0x10225b7c6550d2d) (w 0xbb45a44b7185e6 0x3c3b34b4985ca 0x13d25b9c8d50022 0xb0c1924b758f76))) (q (q (w 0xc8c011831a96ef 0x254e4a983de96f3 0x7542eb4b7b89e6 0x2dfe56789e116fb) (w 0x1a1a5c0c3d10561 0x1a1a49dc4f31276 0x12241f74b838cae 0x1f404b4b858b3e)) (q (w 0xa5434b407d83e6 0x1cb43c64b878b9a 0x14f2396c5950406 0x1d225c4c35f06b6) (w 0x26404d807b00ce 0x2e2e25684f680cf 0x88a5c6c161031d 0x134c2024b8f82ce)))) (q (q (q (w 0x292e2b78a4a9723 0x182c34e85af0a7d 0x23fc4db86730caa 0x192432987a90f4e) (w 0x181c3068aae9727 0x2e564d78652955f 0x13cc4f887730c06 0x2e6612a8670972f)) (q (w 0x125624d832d0929 0x2f224dc7770f61 0x107c3584b9b8db6 0x1a5a5cec12b0d63) (w 0xefc4d84b9f8bae 0xbac54749b1882a 0x2e8e21b80c69743 0x814419891b10b5))) (q (q (w 0x20cc36088270c86 0x19e25d2c8270c86 0x8bc5d24ba78d4a 0x194a5d2c829106e) (w 0x11fc1f34ba98ab6 0x194c3e089d29757 0x274e4a887a91356 0x1ce25d6c4210ca5)) (q (w 0xdc17b473985b6 0x2ebe2038409098e 0x2b1a4b3c42d12cd 0x166c2fd4ac7806a) (w 0x240648084f49763 0x2ece11380350191 0x24e6279893907f9 0x13da5dac2db12b1)))))) (q (q (q (q (q (w 0x8925dbc6530936 0x27bc3e44bb98c52 0x97447a8bbb8cae 0x18344f84bbd88ca) (w 0x254431c8aef04ba 0x2efe22f84f30ee2 0xf40e8854902ed 0x2f0e2af86529783)) (q (w 0x2ede2af838b176d 0x179a5e2c9bb0811 0x1341584bc78722 0x7b41c88a2a9793) (w 0x2f2e1ba82f69457 0x2f362d982d90a79 0x12bc5e7c5b10d19 0x1eec27c4bd18506))) (q (q (w 0x2b0406447bb8bca 0x27c430689389583 0x2f56566853097a7 0xc7a0aec20502b9) (w 0x284c33b4bd786fe 0x188c29a869c9427 0x194c24d84ee8a6b 0x88a5ecc64b0952)) (q (w 0x2a6c4774bdb9216 0x1a0c4db81611537 0x194c13c87a70452 0x156c325862f1572) (w 0x149c1f64bdd85b6 0x87431186290d02 0x267e095899e97bf 0x2f8609284a909ed)))) (q (q (q (w 0x14b25f1c1d10451 0xc0c2a04be58a42 0x1dbc33984ef0c16 0x1a0c47f86c30f0e) (w 0x18d4477875f0ec6 0xb6c328845f077e 0x2fa602880c297cf 0x24125f5c64f11e9)) (q (w 0x194447b490583aa 0x2fbe16d83fa97db 0xdaa502ca0509e5 0x1a0c2db82d706ca) (w 0x193453f4365922e 0x1a644828a1894ff 0x29325f8c7570d36 0x26dc53b4a4d8862))) (q (q (w 0xdfc2f24a778d06 0x9a44f24bf38a26 0x252e1df894a93cb 0x13ca066c0550199) (w 0x104425384610256 0x1a6c0eb811497eb 0x2fe632083e897ef 0xf9a4bac43312e9)) (q (w 0x1b340324bfb858e 0x2ffe173854a97fb 0x55410c4c018ba2 0x30162e286949807) (w 0x251e1e48429128d 0x19e259acb350611 0x1984603c5990c76 0x302e1b981149813))))) (q (q (q (q (w 0x2562420c6431081 0x6cc0af4c0d8952 0x304602e80c8981f 0x1022609c63d0f59) (w 0x30a60ac40706ea 0x306609a8c1780b2 0x306e1f4835107d5 0x1a6260ec12509e5)) (q (w 0x273a60fc69516fa 0x18f458549cf8c82 0x297e31e8a5e9617 0x153a610c3c90852) (w 0x308e177852102de 0xc72612c3a30a25 0x3a613c3a30582 0x14424b8c5db12e2))) (q (q (w 0x16645af4c298992 0x30ae0e485f696bf 0x25c23dbc0570f6d 0x25c602682ed184e) (w 0x14c2613c3cd139d 0x18ec5624c2d8a42 0x130c333844e958b 0xdbc1b8869a985f)) (q (w 0x7b41c785e49863 0x30d61e784069867 0x1a3261bc3cb07d1 0x1ac04d493d927a) (w 0xe642fc4c39875a 0x17ec1b885f29877 0x173e2e785f2987b 0xf6a61fc42914c9)))) (q (q (q (w 0x310e22f8c419386 0x29a4b4c42912d1 0x15c0644c45841a 0x312632083e4988f) (w 0x14aa625c20d044d 0x186c3128531181e 0x31361d78324981f 0x8cc4158155043d)) (q (w 0x8bc41f82050c86 0x5b40c6482b90b2 0x20ae4158882989f 0x19e25d6c6311759) (w 0x18ec33085990d3e 0x314e5a0865298a3 0xf9262ac05d0649 0xfba62bc47f0c7a))) (q (q (w 0x89a62cc47f0d42 0x191410f4c5b82da 0x317e18880c898bb 0x814630c15518b9) (w 0x26a610289a898c7 0x642632c43714d5 0x133459f4c678356 0x31a6149822a967f)) (q (w 0x26a2635c0e30489 0xa342514c6d82aa 0x101c1798b80851b 0x72c2ec44a38816) (w 0x554103821a8bb3 0x31be16f89d49703 0x28042e481f10be5 0x47c50a4c718802))))))) (q (q (q (q (q (q (w 0x57a50ac4610ec2 0x9b43f74027804e 0x15040e1814298e7 0x14844ad4c758a7a) (w 0x117c32b893a98ef 0x2f362ac8bcc98f3 0x31ee09681250fa9 0x2d5e0cd8a0116ad)) (q (w 0x31f605680b50d7d 0x3a63fc45f0d85 0x232a640c3970746 0x28fa465c55b0abe) (w 0x8ec0cd4c838eae 0x19f433c81b7190b 0x23540058b72990f 0x2e461e78b9096e7))) (q (q (w 0x273632b825d1399 0x32261c6812309ed 0x14c0a781f50315 0x322e216840a80a7) (w 0x25aa646c56b18ed 0xdf42eb496b88fa 0xd6c15d41d783ae 0x119412c89f0991f)) (q (w 0x324e15a852e9923 0x207a64ac4c91915 0x208c4128c6d0466 0x2d065a0853e903f) (w 0x249e0b5804b124d 0x2a725a0cb410ca5 0x18a410f4c9782e6 0x326e0aa87ad1933)))) (q (q (q (w 0x273a64ec15912ed 0xc1264fc3c9084e 0x18842064ca1868e 0x129c3434ca38d3a) (w 0xe3427c4ca58cae 0x2d860b48b60994f 0x30a654c435139d 0x19041f64cab8096)) (q (w 0x207c1178820995b 0x20862e58c3a903f 0x207e412881f1045 0x3232411c20b0445) (w 0x1a94603482585aa 0x30c02e84389877 0x1a7c5624caf818e 0x7be0f78a7c9963))) (q (q (w 0x11ba659c36f0a35 0x82c55e446f8682 0x32d60b68228957b 0x258265bc5a10801) (w 0x10943d64cb9885e 0x147a3d6c3c90c7a 0xaac0a3451f8556 0xcee155833a828f)) (q (w 0x25a2613c435184d 0x10bc5d049698c8a 0x1e9621887a49743 0x222a3d1c4370f45) (w 0x190c4f2488b8d46 0x29363208a4c93cb 0x1eda5afc63b16bd 0x190c5c047b7886e))))) (q (q (q (q (w 0x2d862b78b609703 0x25c2488c4771221 0x18dc4e64971885e 0x24d65968934939b) (w 0x2c02361c6350d85 0x192c4d84b018af6 0x274e31789d29363 0x252a557c601155d)) (q (w 0x194453b494b8826 0x1ba631c86e894ef 0x19a5dbc423176d 0x12dc1b240678262) (w 0x2e5e3178b9686cb 0x31c25f3c41717cd 0x106c5ee4c718ade 0x2e4e3178b9297bb))) (q (q (w 0x329265dc2331749 0x18c44d84ca58c9e 0x2ef631b8bbc9363 0x10221b2c38306c9) (w 0xc9a1c1ca8f1102 0x2cc265ec45308ba 0x1a844f04b318022 0x330624387ee997f)) (q (w 0x146a661c3530801 0x258c5404cc58762 0x18d430786130ce6 0x192c32888cc92c7) (w 0x331e16d853c9503 0xfe418283bd1569 0x1ec450d87a70d06 0xebc2188510956b)))) (q (q (q (w 0x332e01885429993 0x147c16e85b107fe 0xd9419387050d7e 0x26dc34186110c0a) (w 0x28ec40d451f903e 0x632302c85511da 0x13e2666c04b02d6 0x12fa24dc6530936)) (q (w 0xffa667c6d10ed6 0x1032668c65105b6 0x4bc0754cd3879e 0xf6a075c115022e) (w 0x23fc4a884670eb2 0x19cc00e8710822f 0x23fc4a883df07b6 0x1b4c05b4711903e))) (q (q (w 0x22e2369c81f0d5e 0x20723acc4af0952 0x1d663ac880d094e 0x316a406c5851511) (w 0x32cc28a481d8c3a 0xea424285169173 0x10962128c569513 0x17842f281a11601)) (q (w 0x315e12b86728343 0x3ec0e981b51909 0x74e089897f01f2 0x2a32642c0370815) (w 0x12c43434a8d85d6 0x29ac5d24cb38cba 0x12c425b898499ab 0x1a8458e4cd7903e)))))) (q (q (q (q (q (w 0x336e2d3867899b3 0x337627b834109e5 0x2a6206ac81f01a9 0x207c3574a99903e) (w 0x1640f80048d5f 0x1afa359c81f0d65 0x207c35a46bf903e 0x1aee40f86ba8d6b)) (q (w 0x1c0a380c81f0e01 0x207c37f4703903e 0x64e40f81928dff 0x76a4c2c81f1309) (w 0x207c63e41db903e 0x18263048a34903f 0x22d251ac63d07d1 0x22d251aca350792))) (q (q (w 0x28d44744c7d8852 0x2e3266fc45118fa 0xbfc18185410aea 0x238c3f283e100b2) (w 0xb8c4778cdf114e 0x1d443c881e50726 0x177c1af86d1130a 0x15f427984f719ba)) (q (w 0x764415860b0bfa 0x16642fa4303837e 0x304444c43938af2 0x103c3a8c41d0bbf) (w 0x2d7423b8c368f23 0xe4e471863d0726 0x2e36025816b031d 0xdd4271847707d1)))) (q (q (q (w 0x22d41e48409080e 0x139c1c98899082e 0x63a1c9c63d081e 0x233402c816d0ad6) (w 0x30de0f68bd10fca 0x23a43c888a70726 0x23d42d780ff0d0a 0x12bc141868d03b2)) (q (w 0x1c6c15083030f23 0x1a0c4db89ab0eee 0x494384870f0e16 0x26e447a868d11f6) (w 0xa0c257868b0cbe 0x1c2602c87de8607 0x1c3e4bc856b1199 0x1c3c3efc57511c5))) (q (q (w 0x12bc3c88c888e1f 0x1640b6818699bf 0x7b45e887e5119a 0x52438781d90fbe) (w 0x8b45d28303042e 0x182434585fd045e 0x1c3e1418125095e 0xa5c3efc241014d)) (q (w 0x23bc45a83d1044a 0x83466f876f0d06 0x22143f28899119a 0x16402e816702da) (w 0x7640c8818900aa 0xa0c47d80ff0d0a 0x261266fcccd095e 0x13d404483490346))))) (q (q (q (q (w 0xfc02e8899071a 0x32c610813e8113 0x22d4207841d114e 0x139c07f88ef1912) (w 0x26740644085810a 0x2e400f86b48693 0xff41f087450066 0x103c4948cdd13ee)) (q (w 0x22404283490192 0x15f425785bb0b7a 0x5b454e401f9056 0x1640fc8190810b) (w 0x16c400f88e30fca 0x1b3c3bb8085119a 0x1c7c390868312a2 0x337c15087190e36))) (q (q (w 0x85c0a488e90e1e 0x8bc1168ba50606 0x16bc30488fb024a 0x17f44dc88f50d1a) (w 0xa0c257868b0cbe 0x114451a88a6803f 0x13d4207841d082e 0x1f9444c838d1912)) (q (w 0x1afa042c05900ba 0x2a40838109005e 0x422044c0af01de 0x207c06b8107005e) (w 0x1da4044846f015a 0xd7c19386b90dca 0x15f427984f719ba 0x1c843bb87190dda)))) (q (q (q (w 0x2a420780c88153 0x23a43908777010a 0x2be0ec8c368153 0x103c1c98751114d) (w 0x35c03a810881df 0x1bc403ac6e30d76 0x32240f2877b0e02 0x30c4ce81390fca)) (q (w 0xc0e3ff81250192 0x4e437f81e50fc9 0xff405d80c30d6a 0x1c021c9c7ff0606) (w 0x1f9437881e500ea 0xe4c04280590ef6 0x49405980ad016a 0xb8c47780be80eb))) (q (q (w 0x41c0848369005e 0x1c0406787970d7a 0xf340f280a70e06 0x2264378809d041a) (w 0x1743bd88850fca 0x21402a804b00b2 0xbe0df857d024a 0xb54466856f1345)) (q (w 0x31f449489f711de 0x1d4453802f0192 0x6fc05788e301de 0x23a405482a103b2) (w 0x3fc34289d7045e 0x15f42d788fb024a 0x197c4dc88f50d1a 0x12bc345882b003e))))))))) (q (q (q (q (q (q (q (q (w 0x2ec083402f8506 0x2d440f80d70606 0x1b84044846f015a 0x1ae437e83270ed2) (w 0x13cc27b8cdd06be 0x8bc4748791010a 0x1bbc3b982a1037e 0x494415802f0e3a)) (q (w 0x26e447a868d0afa 0xa0c257868b0cbe 0x8b45d2401f803e 0xdd422084e2805f) (w 0x1d61e4840707d2 0x1c0200fc01f005d 0x207403a40858d76 0x229c0b68c7d178a))) (q (q (w 0x153203ac8b5119a 0x226290816d0ad6 0x1a342d788cd005e 0x191c32684af0506) (w 0xdc5e5401f803e 0x102420380c90a6e 0x105c45a83c900ea 0x117c4538c111132)) (q (w 0x139c34286371422 0x14dc5e540a9881e 0xf2403a8409080e 0x107420b88a7116a) (w 0x1d620784e71132 0x2e34342840f1822 0xfc41a440af83b2 0x207c19340bf85fa)))) (q (q (q (w 0xefc63782e107c2 0xad431c8b0313aa 0xbec191831f1252 0x235c41580bf116a) (w 0x2fe466864d05fa 0x149c4748b570ffd 0x117c23081510a52 0x2364191831f1252)) (q (w 0x3be02e82fd08a2 0x2754083c9290191 0x3bc16a82e5116a 0x63c0b68167017e) (w 0x2e3417e805d0322 0x1cc1be8094817f 0x18ec2cc8b570bea 0x2d2c33840738652))) (q (q (w 0x23a435486370cae 0x2042fa40ef8d0a 0x55c2cc807305c7 0x5b40b380ef02a2) (w 0x238c02c8191031e 0x2264644838b0fca 0x3374228837f017e 0x1a1405784f309ee)) (q (w 0x254425784e701fe 0x1f2c4eb87c911fe 0xa840ec87cf0eee 0x1c8c11788d9005e) (w 0x494141801f0fa2 0x22641c588e280e7 0xf92057c5770aea 0x22040c3863d0a4a))))) (q (q (q (q (w 0x1c025816b114e 0x226403a841d001a 0x11444748577081e 0x2bc27b84f50152) (w 0x764117802f00e6 0x1c8c47f87770542 0x7c3e887c90f9e 0x12bc14180ff0d0a)) (q (w 0x59c1134007824a 0x7e3408b570c46 0x199411381670335 0x166435540738c46) (w 0x1cc31d801f0cfa 0x6cc0d485f480eb 0x2be02c80ca8153 0x1be40a140bf8272))) (q (q (w 0x2fc3f240ef8dfe 0xe2c2f240bf8ffe 0x129c2088b048367 0x221402580ca8607) (w 0x3c3bf40cd819a 0xd2645f80110016 0x27da1afc6bf064d 0x18045ca43698832)) (q (w 0xf4420343938ee6 0x11be1a88cc287fb 0x19ec20086630925 0x189c30e8ac28a4b) (w 0x63c01081888a4f 0x14a620d83f88043 0x234235ec6231381 0x1532367c6470c92)))) (q (q (q (w 0x3f2370c6270ae2 0x1542371c1b9036e 0x321406246ed944e 0x128c17b840a8ddf) (w 0x1c860ad852e8e1f 0xb740b185bd0a85 0xc9c3a2881f028e 0xb5c2944163930a)) (q (w 0xcea3a8c647096e 0xcee16d82dd103e 0x9c236bc6b30dad 0x153a0ccc1950332) (w 0x1b4a3b4c16f05e6 0x127c3a24791813e 0x59c5074797894a 0x1c82494c22910b6))) (q (q (w 0x89c42d85470b52 0x1d5c34e42cf859e 0x1c8615b835e8b53 0xf9a4d1c45f1839) (w 0x154a163c2c7086a 0xdc17a49c182da 0x283e2b3854c93ab 0xaee3a287310575)) (q (w 0x19ea0a3c1470e89 0x1cc62c185890c7e 0x14ba51ac61d0a59 0x186c2064ac385a6) (w 0x2e561c8849a9697 0x2a62486c6571219 0x12d634488f5096a 0x32a61bc58f1309)))))) (q (q (q (q (q (w 0xc12642c05d085e 0xf243154cc385b6 0x337610285870b12 0x9c2954cdf8c8a) (w 0x9d45d240278a5a 0x18ac32288a499c3 0x161c2c483bd077e 0x1a74149881499c7)) (q (w 0x16142c4849d0952 0x339e09c80c499cb 0x280a674ccbb11b1 0x1092501c5870b06) (w 0x26ec20344258792 0x33b6117884e99d7 0x27062c385851381 0x33be02e84371249))) (q (q (w 0x33c61178a03109d 0x280a679c22f10d1 0x33cc4278a038c86 0x280e5018cec99eb) (w 0x33de1178a79109d 0x33e612482510e05 0x54e02a81530319 0x2a6a674cce910d1)) (q (w 0x33dc4344a9b85b6 0x2b5447d4cf791b2 0x213c66e88a499f7 0x337631686330c62) (w 0x60667b818119e9 0x2a6a67ac03d0811 0xbda54dc683136e 0x60465d4cf7807a)))) (q (q (q (w 0x280c65d418190d2 0x33f62da89849407 0x33fe22f841109e5 0x19c20c0c18111b1) (w 0x1aec37d4d018cae 0x340e25384ee8df7 0xbda682c38b082e 0x34263148d0792fa)) (q (w 0x342e32689db14fd 0x331a686c137018d 0x342c3e586110f0a 0xb6c2d8864d14fe) (w 0x343e01d82f69a17 0x2f72688c57519c1 0x64c3c54bdd894e 0x2cf613e8b3c8f17))) (q (q (w 0x270646482d51381 0x1382689c65714fd 0x162434b8b6d0526 0x238419c83350b0a) (w 0x7fe0ff8238866b 0x8e62538ce511c1 0x26125b6c45d09f1 0x9f438041df83be)) (q (w 0x2a8c52147018502 0x45e1df81169547 0x150a672cc6d19c1 0x16c468ac22902c2) (w 0x33ce679884e9a2f 0x22fe45f88d919ca 0x12c02a88410e2d 0x250409687e09a33))))) (q (q (q (q (w 0x22fc46c837f0766 0x182c29f4d1b8bea 0x232468ec5b114fe 0x192c1148cb502c2) (w 0x26dc45f84a711b2 0x27044fb4cb5922e 0x32d413c88fb179e 0x22fc25388d90832)) (q (w 0x346a4e0c9170d06 0x6042c185850af2 0x20cc4e087a6996b 0x192c31982310ca6) (w 0x236445f88e10832 0x9b463084929067 0x1aac65d87310cf2 0xcbc2c4820510d2))) (q (q (w 0x177427385830672 0x28e455c88dd0c7e 0x238425388d90832 0xcbe419884f117e) (w 0xce646c822119e5 0x213c31f857519e1 0x21a446e822f1976 0x106419c82791572)) (q (w 0x22fc47084a711b2 0x2202197c32f11aa 0x21ec31f862b1082 0xce610285870b12) (w 0x1ddc4778cb51129 0x23243d387b10d06 0x1ab43178a4b0ca6 0x814671833911ba)))) (q (q (q (w 0x236420c864b0b0e 0x1a141f883350472 0x21a445f84e7065e 0x23644348ced19d2) (w 0xcbe02a80c28473 0xd40288aff0e2d 0x30c40a87fb0fc2 0x464092812b025a)) (q (w 0x269446e4335917e 0x1ac422f87fb0673 0x194c3d8877709e6 0x32ec62d88c90c92) (w 0x2294113841f066a 0x337445f8cdf040a 0x33b411c88b311b2 0xb4a19ac8d910d2))) (q (q (w 0x10bc60845878046 0x316c32488c88b13 0x22cc66e82050ca6 0x225238bc8d90472) (w 0x236438b84230b12 0x1c5e11c88b3117e 0xce2398c6290819 0x1f841c684f908be)) (q (w 0x346406181190272 0x16243d888950eee 0x33a411c88b30e2e 0x33b445f88d9083e) (w 0x17d219cc8d910d2 0x22541c588d50aea 0x1ddc27c837f0b12 0x160c2c287170f62))))))) (q (q (q (q (q (q (w 0x33a411c88b30302 0x21a409588d9083e 0x22fc19c87fb08c2 0x60646c886919da) (w 0x22cc0c08c3f1149 0x60619a849d0472 0x23640c085551405 0x8e605a86b48303)) (q (w 0x17920c0c18110d1 0x1e4219ac36706ba 0x134466c43398066 0x160e3508ace86cf) (w 0x5122c2cc8f07f1 0x19543434145846e 0x16c40d042378d02 0x1f862f088d28e2f))) (q (q (w 0x1fee402894f10ad 0x2154424836710ad 0x443c04815900a 0x28a2419c00b001e) (w 0x166456b484f8302 0x21443508c0890d3 0x21ee424885510ae 0xd7a44ac569166d)) (q (w 0x2b72452c2b905ae 0x26943f748b383d2 0xc05e48bf90de 0x20ac65e8a0d0dbe) (w 0x20f2001c453068a 0x2b6c5e748c9917e 0x5d42a748d59a3a 0x118422f88be91b3)))) (q (q (q (w 0x22fe13a8cbb10c6 0x237632a8b390449 0x26c465d88bf1079 0x1164234835e917f) (w 0x4f43ea44698162 0x229410148e1826e 0xc9a4e0c6bf0e5e 0x1b2c46d4a03856e)) (q (w 0x32ec4314a298af6 0x197c1424a4b84ea 0xd8c32e8326850b 0x1e8232fc68d0d16) (w 0xadc452833b0cba 0x1b5a19dc0ad077e 0x20ac35880b1023e 0xd8c382465d813e))) (q (q (w 0x183c3048687028a 0x40427b4145964e 0x117465e865f06b6 0x117c4644ad7964e) (w 0x27c369801d07b6 0x32ec11888bf0cba 0x1a0c3bb83f90066 0x1ea43d387b112a2)) (q (w 0x18c452586531576 0x20ac20a83bf0c96 0x159c2e28af08cbb 0xb5c16d81468da7) (w 0x1d5e0c08756828f 0x22fe23384570e89 0x1fca464c63b126d 0x14ba49bc88f090e))))) (q (q (q (q (w 0x218a56ec5990ae6 0x9fc37f4aff9982 0x121c3f4427b84f6 0x280c1ed427f9036) (w 0x2ce662888d29407 0x215c42a8c5110a1 0xfe400e833898c3 0x1e9c4a8868307b6)) (q (w 0x18c43298abb0f52 0x20ac20a83bf0c96 0xadc16e88a48673 0x278411d8986914b) (w 0x2b1456e81af15da 0x207a4c3c1810cc2 0x229419383ff0176 0x12cc05683bf056e))) (q (q (w 0x4dc3f44add8972 0x1a7c58f8810991f 0x32d63528862963f 0x218a660c0bb07fd) (w 0x33764388cd98d42 0x283a66fcb1d100d 0xffa507c5210b8a 0x1b6c1b084b9017a)) (q (w 0xefc40f8005064e 0x1605680b51056 0x237a1b0c9c307c1 0x214236dc8d3168a) (w 0x12fa671c8490d4a 0x28343b582dd1982 0x28ba000c0010da2 0x60442a88ed0c86)))) (q (q (q (w 0x120c59f8832897f 0x1a8443d885108e6 0x1dae0c0884910ae 0x14aa36dc1810db5) (w 0x2ac23448338c3e 0x129c65d8a3c88d3 0x8c432e8a4b0952 0x21ee2b3852a8cbb)) (q (w 0x21ea517c6550d29 0x214431d887b8a42 0x66a51ec84b1242 0x604484419b8302) (w 0x1c1e0c087069213 0x98a500c1811401 0x6044f342638302 0x265e0c0899693cf))) (q (q (w 0x2be24f5c18113d5 0x6043604a4b8302 0x2ade0c08ab68d83 0xa2a42dc18110b5) (w 0x604005428b8302 0x3e0c0800e8017 0x1fc2008c1810021 0x6045a247f18302)) (q (w 0x2d160c08b4895f3 0x25c25a4c18117e1 0x60464349718302 0x320e0c08c8297e3) (w 0x3202638c18118e1 0x6045ab4c818302 0x74e0c081d296af 0x7a598c1811661)))))) (q (q (q (q (q (w 0x6042d4401f8302 0x1bb60c086ec8b53 0x24a2513c181144d 0x60403949298302) (w 0x1d60c0807480e7 0x19720c0c181059d 0x1c5446d42cf82f2 0x1c563188c428cbb)) (q (w 0x310e415809f0dad 0x1b54668809f016d 0x744158327141a 0xfc185896c816f) (w 0x1e0236ac0c3018e 0x28ec4014a0d8016 0x45c4c24a3b8fd2 0x23fc58a841518ae))) (q (q (w 0x17142a54c878c62 0x64c130454b8ad2 0x98648285a88327 0x86430b826904c6) (w 0x23143fb8205043e 0x11a41f046179092 0x24163ab8698918b 0x52e35086610296)) (q (w 0x105432586310ca5 0x28e06880a29983 0x3132068c56f166d 0x19da59bc05d0af2) (w 0x190c123821f0a4e 0x2f5210fcc0302aa 0x1ea466045278c86 0x196c0c94bd592a2)))) (q (q (q (w 0x440078a0c8327 0x5442ce852c989b 0x2e92674c5751983 0x16742974ced859e) (w 0x24a2678c57502a2 0x201c4148cf38526 0x253c31186989a33 0x347e3568d1b8526)) (q (w 0x201c15a8d1919e2 0xefc27384a90e2a 0x20a424e84150c96 0x64238ac86f059e) (w 0x45268cc2d300aa 0xa4c4a78c190a6a 0x348640385359956 0x1274632885d15ba))) (q (q (w 0x1e9c341886310b2 0x20f405987ef135a 0x25441ed82b5043e 0x194c3d488ff077e) (w 0x20a4437864b082a 0x21c438a8631059e 0x5440c8421f9362 0x21664aa83208e2b)) (q (w 0x292a4aacb951659 0x292e3308b4d170e 0x25545258b9510d5 0x19ac08c81350fb2) (w 0x192c1f88caf10e2 0x4bc29a495589ce 0x255441e80b30fde 0x20a420a863107ae))))) (q (q (q (q (w 0x201c4d88871059e 0x255610f849d0952 0x292e31f8ab71329 0x2bfc464826f1209) (w 0x292c41e80b30fde 0x21c44d88661093a 0x87e4aa821f19ba 0x212a482cb2318e9)) (q (w 0x21fc0b0816d1726 0x14d4149812f129a 0x8bc4aac855100a 0x2ade12a86769497) (w 0x149e0aa85770a4d 0x2e925a6cc6d19d9 0x12741678b4d1496 0x292e10f84150952))) (q (q (w 0x292c5c3cc6d1075 0x8bc42b4b93859e 0x87c5c98a4b18eb 0x2e4e2b58c2c9497) (w 0x20ec4d4815910b5 0x30b66368205059e 0x212a691c13b18c9 0x27c05b83ff104a)) (q (w 0x1d1400086b50156 0x7420a864b077e 0x319409d887e816f 0xadc1a388430cee) (w 0x255425c84b3016e 0xaa424e88571092 0xefc4a883db185a 0x1ea447f87a70d06)))) (q (q (q (w 0x192c20a86310ca6 0x33b410f8a4b1362 0x21d2154c21f045e 0x226a412c43700ba) (w 0x14d4632881b15ba 0xf6c05988010276 0x1e9c4a8868307be 0x30b432988550f52)) (q (w 0x20e444388ed1186 0x18c41df8a4b0552 0x127416784150c96 0x15d42cc852e8553) (w 0x1fa467787f290eb 0x255621b8b36910f 0x98214ac29517ed 0x1a7c4c342618cc2))) (q (q (w 0x27fc17482ae930f 0x2dcc1cd807f063e 0x2dca4ffc0d901ba 0x74c4bf847b00fe) (w 0x1f8c02e857713fe 0x99c0cd47e3912e 0x1a7c5628cf1052a 0x14aa14ac6610fc6)) (q (w 0x323c3fb47e38aea 0x1a7c68d480f901e 0x205a4ffc80510a2 0x4bc5974a4b963e) (w 0xe341014add963a 0x2b743f481390faa 0x126c19f87970e56 0x20ac254849d0232)))))))) (q (q (q (q (q (q (q (w 0x1ea44a883db003a 0x18c41df864b0ca6 0x2b764d880b3082a 0x2c7414a869f1069) (w 0x205c4c3880a852b 0x2c7414a8b2e963f 0xadc27c812d163e 0xa5615a833d067e)) (q (w 0x2c7434f85351069 0xffc2d78cca867b 0x292c34f82e113c2 0xa54002833d102e) (w 0xb3c4ff80b315ba 0x26c424f84a9093a 0x1ddc3d389b70d06 0x1ea44a883db0f62))) (q (q (w 0x18c41df864b0ca6 0x2e543eb4295882a 0x201429a81350232 0x4d43e9433d904e) (w 0x4e43ea4835825e 0xcf241ac8350fd2 0x18c42548295045e 0x127416784150c96)) (q (w 0xcf650088c8852b 0x2b3c14886a1090e 0x19ac3b548c98d42 0xaa45a68295045e) (w 0xcfc580476b843e 0x1f5c0f685e50bc6 0x1ebc3ce882b027a 0x194c3d4895107b6)))) (q (q (q (w 0x18c41df864b0ed6 0x205425984b9082a 0x67465f85af0cd6 0x21243508acf0eae) (w 0x1274154821f052a 0xadc05b433f969a 0x12cc19f8c651086 0x209c42488150972)) (q (w 0xa54415866b059e 0x1a0c4d882a9169a 0x1ea44a883db0f4e 0xefc325821f0ca6) (w 0x87c11784150c62 0x2de10f8b4d18ea 0x288a10fc26113d5 0xa5631f826d02aa))) (q (q (w 0x118451d89a50c09 0xaa605b84a908be 0xcfe3d88a1b0da9 0x178e32181551725) (w 0x87a302c14d109d 0x230c31f8a2304d6 0x20bc302861708d6 0xaa405b849d059e)) (q (w 0x2794427421f840a 0x185e16782a98fd6 0x86236ac7571251 0x1d5c5c746058c0a) (w 0x814302826904c6 0x11ac636861684d3 0x10dc0644605816e 0x52c25f461780ba))))) (q (q (q (q (w 0x114424e821f0c0a 0x1a8419e414b816e 0xcf60b681d6843f 0x1f5c0988229022a) (w 0x21442d785e503da 0x1ebc34f869d0f3a 0x1fb458e82930cc2 0x201442a883d0ca6)) (q (w 0x12a422f846109d2 0x127420a864b0c62 0x52c1678827016e 0xb546468876897f) (w 0xc323b5c3ff0c0b 0x30c01f8059152a 0xa2a494c843104e 0xc141868877007e))) (q (q (w 0x2144351851706fe 0x209c63288431252 0x1afc05c876a9253 0x210c49482b90002) (w 0x114424e83bf18ca 0x1a0c09d82cf104e 0x194c3d88a1b0f4e 0x1054424846b0fda)) (q (w 0x333c193864b0c62 0x2dc25f84670876 0x2012000c14b107e 0x4ec29a80010972) (w 0x2dc24e846b0fda 0x12fc42482cf104e 0xa4410f40018296 0x87e35086610d32)))) (q (q (q (w 0x1a64148863b17e1 0x215429ac6610d42 0x52c25f88490002 0x605b8451093a) (w 0x218a0a5c22f1359 0x7dc0cd44bf845e 0x15e40c5876b83e2 0x24a609788068317)) (q (w 0x1fbc4948d211051 0x45419e869c935b 0x4bc149869f129a 0x26b219ec661163a) (w 0x2dc23082cf045e 0x2796000849d0952 0x75c2eb833301d5 0x279425f800093ff))) (q (q (w 0x1bce379814093cb 0xe5251dc13b0fdd 0xc141848bc30082 0x1d8c341873b0f4e) (w 0x2ec42e82dd07fe 0xefc1ec881f18ca 0x139c20a864b0c62 0x2192020c4671056)) (q (w 0x292e16d8395991a 0x2a5616a8ba310ba 0x2e8c35a82b910b9 0x2a541ff80b90176) (w 0x1e9c4a8868307c2 0x192c31883bf0f52 0x217256ec82b082a 0x194a580c96d14d6)))))) (q (q (q (q (q (w 0x192c318804115ba 0xb3c41489ad082a 0xc9c35c874f1476 0x2dc21d84670e8a) (w 0x26b425c882b0002 0x1064f282cf093a 0x104437821f0fdd 0x279405b8451093a)) (q (w 0x21ba020c001045e 0x11ac228849d0a6a 0x8bc4f280b70082 0xa240cd40018002) (w 0x31b442b4041851e 0x4167883b016f 0x12e664688d088cf 0x119c29ac22f10e1))) (q (q (w 0x2d462140018002 0x1742bc831e88cf 0xad416a82ff10ba 0x46465742ff86fe) (w 0x1ec43bb84f30e8b 0x18c41f883d70ca6 0x1d3e27384150c96 0x2b3c51f837b09c1)) (q (w 0x20ee23d8b0e89c3 0x24224d6c74f19d9 0x2cac43589e58b42 0x13dc1c887d895bb) (w 0x2b7465781190272 0x194c3d887770daa 0x192c31883f107ae 0x21bc3f784e7082a)))) (q (q (q (w 0x114422f84611052 0x2b7600082cf135a 0x20e4400826910a9 0x1fac4d28826963f) (w 0x1a7c2bc89c68fd7 0xe4464488511086 0x250440287d706fe 0x2cae08c812f0272)) (q (w 0x32ba4f2c69f13c9 0xf5c14a86d51656 0xa5620a84e707e2 0x18fc135814d1445) (w 0x1fac14a87ed109e 0x3c0094295963e 0xa523f5c00b0022 0x194c3d88777059e))) (q (q (w 0x117c32584150c62 0xa5600089ad08c2 0x2e7a38ac1f70e29 0x346c311816d09be) (w 0x26b6149894f129a 0x16840c881af0801 0x288e34f857903ee 0xa5656e822f0529)) (q (w 0x20f256ecc6d1091 0x3640e94b1f969a 0xd1c32c89c09657 0x2c412c86770ce6) (w 0xf7c1ed809f0672 0x1ea447f89511056 0x1e9c34183f90066 0x192c20a86310ca6))))) (q (q (q (q (w 0x1fda19ccabb077e 0x1fe2417c82f04d2 0x9a462d87f305b6 0xb3c1548617040a) (w 0xfe4167882f08d6 0x18c432987a70d06 0x11ac1df864b082a 0x8343c042698672)) (q (w 0x30c43b805518b6 0x4ec4138cab0c2e 0x12c06c87808553 0x74e06181d300aa) (w 0x9a442482a90fd9 0x1a0c1fc833908d6 0x18c41df86530f4e 0x9a616784150c96))) (q (q (w 0x814427863f1235 0x31b416788390673 0x414a8b1f04d2 0x21dc34185288ff3) (w 0x14cc32985210f4e 0xad40a8863b0b4e 0x192c31883bf07b6 0x21541678827082a)) (q (w 0x192c31889c31086 0xb3c41386d5082a 0x212416788270c2e 0xa5458f82690ff2) (w 0x229446245298002 0x105431883bf05ae 0x185c421445988b2 0xfe415487ed08b2)))) (q (q (q (w 0x1ea43d389510d06 0x192c31883bf0ca6 0xb3c413882b082a 0x212440a80bb0172) (w 0x9a429487f91576 0x9a60008295163e 0x1a02051c2010145 0x80631d85a704de)) (q (w 0xaa61348295097d 0x248c22cc2d51495 0xefc4148c6510ba 0xb3c20a864b0c62) (w 0x9a40598a3b0002 0x83462d45298552 0x1a0c54a83f88ff3 0x33c44358bc30f4e))) (q (q (w 0x18c41df83e1056a 0x34240ac4150c96 0xb6c435886514aa 0x1ea41fc8bc305aa) (w 0x20543a989510d06 0x10543258631077e 0xbf451d882910ba 0x28ec41486d51602)) (q (w 0xa540008ab3059e 0x336a068c5290552 0x20561ef84510c76 0x11cc24185d1161d) (w 0x8a43138bf10aa6 0x219452a8c5b103a 0x1a0c1fc82d505b6 0x185c42e88150ea6))))))) (q (q (q (q (q (q (w 0x198466c86d5032a 0x192c31883bf10de 0x3441678829082a 0xaa414a80010a52) (w 0x346632889a8003 0x6134822f0001 0x1184401426990e2 0xb5416d84b8852b)) (q (w 0x12e61028c5a8553 0x14a61678001170d 0xc2bb8bd717c1 0x20562b88c768007) (w 0x4134852918e9 0x1df42b8895a8003 0x59c147822884d3 0x18fc4ca89eb0a53))) (q (q (w 0x11a435f8a02905f 0x63a234c0b10156 0x121c59548c58aea 0xae43904923826e) (w 0xacc13487428e43 0x27062dc868884d3 0x321c36587010b2a 0x23fc32583d918ae)) (q (w 0x45c382878d122e 0x1c0632b8631082a 0xc224e1cb2b0e85 0x1a0c16e83ff005a) (w 0xb63d88a1b0f4e 0x290a16ec0410451 0x15ac0c64a038c16 0x4dc068416f82de)))) (q (q (q (w 0x22fc38840d19186 0x2ae405e82810db2 0x2ca43d482770cae 0xfe401982a7122e) (w 0x194c3d38683077e 0x2aec32584150c62 0xefc1f0809f0002 0x192c32987a912a2)) (q (w 0xd8c55d8631082a 0xefc1fc89171706 0x432987a70d06 0x1b6632584150c62) (w 0x1c4604f83d90e21 0x14ec30a80a10289 0x1c444d884570576 0x2e0c08b828106c6))) (q (q (w 0x2ca43d486571572 0xfe401982a7122e 0x194c3d38683077e 0x2aec32584150c62) (w 0x209a050c001163e 0x11a43f6813303a6 0x1274167883f005a 0x129c42484b70962)) (q (w 0xf845a684bb100a 0x1ea44a883db08a2 0xefc32580010ca6 0x210a0a2c4150c62) (w 0xb3c413814519de 0x12ec40284a71092 0x1f8a0a2cb4d0002 0x2c8c42889210a3a))))) (q (q (q (q (w 0xffc185884b071e 0x83439088a518b6 0x15431d8781013a 0x32ac42a87d7007e) (w 0xefc3808c190186 0x1e9c4db86830f52 0x2c7c32987b11436 0x20fc32584150c62)) (q (w 0x210c15a84b70962 0x129c424813718ca 0x209c00084bb100a 0xaee0a28b4d059e) (w 0x114423581d30fd9 0xe3c671851683a7 0x274452830b06fe 0x1f5c01f80550f02))) (q (q (w 0x20fc60c80c31956 0x212409b8c651086 0x323454b8088813b 0x74c04e885486c7) (w 0x4dc15d89b108a2 0x18c432987b11436 0xb3c413864b082a 0x129c42484b1093a)) (q (w 0x2d3400084bb100a 0xbf4302409d828a 0x1a0c1fc8b4d104e 0x192c32983bf0f4e) (w 0xb3c04e8631082a 0x69c1238074828b 0x164c54c8087033a 0xa0c5e8868d0212)))) (q (q (q (w 0x1e3406b80bd0fae 0x1b7c09c801b002e 0x1fb43c887050dca 0x11742298cbd1282) (w 0x212408c8c6f17ea 0x205430b80c31096 0x1a140a2884300ba 0x1ec43bb87b30de2)) (q (w 0x2ca41678827107e 0xfe401982d5122e 0xf8404f87a70d06 0x25441ed84511576) (w 0x192c00086530f52 0x215420a8631077e 0x2d3458f809d0db2 0x185c3a78848802f))) (q (q (w 0x6e167882707b2 0xc74659837f0341 0x209421b885110f2 0x205402e883f0c96) (w 0x1d4001884880eb 0xb7c00d89b1068a 0x245c02e88151096 0x1ebc3ce87b10eee)) (q (w 0xad455d803305aa 0xfe430282fd0142 0x194c3d38683077e 0x10543188001163e) (w 0x2d3416788270c96 0xc32001c09d002e 0x14407834114ce 0x1a0c50d83e10166)))))) (q (q (q (q (q (w 0x1e9c3d8802d12a2 0x18c41df86530f52 0x129c00184150c96 0x1600084b10976) (w 0x189c435856f12b5 0xb6c00bc86518b6 0x14620401b85aa 0x10543258631077e)) (q (w 0x30c02a89c2800b 0x32ac63288871016 0xd84016c0b3101e 0x10543258631077e) (w 0x12ec253849d0006 0x1d6000800508a2 0x2cc043c80f0185 0x223c02e8361013b))) (q (q (w 0x192c31883bf00ea 0x12ec2538003082a 0xefc62080050002 0x1620a864b0c62) (w 0x145a03ac22f0005 0x2e9204fc6a5073a 0x66a002c2cf000a 0x1fbc67880410e1a)) (q (w 0xdfc19f40a1839e 0x2843538a950a2e 0x19ac2358653045e 0x1a1420a864b0c62) (w 0x114415a80030002 0x1a9443740a1826e 0xdfc533830a817b 0x21ac09b80bd0a2e)))) (q (q (q (w 0x704344401b8036 0x150c30580310286 0xd8c43285b1198e 0x1774342845907fe) (w 0x192c39e801a817b 0x245c05e401b893a 0x194c3d38683136e 0xefc05080750036)) (q (w 0xb3c20a864b0c62 0x1b4437b8451094e 0x425b84b1068a 0x4dc0e78005054a) (w 0x8bc42e401b893a 0x2c0205ecc650143 0x129c09b801b00ea 0x8bc403401b8002))) (q (q (w 0x6c00084bb0006 0x26dc0b1885c8037 0x1ea43d387a1022e 0x84c12a825b049a) (w 0x195c55886531362 0x10543258631077e 0x35e15280030002 0x2cac28b86a50e95)) (q (w 0x1040894117826e 0x121c3a58cf101b2 0x4dc65582b5022e 0x23944918766822f) (w 0x45e09b8cab022e 0x33c443a817d05b9 0xad408b88010ffa 0xd8c384411780aa))))) (q (q (q (q (w 0x177428f838f1646 0xffc185837f022e 0x26dc50d88a5007e 0x2cc04e881f0d06) (w 0x26c43d387b1015a 0x192c31883bf0ca6 0xc0008685082a 0xae409b81cf054a)) (q (w 0x127415b8327056e 0x35c15284bb094e 0x1400d813718ca 0x45e00084b1096e) (w 0x26c405989370059 0x319406b811701a2 0x129c24e8003026e 0x425b84b10976))) (q (q (w 0x201a016c01b000a 0x420a8ab104aa 0x1a9440b40d18006 0x1f541bf838f0a2e) (w 0x9fc01f80590616 0x2cc04e8a1b114a 0x194c4d887b1015a 0xc20a864b0c62)) (q (w 0x3194405881b054a 0x3444d880b3101e 0x1274001801b005a 0x425884bb094e) (w 0x12fc0014005800a 0x2e9400084a7000a 0x1ad445f4005859e 0xf841ed80ad016a)))) (q (q (q (w 0xb6570819a8037 0xa1c4d386ff033a 0xc3442e409d84f2 0xfc04e865f0682) (w 0xa141178a3b0186 0x185c62186b50d7e 0x2b405980b50066 0x245c50d83e107f2)) (q (w 0x1e9c3d889510d06 0xefc3298abb0f52 0x420a864b0c62 0x27641580050006) (w 0x34616d88fd07f1 0x21aa06bc56f18ed 0x1fda08bc85d104a 0x1afc56b81458296))) (q (q (w 0x2d40198caf0dae 0xf841fc80ad0166 0x254434189170eee 0x2aec3d487a70f62) (w 0xefc1f883d70ca6 0x420a864b0c62 0x27441580050006 0x25b402e8858813b)) (q (w 0xb54117845910ba 0x194c3d3868307f2 0x10543258631077e 0xad40028003059e) (w 0x20ca0a5c4e7013a 0x301c2ba85990c76 0x21744aa886a82c7 0x7064d08814834f)))))))))) (q (q (q (w 0xb5416d80750729 0x194c3d3868307f2 0xefc32584150c62 0x20544324075800a) (w 0xbfc3a284f683a7 0xfc41eb886310d6 0x74c42e4213882a 0x8bc10988d505aa)) (q (w 0x245c3bb83f900ea 0x1e9c3d88683136e 0x192c31883bf0ca6 0x140018001082a) (w 0x10fa03ac14b013a 0x1c8432f860f0206 0xf6c15b87510676 0xcc40f8917015a))) (w 0xf7c325868307f2 0x2761df84150c62 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4649124500410815144021),(1,4464589504578656575540),(2,4464589504579193462869),(3,4685909879624235917343),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,891805642468933696),(13,3791296844209622495495210641335163622158409734),(15,626471413061253009553180926109),(16,1044931881915957381),(19,73753182904654541010337960),(22,12752109740),(23,11274821685),(28,113260906021007),(32,12819202207),(41,8560068465856640852101),(51,515036254945552998896938057792),(57,139105066647721),(58,51081580468222661690581077),(62,72845455265533977341075596),(64,1144045712428351662),(66,262463237744553761983627837444),(67,74773233385500),(68,15973802153),(78,309074348549498723545152230453527021198875439004901399),(79,76473450434700800018735264),(80,109959283540021),(81,1072080858955935917306779172883),(84,8892402627796626940069),(87,118758598508689),(91,139649319157812),(94,8301796029475374825525),(95,972870436297867280),(102,972870438983188600),(104,19608222563470349995623340293432573960),(106,3166850113202627131669033295454382120826470417),(107,132506654916777),(117,67103426624814251013980302),(119,32038674249289998237229062),(131,74774844440648),(139,8301926638811766915136),(160,1315075283132653572),(161,1324083581899038726),(162,8264866491088782139420),(163,262473212563341868572330221634),(169,1044934630695026821),(174,1482885),(177,9445872508950931865769),(178,1459212463857246212),(183,1040424433662099591),(192,9408879921819091878021),(197,72845197060661489580671112),(201,2535605765745018684318307206922268),(204,103915929854108),(205,12483674284),(207,14020088509750529368109),(208,61147003104704681136571173945312116802),(211,8301917631612512174144),(214,9445818464106941382829),(217,111225344864159682557190192),(224,127007083274372),(231,122057536045215),(235,131957436235919),(237,14905446628855839596585),(239,18777495598732707710884520403124232236),(241,1085495069049110703),(247,62870599741582824055120008),(253,1080968925809049744),(255,126035017979635242799374362),(256,1139548159443574941),(257,1459208065542299652),(268,12617949348),(271,9408979012007554154653),(272,1556661),(283,63475768852545530715811022044098576478),(284,119989023840511190087385094),(295,14020088509750529450013),(304,9408979010355333554348),(305,103915996954781),(308,59848063728020279710761032),(313,138551150149788),(314,1843241),(315,14093884498192089227295),(317,14610298723676822274079),(322,14093884494344268242975),(325,1148550411634155656),(326,77078245219249011094184093),(330,9371648620262064889941),(332,38388006895679902000398401),(337,80273342496835),(340,9371707167056549453895),(342,108311694327940),(343,109411205955716),(344,116008275722372),(345,124804368744580),(350,13503584177088541343790),(355,120960574890117),(359,544992735355641897),(361,954875284611965060),(366,11544084639),(369,5152328797761643523430703074508974),(378,963883583378350214),(379,1035941177416278150),(380,1035945575462789254),(381,1035945575865442438),(385,2576153251072722070489298540691476),(405,112709740839044),(407,11342708869),(408,113809252466820),(410,13577312602189103489072),(411,120406322233476),(412,17114833077),(414,9408979010354729443485),(420,1008926177124515936),(431,262470492037476332790507159556),(433,1144046262251012265),(434,124826276857160326758129737),(435,140204712927391),(436,103367843595034403728408646),(437,124825649582289029129879566),(449,972895730300952708),(450,123314603042287727034376258),(452,106389051204313617334009887),(457,13023946316472021352531),(490,981902380739747986),(494,12544200349672429617172),(497,2352999702199755993894608833871892),(499,120960776315076),(503,9445881522748330311893),(509,12617996333166656798742),(510,122060287959187),(512,1153060608667254972),(530,1139534415213011140),(556,761156170680950848),(563,3136185199805092503558),(567,1153060606586691772),(586,1135030266232471708),(589,2454463750953809599533818548191264),(593,1040453574210543748),(602,4259615217133407037068699517697311712884391967),(604,15503630505),(607,123153423269941),(624,633902378470176560832933511326),(658,5192923329947888899567644306800796),(659,110514073411753),(660,11745435807),(663,129757942939812),(666,139646433435701),(677,9408924972110828871878),(705,1148557008301703358),(706,465560446382248954751632400465231891464198),(707,954875284611965065),(708,14430052521),(714,1639371844329504812),(715,1639378441399271468),(724,1148555359906676908),(726,1135039063399170220),(736,1148541614467653767),(737,1139538264241840292),(743,77380144848956864486310063),(747,1080995317645164718),(748,1144046262788145329),(749,123709488226505),(751,118758598180936),(753,127006747828393),(770,7379508370331318935604),(772,1720444882952634419),(778,126035018231867610875183154),(779,15101141161),(814,1711506404651393116),(831,9408812373322977894598),(833,3383639),(838,1720444884026638398),(839,1589840494832894014),(855,1751936540138848260),(856,106389936675054051691593757),(857,1769950938648330244),(858,1787965337157812228),(859,93394131665628081068408852),(860,14352044320389790793794),(861,1823994134176776196),(862,1153060608667254963),(864,17047650485),(865,126035128795223068785541180),(866,127243722573444371188432916),(867,314471832406338143370275766292),(868,3547445),(869,14020097521899197530204),(871,139653412757623),(872,14499618272979467206722),(873,140203907670214),(874,17114169513),(875,2435105338364073656324),(877,9335052399928568316011),(878,139104663568468),(880,8781690621112601616550),(881,1067474069577007261),(883,3416349),(884,2535556242401824443232662807896093),(885,3547421),(886,71939646596761015184359593),(887,999917878961766535),(888,3547423),(889,1747420847360221188),(890,3252517),(892,3252519),(893,1328598175166021636),(894,14794766178158820032578),(897,1842030525603495980),(898,14942340130748496445506),(899,15503704236),(901,3416373),(903,67103352950438944727679108),(905,38386973832974677473402909),(906,1085495065156329608),(907,500916748117353100495127143215725992837186),(912,2150158272886700121074969509773318),(913,3547457),(914,3187015),(916,3219781),(917,3252549),(918,33853944681730844303654916),(920,122060220711091),(921,80273342496875),(924,2576145825245727513670405222178824),(925,3481929),(926,12138502600934768312408),(928,756685010740740136),(929,900800198816596040),(931,954843394345042004),(932,80273342496832),(933,1134987379439861884),(934,1143994578694602878),(935,418460307121861543627101757525),(938,314474553190408551085539557407),(939,17114325164),(940,1144031963700273247),(942,841834288957424684241984593949),(944,102762273731957281459183645),(946,3514711),(947,1080944183911415920),(948,8560329705974398263431),(949,132503634845865),(950,981902380337037398),(955,3514721),(956,2454463750953809558994823825375240),(958,1035908187637710950),(959,1008886589873487968),(960,810728206269186100),(961,3121511),(962,3449191),(963,3481959),(965,1643872141999194156),(968,19949194611138482535448580),(969,314473646569853334957396074527),(971,119687567288493311217205314),(973,3088753),(974,3481969),(975,36574286151890077655572502),(976,124826092412252981700476978),(977,1085494518890438791),(978,1085491219550249096),(981,1148541614534877394),(982,139103322169557),(986,119860593524856),(987,132506252288133),(989,2292184663456931934276724996833312),(990,633901773564526875850967425180),(994,3137877),(995,9445818464106941522125),(1007,945860937659072659),(1008,111230030337156604477898832),(1013,981897982155915292),(1016,1148541615004549255),(1020,15503532179),(1021,810745797917704222),(1028,711649014467035166),(1030,1148549312122667180),(1031,88517128732700),(1034,127007083511977),(1038,16443564201),(1039,15089819494550180372486),(1040,77380661380308926490812592),(1041,12752216230),(1042,1085491218744918185),(1045,67),(1046,77380587633871627382128813),(1047,139100369002655),(1050,88512699531280),(1053,9335047910078071152704),(1056,12148088979),(1063,17114243244),(1069,17114218668),(1076,9445872508950126600368),(1081,1098997070630109253),(1082,1139543210030604452),(1083,8486403092793753395252),(1084,8855473082259450224692),(1085,1099010816069132484),(1086,12618117933655130808342),(1087,810733703222796349),(1088,116009819324548),(1090,80273342496888),(1092,77380144799411771899838671),(1093,9408924968811891458255),(1094,954873080286290009),(1098,9408924972109151125670),(1103,1008923978503233625),(1106,2150158273491421285300415744196626),(1113,13577312603838974795817),(1116,9445746396616225054880),(1122,1085464278562291848),(1124,1148557008301703325),(1125,1080990362527146057),(1130,945894393560890520941710073950),(1132,1044962122311188615),(1134,14094442973685626093662),(1136,123705862897680),(1143,103366958043230825345597513),(1144,1008923972396064832),(1145,626473225600981800705675730997),(1146,14093884498194169839678),(1147,103367511432038939215175702),(1148,779213455983091866),(1149,1720444882952806462),(1151,3416445),(1152,14056855885013754445856),(1153,2535603292888878138225496202870816),(1154,7261830582517546880698291272876055),(1155,1153061709319389359),(1156,9445881522748330311837),(1157,1071984270166614182),(1158,115457101809206640602046526),(1159,1153061708313116883),(1160,1153060609002791125),(1161,8302039248048467902494),(1162,287233222348656069942127542292),(1163,3383679),(1164,3137917),(1165,134152566751405),(1166,1144045712428294318),(1167,119858781192347),(1170,123709554942088),(1171,127555496910983),(1172,88521222651934),(1173,119305065463880),(1174,977380080823631924),(1175,3137913),(1176,77380144799408473029337248),(1177,108207678930658481849024550),(1178,8117134914162489196608),(1180,2393564522011669832017055712542742),(1181,2576168112700718175857000131002400),(1182,314470019017617729175188652064),(1183,19608465930100859682899665421626540052),(1185,123705863634974),(1186,1044959372659728548),(1187,140202162692255),(1188,65288635654557348558962718),(1189,314470925933311842184455307286),(1190,17114120351),(1191,17114218655),(1192,3416405),(1193,106691983639995675218427924),(1194,1085491218744901801),(1195,9003074081740625051817),(1196,2393564522011669832017055712854048),(1197,1044962122311188649),(1198,1967626490880917485956264448360480),(1199,14130642861308592652320),(1200,1040450275608510665),(1201,309512818362206001125778497556),(1202,2793757),(1203,123709488251039),(1204,120960709206197),(1205,73752777004220180550230217),(1206,119303454654528),(1207,9445881522748867313852),(1208,123709488177287),(1209,9408812373322373521543),(1210,1013430876733325493),(1211,1139538264241578148),(1212,2576145825245948775514051426254880),(1213,9408979022453115945148),(1214,13356122247),(1215,999886538988011662),(1216,1153060609002799292),(1217,139104663273524),(1218,262470492037476332793191841836),(1219,9408979020803647021252),(1220,11946762375),(1221,12752068743),(1222,9445872513898734067869),(1223,17046626391),(1224,118757927395464),(1225,88521223110686),(1226,16376103093),(1227,105015844151461),(1228,9445872508950931939516),(1229,9445872508949925167261),(1230,119305065381960),(1231,29319661241973536102719517),(1232,1040442028197224580),(1233,871547570167862407739535269919),(1234,16980025501),(1235,12752117929),(1236,1482916),(1237,3514709),(1238,9445881515597343563935),(1239,3449209),(1240,4464580490782332067860),(1241,123709554925704),(1242,1013428677844189343),(1243,3383655),(1244,14093884494344469831742),(1245,1728678),(1246,77380587521269540660576461),(1247,118211795779765),(1248,115457101795695841719599151),(1250,8892375573760652378248),(1251,77380587593332631719485609),(1252,77380144857947019029061768),(1253,3121529),(1254,14020097521897922011165),(1255,118761551708361),(1256,14020520860264573075516),(1257,103065538353158300222816316),(1258,963883583378350217),(1259,3449175),(1260,3137879),(1261,115759001083088888255889478),(1262,3449161),(1263,2109610787560398836092710112460808),(1264,1153061709319880926),(1265,127243279833567804797796360),(1266,9408979020803512574109),(1267,76171329727821077353693380),(1268,76171182140357687318487176),(1269,139100905971886),(1270,1148548761762906291),(1271,15385147574505182036028),(1272,2535603292888472296343975930331168),(1273,2535603292888472287334577115463712),(1274,277331515939624790701357154348),(1275,103367843486943064869191750),(1276,106691983639995675218427972),(1277,1139531116677685405),(1278,9335151507164628623556),(1279,4868370109736605151514842136567954),(1280,139100905914525),(1281,14093884491596093481022),(1282,2576168112700238546999185020272672),(1283,9408924972107674493094),(1284,1126034062429536443),(1285,3121495),(1286,65894058146388948185825332),(1287,140203907670182),(1288,14020097521899197399100),(1289,2535588435190149223542019976560672),(1290,240188780625134525140777033757),(1291,314466089824209518745889587232),(1292,140204578291884),(1293,3514697),(1294,106389641527148872540094481),(1295,7708157486397560741648699153154068),(1296,2454463750954141690464541191045137),(1297,631425893485956111452408717448),(1298,6641476438213530296372),(1299,1040433780048076967),(1300,14020660472952130461788),(1301,2292179711696774792755624393572369),(1302,9408830389920510238877),(1303,1153061708313116795),(1304,6641530481409864146996),(1305,1044959372659425413),(1306,1062977070576328868),(1307,841834289141892124979080306756),(1308,1482815),(1309,123705863176220),(1310,76471790025018299609038900),(1311,1153061709319880894),(1312,972894631594852533),(1313,14093884496544566927422),(1314,1148555359906676895),(1315,62870636653085369849487502),(1316,12654903335411560087584),(1318,1013430876733325513),(1319,1126034062429560979),(1320,115459392512147),(1321,117108659953811),(1322,127004800712744),(1323,812120101642945084477399400456),(1324,140203907670185),(1325,14093884496545103724606),(1326,8892267485169968095374),(1327,1139529467276443805),(1328,14496817309),(1329,954816452953907229),(1330,122060287959253),(1332,948300457841202021045948170271),(1333,118760746066080),(1334,96718234826099057001496593),(1335,702630265642000437),(1336,2535603292888287801877792377241620),(1337,37783433260371048564957213),(1338,113260906135695),(1339,1022571721747150195846537592854),(1340,1482918),(1341,314474552157359355011298205716),(1342,62870636662092569238446216),(1343,14093884496544566927454),(1344,15436013655),(1345,3137895),(1346,139650795937950),(1347,127558852591782),(1348,77380144799411770892746909),(1349,8302007728900404797638),(1350,8523409192380991725769),(1351,118761685827731),(1352,314474552157368362210888507414),(1353,103669669090959102281662484),(1355,1144046262788087982),(1356,314470321470415540720478142508),(1357,8376927351593283010995480424947750),(1358,130857454854310),(1359,8486475169637500076200),(1360,126457998540934),(1361,63477898215840277688793395428265082942),(1362,114852565098911130903347229),(1363,118760745992325),(1364,1040455769877504071),(1365,1458215),(1366,127006345150639),(1367,37783396443447944108728380),(1368,38388007003775639376035900),(1370,4204022622071227627635872269710040165350187078),(1371,114852565071885135562416181),(1372,38388007003775639510253630),(1373,4464580491881843695638),(1374,9224227824150619873437),(1375,123709958054101),(1376,118759873749125),(1377,71335183601388607151308932),(1378,1153060609606951100),(1379,1044962122310688903),(1380,2576145825245690521095919175467039),(1381,124807187701924),(1382,15235195044),(1383,1153061709319749822),(1384,1148541614534877382),(1385,14093884496542821785631),(1386,1359935),(1388,1482927),(1389,516135),(1390,123156644495412),(1391,111225861386506744800010288),(1393,38388006850642804872568861),(1394,15975173135897138167840),(1395,314474552120375782775898505247),(1396,96718751334932020552007711),(1397,98964167098409),(1398,9445881516150320775340),(1399,102763306749625409194074141),(1400,130857454854342),(1401,6937153573139071003343433555918921),(1402,846786653983331405525146026057),(1403,8053497897),(1404,1148557009375445173),(1405,118209446625427),(1406,118209647952019),(1407,1139532208202579996),(1409,314472436869243447634991497248),(1410,21103847432788343848839105142306635796),(1411,9408843898520101027960),(1412,887303695062114436),(1413,9335025395928628043977),(1414,1004420928095117432),(1415,119860593524800),(1416,1711506404651393084),(1417,972895730905170079),(1418,14020088509750529499195),(1419,1040453574143418569),(1420,122060220833993),(1421,1148557009375576286),(1422,1153061709319749791),(1424,1139542110049312935),(1425,108203214755541699262603271),(1426,77380661380308928101482672),(1427,1720444884563615838),(1429,8191345248616664244371),(1430,1157494381789184064),(1432,981897982156251301),(1433,127008023158985),(1434,113945095817803035383988232),(1436,1148557007965257835),(1437,122060287959219),(1438,14093884494345342033979),(1439,9445881522748665897167),(1440,2454463750954030991993948439511078),(1441,77380661434358721370620077),(1442,8043748802220925706372),(1443,9408979022454189686972),(1444,1153061707239014572),(1445,134705074331846),(1447,972895731106521223),(1448,118761685950662),(1449,122060220833990),(1450,1139532215585316984),(1451,76473561164703735578198173),(1452,1139548708260118648),(1453,72846304000439192561197192),(1454,1085487370991116408),(1455,1153060609002537147),(1456,1085494517078286505),(1457,122060220711059),(1458,2576175539736011349473519827648544),(1459,119688342092277903713206338),(1460,12987503176741796118560),(1461,8855446076609772716231),(1462,106389051190801168849281056),(1463,1153061708312854651),(1464,1040450275608510599),(1466,13614134027244725207072),(1467,70125667467949770584162437),(1468,8560262142083443769477),(1469,2352999702804366491168061698342932),(1470,1080995317645164735),(1471,77380661434356521609445582),(1472,103366643851433),(1473,14093884498194169970782),(1474,9445881522748665798861),(1476,108203214755541699263078479),(1477,106389051190798420002734111),(1478,127555161366663),(1480,1148538315999994054),(1481,1099005315826131108),(1483,2535600813381616266739538607964192),(1484,114852565098911132446892085),(1485,1801456345166266374),(1486,106389936675054051691864093),(1488,127008023060627),(1489,15101141152),(1490,1376296),(1491,76473782561672966145056988),(1492,113643491687329514750935113),(1493,1139534415280120004),(1494,13872496543862660702281),(1495,69521536635570077950345353),(1496,9445818460806795862192),(1497,14496972935),(1498,19608202266205466020106811986078670880),(1499,299617157098894243277373513760),(1500,1728702),(1501,14130777986341454708796),(1502,314474553264218049226603929629),(1503,309514329740854972839673200669),(1504,131404995559591),(1505,113643491687329515422023753),(1506,118761685827750),(1507,111225344855152483302244369),(1508,950370032092782724),(1509,1035950523265114246),(1510,108203214796074095909396553),(1511,14093884491596093440062),(1512,115457101755155197662339103),(1513,170160791926406762045179126039182974386198),(1514,1535794000366854229),(1516,2454458795566616722231602266636319),(1517,1071984270166704294),(1518,38388007003775089955758153),(1519,76473561092642294189170853),(1520,106389051190802268360810527),(1521,16040575151),(1522,1099008067021627556),(1523,2535556245424471096730552237522982),(1524,10738606213),(1525,14093884498192559169598),(1526,103366958029716727928627222),(1527,103366958029716727928528918),(1528,77380587633871626241040558),(1529,61149051897978828111922237476950573104),(1530,106390158035979087915786269),(1532,120960776315090),(1533,990910679573143685),(1534,14315015698960621871108),(1535,8781695141208057831625),(1536,9408884439714182586569),(1537,12617949353),(1538,9445881521099398504670),(1539,1153060609606951132),(1540,1153061709319905500),(1541,8191295734861366821023),(1542,2393564521407059343750802237030431),(1543,8560239617486827618436),(1544,14497161385),(1545,1139534415280120018),(1546,118761685926095),(1547,11342708881),(1548,11342700689),(1549,1098997070630109389),(1550,106389051217826615440973855),(1551,77380661420845722727334094),(1552,139102651064477),(1553,1044962120633229447),(1554,68010268698602297154412704),(1555,14295834771),(1556,77380661308244735987212496),(1557,77380144857966262831538351),(1559,9408852908469007302810),(1560,1153061706366836926),(1561,111225344864159680946511889),(1562,122060489294039),(1563,20771479616327491572077834781940203566),(1564,72845344589573134576918664),(1565,1139548160853287132),(1566,9445818463007429746864),(1567,14899929301),(1570,14094123155),(1571,14497161349),(1572,990910679573217476),(1573,1360019),(1574,981897982156111924),(1575,1044962118485704840),(1576,140204713058524),(1577,13245307245357341409368),(1578,8560262142083443753129),(1580,1148557009039925461),(1581,15503605929),(1582,117110136520868),(1583,118760746311877),(1584,8117378109642684366900),(1585,14295670953),(1586,123708548391072),(1587,8560140525649903517832),(1588,140199679279263),(1589,75564874335441879278280851),(1590,1482921),(1592,633901773564598946092073427101),(1593,1139514621720789020),(1596,2576175540340953888138649257287712),(1597,711647912471830561),(1598,119311306784854),(1599,1032479775975951629076266516540),(1600,1013429776953188487),(1601,1153061709319880876),(1602,118210990252192),(1604,106389051217824415410806801),(1605,123709958054086),(1606,15503769769),(1608,2535603292888472296341775363342365),(1609,129757942677573),(1610,140202833797318),(1611,130857454854319),(1612,134154580041892),(1613,76473561115161943271186601),(1614,1139538264241643693),(1615,14430150857),(1616,812121612837113087063264665670),(1617,9408911456363406213310),(1618,14093884498193632993367),(1619,106389051208817216156074001),(1620,14295908553),(1621,11342708871),(1622,120960574963908),(1623,1008923978503626912),(1624,1148557009979580604),(1625,14093884494345342246999),(1626,1157564208629153856),(1627,9445872508950931800237),(1628,127008023134409),(1629,11275280449),(1630,123314344747336099095494722),(1631,1148557009174143198),(1632,9003096603038974320809),(1633,812120101642945084477869203524),(1634,77379554481080115246923921),(1635,886400735498763035597200875593),(1636,77380144799411771899814089),(1638,127554691563655),(1640,103366958002694580072947734),(1641,122060489285830),(1642,118760745992232),(1643,2576128491667288936085707345477676),(1645,9445872513900345000109),(1646,1157564200911634496),(1647,9445881522747389509662),(1648,1843368),(1649,9482765963555997745204),(1650,1843381),(1651,118757793079432),(1652,1099010815397568681),(1653,122060287959206),(1655,123708548391071),(1656,132504305901737),(1657,140199276650655),(1658,972895731106242695),(1659,1035941177416278183),(1660,15089914069593136472110),(1661,1720466325644230739),(1662,18777597050402363529304283675741339692),(1663,106390084249006641502658592),(1664,14020097521899197530172),(1665,106390158035981836896362576),(1666,106390158108042179981795401),(1667,1035941177416278194),(1668,1035943926598009031),(1669,2576168111189339567431426643779657),(1670,15101264031),(1671,1035941177416278159),(1672,16175145185),(1673,14093884498193834369118),(1674,108205871149742556915228742),(1675,886422496790768453321214451782),(1676,574468258824028433212132106404),(1677,140754602934431),(1678,7748766872050815147554488925798438),(1679,9408974516654398226591),(1681,123708548391069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2516024,get4 s2516024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2516024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2743f9813b0179 0x185c1fc803308ce 0x194c55d87a70d06 0x192c41580050002) (w 0x18c45ea83df0166 0xc03a83bf082a 0x2cc0a28cae8003 0xfc41eb89b10e9e)) (q (w 0x1d400280010006 0xc12000c2cf174a 0x14fc46340038682 0x15fc2be816102da) (w 0x140fe8226800b 0xefc2c087a90c2a 0x194c3d389b70afe 0xb3c41884150c62))) (q (q (w 0x1bea000c64b0002 0x2a5c2a64075802a 0x2f61488bf0813b 0x2a5a081c2b5063d) (w 0x316c370822903aa 0x254a0a2c16d102a 0x52e1df8bf508c2 0x32aa0e9c00110d9)) (q (w 0x27540c74213825e 0xa1e534827684ff 0xaee0008c6d10a5 0x15dc0c481c90451) (w 0x300c4f5816702aa 0x25da17fc899059f 0xc9e313830d82a2 0xa360cd8a190519)))) (q (q (q (w 0x24e219dc12d194d 0x1ed219fc4a9024a 0x133c04f4341899e 0xd860258884813f) (w 0x22121cac4d70f69 0xf6665580c300aa 0x10fe2cc85750a59 0x66a234c5770645)) (q (w 0x169c0cd41cd839a 0x2b2c4bb819a8a3f 0x6440e389eb1702 0x2b1c0b7453b831a) (w 0x14ee0aa853a82df 0x290a2c9c1ed1591 0x66a30accd113b2 0x87410c8207029a))) (q (q (w 0x30da103c263029b 0x55c169465f8b1a 0x1b6656c89ea8d7f 0x10fc02a804b0565) (w 0x55442085750a76 0x166c160852e8dbf 0xe5626f83948dc3 0x3132372c4410925)) (q (w 0x221237dc4730906 0x7dc1068b8d0042 0x860b682dd18b6 0x242c1bb876b04fd) (w 0x5b462d80d70416 0x4ec57187fe81af 0x9fe6778c651032 0x139c495805d1365))))) (q (q (q (q (w 0x1f0455b42dd9132 0x18e4577846b1356 0x63c17385d88dff 0xf6659583d885cf) (w 0x1f2c06b89d715e5 0x193c1f884bb04ee 0x13fc1ec47019132 0x2064686813b0a0e)) (q (w 0x226453987ff0e02 0x9fc2ba8657077e 0x23a415d86850d4e 0x75c4f645078002) (w 0x8a408a822502da 0x1c0614984d1026e 0x1540c18c4b1109 0x1ba2384c0c31956))) (q (q (w 0x1434384470d823a 0x1c4609d80c68a1b 0x233438687ff0a1a 0x1c0440c82bb0ad6) (w 0x143600088990d46 0xc2c13c8ae50e7d 0x4840f6838f044a 0x16444287e5041a)) (q (w 0x30c39fc03f00aa 0xb6c38687ff0276 0x444c881904aa 0x313c16a873e8e8b) (w 0x33343a288cd191a 0x226428686d502a2 0x206447182bb04aa 0x143600086a30e02)))) (q (q (q (w 0x76437a827b0541 0x52400c81910282 0x1c8c375821701e6 0x1d6c4b186b70b1e) (w 0x2bbc23586ff023a 0x15dc16e87ff0166 0x206428682fd00ba 0x18e40bc83bf0e02)) (q (w 0x1a8c47182bb04aa 0x174417a41418002 0x4540eb869c83b3 0x224348822883af) (w 0xb2429742dd82da 0x23aa286c57702ae 0x447485070282 0x9e430586148283))) (q (q (w 0x5843c38229198e 0xefc668894b0ec6 0x1ffa283c5b10c9e 0x177a30ac0b31a46) (w 0x5042efc413081e 0x295c44c41418002 0x31fc01f805d0e6e 0x33c40a882b50322)) (q (w 0x296436a88cd03ee 0x1a462ba84110002 0x1ab446086a904aa 0xaec31c800111d2) (w 0x180c4f841418282 0x1bd619f81250d53 0x129c5088a0b11ed 0x12a437a46ff88be)))))) (q (q (q (q (q (w 0x1efc23386c48deb 0xa640038a110066 0x117c12a8639077e 0x12a460e44678dfe) (w 0x1bfe0968a2a8d8b 0x119e12a863908cd 0x52a380c97d055d 0x34239bc6390166)) (q (w 0x54415a8191007e 0x34632881f719e2 0x23323a2c56b189d 0x5040e9474f991a) (w 0x74e3c585948283 0x1d943c387cf11a9 0x4ec06145958ec6 0x33c23b1c8c10ea3))) (q (q (w 0x1e1e09d8a8905a6 0x13ec27e86e30bf5 0x1c240bf80410f0e 0x31c05389bb044a) (w 0x12c442820d01b2 0x4ec19783d70ec6 0x23320bfc8191182 0x8340f68c5b0e72)) (q (w 0x12c02c88850fca 0x5fc47180c3007e 0x29cc3ff813b065e 0x195c460827f1132) (w 0x6a0bfc00111d2 0x275c1fc82d7114a 0x1f243e5845712a2 0x12ec3aa80b90176)))) (q (q (q (w 0x22640bf8a9104ee 0x50431c83bf04fe 0xaec47482551106 0x6e32780011182) (w 0x1ffa0bfc4d11a35 0x2334386827f8ea2 0xa2e000828b05af 0x33c42fd83a905a5)) (q (w 0x83411381830b3a 0xa2c02a804b110a 0x206436a83d703ee 0xa2e17e800102fe) (w 0x54440c874505ad 0xb6c62d88cc85af 0x12c442873f041a 0xaec12a82d700aa))) (q (q (w 0x447188190daa 0x5fc47482bb0516 0x2304436801b11d6 0xbea00dc1410002) (w 0x185c44c428b9042 0x6e00088c10036 0xb5e4c7846711d5 0xaec12a86390d21)) (q (w 0xae435a827a88af 0x31fc4ae80b90176 0x20643b884a90dea 0x4b40f689ad09f2) (w 0x1b5405f8195033a 0x10e422f8883077e 0xf5c1f884e705fa 0xe2c4cf88e30716))))) (q (q (q (q (w 0x18e416b845711c6 0x9ee00082bb04aa 0x18e4000869111d1 0x447482bb04aa) (w 0x1634397820288af 0xf7c55b80b5103e 0x2ec4a888ff18fe 0x12a44d186f50ee2)) (q (w 0x117c12a8639077e 0x1b540ca89ac88cf 0x13f62c284ee89f7 0x238c23384fb1031) (w 0x6c13d82d708ae 0x23a443688830282 0x146a00dc2bb0002 0x185c46041418752))) (q (q (w 0x177c00d427b8822 0x1be43cb401b8002 0xb7c1af42d7920a 0xfc406b42df85c2) (w 0x58456a8a4286bf 0x245c66385430c16 0x115e2d882db136e 0x1e646198c190fc9)) (q (w 0xd8c46685b108ae 0x23ac4c784ff039e 0x1a94471886d0d42 0x4dc06381370002) (w 0xb6c2ca83f888cf 0xd8c0ea822889ff 0x233428dc16d0112 0x238c475898f09fe)))) (q (q (q (w 0x119c40c84bb0b0b 0xefc35086a511d6 0xe3452444678002 0x233405f88ef025a) (w 0x15d443680210e6e 0x129c34283bf0b0a 0x2fe00084671182 0x11743e78a99046d)) (q (w 0x23bc4ac876508a2 0x15d41af88cd05b6 0x9441248b030b32 0x1c14186ab048e) (w 0x18ec44c8883024a 0xefc253864f0d0a 0x206443682379182 0x22642338439017e))) (q (q (w 0x2fe1eb83f10002 0x4bc4a7820d0199 0x23bc16e88cc819b 0x12a45f0876f0d06) (w 0x267c3ff80cd1032 0x21b434f88e30716 0x230421c80bf11d6 0xefc1f883d708ce)) (q (w 0x6c15d80011132 0x1f941298592817f 0x4ec09e88cd0ffe 0xd7e0978cae819b) (w 0x119e16a82b5127d 0x206419183250976 0x18546328cef0a1e 0x17431c83bf086e))))))) (q (q (q (q (q (q (w 0x40a287c5770c9e 0x114423d83db16ba 0x7c30f830c8207 0x40a00fc63b0d02) (w 0x285c16a877112a2 0x91c00f845109e6 0xd7c40c8125000e 0x18e41df83f107ae)) (q (w 0x1664253857700ba 0x40e46087370ffe 0x143c342886d0d56 0x164e000801b0576) (w 0x88c105880d1215 0x11444fc8be08b2b 0x1f9434088190722 0xad40fa81ab129e))) (q (q (w 0x14b429781910c4e 0xefc36a85a702a2 0x308a2efc63b0cc2 0x15dc2ef46158aee) (w 0x18e402e869f11c6 0x21b447586a11182 0x415d801b0b26 0xb543a740bf817e)) (q (w 0x20622c9c3ff19a2 0x87c47584bb07b2 0xf6609d8487093a 0x1a4623984830f69) (w 0x133426185ab0f69 0x1b54243821f1212 0x1ad630e8bf0843f 0x1a371c1ed178d)))) (q (q (q (w 0x1ffc0978819042a 0x1ffa37ac8eb0e6e 0xaec1ecc0b307b2 0x1be600088c10036) (w 0x238c1b185071199 0xf7c15a845102c6 0x20644a881cf07c2 0x23ac2c984bb0ebe)) (q (w 0x127400083bf131e 0x1ed42e888cc8a0f 0x11442398483122a 0x32fc567819517e2) (w 0x226428386610daa 0x424e863b18ca 0x17c03182de8a0f 0x2a0446680f307fe))) (q (q (w 0x174437580a30d06 0xf7c3da875b0ea6 0x2fc422884730906 0x1b5465f8acf032a) (w 0x12ec25988eb0cc2 0x1ffc3f2881904a6 0x46409d813d026e 0xaec31c83bf0a0e)) (q (w 0x431d80bf1106 0x230437c849d0036 0xea45ac405f8002 0x68204fc09f1876) (w 0x1cd43cc8305056e 0x2332051c4570b62 0x27c47180a306c6 0x220c335851706fe))))) (q (q (q (q (w 0x45204fc00111d6 0x271c2f8804106fa 0x28e2ba8599073a 0x238c1b184571199) (w 0xf7c3da87530146 0x27c22884730906 0x12ec2588819039e 0x12741df88eb096e)) (q (w 0x27e0008c651132 0x1144078896507bd 0x2fc4129811d020a 0x2b3c0ca87ff1032) (w 0x198436a88c902fe 0x250a082c49d0c72 0x414475809f0976 0x18ec31c83bf07b2))) (q (q (w 0x17c1fa83f70002 0x230400d80bf0576 0x187c21f405f8002 0x2f3a04fc63b1876) (w 0x2cc3ff41058506 0x2544228848707be 0xfe4039875f0cf2 0x8446682db01a2)) (q (w 0x22642c285750b32 0xefc1b38cef131e 0x8631d80010c72 0x2e9c04f815100e5) (w 0x25e2068c63b0b32 0x1f9412981cf83da 0x4ec09e88cd0ffe 0x226463281450232)))) (q (q (q (w 0xd9e34288e30b0a 0x23341fc82db1131 0xddc2e38683104a 0xe741ef85f10ea6) (w 0x120c3ff87b50166 0x344228848708e6 0xa0c1b385750b32 0x206431c83bf0c9e)) (q (w 0x11a2010c0010042 0xb6c44c892b00ba 0xddc54088cd07f2 0x1a0c65f83710ba2) (w 0xf7c3da8753099a 0x2cc22884730906 0x87c2d387ff0cf2 0x8447586610daa))) (q (q (w 0x230431d8639077e 0x2fc15d805f0002 0x86000886d0036 0x129c40c8b1d11d5) (w 0x2fc00d849d0952 0xd7a02fc0210002 0x6f4381421f87e2 0x169c3c9819b070a)) (q (w 0x100432a866511c6 0x18ec441867d1302 0xe1637a8cae86cf 0x9241b384510606) (w 0xa0c581824704a2 0x87c40c8125000e 0x1a1432787370ffe 0xaec31c83f107ae)))))) (q (q (q (q (q (w 0x8427380bf0036 0x189c21f421f8002 0x33cc27d894f02a2 0x9bc36a43038c76) (w 0x11ec3ab84e087b3 0xf644b7867d0b4e 0xf6618186610c76 0x20641ec8a150ffd)) (q (w 0xfc410f88eb0606 0x2fc00d82bb077e 0x17c01084e70002 0x28043b585ce8037) (w 0x1dac61e402184ce 0x15d42cc802116be 0x400d886c8043 0xe741d48b308037))) (q (q (w 0x27c3de81630cc6 0x4b450e405f9876 0x2fe09c80c2813f 0x13fa10fc1ed0e71) (w 0x123c41d43038c9e 0x1a5c1bd8ace87b3 0xa94390437b8cc2 0xfd631188dc854b)) (q (w 0x1a321fbc651198d 0x11043da43ff8f8a 0x11a62dc898488af 0x1a2a259c1c70aa1) (w 0x1dbc2fe89171472 0x13fe67088c089f7 0x271a283c46f05a5 0x834111451786fe)))) (q (q (q (w 0x164e1188ba48b0b 0x5b40c7805d01ad 0x1a2e2e9854c8b73 0x1bd64288561104d) (w 0x14aa37cc05d031d 0x10fc2cc81570a0e 0x2e4a283c63b0a42 0x13ba381c2c902ae)) (q (w 0x11844a883010ee2 0x129c1df87610e26 0x14941a685fa8603 0x149631d85991302) (w 0x356079806301a9 0x153a0e5c1cb192d 0x16944b7409d813a 0x1c361d788688e13))) (q (q (w 0x1d0a225c44b0489 0x1c86008800b001e 0x17cc33185c7161d 0x6bc0d4846f158a) (w 0x148429680270a56 0x21ac432863b0b32 0x15540bc85610aba 0x14941cc83d8804f)) (q (w 0x26043b5870d0bf6 0xf5c4358b5f0b32 0x9c42e88290aaa 0x222237c86d0002) (w 0x21940b68c8d05ce 0x17423785dd0aae 0x401388290aaa 0xb9e42e868510da))))) (q (q (q (q (w 0x156c435850710c9 0xf5c17382fd0abe 0x401388290aaa 0x8ec11142e790da) (w 0x5a11ec76b047a 0x231200bc8651342 0x11be50081f102ce 0x45c1d7891d0be1)) (q (w 0x17ea283c5dd10ba 0x13bc3ec837f03f2 0x25445bd87710252 0x218c253876108c2) (w 0x1fbc0cc80b30a0e 0x143400b853708de 0x18c41df85dd0b32 0xb9c342883d0aaa))) (q (q (w 0x4013882900ba 0x219200bc85d10da 0x5c4358557028a 0x21b400080271052) (w 0x1ef200bc85d0d0a 0xb4c1a5835118e2 0x148421f852b02ae 0x21ac43285990c76)) (q (w 0x155417e855f0ab6 0x319a0ccc0271052 0x17456286d5035e 0x217401388290aaa) (w 0x66400b88710cc2 0xb9e1eb886d0002 0x141e0cd8a270d15 0x2c3c292c2c113f9)))) (q (q (q (w 0xf4e107862b07a6 0x1d241868c010a0e 0x18ec30a85210e06 0xb9c435855710ca) (w 0x217400b88710cc2 0xf5c01388290332 0x5e43680010aaa 0x2c3c2e483990be1)) (q (w 0x2b145af86630336 0xc3c25940278b32 0x27ac2e485f10be6 0x327429582c1004e) (w 0x157442e88650a42 0x166431f85550ac6 0x2c8418c818a804f 0x7c442e85f30bf6))) (q (q (w 0x21944f582650ab6 0x14b430f8521158a 0x9c414815510ea 0x21b400085550b32) (w 0x1532013c0170c7e 0x2c3c0cd8a270baa 0x6220c5c6630cca 0x300c4f581690396)) (q (w 0x155c414886502aa 0x5c013886b0ac2 0x5e43680010aaa 0x9e41e823110d9) (w 0x27dc43e803309f9 0x1d4c4a886830ee2 0x18c432583bf07b6 0xc3c3764169894e)))))))) (q (q (q (q (q (q (q (w 0x99c2e481f10bea 0x118434087ef1402 0x1c940c5816908a2 0x14ac3c482b50582) (w 0x14dc2908565061a 0x18ec43680010aaa 0x17745968599196a 0x2174414866b002e)) (q (w 0x187c186807282d3 0xab41078c6a80e7 0x269c4c588070336 0x14e434682790202) (w 0x1dc44fb887d09e6 0x1d4c4a88683122e 0x41df82b507b6 0x1d22080c4a70c62))) (q (q (w 0x59c0b5819b0fbe 0x189c3128227044a 0x42aa81010a56 0x1cc34084510e2a) (w 0x21b4000855500ba 0x17745968cb50c76 0x2174286866b002e 0x5a443288290b32)) (q (w 0x6d45844101804e 0x7e41d9809b063e 0xb5408c81290fb2 0x2cc230871316f6) (w 0x174080846f0fde 0x18c41df885d0a1a 0x20f443680010aaa 0x2cb465a84a70b32)))) (q (q (q (w 0x20a433580170bba 0x7c42fa4101804e 0xd441a58b570b92 0x10fc295815705a6) (w 0x21943f78521061a 0x40417e855b0602 0x166459680271052 0x19ac1eb85dd196a)) (q (w 0x5c43680010aaa 0x1d2200bc63b107a 0xd8c17781d50b0a 0x1a1452a8c8d0112) (w 0x20a42ab88650e06 0x21ac2af885d0ac2 0x1d22013c86d0002 0x1854600850707a6))) (q (q (w 0xc3401388710cc2 0x217443285210e06 0x15842af85571052 0x155431d801710d6) (w 0x265200bc86d0002 0x5e00b863f0db2 0x78c20085a10335 0x9e33e861f0cca)) (q (w 0x2ffa080c1f314f9 0x2af40cd41698b8e 0x9bc2e68c828317 0x115c34c41999402) (w 0x167c64187570b96 0x19844b7867d0b42 0x2cfc34841b58d3e 0x159c5f241f39812))))) (q (q (q (q (w 0x214c116883685cf 0xc660dc80f68603 0x1c1a1ccc5d7147d 0x199428f43d38082) (w 0x169c020818a887f 0x123c33c418b8d02 0x17f449d44578b4a 0x10fc20044b396f6)) (q (w 0xe6221fca010cfa 0x194457a437b86f6 0x13f611d82708733 0x28040cd85ab0801) (w 0xb6020802c8a1b 0x325a28fc487087d 0x38412245658ba6 0x66c3ab87b50416))) (q (q (w 0x280434085a70b4a 0x38631d86610aca 0x75a2b2c5b319f9 0x121c66245858526) (w 0x48449587ff0fca 0x230444c8119023a 0xc0618080168b8f 0x914052844d07a9)) (q (w 0x2212052c20b1412 0x10ac5464245808a 0x17262698cd287ab 0x2cfa2e9c5730dc1) (w 0x193c65946158d42 0x1b8621480c88d17 0x22ca365c62f0d95 0x1a9438646ed8ac2)))) (q (q (q (w 0x5a62b681688e07 0x2b7a22bc63b08ad 0x18bc5e1470d8aae 0x1c96326890c8e27) (w 0x1e4236bc82b0dad 0x19ac51e472f9056 0x98e131828c8e6b 0x2ada146c6371731)) (q (w 0x1a7c0cc47398c6e 0x10fe31d843e8333 0x31fa28fc63b0a3d 0x194454d473f8c6a) (w 0x51e15581468e8b 0x9820a5c4110295 0x15ec32f4261832a 0xa9e15382de8557))) (q (q (w 0x347216fc57d0ac9 0x156468545658c9a 0xc0e2ac83028cbf 0x62a06bc56f01ad) (w 0x12345ef418b8c76 0x9b613682190c7e 0x343236fc63b0dbd 0x15fc0a3474f885a)) (q (w 0x62e500818a828f 0x66a3a8c3bf16f5 0xa741ff4765861a 0x8aa1ffc4b307be) (w 0x13141a044b38c46 0x33cc193894e8683 0xd7c3ff873711d6 0x214c1f883d71182)))))) (q (q (q (q (q (w 0x235c00b801b0aaa 0xc341e943278602 0x28c3da435f8a42 0x1a9423984830682) (w 0x23342ac88e31876 0x33bc44c807306be 0x6c2aa8327026e 0x2d52051c8d70602)) (q (w 0x86628869f0042 0xefc412846712a9 0x1aac0818236864f 0x924128845106ce) (w 0x1c5818b05048e 0x18e446b88c1024a 0xc0414184bb131e 0x5c051881911d6))) (q (q (w 0xad40b1410390a6 0x25441ef83e108a2 0x35c46683990ebe 0xfc435283271132) (w 0x12ec4c78639077e 0x28c40c88eb0602 0x33211bc10310a6 0x319428785c7028a)) (q (w 0x5c47184e705fa 0x7544c540cd91d6 0x32341b185d505ea 0x226418188cd0112) (w 0x40c11b88e3019a 0xefc1f888eb0976 0x28c40c830110a6 0x288c2e58b54819b)))) (q (q (q (w 0x1382081c69f1392 0x1d5c5a4819b0896 0x6d430e89070206 0x6d634f86610332) (w 0x1dc436a851709e1 0x1ffc230876112a2 0xefc1f8805d036a 0x235c00d855510a6)) (q (w 0x5c46081250952 0x1a7c18080a31032 0x2a4c4774237819a 0x8dc46684511132) (w 0xc041df8a5918a2 0x230425480cd0c72 0x8de42980a31032 0x155431c805d0bbd))) (q (q (w 0xc9e00b88d70036 0x233404485d101c1 0x114419388990ab2 0x238c50a8b7b0ffe) (w 0x23042548125046e 0x20644298639077e 0xc0400d85550146 0x28e06688d7002e)) (q (w 0x1b52070c6a103e5 0x15644668521061a 0x38447186171132 0x33405180e18aaa) (w 0x28e46b83010036 0x1ffc0a584fb17e9 0x129c4c780a3134a 0x336460801711d6))))) (q (q (q (q (w 0x3360668ce50145 0x178c29d85c30b0d 0x28a0f9c52102aa 0x2332051c0cd0672) (w 0xbf42aa855903e6 0x37606e8112819b 0x9ec051841109fd 0x28e05184131132)) (q (w 0xa82089c4110601 0x1aec141828503b6 0x1c8c48b80330dae 0x1dec3b78a171272) (w 0x2fd40958461048e 0x1ffc10e80b10156 0x28c1df89a5040a 0x5c253888311ae))) (q (q (w 0x263c089863f0822 0x44e41b88c111d6 0x14840528aad0335 0xce418040a58eae) (w 0x338446081130822 0x2fb417086d68227 0x76e25383bf13ee 0x130c3f880111419)) (q (w 0x13c15641f3899a 0x149c420853b0592 0x245c29c868c846f 0x6d213dc76f142e) (w 0xfc402e810319e6 0x28c05987ff0226 0xf5c1f883848207 0x5c08181b59182)))) (q (q (q (w 0x28c42988990226 0x44c19388c08207 0x40c0da885311c6 0x44c00b80a310a6) (w 0x155411b41039132 0x226446b81130036 0x27ac0a641038206 0x1ffc01081b4829b)) (q (w 0x44c00b80a30166 0x8de36f81128043 0x292010c02110a6 0x198428382670416) (w 0x214c05987ff036a 0x5c05183d707e2 0x2334290830d0c76 0x40c01088e30ab2))) (q (q (w 0x235c089801b0aaa 0x40c01088e3019a 0x235c089801b07ae 0x1ffc24380d08043) (w 0x28c08980210166 0xd8c2ea82f4814b 0x3846558c8d0112 0x22644718559119a)) (q (w 0x1ffc09d8c65014a 0x235c00d80210166 0x214c1f880a30226 0xbfa052c2370043) (w 0x8405288e3019a 0x235c08983d70036 0x2cc16788528037 0x2264632813b0ffe))))))) (q (q (q (q (q (q (w 0x6c20884131182 0x89200dc0a30226 0xbbc15740218c4e 0x105465d80168147) (w 0x9e434640a58036 0x154431385af0456 0x245c4fb82d50a9e 0x5a066c4a70d06)) (q (w 0x34600d8415045e 0xfc4070c1c101ad 0x166405282e702ae 0x1744e241038c76) (w 0x6d638a86d48227 0x156c42181c180ba 0x1554068884b10ae 0x40c052801b0002))) (q (q (w 0x99e29c83f8846f 0x11441ff85390d8d 0x52c3f6846f003e 0x1554318864b077e) (w 0x166402e8849094e 0x210c20a8017046e 0x4081884b0ab6 0x7e05280d10036)) (q (w 0x2ac3b7868303b5 0x4bc3f68bf50162 0x9ec27940ab81fe 0x11bc3f640b1894e) (w 0x2c422884610d02 0x46405588050506 0x174039801f195e 0x15541df83d707e2)))) (q (q (q (w 0x105400b82370c76 0x212c2ad88431092 0x34400d80010206 0x209200fc0a50b32) (w 0x147c02f86fb06ee 0xebc38185f103e2 0x344425855b1086 0x1664081801f0d4a)) (q (w 0x29400d80010aaa 0x17e31f814c803f 0x7c05286d91805 0x189c1058506803f) (w 0x1ce0b687570446 0x1be2055c1d506c5 0x157c03988430bb2 0x212a058c22f10a2))) (q (q (w 0x2c2068c8510aae 0x2240b6830d06ee 0x105400b8521191a 0x7c00d80010aaa) (w 0x8bc06840b1814a 0x5c00f80010162 0x323200bc01b082a 0x14ec01182d30622)) (q (w 0xf5c29085e30b86 0x55400d80010aaa 0x225a058c0a5002e 0x174448410380ba) (w 0x155429d81030aae 0x44658017014a 0x5e058801b003e 0x6e44b85571121))))) (q (q (q (q (w 0x18f4330882d07dd 0x29614089c0803f 0x43a058c07f0229 0x12243da4103923e) (w 0x7240cd414b88ee 0x76e117885e829b 0x88e29081571465 0x1a1c13c85af17b5)) (q (w 0x129c066860d11f6 0xabc4ad40cd922e 0x2ac04442378566 0x9ee3ab88228157) (w 0xb2c00780110559 0x5b4066428585a2 0xa862b780cd8c9e 0x3132164c1991335))) (q (q (w 0x189429242d18912 0xb4623b82d085c3 0xfe217fc23f04e1 0x12ec40343019552) (w 0xc04346431190e2 0x2a140fd430191f6 0xc9e28d8ce083f7 0xc9c19cc4bf1181)) (q (w 0xd0419388488683 0x24e03d8092864f 0x16e21a0c05506c1 0x15bc0b68027047a) (w 0x3384352847f0c7a 0xce419383f1004f 0x8f40138848847b 0x2112013c3f1064e)))) (q (q (q (w 0x18ec173423d845e 0xc9e0bb822885cf 0x18f423b83cb07c9 0x16840d585f686bf) (w 0xa121b1c36f06c3 0x58e60381630cc6 0x27821b3c41b111d 0xd8e2e58c8306c6)) (q (w 0x66a1c2c4c31809 0x1994186876b0b9e 0x58c2ba85990c3e 0x2c2a0b1c47f180e) (w 0x297c17f43d3886a 0x25ec1e58c2f12ea 0xbfe219863d08fe 0x30c4487897509f9))) (q (q (w 0x22e4288813b06e2 0x6a1f0c4cd0866 0x10641b3401b9196 0x13cc1c9895886cf) (w 0x20f21c9c4190c96 0x183418143ef98e6 0x10d41f243038cbe 0x2c9c46f43ff858a)) (q (w 0x119e37688d28897 0x872237c8fb0731 0x20f4102863d0db2 0x20f210ec5931976) (w 0x58467d44879976 0xa84432874511de 0xa8648b86830832 0x29aa270cc190fb5)))))) (q (q (q (q (q (w 0x138627084f1886a 0x1d2227dc4351821 0x1fbc109832f14a6 0x30643f44213900e) (w 0x1fc04044ff8fa6 0x4d402c8a5d03de 0x35c42541ef8bea 0x143e631883c8a0f)) (q (w 0xa862ee82a11269 0xc9228bc0d711a1 0xb1421a805d0aee 0x149e1bf885d0a3f) (w 0x15464038c190fb1 0x9b44028c190fad 0xe4c22882a084db 0x219432982db0f4e))) (q (q (w 0x1b7c41e80d70c66 0x192c00b83f10cd6 0x161e17e821d0832 0x21ac5db86330a1d) (w 0x143e10e864b0b0e 0x11be341891708dd 0x17f430089db14b5 0xa0c23787a70ca6)) (q (w 0x141c1c9845118c2 0x19ac2ee86df0c0a 0xbf420c864b07e2 0x31b44284587845e) (w 0x16e611786048b43 0x1dbc34183f918c6 0x2edc1c5860109ee 0x8bc2c385c38b42)))) (q (q (q (w 0x87420c864b0a1e 0x2b6c237458785fa 0x7e40f745c78e8a 0xdfc1c687d703df) (w 0x31842e3876f09ee 0x35c1c9845118a2 0x1b7c40285b90a0e 0x19ac2ee85750b32)) (q (w 0x8bc17e841907e2 0x161c287822f0b86 0xbf410e84190c96 0x300c60b87d68a0f) (w 0x46408f812307de 0xa8424687ee87df 0x194c3d3811f0cd6 0x141c09283ef0c66))) (q (q (w 0x192c20c8017043a 0x141c092886a8543 0x116455a42a18542 0xa841c587ef091a) (w 0x47c1f786330ca6 0x1064325863d024a 0x1542150c507043a 0x87408c82130252)) (q (w 0x13fa109c2a10a0e 0x4ac096822f04da 0x87428382a10426 0xf4c16388808427) (w 0xdb41c98c4d08a2 0xd7c190853b05aa 0x147c1628c270aee 0x2174136c43500ba))))) (q (q (q (q (w 0x13da150c213043a 0x194c3d887770a4e 0x106432582a10c66 0x210a150c213043a) (w 0xa84117826d18da 0x13c2136c213043a 0x138440542a18232 0x217408c8125025a)) (q (w 0x874109826d0542 0x15ec2be87e08427 0x17e02f880484db 0xc2c182801502c9) (w 0x127434f8cde802b 0x2be440241658952 0x982150c69f163a 0x17e402805f040a))) (q (q (w 0xd1400a872b0f2d 0x8bc02f4261860a 0x12a424e821d100e 0x8bc66f405f8426) (w 0x27fa150c69f0542 0x269c0b68a4f0416 0x29141148021044a 0x198402f82a10526)) (q (w 0x12a424e821d0c7a 0x98424d405f8426 0x106432987b11436 0x7bc3f342618c96) (w 0xb6c130837f071a 0x15d42cc80d70a2e 0x237c17e882b002e 0x7be1f88759094e)))) (q (q (q (w 0x7bc130838b11cd 0xaa446f882b002e 0x18cc05b41ef894e 0x129c10e805f03de) (w 0xb7458e40b78426 0x87440381650b0a 0x46410984a9093a 0x31ea0b2c661016e)) (q (w 0x13fc19e8119182e 0x8740b2812b025a 0x2dc10984a9093a 0x84c253887102cb) (w 0x4b460c87e683df 0xfc40b2875903de 0x2dc10984a7043a 0x17c27d889c816f))) (q (q (w 0x87410984a7016e 0x2de2bb894480bf 0x309c16280a30641 0x28e111843500ba) (w 0xbec00782e107a5 0x147c1af832106da 0xb1431e843500ba 0x7be2aa801b02cb)) (q (w 0x84e432855b10b9 0x155410e83f102ca 0x88c070426180be 0x8741f8826101c3) (w 0xac2130c05f0aaa 0x156c42142a18016 0x17c11782a99096 0x15541f8816504c2))))))))) (q (q (q (q (q (q (q (q (w 0x622130c21d00be 0x9944f5876b02ce 0x87413081551806 0xfc4070805f0aaa) (w 0x38602f8555043a 0x626435855710c9 0x17c10e83f103dd 0x1d5c055426181c2)) (q (w 0xc3405182f51316 0x224646852106ee 0x17c2aa80e104c2 0xe6202fc3f1043a) (w 0x1a0c56984bb0c1a 0x17c43140a3922e 0x2c3a10eccbb01c3 0x7c2d283e105fe))) (q (q (w 0x11fc31e8c5912f6 0x986670821c803f 0x21c2163c3cb1459 0x3374070801f803e) (w 0x15dc0b242dd80be 0xbfc1428baa85c3 0x25ec350843307c2 0x31642d3847f0c7a)) (q (w 0xb7611782dc85ff 0x21aa19eccb502c5 0x21744db82db1a2e 0xd7e32586530f4e) (w 0xd7c1c9c41b10b9 0x98419e83f105c2 0xb74319827900be 0xfdc42e435f81c2)))) (q (q (q (w 0x21ac2d886890c16 0x194c3d389b7122e 0xfc417083930c96 0x17c130833d0c66) (w 0xb7616e80e106be 0x1c320b1c6a502c5 0x1bdc0f386d10b22 0x150c018814301de)) (q (w 0x192c16d836514ee 0x245c2d8868b136e 0xb72077c28104fa 0x5944474143845e) (w 0x15540f7855b02c6 0x79e50183f682cb 0x9840b2814315b9 0x7a0f7c3f100be))) (q (q (w 0xfda00fc05f19ba 0x20bc41e42819506 0x217420d83030622 0x50c00f868510d6) (w 0x7bc0b1805f02ca 0x7e1f8826105c2 0x10cc31e8c9b10ad 0x55464c897485bb)) (q (w 0x1e6c07743119086 0xfdc2ff857f0ca6 0x16c420d864b136e 0x238414d8bf281df) (w 0x16c407787991866 0x106c18184bb093a 0x26dc48b81e681df 0xa0452141e78b62))))) (q (q (q (q (w 0x1e9c32985fd0bfe 0x16842d880ef03ce 0xbfc16e83110836 0x18f421982e1003e) (w 0x50c41581790c96 0x11fc1f8805f02ca 0x7e13081ef02c6 0x3172077c22f10ca)) (q (w 0x212c0aa89750c52 0x22ec23f826101de 0x212200fc05f003e 0x1dfa077c05f045e) (w 0x3bc420853b0096 0x8742b5822301c2 0x9a070c01f00be 0x38400f805f05fe))) (q (q (w 0x226200fc26118da 0x175a013c8c1082e 0x7442a4805f86ee 0x1a6c31084b3081a) (w 0x111c24840e18d32 0x50e117886681df 0x213425c8cbb10cd 0xe2c13641638286)) (q (w 0x58c46b416591a6 0x162441841d1918e 0x108c44988670466 0x21320f7c8b111ae) (w 0x235c48d821d845e 0x219c314861b10b6 0x22f420782618f56 0x7be46f88b103de)))) (q (q (q (w 0x2b2a136c62f0ca5 0x213c0ac862b04d6 0x213433083c9040a 0x18c431988db1146) (w 0x101a135c62d0c5e 0x2c39942818c36 0x186c5f88483001e 0x19841fe87ab186a)) (q (w 0xddc14884c9159e 0x132465f86a1159e 0xa4435a42dd95a2 0xb863308229044e) (w 0x58429f85571671 0x19242bf857d05c2 0xbfe092886685c3 0x26dc3bb8b6905c1))) (q (q (w 0x224a170c7a70f62 0x32ec2ad884d059e 0x9ac1708653045e 0xbfc24e88d70c92) (w 0x2d02170c4dd1026 0x1924135855702c2 0x1a4c46b88d30452 0x15fc2be82e10d3e)) (q (w 0xb542178bc485c3 0x59429e80051126 0x234c23385571062 0x26dc324857f0afa) (w 0x163d7879d0f4e 0x160028af90439 0x8bc2ab86db1099 0x192413580050ca6)))))) (q (q (q (q (q (w 0x235c46f886705c2 0x22f421682dc800b 0x219a002c8df000a 0x10b41304165843a) (w 0x15143c1865c84c3 0x228c16a816108be 0x15f461f840b19d6 0xb7632488db0afe)) (q (w 0x117c45189690439 0x15ec092890308a2 0x137440988670b02 0x236c13582dd093a) (w 0x87646b8261117a 0x192432989cb0cb9 0x235c2ad845f0c6a 0x10bc21488931146))) (q (q (w 0x236c13088bd043a 0x237c0e881ef000a 0x10bc44940059162 0x194c24e855b05ba) (w 0x1efc48b89af164e 0x236c31786470f72 0x213412a886683a3 0x114422f88a312d2)) (q (w 0x18bc0e88a291622 0x5b42c941d191b6 0x7be1108229109a 0x1ee448b868904f2) (w 0x876323857d0b02 0x25a4426828d10cd 0x28a4228845f1146 0x15ec0e888c7043a)))) (q (q (q (w 0x74646d862f0b02 0xa3412e8a3b018d 0x87621685810af6 0x8744268c0319c1) (w 0x236c3178b11048e 0x101a10ec1d1117a 0x1a2424e82791772 0x8743dc8917164e)) (q (w 0x16040e888bd085a 0x3aa0e8c6470afa 0x7bc67b833306f2 0x10bc45e84af1026) (w 0x1274203840d085a 0x82c10686290452 0x269c3b240eb844a 0x26bc32985930aaa))) (q (q (w 0x18cc075844b0f96 0x894010884d0416 0x74432386850442 0x20c42c4889281d7) (w 0x15f429f855d0ab6 0x8140b241d18afe 0x5960e88161044e 0x1e140b28163118d)) (q (w 0x3ac13c86890f96 0x3ae323857d0b02 0x33ac13c849d0d19 0x2b0439941638452) (w 0x59611d824115fa 0x107c4498b331145 0x1d3c14b41ef8846 0x5d40b281ef117a))))) (q (q (q (q (w 0x1f2c3c281d1118e 0x89c13c81610d12 0x16041028ad90442 0x235c32386850afa) (w 0x50c46b4165881e 0x5d61e88bae8287 0x3ac0b281431099 0x186c20240eb91ae)) (q (w 0x22c407580048287 0x3ae1428424800b 0x27c20b2cb790559 0x20405441d184ba) (w 0x2a60ca8329074a 0x7be26284710a25 0x8762678c0b0a25 0x2e241ae861107f1))) (q (q (w 0x9ae09684f684c3 0xee2146c6a116fd 0x293419683331222 0x229c14bc3cb08e6) (w 0xb8661d83b885bb 0xbfe00b8c351169 0xc4623981370a29 0x18ac13885231599)) (q (w 0x198c33e867919b6 0x8fc13880e70412 0x1134331867d19b6 0x39e09d84730c76) (w 0x5c132822f108d 0x8fe1678ce08413 0x19f466d820904e2 0x30d4073844f0c36)))) (q (q (q (w 0xc4428a86630276 0x5c43040e788e6 0x39e0738c350413 0xcb4199813d05c1) (w 0x11cc28a85110cc6 0x39e17f80e704cb 0x9c642f801f10c1 0xb7442f823f0479)) (q (w 0x144413283b1052e 0x242073c0e708e6 0x5c42340838106 0x5c3a3423d908a) (w 0x191c5d6423f803e 0xdb400782f684cb 0xb3e26080e6852f 0xb7631886331089))) (q (q (w 0xb8633a85fd0ced 0x102c204844909c5 0x12ac2db868c85ff 0xdc42f683b48623) (w 0xb1a196c69d0d32 0x156466142c788f2 0x5746668742867b 0xd762aa884102aa)) (q (w 0x92e12b824b19ad 0x21ac12bc649176d 0xd7e42e886310ca 0x1aaa1b2c4c90b05) (w 0xe4e20086810cc2 0xec6369803d141d 0xee6142847d07c9 0xf4e30e86291835))))))) (q (q (q (q (q (q (w 0x19ba1f0c3d11889 0x21820c9c2e10326 0x9c613883ef8002 0x1a200c4a70605) (w 0x75454e442584a6 0x11260ca81730e0e 0xaaa225c255000d 0x1dba226c65b0cb2)) (q (w 0x113e5f084a90e8a 0x27a2200c4170801 0xd2c17140238046 0x15411b42e38652) (w 0x1fe40b6818d199a 0x13642698c4c88b3 0xc6c67a816488cf 0x5961758ba1085e))) (q (q (w 0x8f6423801f0479 0x2842173c59905cd 0xd14001431b90fe 0xd162648cbe8007) (w 0xf2461f8bcb0811 0x32c2262c4290967 0x121461244e18cc2 0xde41be8ca2890b)) (q (w 0x2b411c437d822a 0x4e12e80128473 0xbda271c2f70819 0x12041f344f186da) (w 0x141e2648abe89ff 0x26d2287c58b0d95 0x10b42024517885a 0x1022291c2b1055e)))) (q (q (q (w 0x149e15882af085a 0x11444c6822f0f01 0x1ddc52d84ef0caa 0x1e9c3d8874b122e) (w 0xe2c2af8bad1572 0x1d1c44287430c8e 0x10a4217874d0d56 0x102424e84dd081e)) (q (w 0xd2415882af081a 0x177419b832b0662 0x49409588090fd6 0xcc419b85270692) (w 0x148a14ec29d0656 0x1a4c5f845238992 0x26fc31f840d0926 0x1e0456c89a50442))) (q (q (w 0xcdc3308885045e 0xac419582af055a 0x95c3a144938a46 0x1034217877d093a) (w 0x8bc3c083830972 0xa7415882af1976 0xcac19885230692 0x15544f34257866e)) (q (w 0x1d2c31782568707 0xcdc19887b50926 0x18c45db42578656 0x22143a387430c8e) (w 0x10b4214842f0692 0xcac12b874d053a 0x102212bc3370662 0x127412b82b1055e))))) (q (q (q (q (w 0xac4157840c84af 0xcac1988b0f04ae 0x17744f34257866e 0x190c2ee8382853b) (w 0x124e22f84ee8707 0x221225cc2311109 0x19042bb89e7047e 0x1db415685dd0566)) (q (w 0xcc419b872104ae 0x148e25c87410656 0xabc000855704d1 0xcc419b82570eda) (w 0x1d1c25c87410656 0xcc419b87b50a46 0x191414e42698656 0x1e041c182bb0e8e))) (q (q (w 0x8fc15982ad04d2 0xcdc44282570eda 0x1c842bb832b0662 0xa7619b832b0662) (w 0x1d1c15882ad1481 0x10d439042bb8002 0xaec1958331066e 0x43a382690f02)) (q (w 0xcac19882570eda 0xcc419b87b5066e 0x15843da42698656 0xcdc14e874104d2) (w 0xf9a134c32b0662 0x114422a83490866 0x12040098780853b 0xaee21983e51482)))) (q (q (q (w 0xd241c5849f09dd 0xa7433986410576 0x18bc15882ad0cb2 0x23fc2af80010e8e) (w 0x1c4c3d887770f52 0x106c325823f0e96 0xcac19882570eda 0xa761348885066e)) (q (w 0x66c0ac85930f01 0x18ac1558669037a 0x1e842b581fd046a 0xb6c1f981470efa) (w 0x279c299872b002a 0x1d3425287970c82 0x3414277858b0b1a 0xacc2ee86730cde))) (q (q (w 0xac415682a30e66 0x157c00087470c5e 0x286c3d488ff0f4e 0x1d2c38987b10eee) (w 0x1db420d864b047e 0xcdc195833104ae 0x9a41c5829d110a 0x51c2288cac828f)) (q (w 0x43a382b1055a 0xcc412b876d0abe 0x9a444283370656 0xd242198c48828f) (w 0x43a382b1028e 0x1db444282690abe 0xcdc195833104ae 0x4c33941fd855a)))))) (q (q (q (q (q (w 0x1e040fe84510902 0x51c1a484331482 0x1d1c31782b1055a 0x1ea447f855f0002) (w 0x192c11f874b0e26 0xcc412b876d0836 0x9a444283370656 0x51e1178b0e8027)) (q (w 0x7f619b832b0662 0x10cc27f4235910a 0x6fc14f8192853b 0x19b42f085e7033e) (w 0x14cc0ac82628327 0xb842c5844d037a 0x129425488090326 0xe2c27c84ef01da))) (q (q (w 0xfb42198349092e 0x8d43c086451482 0xab415187330566 0x43a3862f0562) (w 0x1ddc3d488ff0abe 0x1c4c3d7879d0f62 0x1d34134841b0c96 0x8fc3a580130cae)) (q (w 0xcc412b876d110a 0xfb2009c3370656 0x51c3c041938c8a 0x1d1c00984510326) (w 0x9a4442855f0002 0xcac15882570eda 0x4e19b82ad0662 0x24a0a3c61d1311)))) (q (q (q (w 0x184c53840498092 0x18d435b82170c1e 0xb146078a4c8327 0x26c1b98090833f) (w 0x8d626a8c34837f 0x5b40cd82430455 0x78e0f1820d149e 0x102422083750509)) (q (w 0x2a2a11fc3c90946 0x11f40a0424385e2 0x97c2c782e08283 0x97e218851284af) (w 0x21ea131c12f1655 0x9a631d82e70d7e 0xa1214fc4c11869 0x120412f42a389aa))) (q (q (w 0xaee3518b2484bf 0x2d92173c04d0f01 0xb94005432b894e 0xd346264331968a) (w 0x1c9219bc44106de 0xe7c62643839232 0x18a44b3439f8756 0x9e41418225100a)) (q (w 0xfce0ea819a8757 0x1cd224fc3a11899 0x5840b144a5856a 0x58467541638aca) (w 0x127420582d50a86 0x58e4db891702c6 0x12e61ce83a91899 0x17ec2fc81b707e5))))) (q (q (q (q (w 0xd4c01143f38476 0x8e0ab852d0a62 0x1d4227fc2f316a1 0xa8a291c45f0c6a) (w 0xe945d842a389b6 0x180c4f745278ae6 0x19041dc8c4c8a77 0xfa411f83ea8a8b)) (q (w 0x21ea11fc6410792 0x88c11f43eb8b36 0x210c1548563104e 0x78a11fcc9f0aaa) (w 0x1da411187811982 0x158c41386410aaa 0x1484421855f10a2 0x78e11f84270552))) (q (q (w 0x101a111c4c10a89 0xebc068423f88ce 0x157c42844678552 0x442245499086) (w 0x15462168433108e 0x128c205831509e1 0x125a004c00d0012 0x1e0408880e501b2)) (q (w 0x234028808f008a 0xf82006c34d066e 0x10a424a849101be 0x158c5ec88470012) (w 0x201442984230c5e 0x11400688270f02 0x11441bf805900a2 0x2124421834d066e)))) (q (q (q (w 0x7342a9400990aa 0x1e742f088790b4e 0x21442af8bad0f5e 0x162c42288430c8e) (w 0x236096883c801b 0x34047c3a10fae 0x188430d86250cf6 0x45420680f50482)) (q (w 0x46419b837f0222 0x361b9836d06e2 0x2da06fc42f0815 0x37c11e40e582ae) (w 0x55e207840a81eb 0x3d61b6833701e9 0xaa20abc1570479 0x29120e6c55515e2))) (q (q (w 0xcdc1b882418cc2 0x1234355800c862b 0x4ac3eb87ed0742 0x8f427380f5025a) (w 0x126c18a883d10ae 0x7340ab845106fe 0xcdc1b8836d01ea 0x191c1208856801b)) (q (w 0xc56282840a8483 0xcdc120800d1092 0x3611e837106da 0x8f41b683370629) (w 0xc565a982dc8483 0xdfc41e81250936 0x3d40e6815708a2 0xdc4120884906da)))))))) (q (q (q (q (q (q (w 0x316a07ac337047a 0x212c41e8cbb0e62 0xdb419b80f50c92 0xc5400640f5847a) (w 0xcdc1b680f5100a 0x12941ed400d847a 0x1dc4303864912a2 0x20f409584f90936)) (q (w 0x103418983b50bba 0xcdc228837f186a 0x1fb416e8443047a 0x107c1a68c4d08f6) (w 0x1bec42482d1108a 0x10bc20340f5801a 0x110c11e833702af 0x736006834d189a))) (q (q (w 0x158c2cc8269104d 0x73442183b50552 0x1bec168834d01ea 0x2964413400d801a) (w 0x210c1da80f58ac6 0x215c42588471972 0x73632386490c96 0x210c1da80f50551)) (q (w 0x323436986f481eb 0x8dc02983ba8483 0x29640b687f900e6 0x201463d8c0c80a7) (w 0xecc2e28a45107a 0xb5417780530dea 0x155419b84510482 0x14e1a680f51092)))) (q (q (q (w 0x3442ae81c1104d 0x211c1df80531096 0x155419b80f502ae 0xd340e68849083e) (w 0x74019872e80a7 0xf7c1ed83f911ee 0x1dc43b789510d06 0x3d61df84a709de)) (q (w 0x209c19787f9046d 0xaa417985630272 0x55c2068843076e 0x14c42b80f5108e) (w 0x18bc19b845106fe 0x107c00688550aaa 0xd340e680ed1092 0x1b4c1d882f480a7))) (q (q (w 0x7061da80f58552 0xccc222844300a5 0x341a68491092a 0x142c5d14053908a) (w 0x35c42841cd80a6 0x158c2af8827046f 0x14c23381cd1086 0xe5c1ea8c4c839b)) (q (w 0x214461a84b88483 0x73412088430abe 0xcdc029850508ce 0xe5c2a44053869a) (w 0xd342388c4d0972 0xdc404441cd80a6 0x158c413834d189a 0x1dba134c2a91086))))) (q (q (q (q (w 0x215c25384ef019a 0x209c13483330382 0xdfc42182a90ac6 0x10642aa834d08a2) (w 0x78c42381cd1092 0x14844f341c180a6 0x7362aa82c50c82 0x148429585e90111)) (q (w 0x7342aa82c50c82 0x14c00681c1069a 0x8429541cd890e 0x209c4968c1084d3) (w 0xf5c0e6884b0aba 0x14e0e082fd00a6 0x1f5c20c808d0935 0x31341cb839b1092))) (q (q (w 0x18bc1a6845106fe 0x192c029800d10aa 0x23619b8b17108e 0x126c0e0c12b1079) (w 0x11e442487ed0832 0x211c325808d08e2 0xcdc228837f162e 0x3442a80530c5e)) (q (w 0x7362178404811b 0x90417584910886 0x2344228001108e 0x14c006834d066e) (w 0x9060448ce0811b 0x101c42342dd86e2 0x11c422188450002 0x14c1a68337189a)))) (q (q (q (w 0x211a16ec2dd0a0a 0xbd632582ef96a6 0x215c35682931861 0xdfc5ec8d05100a) (w 0x1ddc424884308a2 0x124417a86530f62 0xb745b583b50666 0x14c19b834d011a)) (q (w 0x3442a862f10a2 0x2dac199849105de 0xd3419b82dd076a 0x313217ac08d001a) (w 0x21141e484710486 0x108c21088471092 0x210c17a840f0836 0x3da046c34d011a))) (q (q (w 0x12bc40281110116 0x91c3d8877709de 0x18bc3238ab10ca6 0x14c4248139088e) (w 0xdfc228833710aa 0xd342488333076e 0x22e16e800d092a 0x172403482f30105)) (q (w 0x17bc52287570522 0x215c60285c5065a 0xedc00481390116 0xccc24a808d066e) (w 0xd3416e8491088a 0xbac0e64009801a 0xcdc24884430012 0x2600682dd069a)))))) (q (q (q (w 0x260048337187d 0x20e23c81c10fd9 0x126c041808f1899 0x211c000864b108a) (w 0xd34228837f0012 0x212404680530c5e 0x26006885505ba 0x211c4218b171089)) (q (w 0x2420c8423083e 0x2619b82dd1092 0x210c42283371631 0x1064211841f108e) (w 0x210c20d82ee8107 0x11c4626836d072e 0x20c424834d066e 0xe5c61a8c4c8117))) (q (q (w 0x421088471086 0x20c424808b108a 0x14c1a68337081e 0xcc42178c348107) (w 0x10bc205834d066e 0x21fc41e408b866e 0x13c403d8110811b 0x20f40928805081a)) (q (w 0xe8462684470886 0x464045834d066e 0x2442586490936 0x3442a862f00a6) (w 0x23e041845106fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,99135754550050072937701446),(2,876630),(3,4685909879624235917343),(4,8523391172482507415604),(5,119860593524869),(6,9335047911725727686708),(7,119860593524871),(8,119860593524883),(9,80273342496881),(10,6653432566578523140756518742859846),(11,16979255381),(13,1080990367828877417),(15,139102516093015),(16,1859774),(17,76171329727821077353406597),(19,1008916275747561559),(22,11678351519),(23,11274821685),(28,113260906021007),(32,12819202207),(36,62871558931741709610090631),(41,8154402231865909780532),(47,1080995317645107374),(51,515036254945552998896938057792),(57,1148545463831855273),(58,10883889788148015767558),(62,72845455265533977341075596),(64,1144045712428351662),(65,8154402231865909649460),(66,262463237744553761983627837444),(67,74773233385500),(68,15973802153),(69,8154429269411961929780),(70,810733703222763572),(71,4888607948964891064289577346539572),(73,62870046294216368882516103),(78,76775645027646455489609894),(79,106389641527148872540364817),(80,109959283540021),(81,1022576859644922515328005054495),(82,115457101795695841719623727),(84,628946386297930151885490462885),(85,1144046262251151529),(87,118758598508689),(88,8191286718314249969809),(91,1017930627264356516),(94,77380661434362020107092159),(95,10537279624),(102,1022608598670418695775146672215),(104,8855473082259047522356),(106,3166850113202627106908418604445470220431294481),(107,1085494518152233129),(110,8191340761509778415773),(111,122060220735686),(112,9445881515600565166270),(114,1017930627264356485),(115,9445872500154973249752),(117,9335065931074389057742),(119,9298167940976408625307),(122,5172611200715243820158969279488052),(128,72845455265533977341075592),(129,65893467737977604552229006),(130,115457101755155197461012511),(131,74774844440648),(137,8892375589154083643556),(139,8301926638811766915136),(160,77380144799408472895103136),(161,1103503968993730758),(162,1144046262251233449),(163,16443056263),(165,1139532216055480440),(166,105015844151468),(169,1044934630695026821),(171,122060220809417),(174,1482885),(177,8377170021389559978136897388871783),(178,70126220901799928511668391),(180,1085494518957596873),(183,8560329705971311214727),(186,69521536635570077278822537),(191,140754602959007),(192,9408879921819091878021),(196,1080990362527146048),(197,9335178522161833042077),(201,309512818362206001125912772628),(204,1148557009375174813),(205,12483674284),(207,574472188423296540110103052420),(208,61147003104704681136571173945312116802),(211,8301917631612512174144),(214,9445818464106941382829),(217,111225344864159682557190192),(218,1148550411701264520),(223,7637744768020833730696),(229,127558852419759),(231,2576145825245948775514051426123793),(232,20771662175342365051649850820803166237),(233,33853944816841031409844268),(235,631424986754742959875395158175),(236,77077839584549018143350918),(237,116556353404981),(239,18777495598732707710884520403124232236),(241,7933059317379904643124),(243,1022576860013929463193266626622),(247,68010158000121807321170079),(249,9408852910117267865652),(253,9372026958370261155984),(254,657599221734514741),(255,126035017979635242799374362),(256,1139548159443574941),(257,1459208065542299652),(259,1098977826559041693),(260,139102582906944),(265,1035937873579024448),(268,12617949348),(270,68010194893606654997430431),(271,2576145825245727513670406363029512),(272,1556661),(273,4564094347369074443514590266818612),(282,120411020517535),(283,69823362190027275390287924),(284,14647097636781151133702),(286,1139528365549494324),(287,77076990962261834711072820),(288,15973802209),(290,657605269384102008),(293,21104029996757999467943174895263260718),(295,14020088509750529450013),(299,14020088508101261893661),(303,68010268667072701447536797),(304,59489889687644719326815724927789424710),(305,999920074226901139),(306,13872523567109692366921),(307,6936876271849708409218719309029458),(308,1099008067021340862),(309,106389051217824415880847377),(310,13872514559911377305688),(312,1139528361589932096),(313,138551150149788),(314,1843241),(315,14093884498192089227295),(317,140200283308198),(319,123704185913372),(320,134705074340055),(322,119861063303365),(323,2576175540340142186356811485421599),(325,42540468476323464228437028212485521542),(326,77078356133924276428062926),(330,9371648620262064889941),(331,8486484173537817460935),(332,38388006895679902000398401),(334,123709353918621),(335,123709756735703),(336,8043730788922128744582),(337,1004420928699408543),(338,262470492295739760873408970758),(339,262474421489161483201370275844),(340,8486403092796035375156),(341,309519165997544756919495245870),(342,108311694327940),(343,109411205955716),(344,116008275722372),(345,124804368744580),(349,77077913376038260135559344),(350,13503584177088541343790),(355,1148538315798208669),(356,9445881522748665733277),(359,9445872500154771898583),(360,9335047913926496256052),(361,954875284611965060),(363,267898183872861566806644866236431474238642938836221975),(367,279808000370424893023302664236),(368,1711436585126035516),(369,5152328797761643523429053203087534),(371,7416401845837710262324),(379,1035941177416278150),(380,1035945575462789254),(381,1035945575865442438),(383,76775054659769705311027358),(384,520008285837809994842003416201910221987902),(385,38387564200847579227545673),(390,1139538264241578153),(392,14093884491595690663998),(396,8744603462786767626394),(397,940888837274727844113514463297),(403,1035932379578171526),(405,2576175539736011340464121482543136),(408,981902929958609095),(410,13577312602189103489072),(411,1004424226965717044),(412,15033172021),(413,106389051208817216156344337),(414,812122821726039217393512292420),(415,2393564521407059343750801901477910),(416,92918531563640),(418,1148557009174143191),(420,1008926177124515936),(430,900819442618671176),(431,4868347825001697317721844404977696),(432,77380587593335930254500013),(433,9445881522748665749693),(434,1148557008301646014),(435,1008916275814670423),(436,103367843595034403728408646),(437,124825649582289029129879566),(445,77380661434356521609183406),(446,77077212323189069018562719),(449,14056991010046415265854),(450,77380661420846272550281435),(452,106389051204313617334009887),(457,76473561182726933536538812),(458,1148540514217484408),(460,103366958029716727928602697),(463,8302016732799110881332),(469,68010010263992342462062644),(476,604182749292372207810809282765),(489,118761551667379),(492,1139532215585316928),(494,12544200349672429617172),(497,2352999702199755993894608833871892),(499,120960776315076),(501,1099010815733375172),(503,963836847690784832),(505,77380144830929270763659440),(506,1720513054888607838),(507,108202919607636519910301769),(509,12617996333166656798742),(510,122060287959187),(511,1098999269653364937),(512,4685981958111478079561),(530,4685909879623765975069),(543,1153060607593136285),(548,15571148975),(549,4686035998006323879967),(550,37783470270965980770877486),(551,17282053273580049669292250454988996639),(555,1153060609606656157),(556,127558852354212),(563,69521536604025633131798580),(564,21103786620225480697445307646606786604),(567,1022576859644949537476464681022),(578,68010268680581851062206621),(579,98967321780276),(585,106390084249006641569767504),(586,1135030266232471708),(589,2454463750953809599533818548191264),(591,72845824353562029527801908),(601,8486475169637701582982),(602,4259615217133407037068699517697311712884391967),(604,8892344073304956895284),(607,123153423269941),(610,1035946126091026566),(624,140204713058492),(625,69521425950599287018160262),(632,1035942826683719814),(637,14295834793),(638,860291444757594268),(639,1040450275608535175),(643,140202833797333),(646,77380587498742194661343389),(647,14020592918958323998812),(651,123709488152735),(653,139654084747433),(655,117111948648617),(657,309514329740854973941332312084),(658,9335151507164628623561),(659,1153054009516957872),(660,11745435807),(663,129757942939812),(666,139646433435701),(669,15385147572855914594364),(674,557138912105542943020330418228),(677,9408924972110828871878),(680,8302012213252605149236),(706,77078245453459833968918687),(708,14430052521),(713,11275280437),(714,9408884439711766380710),(715,1639378441399271468),(724,1148555359906676908),(726,1135039063399170220),(736,1148541614467653767),(740,140202431144134),(745,132504910110884),(748,1144046262788145329),(749,123709488226505),(772,1720444882952634419),(778,1148557009375469775),(831,9408812373322977894598),(833,3383639),(838,1720444884026638398),(839,1589840494832894014),(840,1139534415615606904),(852,2535595865248236584062326535585824),(855,1751936540138848260),(856,106389936675054051691593757),(857,1769950938648330244),(860,14352044320389790793794),(862,1153060608667254963),(864,17047650485),(865,126035128795223068785541180),(866,106389051208817217095868447),(868,3547445),(869,14020097521899533074524),(871,139653412757623),(874,17114169513),(878,139104663568468),(880,14430150792),(881,111225344855152483302383633),(882,8265145769249046364316),(883,3416349),(884,2535556242401824443232662807896093),(885,3547421),(887,999917878961766535),(888,3547423),(889,1747420847360221188),(894,14794766178158820032578),(895,279807093712985204193801805841),(896,109413353537668),(898,14942340130748496445506),(900,9445881522748867059900),(901,3416373),(903,67103352950438944727679108),(904,15101264029),(905,113643639274794003492175945),(907,500916748117353100495127143215725992837186),(913,3547457),(916,3219781),(918,33853944681730844303654916),(920,122060220711091),(924,14020088505352482988085),(925,3481929),(926,12138502600934768312408),(927,126035128817741066922393660),(930,1022569908321500267456127115302),(932,80273342496832),(933,1134987379439861884),(938,314474553190408551085539557407),(939,17114325164),(942,841834288957424684241984593949),(944,102762273731957281459183645),(945,86320790569056),(947,1080944183911415920),(949,132503634845865),(955,3514721),(956,2454463750953809558994823825375240),(958,1035908187637710950),(960,810728206269186100),(974,3481969),(975,36574286151890077655572502),(977,1085494518890438791),(978,1085491219550249096),(981,1148541614534877394),(982,139103322169557),(986,119860593524856),(987,132506252288133),(989,2292184663456931934276724996833312),(995,9445818464106941522125),(1020,15503532179),(1021,810745797917704222),(1031,88517128732700),(1038,16443564201),(1042,1085491218744918185),(1045,67),(1050,88512699531280),(1056,12148088979),(1069,17114218668),(1081,1098997070630109253),(1083,8486403092793753395252),(1084,8855473082259450224692),(1085,1099010816069132484),(1087,810733703222796349),(1088,116009819324548),(1090,80273342496888),(1092,77380144799411771899838671),(1093,9408924968811891458255),(1094,954873080286290009),(1098,9408924972109151125670),(1103,1008923978503233625),(1132,1044962122311188615),(1143,103366958043230825345597513),(1144,1008923972396064832),(1145,626473225600981800705675730997),(1146,14093884498194169839678),(1148,779213455983091866),(1151,3416445),(1152,14056855885013754445856),(1154,7261830582517546880698291272876055),(1159,1153061708313116883),(1161,8302039248048467902494),(1163,3383679),(1165,134152566751405),(1170,123709554942088),(1171,127555496910983),(1172,88521222651934),(1173,119305065463880),(1175,3137913),(1176,77380144799408473029337248),(1177,108207678930658481849024550),(1180,2393564522011669832017055712542742),(1182,314470019017617729175188652064),(1187,140202162692255),(1188,65288635654557348558962718),(1190,17114120351),(1191,17114218655),(1192,3416405),(1194,1085491218744901801),(1195,9003074081740625051817),(1196,2393564522011669832017055712854048),(1197,1044962122311188649),(1199,14130642861308592652320),(1200,1040450275608510665),(1203,123709488251039),(1205,73752777004220180550230217),(1206,119303454654528),(1208,123709488177287),(1209,9408812373322373521543),(1215,999886538988011662),(1217,139104663273524),(1218,262470492037476332793191841836),(1219,9408979020803647021252),(1223,17046626391),(1224,118757927395464),(1225,88521223110686),(1226,16376103093),(1227,105015844151461),(1228,9445872508950931939516),(1230,119305065381960),(1233,871547570167862407739535269919),(1235,12752117929),(1236,1482916),(1237,3514709),(1239,3449209),(1243,3383655),(1244,14093884494344469831742),(1245,1728678),(1246,77380587521269540660576461),(1254,14020097521897922011165),(1255,118761551708361),(1256,14020520860264573075516),(1257,103065538353158300222816316),(1258,963883583378350217),(1262,3449161),(1263,2109610787560398836092710112460808),(1264,1153061709319880926),(1265,127243279833567804797796360),(1266,9408979020803512574109),(1269,139100905971886),(1272,2535603292888472296343975930331168),(1273,2535603292888472287334577115463712),(1274,277331515939624790701357154348),(1277,1139531116677685405),(1279,4868370109736605151514842136567954),(1280,139100905914525),(1282,2576168112700238546999185020272672),(1283,9408924972107674493094),(1287,140203907670182),(1288,14020097521899197399100),(1289,2535588435190149223542019976560672),(1291,314466089824209518745889587232),(1292,140204578291884),(1293,3514697),(1295,7708157486397560741648699153154068),(1296,2454463750954141690464541191045137),(1298,6641476438213530296372),(1303,1153061708313116795),(1304,6641530481409864146996),(1306,1062977070576328868),(1307,841834289141892124979080306756),(1309,123705863176220),(1311,1153061709319880894),(1313,14093884496544566927422),(1314,1148555359906676895),(1315,62870636653085369849487502),(1318,1013430876733325513),(1320,115459392512147),(1321,117108659953811),(1322,127004800712744),(1325,14093884496545103724606),(1328,14496817309),(1329,954816452953907229),(1330,122060287959253),(1334,96718234826099057001496593),(1335,702630265642000437),(1337,37783433260371048564957213),(1338,113260906135695),(1340,1482918),(1341,314474552157359355011298205716),(1343,14093884496544566927454),(1344,15436013655),(1346,139650795937950),(1347,127558852591782),(1351,118761685827731),(1356,314470321470415540720478142508),(1358,130857454854310),(1359,8486475169637500076200),(1360,126457998540934),(1361,63477898215840277688793395428265082942),(1362,114852565098911130903347229),(1363,118760745992325),(1365,1458215),(1367,37783396443447944108728380),(1368,38388007003775639376035900),(1370,4204022622071227627635872269710040165350187078),(1372,38388007003775639510253630),(1377,71335183601388607151308932),(1378,1153060609606951100),(1382,15235195044),(1383,1153061709319749822),(1385,14093884496542821785631),(1388,1482927),(1393,38388006850642804872568861),(1395,314474552120375782775898505247),(1396,96718751334932020552007711),(1397,98964167098409),(1398,9445881516150320775340),(1399,102763306749625409194074141),(1403,8053497897),(1405,118209446625427),(1407,1139532208202579996),(1409,314472436869243447634991497248),(1411,9408843898520101027960),(1414,1004420928095117432),(1415,119860593524800),(1417,972895730905170079),(1418,14020088509750529499195),(1421,1148557009375576286),(1425,108203214755541699262603271),(1434,113945095817803035383988232),(1437,122060287959219),(1438,14093884494345342033979),(1441,77380661434358721370620077),(1443,9408979022454189686972),(1445,134705074331846),(1447,972895731106521223),(1448,118761685950662),(1449,122060220833990),(1450,1139532215585316984),(1451,76473561164703735578198173),(1453,72846304000439192561197192),(1454,1085487370991116408),(1456,1085494517078286505),(1457,122060220711059),(1459,119688342092277903713206338),(1461,8855446076609772716231),(1462,106389051190801168849281056),(1463,1153061708312854651),(1464,1040450275608510599),(1466,13614134027244725207072),(1467,70125667467949770584162437),(1468,8560262142083443769477),(1470,1080995317645164735),(1471,77380661434356521609445582),(1473,14093884498194169970782),(1474,9445881522748665798861),(1477,106389051190798420002734111),(1480,1148538315999994054),(1483,2535600813381616266739538607964192),(1485,1801456345166266374),(1486,106389936675054051691864093),(1488,127008023060627),(1489,15101141152),(1490,1376296),(1492,113643491687329514750935113),(1495,69521536635570077950345353),(1497,14496972935),(1498,19608202266205466020106811986078670880),(1499,299617157098894243277373513760),(1500,1728702),(1501,14130777986341454708796),(1502,314474553264218049226603929629),(1503,309514329740854972839673200669),(1504,131404995559591),(1508,950370032092782724),(1510,108203214796074095909396553),(1511,14093884491596093440062),(1512,115457101755155197662339103),(1513,170160791926406762045179126039182974386198),(1516,2454458795566616722231602266636319),(1518,38388007003775089955758153),(1520,106389051190802268360810527),(1521,16040575151),(1523,2535556245424471096730552237522982),(1524,10738606213),(1525,14093884498192559169598),(1527,103366958029716727928528918),(1528,77380587633871626241040558),(1530,106390158035979087915786269),(1532,120960776315090),(1533,990910679573143685),(1534,14315015698960621871108),(1537,12617949353),(1538,9445881521099398504670),(1543,8560239617486827618436),(1545,1139534415280120018),(1546,118761685926095),(1547,11342708881),(1548,11342700689),(1549,1098997070630109389),(1551,77380661420845722727334094),(1552,139102651064477),(1555,14295834771),(1556,77380661308244735987212496),(1557,77380144857966262831538351),(1560,1153061706366836926),(1561,111225344864159680946511889),(1562,122060489294039),(1564,72845344589573134576918664),(1565,1139548160853287132),(1567,14899929301),(1571,14497161349),(1573,1360019),(1574,981897982156111924),(1576,140204713058524),(1577,13245307245357341409368),(1578,8560262142083443753129),(1581,15503605929),(1583,118760746311877),(1584,8117378109642684366900),(1588,140199679279263),(1596,2576175540340953888138649257287712),(1598,119311306784854),(1600,1013429776953188487),(1601,1153061709319880876),(1602,118210990252192),(1604,106389051217824415410806801),(1605,123709958054086),(1606,15503769769),(1608,2535603292888472296341775363342365),(1609,129757942677573),(1610,140202833797318),(1616,812121612837113087063264665670),(1617,9408911456363406213310),(1618,14093884498193632993367),(1620,14295908553),(1627,9445872508950931800237),(1628,127008023134409),(1629,11275280449),(1630,123314344747336099095494722),(1631,1148557009174143198),(1636,77380144799411771899814089),(1638,127554691563655),(1640,103366958002694580072947734),(1642,118760745992232),(1643,2576128491667288936085707345477676),(1648,1843368),(1649,9482765963555997745204),(1651,118757793079432),(1652,1099010815397568681),(1653,122060287959206),(1655,123708548391071),(1656,132504305901737),(1658,972895731106242695),(1659,1035941177416278183),(1660,15089914069593136472110),(1663,106390084249006641502658592),(1664,14020097521899197530172),(1665,106390158035981836896362576),(1667,1035941177416278194),(1668,1035943926598009031),(1670,15101264031),(1671,1035941177416278159),(1672,16175145185),(1673,14093884498193834369118),(1674,108205871149742556915228742),(1676,574468258824028433212132106404),(1677,140754602934431),(1679,9408974516654398226591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2516024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb4088cb530921 0x139c04783b70666 0x22c006834d066e 0x12e42218406811f) (w 0x23c42483370a0a 0x70637784f0811f 0x2e4442b808d1561 0xcdc22884750382)) (q (w 0x24045808300a6 0x706285800d10aa 0x20f20e6c90f0cfd 0x73442b88791866) (w 0xe7c14b83710fae 0xcdc28481c1189a 0x1ebc3ce8053069a 0x20c04788510e26))) (q (q (w 0x212c324808b1086 0x70600688550012 0xccc24883c90809 0xcdc0e083b516d6) (w 0x34045808f069a 0x2dac19981108383 0x23c0e08505076a 0x341a683370116)) (q (w 0x201422285848117 0x126c5ec84970232 0x1924317845109ce 0x23e42a85dd1096) (w 0x28ba088cc311899 0x21fc626867306e2 0x1144284848108e2 0x4422834d066e)))) (q (q (q (w 0x1ea447f808b108e 0x18bc04180530ca6 0x212c324800d10aa 0x4420e0c83d0012) (w 0x23c40284790526 0x70442486ad17b2 0xcdc228837f0bba 0x3442a862f069a)) (q (w 0x442280830012 0x23e029808b108e 0x1f5c3f682c7093d 0x2f64096812b100a) (w 0xd34228837f0936 0x2442586490c5e 0x211c00088450106 0x23c42880530116))) (q (q (w 0x12e2088c00d10aa 0x44441e41c188e2 0x23c42881c11092 0x22c4238001108a) (w 0x78466b408f80a6 0x1f5c53f858d0bca 0xe7c4288879049e 0x120423881c10fda)) (q (w 0x1b2c0d28d031092 0x23fc48b87770f3a 0x1ea43d387b10f5e 0x215c32b8ab10ca6) (w 0x211c0008845011e 0x212c32480830116 0x215431780530012 0xdfc426883f001a))))) (q (q (q (q (w 0x36429800988a2 0x10cc029c13d015d 0x34526408399c2 0x211c0a384c48117) (w 0x103c20d8ce107ca 0x2a8a047c8430ca6 0x2be2d889b7122e 0x37e00080df108d)) (q (w 0x4460008c95108d 0xb0c19285771541 0xf3c02b83310746 0x10ac1fe84070026) (w 0x442384c905da 0x1ee41d580ae828f 0xb540a388571422 0x211c23582590c5e))) (q (q (w 0x51e42586490002 0x127442b8bbb1a25 0x18bc0a38c8b192a 0x4423846b04b2) (w 0x195460f41479096 0x37c47f82e50ce6 0x194c24e88570f52 0x4ac20f8b971562)) (q (w 0x19240a388490d5a 0x18bc33585dd1096 0x9642358001108e 0x37c24e8b96828f) (w 0x11ac12c812b083e 0x4423814705d6 0x32540a28ce081bf 0x51c17580df1092)))) (q (q (q (w 0x37e00088470bba 0x1c3c31481811899 0x13242a88407053e 0x215c08882f305e2) (w 0x37c42184211562 0x4423825908d6 0x196416f853c828b 0x95c58a86730c16)) (q (w 0x1ea43d388ff136e 0x51442586490ca6 0x215c41f811105aa 0x274c1ed82b71562) (w 0x18bc12c8421155e 0x44606f884308d6 0x13e424d853b0ee1 0x444424838b0256))) (q (q (w 0x11ac06f88430842 0x32ea06fc2590c5e 0xe2c42181118a3e 0x19cc301849b06fe) (w 0x37c42282590c5e 0x211a0a2c12b08ca 0x26bc329864b187e 0x2e5c24e81450f7e)) (q (w 0x37c42282590c5e 0x32ea0a2c12b08ca 0x211c42181478b12 0x5160a284190846) (w 0x17c20c0c57918a9 0x16bc61d80091a22 0xa0c52d868d0caa 0x21542cc8853107a)))))) (q (q (q (q (q (w 0x8f40a3883c8013 0x136c62641a590a6 0x32ec42941c189aa 0x7861de840c839b) (w 0x8aa121c3310815 0x150c13c81611676 0x1324146424f815e 0xa3602b8bc884b3)) (q (w 0xa5e2e584d91635 0x24a163c2b7146d 0x3428a4045808a 0xef42a2400d8a32) (w 0x210c2138b4e8127 0x131c11142dd8792 0x88e21483c9187e 0x201416884db187d))) (q (q (w 0xf240e0840685df 0x122c04642f58852 0x78c2118ab105ea 0xfc44a4880508a2) (w 0xbbc42a842907ae 0xbbe6138780811b 0x32e43c0820d153d 0x210c16e805d00ae)) (q (w 0x2e5a16ec4290792 0x122c41e812510fe 0x11041688c4d10aa 0x30fc54782f1093a) (w 0x78c2148451098a 0xb4616e842305fa 0x32243eb8059090d 0x1274184873b0eea)))) (q (q (q (w 0xad4204840705aa 0xf243c082d107ce 0x108c0f1803f0852 0xdc5a842d185ba) (w 0x277a17ac42905e3 0x102420382d5093a 0x1443eb838d0246 0xb7421182f505a2)) (q (w 0x78c01f84290792 0xb44111884885a3 0x194c16a8b3485a3 0xf9c31682b50812) (w 0x108c04683c907d2 0x191c111884905ba 0xfc40f182d11292 0x214c01f842907ae))) (q (q (w 0x338c004408d8dc2 0x78e4c887ec8013 0x3132111c1370019 0x38c57d42d188fa) (w 0x13042638c4c81c7 0x9b6136885485bb 0x307a17ac62f1a01 0x1a7c5c243138cce)) (q (w 0x2fc40ea89e0862b 0x2e2a0eac6610d32 0x1a7c0ea432d8702 0x11c4168432f8c7a) (w 0xcde2078a6485a3 0x195c232863703a1 0xdce63e83e883a3 0xc36290856b0619))))) (q (q (q (q (w 0x96012835505a5 0x532130c35b04c1 0x1220a6c23b0356 0xe40874049874e) (w 0xe610580db0456 0x241206dc12b1921 0x1a0c1fd83f90c22 0x6dc10d410f936e)) (q (w 0x26520acc1590a5a 0x6ae32182210476 0x14840b981590335 0x29e40d58643040a) (w 0x4e009876682b3 0x29e20b9c2f311b1 0x1b020acc1590a8e 0x6ae102891b10b6))) (q (q (w 0xbc436421b8c86 0x8862a88852805f 0x21144298001108d 0x229c00b88b48477) (w 0x19042ba826885e7 0x82c4cb4269858a 0x316c114818f06ab 0xd6e2b8845900ba)) (q (w 0xc921cfc435188d 0x5b41ad43a7874a 0x30140e48a1886b7 0x1a840ea41c98576) (w 0x212c2d782408757 0x201414181050d1a 0x3282120c49d0996 0x23fc00186cb0686)))) (q (q (q (w 0x194c3d88a1b0f52 0x9a001c62f0c8e 0x83c071402786ce 0x83e31d852481c7) (w 0x25aa1a1c64107fd 0x1a7c5a143b18862 0xed6247850c8767 0xdf21b1c69f06c5)) (q (w 0x5341f9437d89be 0xb1e20e82c68777 0xb8a0f3c55903cd 0x194413042e386a6) (w 0xd4e208852284c3 0x113a057c64d015d 0x46c06a43cf882e 0x46e2ba81b481ab))) (q (q (w 0x233a0dac35d1085 0x1df21aec89b0ab6 0x21040ae8155199a 0x6d42ad8c8d1096) (w 0x4ec5d143d58aaa 0x5c42a8ae30fda 0xf860a886d487b7 0x212a0acc159046d)) (q (w 0x157c0ac82f9124e 0xf542aa81b50ab6 0x33341574159845e 0x6d60ae884102aa) (w 0x174068811b10ad 0x33344128012846f 0x5744208155036a 0x8dc1f08458836b))))))) (q (q (q (q (q (q (w 0x6d440283db10ae 0x564117855519de 0x5661f8800119c2 0x1cc1ad80d70a35) (w 0x45a039c45902a2 0x69c42e896d18be 0x62443285dd0ab6 0x15541f884e700e6)) (q (w 0x1ce0ac8ce10002 0x35e0a88d1919e1 0x45e41c856111c9 0x5664728557119d) (w 0x69e35186670709 0x2bb20dac2671705 0x186410342378eae 0x1532103c95b16c2))) (q (q (w 0x71e30f8a19038e 0xaaa133c00b0025 0x12dc25882f5014a 0x1ea447f864b0cae) (w 0x19ca052c7a7122e 0x75217ac6590876 0x50e26486a10286 0xd5a17cc38716d9)) (q (w 0x2182038c0710b46 0xd5e436885f00e6 0x66a024c06b0091 0x844d3835b99d2) (w 0x189c105835a870b 0x894105838486b7 0x29145e08c68870b 0x10bc31086290816)))) (q (q (q (w 0x3720abc4dd02ae 0x146206ec4d7025e 0x253a1eac515069a 0x121419843db8c46) (w 0xfa603988e887c3 0x40ac851b022d 0x1c04103411791d2 0x200442a8153040a)) (q (w 0x1fe43b78bf5045e 0x155420880cd02da 0xfa446188e90002 0x33647488ed1976) (w 0x21040aa8ccd0e95 0x20e4117885502ba 0x155406688cf0aba 0x45c43788e90002))) (q (q (w 0xd740898158819b 0x1b540a8855508b2 0x606688e90002 0x23a40008cbb10dd) (w 0x33632281aa8003 0xf7c1e083c30549 0xf443d5411387ba 0x18741ad4117885a)) (q (w 0x211427d882682a7 0x15c02682ee82b3 0x211a0aec8451086 0x107c20c8845011a) (w 0xe4409184f88357 0x3443248652840b 0x2f7415e42079096 0xe2c1c387050f2a))))) (q (q (q (q (w 0xfdc0e18ab504c2 0x23bc3a28611078a 0xb6c422883f109a 0x2ea43d389b70d06) (w 0x70e31786510836 0x14dc17e82a910a5 0x18bc324873c84c3 0xa961f8823d10aa)) (q (w 0x16ec56986fd1735 0x106c16d855b0006 0xaf61e383c50c1a 0xbbe09b84d10019) (w 0x1a8c0a081f30019 0x211404983988283 0x24e429841b00e6 0x7ce2f8856f19c1))) (q (q (w 0x168c338875716dd 0x212c2e281f30b16 0x1e9c47f86830126 0x1a8c20d826d0f52) (w 0x31342808503093a 0x211c32584cd0986 0x215409d887f0c5e 0x212442984c9047a)) (q (w 0x25546704093907a 0x7ce4228843057e 0x7cc17e80f50125 0x13344238c4d00e6) (w 0x212442984c90986 0x12e40d681c88127 0x1a8c2e281a70d36 0x21140ae87a481eb)))) (q (q (q (w 0x45c158823e82bb 0x209442382c105da 0x10dc41380730302 0x9842ae87b702ba) (w 0x3d442582a908ce 0x19ca07ac8530aaa 0x1a5447f887f0caa 0x1ea409d883d08a2)) (q (w 0x9b40a0888b0b96 0x215431782210d46 0xfda0c0c84910a6 0x33820e4c58d05be) (w 0x7ce42188490a3e 0x67a11fc6a31991 0x67e218848117f6 0x322c64a824110ad))) (q (q (w 0x90642a8853047a 0x8ac01c81710335 0x281201cc4e50082 0x5c61418125095e) (w 0x2dda02dc05b19cd 0xbb41988781074a 0x102c61a83d1051a 0x14e463c4261880e)) (q (w 0x9b632884a70532 0x132c47a82831009 0xb7e4298647093a 0xd6a176caeb10a5) (w 0x316c40e856f0892 0x8a405582ed104e 0x2ae176882702da 0x8c0a8816f0f01)))))) (q (q (q (q (q (w 0x834503856b061a 0x89c36a861d0c4e 0x2012011c16d0156 0x127426e84f7024a) (w 0x5be33086ac8157 0x8e41e80230399 0xbb644080550191 0x10b420383fd039a)) (q (w 0xb7c0048854861b 0x215c24e84e70bba 0x10845d440098992 0x57a16fc6310c92) (w 0xb043db80a912aa 0x210c198c5730ba6 0x243e589af05be 0x212c18684c905ba))) (q (q (w 0x214a004c8530046 0x4e460b4147828e 0x32243f687d71976 0x1ec43bb81250d62) (w 0x19240a388431752 0x21240d580231096 0xb7642986310012 0xe343eb80590235)) (q (w 0x21544f287ec861b 0x13e4228845f08c2 0x1ddc65d86d5061a 0x212c3248ba90f62) (w 0x214c31881ab0046 0x114422f8c60861b 0xc3442b435b8bba 0x51c42182dd095e)))) (q (q (q (w 0x260048849024a 0x9b442b805d0235 0x15744248827024a 0x1cc20a80010552) (w 0x24423823d0476 0xf5c42980231096 0x210c217805a8013 0x81424d87d70716)) (q (w 0x212c324812508be 0x37c3f683d70476 0x1ec43bb80d110a2 0x214c3188023040e) (w 0x10b4063405b8012 0x16c42480738276 0x37c3f683d70476 0x8c00480d110a2))) (q (q (w 0xa7c1f0405b90a6 0x210c2648c950276 0x103c20f84211092 0x214406f87ed00b6) (w 0x8c00480d10476 0x96202dc3d710a6 0x21441a2824106ee 0xe4a08dc8550046)) (q (w 0x16bc2d4826f0b4e 0x198441f81a10c76 0xe2c05587af0f3a 0x34411d884910a2) (w 0x2ea43d8877707ae 0x1084011884b0c92 0x18c442a81a51086 0xcb417c838910a6))))) (q (q (q (q (w 0x21441c584f908a2 0x212409287b10eee 0x2ea43d389170236 0x8ec318884b0c92) (w 0x241eb802301a2 0x21540d288430842 0x13e4518885300b6 0x46c42481250716)) (q (w 0x24068823b10a2 0x1ddc3d3891707ae 0x212c3248ba90f62 0x69442184210046) (w 0x214c318805b10aa 0x1274645884880b7 0x2bc5e78bd105aa 0xa0c011884b122e))) (q (q (w 0x215406f87ec8157 0x321442481a50276 0xb7c65d841f1086 0x215c05587a7040e) (w 0x2144068823b00b6 0xf5c011884b0012 0x2122004c8530c62 0x107c4218cbb19de)) (q (w 0x1774318820705be 0x93a02dc84b10a6 0xb542c2885710f2 0x132c09b85170c42) (w 0x1774324842d12ce 0x8c42588530aae 0x192468a40ab936e 0x21e442588530aae)))) (q (q (q (w 0x103206fc0230bba 0x115c42a411b9772 0x29fc68987ed0caa 0x245c24e81c1173a) (w 0x1aac42487b10eee 0x1e9c05585dd0d0a 0x214c2ab823b00b6 0x20141eb80231096)) (q (w 0xb1c0ef41478012 0xc440ce88430366 0x9e4020842f1372 0x213408d840b03c2) (w 0x1ea44a88631107e 0x2ac42487af0f3a 0x2cf41eb85570476 0x1e9c48b85dd10f2))) (q (q (w 0x1924004880500b6 0x51c42980231096 0x2bc13c80de8237 0x1e9c4db811b05aa) (w 0x212c429855700b6 0x2be00488050046 0x4d42d78c330fad 0x19844218585148a)) (q (w 0x137407086ad034a 0x2ac05788570526 0x16c3d387af0f3a 0x214c2ee85570476) (w 0x20141eb80231096 0x289427c405b8012 0x253a055c119026a 0x172c17b840d0c52)))))))) (q (q (q (q (q (q (q (w 0xbdc65140af89ba 0x1f5c03d80af06fa 0xd6c05581150676 0x1374149805b10a2) (w 0xbf4004880510ae 0x19245d487b10eee 0x18c421080231096 0x10b4111407b90a6)) (q (w 0x982055c4dd0d46 0x210c21781570af2 0x1374055884900f6 0x2144004880510ae) (w 0x33a4020407b80b6 0x18a431281cd044a 0x2440284070c36 0xf5c11d805b10a2))) (q (q (w 0x33c417180d68157 0xa24020876b0aea 0x8c294868507ae 0x2bc0a98224815f) (w 0x2ac2178cbb0a52 0x2144004880510a6 0xf5c11d807b00b6 0x21540d2884280f7)) (q (w 0x13cc27b845f071a 0x2ae42981ab025a 0x2be42981f91975 0x26c0868059064d) (w 0x1f402280af012e 0x2ac3eb83ad00d6 0x1ddc5ce87ed025e 0x21240d586530f62)))) (q (q (q (w 0x1ec24e84cb0382 0x8c42586490476 0x2014429863107ae 0x1ee02d88510012) (w 0x3214112810b04c1 0x1fec1368847085e 0x30643eb812d02a6 0x33bc29488490356)) (q (w 0x15740d2882710aa 0x214403d85550552 0x8c425885300b6 0x32004c009100a) (w 0x79a006c1330442 0xc0c3d380a504fa 0x18bc324841b1752 0x210c218822280b7))) (q (q (w 0x20fc006887f00b6 0x23411e8855108e 0x23a006c853108a 0x26bc1658cbb19de) (w 0x244c53f82d10f96 0x1924006849d099e 0x215432b862f1096 0x8f435380d110a2)) (q (w 0x1a144298845011a 0x24bc103400d81fe 0x214c31781ab194a 0x22c28f405b90f2) (w 0x106c65d884300f7 0x201414184bb1572 0x34402d8849001a 0x23411e8855108e))))) (q (q (q (q (w 0x214a006c853108a 0xebc00488450222 0x211c20d884300b7 0x214c0048845011a) (w 0x194c02d82a8811f 0x8c4258649011e 0x23411e88550c5e 0x16e4298009108a)) (q (w 0x293413484510a1d 0x214c046823d10aa 0x114418d408f91fe 0x15cc526819f012f) (w 0x1ea447f862f011e 0x1e9c48b868904f2 0x212c324800d00b6 0x8f442a86570046))) (q (q (w 0x214c0048845011a 0xaa443b8d14811f 0x19243448279011e 0x215432b88471096) (w 0x214c422808d047a 0x16c3d38917136e 0x23e0118009001a 0xaf2052c3851975)) (q (w 0x1e7c1cc86111646 0x18bc324883f109a 0x52055c8530836 0x88409b851306fe) (w 0x1ae4508872708a2 0x2ac24e84b10496 0xaa443b841b0006 0x18bc41f884d1086)))) (q (q (q (w 0x8f442a8277100a 0x2114046884710a6 0x212c2dd85bd0012 0x25c28940038046) (w 0x127409b843104be 0x9dc402862f17d6 0x211c429823d10aa 0x11445264097811a)) (q (w 0x2154317887f1422 0x2ae429808d047a 0x12430e80710071 0x1e0448983b1057e) (w 0x2fec12f81ef043a 0x2ac2408a530266 0x10c41d7809704f2 0x9dc402808f0006))) (q (q (w 0x1a0c4db89171436 0x1ea43d387b111fe 0x2154423868500b6 0x214c422808d047a) (w 0xe0118009001a 0x10d40f18aa705cd 0x363f6812f108a 0x1d141b480310579)) (q (w 0x2ea43cf87a70d06 0x3442182a910ee 0x192413b880514a6 0x213441f80231096) (w 0x211c25380db0fda 0x21540d586570c5e 0x24422808d047a 0x13ec154403190a6)))))) (q (q (q (q (q (w 0x212c32486531976 0x6ac11e88550c5e 0xc45c1403990a6 0x129c01c87a7122e) (w 0x211c011884b0c92 0x2114046823d10aa 0x2122018c8530012 0xd0a001c0310006)) (q (w 0x294c006404988a2 0x512006c8450fda 0x16e429885101a2 0x8c02d86410149) (w 0x2114046823d10aa 0x16e14988530012 0xcec3eb8c191975 0x3442988430356))) (q (q (w 0x16c01c87b10eee 0x2340018857100a 0x1c60118009108a 0x211c27486410385) (w 0x23411e885508a2 0xc12047c853108a 0xfb40e182b509d2 0x286c320807108a2)) (q (w 0x210c15488770f62 0x201402d800d0072 0xc42b80231096 0x8f442a88470356) (w 0x214c0048845011a 0x1b140478be0801b 0x156c5d487b10eee 0x215431781ab0c92)))) (q (q (q (w 0x2344238853047a 0x1243624039908a 0x192432987b10eee 0x8f442a862f0356) (w 0x2114046884710a6 0x1242ae81588093 0x214c00680391086 0x212400480231096)) (q (w 0x260c23f83aa801b 0x12603d88768073 0x2114006807b1975 0x274202dc8530012) (w 0x113414e83e510fe 0xcd42da82b50c82 0x7b461983050bce 0x1e7402d8843071e))) (q (q (w 0x1ec43d788ff1436 0x214406882070f52 0x10cc317884b107e 0x32ec61f88470092) (w 0x127401c885510a6 0x1f5c011800310ae 0x24422800d0106 0xc1415a83e680b7)) (q (w 0x144450d884306fe 0x194c16887b1047e 0x16c35180f50302 0x30fc21988470092) (w 0x8c42586491976 0xe442a862f09ce 0xc42b800d093a 0xe64298009108a))))) (q (q (q (q (w 0x7ca02dc15d1085 0x210c038c08b09ce 0xe419b88470836 0x244228853093a) (w 0x1c40064039801a 0x1c64218009108a 0x214c04688470836 0x50203dc009108a)) (q (w 0x22e21984e70126 0xdfc35980430615 0xb4408785110dee 0xa943d380bb0172) (w 0x20145d4879f0302 0x22c177805b01ea 0x212c324883f0d46 0xe4273800310ae))) (q (q (w 0x124119862f0866 0x215403d88471976 0x8c429808d047a 0x211400680830fae) (w 0x1ca400a40038012 0x43c50d858d0dee 0xe3c3d387b11442 0x344103807103da)) (q (w 0x1243eb800310a2 0x18bc1198cbb0106 0x234423823d10aa 0x1924006803900f6) (w 0x211442980231096 0xbb441340038012 0x244228003079a 0x2442284330466)))) (q (q (q (w 0x584499400d90a6 0x12a44028c69148a 0xc44778857093a 0xb6c3d38683136e) (w 0x212c324855b1752 0xef431486210046 0x8f442a862f108e 0x2442280030792)) (q (w 0x214c00688490356 0x5ac0728780801b 0x211400183cd0c4a 0x2600688430012) (w 0x32ec00489bb0005 0x126a001c83d10a6 0xb545b140098716 0x561998312801b))) (q (q (w 0x26f2011c3791a1d 0x136458340318d4a 0x192c20d86528073 0x12610d80028087) (w 0x27ca02dcb710025 0x18d412e87610c1a 0x117c27c877112a2 0x22dc00088a880e3)) (q (w 0x56269801480f7 0xd4a041c45f07bd 0xcc042408b894e 0x281412d824d038a) (w 0x31e449c80ad016a 0x193c50b86570656 0xefc31c84a70116 0xd1c396403388be))))))) (q (q (q (q (q (q (w 0x22e2698c34810b 0xd601e80350639 0xf62b682eb16f1 0x2363258649115d) (w 0x23e429681b70631 0xefc2088082811f 0x20e00b80010c6a 0x112049c0ef01ed)) (q (w 0x91c39f4045826a 0xe5c64082a0812f 0x3c13340a58746 0x16dc49e40ab8022) (w 0x346104885e815f 0x35e2e884d913c1 0x13ca06fc00f0541 0x122405540e58d1e))) (q (q (w 0x4ec24c40ab88ee 0xccc19485110a32 0x3d60f68ae881df 0x193434189170369) (w 0x19fc1bb89e081ef 0xb641b5410b89b2 0x2c626f80b0821b 0x13c2088c2e51625)) (q (w 0x1a45238091006e 0xea4018411b8046 0x173461586968063 0x1a5c1b084fc8267) (w 0x11544f841418cc2 0x254416341458cb2 0x1d6c3e18a1e828f 0x1bac07941538c6a)))) (q (q (q (w 0xa0abc46b02a6 0x190c00141598432 0x60631f800282bb 0xa0cfc6450005) (w 0x8440af415582aa 0x686108827282bf 0xa0d2c9eb0005 0x2b3400141ab95b2)) (q (w 0x6d61088c0e8367 0xa0dbc9a90005 0x84427e41c19806 0x71610883308387) (w 0x502001c0cd0005 0xd2c29740cd8422 0x1a6a0a0c59b0bf6 0x3a20b7c69d02de))) (q (q (w 0x6cc29840e9888e 0x119448089cc8367 0x180430680da839b 0x77e32b84b481b7) (w 0x78621583c9139d 0x78e33384d30d29 0x2a92000c0170001 0x1c20f3c63504ba)) (q (w 0x5342f941ef883a 0x6e4014414d947e 0xaba0adc15b0a66 0x10d418e82e9073e) (w 0x6e61628c27051a 0x6e417d8035044d 0xb14192831d0ad2 0xa341e48629086a))))) (q (q (q (q (w 0xd3c2d64035984e 0x2dc4ab815116ba 0xf2c31282c50c82 0x2a017c02f006a) (w 0x164c01740b786da 0xd3c1b680de805f 0x19042bb89570642 0xf2c3128435058a)) (q (w 0x37e01a8c27051a 0xc840da820f016d 0x2ac1f340b78c4a 0x18a45d982b08157) (w 0x129c5ba85e4836b 0x16a447541b98b62 0x7ac0da815b0372 0x23343f287ff0252))) (q (q (w 0x22d441b88c111c6 0x189432083c90b26 0x18841f3848d08a2 0x2ac1b8839b06de) (w 0x2dc2aa85730ad2 0xa3421a82c5005e 0xf2c01a80a506fe 0x32a400180df184e)) (q (w 0x198434980bc8007 0xd61c6826a805f 0x412052c6411835 0xe2c24940ab92be) (w 0x2f62168406816f 0x24a06fcae30001 0x24e24a802506a2 0x41631c82390225)))) (q (q (q (w 0x22d2089c4831331 0x1ed2094c89917de 0x14c3f2415b8982 0x14e0f481ed174a) (w 0xf3467083410191 0x9c1f882f31826 0x2e920dac40f05fa 0x7045d240898112)) (q (w 0x15340ec854e8373 0x24e04980fc8383 0x3f620783031255 0x4f44368c330fc9) (w 0x344c3e6879d018e 0xc0c2ac81b511d2 0x233427380fd0b62 0x2e9207ec8b511d6))) (q (q (w 0x6ac0d2415582aa 0x12f403c81088357 0x6460c88ba48213 0x229a0dac4a91769) (w 0x12c5d241d98006 0x79e32b81e68097 0x12742538c3f1169 0x7ae1dc87b483d3)) (q (w 0x3a0c6c18d1749 0x23320f9c48908ee 0x44a102c5590abe 0x1a8c61441138d4a) (w 0x82617a8144840f 0x442107c5791749 0xa640004111885e 0x86609c8be88423)))))) (q (q (q (q (q (w 0x210dca730001 0xd4c000421d99fe 0x88e20e82f88443 0x6ca0e9c57b03a5) (w 0x1ba400041b382ba 0x8ee2bd89f48473 0x3d205bc41d016d 0x2f9c00040f58242)) (q (w 0xce0198000847b 0x7aa0a6c69f0299 0x194408741eb8c82 0x33634f80cc821f) (w 0x2e920fac1f51749 0x53c5d241f783ee 0x8fe2ba8ba4829f 0x2e92120c56b1749))) (q (q (w 0x15bc5d2424b8aee 0x93e2b88ba4849b 0x2e920fcc1f91749 0x7c45d2417b82f6) (w 0x6160c28ba483e3 0x2e9202cc0591749 0x1545d2405d80ba 0x11e0238ba480ab)) (q (w 0x2e92027c04f1749 0x59c5d241838306 0x5b60b68ba482cf 0x2e920a8c1511749) (w 0x5ac5d2417d82fa 0x61e0c38ba482d7 0x5da0c7c18f1749 0x5e40af417782f2)))) (q (q (q (w 0x5e632681de82bf 0x22140efc2330e91 0x14c2009c013047e 0xacc0fe815d02aa) (w 0x77c4428013055a 0xe343bc4013910a 0xb6c087415d8c5e 0x77e6258012821f)) (q (w 0x8bc43741fd80aa 0x97e02e818e84b7 0x61a130c05d0319 0x99e0b5804702a2) (w 0x2532134c16b0025 0x7c40cd426b82da 0x267412141f183ee 0xccc19483f11132))) (q (q (w 0x1884011840c8487 0x4bc26e81d7022a 0x75e22f8738822b 0x9b602e842f0191) (w 0xc8a101c58d0405 0x77a139c05d041e 0x60e02a804b0306 0xb220adc4c702b5)) (q (w 0x189c18041df8d3e 0x5b4114822704f2 0x218213ec9170d06 0x1640654299845e) (w 0x8941488176853b 0x4c5d0820d1896 0x32402b805d009a 0x103c001889f009b))))) (q (q (q (q (w 0xd2426c84068543 0x228445683c90116 0x228445683c9014a 0xd9c207888f0842) (w 0x322052c8c10542 0xeb404a42a180aa 0x58e2d88162812b 0x26ea054c0a902bd)) (q (w 0x7c20afccb902da 0xa96113818f0416 0xaa61608573074d 0x7f2156c37519ed) (w 0x47411c42af82da 0x89c1aa818e8563 0x59c0cd42b38452 0x216c3ab820b0452))) (q (q (w 0x25341068268857b 0x5540db4269929e 0xafe02581fc836f 0x6da162c0590185) (w 0x63a0dbc8c10466 0x6da119c16d049a 0x23040dbc863045e 0x17140b68a9c8593)) (q (w 0x54415e42d1849a 0x90454342dd8322 0xacc0c642e582da 0x13e0b5804f031b) (w 0x4ca159c403063d 0x1c2433c81a5069a 0x4ce0c086610b3e 0x69458785cd03c5)))) (q (q (q (w 0x14fa099c2970266 0xf743a989b71556 0x14bc313851d056a 0x606324823f0a5a) (w 0x107c05981af0462 0x16bc42f81c310ca 0x78c23b8acf180a 0x18ec2cc866109a6)) (q (w 0x31441ec87ef08a2 0x6962708133052e 0x5440bd827b03e1 0x8c411f81810bf6) (w 0x107c05988650b5e 0xd3442f887b019a 0x694587831506a2 0x1fbc228863b0b32))) (q (q (w 0x4cc14b8c5107b2 0xacc15440cd89c2 0xd3429385d3030a 0x4ce00186e506a2) (w 0xc3c18b8b91161d 0x2b3c4c383bb0582 0x15742ad885d0266 0x15540a685c510ca)) (q (w 0x314414b83d9019a 0xff2066c4e10b32 0x7f40098a8f055a 0x30602580550182) (w 0x2c00780110025 0x3e24184730017 0x2f2008c4c71111 0x35c00781d50c36))))))))) (q (q (q (q (q (q (q (q (w 0x32dc11b400f8992 0x16740fb85fa81af 0xe740774133847e 0x1edc4b8801281df) (w 0x159c3e3414d822e 0xaec0d681c682f7 0x28043f741818b8a 0x61622884610d02)) (q (w 0x54403481f50375 0x6b60c180c2834b 0x15020d5c1ab0371 0x101c16a840f18a6) (w 0x89c3498161081a 0x189c312851d0042 0x54429641af8c92 0x4a0dcc63b0b4e))) (q (q (w 0x2420e3c04b00aa 0x63c0d881bf14ea 0x24602c81f50322 0x2920d8c1b90579) (w 0x6b40d840a5911a 0x18cc356801b035e 0x6be1178864835b 0x61400441ad835a)) (q (w 0x8bc42f885d10d6 0x18cc330801b014a 0x169c31d8119032a 0x192425f86ad057a) (w 0x9c2004c1ad035e 0x6c0048185845e 0x2635681ab0d5a 0x11e0b58047030d)))) (q (q (q (w 0x2dfc0ea83771695 0x126c24e845113c2 0x2194324801b06be 0x5ae42e886b0716) (w 0x7d403481bf161d 0x1fbc3ec83b500b2 0x5ac08c811f0246 0x65c0ca8015100e)) (q (w 0x6541bd8293045e 0x2431980a5057a 0x5600d8185097e 0x1d220b5c4dd1a35) (w 0x86408d8b63008e 0x1fbc3ec849d03ea 0x46408f8123016e 0x1ec424d81510eee))) (q (q (w 0x117c32482df0716 0x219442e886b100e 0x5ac117886f10be 0x2400d80a5057a) (w 0x2625f80150c66 0x8bc00ac3ef10bd 0x2602480090036 0x6e26e829301c1)) (q (w 0x122023c5b30219 0xad404b40b7845e 0x8fc0aa81b302b2 0x1cfc1238092812f) (w 0x332049c2b5004a 0x156c00a80090d3e 0x33605b885d10ca 0x1f640fc805905b9))))) (q (q (q (q (w 0x1924318849b071a 0x3862ad823f08be 0x9404981a10375 0x7dc2ce81510a5e) (w 0x38408c82bd047e 0xb7c3d48009014a 0x334437885d10ca 0x29404b80b710be)) (q (w 0x219416f87a90012 0x334437885d10be 0x1d72004c1b7016e 0x42c2288aff077a) (w 0x1a8412c828103aa 0xd5c43784c9085a 0xb7c3d48951045e 0x1084318800909ce))) (q (q (w 0xf6c2c24025835e 0x2bbc51d409389a2 0x10b405e80cb077a 0xb7c0e387a912a2) (w 0xd5c43284c9022e 0x10840048025045e 0x24a012c0490142 0x2dc42f4093826e)) (q (w 0xc40054025804a 0x322c0778d08812f 0x2a052c42d017a 0xa5c68440cd80fe) (w 0x1a8c05280bd1916 0x241ab80250992 0x71c0614009816e 0x2962ce8ac2804b)))) (q (q (q (w 0x136004842f0099 0x44405bc08b0015 0x11ec06b40bd885e 0x77c0cc800b09a6) (w 0x30a06bc69f052e 0x3352070c12f00ba 0xaf2085c4370276 0xb8400e8085033a)) (q (w 0x254447f873f0106 0x2443ec401d88be 0x87408c8123057a 0x21640384a90ee2) (w 0x74041c2150105 0x54451a401d92a2 0xaf44a780210b3a 0xbf400e80850526))) (q (q (w 0x15540c4855700f6 0x34443088f110c6 0x8bc4328357002a 0x2a004c04d0012) (w 0x7609a80dd0162 0x76a026c5a70349 0x52004c0490012 0x21642e886b0abe)) (q (w 0x5cc0b682af0319 0x24048c2410a42 0x2c411780848163 0x3e350800e810b) (w 0x33aa058c22f06ad 0x1d5c2ca410d885a 0x174130818f0352 0x24042816d049e)))))) (q (q (q (q (q (w 0x21452a8a0e810b 0x26a042c22f0012 0x26e098806903ea 0x432042c0850091) (w 0xdc0c6410d8992 0x14841208a870382 0x2f8c2d4403782da 0x1cc208fc1950522)) (q (w 0x47c112869d00be 0x21208fc62300bf 0x74a042c0490462 0x39c04b4155868e) (w 0x25e26486a30c2a 0x75c39f8b1502a9 0x39e12a88ff08be 0x1a8c0d3817b0015))) (q (q (w 0xbc406441558b8a 0x56604284c50852 0x1b820b5cc3f0109 0x2140ac817380ba) (w 0x47e08f822482b3 0x5b41508c4b00b5 0x2141e481590852 0x5665d984b280b7)) (q (w 0x21421482d107a6 0x5ac26c84d30016 0x306a02dc05b05fa 0x5ee0cf83c90852) (w 0x2140bd823100b5 0x5ac26c84d30016 0x8bc0b9885c80b7 0x29ba02dc05b010a)))) (q (q (q (w 0x8c402d417384aa 0x134c005808502f6 0x1fba02dc16b09b2 0x5ee230816b845e) (w 0xc2a0c2c2951155 0x3601f81c7001a 0x20420c4c05b0a69 0x1ebc3ce843b0e2e)) (q (w 0x2edc22e845f095e 0x1b3c329838b0936 0x21aa0c6c63300b6 0x2443674195845e) (w 0x239c0c2838b0936 0x616446863300b6 0x2edc25580910319 0x920c6c6330c8e))) (q (q (w 0x1274494818d04c6 0x126c1178451095e 0x18cc3238bb70716 0x217c0c4888d1056) (w 0x6360508195045e 0x191c1c5817b0935 0x654117885f0c66 0x2840c6888d030a)) (q (w 0x5b415f82a4830b 0x24a4061418d849a 0x286c117800d095e 0x18cc24e86530f62) (w 0x38c0cd41958c8e 0x7e404d80670202 0x20d440387d900b2 0xdfc117806781da))))) (q (q (q (q (w 0x6142578195071a 0xa9204dc88d0312 0x4e416240e3847e 0x8bc080c7d901db) (w 0x1ddc04d84f7071a 0x62432386530f62 0x26204dc88d0c66 0x3360988c39019a)) (q (w 0x1fba04dc09b0141 0x5ec27c419588c2 0x5ee13287b10eee 0xef4119807f09c5) (w 0x1640fc81350132 0x1fbc3ec88070ec2 0x12bc24e87a912a2 0x13a4082802b045e))) (q (q (w 0x2d9c0bd837f071a 0x88c3d489511056 0x12ac13287b10eee 0x22340c2809b0312) (w 0x5aa015c3f1000a 0x1ec43bb802b0d62 0x76c04d818904ca 0xe84005402b8142)) (q (w 0x1fe0fc8c39019a 0x266112820d0049 0x26e07d80d9038d 0x33640381230201) (w 0x2641fa828f0315 0x191c08c80cd10de 0x62413287a7122e 0xac2758451045e)))) (q (q (q (w 0x3406140fb88be 0x46424e84ed001b 0x33407f80668203 0xdfc1c6838b10d6) (w 0x1ddc50d810109de 0x3ec0c482650f62 0x284117888d0056 0x4b416287dc80cf)) (q (w 0x19c015885f0232 0x200c095887080cf 0x286c00640a180b6 0x46431986530f62) (w 0x284276849d0c8e 0x217444680670056 0xb143ec400d845e 0x4640ca84ef071a))) (q (q (w 0x191c32987b10eee 0x284117800d0c66 0x2174446802b00ce 0x298c3fa400d845e) (w 0x360158067001a 0x8bc00680910425 0x17c2d58038801b 0x8a430e816d0726)) (q (w 0xae15e8661044a 0x114433082010579 0x17e22f88e911d6 0xae15e826f0055) (w 0x10fa033c4ab015d 0x2860978099051e 0xa0c49e806708d1 0x1c09282510492))))))) (q (q (q (q (q (q (w 0x1aac0508819095e 0x114c27384510716 0x10741f8800508ba 0x238c415805f0d0a) (w 0x141368898800b 0x17e098807e800b 0x206402c89fb00fd 0x46409681250fca)) (q (w 0xa0c4c9809880cf 0x16ec49e407f84f2 0x30a050c4ab0702 0x2641478a010136) (w 0x1345ab409b825e 0xe343f2863b0b32 0x33e454c81bd127a 0x1c12382510492))) (q (q (w 0x32f404d8819095e 0x1fc0c688cd0142 0x35c475888311ae 0x11740028899083a) (w 0x19c136845108a6 0xc5401c4005800a 0x3084453404d865e 0xfc463e4005800a)) (q (w 0x101c1658b0c80cf 0x26e21288190792 0xf92057cc150509 0x22c057409b8136) (w 0x19c057c3c907ca 0x19c45340cd91d6 0x1b743ff80cd0136 0x1ffc23088a70792)))) (q (q (q (w 0x562002c00508a2 0x19e1f888a718fa 0xf241f8864106e5 0x1144474845f114e) (w 0x2062002c22d000a 0x59c016409b94c2 0x8601082290372 0x2302066c60d1485)) (q (w 0x70a06bc00500e6 0x4400540fb950a 0x463528031059e 0xc62358507114d) (w 0x3ec2cf86bd0449 0x1a94265815b0226 0x46342842d0022 0x61a07fc13d0539))) (q (q (w 0x312c0a481c703f6 0x5b430482170452 0x1c6c46689170e16 0x1f9407a81cf0e32) (w 0x229c31c827501fe 0x1a14216825301d6 0x1304263849d11c6 0x132c40c8283023a)) (q (w 0x2cc3d688a681d7 0x4060e380c881eb 0x3ac21683fd04ea 0x114400880f501d7) (w 0x1446080d70ffe 0x2ebc67b80e281eb 0x7841e48275031a 0x7aa071c42d16a2))))) (q (q (q (q (w 0xf2421684c70982 0x23a423588a7187e 0x230406b87ff01ea 0xea405b40f5800a) (w 0x2df205bc2071116 0xd940a1800f06ee 0x10b405b84c9197e 0x3c01888e8801f)) (q (w 0x35c3ff80f511d6 0x1622880051182 0x3e431845f10dd 0x1e62002c00510d9) (w 0x19342d885e502c6 0x2de15188188063 0xe3435c8bfd01e5 0x128425586eb070e))) (q (q (w 0x195c0e887c313e6 0x35e12e8637139a 0x13614b814b0099 0x23a414b8b5518a1) (w 0x176c14f800a81eb 0x3341ef400b8856 0x18e40598951122e 0x229c3b8876f0536)) (q (w 0x103c63e84f90f76 0x16c4095800507e2 0x10740f488a6819b 0x58c3b784f909ea) (w 0x4ac002864d019a 0x33610288cd0716 0x2f3435c819d0de5 0x18441e082bd042e)))) (q (q (q (w 0xadc1ef86130c0e 0x1b244a889b70572 0x1dbc31c80b307c6 0x13e4453877b0ee2) (w 0x141f8840f18fa 0x94c095888311ae 0x30540f941058716 0x1b741e484c5015e)) (q (w 0x341c20440af914e 0x14cc1de8627182a 0x25442d3815107be 0x13e415a87710c76) (w 0x18e4059841d07c6 0x4ac00282bd015e 0x33447581050716 0x238c4608899119a))) (q (q (w 0x4fc0fa8266815f 0x12e262804b0196 0x6c02581ef114d 0x2bc47486ad057a) (w 0x4ac06688eb020a 0x22641c5886d0ffe 0x8b446688c111c6 0x21b4116809110da)) (q (w 0x12e26c82428037 0x6a057c05d0191 0x6e436822d04da 0x1e7406a85b51865) (w 0x29b438d871f0dce 0x229c13c83590166 0x141c08f881919ee 0x13240498c95021a)))))) (q (q (q (q (q (w 0x235c002803111d6 0x81446682531106 0xe3c43681ed024e 0x226421680ff0fca) (w 0xc63ff801b11c6 0x3360b68c4b0201 0x9d400d842d0062 0x4dc1ea40318036)) (q (w 0x29fc141849d1032 0x195c3dc89171486 0x3ac47486a703ce 0x2cc21688e30d0a) (w 0xa34125832481ab 0x4c16183a30f56 0x10b400585c1022e 0x233406a88eb045a))) (q (q (w 0x2c43681e1114e 0x4c13a815e8027 0x4e3ff801b0062 0x23ac1f28425016d) (w 0x4c36e804d03e6 0xf241eb87ff10da 0x40a00dc3f118fa 0x9e43f2822b026a)) (q (w 0x20645de838d046a 0x2264212864d039a 0x33d443687ff0256 0x23a424e8b510076) (w 0xfc463e8c150036 0x23342628c3f0792 0x7dc03680948037 0xc606582bd027e)))) (q (q (q (w 0x23ac4a38039045a 0x2d44178803b0036 0xfc463e84c5187e 0x6e460886d0026) (w 0x14bc02a82e305a5 0x1040fb81510322 0x166411f8021051e 0x68c00c80d68077)) (q (w 0xec47481570326 0x23ac2128819045a 0x4ac129888311ae 0x2264453841d0166) (w 0xd3402c83b6809b 0x314409981510322 0xa5c34f81f7047e 0x10f435c406d857a))) (q (q (w 0x1bac03280f10d9a 0xe1c1c0838d0032 0x55c0c98bbf02a6 0x67403688e900e2) (w 0x94c44188d7057a 0x229c20e80b30256 0x230400d804d1132 0x143ff801310da)) (q (w 0x2b1200cc86d045a 0x1884314822501f6 0x1a444988c15026e 0x1a9404b88eb0022) (w 0x4600c842d0026 0x10b41e48c1501c5 0xa0c06981788037 0x1346868818809b))))) (q (q (q (q (w 0x3c4079806100c6 0x1f0c3dc86eb122e 0x94c44180051422 0x18dc3f28127085a) (w 0x1363ff88a70166 0x325408680ef19ed 0x13447584c90d46 0x3fc00888e90036)) (q (w 0x10b4466886d0026 0x8b4009818d0032 0x7dc2fa401190da 0x59c01680810b46) (w 0x444107805d054a 0x174c02b80a88033 0x1ed400c85730552 0x2064088823516ba))) (q (q (w 0x10bc00988eb000e 0x663ff82530022 0xff41d28b771109 0x10bc26e8973017a) (w 0x1ed200dc05d041e 0x12c0458a750062 0x83c02e801b054a 0x4421782fd0026)) (q (w 0x8b4460886d0032 0xa345ad401990da 0x10bc11a896116ba 0x18940b4401b9742) (w 0xbac2178cb905fe 0x4c00880190036 0x18945ae81648037 0x6c2a588951722)))) (q (q (q (w 0x4c00c856d05d6 0x2a00cc011085e 0x4400c8013038a 0x4400c8013029a) (w 0x1e8c01e88848017 0x641d7800b1742 0x2e0098011085e 0x364206802312fd)) (q (w 0x2c34008c02507a2 0x2641478289076a 0x2842009c00b025e 0x4c47482550706) (w 0x10a4453863900fe 0x2334471800b000a 0x2c09780c711d6 0x2aa009c86d0d56))) (q (q (w 0x4a00cc125095e 0x21b400c8819045a 0xe2c466800511d6 0x4e44c88c111c6) (w 0xe2c2568079008d 0x2c14981148033 0xf8c15b85968037 0x29b467c82150f1e)) (q (w 0x1bfc3bd87230c72 0x1e742ac8c330b6a 0x8e1c584f90eea 0x47c01584d916a9) (w 0xb6076800a8057 0x23a401182790055 0x233400588d7000a 0xaf40ce88c111c6)))))))) (q (q (q (q (q (q (w 0x2c5410482aa8047 0x642da802304aa 0xb43f28c330dfe 0x1dd431c88ff0f3a) (w 0x13e445387710ede 0x220c002840f0852 0x238c1c588cd0ab2 0x6c40c81251132)) (q (w 0x4e43688c10026 0x19c1e98039187d 0x3040644019914e 0x8b4009801b818e) (w 0x10a401d401390da 0x23d424e80108047 0x28443dc807f122e 0x4bc01188e904aa))) (q (q (w 0x1934436800b000a 0x229c31c88cd11d6 0x51c4c240238852 0x28430687710b7a) (w 0x13cc07282510492 0x1c14181711606 0x18e43268125095e 0x20641168022800f)) (q (w 0x103c21488a7000e 0x226446b8883000a 0x8e46688eb10da 0x3084474844b0135) (w 0x1c04d402b8016 0x1401588a7083a 0x226400588d71106 0x21b446688eb0046)))) (q (q (q (w 0x4bc26e8010800f 0xdaa008c0070016 0x1dc2df82d9095a 0x254416380e70476) (w 0x1dc43b7860d0cb2 0xe3419d89f31426 0x8e12a81250c72 0x30e42e481bf0f69)) (q (w 0x16409c811b00d2 0x6740fb80230fca 0x4440c80f5057a 0x23340058883000a) (w 0x1c43685dd1132 0x8b421488a7081e 0x2984005401190da 0x1c00880188057))) (q (q (w 0x67401187e48033 0x3d406382bd0272 0xac40c8019083a 0x23340058883000a) (w 0x1c43685dd1132 0x4c436822d0022 0x8b413640059182 0x2c039800510da)) (q (w 0x2d1a002caf70122 0x1aa45e940078332 0x4620881d88017 0x13dc3b7822d04f9) (w 0x4e1c584a70256 0x2f843f288350589 0x129c13e876f013e 0x23341c584e7004e))))) (q (q (q (q (w 0x8b444c88b50802 0x238c20088cd0026 0x2264475886d131e 0x139c00288b5004e) (w 0x1f9409a82c48027 0x11bc00cc76f006a 0x9c44c88eb094e 0x1554010402389ce)) (q (w 0x6411481610e8a 0x634466802304f2 0x10940e8881911d2 0x23ac253886d0256) (w 0x1445a80271132 0x9200cc01309ce 0x1f92010c12f14a6 0x1dbc01a802381da))) (q (q (w 0x229c01088190146 0x129c43682db0422 0x22d4013889911d6 0x643ff84e7000a) (w 0x640c688cc8033 0x4e436822d0026 0x41a00cc0510489 0x220c09680258066)) (q (w 0x22d4475886d11ae 0x4c02e82fd000a 0x1f9409a80c28057 0xae009805d0056) (w 0xac40c81250049 0x22d446b888300ba 0xbf4475886d000a 0x44436822d0026)))) (q (q (q (w 0x460098005116a 0x27fc0fb85eb0321 0x188c15e8d1b148a 0xa4c112820d0416) (w 0x4e4a6816702da 0x1bc45382cd0051 0x4c24e8395047a 0x5b402a814f119a)) (q (w 0x253413482bd02c2 0x2264008822d004b 0x21b41298005116a 0x226401b82048053) (w 0x9e40b7402b91c6 0xb66198a6d0b5e 0x277c1e380bb00e9 0x23bc094833d021e))) (q (q (w 0x139c013888305b6 0x22641c588b50952 0xdc46640318d06 0x277401580338062) (w 0xe2c5f0876f0ee6 0x9c44c801111c6 0xa440c812b09ce 0xd600288b510da)) (q (w 0x4ac23280db12b1 0x172c1d98c828073 0x1a7c628814b06c6 0x229c01c88e90dba) (w 0x233454082db0472 0x2264008803505a2 0x12a409584e7004e 0x22d443680291032)))))) (q (q (q (w 0xa6436822d000a 0x139c01688f30dc5 0x1417988e310da 0x8a2016c0110cc2) (w 0x3b43f2802d005e 0x1e7401888cd02da 0x1dcc3ba872313ba 0x4945f0877b0ede)) (q (w 0x1b7424680211032 0x9c436801705e6 0xa43ff84e7116a 0xac44c88e30716) (w 0xca00bc0050022 0x2f843b7877313ba 0x9540128819024a 0x44015801711d2))) (w 0x1445a802710da 0x2264471838b09ce 0xbc86d045a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8322211925),(1,1745097),(2,14429388853),(3,9408979022454189686941),(4,1148544363044741160),(5,20771540433842114880613154476613959702),(6,64987585124560023427915816),(7,1135030257641496640),(8,139646030585909),(9,9408839366879772475432),(10,963886876610854976),(11,1080973869785554997),(12,80274080735352),(13,1035946675981058088),(14,9408758316380131139729),(15,139102516093015),(16,117108659953704),(17,86319716171792),(18,631397479264529096396050497576),(19,123158724812887),(20,900785902681759773),(21,77077876401468269946282024),(27,1148544912935419944),(32,12819202207),(33,13872496542763149090889),(34,936836143399403655),(36,52),(39,127556838809640),(41,8302007676667091755057),(42,9195003944),(44,9731907624),(45,17114521721),(46,13490004008),(47,72845824128356207287140392),(61,138552828133500),(62,72845455265533977341075596),(65,12544222867120810598453),(66,17114497145),(67,74773233385500),(68,15973802024),(70,126458199482487),(71,73753035303651215169265818),(73,1148549861811691679),(78,76775645027646455489609894),(82,596757224455429272533118255236),(87,14497161256),(88,1013427578130604085),(95,10537279624),(102,15503917096),(104,139102583947328),(110,1148538314254704797),(111,4685864854623413854237),(112,110511590187048),(116,995397782834741403),(123,8376949640860924514815124446044242),(126,628943061493599690294137962569),(132,708140088780875086135868735505),(133,123708548292648),(160,9445818460806594298020),(162,309520072249205631669158510624),(168,11611185192),(170,1148550411634614478),(174,20771641897886637287967715372755460104),(175,127008023060520),(182,15503515688),(185,85770296074293),(186,69521536635570077278822537),(187,1035923583015108649),(190,91820295004200),(191,140754602959007),(192,633902378396466153429483135184),(193,15637487656),(195,792724804889280552),(198,16175128616),(199,1044931881714384936),(200,1044931881580167208),(201,309512818362206001125912772628),(218,19608202266204861409618545732804149279),(227,9799016488),(228,32702493085679603648086193128502408789881203933228),(229,127558852419759),(235,114852565035850290759737397),(236,13489864788),(251,132503030833192),(255,126035017979635242799374362),(257,97927603583770076648087556),(263,132506789158952),(265,1035937873579024448),(269,4501397413886855389213),(271,2576145825245727513670406363029512),(272,3579091736499086163988),(288,15638257704),(299,14020088508101261893661),(301,138546787590197),(303,1044945626281066536),(309,140203235991592),(310,14430052392),(313,8892303535410215698472),(314,1843241),(315,14093884498192089227295),(318,1022608292601811323062724517928),(319,123704185913372),(323,2576175540340142186356811485421599),(325,42540468476323464228437028212485521542),(332,117655865049141),(339,262474421489161483201370275844),(343,127002788020264),(344,255041945365640245854876196893),(350,17114169384),(356,1835104),(360,140203907670056),(363,267898183872861566806644866236431474238642938836221975),(368,1711436585126035516),(370,15503769640),(377,139102583947384),(412,15033172021),(415,2393564521407059343750801901477910),(487,2109625643747527731878833028382751),(501,1099010815733375172),(639,1040450275608535175),(666,139646433435701),(748,1144046262788145329),(833,3383639),(855,1751936540138848260),(865,126035128795223068785541180),(878,139104663568468),(888,3547423),(904,15101264029),(924,14020088505352482988085),(938,314474553190408551085539557407),(945,86320790569056),(955,3514721),(1031,88517128732700),(1045,67),(1081,1098997070630109253),(1143,103366958043230825345597513),(1151,3416445),(1170,123709554942088),(1196,2393564522011669832017055712854048),(1218,262470492037476332793191841836),(1223,17046626391),(1233,871547570167862407739535269919),(1237,3514709),(1243,3383655),(1245,1728678),(1258,963883583378350217),(1262,3449161),(1265,127243279833567804797796360),(1293,3514697),(1320,115459392512147),(1334,96718234826099057001496593),(1341,314474552157359355011298205716),(1344,15436013655),(1367,37783396443447944108728380),(1395,314474552120375782775898505247),(1399,102763306749625409194074141),(1503,309514329740854972839673200669),(1532,120960776315090),(1538,9445881521099398504670),(1545,1139534415280120018),(1588,140199679279263),(1604,106389051217824415410806801),(1609,129757942677573),(1640,103366958002694580072947734),(1670,15101264031),(1679,9408974516654398226591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2516024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1a016c05900bd 0x1e1eb86dd091a 0x61c2aa8161079d 0x324c183402f8322) (w 0x544017803f0306 0x7dc30686710b16 0x1a0c4ee82bd07f2 0x1dc43b7877311fe)) (q (w 0x139c013838d1912 0x1c47482550c6e 0x233416d8a8110da 0x2264008801705a2) (w 0x1ffc01088190952 0x8c00288b50052 0x21b411680290ffe 0x2a040da8818800f))) (q (q (w 0x441688025119a 0x5c27380271132 0x412a845f077e 0x1445a8007114e) (w 0x8e436822d10da 0x31a41a883eb02ed 0x294410680f90c36 0x10e4062801901b2)) (q (w 0xeb4022807d000e 0x37400e802d00d6 0x4943f288190526 0x5c0118119025a) (w 0x4427380290ffe 0xc003c00510da 0x5c1798d1e802f 0x139c24e84a91032)))) (q (q (q (w 0x660088005116a 0x80a00ec12b177d 0x1b0c35781d70e4e 0x2b405a80bb11fe) (w 0x268c110800b0ee2 0x117c2088639024a 0x382005c00104aa 0x1ffc0058819045a)) (q (w 0x229c0008411003a 0x220c4718019002e 0xbf400288b510da 0x4c40c400b800e) (w 0x64c24e84a90292 0x104400880b3003a 0x229c000825508be 0x21b400288b5002e))) (q (q (w 0x75a009c00700ba 0xa9c47f86c3068e 0x25643b880b9016a 0x268c19f8221028a) (w 0x38440c81250952 0x233454080130ffe 0x1c00888d705a2 0x10441df86390016)) (q (w 0x229c000825508be 0x21b400288b5002e 0x3432003c86d045a 0x10cc064400b8866) (w 0x229c008c0071182 0x65c0748bf88027 0x2b9c00bc8eb057a 0x14c60980a711d2))))) (q (q (q (q (w 0x4c0e383cd041a 0x22d43ff8253023a 0x21b421988e3000a 0x2304453800b1032) (w 0x229c2198711000e 0x2332009c0071182 0xac12b87390392 0x23ac4db87c1006e)) (q (w 0x196432d87531356 0x86c5778a7b0c16 0x238c44180b308d6 0x95444c8413077e) (w 0x22d4009800110da 0x1c3b14019800a 0x87c0b688cc803b 0x16452887e51376))) (q (q (w 0x104c00e803f038e 0xb9200ec005116a 0x12ec14380fd05aa 0x23ac4c7801d1032) (w 0x104c1df80071182 0x7600288b50002 0x278a011c26b0125 0x29b4466871d05b6)) (q (w 0x4841c7827902da 0x8343f28225044e 0x30c01f81c700b2 0x22d400082550826) (w 0x1c460813b000a 0xac01188191132 0x21b400c87ff003a 0x230400288990026)))) (q (q (q (w 0x2ba009c8e3000e 0x1c4608013086e 0x4240ff89848027 0x11b40ee81e50de2) (w 0x2b9c3e887c908b6 0xa0c13b87550cae 0x5c12a86370242 0x23a4067813b0ffe)) (q (w 0x1f9460980a7018e 0x71c02c83cd041a 0x10cc00588190022 0x1445a88d71106) (w 0x2e43680071182 0x195c143821b010d 0x41df886d000e 0x2a0400588a70826))) (q (q (w 0x4c0c688cd05b6 0x4644c8005116a 0x5fc40c82b104fd 0x233400888eb0d46) (w 0x4c00388c1031a 0x226400588a710da 0x102008c005116a 0x18940c18225011e)) (q (w 0x1ffc06c80a70c36 0xa1c10d8819101e 0xefc43680070cae 0x2c45384130002) (w 0x233416d8a81041a 0x4c00881c7031a 0x644c8005116a 0x7dc0be81410149)))))) (q (q (q (q (q (w 0x1a8c15e8183044e 0x154106800111d6 0x23040058011038e 0x762000c013000e) (w 0x1445a88eb01be 0x249440c810b0ffe 0x230402e843710da 0xa2a005c001000e)) (q (w 0x1a8c15e804f03ee 0x83c002818d0016 0x10dc00983af04e6 0x9d400388c10002) (w 0x21aa000c0071182 0x8bc00040058abe 0x21c402d8860800f 0xc141a382e08017))) (q (q (w 0x3012008c38708c6 0xa6400040138302 0x6621680cc802f 0x4e1ce84cd0025) (w 0x5a00ec00710c9 0x66164801d0032 0xddc4ea81cb031d 0x5b404482e5013a)) (q (w 0x1a14011c5210482 0xc00c818d07e2 0x1a8c0098154804b 0x8e01b80228027) (w 0x8c120801310e1 0xc1648025000e 0x97a009c01907e2 0xddc0c680230bb2)))) (q (q (q (w 0x904172816d0112 0x4c0008023810a 0x4e00e801907e2 0x10a427f82af0191) (w 0x1c01b88708033 0x4005800307e2 0x634002400b800e 0xc003800110ba)) (q (w 0x18cc13e87a70ca6 0x129c00084190c8e 0x1629b80130016 0x1c002801910c1) (w 0x2e0af800c800b 0x6603d822f01a1 0x1ee43a980830ce5 0x40028022804b))) (q (q (w 0x14dc00980050016 0x5743ec40058002 0x2e000803f00b2 0x12a464480bf0fb1) (w 0x420d8021100e 0x334430582d68027 0x44557867311de 0x4c3f7817308ca)) (q (w 0xb6c433882b0016 0x23fc20d800510ca 0x1e9c4db86830f52 0x10c3d887771436) (w 0x21ca005c0010c66 0xfc0e38309079a 0xb2421986410192 0x10c3d88a1b0016))))) (q (q (q (w 0x84c42e82db0836 0x14046863310ca 0x7c12d80070002 0xe00b80030002) (w 0x1e1df80f70049 0x1400180090a69 0x3c00340098002 0x19ac319885f002a)) (q (w 0x420c84e70cae 0x1400e822f094e 0x1e00480030002 0x400380b10591) (w 0xc00080190006 0x1e1368003802e 0x1400684290035 0x71a004c0030002))) (q (w 0x324001800502ea 0x10b400380090672 0x1c00480030672 0x2480010462) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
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
  intro h28 h64 h74 h75 h76 h81 h91 h96 h114 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2516024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3959,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u57 Z1245 57),Z2195,(R u57 Z2917 57)⟩,⟨⟨(R Z349 u69 69),Z4096,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1562,Z2368,Z3209⟩,⟨Z730,Z1824,Z2468,Z3524⟩,⟨Z1022,Z2016,(R u37 (R u21 Z2720 21) 37),Z3774⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3983,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1340 u74 74) u92 92),Z2237,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z420 1),Z4115,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1630 u64 64),Z2385,Z3293⟩,⟨Z785,Z1868,(R u121 (R u114 Z2516 114) 121),Z3618⟩,⟨(R u21 Z1080 21),Z2047,Z2794,Z3833⟩⟩,⟨⟨⟨Z148,Z4037,Z148,Z148⟩,(R u85 Z1487 85),(R u101 Z2304 101),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u76 Z609 76),(R Z4138 u124 124),(R u76 Z609 76),(R u76 Z609 76)⟩,(R u114 Z1750 114),Z2409,Z3328⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1907 37),Z2618,Z3661⟩,⟨(R u21 Z1140 21),(R u57 Z2070 57),Z2829,Z3878⟩⟩,⟨⟨⟨Z261,(R Z4069 u96 96),Z261,Z261⟩,Z1521,Z2342,(R u121 Z3132 121)⟩,⟨⟨Z654,Z4161,Z654,Z654⟩,Z1785,Z2430,Z3446⟩,⟨Z936,(R u37 Z1969 37),Z2665,Z3719⟩,⟨Z1192,Z2141,(R Z2880 u64 64),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3968,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1271 121),(R (R Z2220 u75 75) u123 123),(R u57 Z2922 57)⟩,⟨⟨Z379,Z4100,Z379,Z379⟩,(R u91 Z1591 91),Z2372,(R Z3233 u64 64)⟩,⟨Z748,Z1842,Z2475,Z3563⟩,⟨(R Z1037 u92 92),Z2025,(R u101 (R u85 Z2746 85) 101),Z3793⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4019 u96 96),(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R u76 Z2253 76),(R u121 Z2944 121)⟩,⟨⟨Z465,Z4122,Z465,Z465⟩,(R u37 (R u1 Z1677 1) 37),Z2389,(R (R Z3313 u96 96) u124 124)⟩,⟨Z792,(R u101 Z1889 101),(R u114 Z2587 114),Z3633⟩,⟨(R u85 Z1103 85),Z2051,(R u114 Z2798 114),Z3859⟩⟩,⟨⟨⟨Z174,Z4041,Z174,Z174⟩,Z1501,(R u101 Z2313 101),(R u57 Z3001 57)⟩,⟨⟨(R (R u76 (R (R Z615 u74 74) u75 75) 76) u92 92),Z4149,(R (R u76 (R (R Z615 u74 74) u75 75) 76) u92 92),(R (R u76 (R (R Z615 u74 74) u75 75) 76) u92 92)⟩,(R u114 Z1754 114),Z2414,Z3339⟩,⟨Z883,(R u37 Z1914 37),Z2639,Z3668⟩,⟨(R u85 Z1157 85),(R u121 Z2093 121),Z2839,Z3882⟩⟩,⟨⟨⟨Z287,(R Z4074 u96 96),Z287,Z287⟩,Z1543,Z2347,(R u121 Z3144 121)⟩,⟨⟨(R Z668 u69 69),(R Z4165 u124 124),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1798,Z2437,Z3454⟩,⟨Z969,(R u37 Z1974 37),(R u114 Z2676 114),Z3742⟩,⟨Z1200,(R Z2166 u74 74),Z2888,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3974,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1288,Z2224,(R u57 Z2926 57)⟩,⟨⟨Z400,Z4107,Z400,Z400⟩,(R u91 Z1597 91),Z2376,Z3246⟩,⟨(R Z772 u75 75),Z1848,Z2482,Z3570⟩,⟨(R Z1041 u92 92),Z2031,Z2769,Z3820⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4028,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u28 Z1409 28),Z2260,(R u57 Z2949 57)⟩,⟨⟨Z477,Z4127,Z477,Z477⟩,(R u101 (R u65 Z1703 65) 101),Z2394,Z3318⟩,⟨Z805,(R u101 Z1894 101),(R u114 Z2591 114),Z3642⟩,⟨(R u85 Z1108 85),Z2055,Z2811,Z3863⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4046,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1511,Z2329,(R u57 Z3013 57)⟩,⟨⟨Z619,Z4153,Z619,Z619⟩,(R u114 Z1758 114),Z2418,Z3410⟩,⟨(R u114 Z922 114),(R u101 Z1936 101),(R Z2645 u123 123),Z3690⟩,⟨(R u85 Z1168 85),(R u121 Z2106 121),Z2849,Z3886⟩⟩,⟨⟨⟨Z293,(R Z4078 u96 96),Z293,Z293⟩,(R Z1547 u96 96),Z2356,(R Z3180 u64 64)⟩,⟨Z694,Z1808,Z2457,Z3467⟩,⟨(R u91 Z979 91),(R u101 Z1987 101),Z2683,Z3759⟩,⟨Z1215,Z2170,Z2906,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3978 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1335 u74 74) u92 92),Z2229,(R u121 Z2932 121)⟩,⟨⟨Z404,(R Z4111 u124 124),Z404,Z404⟩,Z1609,Z2380,(R Z3260 u123 123)⟩,⟨Z777,Z1857,Z2486,Z3614⟩,⟨(R u85 Z1066 85),Z2043,(R u114 Z2790 114),Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1470,(R Z2270 u124 124),(R u57 Z2956 57)⟩,⟨⟨Z525,Z4132,Z525,Z525⟩,Z1727,Z2400,Z3323⟩,⟨(R u76 Z814 76),(R u101 Z1901 101),Z2600,Z3654⟩,⟨(R u85 Z1112 85),Z2060,Z2815,Z3873⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4065 u96 96),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1516,Z2336,(R u57 Z3111 57)⟩,⟨⟨Z645,(R Z4157 u124 124),Z645,Z645⟩,Z1771,Z2425,Z3425⟩,⟨(R u114 Z927 114),Z1958,Z2653,Z3713⟩,⟨Z1182,Z2135,Z2856,(R Z3903 u96 96)⟩⟩,⟨⟨⟨Z309,Z4086,Z309,Z309⟩,Z1553,Z2362,Z3205⟩,⟨(R Z719 u74 74),Z1815,(R Z2461 u64 64),Z3501⟩,⟨Z989,(R u101 Z1997 101),Z2692,Z3763⟩,⟨Z1227,Z2191,Z2910,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3960,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1256 u27 27),Z2201,(R u57 Z2919 57)⟩,⟨⟨(R Z352 u69 69),(R Z4097 u124 124),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1563,Z2369,Z3210⟩,⟨Z736,Z1830,Z2470,Z3525⟩,⟨Z1025,Z2017,(R u101 (R u85 Z2736 85) 101),Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3987 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2240,(R u121 Z2941 121)⟩,⟨⟨Z429,Z4118,Z429,Z429⟩,Z1659,Z2386,Z3298⟩,⟨Z786,Z1869,(R u114 Z2574 114),Z3619⟩,⟨(R u21 Z1082 21),Z2048,Z2795,Z3835⟩⟩,⟨⟨⟨Z154,Z4038,Z154,Z154⟩,(R u85 Z1488 85),(R u101 Z2307 101),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R (R u76 (R (R Z612 u74 74) u75 75) 76) u92 92),Z4139,(R (R u76 (R (R Z612 u74 74) u75 75) 76) u92 92),(R (R u76 (R (R Z612 u74 74) u75 75) 76) u92 92)⟩,Z1751,Z2411,Z3331⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1908 37),Z2619,Z3663⟩,⟨(R u21 Z1142 21),(R u57 Z2074 57),Z2830,Z3879⟩⟩,⟨⟨⟨Z262,(R Z4070 u96 96),Z262,Z262⟩,Z1532,Z2343,(R u121 Z3137 121)⟩,⟨⟨Z656,(R Z4162 u124 124),Z656,Z656⟩,Z1788,Z2432,Z3447⟩,⟨Z955,(R u37 Z1970 37),Z2667,Z3721⟩,⟨Z1193,Z2143,(R Z2881 u64 64),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3969,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2221 u75 75) u123 123),(R u57 Z2923 57)⟩,⟨⟨Z383,Z4102,Z383,Z383⟩,(R u91 Z1592 91),Z2373,(R Z3234 u64 64)⟩,⟨Z760,Z1843,Z2476,Z3564⟩,⟨Z1038,Z2028,Z2753,Z3810⟩⟩,⟨⟨⟨Z88,Z4020,Z88,Z88⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2254,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z466,Z4123,Z466,Z466⟩,(R u37 (R u1 Z1678 1) 37),Z2390,(R (R Z3315 u96 96) u124 124)⟩,⟨Z793,(R u101 Z1890 101),(R u114 Z2588 114),Z3635⟩,⟨(R u85 Z1104 85),Z2052,Z2799,Z3860⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4043,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1504,(R u101 Z2317 101),(R u57 Z3002 57)⟩,⟨⟨(R (R u76 (R Z616 u75 75) 76) u92 92),Z4150,(R (R u76 (R Z616 u75 75) 76) u92 92),(R (R u76 (R Z616 u75 75) 76) u92 92)⟩,(R u114 Z1755 114),Z2415,Z3341⟩,⟨(R Z906 u50 50),(R u101 Z1932 101),(R Z2641 u123 123),Z3670⟩,⟨(R u85 Z1159 85),(R u121 Z2096 121),Z2840,Z3883⟩⟩,⟨⟨⟨Z288,(R Z4075 u96 96),Z288,Z288⟩,Z1544,Z2348,Z3158⟩,⟨⟨(R Z669 u69 69),(R Z4166 u124 124),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1799,Z2439,Z3458⟩,⟨(R u91 Z970 91),Z1983,(R u114 Z2677 114),Z3752⟩,⟨Z1201,(R Z2167 u74 74),Z2890,Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3975,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1294,Z2225,(R u57 Z2928 57)⟩,⟨⟨Z401,Z4108,Z401,Z401⟩,(R u91 Z1598 91),Z2377,Z3247⟩,⟨(R Z773 u75 75),Z1849,Z2483,Z3591⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2034,(R Z2774 u50 50),Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4029,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u28 Z1412 28),(R u76 Z2262 76),(R u57 Z2950 57)⟩,⟨⟨Z478,Z4128,Z478,Z478⟩,(R u101 (R u65 Z1704 65) 101),Z2395,Z3319⟩,⟨Z807,(R u101 Z1895 101),(R u114 Z2592 114),Z3645⟩,⟨(R u85 Z1109 85),Z2056,Z2812,Z3864⟩⟩,⟨⟨⟨Z179,(R Z4047 u124 124),Z179,Z179⟩,Z1512,Z2330,(R Z3073 u64 64)⟩,⟨⟨Z621,Z4154,Z621,Z621⟩,Z1760,Z2420,Z3412⟩,⟨Z923,(R u101 Z1937 101),(R Z2646 u123 123),Z3707⟩,⟨(R u85 Z1169 85),(R u121 Z2109 121),Z2850,Z3896⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4080,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1549 u96 96),Z2358,(R Z3181 u64 64)⟩,⟨Z697,Z1811,(R Z2458 u64 64),Z3488⟩,⟨(R u91 Z980 91),(R u101 Z1988 101),(R u114 Z2685 114),Z3760⟩,⟨Z1218,Z2181,Z2907,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3979,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1336 u92 92),Z2231,(R u121 Z2933 121)⟩,⟨⟨Z405,Z4112,Z405,Z405⟩,(R u28 Z1611 28),Z2381,(R Z3262 u123 123)⟩,⟨Z779,Z1865,Z2487,Z3615⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2044,(R u114 Z2791 114),Z3828⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4033,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1475 85),(R u37 Z2278 37),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z530,Z4134,Z530,Z530⟩,(R Z1735 u50 50),Z2401,Z3325⟩,⟨(R u76 Z816 76),(R u101 (R Z1904 u69 69) 101),Z2606,Z3656⟩,⟨Z1128,Z2061,Z2823,Z3874⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4066 u96 96),(R u76 Z185 76),(R u76 Z185 76)⟩,Z1518,Z2339,(R u57 Z3112 57)⟩,⟨⟨Z647,Z4158,Z647,Z647⟩,Z1773,Z2426,Z3427⟩,⟨(R u114 Z928 114),(R u37 Z1959 37),Z2655,Z3715⟩,⟨Z1187,Z2138,Z2858,Z3906⟩⟩,⟨⟨⟨Z331,Z4090,Z331,Z331⟩,Z1556,Z2365,Z3206⟩,⟨(R Z720 u74 74),Z1817,Z2462,Z3505⟩,⟨Z1016,(R u101 Z1998 101),(R u37 (R u21 Z2710 21) 37),Z3764⟩,⟨(R Z1232 u96 96),Z2192,Z2911,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3964,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u121 (R u91 Z1265 91) 121),(R Z2217 u123 123),(R u57 Z2920 57)⟩,⟨⟨Z353,(R Z4098 u124 124),Z353,Z353⟩,Z1569,Z2370,Z3211⟩,⟨Z737,Z1839,Z2472,Z3534⟩,⟨Z1027,Z2019,(R u101 (R u85 Z2742 85) 101),Z3787⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4011 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2250,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z450 65),Z4119,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u37 (R u1 Z1666 1) 37),Z2387,Z3304⟩,⟨Z787,Z1870,(R u114 Z2583 114),Z3620⟩,⟨(R u21 Z1085 21),Z2049,(R u114 Z2796 114),Z3854⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4039,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1496,(R u101 Z2310 101),(R u121 Z2982 121)⟩,⟨⟨(R u76 (R (R Z613 u74 74) u75 75) 76),Z4140,(R u76 (R (R Z613 u74 74) u75 75) 76),(R u76 (R (R Z613 u74 74) u75 75) 76)⟩,(R u114 Z1752 114),Z2412,Z3333⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1910 37),Z2620,Z3665⟩,⟨(R u21 Z1144 21),(R u57 Z2076 57),Z2837,Z3880⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4072 u96 96),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1533,Z2345,(R u121 Z3138 121)⟩,⟨⟨Z657,Z4163,Z657,Z657⟩,Z1796,Z2434,Z3449⟩,⟨(R Z957 u27 27),(R u37 Z1971 37),(R Z2670 u50 50),Z3722⟩,⟨Z1196,Z2164,(R Z2884 u64 64),(R Z3915 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3971,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 (R u91 Z1277 91) 121),(R (R Z2222 u75 75) u123 123),(R u57 Z2924 57)⟩,⟨⟨Z386,Z4103,Z386,Z386⟩,Z1595,Z2374,(R Z3235 u64 64)⟩,⟨Z770,Z1844,Z2480,Z3566⟩,⟨(R Z1039 u92 92),Z2029,Z2767,Z3816⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4021,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u28 Z1405 28),(R u76 Z2256 76),Z2946⟩,⟨⟨Z469,Z4124,Z469,Z469⟩,(R u101 (R u65 Z1692 65) 101),Z2391,(R (R Z3316 u96 96) u124 124)⟩,⟨Z797,(R u101 Z1891 101),(R u114 Z2589 114),Z3639⟩,⟨(R u85 Z1106 85),Z2053,Z2803,Z3861⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4044,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1507,(R u101 Z2320 101),(R u57 Z3010 57)⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),(R Z4151 u124 124),(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,Z1756,Z2416,Z3372⟩,⟨Z920,(R u101 Z1933 101),(R Z2642 u123 123),Z3680⟩,⟨(R u85 Z1166 85),(R u121 Z2100 121),Z2841,Z3884⟩⟩,⟨⟨⟨Z289,(R (R Z4076 u96 96) u124 124),Z289,Z289⟩,Z1545,Z2349,Z3167⟩,⟨⟨Z671,Z4167,Z671,Z671⟩,Z1800,Z2444,Z3460⟩,⟨(R u91 Z971 91),(R u101 Z1985 101),Z2679,Z3756⟩,⟨Z1202,(R Z2168 u74 74),Z2893,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3976,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u28 Z1300 28),Z2226,(R u57 Z2929 57)⟩,⟨⟨Z402,Z4109,Z402,Z402⟩,Z1599,Z2378,(R Z3258 u123 123)⟩,⟨(R Z775 u75 75),Z1851,Z2484,Z3598⟩,⟨(R u85 Z1060 85),Z2035,(R Z2776 u50 50),Z3824⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4030,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1452 21),(R u76 Z2264 76),(R u57 Z2952 57)⟩,⟨⟨Z479,(R Z4130 u124 124),Z479,Z479⟩,Z1712,Z2398,Z3321⟩,⟨(R u76 Z808 76),(R u101 Z1896 101),(R u114 Z2593 114),Z3652⟩,⟨(R u85 Z1110 85),Z2058,Z2813,Z3866⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4048,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1513,Z2332,Z3105⟩,⟨⟨Z622,Z4155,Z622,Z622⟩,Z1765,Z2421,Z3420⟩,⟨(R u114 Z924 114),(R u101 Z1938 101),Z2647,Z3708⟩,⟨(R u85 Z1170 85),Z2112,Z2851,Z3897⟩⟩,⟨⟨⟨Z305,Z4082,Z305,Z305⟩,(R Z1550 u96 96),Z2359,(R Z3182 u64 64)⟩,⟨Z707,Z1813,(R Z2459 u64 64),Z3491⟩,⟨(R u91 Z982 91),(R u101 Z1995 101),(R u114 Z2686 114),Z3761⟩,⟨Z1220,Z2188,Z2908,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3980,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1337 u74 74) u92 92),Z2234,(R u121 Z2934 121)⟩,⟨⟨Z406,Z4113,Z406,Z406⟩,(R u28 Z1612 28),Z2382,(R Z3263 u123 123)⟩,⟨Z780,Z1866,Z2488,Z3616⟩,⟨Z1076,Z2045,(R u114 Z2792 114),Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4035 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1478 85),(R u37 Z2291 37),(R u121 Z2978 121)⟩,⟨⟨(R (R Z533 u12 12) u27 27),Z4135,(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,(R Z1737 u50 50),Z2402,Z3326⟩,⟨(R u76 Z821 76),Z1905,Z2615,Z3658⟩,⟨Z1129,Z2064,Z2824,Z3875⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z4067 u96 96),(R u76 Z187 76),(R u76 Z187 76)⟩,Z1519,Z2340,(R u57 Z3117 57)⟩,⟨⟨Z648,Z4159,Z648,Z648⟩,Z1774,Z2427,Z3428⟩,⟨(R u114 Z929 114),(R u37 Z1960 37),Z2656,Z3716⟩,⟨Z1190,Z2139,Z2859,Z3907⟩⟩,⟨⟨⟨Z334,Z4093,Z334,Z334⟩,Z1557,Z2366,Z3207⟩,⟨(R Z723 u74 74),Z1818,Z2466,Z3517⟩,⟨Z1018,(R u101 Z2000 101),(R u37 (R u21 Z2716 21) 37),Z3769⟩,⟨Z1235,Z2193,(R u57 Z2915 57),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3966 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u121 Z1268 121),(R (R Z2219 u75 75) u123 123),(R u57 Z2921 57)⟩,⟨⟨Z363,Z4099,Z363,Z363⟩,Z1573,Z2371,(R Z3232 u64 64)⟩,⟨Z747,Z1840,Z2473,Z3560⟩,⟨(R Z1036 u92 92),Z2022,(R u101 (R u85 Z2745 85) 101),Z3789⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4017,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2251,(R u121 Z2943 121)⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4121 u124 124),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,(R u37 (R u1 Z1672 1) 37),Z2388,(R (R Z3312 u96 96) u124 124)⟩,⟨Z791,(R u37 (R Z1888 u5 5) 37),(R u114 Z2586 114),Z3632⟩,⟨Z1102,Z2050,(R u114 Z2797 114),Z3858⟩⟩,⟨⟨⟨Z173,Z4040,Z173,Z173⟩,Z1500,(R u101 Z2311 101),(R u57 Z3000 57)⟩,⟨⟨(R (R u76 (R (R Z614 u74 74) u75 75) 76) u92 92),Z4148,(R (R u76 (R (R Z614 u74 74) u75 75) 76) u92 92),(R (R u76 (R (R Z614 u74 74) u75 75) 76) u92 92)⟩,Z1753,Z2413,Z3337⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1911 37),Z2630,Z3666⟩,⟨(R u85 Z1156 85),(R u57 Z2080 57),Z2838,Z3881⟩⟩,⟨⟨⟨Z284,(R Z4073 u96 96),Z284,Z284⟩,Z1536,Z2346,(R u121 Z3143 121)⟩,⟨⟨(R Z665 u69 69),Z4164,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1797,Z2435,Z3452⟩,⟨(R u91 Z967 91),(R u37 Z1972 37),(R u114 Z2674 114),Z3733⟩,⟨Z1197,(R Z2165 u74 74),(R Z2885 u64 64),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3972,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1280 121),Z2223,(R u57 Z2925 57)⟩,⟨⟨Z397,Z4105,Z397,Z397⟩,(R u91 Z1596 91),Z2375,(R Z3236 u64 64)⟩,⟨(R Z771 u75 75),Z1845,Z2481,Z3569⟩,⟨(R Z1040 u92 92),Z2030,Z2768,Z3817⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4025,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u28 Z1407 28),(R u76 Z2258 76),(R u57 Z2947 57)⟩,⟨⟨Z476,Z4126,Z476,Z476⟩,(R u101 (R u65 Z1698 65) 101),Z2392,Z3317⟩,⟨(R u76 Z804 76),(R u101 Z1892 101),(R u114 Z2590 114),Z3641⟩,⟨(R u85 Z1107 85),Z2054,Z2806,Z3862⟩⟩,⟨⟨⟨Z177,Z4045,Z177,Z177⟩,Z1510,Z2325,(R u57 Z3011 57)⟩,⟨⟨Z618,Z4152,Z618,Z618⟩,(R u114 Z1757 114),Z2417,Z3395⟩,⟨Z921,(R u101 Z1934 101),(R Z2644 u123 123),Z3689⟩,⟨(R u85 Z1167 85),(R u121 Z2102 121),Z2842,Z3885⟩⟩,⟨⟨⟨Z292,(R Z4077 u96 96),Z292,Z292⟩,Z1546,Z2354,(R Z3179 u64 64)⟩,⟨Z678,Z1801,(R Z2456 u64 64),Z3463⟩,⟨Z972,(R u101 Z1986 101),Z2680,Z3758⟩,⟨Z1214,(R Z2169 u74 74),Z2905,(R Z3946 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3977,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1313,Z2228,(R u121 Z2931 121)⟩,⟨⟨Z403,Z4110,Z403,Z403⟩,(R Z1603 u96 96),Z2379,(R Z3259 u123 123)⟩,⟨(R Z776 u75 75),Z1855,Z2485,Z3613⟩,⟨(R u85 Z1062 85),Z2042,(R Z2778 u50 50),Z3825⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4031 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1458 21),(R u76 Z2267 76),(R u57 Z2953 57)⟩,⟨⟨(R Z480 u12 12),Z4131,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1723,Z2399,Z3322⟩,⟨(R u76 Z810 76),(R u101 Z1898 101),Z2594,Z3653⟩,⟨(R u85 Z1111 85),Z2059,Z2814,Z3868⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4049,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1515,Z2335,(R u57 Z3106 57)⟩,⟨⟨(R Z643 u5 5),(R Z4156 u124 124),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1770,Z2424,Z3424⟩,⟨(R u114 Z925 114),Z1957,Z2652,Z3710⟩,⟨(R u85 Z1171 85),Z2117,Z2855,Z3901⟩⟩,⟨⟨⟨Z308,Z4084,Z308,Z308⟩,(R Z1552 u96 96),Z2361,(R Z3184 u64 64)⟩,⟨(R Z718 u74 74),Z1814,(R Z2460 u64 64),Z3500⟩,⟨(R Z985 u81 81),(R u101 Z1996 101),(R u114 Z2689 114),Z3762⟩,⟨Z1221,Z2189,Z2909,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3981,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1338 u74 74) u92 92),Z2235,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z408 1),Z4114,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1620,Z2383,Z3292⟩,⟨Z781,Z1867,(R Z2511 u50 50),Z3617⟩,⟨(R u21 Z1078 21),Z2046,Z2793,Z3830⟩⟩,⟨⟨⟨Z141,Z4036,Z141,Z141⟩,(R u85 Z1481 85),Z2299,(R u121 Z2979 121)⟩,⟨⟨(R (R Z536 u12 12) u27 27),Z4136,(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,Z1749,Z2406,Z3327⟩,⟨(R Z827 u96 96),(R u37 Z1906 37),Z2616,Z3660⟩,⟨(R u21 Z1133 21),(R u57 Z2067 57),Z2825,Z3876⟩⟩,⟨⟨⟨Z258,(R Z4068 u96 96),Z258,Z258⟩,Z1520,Z2341,(R u57 Z3118 57)⟩,⟨⟨Z651,Z4160,Z651,Z651⟩,Z1782,Z2428,Z3430⟩,⟨(R Z930 u81 81),(R u37 Z1961 37),Z2664,Z3718⟩,⟨Z1191,Z2140,Z2869,Z3911⟩⟩,⟨⟨⟨Z335,Z4094,Z335,Z335⟩,Z1561,Z2367,Z3208⟩,⟨Z724,Z1819,Z2467,Z3521⟩,⟨Z1021,Z2011,(R u37 (R u21 Z2719 21) 37),Z3773⟩,⟨(R u57 Z1242 57),Z2194,(R u57 Z2916 57),(R Z3958 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
