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
private def s2611284 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126454441230366) (lf 155653) (lf 155653)) (lf 797232803100295312) (lf 122060220809414) (lf 958563)) (node (node (lf 918828892453707908) (lf 1597547) (lf 918828892453707908) (lf 918828892453707908)) (lf 17114325167) (lf 139103053717661) (lf 139104127525053)) (node (lf 10478164998020239958028) (lf 99135754527527676485877768) (lf 123709890896033) (lf 3375413)) (node (lf 1035923583082487942) (lf 62128917192777) (lf 1007723) (lf 3457393))) (node (node (node (lf 13221568645) (lf 116559507521576) (lf 13221568645) (lf 13221568645)) (lf 12752142502) (lf 15101272279) (lf 2007219)) (node (node (lf 7674638256168252850316) (lf 13422755912) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1728707) (lf 53332689936415) (lf 141304358756543)) (node (lf 999903581619609742) (lf 1695949) (lf 15637979301) (lf 3227975)) (node (lf 10994736881380318609442) (lf 132505178579089) (lf 16980484301) (lf 3416479))) (node (node (node (lf 13355835527) (lf 123157382692916) (lf 13355835527) (lf 13355835527)) (lf 16845889723) (lf 14967070875) (lf 16980549845)) (node (node (lf 1286277) (lf 14362280022) (lf 1286277) (lf 1286277)) (lf 1630279) (lf 123710025097375) (lf 3195139)) (node (lf 10805829777) (lf 14832738501) (lf 108203214782563297027211302) (lf 3424597)) (node (lf 12684992653) (lf 5839151123) (lf 140203907735783) (lf 9664225296))) (node (node (node (lf 11342520453) (lf 1925184) (lf 11342520453) (lf 11342520453)) (lf 103915996946589) (lf 68725718556701) (lf 8523833435)) (node (node (lf 14563942537) (lf 1925240) (lf 14563942537) (lf 14563942537)) (lf 127008023109831) (lf 53332690051105) (lf 3277079)) (node (lf 11342749829) (lf 14966989007) (lf 62129453998121) (lf 3490145)) (node (lf 1450033) (lf 14832804051) (lf 13577312605488510992464) (lf 123155772080156)))) (node (node (node (node (lf 9518817198302440767492) (lf 138549069316126) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3557187603) (lf 66526426882133) (lf 974931)) (node (node (lf 113810124972175) (lf 983107) (lf 113810124972175) (lf 113810124972175)) (lf 35738356260897) (lf 9298167940976811344028) (lf 9445872513899808129212)) (node (lf 12684894365) (lf 119311039013063) (lf 141302345375905) (lf 3522869)) (node (lf 92919941079177) (lf 101553901283135817486237712) (lf 1941613) (lf 3252619))) (node (node (node (lf 1613957) (lf 11275165736) (lf 1613957) (lf 1613957)) (lf 12752142502) (lf 14564368585) (lf 1859795)) (node (node (lf 3422740499) (lf 123159530176596) (lf 3422740499) (lf 3422740499)) (lf 46734143692805) (lf 69825364451359) (lf 1153061709118423230)) (node (lf 35736342749213) (lf 1794255) (lf 1099008067021586596) (lf 3490121)) (node (lf 128655344124076) (lf 132506252353681) (lf 9298240007368015970476) (lf 3359103))) (node (node (node (lf 40133315338245) (lf 131953475846196) (lf 40133315338245) (lf 40133315338245)) (lf 68723839311931) (lf 53332555817045) (lf 16443416757)) (node (node (lf 1745029) (lf 15772418144) (lf 1745029) (lf 1745029)) (lf 47833655336967) (lf 140202699612319) (lf 3326211)) (node (lf 15100813457) (lf 8707854109071898083468) (lf 1071984270166999206) (lf 3408215)) (node (lf 7449485359) (lf 14698602707) (lf 140203907735727) (lf 117657408552976))) (node (node (node (lf 13490069641) (lf 17046683712) (lf 13490069641) (lf 13490069641)) (lf 851282596235411612) (lf 139103322218715) (lf 16980598971)) (node (node (lf 32437673631771) (lf 16107110512) (lf 32437673631771) (lf 32437673631771)) (lf 8486466157489772093634) (lf 12986944728738600517664) (lf 3522845)) (node (lf 810742502202318980) (lf 16040714439) (lf 15638257865) (lf 3359079)) (node (lf 62126769446957) (lf 52232641372183) (lf 141303419363565) (lf 10469965852)))) (node (node (node (node (lf 1597575) (lf 524323) (lf 1597575) (lf 1597575)) (lf 12148170899) (lf 53332287332425) (lf 1007667)) (node (node (lf 927837191354318991) (lf 17046683715) (lf 927837191354318991) (lf 927837191354318991)) (lf 11806208975238779502624) (lf 1826911) (lf 69827243663455)) (node (lf 34636831121431) (lf 8560262142083443769540) (lf 9445746397716005126304) (lf 3440961)) (node (lf 128104984289445) (lf 132506252353743) (lf 13429734148749316948012) (lf 3449251))) (node (node (node (lf 2617319431) (lf 138549740404776) (lf 2617319431) (lf 2617319431)) (lf 8120705065) (lf 6376104027) (lf 2007157)) (node (node (lf 1728659) (lf 14228062292) (lf 1728659) (lf 1728659)) (lf 13758963909) (lf 105785658228184424664121374) (lf 141304359002337)) (node (lf 53330676293663) (lf 6241787981) (lf 1099008067021340836) (lf 3244363)) (node (lf 7315365933) (lf 8855446076609906966672) (lf 62129856897071) (lf 3473791))) (node (node (node (lf 92918464454791) (lf 548928) (lf 92918464454791) (lf 92918464454791)) (lf 68723839311925) (lf 53332555767885) (lf 8523800679)) (node (node (lf 14295670917) (lf 139653010145376) (lf 14295670917) (lf 14295670917)) (lf 98531217785703672605851654) (lf 140202699514015) (lf 3514795)) (node (lf 417827) (lf 7449747535) (lf 1908841) (lf 3178845)) (node (lf 12819243183) (lf 1744981) (lf 131407143362735) (lf 92369446043676))) (node (node (node (lf 24740957921293) (lf 14228676692) (lf 24740957921293) (lf 24740957921293)) (lf 69823350956091) (lf 139103053766813) (lf 2072701)) (node (node (lf 120407194837147) (lf 17046683768) (lf 120407194837147) (lf 120407194837147)) (lf 8486466157489704943750) (lf 123710025212065) (lf 3211559)) (node (lf 96218610196615) (lf 16040714383) (lf 128108608430249) (lf 3178861)) (node (lf 62126769446929) (lf 103367511432038939215151126) (lf 132507057660081) (lf 98966650126366)))) (node (node (node (node (lf 2483134469) (lf 11274813480) (lf 2483134469) (lf 2483134469)) (lf 1482805) (lf 123709622509781) (lf 111830139851395718072385586)) (node (node (lf 114910844690577) (lf 123158724870216) (lf 114910844690577) (lf 114910844690577)) (lf 680003) (lf 53332690001999) (lf 14093884496544902398014)) (node (lf 122608365592719) (lf 8560262142083443769480) (lf 13060772241828601151522) (lf 3547567)) (node (lf 8560081976655523119240) (lf 132505178579145) (lf 16175177901) (lf 3187075))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 4765048839) (lf 4765048839)) (lf 12819341499) (lf 16846135515) (lf 8389566549)) (node (node (lf 1745043) (lf 126458199326806) (lf 1745043) (lf 1745043)) (lf 14295867589) (lf 123710025162959) (lf 141304291885280)) (node (lf 53330676293649) (lf 6241755149) (lf 108203214782563847118798918) (lf 3359055)) (node (lf 15906250925) (lf 5839167571) (lf 69826438291503) (lf 86871082516496))) (node (node (node (lf 110512261111943) (lf 14362001472) (lf 110512261111943) (lf 110512261111943)) (lf 68723570810909) (lf 53332555702301) (lf 2056315)) (node (node (lf 1252017190627065862) (lf 138553901154406) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 113812943986823) (lf 9371954918370892693662) (lf 3178765)) (node (lf 99517413531813) (lf 7449862223) (lf 66527500755017) (lf 3375457)) (node (lf 16040452263) (lf 12544308438262711230546) (lf 9372022478413690945710) (lf 13087506460))) (node (node (node (lf 95118293082253) (lf 15033983072) (lf 95118293082253) (lf 95118293082253)) (lf 12819325087) (lf 139103322218701) (lf 14020088513050138345532)) (node (lf 981886983818403986) (lf 57729796874309) (lf 141302345490593) (lf 3244331)) (node (lf 127004935774343) (lf 62127843434569) (lf 132506789159081) (lf 3285391)) (node (lf 97318390276241) (lf 999917878962176198) (lf 9445818464107209818288) (lf 109961766567966))))) (node (node (node (node (node (lf 548869) (lf 10604077086) (lf 548869) (lf 548869)) (lf 1080961229026328744) (lf 1777753) (lf 958547)) (node (node (lf 25840603766799) (lf 1925315) (lf 25840603766799) (lf 25840603766799)) (lf 17114325151) (lf 139103053652125) (lf 9445872513900345131228)) (node (lf 10805813403) (lf 99135754527527676485861384) (lf 141302345474209) (lf 3391797)) (node (lf 1384489) (lf 53331750363153) (lf 1941739) (lf 3482023))) (node (node (node (lf 1155205) (lf 117659019165736) (lf 1155205) (lf 1155205)) (lf 1556658) (lf 14564384969) (lf 2056419)) (node (node (lf 7674638256168252850312) (lf 138551887888456) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1859779) (lf 69825498701855) (lf 140203773386943)) (node (lf 999903581552459918) (lf 1679555) (lf 15906414757) (lf 3375433)) (node (lf 1433773) (lf 132506252353737) (lf 16980484269) (lf 3441021))) (node (node (node (lf 13356032135) (lf 126455917625396) (lf 13356032135) (lf 13356032135)) (lf 9224227824150620029082) (lf 14698569883) (lf 16980549813)) (node (node (lf 1482909) (lf 138552827412566) (lf 1482909) (lf 1482909)) (lf 47834058006599) (lf 140202833862815) (lf 3227907)) (node (lf 15100813471) (lf 15906480325) (lf 128108608413863) (lf 3490133)) (node (lf 15906349229) (lf 14430150867) (lf 132507192058063) (lf 13087408144))) (node (node (node (lf 13490004101) (lf 16107044928) (lf 13490004101) (lf 13490004101)) (lf 139100905971885) (lf 105181121531399715726917660) (lf 8523833403)) (node (node (lf 14496825480) (lf 16912449643) (lf 14496825480) (lf 14496825480)) (lf 118211393151111) (lf 53332689952801) (lf 3326231)) (node (lf 12148121765) (lf 16040730831) (lf 66527500509225) (lf 3514795)) (node (lf 62126769446959) (lf 14295916741) (lf 13577312605488510992432) (lf 126454307012636)))) (node (node (node (node (lf 1106053) (lf 139648580960286) (lf 1106053) (lf 1106053)) (lf 11289668610479358230546) (lf 53332287348809) (lf 974899)) (node (node (lf 96217938911367) (lf 1597560) (lf 96217938911367) (lf 96217938911367)) (lf 4362592305) (lf 9298167940976811278492) (lf 9335178535360133824700)) (node (lf 14832378013) (lf 114912455614601) (lf 9445746397716005191888) (lf 3309881)) (node (lf 128104984289447) (lf 123709085573321) (lf 68727060930637) (lf 3375481))) (node (node (node (lf 13221798021) (lf 15771959336) (lf 13221798021) (lf 13221798021)) (lf 4362510377) (lf 15101272265) (lf 1859763)) (node (node (lf 10109185075051814371347) (lf 126458065109076) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 11953832472922519257092) (lf 69825364418639) (lf 1153061708313116862)) (node (lf 53328528793629) (lf 1794243) (lf 1062977070576468132) (lf 3539273)) (node (lf 1417261) (lf 8855446076609906966728) (lf 1957999) (lf 3383707))) (node (node (node (lf 40134926016521) (lf 12080578612) (lf 40134926016521) (lf 40134926016521)) (lf 68723570860061) (lf 68725718605909) (lf 8523817079)) (node (node (lf 1745077) (lf 131956428636256) (lf 1745077) (lf 1745077)) (lf 56630687948871) (lf 140202699579599) (lf 3350935)) (node (lf 1008894837821505680) (lf 1695823) (lf 1044962122311188646) (lf 3424599)) (node (lf 4228243495) (lf 14430134419) (lf 132507191861423) (lf 131951059927056))) (node (node (node (lf 13490266249) (lf 13422362691) (lf 13490266249) (lf 13490266249)) (lf 1135011022429847708) (lf 123709890977949) (lf 17114816731)) (node (node (lf 50029859676187) (lf 138554572243056) (lf 50029859676187) (lf 50029859676187)) (lf 7896134315035445444742) (lf 12986944728738600452128) (lf 3178789)) (node (lf 1368103) (lf 13893165199) (lf 15638257833) (lf 3424615)) (node (lf 35737416572945) (lf 65427317907479) (lf 132507192107217) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 1597475) (lf 1597587) (lf 1597587)) (lf 1532083) (lf 66526963769429) (lf 811091)) (node (node (lf 927837191354310790) (lf 17047249022) (lf 927837191354310790) (lf 927837191354310790)) (lf 1597507) (lf 53332690034775) (lf 69826975227999)) (node (lf 52228882915351) (lf 7969930299079227113608) (lf 9445746397715736690848) (lf 3473729)) (node (lf 128104984289417) (lf 123709085573265) (lf 13429788191944845393964) (lf 3473785))) (node (node (node (lf 4764803079) (lf 139649252048936) (lf 4764803079) (lf 4764803079)) (lf 171528109326376) (lf 6376087579) (lf 8389599349)) (node (node (lf 14161240211) (lf 138552693194836) (lf 14161240211) (lf 14161240211)) (lf 112713432342661) (lf 123710025195735) (lf 141304358904033)) (node (lf 35736342732817) (lf 7315529805) (lf 1892455) (lf 3260747)) (node (lf 11879686309) (lf 8855446076609906933904) (lf 69826572574799) (lf 3506559))) (node (node (node (lf 110510650499207) (lf 1597504) (lf 110510650499207) (lf 110510650499207)) (lf 35738221912093) (lf 68725987057749) (lf 8523800663)) (node (node (lf 954862087519223940) (lf 15435915366) (lf 954862087519223940) (lf 954862087519223940)) (lf 98531217821735768159698950) (lf 8265145767599913156766) (lf 3547567)) (node (lf 811043) (lf 6375989319) (lf 66528037642343) (lf 3277149)) (node (lf 16040468655) (lf 51132995625029) (lf 9372026984762366017710) (lf 98966515908636))) (node (node (node (lf 42333143965709) (lf 14362001475) (lf 42333143965709) (lf 42333143965709)) (lf 35738356146207) (lf 123709890928845) (lf 14020088513050675347548)) (node (node (lf 120409073885339) (lf 139654889193596) (lf 120409073885339) (lf 120409073885339)) (lf 1646665) (lf 141302345490649) (lf 3227943)) (node (lf 127005338443943) (lf 8781650092566125265038) (lf 16175145161) (lf 3309933)) (node (lf 97318524493969) (lf 103367511405016791359471638) (lf 9445818464107210014928) (lf 10603724830)))) (node (node (node (node (lf 4630814725) (lf 11274838056) (lf 4630814725) (lf 4630814725)) (lf 11363716799950764785700) (lf 119311441764553) (lf 2056437)) (node (node (lf 6493974569610265067656) (lf 126457259802696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 811075) (lf 69825498701911) (lf 14093884496544365527102)) (node (lf 855771900802187406) (lf 8560262142083443753096) (lf 1892579) (lf 3178821)) (node (lf 1044928033423917192) (lf 114912724066449) (lf 139104396091597) (lf 3219847))) (node (node (node (lf 11208302727) (lf 109963242962996) (lf 11208302727) (lf 11208302727)) (lf 12685107379) (lf 14832853147) (lf 8389566517)) (node (node (lf 12147990675) (lf 14362173526) (lf 12147990675) (lf 12147990675)) (lf 13758931077) (lf 140202833862871) (lf 141304291786976)) (node (lf 10805829789) (lf 14027432133) (lf 108203214782563847118798886) (lf 3211601)) (node (lf 12684992677) (lf 6107603027) (lf 61029808201775) (lf 92368640737296))) (node (node (node (lf 9731907717) (lf 15033172032) (lf 9731907717) (lf 9731907717)) (lf 68723570745373) (lf 68725987057693) (lf 8523849851)) (node (node (lf 1319049) (lf 139653412798566) (lf 1319049) (lf 1319049)) (lf 127008023060679) (lf 9371950412022486253726) (lf 3457297)) (node (lf 95119098552453) (lf 7449731087) (lf 66527500754985) (lf 3408225)) (node (lf 12819226767) (lf 12544308436063486623812) (lf 1974385) (lf 109961632350236))) (node (node (node (lf 112710479126669) (lf 15435874371) (lf 112710479126669) (lf 112710479126669)) (lf 17114325179) (lf 123709890863261) (lf 14020088509751603462204)) (node (lf 981886983952621714) (lf 99135754527527676485877828) (lf 123709890961617) (lf 3309867)) (node (lf 11745419399) (lf 62128917192783) (lf 893035) (lf 3309935)) (node (lf 132503030833321) (lf 122060287959250) (lf 9445818464106941382832) (lf 116558836432926))))) (node (node (node (node (node (lf 548871) (lf 131951999451166) (lf 548871) (lf 548871)) (lf 1080961229026328720) (lf 53332287348821) (lf 1007735)) (node (node (lf 87420906365063) (lf 16107044931) (lf 87420906365063) (lf 87420906365063)) (lf 140200551768223) (lf 9298167940976811344076) (lf 9445872513900345131196)) (node (lf 121508719730843) (lf 114912455614661) (lf 141302345441489) (lf 3424565)) (node (lf 2751782921) (lf 62127843385361) (lf 1958123) (lf 3359091))) (node (node (node (lf 13221601413) (lf 123156577386536) (lf 13221601413) (lf 13221601413)) (lf 1458342) (lf 123709622493385) (lf 2056403)) (node (node (lf 7674638256168252833928) (lf 139651399532616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1613893) (lf 69825364451415) (lf 1153061709118554334)) (node (lf 1318945) (lf 1794253) (lf 16443285669) (lf 3408201)) (node (lf 1532077) (lf 123709085524113) (lf 15906480301) (lf 3506557))) (node (node (node (lf 891803995215036551) (lf 12080472116) (lf 891803995215036551) (lf 891803995215036551)) (lf 1548349) (lf 9224371956933029675162) (lf 2007253)) (node (node (lf 1745053) (lf 126458870415456) (lf 1745053) (lf 1745053)) (lf 56630151028807) (lf 140202699612375) (lf 3252619)) (node (lf 10805813393) (lf 13758931085) (lf 131407143297191) (lf 3539285)) (node (lf 8707709976289488437388) (lf 14698586323) (lf 132507192058031) (lf 109960827043856))) (node (node (node (lf 110512261111941) (lf 983104) (lf 110512261111941) (lf 110512261111941)) (lf 139100905971869) (lf 105181121517887267174711324) (lf 17114833147)) (node (node (lf 1269787) (lf 17046683755) (lf 1269787) (lf 1269787)) (lf 127007486173319) (lf 12986944728738600517712) (lf 3391773)) (node (lf 11611185285) (lf 14027448463) (lf 13282160193960348811304) (lf 3539297)) (node (lf 62125695688721) (lf 9003002018649834406084) (lf 13577312605488242360368) (lf 10469859356)))) (node (node (node (node (lf 1597573) (lf 11274616867) (lf 1597573) (lf 1597573)) (lf 1482931) (lf 66526963769431) (lf 1007715)) (node (node (lf 113810124955783) (lf 16912449603) (lf 113810124955783) (lf 113810124955783)) (lf 4362592289) (lf 9298154428528259072156) (lf 9445872510601273245884)) (node (lf 8117414157133615939724) (lf 119311039013061) (lf 8302034753247350751392) (lf 3375425)) (node (lf 128104447402121) (lf 132505178595529) (lf 68727060930605) (lf 3408249))) (node (node (node (lf 1105927) (lf 131952670539816) (lf 1105927) (lf 1105927)) (lf 8120705077) (lf 1008925627905638600) (lf 1728691)) (node (node (lf 1269907) (lf 14227955796) (lf 1269907) (lf 1269907)) (lf 11953868503918561476612) (lf 52232641437727) (lf 1148555359906676926)) (node (lf 35736342749201) (lf 1053962173398220994) (lf 1099005867595432100) (lf 3162443)) (node (lf 7315267629) (lf 8265082710607389065360) (lf 69826572574823) (lf 3408255))) (node (node (node (lf 9740061023700435124228) (lf 138550545711156) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35738221977645) (lf 51133398294557) (lf 8121147495)) (node (node (lf 12147990661) (lf 15033368672) (lf 12147990661) (lf 12147990661)) (lf 56630687883271) (lf 122609976598687) (lf 3416479)) (node (lf 303139) (lf 5436465223) (lf 1071984270166769830) (lf 3473751)) (node (lf 7449468967) (lf 14698569875) (lf 140203773452495) (lf 9664659472))) (node (node (node (lf 7379454313395251101828) (lf 13423370312) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1564735) (lf 139103053766869) (lf 17114816699)) (node (node (lf 87421711769747) (lf 139654083887216) (lf 87421711769747) (lf 87421711769747)) (lf 8486430125394151096454) (lf 12986944728738332016672) (lf 3227941)) (node (lf 10846892702916925472774) (lf 16040845519) (lf 132506789404873) (lf 3457383)) (node (lf 62126769446953) (lf 103367511432038939215151174) (lf 141303419363561) (lf 139648446742556)))) (node (node (node (node (lf 106662426886276) (lf 983075) (lf 106662426886276) (lf 106662426886276)) (lf 1466515) (lf 66526426865737) (lf 811059)) (node (node (lf 1187857) (lf 116561655005256) (lf 1187857) (lf 1187857)) (lf 565315) (lf 69825498701915) (lf 14093884496544902529118)) (node (lf 105014166282395) (lf 8560226109437932765320) (lf 9445746396616225063072) (lf 3506497)) (node (lf 792726454291169416) (lf 132505178595473) (lf 16980517101) (lf 3506553))) (node (node (node (lf 2617434119) (lf 12080119860) (lf 2617434119) (lf 2617434119)) (lf 1531963) (lf 14967087323) (lf 8121131093)) (node (node (lf 1286291) (lf 139652204838996) (lf 1286291) (lf 1286291)) (lf 14295834821) (lf 140202833862875) (lf 141304224686305)) (node (lf 53328528777233) (lf 6241755205) (lf 61029942616135) (lf 3293515)) (node (lf 12685025453) (lf 8855446076609772716176) (lf 69826572574767) (lf 3539327))) (node (node (node (lf 11342520455) (lf 13422362688) (lf 11342520455) (lf 11342520455)) (lf 68723839311917) (lf 53332555767837) (lf 7986798679)) (node (node (lf 47830836371475) (lf 131956831289446) (lf 47830836371475) (lf 47830836371475)) (lf 118211393167559) (lf 9371954918371161194654) (lf 3383707)) (node (lf 1351717) (lf 7449731143) (lf 62129454243913) (lf 3211615)) (node (lf 12819226791) (lf 102762974726248130400632900) (lf 8855513644349823500462) (lf 10469507100))) (node (node (node (lf 9887797121270329483268) (lf 14362894422) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 69823350956079) (lf 139103322218709) (lf 14020088513050675347516)) (node (lf 102815008776339) (lf 44535120453701) (lf 123710025179297) (lf 3309863)) (node (lf 11342766215) (lf 1712209) (lf 16175145129) (lf 3211631)) (node (lf 132503030849705) (lf 103367511432038939215052822) (lf 9445818464107210014896) (lf 10603749406)))) (node (node (node (node (lf 1122437) (lf 13087604776) (lf 1122437) (lf 1122437)) (lf 12685058213) (lf 14564384981) (lf 2007267)) (node (node (lf 7674566190327676371080) (lf 13422649416) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1614019) (lf 53332690001951) (lf 14093884494345342271550)) (node (lf 999887088878043278) (lf 647235) (lf 15906660517) (lf 3195205)) (node (lf 1044931881915957384) (lf 132506252353741) (lf 139104396091565) (lf 3375485))) (node (node (node (lf 13355786375) (lf 116560312827956) (lf 13355786375) (lf 13355786375)) (lf 12685107355) (lf 14967070931) (lf 7852433461)) (node (node (lf 14295474323) (lf 15772336214) (lf 14295474323) (lf 14295474323)) (lf 14295801989) (lf 123710025162911) (lf 141304157569248)) (node (lf 88521357631633) (lf 14832771277) (lf 108203214755541699262988326) (lf 3375445)) (node (lf 11611185293) (lf 5704933395) (lf 110620845065368920025317422) (lf 98965710602256))) (node (node (node (lf 92918464454789) (lf 15435874368) (lf 92918464454789) (lf 92918464454789)) (lf 139100906021045) (lf 68725718556749) (lf 8389615707)) (node (node (lf 1777825) (lf 16107044971) (lf 1777825) (lf 1777825)) (lf 118210990497927) (lf 1843297) (lf 3490067)) (node (lf 11611218085) (lf 100949364644900102929432590) (lf 66528037642313) (lf 3440993)) (node (lf 16040583343) (lf 12544308438262509879364) (lf 62129856946257) (lf 116558702215196))) (node (node (node (lf 112711552868493) (lf 15436636262) (lf 112711552868493) (lf 112711552868493)) (lf 140200551866527) (lf 139103322218653) (lf 139105067180221)) (node (lf 1286173) (lf 99135754491495030974873608) (lf 141302345474265) (lf 3326251)) (node (lf 15503581351) (lf 53331750395977) (lf 909419) (lf 3375473)) (node (lf 132503030833297) (lf 118761685926086) (lf 9445818463007429755056) (lf 117658348077086))))) (node (node (node (node (node (lf 548883) (lf 10604183582) (lf 548883) (lf 548883)) (lf 1466419) (lf 48934106603593) (lf 974947)) (node (node (lf 96217938927759) (lf 16107724912) (lf 96217938927759) (lf 96217938927759)) (lf 1144019321196232862) (lf 8265136760400524181660) (lf 9445872513900345000124)) (node (lf 10805813389) (lf 110514274869385) (lf 141302345441441) (lf 3506485)) (node (lf 97318121824421) (lf 62128917192721) (lf 2056427) (lf 3391859))) (node (node (node (lf 1351813) (lf 126455112319016) (lf 1351813) (lf 1351813)) (lf 1556646) (lf 15101272277) (lf 2056371)) (node (node (lf 1204243) (lf 117661971955796) (lf 1204243) (lf 1204243)) (lf 46734412161093) (lf 52232909938719) (lf 1153061709118554302)) (node (lf 18144022470673) (lf 1695939) (lf 1099008067021586628) (lf 3424585)) (node (lf 1532079) (lf 132505178546321) (lf 139104127393965) (lf 3539325))) (node (node (node (lf 1122313) (lf 15772057652) (lf 1122313) (lf 1122313)) (lf 35738222026805) (lf 1810525) (lf 2007221)) (node (node (lf 1482885) (lf 15033262176) (lf 1482885) (lf 1482885)) (lf 56630687899719) (lf 122610245099679) (lf 3293443)) (node (lf 15100813469) (lf 15906611405) (lf 1071984270166999238) (lf 3359063)) (node (lf 1433647) (lf 14295916691) (lf 140203907735759) (lf 116557896908816))) (node (node (node (lf 11342585993) (lf 16912449600) (lf 11342585993) (lf 11342585993)) (lf 139100905906333) (lf 123709890978005) (lf 16980599003)) (node (node (lf 17044376608787) (lf 17047576702) (lf 17044376608787) (lf 17044376608787)) (lf 127008023044231) (lf 106389051217826615441096736) (lf 3440925)) (node (lf 12148056197) (lf 14966972615) (lf 16175145191) (lf 3309923)) (node (lf 35737416605713) (lf 1761367) (lf 13577312604388730732592) (lf 131951865233436)))) (node (node (node (node (lf 1204359) (lf 12080021539) (lf 1204359) (lf 1204359)) (lf 12550840499) (lf 66526426882121) (lf 1007699)) (node (node (lf 927837190414786694) (lf 16913031292) (lf 927837190414786694) (lf 927837190414786694)) (lf 35738356162593) (lf 9298167940976408625308) (lf 2089087)) (node (lf 1302559) (lf 114912455598217) (lf 9445746397716005191840) (lf 3408193)) (node (lf 97318121808009) (lf 114912858284177) (lf 62129722466349) (lf 3424633))) (node (node (node (lf 1543577607) (lf 11275272232) (lf 1543577607) (lf 1543577607)) (lf 8120606761) (lf 1794139) (lf 1126034062429536434)) (node (node (lf 1466515) (lf 131955623329876) (lf 1466515) (lf 1466515)) (lf 117111747322053) (lf 69825364418591) (lf 141304359002353)) (node (lf 53328528793617) (lf 1679437) (lf 1099008066618687652) (lf 3195211)) (node (lf 3020201997) (lf 8855378520966094717072) (lf 62129856897103) (lf 3441023))) (node (node (node (lf 9731907719) (lf 139650057355316) (lf 9731907719) (lf 9731907719)) (lf 35738221977629) (lf 68725718605853) (lf 8121147479)) (node (node (lf 14295474309) (lf 138553498501216) (lf 14295474309) (lf 14295474309)) (lf 98530627489893313900199942) (lf 140202699579551) (lf 3449251)) (node (lf 319523) (lf 6376005711) (lf 1071983720075411622) (lf 3490135)) (node (lf 11879702695) (lf 8043744303020015894674) (lf 140203773452463) (lf 86871887822876))) (node (node (node (lf 15944059559941) (lf 14227767363) (lf 15944059559941) (lf 15944059559941)) (lf 35738356244511) (lf 121510733455517) (lf 16846119099)) (node (node (lf 102815008792731) (lf 16912449656) (lf 102815008792731) (lf 102815008792731)) (lf 8486466154191170060422) (lf 12986944727638820388896) (lf 3309861)) (node (lf 11745435815) (lf 14966972559) (lf 132506789404841) (lf 3178857)) (node (lf 62125695639569) (lf 103366625961301253300994070) (lf 141303419347153) (lf 92369580261406)))) (node (node (node (node (lf 4630585349) (lf 98967321215016) (lf 4630585349) (lf 4630585349)) (lf 12550824083) (lf 66526963769417) (lf 679987)) (node (node (lf 82209907429036952849055752) (lf 117661166649416) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 581699) (lf 53332690034719) (lf 14093884496544902529086)) (node (lf 122608365609119) (lf 8560262138234951729288) (lf 1859683) (lf 3522881)) (node (lf 1044931881915957412) (lf 123709085556937) (lf 16175177933) (lf 3539321))) (node (node (node (lf 4764917767) (lf 12080144436) (lf 4764917767) (lf 4764917767)) (lf 4228341811) (lf 14832853203) (lf 8121131061)) (node (node (lf 1482899) (lf 123159664394326) (lf 1482899) (lf 1482899)) (lf 13490495621) (lf 123710025195679) (lf 141304291885296)) (node (lf 53330676293661) (lf 7315497029) (lf 61029808365639) (lf 3342667)) (node (lf 11879686285) (lf 1728595) (lf 69826438291535) (lf 85771570872336))) (node (node (node (lf 13490004103) (lf 14227767360) (lf 13490004103) (lf 13490004103)) (lf 68723839311901) (lf 68725987057741) (lf 13872496543863466164312)) (node (node (lf 47830836371463) (lf 15436021862) (lf 47830836371463) (lf 47830836371463)) (lf 127007486189767) (lf 9371954918371161129118) (lf 3293449)) (node (lf 10773096719422698307588) (lf 5302181903) (lf 62129454243881) (lf 3318163)) (node (lf 11745419407) (lf 12544200349672429731908) (lf 9372026984762365821102) (lf 10469531676))) (node (node (node (lf 86321394720901) (lf 15033172035) (lf 86321394720901) (lf 86321394720901)) (lf 69823350956063) (lf 123709890928797) (lf 14020088513050675216444)) (node (lf 837756402579759250) (lf 57729796874311) (lf 123710025113761) (lf 3162411)) (node (lf 15503532199) (lf 53331750412361) (lf 15638012073) (lf 3260783)) (node (lf 132503030849681) (lf 122610110881991) (lf 8892402629997261095088) (lf 13087522846)))) (node (node (node (node (lf 11074084997) (lf 109962437656616) (lf 11074084997) (lf 11074084997)) (lf 1098981675319574692) (lf 123709622509769) (lf 2007251)) (node (node (lf 7674638247921714299016) (lf 131954818023496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1630403) (lf 69825498701903) (lf 141304358887615)) (node (lf 999903581619609754) (lf 12175328519692063703106) (lf 15906709669) (lf 3162439)) (node (lf 1044931881915941000) (lf 123709085556881) (lf 132507057627309) (lf 3391869))) (node (node (node (lf 11208351879) (lf 117659824472116) (lf 11208351879) (lf 11208351879)) (lf 12819325083) (lf 16846151899) (lf 2072821)) (node (node (lf 14295670931) (lf 131955757547606) (lf 14295670931) (lf 14295670931)) (lf 7822338331541218279556) (lf 140202833862863) (lf 3187075)) (node (lf 123705863954589) (lf 15906513101) (lf 108203214782563847118569510) (lf 3391829)) (node (lf 15906218149) (lf 6107619411) (lf 110621361578709332567638062) (lf 9664200720))) (node (node (node (lf 110510650499205) (lf 876608) (lf 110510650499205) (lf 110510650499205)) (lf 139100906021021) (lf 51132995575837) (lf 8389615675)) (node (node (lf 1777801) (lf 983147) (lf 1777801) (lf 1777801)) (lf 127007083520135) (lf 53332690051153) (lf 3522835)) (node (lf 12148088997) (lf 14027448519) (lf 66528037642281) (lf 3473761)) (node (lf 16040452239) (lf 12544308438262711230532) (lf 62129856716849) (lf 117658213859356))) (node (node (node (lf 112711552966797) (lf 1925187) (lf 112711552966797) (lf 112711552966797)) (lf 12819226783) (lf 139103053717709) (lf 141304224653501)) (node (lf 10478164998020239958042) (lf 99135754527523827993837576) (lf 141302345474257) (lf 3309875)) (node (lf 15503515783) (lf 62128917192781) (lf 876643) (lf 3441009)) (node (lf 132503030800529) (lf 122060287959238) (lf 1007733) (lf 123155906297886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23d620b84131129 0x23de163840b07d9 0x229e453840d1151 0x229c2098409116d) (w 0x13c02d8014914f 0x22a6106822280b7 0xfc247cc65b0d31 0x183c34c48fb8772)) (q (w 0x18c00a48fd8c12 0x18241f748ff80ae 0x186c34443ef87ea 0x132c1fc43f58d1a) (w 0x1a263d587468c37 0x1e843cf468d8e46 0x19cc481c75b1203 0x764114490589d2))) (q (q (w 0x242614086a7120f 0xfd412f82670352 0x14ac30e85309217 0x14c631585488a57) (w 0x1a92486c5ad0d2d 0x1654341490f8c4a 0x3da488c6410cce 0xcb207bc103015a)) (q (w 0xcb2081c4c1096e 0x1a0a489c4bf096a 0xf6248ac6410cca 0x5248bc3b9080e) (w 0x1ea248cc0b7018e 0x24763ce891b8f56 0x194c25786770d32 0xb541ff491f8cb6)))) (q (q (q (w 0x84c07c49218972 0x16544264923842a 0x190c47749259092 0x24a60a180e2924f) (w 0x22c2495c15f0335 0x2282496c8a10852 0x1b92497c8cd0856 0x10a441e46e58f42)) (q (w 0x1eac3c549319076 0x1eac39e49338f52 0x1c3a49bc747126b 0x165448a49398f42) (w 0x215c433886910c6 0x24f633286869277 0x1ea449fc7ab0eb1 0xf6a4a1c4ed1283))) (q (q (w 0x251e1f68945926e 0x25261dc86350812 0x1e1636a87850c31 0x1a1a4a5c143100d) (w 0x2536358866504c6 0xf0c4a7c4cf07f5 0x20fc3f8883d109e 0x226421188b692a3)) (q (w 0x10842158896916f 0x50c3f948b7916e 0x1d324a9c0e310b6 0x89a4aac76d0f06) (w 0x5fc41349578506 0x256e141822292b3 0x1d6c4aec7a10e7d 0x20642bb885492bf))))) (q (q (q (q (w 0x258e2ca852692c3 0x1d1a4b2c5770a4d 0x259e1f6893f927e 0x1d824b4c1770a95) (w 0x1ecc27587618ec6 0x25b616d83fc92d7 0x1b9c4b7c7910e81 0x25ce25e83fa92e3)) (q (w 0x25d61f6860f0d29 0x139a4bbc5510631 0x18d420983df12be 0x25ee15783e492f3) (w 0x25f642a842b10b5 0x25fe452842b11a1 0x26063fc842b0ffd 0xffa4c1c6650d09))) (q (q (w 0x261e267898585ba 0x26124a4c64f1291 0x1eac38649898976 0x2636358893c9317) (w 0x263e41683a30631 0x1fcc071813b0fa9 0x264e3d5879c9323 0x26563e980cb0fb9)) (q (w 0x1f824cbc13b0239 0x205a4ccc7db0856 0x20ea4cdc8210196 0x1df244ac8950196) (w 0x32c458499d8f56 0x16541fa499f9096 0x268e0df81a89343 0x20f24d2c6411161)))) (q (q (q (w 0x32c45a49a78c82 0x190c4d349a9909e 0x212406588ae934f 0x1bec3ab87349357) (w 0x6a237dc1a1063e 0x5d411249ad8b92 0xd5c1ad8974935f 0xd6e16e801486af)) (q (w 0xf5e1eb860307bd 0x1bf60d086cb0df9 0x89a4bac8fd07d9 0x85411149b182ea) (w 0x26d60ba80449367 0x26de13286430d0d 0x20f24dcc65311e1 0x26564ca80c3018a))) (q (q (w 0x26ee18b833b0631 0x6a2371c6cb0dc5 0x1e8438149bd8366 0x26fe44580148e07) (w 0x120c4e0c59b07e9 0x228421188c09387 0x271e4af84ee938b 0x89a4e4c2150029)) (q (w 0x9ec0d449cb82de 0x262e4c587a8939b 0x1d0a1efc9c707bd 0xa7c1ad49cf8ec6) (w 0x274631683fc86b7 0x1a1a4e9c14710b5 0x4ec3ff49d589f2 0x1e443c749d7828e)))))) (q (q (q (q (q (w 0x276e4ae878c93b3 0xffa4eec4b31309 0x1eac3b449df897a 0x278e330869893c3) (w 0x142a4f2c62d0449 0x11d44c649e788f2 0x26743d449e98c82 0x27ae1b485d8933b)) (q (w 0x8924f6c1b30409 0x27260bb82df1392 0xd9c21a83410659 0x27b24f7c5130a2a) (w 0x89c0ce819b0502 0x1aa40ee85d493db 0x1a0a4f8c66b0d4a 0x242e48589f38c42))) (q (q (w 0xe5c196891313e1 0x276c32b49138716 0x27d60fd819e93e3 0x27de2ce81fb0bf9) (w 0x17d23fbc7f70029 0x27e62bc819f037e 0x225e17082d7112d 0x19da4fdc7910f45)) (q (w 0x111c33b49fd88b6 0x2806302867693ff 0x52501c2b907c9 0x14b2502c0c1016a) (w 0x19bc3174a07856a 0x282615282fa8cdf 0x1ebc505c7910e95 0x1c9a507c3ed141b)))) (q (q (q (w 0xc043ae8a118f22 0x19943524a1389da 0x1b3c3938300942b 0x14b40df85a8942f) (w 0x6fc0cf4a198a4e 0x6a250dc5a90372 0x1ab250ec25d04c6 0x1e7c33b4a1f8c4e)) (q (w 0x240c33b4a218d9a 0xfb2512c4ef1447 0x28a63298a278936 0x28ae39f87a10e49) (w 0x1112516c95f07a9 0x149a517c0f108e2 0x16842944a318b42 0x85c334862e9467))) (q (q (w 0x28de0b1821e946b 0x99c0d44a398352 0x250434c4a3b84be 0x9dc25184ed147b) (w 0x1b2636586c8947f 0xaaa365c7630e9d 0xc7c39686bf0e36 0x1d3e10981a88557)) (q (w 0x13a433b828911f1 0x1b3c3ac879d0f5e 0xfb43a3874b0daa 0x18e432d83b90ca6) (w 0x196c339428988a6 0x1d1e22a83d88dab 0x196c33b474b8c7a 0x290e48184ee9483))))) (q (q (q (q (w 0x13a24b3c96709d1 0x1e8c3394a4592be 0x291e1ec87410d9e 0x17ca511ca2309d1) (w 0x13a2524c5fb0372 0x19b40d44a4b927e 0x29363b187288cdb 0x1e8a527c38709d9)) (q (w 0x183c1ec4a5192de 0x1e8c3a18a538cee 0x1c1438386cf0da2 0x1b1436180088da3) (w 0x1b1631c86d08d87 0x1b3e367874107b1 0x194c1ec8937144d 0x3bc08f46d18772))) (q (q (w 0x19be1e4866e8e0b 0x14aa3a1c3370ce5 0x1dc42c84a27830e 0x1afe18f872d0d7e) (w 0x29560be874f0445 0x1ef252bc20d043d 0x5cc0d44a598706 0x1b4e369870894b7)) (q (w 0xbea384c16314ad 0x1be40d04a5d8702 0x1cc6398831e8df3 0xf5452fc60f0ced) (w 0x1b36366873f0f3e 0x1d7c3c0c7830f01 0x132407884448ebf 0xf2c51a4a618cd6)))) (q (q (q (w 0x298e22a87d2946b 0x14a2532c5a30d15 0x184434c4a678b46 0x29ae22883d494d3) (w 0xa22536c45509d1 0x9b445442898936 0x161e2c3866c94df 0x20d4336c2831151)) (q (w 0x1fba538c8690fe6 0x292c5144a738cda 0x19943534a4b8936 0x24e649c873e94eb) (w 0x1ab253bc2bd0a59 0x1e40504a798506 0x24fe49f84ec94f7 0xf9253ec2b50635))) (q (q (w 0x126c4194a7f856a 0x8543174a819046 0x5dc40c4a83878e 0x18f422a86d0950b) (w 0x2a2603380a2950f 0xee422a89c70e95 0x114c31d86d0938f 0x2a3609b88569517)) (q (w 0xfb2547c3c307f5 0x75c0474a919416 0x2a560f882909527 0x2a2254bc2590fa9) (w 0x16242f14a8983fe 0x12bc13b86989533 0x2a7652886769537 0x18ec12c8461122e))))))) (q (q (q (q (q (q (w 0x2a860eb8092953f 0xfcc551c6130a71 0x2a9e1068224954b 0x118454eca9d07b1) (w 0x2aae31c8aa98cb6 0x1a52556c0870145 0x11841ec4aaf8b5a 0x3a407586fa9563)) (q (w 0x2ace0b181a881d7 0x1eba55ac64714ad 0x6941434ab78f22 0x146c2a54ab98346) (w 0x2af62e781a89577 0xfe255fc4b907f1 0xcb4560c3c90966 0x107c189838b072e))) (q (q (w 0x2b161e583fc9587 0x1da2563c93707b1 0x1e6c38e49939326 0x14fc4aa83f28e3b) (w 0x2b26021822492ab 0x1bea565c3690bad 0x14f2566c5b70b72 0x1a3417f4acf8c26)) (q (w 0x2b4e28d854895a3 0x60256ac7910efd 0x27941118ad783aa 0xec0714ad98c5a) (w 0x88c5648ad695b7 0xfca56bc3fd044a 0xb1c2038917126e 0x14e249bc3b90caa)))) (q (q (q (w 0x118433b4add8c1a 0x11e41cb851495bf 0x2ade55b876a95c3 0x1fc23d4c9350f51) (w 0x40e41c88470206 0x144a3b6c7830ed9 0x153a49ac3910972 0x892571c5ab0582)) (q (w 0x740364ae582d6 0x1b607182250076 0x1f52573c01d01c5 0x3245028857153e) (w 0x2dc02d4a0590a6 0x1c9a02dc14901c6 0x5f4110472795aa 0x27ee4fd878e95d3))) (q (q (w 0x196c575c6570cee 0x1a243c54aed8c66 0xb1c32b83ef15df 0x24cc32b4af1881e) (w 0x195c57783f095e7 0x90a57ac4090772 0xa941894af781de 0x192c57988f895f3)) (q (w 0x2bee20c8a8e95e7 0xffc0588ac90029 0x276c1ec4afd87f6 0x226a57fc65713b7) (w 0x1a12580c5630ab6 0x10840714b038b2a 0x22bc2d688aa960b 0x22fc163889e960f))))) (q (q (q (q (w 0x26f60e889bc9613 0x18e40618ab10fd1 0x2c3601e854a9617 0x1ca43b187950cad) (w 0x1e8439f8ab08e53 0x195c257878d0f9e 0x18d41dc840915e6 0x27c45584b0f8c9e)) (q (w 0x2bbc32b4b118812 0x18d43278af495df 0x1874315821e95eb 0x244e48983128c3b) (w 0x3aa364c6c90011 0x49c07f810100e2 0x2c4e25d83fe81d7 0xffc56084b90659))) (q (q (w 0x2c5e0dc852e962b 0x892036c8ff00d9 0x16c3e648ff82fe 0x1b605b806c9633) (w 0x28a58dc0e300b6 0x194c54d4b1d810a 0x2c8611c8286963f 0x1a3c11288a903aa)) (q (w 0x15cc2fe4b23841a 0x3fa593c3a3164b 0x1d2437383ed0226 0x1cfc3a087a10f22) (w 0x24dc48b82c71653 0xee459388a1080e 0x235c0e188c10caa 0x18e4230826b1626)))) (q (q (q (w 0x267c11c8ac902fe 0x86445482251232 0x201c338820d1116 0x1fa412b8b2311e2) (w 0x21940928143028e 0x247e13b891e964f 0x2b7a4e6c2811399 0x1e843cf899f0c72)) (q (w 0x196c13b82910e1e 0x219412b88070432 0x6a43238a369657 0x23c4454828104f6) (w 0x23845938b2d9656 0x1fa40a18125041a 0x69c1354b27828e 0x2ad2135c1b50402))) (q (q (w 0x23c4454827b137a 0x60c593826b1656 0x50c092867111c2 0x9ae0a387e90292) (w 0xf7445082a51225 0x19dc460860f122e 0x5fc31c84611626 0x36c48c899f1592)) (q (w 0x1c3c3d0873f0f3e 0x22a4112826d0522 0x238410c8b2311e2 0x50c092820d1116) (w 0x21940a387e904ae 0x51c3f4826b165a 0x83447081250286 0x222c0c18b1a84d7)))))) (q (q (q (q (q (w 0x2422135c26b041a 0x754112479f8cca 0x1a72484c20d1152 0x244e2d682911316) (w 0x9744c5c9090351 0x2c8e4708ab584c6 0x22a2593c26b11de 0x19a44c54b2d9572)) (q (w 0x262e59685950d0a 0x140427883730659 0x904343847908d2 0x5fc01f82870ba6) (w 0x22a411289091592 0x267434e4373841a 0x262c1b945d38bc6 0x222c470868f06e7))) (q (q (w 0x1a1413d89a2933b 0x23c4332879f1152 0x2c9c10f8919133a 0x83444588e10286) (w 0x9ae135892711de 0x16b42f287270601 0x9ac58d4727870a 0x9ae106888b0306)) (q (w 0x222c13581eb1631 0xec112426b90ca 0x268e57783ec933b 0x2c6645489091641) (w 0x2c4631a83b91621 0x214c4848a1d06e5 0xdce347823110c2 0x21741d182df0631)))) (q (q (q (w 0x157c2ad885510c6 0x2b0a58dc5510ac6 0x2bcc20a88550562 0x2b24248826d162a) (w 0x2c4442c8afd1152 0x18d41b988671636 0x32c06d891910ae 0x8344308853018e)) (q (w 0x8c40a387d50286 0xdce323826b0c96 0xb1c49b811307d9 0x98c58888669587) (w 0x28dc42b864d0faa 0x5fc589885d10b2 0x36c48c8b1b1592 0x8940a388530196))) (q (q (w 0x218445489cd041a 0x2b5656a878e946f 0x28da58ac4bb07f5 0x8c41b988690c8e) (w 0x1b4071437384d6 0x214c106805b06e6 0x1b60c1826b0462 0x9ae25782771225)) (q (w 0x5ac1b9c26d044d 0x2c862d685e2946f 0x218c2c4877f03de 0x1e3c35a868b0f22) (w 0xa1c32b88670482 0x21742818b0f1632 0x5fc07189291636 0x894484826d0076))))) (q (q (q (q (w 0x192c347820d1152 0x215c06184090c6a 0x246432388650196 0x2c3e429805b0f7e) (w 0x2bf401d84f901c5 0x2c6e11280c71232 0x214c1068b0f10b2 0x2c463278b10961f)) (q (w 0x2bf43ea885710b2 0x1a8406180c70196 0x219c431855f1152 0x2c3c43486b10d66) (w 0x2bf6106885310ca 0x16242d685570ba5 0x23bc35a868b11d2 0xa1c2578b2b0482))) (q (q (w 0x235c28188071632 0xec0bf80e31252 0x22a4112890904da 0x1fa40998919041a) (w 0x16c3e681eb0186 0x194c3478afd1116 0x24e649c82908ba7 0x894595803b1251)) (q (w 0x246410685d3124e 0x7ac06187e90266 0x2bf4445805b0f9a 0xf7457c88a08ba7) (w 0x14243d0873f122e 0xec14880e30e1e 0x95c31c846104da 0x23bc45482251592)))) (q (q (q (w 0x4cc2e988f10d62 0x24644cf87e90772 0x16c3e681eb0186 0x222c57e820d0432) (w 0x23041068b1a80b7 0x2bf4118888b00b6 0x18e448f405b80da 0x2172036c25708c2)) (q (w 0x95c48f45d3858e 0x1c6438b491788c2 0x1ed44cfc2910e2f 0x2bf613b829095f3) (w 0x482587c26d0441 0x75e13f822703ae 0x242413c8a1d1471 0x28e6321820d1152))) (q (q (w 0x1efc0f783850bcd 0x218c1018081014a 0x141435a85890b42 0x6a433486870d16) (w 0x111c50e821f02c6 0x1dfc39f83d91212 0x1e3c3c687910f42 0x100c0c186430cae)) (q (w 0xee431a8861041a 0x108442c85630c9e 0x13744be842710ae 0x31c06180dd10ca) (w 0x219a06ec05b01be 0x30c3ea80dd1622 0x108442c842710ae 0x219426e897d0ac6)))))))) (q (q (q (q (q (q (q (w 0x273445440dd80b6 0x87c4c181bf0407 0x190c3bfc79f143a 0x262a3c7c20d0d62) (w 0x262e35a8ab51472 0x24342c486590d09 0x1e443be87af0bc6 0x14fc3b4876b0f56)) (q (w 0x5fc46b82c70b5a 0x22a4112826d02d6 0x1a2a51cc653041a 0x24342c48b1b8cb2) (w 0x1e443be87af0bc6 0x14fc3b4876b0f56 0x5fc46b82c70b5a 0x22a4112826d02d6))) (q (q (w 0x28e427e8653041a 0x23a40f685611646 0x1e3c47889191316 0x222c47088ef124e) (w 0x108446084dd125e 0x2a6c50683f08ac3 0x1da6329865b095e 0x235c07f86551585)) (q (w 0x894403817f0252 0x1b9c52088f112b6 0x1e843c887490f46 0x1cfc3a0825708c2) (w 0x30c48c8b0b0fd2 0x23041dc85610c72 0x8c4445892f1162 0x109c210820d01ba)))) (q (q (q (w 0x16e26e805b0806 0xbfa06ec1bf07e9 0xb1c4aa4561858e 0x2872373c6530b5a) (w 0xc6239fc20d0f3e 0x26a3a0c3a30ada 0x2aca445c03b007e 0x2adc34e491984f2)) (q (w 0x194c16385ad0a7e 0x1dae3c8876a924f 0x2bca3c8c2130445 0x8c441a49558c66) (w 0x28e602d822f1317 0x151a559c63d1561 0xb1c46b4ac38a36 0xb1c1f64af387da))) (q (q (w 0x1ebc2578a909617 0x2c8e11588649523 0x16e51c805b1096 0x9dc32d8af91535) (w 0x193c4dc4a398ca6 0x1d0616f87409373 0x161a54dc65b1535 0x2c9e35586a90b92)) (q (w 0x2a4a550c03f1541 0x16142ec4a93807e 0xbc614f82f08bb3 0xba22eac5850ba9) (w 0xa7c17642e9853e 0xbae14f82ea85db 0xafa1e7c2a1079d 0x107c49042bf853a))))) (q (q (q (q (w 0xbbe14f82ee9243 0x16a22ebc5850bad 0x16144f545a98b06 0x2b2e2c28aca93d7) (w 0x16422c9c57b0b25 0x53c0b645918af6 0x5460a8820a829f 0xb3a0b6c2950559)) (q (w 0xa5c169420b852e 0xb3e14b82d0855b 0x16f2168c57d0b7d 0x15fc28c42d38afa) (w 0x5360a681568a33 0x26220abc6431299 0x18fc51945bd883e 0x25363228a068b7f))) (q (q (w 0x29da4c4c63f14cd 0x195447b4a078c8a 0x28ce328890c91ef 0x2ac2533c64b0d31) (w 0x194c54d4a778c72 0x2ac63258aec9537 0x27ba4fcc1fb13f1 0x101436849ef853a)) (q (w 0xa2620282888da3 0x271a2c1c5831435 0xa7c4e449c7880a 0xd5e25583569393) (w 0x291a50dc4051515 0x19545784a478c72 0x9ae32a826a9517 0x249a489c6511225)))) (q (q (q (w 0x155437349278aaa 0x2b362be8acc8dcf 0x242a393c5550e4d 0x2c502490b8cca) (w 0x1b1e3638008940b 0x2aa004c6c10011 0x1b7c05546c18dba 0x68637b81a08157)) (q (w 0xc7a0a8c6ff02a1 0x1cbc18f46dd8e5a 0x1bde399831e8dbf 0xc7a37fc735063d) (w 0x1ce41ae431f8e6e 0x14663b3851886bb 0xd7230cc7870c31 0x1e8430c435d8f56))) (q (q (w 0x1b6e3c186da8c33 0x1ba2360c7630d81 0x1c6405546e98e32 0x1c663cc871e8157) (w 0x1b720d0c7990341 0x1e6c00446dd8f32 0x1b7e3cd86de8013 0x1bca376c7890dd9)) (q (w 0x1e2439046f38f12 0x1c863bc87768e3f 0x1b5a37bc7790ded 0x1d5c36346d78eae) (w 0x1bfe3ab86fe8d8f 0x52396c8830029 0xa8400a4327864e 0xa7614e80148543)))))) (q (q (q (q (q (w 0x52397c8130029 0xa4c00a47339102 0xa7e14f80148527 0x52151c2a30029) (w 0xcac00a43238646 0x1cd640e80148657 0x5239bc86d0029 0x214c00a473990e2)) (q (w 0x1d8e44780148eaf 0x523b3c8930029 0x21d400a4777910e 0x1e0e43e80148ef3) (w 0x523c3c8790029 0x1f0c00a47899072 0x563ec80148f33 0xcb2009c0130659))) (q (q (w 0x44196400d801a 0x54e0a985188023 0x2a1a196ca55044d 0x194c1ab4519880a) (w 0x1e6e0988a3e86af 0x1d023d0c5591515 0x15cc53e474180ae 0x4c4df47ab8746)) (q (w 0x1f0e470800d0022 0x15cc1d182b70635 0x19a40fd82688fb3 0x16541fa86830bfa) (w 0x24da409c5750c7e 0xee412c8ab31652 0x17ca40ec461058e 0x4241cc597073a)))) (q (q (q (w 0x1a1a429c4b5097e 0x744102486d8386 0x21c64e68222840b 0x21d61d185790631) (w 0x21e641d82c71085 0x21f642485ad1085 0x2206327840911f5 0x220e12882570fa5)) (q (w 0x221e4f281750541 0x12fc447c3910a15 0x88413d89bc9127 0x15bc298819d0336) (w 0x207213dc1770b82 0x14c240ec4070caa 0x179a47dc5c10ade 0x15741c2865715aa))) (q (q (w 0x17040bb8548947f 0x89252ac5750a36 0x9c10f488b9116 0x2a1e248840094fb) (w 0x278a545c6650d51 0xdfc18f49e3892a 0x125c274437b86f6 0x15ec2be85e2892f)) (q (w 0x131c1e48a2e95db 0x1dcc2c94a2f8cce 0x250427447738dfe 0x2bc6224849513c6) (w 0x2ca6224849509d1 0xf6224bc449092d 0x1d644ae891b11fa 0x1f0a595c4e90eb6))))) (q (q (q (q (w 0x19a43434b2d898a 0x2cc61a28080965f 0x25ea599c2d90625 0x131c3e14b3588fe) (w 0x4c3ab4b37899a 0x29259cc00d0022 0x443b34b3b80ee 0x29259ec8e7001a)) (q (w 0x2c7202fc07700be 0x16242f04b1d80a6 0xdfe1bf84ee967f 0xffa339c5810ce5) (w 0x197c33b4b41899a 0x26fa125c24b1687 0xf5202fc05f163a 0xfe258ec299052a))) (q (q (w 0x106c1fd4b4585b6 0x1abc50a4b478786 0x2d2e1418a8a9693 0x2d362c281d91439) (w 0x2d0a339c57b0ce5 0x133c4344b438492 0xdc29e4b4f8fe6 0xd4c1ac853896a3)) (q (w 0x2d4601a8b5096a7 0x1a525aac5c10bf5 0x299a5abc5810afa 0x218a5acc2710cc6) (w 0x2d6e43388690d5e 0x1a525aec2db0a8d 0x2d7e24f84ed06a2 0x1d8a5b0c02b0539)))) (q (q (q (w 0x29343ca40d181a2 0x2d962e0854c96c7 0xffa5b3c26d0d31 0x218459c4b698922) (w 0x2dae31683fa9673 0x17e25b6c2c116d1 0x198c34b41fd83fa 0x2dc62e38a1496df)) (q (w 0x260a5b9c76d0f25 0x190c1318b758b3a 0x2de6009829e96ef 0x15225bdc5890bf9) (w 0x1de25bec5c502fa 0x22f4009800d0022 0x17e09e805e917b 0xff25bfc2dd07f9))) (q (q (w 0x27343544b818786 0x2dde33286af16ee 0x1a6a5c1c3c30801 0x246c34dc69d0c0a) (w 0x120c23887c28d3b 0x2e1e334868a970b 0x2d125c4c6670f85 0xc625a2c41b0786)) (q (w 0x1f0a5c5c56d05b6 0x1a125c6c38d0732 0xf2c2004b8f8cd2 0x2e4e0088b609723) (w 0x2e5624f84950dfd 0x2e5e24f84950e61 0x239e47380131679 0x1fd234ec69d0eb1))))))) (q (q (q (q (q (q (w 0x13a259ec891099e 0xd7c1d54b99888e 0x2e7622d84e89737 0xff25cfc6590d4d) (w 0xb745bc4ba185ce 0xacc18d4b7985aa 0x14c1d383189747 0xc640108310974b)) (q (w 0x257e4af83d8974f 0x7742ea4ba989d2 0x2eb65458a151757 0x1a525d7c3cb0541) (w 0x13aa5d8c4e91282 0x196c34a4bb386ea 0x166c23f8914976b 0x7dc04380a0976f))) (q (q (w 0x172414286a6810f 0x2ba613f8ae883ef 0x175a5dcc0850135 0x2d4c2764bbb86c6) (w 0xe601c820a96a7 0x82e1a8834d0a71 0x1dc3ab4b5396a6 0x2ef605180a5010a)) (q (w 0xa5c14a82fb10d5 0x2f0625084ec977f 0xfe25e1c16b0339 0x183c5754bc5898a) (w 0x276432b4aeb8c12 0x288c3ae8605178f 0xc942444bc989d2 0x1d843ca4489891e)))) (q (q (q (w 0x2f2e37080d8891f 0x4dc536c41314d9 0x2f3e1c58512979b 0x47c08e81db011d) (w 0x2f4e2ea86a697a3 0x2bfe20483b915fd 0x38c05b80570e69 0x2f5e16d8ac497ab)) (q (w 0x2f525ecc22d1031 0x10ac5ec8817018e 0x2f6440b4bd5905e 0x2f764b68ad697b7) (w 0x2c442a88553131d 0x16f40bf8823104e 0x2dc06387351592 0x83411280db1336))) (q (q (w 0x51c3e8882f102e 0x1244533498f8856 0x208c3ce89851236 0x118448b87351482) (w 0x196c4cd80b7018e 0x95c4c7883304ee 0x1f4440c882f0c66 0x10ac0a187ef028e)) (q (w 0x13c44ea4917902e 0x148c28f831a89e3 0x147e343868b0a12 0x111c280897715fd) (w 0x13c41ff88230a3e 0x18d439a82411592 0x2dc063828714ae 0x88c58c80db1336))))) (q (q (q (q (w 0x205c323820d1212 0x192c34789171062 0x13c62158143105e 0x165428fc6b50d05) (w 0x20cc358877e92ef 0x191c48b883109e2 0x20bc1168817041a 0x13c64158bd51032)) (q (w 0x1ac443881bf1305 0x1dfe3218a57041a 0x105432581f1147d 0x1654417882d0c6a) (w 0x88a48bc8330b12 0x8343348909050e 0x190c48b8684931f 0x7c42c48a3e922f))) (q (q (w 0x1a2c31a84150c96 0x1ad4281882f105a 0x1dfc419898f122e 0x190c10c882b1336) (w 0x20640a487bb0286 0x195a281c82b156a 0xf3c317477f8ab2 0x1a1c05b84690a3a)) (q (w 0x83458c8a570d0a 0x209a28ec98f0c86 0x1cd4416817f124e 0x5ac53e80b70d6a) (w 0xf441128b190a3a 0x9dc0878643041a 0x147641984af07ce 0x38c05b803b0e69)))) (q (q (q (w 0x8342108225018e 0x124448c81208f77 0x195c3c5868907da 0xb1c41786350ab2) (w 0xfc50e882714ae 0x1cd4553817b02fe 0x190c41580b7018e 0x140c4cd84070772)) (q (w 0x208c28e87ef0432 0x864281899b0f76 0x208c32984f1103e 0x13c440f85030f76) (w 0x20ac40c878f1066 0x14765ec882e8a07 0x2802281c503102e 0x1e344e786570f4a))) (q (q (w 0x2bac53b878f92ba 0x10543ddc4610c72 0x8942ac89589057 0x2dc063882b0e6a) (w 0x30c40b482b9336 0x1f4412b882a905b 0x8b440b820d105a 0x140c41884f1103e)) (q (w 0x105432b44f1905e 0x1c9e16387268a07 0xff425c803d05d9 0x10844b9482b87f6) (w 0x246601d8b0c922f 0x17f2493c5970a55 0x13c440c49598b2e 0x25ce4ce80e289e3)))))) (q (q (q (q (q (w 0x259a481c90309d5 0xff4411498f858e 0x12741fd882293ab 0x9645e44a018922) (w 0x13b255ac63708b6 0x88a586c657091e 0x28843d64bd58c5a 0x96447c8bd98cb6)) (q (w 0x123c32b4bdf88b6 0x9643078a2297c3 0x1d6c4ae863d1566 0x6025f1c45309d2) (w 0x2f9602181d90a8a 0x2c325f3c55d0cad 0x2caa586c55d0702 0x27941fe4be988aa))) (q (q (w 0x2fb602b82a097d7 0x208a5f7c51d1059 0x2fc624e8a010796 0xfec5f9c36705d9) (w 0x13c0a080e297eb 0x16bc162853897ef 0x2fee2d6869a97f3 0x13ba5fec2770946)) (q (w 0x26125ffc5e50ebe 0x31c39a4c018922 0x124454083fb0796 0x88c1368b2b0cda) (w 0x115410686350826 0x2a02601c66d1066 0x38c08b8b2b07fe 0x300c136803b0086)))) (q (q (q (w 0x19b44198223044a 0x115410686350826 0xa8456483fe9807 0x12745008bf11046) (w 0xee44ea4a018922 0x275656483d9076e 0x25744ea80b70e69 0x4dc5008a6d0eb6)) (q (w 0x1fbc10686350826 0x20943e88455018e 0x147440b882f1806 0x13c441281371042) (w 0x29b23f7cbef0fa2 0x156441349d597c2 0x1fbc40c4a01903e 0x29ce24e8a728fdf))) (q (q (w 0x147440b80cb0fdd 0x2a0453988228a3b 0x2a061ba831494e7 0x13a2521ca430cf5) (w 0x25743ad813714e6 0x30c3e8845507b2 0x20bc31a84f1104a 0x208421188230772)) (q (w 0x206428e84030852 0x482410c82f17b6 0x123c272408f811e 0x208e327849d0cae) (w 0x23da539c5310441 0x27840b58acf959e 0x9b43c582270d12 0x193c31989550cae))))) (q (q (q (q (w 0x2a1a5edc2c70ab2 0x1d841ec84e9076e 0x195c3c6879512ba 0x5fc413864d0ab2) (w 0x115409b8ac9044a 0x1f4431a842d0e6a 0x266c06580c7041a 0x8b440b80c3016e)) (q (w 0x100c2788825105e 0x2064410881f0a3a 0x207e09b89c68a3b 0x2086098849d09d9) (w 0x14a2413c1d9044d 0xbe429e499b8a36 0x1d6433b84e50c1a 0x1a2448086cd0eda))) (q (q (w 0x18e447b87490e9a 0xb1c32a84530772 0x2a1e32988f8938f 0xfba483c1dd120d) (w 0x28f42744be1858e 0xd5e1ab835c947b 0x246c34485b30586 0x2abe3288aae97df)) (q (w 0x161a5f8c3c307c9 0x273435586a9120e 0x29fe2128a7e9807 0x2a9634489e11549) (w 0x301628683750bc9 0x1b9a130c2610e11 0xa41f246e78772 0x114c31c8b1c980f)))) (q (q (q (w 0x115409b84e8963b 0x2972604c4050936 0x297614a82970aba 0x1d2605c2b510d5) (w 0xb5c2a34c0d8db2 0x1a92608c5cd181f 0x10744a74c138b82 0x2d8c17f494f8786)) (q (w 0x165431f868296c7 0xa4a60bc665182b 0x48260cc013001a 0x12744b34c1b86ca) (w 0x307e0df8168983b 0x7da610c6ed0299 0xd9c1fe41f78cca 0x4c42744c2387f6))) (q (q (w 0x309e02d881a984b 0x1aa2614c2e307fd 0x20da615c6a51756 0x25244374c2d8196) (w 0x2cd63208b34985f 0x1ca2618c3c30836 0x152a619ca5d0aba 0x30d616f851b02f2)) (q (w 0x30ba61bc4bd1309 0xe5c2864c2f8196 0xe5c15883129873 0x24844ee80109877) (w 0x30f625d850a93bb 0x2e3a60cc0111831 0x21fc60c4b8f8b2a 0x30fe0e885f89833))))))))) (q (q (q (q (q (q (q (q (w 0x27723ecc0630fb1 0x277602b82dd1876 0x195a61dc51b0a59 0x2d8e14a829716c6) (w 0x3062581c63f1605 0x1112620c4b30972 0x1aaa621c4b50cd6 0xc42622c36106c6)) (q (w 0xe142f24c47856a 0xf241fd4c4983e2 0x31360f685e49897 0x2924a1c9430d35) (w 0x17ea627c3a100f6 0x1abc0fb4c51871a 0xe342b98c4683ef 0x172c2fa4c4785aa))) (q (q (w 0x15c1b0831298a7 0x15c1934c5587fe 0x316620e8a8e98af 0x316e02a80610525) (w 0xc5a5f8c2b517e1 0x2de460c8ac518ae 0x1ac56b4c5790fe 0x2ecc18d4c5d92da)) (q (w 0xf744ae875b18ba 0x21bc22a812b0c7a 0x20dc05a80b90fae 0x21dc3fa8215016e) (w 0x124462084c70526 0x315c1e483fb16fe 0x135a5d9c2950532 0x2b5c08b815d10e2)))) (q (q (q (w 0xc8443f822301c6 0x8541e583fb064a 0xb7416d852b0526 0xc6c18b8397067e) (w 0xf2c5ee4ad79766 0x15c1498bb3842a 0x312a56bcad700d6 0x2f761cb8c191882)) (q (w 0x25e460c84911895 0x21bc2958455067e 0x30406480270fae 0x2f7443b80e3024a) (w 0xc6c18b837506be 0x222414a8ad700c6 0xa4c0b08ad892f3 0xf2c17182e10a5a))) (q (q (w 0xfec1ff861f0c52 0x257458e888c95af 0x195c442878d0b2a 0x18d42ac8c3317bb) (w 0x149c2a3886f10f6 0x192c30f86290786 0x21dc44883fd082e 0x3104265836d06ce)) (q (w 0x25e4435888915ae 0x1f5c0a287c095af 0x1d8417d8a6d0706 0xa5c32b8795149a) (w 0x49431a8417052a 0x89c10989bc98af 0x5dc0cd819d044a 0x15642b1887b1036))))) (q (q (q (q (w 0x315c0714c5d90fe 0x21bc32283e498af 0x21dc448864b18ae 0x12446208435098a) (w 0x2b5c60c83c907f6 0x22244bc886b18ba 0x2ac40958b3c95af 0x223420b8259156a)) (q (w 0x111c239847f10ee 0x20dc1f287d70922 0x32c32280c507f6 0x25741ed47d78786) (w 0x310632b8b3d8f1a 0x105431a82950532 0x2b5c3eb886f18af 0x25e4435888918ba))) (q (q (w 0x3186553883698bf 0x8c43f7822d02ee 0x1fbe326887b10a2 0x317456b87d718be) (w 0x25e64bc886b1112 0x206c41b80b718b5 0x89256bc231045a 0x5dc62d8c5f842a)) (q (w 0x15642b1887b1036 0x319656b885098c7 0x149a4bcc88912f2 0x187c314852d183e) (w 0x319e1d1831a983f 0x31a643b849d0fe9 0x1274448866d0fe9 0x20dc6178c6b8936)))) (q (q (q (w 0x21cc14a8297045a 0x30be43b885112f2 0x8b4636cc2d10dd 0xa5414c873d07b6) (w 0x80c0e1852a98df 0x834323815f043e 0x8b402d84f1106e 0x8b441b44f190fe)) (q (w 0x12bc278889098e3 0x2144637868907da 0xa6414b89290fea 0x30bc4bc88730c9e) (w 0x66a278c85115ae 0x221c60f4ad782ee 0x29fc06583c70192 0x36c18d4c6f8c8a))) (q (q (w 0x38a637cc6f0a02 0x3241494c7380ae 0x31bc05c8c7318eb 0x1024207886f10d6) (w 0x25e44398c2f09e2 0x18d431b8c6c89e3 0x140a278c88909e2 0xa6459e85038c6a)) (q (w 0x315a4bcc635052a 0x1fbe2a883d10fde 0xfec21a83671831 0xf0c3eb83e507fa) (w 0x1f023ebc4f10aa2 0x21ba59ec0e30292 0x222427887d70fde 0x21dc2098c408faf)))))) (q (q (q (q (q (w 0xa5414c8635184e 0x21ec32685770aa2 0x2dfc63a47ef8ad2 0x1fbc43783c30172) (w 0x222427887d710d6 0x1fbe11788368faf 0x206c60cc23110a1 0x22242788577184f)) (q (w 0x2efc1c287c0985f 0x1e5443b8a4d0292 0x38c31b86571866 0x2e40658c5b106e) (w 0x31b64358c5710de 0x11c0258b3d10ed 0x30b259ecb631866 0x31b440d8b3d0c6e))) (q (q (w 0x22242a88c5710de 0x31a41f64b3d90d6 0x1f0434481490282 0x11c025878b01c6) (w 0x20dc31b8b630cae 0xa5c62b886f0196 0x206c207864f0532 0x154459e88850aea)) (q (w 0x21ac207864f09e2 0x1f5c4398889185e 0x20dc11688508097 0x2224025864709e3) (w 0x21fc4e6832c8097 0x1f5e3f7881a8f83 0x1f5a3f7c15d02c6 0x16642d286470b06)))) (q (q (q (w 0x1fbc295852d1312 0x1f06632851b0f82 0x193443d864b1122 0x15ac61347d79112) (w 0x193443d87d70fdf 0x18fc4b147d79112 0x22243f787c092c7 0x5dc2af881a8f83)) (q (w 0x16542a48657110a 0x1a6444685ab0bfe 0x1e2c3d98a870d36 0x28a424d86890d96) (w 0x1fbe28d8299052e 0x31946198c5d17b9 0x108c437886b0c6a 0x100c3f78873083a))) (q (q (w 0x1f0444887d70096 0x318c62e47ef9112 0x21ac31a8b3d9882 0x21dc213842b10de) (w 0x21fc196826d0fde 0x12c20182950532 0x14b40df88890fae 0x27c23f7c51b0a4e)) (q (w 0x21ac58e8c6518ba 0x100c210842310ee 0x21bc31887d70096 0x1fbc31f888d0c8a) (w 0x2cf443549f19112 0x21cc50d88770856 0x2234437883713e2 0x18c431f86450c8e))))) (q (q (q (q (w 0xa5414c82970fde 0x22443eb804b0806 0x29723f7c8890f82 0x21dc4398a290d1a) (w 0xa6414b8427083a 0x25e4437468d8806 0x15a4442886b0d1a 0x22243f785510ace)) (q (w 0x12c20187c11122 0x1b5c37a468d8fae 0x57c638404d809a 0x1a0a36bc19b10a2) (w 0x18fc33285950d5e 0x156420189788f83 0x5ac31b8c608fdf 0x1db43c5853d0cae))) (q (q (w 0xa6c14b874d0d12 0x14e40e682d092f3 0x1c843c589e10a7a 0x18dc3708c330cae) (w 0x31ac24e883701b2 0xa5c4bc83f307da 0x1c0028299063a 0x89a003c5590536)) (q (w 0x195c0b585ff16ce 0x1db43c587b30a7a 0x126c3a686890d96 0x21dc43980071452) (w 0x1fbc4378427083a 0xa6c14c82970ab2 0xa0c3fa40078806 0x12742d586650d5a)))) (q (q (q (w 0x14e444688910922 0x278458e8a2907da 0x1e343c5895d0d12 0xa6c14c82970cae) (w 0x17a4293431d8c6a 0x188431586a90d5a 0x1fd4141895b0c4e 0xfb44488491093a)) (q (w 0x251414c82971452 0xc742a88553110a 0x21dc439886f0c6a 0x21ac21584230852) (w 0x100c14a8299000e 0x1a3443d87d70096 0x2dcc32b40079112 0xa66035831a8097))) (q (q (w 0xc7623a864107c9 0x1a3623a86b11229 0x2d82370c1770449 0x1c43f80b713ba) (w 0x187c58c821e8e43 0x8345bf85bd186e 0xa405b82928faf 0x21cc43587210fae)) (q (w 0x32c4378409082a 0x2faa390c403000e 0x13c23ebc03b007a 0x302c43747218e42) (w 0x1c8443b8413082e 0x30b2390c889000e 0x1fbe4448851045a 0x89c10981dd0351))))))) (q (q (q (q (q (q (w 0x21fc0bb815d044a 0x214660c88888feb 0x1fd410a8c5b0335 0x206c0bb8549044a) (w 0x206a3fac51b10a2 0x2dc278487390a2 0x1ac07142938526 0x67a43bc42b09e3)) (q (w 0xa4c444487f836a 0x27843c585028527 0x66c2ac816b0a7a 0x8415b802b10d6) (w 0x21bc003829b052e 0x206c444864d0fde 0x1e3fa887b10a2 0xa4c0ba80550dad))) (q (q (w 0x2224428881b000e 0x53c1c2804c800f 0x14e429e8bbf0b62 0x1e2c3ca89e1149a) (w 0x21ec326850316c6 0x15dc2b5888510d6 0xc14b81830aea 0x18d4390829b000a)) (q (w 0x15443f7886f1112 0x2dc2001c873000e 0xa0c1144005897e 0x13607a8242800f) (w 0x3d605b80c70e71 0xffc1fd82e7175d 0x2d406087388527 0x1c860e985d68daf)))) (q (q (q (w 0x1fbe0af820f043d 0x28ec2e281f50be9 0x4ac52247f587ea 0x5a240dc4550e96) (w 0x7340a7402b8056 0x25a2428c5390a7a 0x196c5d8486b8a36 0x15545fc486f88a6)) (q (w 0x4e409887b890e7 0x6a451d8b8690f7 0x1b3622986cc910b 0x42446c23f01f1) (w 0x23524a2c38b072e 0x29d246ac5590aba 0x8e40d44979939a 0x27c634386830386))) (q (q (w 0x2f1250dc64517e1 0x223408e4a458792 0x196c12c89fc911b 0xe0c09784ec93fb) (w 0x56c0fc819894bb 0x10841ff4b1980ba 0x2cf62b5886a963b 0x17524bdc47312f5)) (q (w 0xb3a0efc1df06e2 0x95c5114b63869a 0x41c04f4b7188b6 0x12e417641078146) (w 0x2ebe25d8b1c970f 0x89406381750e5d 0x2032397c20d016e 0x204440a872f0462))))) (q (q (q (q (w 0x20365b9853a8e5f 0x24ae0ba80551255 0x2b4a406c80d0cad 0x2efe4838b7382fa) (w 0x286a3ebc7d701c5 0x26225e2c42508ea 0x146c5ae4bdd82c6 0x2fc619b82fa96bb)) (q (w 0x10025fcc343057d 0x1a52605c6ad0c4a 0x19d260cc65b0936 0xe0c2774c278b22) (w 0x1cbc116880e985b 0x203e2e38c508e5f 0x1cbe40a872f1021 0x3052408c2130441))) (q (q (w 0x11441bf48158d6a 0x30be3578b0286ff 0x1452556c1f31559 0x84c57b4c3386c2) (w 0x30de2ce83f495ef 0x221a620c42312d9 0xea42894c518796 0xa6c0a94c578292)) (q (w 0x3d606580f482a7 0x2f5a14dc41b1435 0x10943d54a1b8846 0x1d0621587408f57) (w 0x982449c6b31125 0x191453f42618c8e 0x2e3e31f8b8e94ff 0x311a3ecc42b0fb1)))) (q (q (q (w 0x191c3f74bd78836 0x244623689108fdf 0x27f24eec42313b9 0x2d6c49d49fd8c76) (w 0x1dce2bd87729277 0x1e3a57fc64f15fd 0x180c575478f8c66 0x1b9e20386e695d7)) (q (w 0x2072552c6551549 0x105c586481d8c7a 0x2ef609e8bbc961b 0x2f225f7c4ab17dd) (w 0x102c4e34bc98c66 0x1fd62b787f4938f 0xeca5edc40f17b5 0x13621d9c3b50642))) (q (q (w 0x14721dac4d50652 0x194c60c44d58462 0x2bfe31a8afe89b3 0x2fba5efc63b17bd) (w 0x221c1fe437986f2 0x114418f4bef958a 0x4c5c94c198892 0x28065808a009727)) (q (w 0x1f52580c6b11429 0xd0c1fa4c4788fa 0x31761d2851498b7 0x185c33b8a5114ed) (w 0x235a528c6390c22 0x14e253bc64f0caa 0x19943174c61858e 0xfcc01a853e98c7)))))) (q (q (q (q (q (w 0x1b240a982c90b5a 0x181c1bc831f0dfe 0x1cbc4f086890c26 0x10544ed850298cb) (w 0x181e30986010c0e 0x276e02a81750335 0x123e32b848f09dd 0x31a6007800b01a5)) (q (w 0x12c636f87550961 0x1d5632a82c707e5 0x3e2635c3c90801 0x3e609081230276) (w 0x257422e874307a9 0x161455e41239202 0x1d0e31086e08b0b 0xc7255ecc330a1d))) (q (q (w 0x6b43b94c338832 0xffa636c5e10bca 0xb6c5604c6f807a 0x1984252869498e3) (w 0x31de278851c98eb 0x1bea63cc42b00b6 0x31ee39784a50956 0x1a0a63ec6b11695)) (q (w 0xcc42744c7f8b46 0x1cbc0754c8189da 0x2b363978acc81d7 0x1b22004c72f0011) (w 0x1cbc36146c98e5e 0x1b1e39786c68d87 0x1be237ec72f0df9 0x1cbc0d046f98e5e)))) (q (q (q (w 0x1bee39786fa8343 0xa72305c60b14d1 0x2e404f83fd0082 0x2cc446087cd00ce) (w 0x1cbe32083e5180e 0x1cbe39783c31181 0x23ba534c41d1181 0x119407e8a690e5e)) (q (w 0x2f0a232c44707a2 0xbd417c853d0aea 0x23a43e683db00ce 0xb4c47b84651162) (w 0x1d440d581e70712 0x1b7437d873b0eea 0xdd42ef83510dbe 0x15f427484ed1902))) (q (q (w 0x784001860d0bfe 0x16542fb42d38392 0x306427542f98af2 0x7a42ef85b30dfa) (w 0x26fa0e4c1c90afa 0x9c0a58389816a 0x6740cf83a702ea 0x724474857905f2)) (q (w 0x1044450806b01c6 0x100c0f085ab09ba 0x301c05c829c8393 0x5d423683c507ca) (w 0x15e417c819d171a 0xbe6474864100d6 0x119602a81750339 0x2e42efc9bf0aea))))) (q (q (q (q (w 0xd9c26b846d180e 0x23041e183fd07f6 0x23a417c88a10816 0xbe6320840309ba) (w 0x19c0bb856b0339 0x7c45fe87cd11ae 0x23bc0e488b105f2 0x16ac098810f0d1e)) (q (w 0xc34c866311f2 0x128c13b869b03c2 0x1c3c14882d305f3 0x1a244f089cf0ec2) (w 0x4c438087070e06 0x278c47c869b11fa 0x9dc25186990cc6 0x244c2b588d685a7))) (q (q (w 0x1c1e2ba88e88e03 0xbe452e47018e02 0x5dc0ca42f98946 0x2ff43e688d700ce) (w 0x1c040f0870703e2 0x1474169821b02aa 0x1a642ff822d0456 0x9dc09884a30c16)) (q (w 0x37c5fa8ac48e03 0x1a2447b88c10796 0x228446b82f90eb2 0x1ac0bb89bf0f9a) (w 0x67c0cb806100ce 0x128c13b88fd03c2 0x6bc37d42f993b6 0xe0c27580970672)))) (q (q (q (w 0x25e023806b1142 0x22c407180c50295 0x43c52e84030822 0x26fa19cc09509ba) (w 0x52c383c0b50182 0x1cee4e2872f81c6 0x1b0a3bac4dd0e5d 0x1cc401b80d50036)) (q (w 0x320451483f107b6 0x1cec3ba8403125a 0x16dc2dc80970672 0x15f425184dd021e) (w 0x2540aa89db0006 0x2560bb8ad28037 0x1f3403381ff033d 0x235c2d6801b11d2))) (q (q (w 0x257436d8761012a 0x1c3c38987150d12 0x1c0417c82910e1a 0x1474169821b02aa) (w 0x23f4098822d0456 0x278c34d85ab0c16 0x128c34c86630bfe 0x8ac28e401b84ee)) (q (w 0x25e21a84d6812b 0xa7a169c56916b9 0xb9c10a82f98192 0x5dc5348beb044a) (w 0xce646088d71162 0x146c0bb856b0a91 0x16ac46b809507e3 0x194425182770d36)))))))) (q (q (q (q (q (q (q (w 0x22c200dc01b0c96 0x1fa42298663818a 0x1b6e31d89fd1482 0xff41fd853317e5) (w 0x22c446083c30672 0x100c45084110816 0x2d8405c88b08673 0xd7c460831b080a)) (q (w 0x1c06035840305aa 0x1c0418c838f0e5d 0x1c06035840309ba 0x111c1da80ad0889) (w 0x13ac5628667079a 0x26ec1ba8b611726 0xed626e8319062e 0x86c0e486150a81))) (q (q (w 0x22c4143863d046a 0x26fc10a80b90446 0x1c041da82c1004e 0x5dc0b788d70ca2) (w 0x67c0ce815502d6 0x1b6c477833900d6 0x2384001868f0806 0x2020e4c1e108ca)) (q (w 0x9c0838345037a 0x108c39d831b013e 0xf6a083c2f307ce 0xa9431e82358772) (w 0xbc418c8315125a 0x137404981071182 0x22143f4410785e6 0x574292852311de)))) (q (q (q (w 0xc54496845308aa 0xbcc22388e10632 0x180c10d43b580d6 0xb544608a290c2e) (w 0x5bc08383b50582 0x67c0ce815502ee 0x27a083c46500d6 0x22142fb808106e2)) (q (w 0xed6190863f0b2a 0x18ec32d8b7b0ce9 0x148e34788ef0d72 0xed4292c5d90bed) (w 0x148c0ae81610b2a 0x67c0ce817702de 0xe043e688e900ce 0xdd408388a114ba))) (q (q (w 0x72427484ed088e 0x128c26e810f0d1e 0x1eb4480895d0da6 0x1d843d7876b1416) (w 0x25414881e10f66 0x1ed438b822d11c2 0x41e09882770036 0x15d4450838111d1)) (q (w 0x14841f241c98aee 0x22c444381950c82 0x3c005805502ea 0x100c45083390822) (w 0x1b6c22388ef0aee 0x41c0e484ed09d6 0xa440f0822d012a 0x1ecc38b89010ec2))))) (q (q (q (q (w 0x9dc00d87b50f5a 0x892005c1310946 0x1a2c442862702de 0x8940b781a88037) (w 0x17da083c6270cd2 0x1bba19cc1bf0366 0x38a1dac14d0d8e 0x18560a2852380ce)) (q (w 0x1b6e37c86f3029d 0x18563f486150f99 0x2caa377c3810bc9 0x1a6a380c49b080a) (w 0x154071472f8936 0x1e1a39dc0c1137e 0x2324009800d0022 0x1ed6364831e8eeb))) (q (q (w 0x2f1a464c1371739 0xfea5aec75d0c06 0xd0462d4b7b8796 0xfd43338486973b) (w 0x7c0cb4bc38d0a 0x103c1f6401f833a 0x27ce31389f2978f 0x2fd6325864d11b5)) (q (w 0x316e31585710a91 0xffa640ca5b0a99 0x14aa641c29305da 0xb0c5e3416582ca) (w 0x9a25e3c64b0956 0x152a0d3c1a3034e 0x1cc2642c17905ce 0x1d3a249c4990926)))) (q (q (q (w 0x1266113887102de 0x21c42a185a502c9 0x1ab20b2c2bb044a 0xa9c3da45a5939a) (w 0x321e2298c248e9f 0x1522644c03d05d5 0x1c7c1674c8b8ace 0x188429442cf8e62)) (q (w 0x323e15f852a991b 0x2432648c61f0801 0x12a4566490d8cb6 0x1bea254c69711f2) (w 0x108c0714c938b1a 0xb1c17d4c9580d6 0x14a40158526992f 0x2dc063872c8057))) (q (q (w 0x326602d851c8e5b 0x326e06080b5053d 0x301a619c3c31865 0x301e23a86410786) (w 0x211a64ec9e507f5 0x10ac4944847845a 0x93437e4c9f80d6 0x1a418c4ca1848e)) (q (w 0xb1c5674ca38846 0x32961b988fc959f 0xff2653c9e50801 0x27845674ca98086) (w 0x9b41484acf8d12 0x32b602182ec9957 0x1bea0c5c18b144d 0x10142744a278b62)))))) (q (q (q (q (q (w 0x196c33a4caf88a6 0x1b1e36386f49963 0x102c37ac49b09c9 0x2b241764cb38702) (w 0x2aba65bc62d196b 0xa4a65cc651141e 0x3182149c14315ce 0x32e43d786130ed6)) (q (w 0xb1c2d68651155e 0x32ee02082ec9973 0x2f6a65ec5751931 0x16dc34a4bdb8936) (w 0x6843b84cbf893e 0x2dbe1388b6e8343 0x1782660c65b155d 0x13ba0d6c5e5035a))) (q (q (w 0x78c37d4cc388a2 0x2b7656e8a3283c7 0x48a396c1750e59 0x1cb411241238772) (w 0x89c0b5853e8e5b 0x14ea663c5ad198b 0x16b45578cc98c1a 0x83439684d49997)) (q (w 0x2384430884711c2 0x211e31684008e5b 0x1792430c63f0a51 0x31f2470c359069e) (w 0x1ac45454c7d8986 0x1bdc3a98462999b 0xdac04282f08ea7 0xfb2667c3150146)))) (q (q (q (w 0x8dc0a84b6396c6 0x8de3a8846282a3 0x118e34586590d29 0x1bec3b8865f184d) (w 0x1b7411b844b0dba 0x1d462d68c6c846f 0x179a613c5e111b9 0x256c4274cd183e2)) (q (w 0x31f44274cd38fe2 0x33563f8884d1082 0x2c92101c72d0405 0x1ac460b4b258b2a) (w 0x2104426884f1092 0x33662b48b6499af 0x112c37d8249046d 0xaa416187b4846f))) (q (q (w 0x2bb60f68aec8587 0x1fb266dc0c30fa9 0x406c4cdd8186 0xc60c82ab0dc6) (w 0x20d2000c449066a 0x28dc5fd40d999b6 0x5fc2a542ab9996 0x216c22a8cda8dc7)) (q (w 0x88a66dc05b09aa 0x20d25b3c65916ce 0x336e57f84d519b6 0x337e0a181490f71) (w 0x1d4a670ca6f12a9 0x299c34d866106aa 0x3396042804499c7 0x1a540a883550dfd))))) (q (q (q (q (w 0x5465ab86110c16 0x2b0a5abc22f19b5 0x1e1266dc5670b82 0x1cb44e6415382a6) (w 0x24f631f893c8f0b 0x27362ca85730a55 0x1be2623cc4710b5 0x2372137c26f04e6)) (q (w 0x1f0442442738f82 0xb0a37cc84f109a 0x26b2161c2a70592 0x6ec5938a150472) (w 0x1cb43328b03139a 0x339e0a187ce935b 0x216a674c6b510b5 0x33b64348ceb8d62))) (q (q (w 0x322a677cb4b0fe5 0x2392645c51b0b82 0x1b02678c8dd16ee 0x2122360c0e701aa) (w 0x54a679c8410d6a 0x33c20a9c6910b5a 0xda42f946918e5a 0x33d6311852699e3)) (q (w 0x5a267bc5670a4d 0x19643524cf98b46 0x33de28d8cf699f7 0x210c49288490c7e) (w 0x6a639681a899fb 0x27ba485c72d1215 0x1cb419649ef8e5a 0x28ee3968a3a865b)))) (q (q (q (w 0x26f250cc72d1431 0x1cb450e49bd8e5a 0x1cfe396873e943b 0x9ea438c72d10e1) (w 0x1cb4006427b8e5a 0x463968010801b 0x214a009c72d0025 0x1cb45bb48538e5a)) (q (w 0x2de63968b7896ef 0x2772601c72d1805 0x1cb44f849dd8e5a 0x25e6396897893e3) (w 0x25123fac72d0fe9 0x1cb444249458e5a 0x2e4e3968b92910b 0x169200dc72d0035))) (q (q (w 0x1cb464045a58e5a 0x296e3968a5a9903 0x41a24cc72d0931 0x1cb40b241078e5a) (w 0x1cb60c18b5682cb 0x1e22339c67311c5 0x19b43f64b57801a 0x17042a34cff8f9e)) (q (w 0x241c2d24d018ad2 0x210406187e0920f 0x55c3c286a89a07 0x2aa0abc6b10cca) (w 0x15bc5b240ab81ce 0x1ac2bc8c6681cf 0x4c0088b5696cb 0x5742cc852898cf))))))) (q (q (q (q (q (q (w 0x1472683c5751a0b 0x16642954d098e5a 0x1262685c57502ba 0x189c3544d0d8506) (w 0x67a687c28312b6 0x67a688c2bf00c2 0x258418b4d1382ba 0xa1614281a89a2b)) (q (w 0x2236046888d0241 0x19ea428cb5110a1 0x8b44274d1784a2 0x30ee2b58c3a9a33) (w 0x346e215806b10e9 0x34762ba85950a55 0x24a2164c2c907e5 0x10ac5b24d1f80d6))) (q (q (w 0x241e332890696cb 0x1f824d6c6af1359 0x1eda4ebc9d719ce 0x1ee2673c13b0282) (w 0x1ee667387cf028a 0x11f449eca3b1279 0x1ac454582810d62 0x241e4838a1c9a43)) (q (w 0x994691c15f14ad 0x30c67f42658c86 0x349657f849d08aa 0x349e0af85770335) (w 0x34a6323815f1875 0x5641014d2b854a 0x295c13189069a5b 0x340c23088cf0c86)))) (q (q (q (w 0x124439688251a5a 0x241e1068d2515fe 0x1cb43e882610405 0x12663c284989a07) (w 0x2dc06389af0029 0x2bfc2308d030186 0x55c4184d03841a 0x26bc3b14d258e5a)) (q (w 0x34940ab80b7018e 0x124410689071a06 0x24f20abcaff088e 0x5dc0ef49078d62) (w 0x1ef409e82270242 0x21242d585e503e2 0x1e4c35786ad0f02 0x1f4c5a582830cca))) (q (q (w 0x1fc442688350cae 0x1274229845509be 0x1244204864f0c6a 0x55c396881715fe) (w 0xb0459e8878927b 0x57458b81949a4b 0x8943c286210c56 0xa940ba8055044e)) (q (w 0x2d406083db0f12 0x195c3c6895d1a5b 0x18d41dc84610fa6 0x205c57f84090c9e) (w 0x241a697c1570e5a 0x1ac433286a90502 0xa0431f89f0920f 0x34c633286b10d52))))) (q (q (q (q (w 0x24f44208d2f109a 0x2bfc223849102ae 0x24f611689d282af 0x6a2697c22d10b5) (w 0x664699c1f503f6 0x4ec3f94d358af2 0x1d5c14189b09a6f 0x2d406088190fe6)) (q (w 0x1cb41168d398faa 0x55c24e8aff08aa 0x175419480f89a77 0x34bc0ab40f983be) (w 0x1bac0a64d3b9a76 0x34f60a387d48dd7 0xb1c69fcb3d10b9 0xb0463c88551a83))) (q (q (w 0x1b0c15488549a87 0xfcc06a80d718f2 0x257434483db1a86 0x18d41dc878d0f16) (w 0x351600184090c9e 0x351e4be84f110a9 0x193c31a8d450cad 0x1cb440c8d390812)) (q (w 0x10c422e87311a7a 0x34e4256800315fe 0x1f5222ecd3b0e5a 0x124422e8867120e) (w 0x117669d8aff088e 0x1172164c0d70591 0x219a22ec157045a 0x118422384911a62)))) (q (q (q (w 0x8b469d8aff08ba 0x191c691415782ae 0x9fc13c81a888bb 0x1fb4061884e9a47) (w 0x34c60ab8aff08c2 0x34e64bf84f11149 0x1d541608b3d11b5 0xaa436180d507e6)) (q (w 0x193c20482c91122 0x8b443442c98772 0x34c60ab8d310d87 0x21a422a8cdd1a31) (w 0x349a69dcaff02ae 0x1ac05b876702ea 0x25741ed82c9114a 0x102431a83b90f1a))) (q (q (w 0x202c164c72d1066 0xb2432b4d278cae 0x193c31a87310962 0x34ec44884310812) (w 0x31c57f8cdd08be 0x9fc50e42c982ae 0x5ac22e82270963 0x12b4405804b0a7e)) (q (w 0x193c31a835306b2 0x83437088db0812 0xb221a9c72d1066 0x193c31a835315de) (w 0x55c69888f30812 0x55e0ab88691a32 0x23444bf8d1f1149 0xd4e2bc83148593)))))) (q (q (q (q (q (w 0xb0417a885500d6 0x1a921acc375054a 0x12b6178836706d2 0x2a2c53a836d09a5) (w 0x202e2388b3889a7 0x1efa452c59d1215 0x4940a284ed070e 0x6fc0dc819492ff)) (q (w 0x5d411286210d16 0x99c06080b50eae 0x15405a87569a3f 0x199424c8d1f00c2) (w 0x115440c88670faa 0x1cb457f844708a6 0x1fac061884c9a3f 0x1f4641687d09a63))) (q (q (w 0x2992416c6af1149 0x1e240ba82250c42 0x126413380c1016a 0x295a132c66504ca) (w 0x80c321826302b2 0x1f4413287d3114b 0x4400a42659a62 0x9923e8c00d0026)) (q (w 0x115422984470e5a 0x7ec689426595fe 0x5dc2688bd294cb 0x256c4ab8d0f0c4e) (w 0x6ec1fa4bd38506 0x15e40fd859d033e 0x8b41324d138d5e 0x34ac2e942659a3e)))) (q (q (q (w 0x8344d745d387da 0x18405b87989a3f 0x34b2695c05500ce 0x1f4c696c8170772) (w 0x257457f84611a06 0x193c31a86570f1a 0x233a681c72d0812 0x20963968825114a)) (q (w 0x229655381750ec5 0x190c358873f1319 0x342405b80c7114a 0x340c57f8825088e) (w 0xb0c1ed473f84ca 0x102431a83b90587 0x17543524825889a 0xc4c2b884f70716))) (q (q (w 0x38c1ed82a5062e 0x209441d806b0856 0xfb41608d2d0fa6 0x1e343c5895d0d12) (w 0x193c31a83b90cae 0x12640d180030812 0x335a452c72d102e 0x335406a88a50bb6)) (q (w 0x210442686b10cca 0x2bfc223873f15ea 0x1cfe0ab82651a06 0x1a2a055c2090155) (w 0x229631f85a304ce 0x335639f82651a5d 0x1b8266bc2c11a81 0x350c1f64d03842a))))) (q (q (q (q (w 0x218c5f3878b0d12 0xee41ed82a51a16 0x34b6204864f0c6a 0x218c42e8a8501cd) (w 0xfb45f382c1058e 0x1cf44ae86890f1a 0x193c31a83b91a5a 0x34f440c88550812)) (q (w 0x206424c8d4705e6 0x55c588872d1a7a 0x1262073ccd504ca 0x12d459c890b0b4e) (w 0x311c3ea8907097e 0x311e40c886719d6 0x18fc2d185010d05 0x126433289610632))) (q (q (w 0x34b6215806b05e6 0x2a1413d857113d9 0x1ac6348d2d095a 0x52439683e707a2) (w 0x18fc63f4d2d8cca 0x2ce269dc3d9088e 0x153c23484790b9a 0x1d0c113862b13e2)) (q (w 0xb1c42e8a850dc2 0x1cf434483ed0582 0x34b442a8d3b9a76 0x199467584990346) (w 0x193c31a83b910ce 0x34b639688190812 0x351c3328ceb1a75 0x34b424c81a310ce)))) (q (q (q (w 0xee462380fd1032 0x1cb4204864f0c6a 0x864132815701ce 0x228a073ccd50e7e) (w 0x8b4073426590ee 0x1cfe43480e78e7e 0x1fb2623c45315fd 0x15dc2324cd588aa)) (q (w 0x34b610686e099d7 0x1cc266ec45519b9 0xee41f682cb1a4e 0x2244204864f0c6a) (w 0x31c1648d2d11b6 0x51c3f6845f089a 0x234439688331a72 0x2bfc073815719ba))) (q (q (w 0x1024327863515de 0xb2416389a28593 0x18d41dc8d2d11b6 0x20cc0ab84090c9e) (w 0x20820abc72d01ce 0x600085771502 0x3462164c57110d5 0x39e073873f02ae)) (q (w 0x55e3c1857112d1 0x2ec06689af0ead 0x342458887d5041a 0x9fc11340bb906a) (w 0x117450e80cd82de 0x117e07384af0fe6 0x26c43ab80ad023d 0x295c53e81591a46)))))))))) (q (w 0x117c433473f841a 0x2ee41a80bb1a12 0x117e073840919c1 0x26c2419c2430351) (w 0x1d5c321873f0962 0x258c0b7018e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1186320349902764293398745758768351562615180806172361563977552775798790),(1,67),(2,9445881522748665897167),(3,140199679279263),(4,1769950938648330244),(5,4685909879624235917343),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(13,626471413061253009553180926109),(15,1044931881915957381),(21,73753182904654541010337960),(28,12027664488512367419431),(37,13245307245357341409368),(38,75564874335441879278280851),(45,1843241),(47,515043811359123902082040602744),(54,38388006850642804872568861),(67,72845455265533977341075596),(71,549707644132965457774102315142),(74,11274821685),(75,9371954918371362455710),(85,130869245478019521155612691),(93,299613529878632471329365295156),(102,11745435807),(104,9298118379385845235836),(108,4295393308),(110,9445872497403912102053),(115,4649124500410815144021),(117,386578382959305069783817540949021254983697),(122,12147802196),(123,102265387204763),(124,4868370109736605151514842136567954),(129,8302039248048467902494),(131,139105066647721),(145,1032479776197398126353835532365),(166,1315075283132653572),(167,1324083581899038726),(168,519972560543184150873436675830501664514066),(169,68629589690348594783829128449303920690),(171,559609653585099361169783685222),(178,9408879921819091878021),(182,1459212463857246212),(197,1062957276078612647),(208,1643872141999194156),(211,103915929854108),(212,12483674284),(214,13577312605488242360365),(228,1049431629963731025),(235,122057536045215),(239,131957436235919),(241,18777495598732707710884520403124232236),(251,1148557009375060127),(254,77380144857966262831390865),(257,17114243244),(258,1080968925809049744),(261,108203214755541699263078479),(282,12544308436063620866116),(283,2329486768818076099167292585872298860717289813557358460956),(293,14020088509750529450013),(304,12148121757),(306,9298172415985243357256),(309,2576145825245690521095919175467039),(311,14610298723676822274079),(313,1148557007965257835),(317,1148550411634155656),(322,1148522920823586975),(324,38388006895679902000398401),(329,8523409194030259167391),(332,8560262142083443753129),(333,120960709206217),(334,108311694327940),(335,109411205955716),(336,116008275722372),(337,124804368744580),(341,945894393560890520941710073950),(342,12027736550504854511622),(351,954875284611965060),(353,3791284592382553828426327265601043001600655378),(356,127007083511977),(359,2150187984958800258232302042628102),(360,13503584177088541343790),(361,130857387614409),(372,1035945575865450695),(373,963883583378350214),(374,1035941177416278150),(375,1035945575462789254),(376,1035945575865442438),(380,117111344218246),(398,9335065929974743187652),(399,15053020595190753755202),(401,112709740839044),(403,113809252466820),(405,120406322233476),(406,15503704236),(412,8892402627796626940069),(425,72845455382648460856860808),(427,562209947727087625842204203496954823041094),(428,8892091796400015712320),(429,968384434159108228),(430,124825649582289029129879566),(441,1359935),(444,124826276857160326758129737),(445,123314603042287727034376258),(447,106389641527145573804253216),(452,86320656449656),(473,1080987069898621072),(474,19948899517284195091136516),(487,981902380739747986),(491,1531274456747122756),(495,287231408959931151598462992416),(503,12617996333166656798742),(504,15973802153),(506,1153060608667254972),(558,12617949353),(559,448172077617760121254318891093),(561,63475768852545530715811022044098576478),(562,127555161366663),(580,1135030266232471708),(583,2454463750953809599533818548191264),(585,119687567288493311217205314),(587,106389051204313617334009887),(588,17114169513),(596,4259615217133407037068699517697311712884391967),(598,77380661420840224095264902),(600,76472749260238474366410816),(617,633902378470176560832933511326),(618,11275280449),(620,14093884498193632993367),(632,118760746066080),(641,13872496543862660702281),(652,38386973832974677473402909),(654,1376296),(655,76473782561672966145056988),(657,118758598508689),(658,5152328797761643523430703074508974),(661,129757942939812),(664,1071984270166614182),(688,812120101642945084477399400456),(705,76171182140357687318487176),(706,1148549312122667180),(707,140204578291884),(712,1639371844329504812),(713,1639378441399271468),(722,1148555359906676908),(724,1135039063399170220),(734,1148541614467653767),(735,1139538264241840292),(745,465536355159267857018928342752370360885312),(746,1080995317645164718),(747,1144046262788145326),(748,1144045712428351662),(751,8892123369980952608888),(771,4464580494630958309449),(773,1720444882952634419),(778,972870436297867280),(780,126035018231867610875183154),(781,9408812373322977894598),(782,124807187701924),(817,10537074772),(822,17114243231),(823,9003029041897000100018),(825,1711506404651393116),(836,3383639),(838,1148557009039925461),(840,9335052399928568316011),(845,1720444884026638398),(846,1589840494832894014),(863,277331515939624790701357154348),(864,129660504256460463764906003),(865,139646433435701),(866,11400650838089365364796),(867,1328598175166021636),(868,1842008532686258180),(869,3514711),(870,1032479775975951629076266516540),(871,15532680978203658592338),(872,38387674854289324141879366),(873,3547445),(874,14020097521899197530204),(875,116558769733716),(877,32038674249289998237229062),(878,14352044320389790793794),(879,14499618272979467206722),(880,15503605929),(881,1044962122311188615),(882,3416349),(883,314470925933311842184455307286),(884,3547421),(885,1747420847360221188),(886,3252517),(887,111225344864159682557190192),(889,3252519),(890,106390158035981836896362576),(891,14794766178158820032578),(892,8117378109642684366900),(893,262470492037476332793191841836),(894,1842030525603495980),(895,14942340130748496445506),(896,314471832406338143370275700768),(897,3416373),(898,8191210155471317229725),(899,10537189496),(900,134153036538029),(907,3547457),(908,3187015),(910,3219781),(911,3252551),(912,1144046262788145329),(915,2576145825245727513670405222178824),(916,12138502600934768312408),(918,544992735355641897),(919,14093884489946423287870),(920,14610298737421724516418),(921,80273342496875),(922,756685010740740136),(923,900800198816596040),(924,954843394345042004),(925,7969754636151019421816),(928,1085494518890438791),(929,16443564201),(931,102762974748766128537485341),(933,102762273731957281459183645),(935,17614096571487847391846150224063021060),(936,500916748117353100495127143215725992837186),(937,2515281263158786803703400460992540),(938,103366958002694580072947734),(939,80273342496832),(943,3023201),(944,3514721),(945,1134987379439861884),(947,1143994578694602878),(948,314474552157368362210888507414),(949,3449191),(950,3481959),(953,37480722203628425615786028),(954,1008926177124515936),(955,1080944183911415920),(956,963850593599782998),(959,113643491687329514750935113),(960,3481969),(961,1035908187637710950),(962,17114325164),(963,1008886589873487968),(964,810728206269186100),(967,103065538353158300222816316),(968,1556667),(972,657604719426961424),(973,314473646569853334957396074527),(975,1153061709319389359),(976,36574286151890077655572502),(980,3137877),(981,1085491219550249096),(986,262470492037476332790507159556),(988,88512699531280),(989,37783396443445744883957789),(992,140204713058524),(993,119860593524856),(1000,981897982155915292),(1003,118761685516423),(1004,132506252288133),(1015,103366643851433),(1018,633901773564598946092073427101),(1019,711649014467035166),(1029,9335047910078071152704),(1030,2454463750954030991993948439511078),(1031,77380661380308926490812592),(1032,12752216230),(1033,633901773564526875850967425180),(1034,1139548160853287132),(1037,240188780625134525140777033757),(1038,2535556242401824443232662807896093),(1039,29319661241973536102719517),(1040,106389051190802268360810527),(1041,2454458795566616722231602266636319),(1042,462804125736078258294424133771056445104146),(1043,16040575151),(1045,69521536635570077950345353),(1046,9408979020803512574109),(1049,75564874335436931207626906),(1052,9445818464106941522125),(1059,122060220711091),(1064,7261830582517546880698291272876055),(1065,1148541615004549255),(1072,1139540463667921060),(1077,127558852591785),(1078,77380587633871627382128813),(1079,2576175540340953888138649257287712),(1080,17114218668),(1081,108203214796074095909396553),(1082,72846082639502610793832584),(1083,123708548391072),(1084,8486403092793753395252),(1085,711647912471830561),(1086,8855473082259450224692),(1087,8560140525649903517832),(1088,12618117933655130808342),(1089,810733703222796349),(1090,76473561164703735578198173),(1091,116009819324548),(1093,6567833611745679736967),(1094,549711271537550549223010877575),(1095,77380144799411771899838671),(1097,9408924968811891458255),(1098,109956800512052),(1099,1040445326731427912),(1106,1139548159443574941),(1107,1008923978503233625),(1108,1556661),(1115,119303454769224),(1118,981902380337037398),(1124,106390084249006641569603613),(1130,1080990362527146057),(1136,13577312602189103489072),(1139,1144034165945630846),(1146,954873080286290009),(1147,103366958043230825345597513),(1148,14093884498194169839678),(1149,9408924972107674493094),(1150,1720444882952806462),(1151,15503605895),(1152,3416445),(1153,14056855885013754445856),(1154,2535603292888878138225496202870816),(1155,9408979012007554154653),(1156,1482927),(1157,9445881522748330311837),(1158,115457101809206640602046526),(1159,1153061708313116883),(1160,1153060609002791125),(1161,2576145825245948775514051426254880),(1162,9445881522748330311893),(1163,123709488251039),(1164,1044962122310688903),(1165,3383679),(1166,3137917),(1167,314474553190408551085539557407),(1168,123709488226505),(1169,119858781192347),(1170,1067452076055724084),(1171,1085495067304034468),(1172,123709554942088),(1173,127555496910983),(1174,119305065365576),(1175,119305065463880),(1176,977380080823631924),(1177,3137913),(1178,77380144799408473029337248),(1179,35062649212482430412857366),(1180,12580972226334580670496),(1181,8117134914162489196608),(1182,725165859790389301),(1183,12654903335411560087584),(1184,3137889),(1185,314470019017617729175188652064),(1186,1013429776953188487),(1187,2393611563733015098010213064163396),(1188,4464535452037144952900),(1189,123705863634974),(1190,1044959372659728548),(1191,140202162692255),(1192,65288635654557348558962718),(1193,972852292745691166),(1194,38388007003775639510253630),(1195,17114120351),(1196,9445818460806795862192),(1197,17114218655),(1198,3416405),(1199,13023923784179159572562),(1200,128097936998440),(1201,1139543212446990532),(1202,9003074081740625051817),(1203,2393564522011669832017055712854048),(1204,1044962122311188649),(1205,14130642861308592652320),(1206,1040450275608510665),(1207,3449173),(1208,2793757),(1209,118759202488455),(1210,7748727257969557929808502066823230),(1211,9335178535360469410012),(1212,1153061709319880876),(1213,73752777004220180550230217),(1214,119303454654528),(1215,871558452713933801588580352064),(1216,977367987001032734),(1217,9445881522748867313852),(1218,999917878962102407),(1219,9408812373322373521543),(1220,1139538264241578148),(1221,98964167098409),(1222,9408979022453115945148),(1223,19608202266205466020106811986078670880),(1224,972852290597928988),(1225,3121511),(1226,5637570588),(1227,999886538988011662),(1228,977366887489404956),(1229,1099008067021627556),(1230,11946500231),(1231,15975173135897138167840),(1232,1153060609002799292),(1234,139104663568468),(1235,139104663273524),(1236,139646433132596),(1237,131948912214068),(1238,9408979020803647021252),(1239,11946762375),(1240,12752068743),(1241,1556627),(1242,891805644482478215),(1243,9445872513898734067869),(1244,17046626391),(1245,8560262140434176327816),(1246,105015844151461),(1247,80273342496888),(1248,9445872508950931939516),(1249,9445872508949925167261),(1250,119305065381960),(1251,2535556245424471096730552237522982),(1252,1040442028197224580),(1253,12752117929),(1254,1139543210366369956),(1255,3514709),(1256,118761685827763),(1257,88521222914112),(1258,20106967047813608239390048746373120029),(1259,88517128732700),(1260,3449209),(1261,127554691563655),(1262,123709488177287),(1263,1013428677844189343),(1264,3383655),(1265,14093884494344469831742),(1266,1728678),(1267,77380587521269540660576461),(1268,1148557008301629628),(1269,1144045712428294318),(1270,77077876482516023896047752),(1271,77379554463061318557016224),(1272,77380587633871626241040558),(1273,1153060608667254963),(1274,8892375573760652378248),(1275,77380587593332631719485609),(1276,77380144857947019029061768),(1277,3121529),(1278,14020097521897922011165),(1279,14020520860264573075516),(1280,1035937876733272169),(1281,9003002018649834406093),(1282,40201395737691835641364533),(1283,1044959372659425413),(1284,99139185693987379016704070),(1285,3449175),(1286,3137879),(1287,115759001083088888255889478),(1288,3449161),(1289,2109610787560398836092710112460808),(1290,1153061709319880926),(1291,127243279833567804797796360),(1292,76171329727821077353693380),(1293,127008023060627),(1294,139100905971886),(1295,1148548761762906291),(1296,15385147574505182036028),(1297,2535603292888472296343975930331168),(1298,2535603292888472287334577115463712),(1299,18777597050402363529304283675741339692),(1300,103367843486943064869191750),(1301,2793801),(1302,106691983639995675218427972),(1303,1139531116677685405),(1304,9335151507164628623556),(1305,14093884496544566927422),(1306,9335151503865355395219),(1307,516135),(1308,314474552120375782775898505247),(1309,139100905914525),(1310,2576168112700238546999185020272672),(1311,2454463750954141690464541191045137),(1312,14020097521899197399100),(1313,2535588435190149223542019976560672),(1314,1148538315999994054),(1315,37783433354950490037330002),(1316,9445818464106941382829),(1317,314466089824209518745889587232),(1318,3514697),(1319,106389641527148872540094481),(1320,37782326460230224746799133),(1321,940937193163764738970788470844),(1322,140203907670185),(1323,134153036538020),(1324,6641476438213530296372),(1325,1040433780048076967),(1326,106389051217824415410806801),(1327,14020088509750529646652),(1328,9408830389920510238877),(1329,6641530481409864146996),(1330,1085495065156329608),(1331,14093884496545103724606),(1332,119311306784854),(1333,841834289141892124979080306756),(1334,106389936675054051691593757),(1335,1482815),(1336,69273527943198),(1337,1071984270166704294),(1338,1153061709319880894),(1339,15436013655),(1340,1148555359906676895),(1341,62870636653085369849487502),(1343,1013430876733325513),(1345,1126034062429560979),(1346,127004800712744),(1347,14093884498192559169598),(1348,8892267485169968095374),(1349,1153061709319749822),(1350,954816452953907229),(1351,122060287959253),(1352,948300457841202021045948170271),(1353,113260906021007),(1354,96718234826099057001496593),(1355,702630265642000437),(1356,13577871053491706593328),(1357,14093884498192089227295),(1358,309521886338902319565160202300),(1359,37783433260371048564957213),(1360,113260906135695),(1361,108203214782563847118676038),(1362,1022571721747150195846537592854),(1363,1482918),(1364,314474553190390535588659298333),(1365,38388006855146405641027613),(1366,62870599741582824055120008),(1367,14093884496544566927454),(1368,38388007003775639376035900),(1369,102763306749625409194074141),(1370,2535600813381616266737337235669021),(1371,3137895),(1372,139650795937950),(1373,127558852591782),(1374,9445746396616225054880),(1375,8302007728900404797638),(1376,1013430327178879174),(1377,130857454854342),(1378,118761685827731),(1379,12654988902704968540242),(1380,13356122247),(1381,1144046262788087982),(1382,314470321470415540720478142508),(1383,8376927351593283010995480424947750),(1384,103669226351078687398985736),(1385,130857454854310),(1386,3088753),(1387,1044962118485704840),(1388,126457998540934),(1389,118758464290951),(1390,63477898215840277688793395428265082942),(1391,114852565098911130903347229),(1392,77380587521266241387438240),(1393,1040455769877504071),(1394,1458215),(1395,14496825477),(1396,127005539819679),(1397,37783396443447944108728380),(1398,13577312603838974795817),(1400,314472436869243447634991497248),(1401,6937153573139071003343433555918921),(1402,4464580491881843695638),(1403,9224227824150619873437),(1404,14130498728526183006240),(1405,123709958054101),(1406,96718751334932020552007711),(1407,544992735691202645),(1408,1148557009174143198),(1409,1153060609606951100),(1410,123709487841416),(1411,8855473099851636269140),(1412,8855401035659521876039),(1413,846786653983331405525146026057),(1414,299617157098894243277373513760),(1415,11946737727),(1416,4612231011162743545885),(1417,1148541614534877382),(1418,1148541614534877394),(1419,9003029029250066129060),(1420,8560068465856640852101),(1421,9335151509363249086587),(1422,123709958054086),(1423,14093884496542821785631),(1424,111225861386506744800010288),(1425,8053497897),(1426,9445872508950126600368),(1427,9445881516150320775340),(1428,106390158035981287140532256),(1429,2576153251072795879985242326941728),(1430,9408843898520101027960),(1431,9445872510600199241915),(1432,887303695062114436),(1433,65289669037080275546341511),(1434,9335025395928628043977),(1435,1004420928095117432),(1436,119860593524800),(1437,62870636594536924620849285),(1438,15503769769),(1439,13577871053491706593360),(1440,972895730905170079),(1441,14020088509750529499195),(1442,1040453574143418569),(1443,122060220833993),(1444,1148557009375576286),(1445,1153061709319749791),(1446,1139542110049312935),(1447,1004420922859847710),(1448,108203214755541699262603271),(1449,59490092511740755843565005894603890720),(1450,77380661380308928101482672),(1451,65894058146388948185825332),(1452,14093884495993535733819),(1453,1157494381789184064),(1454,13023946316472021352531),(1455,7748752016770491319457928652120096),(1456,108312969494662),(1457,465560446382248954751632400465231891464198),(1458,1085491218744901801),(1459,14094442973685626093662),(1460,118761685827679),(1461,122060287959219),(1462,118761684983879),(1463,14093884494345342033979),(1464,2535603292888472296341775363342365),(1465,130857454854319),(1466,77380661434358721370620077),(1467,1148557009375445173),(1468,8043748802220925706372),(1469,122060287959187),(1470,1085495069049110703),(1471,972895731106521223),(1472,118761685950662),(1473,122060220833990),(1474,1139532215585316984),(1475,69521536667095274670841990),(1476,1139548708260118648),(1477,72846304000439192561197192),(1478,1085487370991116408),(1479,1153060609002537147),(1480,122060220711059),(1481,981897982156251301),(1482,122408425186410819356295234),(1483,119688342092277903713206338),(1484,12987503176741796118560),(1485,8855446076609772716231),(1486,1153060606586691772),(1487,1153061708312854651),(1488,1040450275608510599),(1489,70125667467949770584162437),(1490,72846340893919642727358599),(1491,8560262142083443769477),(1492,287231409033736143941413781536),(1493,1080995317645164735),(1494,77380661434356521609445582),(1495,140202833797318),(1496,2576168112700718175857000131002400),(1497,972895730502271123),(1498,14093884498194169970782),(1499,9445881522748665798861),(1500,53198639737299335484866695),(1501,1144046262788169902),(1502,515036254945552998896938057792),(1503,127558852427951),(1504,106389051190798420002734111),(1505,5192923329947888899567644306800796),(1506,1139534415213011145),(1507,103367843595028905834700873),(1508,2535600813381616266739538607964192),(1509,1801456345166266374),(1510,106389936675054051691864093),(1511,77379554490087314904653984),(1512,67102983767833649421090950),(1513,9445881515597343563935),(1514,1728702),(1515,1085485721992159433),(1516,14130777986341454708796),(1517,38388007003775089955758153),(1518,1139538264241643693),(1519,314474553264218049226603929629),(1520,103366958029716727928528918),(1521,309514329740854972839673200669),(1522,131404995559591),(1523,113643491687329515422023753),(1524,2576153251072795861969193006268445),(1525,118761685827750),(1526,950370032092782724),(1527,972895730300952708),(1528,812121612837113087063264665670),(1529,1035950523265114246),(1530,139653412757623),(1531,118757927297159),(1532,1067469673342738564),(1533,14093884491596093440062),(1534,115457101755155197662339103),(1535,2292184663456931934276724996833312),(1536,972895730502000735),(1537,1153061707239014572),(1538,61149051897978828111922237476950573104),(1539,9335065929974877429893),(1540,106390158035979087915786269),(1541,9408911456363406213310),(1542,14315015698960621871108),(1543,8781695141208057831625),(1544,9408884439714182586569),(1545,9445881521099398504670),(1546,1153060609606951132),(1547,1153061709319905500),(1548,123314344747336099095494722),(1549,8191295734861366821023),(1550,2393564521407059343750802237030431),(1551,8560239617486827618436),(1552,1787953244006555652),(1553,118761685926095),(1554,106389051217826615440973855),(1555,111230030337156604477898832),(1556,999917878962151559),(1557,77380661420845722727334094),(1558,106389051208817216156074001),(1559,1148557009979580604),(1560,1139528917520589001),(1561,1139534415213011140),(1562,1044962120633229447),(1563,9445872508950931800237),(1564,68010268698602297154412704),(1565,1099005315826131108),(1566,77380661308244735987212496),(1567,77380144857966262831538351),(1568,127008023134409),(1569,9408852908469007302810),(1570,1153061706366836926),(1571,4612231011163414650965),(1572,111225344864159680946511889),(1573,122060489294039),(1574,111225344864159681416273961),(1575,72845344589573134576918664),(1576,118211661340804),(1577,77380144848956864486310063),(1578,65289927291497307614773383),(1579,9445818456959444779153),(1580,14899929301),(1581,8781690621112601616550),(1582,77379554481080115246923921),(1583,1360019),(1584,886400735498763035597200875593),(1585,9408979022453182972082),(1586,309054892152826122236118433750965093536233304535220228),(1587,981897982156111924),(1588,116560313417863),(1589,122060489285830),(1590,61147003104704681136571173945312116802),(1591,999917878961578119),(1592,8523409192380991725769),(1593,118760745992327),(1594,14093884494345342246999),(1595,118760745992232),(1596,15101141152),(1597,2576128491667288936085707345477676),(1598,140204712927391),(1599,9445872513900345000109),(1600,71939646596761015184359593),(1601,67103352950438944727679108),(1602,8560329705974398263431),(1603,871547570167862407739535269919),(1604,963883583378350217),(1605,140203907670182),(1606,1062977070576328868),(1607,71335183601388607151308932),(1608,134705074331846),(1609,20771479616327491572077834781940203566),(1610,118210990252192),(1611,812120101642945084477869203524),(1612,1843368),(1613,13355950214),(1614,122060287959206),(1615,123708548391071),(1616,15089914069593136472110),(1617,8560257638483816398993),(1618,1720466325644230739),(1619,122060220711078),(1620,972895731106242695),(1621,11806776430441095626784),(1622,1035941177416278183),(1623,106390084249006641502658592),(1624,14020097521899197530172),(1625,106390158108042179981795401),(1626,1035941177416278194),(1627,1035943926598009031),(1628,2576168111189339567431426643779657),(1629,1035941177416278159),(1630,16175145185),(1631,115457101795695841048797263),(1632,14093884498193834369118),(1633,106389051190801168849281056),(1634,108205871149742556915228742),(1635,886422496790768453321214451782),(1636,108203399286036679835312166),(1637,7748766872050815147554488925798438),(1638,1148557008301703358),(1639,315820256148460409418912161102249963167880),(1640,111225344855152482161532945),(1641,810745797917704222),(1642,9371648620262064889941),(1643,761156170680950848),(1644,9408924972109151125670),(1645,140203907670214),(1647,123705862897680),(1649,34894767857395574583077318517431101238478415314972),(1650,7305658338148032249991),(1651,88521356574736),(1652,1157564208629153856),(1653,110512731136135),(1654,1157564200911634496),(1655,9445881522747389509662),(1656,77380144848956864553672903),(1657,9482765963555997745204),(1658,1130537662728175812),(1659,1099010816069132484),(1660,9335119953376042066052),(1661,1153061708313116795),(1662,76471790025018299609038900),(1663,815237302916988956),(1664,9408924972110828871878),(1665,15503532179),(1666,9003096603038974320809),(1667,1099010815397568681),(1668,756671264831758421),(1669,132504305901737),(1670,140199276650655),(1671,140754602934431),(1672,574468258824028433212132106404),(1673,631425893485956111452408717448),(1674,534850852799513347360020758568),(1675,114852565071885135562416181),(1677,1085491218744918185),(1678,1139543210030604452),(1679,12148088967),(1680,1148557008301703325),(1681,12819202207),(1682,7379508370331318935604),(1684,127006747828393),(1685,99517144834064),(1686,15503630505),(1687,123153423269941),(1688,138546787024924),(1689,132503634845865),(1690,72845197060661489580671112),(1691,88521222651934),(1694,123705863176220),(1695,108862993383488),(1699,761196304398876736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611284,get4 s2611284 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611284 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bfa22fc0bb08bd 0x7444e5473f88aa 0x5c650e8171032a 0x36c3ab845d043a) (w 0x117c43380b7018e 0x1cfc06c421d9a12 0x174c1ed445f90b6 0x1e2c4ae86891a8e)) (q (w 0x18d41dc86570f1a 0x117c26e84090c9e 0x2ee05d8d09043a 0x20d210ec5750339) (w 0x10ac63940bb8176 0x174e154874e88bf 0x55e15181570e6d 0x8de48685b9046d))) (q (q (w 0x89a39fc5b50d2d 0x6ac11b474f9a46 0x9b469187e30d2e 0x1f3c00a89b11a5a) (w 0x246c480865b1622 0xf6c19a80030f16 0x195c3c6895d0772 0x2bfc31a84090c9e)) (q (w 0x287422e423781ce 0x6540da8d229123 0x117402a89b102ea 0x348a4d1c76302be) (w 0x28744d88a5702b2 0x2a063068a3294fb 0x2dc06388911345 0x1540b84891819a)))) (q (q (q (w 0x20243fb815f08ba 0x5c606380b71122 0x5e60bc856b0335 0x2026467814304c9) (w 0x1e1a448c64314f9 0x22424d1c737193e 0x20244d189b104fe 0x2c8412985929013)) (q (w 0x34b40f888010522 0x49466f880504da 0x1fdc6398b651362 0x20243ff87f91302) (w 0x8de11b81708b27 0x2ec06180b7018e 0x39c25584af0936 0x266427847f99a12))) (q (q (w 0x338a448c9d70fb6 0x2a6c13b80d5104a 0x1a245e38236904b 0x31c05b80c30f16) (w 0x193c07386570772 0x246c41286350812 0x1e2c34483ed052e 0xee41ed833515ea)) (q (w 0x193c32b878d12ba 0x39c57f86350812 0x311c4108170846f 0x25741ed82f5046e) (w 0xfb43ca87610f1a 0x1e2c34483b90ff2 0x102431a80bb0cae 0x1b720b8cd090c9e))))) (q (q (q (q (w 0x20243b888010596 0x113414b8d2d0b26 0x1e5c38b889108c2 0x39c32b87930f02) (w 0x8de32784090c6a 0x994584864312ed 0x33ac3c342658856 0x99407142f59132)) (q (w 0x1f1468d87ca84cb 0x34ac16082650292 0xa440f081e705ea 0xb3c5fd8acd04a6) (w 0x1a6c67183550252 0x2c7c13b86590cc2 0x1c5c1f382371536 0xa5c48d8b590f2e))) (q (q (w 0x1a241dc83ed006e 0x102431a86570f16 0x111c0738af50c9e 0xd4a0f3c335054a) (w 0x27c43f3868b0bde 0x9b40ed8bfb143a 0x26c44da87e316ce 0x1ac164820d0c86)) (q (w 0x311c3ed87eb002a 0x111c15281e71812 0x2dc0638aff07b6 0x1e344ae81710186) (w 0x34243ca87611236 0xee43fc83ed0582 0x2ec32b878b0d12 0x193c204863501ce)))) (q (q (q (w 0x1e344ae823482e3 0x18d4204864f0cae 0x1864054815083b7 0x2bfc22582cf0a6e) (w 0x196c5da812306aa 0xdc14b891b0f1a 0x1e2c34483b907da 0x193c20486350cae)) (q (w 0x21f2091c0e715ea 0x1a5c0ae8d0b02f2 0x1544d8826d1a46 0x1f4c06080b50f12) (w 0xfc20a8c65b08c2 0x210c0f3cb3d1596 0x33cc35a8c6516a2 0xbc18083750a22))) (q (q (w 0x29344f0868f0ba6 0x1cb440b88370f2a 0xa9c15481711082 0x195c3c5868907e6) (w 0x193c204863501ce 0x16240c5402f8772 0x7840fc85e30e9e 0x31241ba87bd014a)) (q (w 0x3474424815318da 0x1e240308023004e 0xfcc01780a70152 0x1d4c07e8c691a4a) (w 0x2bfc2238151109a 0x21dc41d82a70dfe 0xee41e8814303ae 0x1e043c5891b0d12)))))) (q (q (q (q (q (w 0x18d405d86570f26 0x205c41b864f0812 0x12ac25284910e5a 0x12bc3f8849b1082) (w 0x76c152817101ce 0x31d41ba8c6c805f 0x10ac424887d0626 0x1ac41b864f1a36)) (q (w 0x442040a78592 0xb2c57f8335014e 0x246c03582c91086 0x1e4c3c087950ec2) (w 0xa9457a80370582 0xfb469282f30246 0x195c3c586890772 0x102431a80e70176))) (q (q (w 0x5c439688170c9e 0x25a2000c02f03b6 0x1b8431588630ade 0x8b4000402f90ba) (w 0x1ad41c88510814f 0x348c38281a88153 0x75c3ea8d0b0177 0x243413689b08247)) (q (w 0x281405a885d0eae 0x1adc2888bbb07e2 0x8b409188630faa 0x118432b878b1236) (w 0x193c31a86710cb6 0x4073868f0812 0x50c0eb8447054a 0x54635a88668247)))) (q (q (q (w 0xea46348d23011d 0x342c0a885110722 0x23e431814303ae 0xd40a781cb0d2d) (w 0x16b4630853f0c1a 0x335c1f981e710ba 0x23a0a8c5db0d1e 0x246c0a8408f8922)) (q (w 0x195c3c5868913c2 0x1d4c07e80a7011e 0x18d41dc83d10246 0x86439684090c9e) (w 0x111c152849b0002 0x129419a86df0de2 0x76c14a80e70956 0x23e248814303ae))) (q (q (w 0x351a07ec22d10a9 0x126c0a1808f014e 0x8b43f9408f81ce 0x23c07384af0002) (w 0x34bc000408f95fe 0x1474073849b011e 0x1e440d4408f8e5a 0xb1c56883ec8247)) (q (w 0x5c62b7886a82a3 0x72e42a8d1b10c5 0x21544be806b1a29 0xfb4160822d19ae) (w 0xee432b878b0d12 0x1cb4204864f0c6a 0x76c152808f0002 0x18fc67a423589ba))))) (q (q (q (q (w 0x8de60a85750b2a 0x94e42a8b6510c5 0x34fa132c9c90591 0xfb416082c7014e) (w 0x18d432b878b0d12 0x23c1dc864f0812 0xa5e164885c814f 0x276c23282791379)) (q (w 0xcac3f982cf9362 0x2ce406080b5025e 0xe9c1c683990f7e 0xd642bc84ed062a) (w 0xa9442d88630faa 0x102442a806b0582 0xbd43a5885a85eb 0x215217ac4090772))) (q (q (w 0xbd415582c1052e 0x1d841f680a7045a 0x257434489e11236 0x195c3c6878b0f2a) (w 0x102432786350772 0x76c047800101ce 0x1bcc3984001846a 0x1cb4000851c811f)) (q (w 0x29e19882fa8003 0x5ac0bb853b11a5 0x892073c57f0afa 0x1e3430c80e7040e) (w 0x27842bf83b90b02 0x102431a86570f16 0x193c000872d1052 0x76e00b86c68003)))) (q (q (q (w 0x27c211acacb0a91 0xa9418a42978502 0xcc63af85e485eb 0x316c11381dd1595) (w 0xb260bb82c90dc2 0xee4604845512bd 0x2dc4d789be86a7 0xd56000820d018e)) (q (w 0x21921accab70a7d 0x32240ce43a98002 0x14de5488a9a889b 0xd5600083551095) (w 0x89a2c9c14701c5 0x57c2bb819703a2 0x178e22e8a1d02de 0x26222f7c8ef1142))) (q (q (w 0x1986315861982ba 0x1b1e1c9839f0f85 0x1f0a396c1391859 0x130405447538982) (w 0x7d42e585f88153 0x26fa2e5ca1d0d02 0x15d4294468180aa 0x15dc18c475f8b2a)) (q (w 0x7560ea81a88ee3 0x6a23c8c5a30351 0xd0415f47979312 0x1fbc30e87968f8b) (w 0x66c0cf81cf143a 0x5e648c81788f2f 0x1e5a3e5c77d1891 0x7c4135479782be))))))) (q (q (q (q (q (q (w 0x1d545068a3284d7 0x14a40148bf88fdf 0x162c64947f98a5a 0x20960f887bc9013) (w 0x2872435c161057d 0xe442e548919212 0x25de05b89be8b97 0x1d7c03080550545)) (q (w 0x57c05b85750f2e 0x26262b587f89303 0x26662cb82b10a55 0x268e25a84bf0f85) (w 0x121a4ebc51b0ebd 0x11e46334a05886a 0x7c4df4a0d88d2 0x1b840fd821508ca))) (q (q (w 0x113200fc1770e9e 0x84c29883691a66 0x5c60bb86e102e2 0x201c0a3806d0fd1) (w 0x164a226cc9f10ee 0x228426e892f00d6 0x273c3d28d168b27 0x29f631e8ab308c2)) (q (w 0xc5c18d835f05e1 0x67416b87209523 0x30416789be85af 0x282c57942cf816a) (w 0x12bc54d87af02e2 0x2b2e450865307ce 0x201a568c0b50e75 0x2a7c3f48acb059e)))) (q (q (q (w 0x15d432d83b91142 0xd5434786b7089a 0x287a565c00111de 0x484111817703be) (w 0xa0c2618143044e 0x3ec19282be943f 0x1884315810d0a5e 0x8940dc81b5036e)) (q (w 0x2d44df8175032a 0x207207dc15d034a 0x30407d410d8252 0x141c27e80df01f7) (w 0x141c0a38ad08a0f 0x235c24c810d0fd2 0x201c1aa83d10ad6 0x445086b3143e))) (q (q (w 0x9b44cf872a8a0f 0x7c41c282230602 0x26fc3e68215025a 0x1cae023806100ce) (w 0x1cac07184fd01f5 0xb1c08687e9028e 0x2284403825107a2 0xb04395499f8002)) (q (w 0x267c46b8b3d15ae 0x141c24c815d13b6 0x23a41aa82511142 0x43598a1f100e) (w 0x1bb413782908a0f 0x640cf814d03c2 0x1ba410d810102aa 0x2944362858d0e2e))))) (q (q (q (q (w 0x118453e81290e8a 0x15dc2c987e91566 0x201c28382f300d6 0x18f40c183b9143e) (w 0x1acc474835504a2 0x1734175414d8002 0x4840ef86ac8a0f 0xfc434f822683bf)) (q (w 0xadc295469f82ee 0x23c2376c57702c2 0x44778acb029a 0x9b430687ee829b) (w 0x5ac3b6822718c2 0xee43aa86e70e9a 0x2282373c5ad0ca6 0x32aa3f7c407089a))) (q (q (w 0x8543a282230e2e 0xa740f8899f87ba 0xc6c3e682a5056e 0x14240a48c6908c2) (w 0x164c07187e9024a 0x18f410c83b907a2 0x2284035857704a2 0x1fbc47886b311d2)) (q (w 0x534203840311de 0x22820a6c3550002 0x11c03587250ac2 0x574152819f0d9a) (w 0x126446b81fb1a16 0x15d4202800114aa 0x233435c82510ac3 0x18f400088ef0d7a)))) (q (q (q (w 0x1e8a0a6c14d06aa 0x18f41dc8a410d9e 0x309235cc45304a2 0x2b2414f46cf893a) (w 0x287e31e83528e4b 0xa940cf804702a1 0x19540fd8d0b02ba 0x29f605a87d482a3)) (q (w 0x235a565c56b15ad 0x5341d44ad1967a 0x6860d08590829b 0x196c26c85dd148d) (w 0x1d6c27284530772 0xf6439e895d1236 0xea624d84530772 0x1b2c3b687b30555))) (q (q (w 0x34cc10e42ab8e9a 0x26fc4d8817504f2 0x164640380c1016a 0x3042c880550711) (w 0x1f343c08c488713 0x16b451981f90f62 0x79c0ae88d7032a 0x5d41368d2304fe)) (q (w 0x1a3c05a89bf1362 0x235a2c8c8e90182 0x8540f886e10e4e 0x15403389bf0f9a) (w 0x23a42c885dd808e 0x1fa406088070712 0x233422688a1153e 0xe2600088ef0cb6)))))) (q (q (q (q (q (w 0x257450582c307d9 0x3543d687af0896 0x1da454d84af123e 0xee422688a10712) (w 0x23bc12888890c7a 0x194c00088cd06aa 0xe262618d0e8587 0x1fa406080b50bbd)) (q (w 0x7ec13d88d7021a 0xafa226c0010932 0x166468585fd073a 0x26fc10a8225031a) (w 0x7ec226806100aa 0xe24403849907a2 0x2c5a226c2f30002 0x8940ca86210c56))) (q (q (w 0x11ec4df82bf02ea 0x51c06080fb016a 0x2b2c46b810d0fd2 0x574179880707a2) (w 0xb1c37088d681f7 0x1544df872b042a 0xd5412880fb00c2 0x447488070932)) (q (w 0xe244778355089a 0x233443282c311e2 0xbc207dc14d0002 0x346c13d810d901e) (w 0x9ee03581fb0af2 0xa4410d8c2104dd 0x9ec47481f114a2 0x1b4c374810100de)))) (q (q (q (w 0x11843e687450e2e 0x31a409281491566 0x22842c988770fd2 0x6ac1c4880701f6) (w 0xee41f383d10932 0x53431e82190306 0x23341aa88ef04a2 0x443282c311e2)) (q (w 0x346c4f78b6481f7 0x9f4382426f8746 0x113635c88f08587 0x18f4000856111dd) (w 0x4477835504a2 0x12744af8c868ac3 0x177e229863d0772 0x1ae624c81a317a5))) (q (q (w 0x201a382cb6309c9 0x11342b085df0d72 0x23bc432814d01f6 0x8a207dc3550002) (w 0xe7428a444d84fe 0x15861cc85fc8a2b 0x23322efc4b50f85 0x23c238bc4050fde)) (q (w 0x233447787170712 0x9ea38bc865080a 0x1b4478849918d2 0xf4413781470fd2) (w 0x23bc466821907ce 0xa944cf829c84df 0x67c0dc818b0dda 0x12644f6815d18d2))))) (q (q (q (q (w 0x5243e6857703e2 0x1b409488f109e2 0x23a42c987e908c2 0x94438b880704de) (w 0x8641dc83d110ca 0x23bc0a683550c7a 0x1ac20288cd0806 0x407d84071142)) (q (w 0x2144379849281f7 0xb3416587b4829b 0x9ee1f3817084df 0x37c34586590b21) (w 0x18fc05d8a3b0b46 0x219435888f10d6a 0x50c27981d709fa 0x5ac1b98a32859b))) (q (q (w 0x246c630853f0c1a 0xdce2d682c713c2 0x1d3c0ae81f90329 0x70458d449380ce) (w 0x9b469186970b46 0x8c06980ad023e 0x2a640c540ad8c7e 0x1ec405680a503c2)) (q (w 0x124c0b5853f0eda 0x312415287cd00ce 0xdcc39e877d07b6 0x235c16385ad059a) (w 0x13f427981d703ce 0x26e41dc83d10a0a 0x23a443286b111e2 0x2b60a180010d6a)))) (q (q (q (w 0x2b44948ae70bb9 0x23c431e82190286 0x1ad447488650d62 0xaac1f640ad8002) (w 0x774113418b858e 0xaae0bb83f103ce 0x23c44dc818b11ae 0x201c25782cd91d2)) (q (w 0x1ac435a88f1015a 0x24fa056c0010772 0x185447b81390706 0x219400f8a1f11ae) (w 0x1a3c1dc82cd0aea 0x405688cd0936 0x1ecc56684628927 0x259c365844708a2))) (q (q (w 0x9ec46b82c711ee 0x91c57885950aea 0x9dc35d8245049a 0x228444481310016) (w 0x126c329868f0c7e 0x219413dc8cd0772 0x2b42168493100e 0xf441f380011142)) (q (w 0x256c10a873a88c7 0x1a7c46b44938276 0x20843ac868911ee 0x1fa42498807093a) (w 0x1abc4748381103e 0x10b423188f110ca 0xf9c1e880ad119a 0xd5400088a10772)))))))) (q (q (q (q (q (q (q (w 0x93c13540ad81f6 0x52446b87e90f9a 0xe1c2f2426b828e 0xb04152894688c7) (w 0xc6418d84af0927 0x21dc64f8509100e 0x1ac31e83b90856 0xbd2279c5770ca6)) (q (w 0x111c23883d5171a 0x6c311861885eb 0xbd200dc63f0d16 0x292c160875b12ba) (w 0x91400d844709d2 0xb3c40381310016 0x15dc035863d0772 0x287c3f485950936))) (q (q (w 0x219435d82f5919a 0x3ec1aa84f30d1e 0x161429844fd8002 0x2082282c2210426) (w 0x201c1c38447145a 0x6d44ad87cd0d16 0x67c31582a503f2 0x168c0ae85290a56)) (q (w 0x18fc33283b90932 0x16162bb8c348a13 0x1abc47485770a11 0x1ac4466863d00d6) (w 0x3ec27e886511e2 0x2b6056800106aa 0x13f60fc81f30351 0xfcc3aa82c115a1)))) (q (q (q (w 0x11a423c87c28b23 0x22844978ae08b27 0x169c3e145dd919a 0x241c48584bf096a) (w 0x27c230ac49908fa 0x1b9c46b469f8c42 0x111c11b88e903ce 0x75c1ed83d9054a)) (q (w 0x12bc3a4880712ba 0xee44dc88f10b22 0x235a2c8c4910002 0x11e449b87c30b9a) (w 0x68c4f8844708d2 0x199424c8b011516 0x18fc43b88a10b22 0x9ba2c8c0010922))) (q (q (w 0x4041f9806f00e6 0x2ac3448a7711ae 0x1d1439e85cd0dd2 0x11a423c83d90f86) (w 0x2a2c0d189f1088e 0x23c433284991602 0x201c12784af094e 0x5240a187e90f9a)) (q (w 0xee42c88125028e 0x2b444483550c7a 0x124407d80010c7e 0x2e22037c001119a) (w 0x2a60548815073a 0x1df417d82a718d9 0x2ae1b985ad0e46 0x23a405581e711ad))))) (q (q (q (q (w 0x19c428883750152 0x2a600088f11112 0x17cc69183710241 0x15d42ca839113ee) (w 0x79c1b988d68157 0x1f0c39e80ab11d2 0x111c234847907b2 0x129440381d70152)) (q (w 0xee447884ab095e 0x443b88a10922 0x3fc4b883d88153 0x93c0948113088e) (w 0x68c3f4880713e2 0x126469083891516 0x44e248863d0cca 0x23c405484af1295))) (q (q (w 0x18fc31e83b90226 0x1bc1f483eb0002 0x233407d80ad06aa 0x188c3af406f8002) (w 0x2fea054c63f102a 0x111c1ec411384ee 0x41c3a4868312ba 0x235c163815107da)) (q (w 0xb342ba8595003e 0x31f464f89b91142 0x18fc000863d0772 0x2a40ae8106803f) (w 0x54631f85950a3e 0x93c137c1f11225 0x52446b87e90f9a 0x21dc1648125028e)))) (q (q (q (w 0x1a3c47482cd1142 0xfb416388a086e7 0x170c3448d1b11ae 0xf642f9873d06d2) (w 0x11a423c87c30722 0x15d42ca8151088e 0xee4329827706e6 0x400f88070c7a)) (q (w 0x24bc0358770803f 0x235c1f682c71142 0xd8c2e6836914ee 0x1cf425f86891602) (w 0x11a423c83d90f86 0x12642d18683088e 0xee400f88f10cca 0x4466863f0c7a))) (q (q (w 0x3ec056835500de 0x23c200fc00110ca 0x127424d88071696 0x405680fb0922) (w 0xb34450406f803e 0x54616785750aee 0x6a41bd81c70df9 0x19a447485a30f36)) (q (w 0x1a1c4d083f50cb2 0x1c02166c63f1112 0x93412382cd088e 0x2c13b8af1048a) (w 0x1fa40a888070262 0xee43478653143e 0x2b407d83550c7a 0x546000806f003e)))))) (q (q (q (q (q (w 0x256c0ae862b0ebd 0xdce31f8d0d0d72 0x134a1bdc2670931 0x1a1c2d184710f0a) (w 0x199431f837b1306 0x206c3f4437b86e6 0x23c41b9880706f6 0xd541dc83e702a2)) (q (w 0x137400080ad01f6 0x4432806f003e 0xe441ce8b92803f 0x2a440982370cce) (w 0x4e4527406f902a 0xe1c0f88331015b 0x546329818a81f7 0x1d2a0c5c4831015))) (q (q (w 0xdb45454331939e 0x174a1b9c6650d4e 0x189c5b34295852a 0xfa632a8c6086f7) (w 0x5a21f5c7a90d35 0x22c0d443f38376 0x129e21a87c28117 0x1532288c5b50df5)) (q (w 0x29bc34c451f839e 0x16463ac85ff1236 0x18fc2938cf90a59 0x174e64c88cc8b6b) (w 0x1ae615b81670a59 0x27da365cb9d057d 0x85411046e786ea 0x1bf6117851c8de7)))) (q (q (q (w 0x5dc0ce806b02e1 0x1c5e2e785488e03 0x1c8e424855f102d 0x672393c15f13ad) (w 0x1b2c293472b80d6 0x146c3af859502c2 0x58461d46cb8c7e 0x1d6c272473b856e)) (q (w 0x146422a895d05ee 0xbde24d83b90e96 0x1d364f0891b1995 0x26845e1833d0bf9) (w 0x3aa3b4c63f0b2a 0x2dca075c10100e6 0x8d42a5476d83a6 0x1dc62d08982846b))) (q (q (w 0x90a3cdc3a31649 0x4439b44418882 0x2ce23d4c013001a 0x2c0c2fa86670b86) (w 0x149c0dd81b3173a 0x165428d85290056 0x156c431885d0c7e 0x1ed62a881830abe)) (q (w 0x17f43b4838d0315 0x16544d08d330f36 0x15441e88863171e 0x43da88551032) (w 0xb5c1f8476990ca 0x154c42e8177167a 0x154403587690bb6 0x219400087b51032))))) (q (q (q (q (w 0x217216bc8550d1e 0x15742ac88630d96 0x15441e882d705e6 0x219400087b51032) (w 0x8ec11c822085af 0x2724017423b9a66 0x5bc10e402f90ba 0x17ca365ca3b03ea)) (q (w 0x21540e583a313d6 0x7fc2fe47698bb6 0x4d427287bf06ea 0x11544ae8ba90eb6) (w 0x1da442d849b0e96 0x14cc36587d5034e 0x176c2ca86ed005e 0x20d42a886350772))) (q (q (w 0x206403582d70d1e 0x215443280010f6a 0x154c164885c805f 0x1ed440c802f10c6) (w 0x215434788650002 0xd043fa8812805f 0x149c0b082bf0676 0x165431f851b0ebe)) (q (w 0x15742ac886310ba 0x1ed440c855105e6 0x12640dd887e85af 0x20642a8806b1606) (w 0x21a433288550f6a 0x219400082d7005e 0x296c38b476987a2 0xac451847178352)))) (q (q (q (w 0x18bc1e68b390fdf 0x304438b83cd842e 0x146c39d87570c32 0x154c42e863f0b0a) (w 0x21a4332876910c6 0x206416b8855005e 0x42a883d10f6a 0xe342f9402f90ca)) (q (w 0x199c0d48b390b8a 0xb5e2ca8b03171e 0x17cc2fa83050a3d 0xac416b8a1d0b8a) (w 0x217428d8bdd0a4e 0x15442b1855b10aa 0x34d216bc5950c86 0x17d42fe8b4d061e))) (q (q (w 0x9742ac81f510aa 0x146c581885d143a 0x57c68e85290c46 0x15442ca82d71032) (w 0xbc32188650002 0x296c2e8854885af 0x199c3348b390352 0x147e2f18818861f)) (q (w 0x28740b9876d032d 0x206442e815f08ba 0xb5c431855f0aa6 0x21940008551005e) (w 0x20d41178864805f 0x220401b870482e7 0x2574344875b1452 0x193c1dc83d50e7a))))))) (q (q (q (q (q (q (w 0x320201bc49b0c6a 0x17140fa85f7060a 0x1a2c3ea8a3b04be 0xc3c01b844708aa) (w 0x1dbc15282b10e32 0x146c2b286190a4e 0x219400085510a66 0x2d6c2ca8ce90c7e)) (q (w 0x2064338802f0bb6 0x1864083403790aa 0x85c02641078c46 0x26c43f981a9053a) (w 0x1a6c13681111396 0x28a444084e90a6a 0x2574344891b0eb6 0xee415283d50e7a))) (q (q (w 0x13624d86350002 0x1d5c3f9881b14f9 0x89411181751a46 0xee402685270c56) (w 0x299424d80010aa2 0x1ac083868b088e 0x20d443280010aa2 0x176c5ad8ce90c7e)) (q (w 0x21543768671005e 0xdc42e88190b2a 0x704598403782e6 0x7fc1d380a5062a) (w 0xb0409281350f7e 0x1f5422a85191752 0x1bb403580370d96 0x154431a83b910aa)))) (q (q (q (w 0x165441a88650002 0x176c5ad8ce90936 0x5cc40c8671005e 0x17140fa85f6806f) (w 0xafc1a0833b110a 0x18643af852702c2 0xbdc42e87d50a36 0x206401b82f30ab2)) (q (w 0x33a42ca8b5b02e6 0x154433883d10bb6 0x20d401788650002 0x1bcc3ab40378c7e) (w 0xfc40f382df03ba 0x1cec3478a85167a 0x157c40c855310ba 0x4431855d10aa))) (q (q (w 0xf343ab404d90ca 0x19942c28c110e2e 0x1cec30c804d10d2 0x206442a885d0a36) (w 0x218c2af855d0aa6 0x42a8863f006e 0x5fc3ab403790ca 0x1ae41068225016e)) (q (w 0x156c42a885d0a36 0x219400085510ac6 0x2152026c0370c86 0x44602680370a3e) (w 0x4442ac872710b9 0xdc32188650002 0x1172088c04d1032 0x57c28d85290cfe))))) (q (q (q (q (w 0x444431855310ba 0xdc321804d1032 0x21940008551005e 0x17042e188e6805f) (w 0xfd42ce81a8806f 0x1a1c311866916fa 0x4462e18c0e809b 0x25e20b9caf70351)) (q (w 0x85e51d82670b92 0x1e142e384a70d51 0x1a1c2ce859b12f2 0x97e35786651306) (w 0xb5e60b80050b25 0xae01581b30a51 0x6a213ec27d0509 0xa16311866916fa))) (q (q (w 0x20ba17bc5671335 0x29d2187c84b0456 0x348c19643cd8baa 0x14663348790894f) (w 0x1a2c2d18d2302e5 0x1684241868282e7 0x2ea42ff8bb08a3f 0x1a1c28c83f48acb)) (q (w 0xdcc1e645199476 0x161632a8b0a879b 0xfd22e2c23904d1 0x169e51d81a90b4e) (w 0x1462091cd230245 0x173c5b9467f88fa 0x84c07982428de7 0x16840d487850f86)))) (q (q (q (w 0x1bcc51d868b0b46 0x289a079c63f0cca 0xa0c0ef42438b5e 0xe6c03d83488de7) (w 0x1c162d082b10906 0x317238cc5df0a1d 0x24bc3f487cd08fa 0x22840928129025a)) (q (w 0xc3c017447d919a 0x1aa41b985de861f 0x1a0c0d385a113e2 0x1ac4332863f131a) (w 0x2cc22183ce86e7 0x960128b308167 0x31c2221c0c50dad 0x131463545df883e))) (q (q (w 0x106620c8c068daf 0x12393c5731331 0x194c63a40058d62 0x1da63258bb48ebf) (w 0x2bb236ac6330da9 0x191c35c476f8abe 0x1e4635a879a8d73 0x147a088c56d0221)) (q (w 0x154c590451f8c7e 0x1ed63198be68f37 0x33f23fac6511219 0x194465f480b8ce2) (w 0x1b061e086c0901f 0x85a409c63b1a2d 0x18fc28c42178d5e 0x19fe31f867e8a33)))))) (q (q (q (q (q (w 0x2b3a366c6390d99 0x12f414948198caa 0xd4e20283528527 0x2022007c00f1119) (w 0x19443a648098af6 0x90e2be82428e9b 0x32e240fc6511995 0x15540a8487f8aaa)) (q (w 0x5c62b7817082a3 0x54a2e5c6b50b95 0x25fc4e941538d26 0x5ce31f81728d27) (w 0xa4a440c63f1301 0xca400742938842 0x5ce51d8172801f 0xfaa446c3b91751))) (q (q (w 0xfae2b283d9051a 0x1d4a2b2c6270451 0x19844ad4753896e 0x1fa450f88f11a1a) (w 0x154442588cd059e 0xc3c46f802f003e 0x146c30c84a6859f 0x1d4c05587c2894f)) (q (w 0x205435a846908f2 0x129c46b855511d2 0x50c64f88a1020e 0xc3c00f8551059e) (w 0x124c5b240ab91be 0x9ea083c3b91a36 0x111c16686bb05ea 0x2cac1228247049a)))) (q (q (q (w 0x2334098800b15e2 0x12bc4dc863d11be 0x201c478830f04ee 0x9ee425802f0156) (w 0xf6c22382a5046d 0x16143a4895d07b2 0x41c450817111ae 0x18f41dc83e70d6a)) (q (w 0x23c418784af1372 0x9ec42580ab100e 0x11f4164826a820f 0x1374179887709e6) (w 0x9ae478802f11d2 0x174417581dd1361 0xb361f88b3d03ce 0x9ac450815111ae))) (q (q (w 0x12bc13d810711d2 0x212c1dc83e711e2 0x41e0558807061e 0x27e468985c71709) (w 0x1104269426b8d5e 0x9ac3c28c030352 0x85c12f86210f3e 0x139a12fc6af0cca)) (q (w 0x25743ad84990dce 0x97c3f484550e96 0x212c1dc83e700d6 0x127446f801f0aa2) (w 0x201c01788cd0262 0x41c357830f0156 0x228456388f684bf 0x1f0412f88d7088e))))) (q (q (q (q (w 0x18f418783b914aa 0x201c466849d020e 0x142212fc84b0156 0x7c2a8863d00d6) (w 0x3ca135c02f11be 0x155446b83f10b9a 0x1fa4223826b1142 0x97c474881b1752)) (q (w 0xee4466849d0262 0x2ac403884b0c7a 0xbc187801f0aa2 0x1262055c10711be) (w 0x3ce35883a313ee 0xc6212fc6b105ad 0x140456b826b895a 0x21dc634815d06e6))) (q (q (w 0x1ac21584990c2a 0x9ee35886650aa2 0x235c28d86190931 0x23a413d88a10aaa) (w 0x41c055855104be 0xf441f3830f003e 0x164460440ab91be 0x2ac06187e906a6)) (q (w 0xbc478849b1372 0x97e64c8107919a 0x117405485cb0b25 0x41c055825f02be) (w 0xbcc2f78c988153 0x97e08380ab0ce2 0x146c64c815f1311 0xee41e8815111ae)))) (q (q (q (w 0x235a13dc8a111e2 0x11742aa8a1d15d2 0x12bc4038c99003e 0x23c432188df04f6) (w 0x23a408380ab041a 0x7e12f88a10152 0x50c5738c7312ed 0x98c38440a98856)) (q (w 0x7c05586430406 0x2ae078811e803f 0x2f3a078cabd0e31 0x17740788593097e) (w 0x3c646686b11142 0x41e00f84050ba5 0x41c20288771199 0x97e00f84071142))) (q (q (w 0xbc213dc73b04c9 0x21d41d1859519e2 0x9bc47486b50aee 0x93c634827b11ae) (w 0x1f3443284af04ee 0x51c0a488070fd2 0x18fc12f81250286 0x100c1e883e71096)) (q (w 0x41c0358405119a 0x23c400f84071142 0x7c20388a10bc6 0x15e4079425f820e) (w 0x15c40bb89ec81e7 0x31a4135427b80d6 0x9ec2bb83730a02 0x1ac1e883e701e6))))))))) (q (q (q (q (q (q (q (q (w 0x52433288a1020e 0x97c07881470d62 0x10144668403080e 0x228408385e3003e) (w 0x2d5a00fc01f080e 0x12fc25a88530026 0x3ce315822281e3 0xba083c2df053d)) (q (w 0x97e00f840909aa 0x16ac114826d0d35 0xb042a5854d0c56 0x126c344891b1452) (w 0x1024116802e84d7 0x9940b8427b803e 0xbdc0b083e704cb 0xb3e31f859504be))) (q (q (w 0x126216bc06b13e9 0xc3e03582f594ca 0x210c42785591076 0x7c000855104f6) (w 0xfb21b9c2cf04be 0x14d436844418a6a 0x1b2c00d844707d6 0x193c1dc83530fa6)) (q (w 0x210424d85510c6a 0xbc1b9859500d6 0x210c2ac883b0812 0x9ec00f8001059e) (w 0xda468d401b84be 0x7d433f806f141a 0x20ec1d187910be6 0x1ad413d88430ab2)))) (q (q (q (w 0x15442ca82cf0036 0x6e12f801f0002 0x6c12f889108b9 0x287459781a88037) (w 0x84c38b406f8c86 0x5dc3c282210c56 0x79e0ee81e68443 0x88441d87210e55)) (q (w 0x9ee11688490aba 0xb3e42485531085 0x5dc30c836904f5 0xbc28d8b3d07e2) (w 0x7c00085510812 0xb3a13dc25f0036 0x6c000827b045a 0xbe00f8409005e))) (q (q (w 0x8415f83071679 0x146c69485bf0f2e 0x7c000855107a2 0x9ee12f802f02be) (w 0x226a1a9c06b113d 0x1e5c1a9855300d6 0x2354017825f0aa2 0x9ec00f801b0002)) (q (w 0x227c2a9889a8037 0x19944368914805f 0x9d439f425f8c82 0xd4e044812084f7) (w 0x1f0a1b9c9230235 0x6a21f5c46d08fe 0x2cd43e1447d83a2 0x215a249c6250cce))))) (q (q (q (q (w 0x58450344a7845a 0x16ac53944ad8a36 0x183c47e869504da 0x9ae48d849b04d6) (w 0x134e151829f12d1 0x33920f3c1e707e1 0x1e1440844e780a2 0x14262ae85e089e7)) (q (w 0xae400880130539 0x5dc135454d857a 0x16462b7826b8ca6 0x319a2dfc2171385) (w 0x18a43f745cb88fe 0x172e23685ca8ba3 0x1a0a2e9c23d04d1 0x2b8c1f645dd967e))) (q (q (w 0x21a425787f28bdf 0x23f42f7869a8c2b 0x81655c82048bdf 0x2332329c2ab1931) (w 0x19fe32986619a5e 0x194e33f86531081 0x1a0233fc0850139 0x8ec380468180c2)) (q (w 0x19042b78177009a 0xc72026c6b508ea 0x326211dc2a1053a 0x194c1f3804d809a) (w 0x134420431d8cc2 0x1361f38653063a 0x22c418ec22d1079 0xbda329c01b009a)))) (q (q (q (w 0x194c42b42f78c7e 0x89a329c01b009a 0xf141f246cb8302 0x1f0a368c64108da) (w 0x6d42fc46e7888a 0x1c261b087018b3a 0x305411b86670a99 0x1c5e3338c14846f)) (q (w 0x285238cc40f1131 0x1c262e389790e12 0xc6239fc4b51825 0x314c0d44749871a) (w 0x188c33486191a66 0x305411b85750b2a 0x10a459a423788ea 0x32c06285d28ea7))) (q (q (w 0x11d44c683c51886 0x32c2e245d38c82 0x2af42858147188a 0xba3cfc4bf084e) (w 0x103438c402f91aa 0x13a45ae89668e33 0x542408c40d0c9e 0xf920a8c87f0c1e)) (q (w 0x216a40dc2b50852 0x1dbc46e48538462 0x21b647e85848edf 0x135443ac0cb1069) (w 0x135441a48778dfa 0x2246064878890ff 0x206447b816b1949 0x1a24206859110ba)))))) (q (q (q (q (q (w 0x3143ed45919236 0x13c621484f09137 0x3143ea489b9136 0x2ab404485d8913f) (w 0x17dc0a080671512 0x239e0b8884291ab 0x16462ed85911275 0x10a403585770635)) (q (w 0xdd442a8907856a 0xb044ba88689217 0x26c4273895704da 0x32405c875702ea) (w 0x1642273c7f30f7e 0xb1c3c58811088e 0x5c431b885d0cae 0xf9c3388881106a))) (q (q (w 0x21dc206864f0036 0x18dc43a459185e6 0x193c2c88863161a 0x1a2448d886c8b23) (w 0x180c5078a6690db 0x21b43c586570bfe 0x204422386f904ee 0x176c4408d2511ce)) (q (w 0x103432783e70ce2 0x3492486c22d05e6 0xfb40658913845a 0x180c27687590d12) (w 0x24564d58b0d0702 0x6c2c8822d121a 0xbcc43b840d0c9e 0x206451b886c921b)))) (q (q (q (w 0x1ef40ff88d4923f 0x1d6427683750706 0x111c3e086f9123e 0x244c47381711022) (w 0x15d42ca88810fe2 0x10341f386710bb6 0x8b448a822d05e6 0x193c00d890d0b22)) (q (w 0x16461798877081a 0x1644098812b113d 0x227c09a84e69023 0x195c3c5891b0d12) (w 0x21dc206864f0c6e 0x139e43a88110b22 0x139c09b822d1329 0x221a273c01b0b22))) (q (q (w 0x319c3a985918192 0x1b4418b879706be 0x241c15a80b90aee 0x2154408c42900d6) (w 0x13b243ac4e710ee 0x195c3ca87611216 0x103432788750c6e 0x225243ac4e710ee)) (q (w 0x6c43a822d1022 0x13c2408c4e710ee 0x4dc44d44f1824a 0x20442788855024a) (w 0x309a273c87709ce 0x1fc2278c57b0afa 0x5c0b648118196 0x1fc200bc30105f6))))) (q (q (q (q (w 0x5b63578b4b16ee 0x12743f9822d1021 0x8b4677481189ce 0x3e20b6c6af02da) (w 0x272c0bb8a830426 0x29e411380f30446 0x1994408816d0506 0x127424888770c82)) (q (w 0x8b44d4416d89ce 0x139c24d816d10d2 0x15dc4a6416d8036 0xad4083831689cf) (w 0x12b4214806b0172 0x442e88752820f 0x1b4418b835f05e2 0x1904214806b120e))) (q (q (w 0x154401785d1856a 0x21742ac88548da3 0x21dc1f385d11023 0x99243ac16d0aa2) (w 0xf9c43a8265895a 0x21d60b6855110ee 0x20ea440c00d0541 0x8b444dc8430ab2)) (q (w 0xf9c2e8887502da 0x21d643b816d0aa2 0x2874699816f032d 0x21d40af845d04ba) (w 0x65e0b6855110ee 0x65a3a7c74f0295 0x154443b83e704ca 0x154c42e419782da)))) (q (q (q (w 0xf9c368426590c6 0x21d60cb816d10ee 0xbac4d8878503cd 0x146c1b48619020e) (w 0x65c43a83f1167a 0xf9c43b816d0aa2 0x13540cbc85b02db 0x1e7c2e98b3890eb)) (q (w 0x1a344c6825f0b42 0x21d243bc4750c82 0xf14530489f9932 0x21de43b886891ab) (w 0x239e0b68ced032e 0x8ea485c5770ba1 0x174c05c80c90022 0x263435884270f3e))) (q (q (w 0x168c2d084750c82 0x8b4473423b8d1a 0x1e7e67482368ba7 0x27841638cc710c5) (w 0x193c32b878b10aa 0x2436207885491cf 0x1e7c1f3890b11ce 0x18dc136816d113e)) (q (w 0x2152473c1970ba6 0x16b434b860d07d2 0x1e2c4f0891b10c6 0x242c486864f0cae) (w 0x227c3cf863707ce 0x174c0cb88e702da 0x8de35a82368ba7 0x7a436f858f0f35))))))) (q (q (q (q (q (q (w 0xd40a786db0de2 0xb1c1bc8aa50a7e 0x16b43af89e10c9e 0xd613a82711236) (w 0x22620a7c22d0ba5 0x1b442ac82370ba2 0x2a041f441e98aa2 0x53c065884084eb)) (q (w 0xf9c0b6889f03d2 0x5b4676887686f3 0x174e55b83e88b1f 0x18540a184b11069) (w 0x215420781510922 0x53c2c7868f10c6 0xde411b816d03d2 0x12c61f3889f1216))) (q (q (w 0x15fc32b8ad50069 0x193c4f083e90c02 0x301201ac5ad081e 0x1df46248cdf0516) (w 0x12bc24885ad006a 0x9d201ac40f02a2 0x9d62d689e11236 0x17fc30085d31465)) (q (w 0xd413a878b0cae 0x225420789ab0b5a 0x242c258823b1352 0x60c327801b084e) (w 0x5b40f4814f0006 0xde411b847507ce 0x8b442e8035913e 0x53c0658842829f)))) (q (q (q (w 0x3740374035806a 0x8b4420406f943a 0x1e1a0a7c16d01bb 0x53c05b879700aa) (w 0x21d42b584ad032e 0x1320a7c03502da 0x53c01a816d0476 0x14c40e98198809b)) (q (w 0xa7452d81a91232 0x18ba0a7c211041e 0x34a40a785290cfa 0x146c2b5861902be) (w 0x34a425683e308ba 0x227c026856b0c82 0x102c4504035806a 0x4e43db404d919a))) (q (q (w 0xda42ea414f826e 0x10040ec854502db 0x1aa435586250aca 0x666116885e832f) (w 0x211469684d510bd 0x15c42a541d38332 0xe0427841e985b6 0x74c46f420f91ba)) (q (w 0x32b411341d391a6 0x2e406487328423 0x227445683c316fe 0x22ec46f84170826) (w 0x8b4422423b8806 0x237c39980c706f3 0x12ec5d78b7b1592 0x100c58a885f0c5a))))) (q (q (q (q (w 0x239445d823b118e 0xf8e31986568477 0x58c31782630c39 0x19941e1820d0406) (w 0x18dc47188ad108a 0x12c631886330c6a 0x1cca278c61f07f5 0x27c423c8011001a)) (q (w 0x2dec58a8c4b0c3e 0xa0425d8a8b0cca 0x2c043588a8b06d2 0x1a7a298cb130976) (w 0x199411382250502 0x14ec2a982728a8b 0x15fc2be854502d6 0x4c442f42738c9a))) (q (q (w 0x1d845cc82728a8b 0x9ce3c5879513c2 0x156442285e31139 0x9cc32b822d09aa) (w 0x124446f864d0962 0x9ce26788030a8a 0x12c42a9816b1019 0x237c46e82270c9a)) (q (w 0x15f413986af0d42 0x108c5f542738afe 0x14e4073889d0582 0x1dbc2a98829041e) (w 0x19342bf857d11ba 0x1e4c3c0878b13c2 0x39c5bb837881cf 0x154c348884481cf)))) (q (q (q (w 0x12c40738657045a 0x239442f82730c9a 0x108429840e791be 0x39e47280e7118e) (w 0x1ccc063837910bd 0x237c5bd8c9d0086 0x9ce25d8421175e 0x114c2a089930ce5)) (q (w 0x327445682c102d6 0x15fc2be8c5907fe 0xde2298c64d11c6 0x241422988ad0196) (w 0x217c2c0857b0262 0x14c424884cf1006 0x9cc46388e30962 0x27ec339437991be))) (q (q (w 0x114c31c864d0cae 0x227445688df0ab2 0x231c1bc8423083a 0x8ec07388e304e6) (w 0x39e45d88e503a6 0xc5a0e9cbd507f5 0x108c0358bef0052 0x156c2ac8829113a)) (q (w 0x150429d82c10aa2 0x1a6a11dc57f0afa 0x89c64e826d0922 0x2dc063873284e7) (w 0x1dac11d88d302fe 0x9b40b586970f5e 0x160410688a9044a 0x8ee46f864b0afa)))))) (q (q (q (q (q (w 0x20aa0ccc19911bd 0x66442243798796 0x170c56141998476 0x12c630f83f88477) (w 0x39e45d819901cd 0xa720ccc54d1865 0x9645114531974e 0xe642ec83388a83)) (q (w 0x210a19cc1a30642 0x119c286454585b6 0x306c28644b7896e 0x184c1f645658982) (w 0x13b22bec20b069e 0x1ac45d6457f8272 0xca448883ae8b03 0xf142348a7f064a))) (q (q (w 0xeba2e1c8b10b1f 0x312c46043af902a 0x50c28745d38036 0x8f407b45d588d2) (w 0x11a431f86670d0e 0x974116883e847b 0x178c64c425d8036 0x31fc12e82690bc7)) (q (w 0x8f4222861f0d0e 0x143c33381471896 0x216211ec4690baa 0x8f4625825d8036) (w 0xca40a483ae847b 0x143c2858667064a 0x174c11e83af88d2 0x215c01a8858847b)))) (q (q (q (w 0x215c2f1831c888b 0xebc1d2858f0b86 0x8f611e84690a16 0xc7641e801b107d) (w 0x7e460801f1349 0xe9601a801b0e71 0xbb21d7c64b0a05 0x8f22c7c35f0022)) (q (w 0x18dc41e45c38966 0x17fc33d45d38c6a 0x10f426b45d58cf2 0x1a6a21ec3ff07fa) (w 0x235226bc49f0b66 0x155464b45e388de 0x31c4ed87368c2b 0x18762a880b702be))) (q (q (w 0x92612a824918f5 0xa1c06084bb0295 0x2dfc64e8117053e 0x27942118c9517d6) (w 0x13f411381d1042a 0x2c3212ac2250426 0x217443186738c9a 0x212233cc85510b6)) (q (w 0x8b4421883b0ce6 0x174c33c80dd0ba6 0x114c20883de81bb 0x22c445081c90c76) (w 0x374466884b11de 0xb9c0088349054a 0x31408580c1053e 0x13140a583b31306))))) (q (q (q (q (w 0x124414384bb0d42 0x3274092811706ce 0x83431080e317d6 0x34cc27e8193042a) (w 0x6a40dc81b7036a 0x894109822703a2 0xdbc04840dd84aa 0xfdc06e40918232)) (q (w 0x26f402a89db008a 0x89410984fd0122 0x2b5a048c22703a2 0xbb414f80dd00c2) (w 0x26f410a83f706ce 0x9541128213044e 0x348c11140918122 0x64e25d8ccc81bb))) (q (q (w 0xfd434586650d75 0x1ef4034883a836f 0x336c0218c8a80d3 0xf9c44b823a8393) (w 0x153423983e484ab 0xa7c15083f886df 0xfd600088588767 0x126c0a84445888a)) (q (w 0x19ee127800a89fb 0x5f419681dd15a5 0x1974404432d8346 0x102c27e467d8cbe) (w 0x8601085828817 0x13f6190833b0a49 0x66c4ed806109a5 0x1d3a292cd0302ee)))) (q (q (q (w 0x31cc0ae8099018a 0x2a4402189db08ca 0xad40838907062e 0x319a2c1c06b0aee) (w 0x14c2348c4cb098a 0x286c21183111952 0xd418e453185b6 0x165417b469f907e)) (q (w 0x1b464418a4085ef 0x2c02053c335014d 0x2fcc1fe43358976 0x1b6e20e83c318b2) (w 0x82e10582c505f5 0x1b7e31a84130e8d 0x30e2399c665185d 0xdc4605447b88f6))) (q (q (w 0x4721b8c12106d6 0x1d1e1ff8bd106d6 0xbb23a7c2ed0801 0x2bac1ec475f86be) (w 0x14ec01c85388ed7 0x1dbe25d8afa8073 0x1daa3cbc5890da9 0x10844ef476b8c6a)) (q (w 0xa7c21083f88f37 0x10841fe479f8542 0x1e223dbc2a1053e 0x196422389b7045a) (w 0x246c3b08a6709ca 0x25543c587950ec6 0x192c1c0855d0a06 0x1aec39c89bf0e6e)))))))) (q (q (q (q (q (q (w 0x100c20e84230ece 0x10041fe8491099e 0xc9c3ba82a1053e 0x1f442ed832b0646) (w 0x1dd409881370fee 0xc8c193832b0f6e 0x1f4626784008f6f 0x1eda225c44b0ced)) (q (w 0x12ec3cf428d851a 0x121c35089f08f3f 0x22a406586430802 0x8b43c489090186) (w 0xa7c1958665137e 0x1ede3cf82a10646 0x1e0c24886730e6d 0x2fbc69684010846))) (q (q (w 0xa7c26a822d0f12 0x1e7c3ba828d0542 0x19ce1958323064e 0x19ca3cfc5511431) (w 0x1f0c3db87630c66 0x19ce191832b064e 0x1cdc32586351619 0x108c3ba89bf0e72)) (q (w 0x1d9c1468421083a 0xcac19383230ce6 0xa8414f83fc851b 0xa36248828d0ce7) (w 0xa34150829f0801 0x151c0ec85d6851b 0x1c7c01c47758a96 0xa3459c40398e62)))) (q (q (q (w 0xa361958323064e 0x1e7a398c5db1431 0x13923cfc6470bb6 0x8bc4df47b788a6) (w 0x28641d289be9007 0x176c15186450aee 0x1ea414688bd053a 0x1cd419183270656)) (q (w 0x154c0ab480d9006 0xa3445e829f0002 0x1cd419183270656 0x1f0c40687391006) (w 0x55e19183270656 0xd5439c86490e61 0xa740ab87890f3e 0xa3445e83a50546))) (q (q (w 0xc8c193832b137e 0xc8c19387a90aee 0x32c39c43a58656 0x22f40ab87890002) (w 0xcac1918327051a 0xc8c193832b0f86 0x55c2af87c282af 0xc9c19583a50e6a)) (q (w 0x6cc58b41578646 0xc9c1168b38874b 0x26fc324c32b0646 0x1cc406587888e63) (w 0x55c2ae80010e72 0xc9c14688bd137e 0x26ba0abc32b0646 0x50c00747318c42))))) (q (q (q (q (w 0x28ac30a400f8982 0x2dc06387788f3f 0x26bc11687a9907e 0x1354116883f041a) (w 0x14e029867e9007 0x86c30886171539 0x8ea308c6390d8a 0x307c53f423b85c2)) (q (w 0xd9404d46c5856a 0x131c625480d814a 0x6a412082289053 0x2df410a8a8302ee) (w 0xda41b683fe90eb 0x22561708abe90ef 0x175228ac4730a29 0x143212dc25b0b1a))) (q (q (w 0x6f4012458d884a 0xbdc4358cf6804b 0x12cc62542f78c7e 0x225e263854c90d7) (w 0xa7a2c6c4770b19 0x320a44fc027015e 0x1acc5aa48ad897a 0xc84194848a9177)) (q (w 0x2de416a800c917b 0x1e2451a8a5a918f 0x1cec642861903d2 0x1c8c167863f0a36) (w 0xc7442581e98aa2 0xcf4633431d8bb6 0x1fd239dc43506c2 0xe4c63347f5923a)))) (q (q (q (w 0x18b448b4393873e 0x9b413b82230fe2 0x234e23f83e4873f 0x8a246ac1dd0351) (w 0x14e40b582c113a2 0x2d4c01c48dd8a76 0xe54633403986fe 0x2396152880a91c7)) (q (w 0x9ce40f816b04e5 0xb0429f816b1939 0x246c139849107fe 0xe74633427393c2) (w 0x70c46a48e78722 0x17ee11c85fd0bf6 0x14a429683430041 0xb9c5c0402182c2))) (q (q (w 0x114c31c888c91ab 0x225e2668896911b 0x15cc482c39912b1 0x24363028a209217) (w 0x319a488caf911f1 0x18ba489c64506de 0xf0c05783fb087e 0x33da057c51b0c8a)) (q (w 0x8ec633854d0b2e 0x32142568789015e 0x157428d88171092 0x154441d889b0ac6) (w 0x1cec188423b8c8a 0xffa21fcb4505b6 0x67a48ac3110e76 0xcac0b086ed0be2)))))) (q (q (q (q (w 0xe641858c6716f6 0xa6c48a82dd17ae 0x2dec3c4430b856a 0xb74185831b00ca) (w 0x19615a829b122a 0x1c9c0c4889f0449 0x10d439d8c670636 0x205c48a82dd00ca)) (q (w 0x210c167855b17ae 0x8ec15a829b087e 0x341443a40658aa2 0x154464284ad0f12) (w 0x21242b188170c8a 0x226c28d883b0aba 0x2242032c0650836 0x1e22057c0af11aa))) (q (q (w 0x9c05c823b9742 0x15341f283470a5e 0x19141e180af18ce 0x10741e18c230a36) (w 0xc2e34883fa815f 0x1b6c654809108c9 0x10741e18c5917de 0xaf443f82b5015e)) (q (w 0x226c1d182ce8123 0x20ec2ae8848857b 0x20fc000883c868f 0x153a21fc421084e) (w 0x178443e85a303aa 0x157428187930f02 0x20f441d864b1092 0x4e441a41d58b12)))) (q (q (w 0x17861ca87bd095b 0x187c314868503aa 0x1004082823f0c4a 0x1cec1ba811d0242) (w 0xd941af8363024a 0x75621183fe820b 0x100c1ff423f8d3e 0xd7c39d823e86cb)) (w 0x47f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,67),(2,1148557009375469775),(3,140199679279263),(4,1769950938648330244),(5,4685909879624235917343),(6,119860593524869),(7,1013423726283423879),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,6653432566578523140756518742859846),(13,16979255381),(15,139104664338552),(16,76171329727821077353406597),(18,108312969576589),(21,73753182904654541010378920),(23,1080990367828877417),(26,139102516093015),(27,8892407130847169839230),(28,147290334922157251642335499006334135338505112328957381198192590880),(37,13245307245357341409368),(38,1008916275747561559),(41,62871558931741709610090631),(45,1843241),(47,515043811359123902082040602744),(50,7933059317379904643124),(52,810723254305456144),(54,38388006850642804872568861),(55,9445872497403442348197),(67,72845455265533977341075596),(69,837764099362381959),(71,10884056434532395089986),(72,70125630596975221845991476),(74,11274821685),(75,9371954918371362455710),(83,99135754550050072937701446),(84,1013420429224960120),(85,8191340761509778415773),(86,106389641527148872540364817),(87,1040449725718233140),(89,117661972979867),(93,8191138089630942093469),(102,11745435807),(104,9298118379385845235836),(108,4295393308),(110,11946786975),(115,876630),(117,386578382959305066761281567925472439017489),(120,9408852910117267865652),(121,1859774),(122,12147802196),(123,102265387204763),(124,4868370109736605151514842136567954),(125,279807698175895012607900786705),(126,109959283540021),(129,8302039248048467902494),(130,12857055404950753043541817895290761259668727867018408872017953),(131,1044962121438797993),(134,42540468476323464228437028212485521542),(136,1085494518957596873),(137,115457101755155197461012511),(145,11678351519),(166,267898183872861566806644866236431474238642938836221975),(167,702640713217089569),(168,38387564200847579227545673),(169,8377635460247557398709697350615090),(171,80273342496881),(178,9408879921819091878021),(182,1080995317645107374),(184,1085494518152233129),(185,9335178522161833042077),(188,8560329705971311214727),(197,1139532215585316928),(201,1148557008301646014),(203,9445881515600565166270),(204,9335065931074389057742),(208,33853944816841031409844268),(211,103915929854108),(212,12483674284),(214,13577312605488242360365),(219,76473561182726933536538812),(228,140203907670151),(229,8301926638811766915136),(233,122060287959230),(234,122060220735686),(235,122057536045215),(237,10883889788148015767558),(239,631424986754742959875395158175),(241,18777495598732707710884520403124232236),(243,1144046262251151529),(244,626470203360584571033815425076),(251,1148557009375060127),(254,77380144857966262831390865),(257,17114243244),(258,9372026958370261155984),(261,59489605733910268203474826212166672452),(263,13577884560991651110985),(264,1035941177416278206),(267,1148557009375174813),(270,1085464278562291848),(272,1148545463831855273),(282,76775645027646455489609894),(283,1139543211977121961),(285,571993588077150683561529999412),(286,9445872500154973249752),(287,626464460741607505807316820020),(289,279808000370424893023302664236),(292,21104029996757999467943174895263260718),(293,14020088509750529450013),(297,8301917631612512174144),(298,8892375605649576943688),(301,14020088508101261893661),(302,139102582906944),(303,9445881522747256512685),(304,12148121757),(306,1080990362527146048),(309,1022608598670418695775146672215),(311,2576145825245948775514051426123793),(313,8377170021389559978136897388871783),(314,1022576860013929463193266626622),(317,115457101795695841719623727),(318,140200551743647),(322,9335183037310225408172),(324,38388006895679902000398401),(326,968354193227153521),(329,127008694263967),(330,262470492295739760873408970758),(331,77380661434362020107092159),(332,8560262142083443753129),(333,120960709206217),(334,108311694327940),(335,109411205955716),(336,116008275722372),(337,124804368744580),(341,139654084747433),(342,12027736550504854511622),(350,69521536604025633131798580),(351,954875284611965060),(353,9408839379524223492253),(356,1144046262251233449),(358,9372026980362977083561),(359,8855473082259047522356),(360,13503584177088541343790),(361,130857387614409),(363,8892375589154083643556),(372,1035945575865450695),(373,963883583378350214),(374,1035941177416278150),(375,1035945575462789254),(376,1035945575865442438),(378,1148550411701264520),(379,626470506366937851373488242857),(380,117111344218246),(389,77076990962261834711072820),(391,1148550411701526697),(398,76472380415435036882182196),(399,15053020595190753755202),(401,112709740839044),(403,113809252466820),(405,120406322233476),(406,15571148975),(408,129660873218382780596396061),(410,1148557009174143191),(412,628946386297930151885490462885),(419,8855337974270226407476),(425,8191286718314249969809),(426,761165517469425716),(427,562209947727087625842204203496954823041094),(428,115759001155155279460483110),(429,968384434159108228),(430,124825649582289029129879566),(434,122060220711001),(439,604182749292372207810809282765),(440,77077212323189069018562719),(441,65893467737977604552229006),(444,69521536635570077278822537),(445,1720513054888607838),(447,106389641527145573804253216),(452,140754602959007),(457,8302016732799110881332),(463,68010010263992342462062644),(466,1099002567047127213),(468,314474553190503132176816201813),(471,13872523567109692366921),(473,8191327264453851922564),(474,19948899517284195091136516),(486,77380661434356521609183406),(487,981902380739747986),(491,1531274456747122756),(495,287231408959931151598462992416),(497,13872514559911377305688),(500,108202919607636519910301769),(501,1139532216055480440),(503,12617996333166656798742),(504,15973802153),(505,851279296895164548),(506,963836847690784832),(517,4685981958111478079561),(524,1139534415213011077),(542,76775054659769705311027358),(543,8302012213252605149236),(544,6936876271849708409218719309029458),(545,10537189460),(546,1139528361589932096),(549,114852565098911131306205244),(550,97868280283295),(558,12617949353),(559,123708548317319),(561,111225344864159682556985361),(562,127555161366663),(573,68010268680581851062206621),(574,105015844151468),(580,1135030266232471708),(583,2454463750953809599533818548191264),(585,76473819329044928821534840),(587,106389051204313617334009887),(588,17114169513),(595,116556353404981),(596,4259615217133407037068699517697311712884391967),(598,810701262730567697),(600,1103503968993730758),(603,68010158000121807321170079),(617,8560329674633686073476),(618,11275280449),(619,14093884491595690663998),(620,14093884498193632993367),(627,1017930627264356516),(632,134705074340055),(633,140200283308198),(638,5152328797761643523429053203087534),(641,13872496543862660702281),(642,9408884439711766380710),(643,77077839584549018143350918),(644,111225640025578960065265737),(648,21103786620225480697445307646606786604),(650,77380144799408472895103136),(652,1153060607593136285),(654,1376296),(655,1153060609606656157),(657,118758598508689),(658,127558852354212),(661,129757942939812),(664,70126220901799928511668391),(667,2576175540340142186356811485421599),(672,20771662175342365051649850820803166237),(674,7933005284633696059444),(678,119861063303365),(688,77380144848956864352297136),(690,68010194893606654997430431),(702,59489889687644719326815724927789424710),(703,106389051217824415880847377),(704,77078356133924276428062926),(705,8265114240203431157929),(706,103366958029716727928602697),(707,140204578291884),(710,68010268667072701447536797),(711,8486484173537817460935),(712,117112149713042),(713,1139534415615606904),(722,1148555359906676908),(723,77380587498742194661343389),(724,1135039063399170220),(730,76473118397796776538341508),(734,1148541614467653767),(735,9445881522748665733277),(737,9445872500154771898583),(738,860291444757594268),(741,9335047913926496256052),(744,76473118415821072867336361),(745,116560313131125),(746,1711436585126035516),(747,1144046262788145326),(748,1144045712428351662),(750,61149680729437891726333950709673558096),(751,1040455223679312073),(752,72845492303148303790800929),(753,1148538315798208669),(759,520008285837809994842003416201910221987902),(765,77380144830929270763659440),(771,4464580494630958309449),(773,1720444882952634419),(776,37782326460230224746815524),(778,812122821726039217393512292420),(780,1139538264241578153),(781,9408812373322977894598),(782,900819442618671176),(804,657599221734514741),(809,9372085527155850346583),(816,15033172021),(817,10537074772),(822,17114243231),(823,9003029041897000100018),(825,972895726811005060),(828,4868347825001697317721844404977696),(829,4685909879623765975069),(830,37783470270965980770877486),(831,62870046294216368882516103),(832,92918531563640),(836,3383639),(838,1148557009039925461),(841,106391412684806372062855232),(845,1720444884026638398),(846,1589840494832894014),(847,1139528365549494324),(860,1044959371854258309),(863,277331515939624790701357154348),(864,15827698255900247826451),(865,139646433435701),(866,574472188423296540110103052420),(867,1013429776952729720),(868,1842008532686258180),(869,1035932379578171526),(870,126035128817741066922393660),(871,106389051208817217095868447),(872,940888837274727844113514463297),(873,3547445),(874,14020097521899533074524),(875,140202431144134),(877,1035946126091026566),(878,14352044320389790793794),(879,12544330959009425801245),(880,15503605929),(881,1044962122311188615),(882,3416349),(883,619037123143192010986097950840),(884,3547421),(885,1747420847360221188),(886,129755862343813),(887,111225344864159682557190192),(889,77078245453459833968918687),(890,106390158035981836896362576),(891,14794766178158820032578),(892,8117378109642684366900),(893,262470492037476332793191841836),(894,11275280437),(895,14942340130748496445506),(896,77380587593335930254500013),(897,3416373),(898,1139523419156750481),(899,10537189496),(900,9445881522748665749693),(907,1153060609002799323),(908,1008916275814670423),(910,3219781),(911,3252551),(912,1144046262788145329),(913,8855247895680609230900),(914,109413353537668),(915,132504910110884),(916,12138502600934768312408),(917,1044945626281091238),(918,106389051208817216156344337),(919,14093884489946423287870),(920,16443056263),(921,140204713058492),(922,756685010740740136),(923,900800198816596040),(924,954843394345042004),(925,1004424226965717044),(927,77380661420846272550281435),(928,1085494518890438791),(929,16443564201),(931,549710667369788647087642116230),(932,72846340893922941464002696),(933,102762273731957281459183645),(934,124826276857169123925016614),(935,69521425950599287018160262),(936,500916748117353100495127143215725992837186),(937,1139527817807634633),(938,103366958002694580072947734),(939,80273342496832),(943,1035942826683719814),(944,3514721),(945,1134987379439861884),(947,1143994578694602878),(948,14093884498194371297374),(949,841837010110502034875513217084),(950,127558852419759),(951,140202833797333),(952,9445881522748867059900),(953,37480722203628425615786028),(954,76775645027646455489872070),(955,1080944183911415920),(956,963850593599782998),(959,113643491687329514750935113),(960,3481969),(961,1035908187637710950),(962,17114325164),(963,1008886589873487968),(964,810728206269186100),(967,103065538353158300222816316),(968,1139543211977023664),(971,14020592918958323998812),(972,657604719426961424),(973,123709488152735),(975,844309262747459104540889522244),(976,36574286151890077655572502),(980,117656737464372),(981,1085491219550249096),(986,113643639274794003492175945),(987,106390084249006641569767504),(988,88512699531280),(989,37783396443445744883957789),(992,140204713058524),(993,119860593524856),(994,995412079304810628),(997,124523528879920601868279825),(1000,1148536116573946015),(1003,118761685516423),(1004,132506252288133),(1015,9335151507164628623561),(1018,14056991010046415265854),(1019,711649014467035166),(1020,9003056067342853800100),(1025,117655865049153),(1028,309519165997544756919495245870),(1029,9334935305787561263156),(1030,7637744768020833730696),(1031,14093884496543895789647),(1032,1035937873579024448),(1033,14020088505352482988085),(1034,1139548160853287132),(1036,1022569908321500267456127115302),(1037,1098999269653364937),(1038,2535556242401824443232662807896093),(1039,945894393560867997995703713830),(1040,106389051190802268360810527),(1041,2454458795566616722231602266636319),(1042,6641476447008549404721),(1043,16040575151),(1044,120411020517535),(1045,69521536635570077950345353),(1046,9408979020803512574109),(1049,75564874335436931207626906),(1052,9445818464106941522125),(1059,122060220711091),(1064,7261830582517546880698291272876055),(1065,123153423269929),(1072,1139540463667921060),(1077,123709756735703),(1078,1022576859644949537476464681022),(1079,2576175540340953888138649257287712),(1080,17114218668),(1081,108203214796074095909396553),(1083,131406136795343),(1084,8486403092793753395252),(1085,711647912471830561),(1086,8855473082259450224692),(1087,98967321780276),(1088,8043730788922128744582),(1089,810733703222796349),(1090,76473561164703735578198173),(1091,116009819324548),(1093,6567833611745679736967),(1094,37782510954694210686197792),(1095,77380144799411771899838671),(1096,959365686475407412),(1097,9408924968811891458255),(1098,8523409190731657134287),(1099,1004420928699408543),(1101,8486403092796035375156),(1103,109413420802182),(1106,1139548159443574941),(1107,1008923978503233625),(1108,1556661),(1110,557138307605708116860219736196),(1115,119303454769224),(1117,77077913376038260135559344),(1118,1135030266232430748),(1123,981902929958609095),(1124,106390084249006641569603613),(1129,76473561074627897156280516),(1130,1040450275608535175),(1134,7261637493191042394571436301541474),(1136,13577312602189103489072),(1137,72845824353562029527801908),(1138,9334863210809456631860),(1139,8892344073304956895284),(1146,954873080286290009),(1147,103366958043230825345597513),(1148,14093884498194169839678),(1149,9408924972107674493094),(1150,1720444882952806462),(1151,15503605895),(1152,3416445),(1153,14056855885013754445856),(1154,9445818460806594502832),(1155,117111948648617),(1156,1482927),(1157,1153054009516957872),(1158,15385147572855914594364),(1159,1153061708313116883),(1160,2576175540340363448195508410384416),(1161,557138912105542943020330418228),(1163,123709488251039),(1165,3383679),(1168,123709488226505),(1170,1067452076055724084),(1171,1085495067304034468),(1172,123709554942088),(1173,127555496910983),(1174,119305065365576),(1175,119305065463880),(1176,977380080823631924),(1177,3137913),(1178,77380144799408473029337248),(1180,12580972226334580670496),(1182,725165859790389301),(1184,3137889),(1185,314470019017617729175188652064),(1186,1013429776953188487),(1188,4464535452037144952900),(1191,140202162692255),(1192,65288635654557348558962718),(1193,972852292745691166),(1194,38388007003775639510253630),(1195,17114120351),(1197,17114218655),(1198,3416405),(1199,13023923784179159572562),(1200,128097936998440),(1201,1139543212446990532),(1202,9003074081740625051817),(1203,2393564522011669832017055712854048),(1205,14130642861308592652320),(1206,1040450275608510665),(1207,3449173),(1209,118759202488455),(1212,1153061709319880876),(1213,73752777004220180550230217),(1214,119303454654528),(1218,999917878962102407),(1219,9408812373322373521543),(1221,98964167098409),(1223,19608202266205466020106811986078670880),(1224,972852290597928988),(1226,5637570588),(1227,999886538988011662),(1230,11946500231),(1233,1148541615004549240),(1234,139104663568468),(1235,139104663273524),(1238,9408979020803647021252),(1239,11946762375),(1240,12752068743),(1241,1556627),(1242,891805644482478215),(1244,17046626391),(1245,8560262140434176327816),(1246,105015844151461),(1247,80273342496888),(1248,9445872508950931939516),(1250,119305065381960),(1251,2535556245424471096730552237522982),(1253,12752117929),(1254,1139543210366369956),(1255,3514709),(1258,20106967047813608239390048746373120029),(1260,3449209),(1261,127554691563655),(1262,123709488177287),(1264,3383655),(1265,14093884494344469831742),(1266,1728678),(1267,77380587521269540660576461),(1268,1148557008301629628),(1272,77380587633871626241040558),(1273,1153060608667254963),(1278,14020097521897922011165),(1279,14020520860264573075516),(1280,1035937876733272169),(1281,9003002018649834406093),(1282,8265145769249046364316),(1284,99139185693987379016704070),(1286,9335065932723052249140),(1288,3449161),(1289,2109610787560398836092710112460808),(1290,1153061709319880926),(1291,127243279833567804797796360),(1292,76171329727821077353693380),(1293,127008023060627),(1294,139100905971886),(1298,2535603292888472287334577115463712),(1303,1139531116677685405),(1305,14093884496544566927422),(1307,516135),(1308,314474552120375782775898505247),(1309,139100905914525),(1310,2576168112700238546999185020272672),(1311,2454463750954141690464541191045137),(1312,14020097521899197399100),(1313,2535588435190149223542019976560672),(1314,1148538315999994054),(1316,9445818464106941382829),(1318,3514697),(1321,940937193163764738970788470844),(1322,140203907670185),(1323,134153036538020),(1324,6641476438213530296372),(1326,106389051217824415410806801),(1327,14020088509750529646652),(1329,6641530481409864146996),(1331,14093884496545103724606),(1332,119311306784854),(1333,841834289141892124979080306756),(1334,106389936675054051691593757),(1336,69273527943198),(1338,1153061709319880894),(1339,15436013655),(1340,1148555359906676895),(1341,62870636653085369849487502),(1343,1013430876733325513),(1346,127004800712744),(1347,14093884498192559169598),(1348,8892267485169968095374),(1349,1153061709319749822),(1350,954816452953907229),(1351,122060287959253),(1353,113260906021007),(1354,96718234826099057001496593),(1355,702630265642000437),(1357,14093884498192089227295),(1359,37783433260371048564957213),(1360,113260906135695),(1361,108203214782563847118676038),(1363,1482918),(1364,314474553190390535588659298333),(1365,38388006855146405641027613),(1367,14093884496544566927454),(1368,38388007003775639376035900),(1369,102763306749625409194074141),(1370,2535600813381616266737337235669021),(1372,139650795937950),(1373,127558852591782),(1376,1013430327178879174),(1377,130857454854342),(1378,118761685827731),(1380,13356122247),(1382,314470321470415540720478142508),(1385,130857454854310),(1388,126457998540934),(1389,118758464290951),(1390,63477898215840277688793395428265082942),(1391,114852565098911130903347229),(1394,1458215),(1395,14496825477),(1397,37783396443447944108728380),(1400,314472436869243447634991497248),(1406,96718751334932020552007711),(1408,1148557009174143198),(1409,1153060609606951100),(1410,123709487841416),(1411,8855473099851636269140),(1414,299617157098894243277373513760),(1415,11946737727),(1418,1148541614534877394),(1420,8560068465856640852101),(1422,123709958054086),(1423,14093884496542821785631),(1425,8053497897),(1427,9445881516150320775340),(1428,106390158035981287140532256),(1429,2576153251072795879985242326941728),(1430,9408843898520101027960),(1433,65289669037080275546341511),(1435,1004420928095117432),(1436,119860593524800),(1437,62870636594536924620849285),(1438,15503769769),(1440,972895730905170079),(1441,14020088509750529499195),(1442,1040453574143418569),(1443,122060220833993),(1444,1148557009375576286),(1447,1004420922859847710),(1448,108203214755541699262603271),(1453,1157494381789184064),(1455,7748752016770491319457928652120096),(1456,108312969494662),(1458,1085491218744901801),(1460,118761685827679),(1461,122060287959219),(1462,118761684983879),(1463,14093884494345342033979),(1464,2535603292888472296341775363342365),(1466,77380661434358721370620077),(1469,122060287959187),(1471,972895731106521223),(1472,118761685950662),(1473,122060220833990),(1474,1139532215585316984),(1475,69521536667095274670841990),(1477,72846304000439192561197192),(1478,1085487370991116408),(1480,122060220711059),(1482,122408425186410819356295234),(1483,119688342092277903713206338),(1485,8855446076609772716231),(1487,1153061708312854651),(1488,1040450275608510599),(1489,70125667467949770584162437),(1490,72846340893919642727358599),(1491,8560262142083443769477),(1492,287231409033736143941413781536),(1493,1080995317645164735),(1494,77380661434356521609445582),(1495,140202833797318),(1497,972895730502271123),(1498,14093884498194169970782),(1499,9445881522748665798861),(1500,53198639737299335484866695),(1502,515036254945552998896938057792),(1503,127558852427951),(1504,106389051190798420002734111),(1506,1139534415213011145),(1508,2535600813381616266739538607964192),(1509,1801456345166266374),(1510,106389936675054051691864093),(1514,1728702),(1515,1085485721992159433),(1516,14130777986341454708796),(1517,38388007003775089955758153),(1518,1139538264241643693),(1519,314474553264218049226603929629),(1520,103366958029716727928528918),(1521,309514329740854972839673200669),(1522,131404995559591),(1524,2576153251072795861969193006268445),(1525,118761685827750),(1526,950370032092782724),(1527,972895730300952708),(1528,812121612837113087063264665670),(1530,139653412757623),(1531,118757927297159),(1533,14093884491596093440062),(1534,115457101755155197662339103),(1535,2292184663456931934276724996833312),(1536,972895730502000735),(1540,106390158035979087915786269),(1541,9408911456363406213310),(1542,14315015698960621871108),(1545,9445881521099398504670),(1548,123314344747336099095494722),(1550,2393564521407059343750802237030431),(1551,8560239617486827618436),(1553,118761685926095),(1556,999917878962151559),(1557,77380661420845722727334094),(1560,1139528917520589001),(1563,9445872508950931800237),(1566,77380661308244735987212496),(1567,77380144857966262831538351),(1568,127008023134409),(1569,9408852908469007302810),(1570,1153061706366836926),(1572,111225344864159680946511889),(1573,122060489294039),(1574,111225344864159681416273961),(1575,72845344589573134576918664),(1576,118211661340804),(1578,65289927291497307614773383),(1579,9445818456959444779153),(1580,14899929301),(1583,1360019),(1585,9408979022453182972082),(1587,981897982156111924),(1588,116560313417863),(1590,61147003104704681136571173945312116802),(1591,999917878961578119),(1593,118760745992327),(1595,118760745992232),(1596,15101141152),(1597,2576128491667288936085707345477676),(1601,67103352950438944727679108),(1603,871547570167862407739535269919),(1604,963883583378350217),(1605,140203907670182),(1606,1062977070576328868),(1607,71335183601388607151308932),(1608,134705074331846),(1610,118210990252192),(1612,1843368),(1613,13355950214),(1614,122060287959206),(1615,123708548391071),(1616,15089914069593136472110),(1617,8560257638483816398993),(1619,122060220711078),(1620,972895731106242695),(1622,1035941177416278183),(1623,106390084249006641502658592),(1624,14020097521899197530172),(1625,106390158108042179981795401),(1626,1035941177416278194),(1627,1035943926598009031),(1629,1035941177416278159),(1630,16175145185),(1632,14093884498193834369118),(1633,106389051190801168849281056),(1634,108205871149742556915228742),(1636,108203399286036679835312166),(1639,315820256148460409418912161102249963167880),(1640,111225344855152482161532945),(1641,810745797917704222),(1642,9371648620262064889941),(1644,9408924972109151125670),(1645,140203907670214),(1651,88521356574736),(1652,1157564208629153856),(1657,9482765963555997745204),(1659,1099010816069132484),(1661,1153061708313116795),(1663,815237302916988956),(1664,9408924972110828871878),(1665,15503532179),(1667,1099010815397568681),(1669,132504305901737),(1671,140754602934431),(1672,574468258824028433212132106404),(1677,1085491218744918185),(1679,12148088967),(1681,12819202207),(1687,123153423269941),(1688,138546787024924),(1689,132503634845865),(1691,88521222651934),(1694,123705863176220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611284 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226a1b2c3650d3d 0x29e22f8c5511586 0x1cec1b186858cca 0x120435d81048d23) (w 0x4dc3de87d3072a 0x1a7c26e823f0272 0x123c3488835109e 0x17c41b2844706ea)) (q (w 0x1cec1b1835f047e 0x192c342884e820b 0x1a1627d83fe8903 0x1cec24081051082) (w 0x41634f836306be 0x1a7c1af873b0d09 0x1a165c185d28903 0xdd441a8131091e))) (q (q (w 0x8fc2f88365088e 0xd8c240884106be 0x1b8211fc73b0d3e 0x210c41a84d5108e) (w 0xd7c39d823f0c9a 0x1a14082423f8d3e 0x1cec1af823f0fe2 0x23941ea41058d3e)) (q (w 0x1d6c304864d12ba 0x20d409b84ef091e 0x100418483ab0bb6 0x1cec22383751896) (w 0x1f4c2e984370d3e 0x104c19e8c6708e2 0x283442085cb107a 0x108c1fd423f820a)))) (q (q (q (w 0x10dc34f873b0613 0xd96082833d18ce 0x158c2ca82f7102d 0xd9441d83ab1136) (w 0x28342e5833d047e 0x295440b4105820a 0x20ec1d5823f8ac6 0x213c421883f1882)) (q (w 0xbde325864d0c9e 0x20ec1d5823f1135 0x2cf466d8722847f 0x134c58c83b086cb) (w 0x29540bb8d030442 0x1fc443d8c1c8903 0xe9c2e08a79106a 0xb0416f84810e46))) (q (q (w 0x154439d844706ca 0xd9619e823f1082 0xb3c2ad830f102d 0x20fc1dc83651086) (w 0x154439d823f0612 0xcf417b88410826 0x126c4af84e4847f 0x340c26942f78772)) (q (w 0xb9c2b188170182 0xc24200883b1136 0x8fc42782f7107e 0x18cc39d844706ea) (w 0x104c082884d0aa2 0x724175423f9082 0xeac0e4c89b19b6 0x10e421b823e85d7))))) (q (q (q (q (w 0xcf424284890652 0x31e211fc83d020a 0x212217bc23f0a02 0x157440b830f82e2) (w 0xaf417b883b0ac6 0x177c63342f7847e 0x312c47343658716 0xd9441d855d1092)) (q (w 0x8fc27d82bd05ee 0xd1a11fc33d0e76 0x119c63388e70716 0xfc217bc23f067a) (w 0x205c19e8c6706c6 0xd1e44d883b0ac6 0x126c272826b0eb1 0xd1c19482eb109e))) (q (q (w 0x20ec44d8563102e 0x154419e844706ea 0x20fc17b8841081a 0x2862175c23f00ca) (w 0x154415a86450a36 0x149c2f583f0868f 0x154415a86450a36 0x414175833d068e)) (q (w 0x149a1a3c87f047e 0x24c42c1448181e6 0xd1c421855b102e 0x8fc03282f707a2) (w 0x123a11fc2eb05e6 0x21043de840d095a 0xdd4633838b071e 0x2134319833d088e)))) (q (q (q (w 0x20fc327823f020a 0x20d2175c73b168a 0x103424782f7826e 0x119c23788410fa6) (w 0x2d1441f864f05d6 0x18cc39d844706ea 0xbae082884d047e 0x121421b842307f1)) (q (w 0x441f836505b6 0xcf439d82eb107a 0x3262175c23f020a 0xd961b1834787e2) (w 0x20f400083fb107d 0x1cec6338467086e 0xd9427d823f067a 0x12b65c1883e86cb))) (q (q (w 0xa0c62245018c9e 0x32cc3f8884f0d7a 0x20ec22383751046 0x195c3ca87611082) (w 0xeac19484850a02 0xcf417583651736 0x18cc424823f0e76 0x12142568105109a)) (q (w 0xd941d58b9b0652 0xbac082833d0e76 0x119c44a8c668a03 0x20fc420883d0786) (w 0x100c2078417082a 0xcf4175883b0a02 0x2d4060832a85d7 0x1cec21b840105ce)))))) (q (q (q (q (q (w 0x414244833d090a 0x1cec62c448986ca 0xbdc3e944898912 0x178463342f788de) (w 0x193c41e848f05ee 0xdd4244883f0002 0x8fc319833d088e 0x21341b2884105d6)) (q (w 0x2d1441e42eb820a 0x105c209883f1076 0xd9442082eb081a 0x1cec5a342eb8e76) (w 0x104c41f883b107a 0x12b217bc40d082e 0xd7c1c5883b081e 0xcf439d846718ce))) (q (q (w 0x319a1b2c2f71082 0x20fc41d838b1896 0xd9441e8001082a 0x1cec20182f71082) (w 0x312a17bc23f067a 0xcf439d88c70846 0xd9639d842307fe 0x472244c8831069)) (q (w 0x1fc4200875f010a 0x10ec21b88350262 0xcf439d839518ce 0x1934247812506ca) (w 0x18cc11f82eb1086 0x111c1ba8105109a 0x2e0c242411d85ee 0xeb4194835f0877)))) (q (q (q (w 0xcf439d84dd023a 0xfea08ec365020a 0x1cec27d88e7086e 0x1d7a08ec11d1082) (w 0x1224558443798d2 0x11ac21b8a45109e 0xbdc11f844708ce 0x41442682eb06ca)) (q (w 0x11ae487861a886f 0x213c43e8c491069 0x163c1b187bd08d6 0x13fc21b8c670726) (w 0x1e0411f833d0e76 0x47442487b50f26 0x19341b2883b05ee 0x41442682eb1086))) (q (q (w 0x12141e183f8886f 0x10dc1d58b9b0652 0xd9408e833d0e76 0xca421d4437820a) (w 0x10dc27d83ab1736 0xcf439d8365023a 0x10e4379411d820a 0x208c24581250fe2)) (q (w 0x18cc22384dd091e 0x21342ed88430c9a 0xeae6228c6686cb 0x319c33b836319f5) (w 0x13fc23b84671106 0x20f419e873b088e 0x240408e883f0002 0xbdc11f86570f1a))))) (q (q (q (q (w 0x1934082884d0c66 0x10de41a82eb1086 0x1fc423782830755 0x210435e882306ca) (w 0x111c1ba85db086e 0x2134319833d0e76 0x20f417b82eb020a 0x8fc08e883f0002)) (q (w 0x1f4c2f188e286cb 0x4e409b87f10f7a 0x111c1ba848f1046 0x210c3268633067a) (w 0x441e82f705d6 0x212411f811d107e 0xeae082884d06ca 0x20d221bc46711cd))) (q (q (w 0x212421b88410756 0x20fc000883d06ca 0x31ea1b2c23f023a 0x2abc2c585e503ca) (w 0x212443e824b0f7a 0x119c21b87d30726 0x6c437a884108ee 0x246c3b087810daa)) (q (w 0x1e2c3ca87931202 0x196c55886570f1a 0x441e8365109e 0x193417b811d107e) (w 0x18cc11f82eb1086 0x211441b8105109a 0x212c082c44706ea 0x109c0a48522823b)))) (q (q (q (w 0x47453f41b19932 0x20fc39886da83cb 0x100c2078c9907ca 0x2b7211fc83b0cae) (w 0x92e2d689e11236 0x75600081d5107d 0xbae0008baf107d 0xacc18d857715b1)) (q (w 0xf2403188c7072e 0x107c5bd83fb02ae 0x441f84bb05ba 0x1e741cf824a85ef) (w 0xb0417b884f1482 0x20fc23082570c66 0xbde421864d0002 0x12444278bd91981))) (q (q (w 0x18cc17b8b1d175e 0x441f846104ae 0x1e3c3b542f79086 0x19dc32c8c2a86cb) (w 0x1e340ea890105aa 0x2ac432b8491109e 0x1af409b84131792 0x210c32682f71082)) (q (w 0x20fc31986710bb6 0xbde12b84610002 0x104c0ea84911791 0xb6c2308257026e) (w 0x756000883f05ee 0x21045d782c91931 0x176c17b82db03aa 0x319a0eac001107e))))))) (q (q (q (q (q (q (w 0x21ac641862d02ca 0xb8425d843f07f6 0x2ac442782eb05ce 0x11840ea883b082a) (w 0x596000883f04ae 0x183432e82430a71 0x278412d8b430cee 0x195c3c6878b1202)) (q (w 0xb040b288430c9a 0x2ac4427883705d6 0x2bac3c783d5054e 0x11843198257082a) (w 0x1d6a0b2c1d51076 0x4dc277848f121a 0x10540b288410702 0x18cc23081d51076))) (q (q (w 0x241c26a416584ae 0xdd41c0883b03ab 0x18cc33b8605091e 0x116c0b2883d04ae) (w 0x316441f42c9826e 0x1e8c4ec86570c9e 0x18cc5e484910592 0x116c0b2883d04ae)) (q (w 0x32414642c9826e 0x20ec1e18b7f0172 0x100c2068417107e 0xb260b2883d0592) (w 0xa62175c11d0535 0x32f42f942998af2 0x19642d58815020a 0x20d413b8a670d36)))) (q (q (q (w 0xbde42685951096 0x212c34f83c91881 0x1a2c2f486868727 0xe3438b8c66873f) (w 0x154448285fd023a 0x212c34f81e90b2a 0x3254084814a8757 0x1a2c26a8309098e)) (q (w 0xe9c63383c90cce 0x18fc08e8399071a 0x7a43c888350b2a 0x205a084c84b0d3e) (w 0x17642ad81d90e56 0xca41c9884303b3 0x4242fb83ab0d5e 0x212c34f81e90b2a))) (q (q (w 0x314420043938aa2 0x1a7c0f485950dda 0x210c2ad88171096 0x231c633836d04aa) (w 0x4242fb82f30726 0x212c34f81e90b2a 0x76440542558aa2 0xc843f782b10a36)) (q (w 0x1abc08485f704aa 0x19418e85510756 0x1a7c0f485950c7e 0x133463341099096) (w 0x156c40541d9898e 0xc7437682b7102e 0x1a7c0f4859500ca 0x146c42142559096))))) (q (q (q (q (w 0x154440b802b0ab6 0xe4e1588c668057 0x2104679841f0b85 0x319a1d5c84b0d3e) (w 0xeac40a84791242 0x19a4032831d1082 0x18fc2ca802b1a66 0x424425869f03d2)) (q (w 0x1c9c0c38224863b 0x231c3a48c668757 0x1e2405a814a886f 0x84c06e89af192a) (w 0x7fc699831d09ba 0x42412a802b03f6 0x1a7c0f4863f0b2a 0x21ac0a5402b9096))) (q (q (w 0x325421b8789016a 0x84c06e83ab135e 0x7fc0fd84230ae6 0x221206ec06b1a66) (w 0x1bb406e41098216 0x3762ca884b0d3e 0x172a085c4d51095 0x212c34f829b17ae)) (q (w 0x20d406e810a83d3 0x1c1451788c681bb 0x1fc43e983a71946 0x4e409881370f7a) (w 0x21042b9884b0d3e 0x2fa212ac0dd0f22 0x88c3e9849104da 0x213c44f810916f6)))) (q (q (q (w 0x2fbc64a878902ba 0x1bb40cf82f502de 0x1cac211806b08ca 0x165431f869f09aa) (w 0x20f420985d30ae6 0x1e44420884b03d2 0x100206ec25501ba 0x37441a4109876e)) (q (w 0x16ac169887c81bb 0x183413688dc83d3 0x278448d8aaf0d36 0x174c20986570f16) (w 0x1934015869f107a 0x172c14d42559096 0xf62169c84b0d3e 0xe4636861309be))) (q (q (w 0x18345af869506fe 0x1a7a01ccb290072 0xffa18ec84b0846 0xac4185437f918e) (w 0x18640ae86290a56 0x13542bb84990b46 0xc7441a884b0d3e 0x1a7c0f4884f0757)) (q (w 0x1a7a0f4c0dd1096 0xe4a21bc84b1242 0x15dc035831b10d6 0x212c34f831d1932) (w 0xf2425983088727 0x12cc58e4439918e 0xe4c1cb843918ce 0xe4e425869f086e)))))) (q (q (q (q (q (w 0x231c0ab80570625 0x11b405c81050192 0x20f414d8c31056a 0x1a7c1c988410826) (w 0xc7406e88491096 0xad412a8842820b 0x1a465183130ad2 0x1a7c5b480fb0f7a)) (q (w 0x212401582f31096 0x7a418e883501ba 0x1a608283ab109e 0x179430684e3155d) (w 0x1e0429c8039051e 0x278448d824b0ec2 0x1e2c3ca879312ba 0x20f42e986570f1a))) (q (q (w 0xb5416d82d31086 0xf9c42288370582 0x20d401582f30d3e 0x192c0f480dd1092) (w 0x19c442583ab109e 0x1e042ee4039820a 0x195c63387930cce 0x1ef42e9838f0736)) (q (w 0x3ec1ba811d05d6 0xac34f8b6900d2 0x7a418e88490c7e 0x414425884f0c96) (w 0xeac41a80dd0d76 0xffa01cc8410072 0x1fc425e88dd0a8a 0x1a5413682770c1a)))) (q (q (q (w 0x2dac11440698d36 0x92c29f826d02d6 0xb0416d884301f7 0x1a42488b1d13c2) (w 0x195c3c589e11236 0x41401c8bc50ba6 0x7a41d5884f0c96 0x3744248835063a)) (q (w 0xae015884b0d3e 0x2fb201cc4bb0b01 0x132c5a4406980c6 0xa9c53540dd8b8e) (w 0x13e027867e820b 0xbec18180330559 0x127c1bb84e48067 0x17602e8b3a83d3))) (q (q (w 0x476289811d0a1d 0x2dfa12ac3b71225 0xa3e1e1883b0836 0x2e02156c0b90f11) (w 0xf41fe42d3807a 0xf0c06480b90f12 0x105c14742eb883a 0x111c095878909d2)) (q (w 0xf9406489950172 0x1e543b086450a9a 0xf441f3868f12a2 0x124458a88411846) (w 0xf0c20e83fb098a 0x210c064823a8607 0xf0c32b864d0172 0x224218ec065083a))))) (q (q (q (q (w 0x105c14783938172 0x2c544208303063a 0x234a181c41d0786 0x18c4319884d0a9a) (w 0xc2c61184c50606 0xc0e20e83c307f6 0x246c34c82771069 0x105c32584e90eb2)) (q (w 0xc76095802b1076 0x1bfc13b870b0465 0x82c34c82ff030a 0x278448d8a110a7a) (w 0x13520c2c7590eba 0x24641a80910aea 0x61427683811092 0x18043258845106e))) (q (q (w 0x105c21782a51086 0x1164095802b1076 0xae40ec87f1063a 0x213c2ff80af0922) (w 0x12cc42080650606 0xf0c2e583e50a9a 0x3143e98631083a 0x2e02057c633109a)) (q (w 0x316420e80af0582 0x2be20e83c31846 0xf920c2ccf305ed 0xf0c32085cb0122) (w 0x23244ca4091883a 0x105c32b87950ec2 0x2bc03283d1051e 0x213432588350922)))) (q (q (q (w 0xf0c611884f0122 0xe4c62c8303083a 0x84c0ee82868417 0x162456489b10bf2) (w 0x32427c8675053e 0x78405c80e31202 0x23e448884d50f5a 0x1f4c44182770252)) (q (w 0x12cc06287f111ce 0x20d41058841122e 0x1244048884d0cb6 0xf0c62c83fd1846) (w 0x213c32582eb083a 0x2442048c0af0606 0x38c2488149104a 0x1f4c441812918b2))) (q (q (w 0x192c175841d018a 0x213c13b80911092 0xb244ca420b8606 0x1941e8820b1082) (w 0x472105c0911092 0x210425e82338286 0x82c3f889950592 0x19420e83d10d6e)) (q (w 0x19c404888490606 0x2934504420b906a 0x111c3ca82c107ca 0x2c34247865716d2) (w 0xf0c09b84170702 0x213c3258065083a 0x24442480af0606 0x1f4c015883b0c82)))))))) (q (q (q (q (q (q (q (w 0x20d4105884d018a 0xa3e1e18916815f 0x1df462481b10f79 0x92c5b6811285d7) (w 0x21f413b82eb1236 0xa3c11d87f11086 0x2bc42084190172 0x2134015883b106a)) (q (w 0x192c04888490416 0x10741e18303109e 0x319a032c84b00ca 0x12e4633409188e6) (w 0xf8c42640af8966 0x2fec51b881e8417 0xa3e3198cb08477 0x2eda175c66b1855))) (q (q (w 0x77450a42f78d5e 0x77633286a913e2 0x77217fc3771781 0x242181c6410d5e) (w 0x100c547409188ce 0x116c31d8540863b 0x51404043938cb6 0x1232040c09f0146)) (q (w 0xc8419488930f56 0xeae1d1831905e2 0xf8e28d856b0c31 0x106641d80c30fb5) (w 0x11f21a6c34d0af9 0x14a0dac239036a 0x2a4c08d40538736 0x46e10980ef0452)))) (q (q (q (w 0x214211cc13716e1 0x1a241f783ed0c26 0xb7c37143ed93c2 0x14a40e1821e85bf) (w 0x90445441c382c6 0x83428d80b10c5e 0x70c0d440b18c8e 0x191c106851b02fa)) (q (w 0x1fe2058caa70162 0x191c0e1c1670d72 0x1dd40bf8326843f 0x146c10f87250a96) (w 0x1e1a120c0b1041a 0x1d5c3b187670512 0x87c47f87390ef2 0xfbe058820d0a36))) (q (q (w 0xa141cf87c50a4d 0x2efc2eb8a1d0b2a 0x5fc2a5854905ca 0x2f74323820d05be) (w 0xa7429342858a36 0x87c12082850b2a 0x90605886470a36 0x8c44df428587de)) (q (w 0x5fc10f87570e6a 0xa14160854b167a 0xa7a142c0b10a36 0x15242a3817f0386) (w 0x70e05886470a36 0x1e140598a1d1065 0x90463186650b9e 0x191c106851b17ba))))) (q (q (q (q (w 0xb7c15f40b38386 0x2864294816716c2 0x18bc1e783250b52 0x191c106851b0b0e) (w 0x70c2e080b30162 0x1fe416f829c8167 0x146c0b1852d0052 0x152a0e1c0b10c8e)) (q (w 0x83428d817f1592 0x134c64c828482ff 0x70c05980b102fe 0x8345df851b043e) (w 0x55c3bb40b38196 0x5fe17386e282af 0x1e1a10fc0290539 0x240436a84531932))) (q (q (w 0x1cd42b185030f1a 0x310439b42418c96 0x16543b189bf0482 0xc8c1508777006e) (w 0x59c2c4828d0e72 0x19bc10f852d0a4e 0x151c0be81c30352 0x191c106854b167a)) (q (w 0x2cc0bf80cb0162 0x59c3fc40378a36 0x32c0588647053e 0xdc16d851b02fe) (w 0x150c55340378166 0x11fc34540b1806e 0x59e11888628167 0x83406388ff02ad)))) (q (q (q (w 0xde05b80370ace 0x2ad204ac09510c9 0x10fc425417d8256 0x212c000883e8387) (w 0x6c460421f907a 0x15d424042419162 0x26f2142c2b50c8a 0x89c0ce828d8426)) (q (w 0x15c4292806b0dc2 0xb961cc831a85bf 0x218216fc17705bd 0x161a192c5950ae6) (w 0x74645d8c1303a2 0x26bc37082ed07f9 0xf3e35881dc873f 0x1a6c42185ab068d))) (q (q (w 0x12f43f882770226 0xccc5f843478922 0x1e3448080a70daa 0x192c32b8795149a) (w 0x1c6402640a78c66 0xcce31f87ee809b 0x41a1f7c6451035 0x10944bd41078aee)) (q (w 0x10e63578b74886f 0x169a059c6410165 0x1abc384443b8906 0xdc62688370887f) (w 0x412232c1b50bf5 0x41c2e841058822 0x9d62aa8274820f 0xd32235c34309f9)))))) (q (q (q (q (q (w 0x1014446434d8caa 0x92e328824a88df 0x3aa23ec4290b05 0x15d417a40eb824e) (w 0xbd630e883a824f 0x1206451855911b1 0x31c0af89db0f05 0x156459e8843016e)) (q (w 0x31e2241c55105ea 0x213403687d3028e 0x57424c44858036 0x12b6158831a8913) (w 0x210a058c0b1061d 0x157405882ef1256 0x120c2a882f50ab2 0x276c14f40b1845a))) (q (q (w 0xbbe06380b702be 0x1ac1678127109d 0x276c68d815685eb 0x31c05b815f05de) (w 0xbd42448524861f 0xc3c3f88485109e 0x2c41168551193e 0x2c61f380011932)) (q (w 0x88416f81710555 0x21a20b8c52502ba 0x252463484af0756 0xb044a980e3028e) (w 0x25f40e582a5060e 0x176c2ac825310aa 0x13740b8826510ba 0x154400d83d107ce)))) (q (q (q (w 0x2c60588c990002 0x154418782ef0905 0x326400080b10432 0x5746888d0a8163) (w 0x72e2a988d882e3 0x88640085531009 0x1cfa0e5c1cb11d5 0x2ed2129c6b30cd6)) (q (w 0x1e1459342ab8882 0x161c0e7854885bf 0x340ab41cf8c46 0xa3c13d880885df) (w 0x193c32d84ab094a 0x1e2c48d878d1202 0x1ac425881dc84f7 0xdf4661428f8976))) (q (q (w 0x1fc2cf834885eb 0x215c0588858860f 0x1ec029430f90ca 0x38c01e88ac80a7) (w 0x1e6c210814315ce 0xd441a787688693 0xd4668381a8869f 0xd421d5c0f31396)) (q (w 0xeaa1a8c62b0426 0x1a1d5c2230426 0x18b41ff8a7917ca 0x133c18484230c4a) (w 0x132409d80aa800f 0x143c19e85128157 0x120e313895a8883 0x29fa23dc47b118d))))) (q (q (q (q (w 0x23ba242c3c508ce 0x8b469844898162 0x101413587591812 0x233c47780010aa2) (w 0x23bc47984d50912 0x57c4ed876284d7 0x8b442680c7016e 0x9ac46c855b1062)) (q (w 0x219c47780010aa2 0x31c05b876284d7 0xb5c0e544899a3e 0x5742a885250902) (w 0x9ac47780010932 0x9ae26a88668397 0xa520e5c8ef0396 0xf5c1ec83bb077a))) (q (q (w 0xb5e2118c72852b 0xef621083cb1629 0x9ae477848904d5 0x205a240c62106a1) (w 0xf9c26e883d08fa 0x18c02b82ac8913 0x20fa156c83d1076 0x104c206883d00ca)) (q (w 0xe1c09784ee8963 0xb3c3268656870f 0x116c4ca44c79086 0x13263ca876109ca) (w 0x1bfc3bd8bdb05a1 0x13241a6838106fa 0x184c1df83e9039a 0x20dc42288f71032)))) (q (q (q (w 0x1dfc3c589e10d12 0x7363198655081e 0x14cc179889b1095 0x18cc326872885a3) (w 0xd361f3869f109a 0x16dc58f86f71795 0x103c1638559014e 0xefe1e083bf0c1e)) (q (w 0x13260a184c30239 0x1acc28a80f10239 0x20f412a858481e3 0x956425840f0162) (w 0x13362f9856f1931 0x167c33a8785173d 0x210c2e084cd0b12 0x1e2c480868904aa))) (q (q (w 0x1acc207820b0f1a 0x319c27a84f70922 0x20fc32784bf096a 0x21340a388830c66) (w 0x210442584bb0d3e 0x2d9464c4255906a 0x20f441d82af099b 0xbcc0e4825489a7)) (q (w 0x20fc63380b109a6 0x212c25d84b5097e 0x29240e841c99082 0x170412986ab11ce) (w 0xab43d541d18d66 0xa841854255907a 0x20fc15882dd077a 0x205c05882991a36))))))) (q (q (q (q (q (q (w 0x156c3ec82550856 0x210c44d82bd05a2 0x746425855103a2 0x19cc24682b30999) (w 0xe8c285898510d6 0x51c03283bd0056 0x1acc0e184bb023a 0x213444183648533)) (q (w 0x111c41d841508f2 0x21ac6148c66855b 0x319c1768ac0857b 0x14246889285a3) (w 0x19415e82d10652 0xaf6359811d028e 0x240444186590ced 0x51c41a84470d4a))) (q (q (w 0x3c444985c70f1a 0x18cc0e186b30416 0x82e420884b109a 0xb462c5824307d1) (w 0x20ec42089071931 0x11dc06786c48617 0x2ebc1a3884e86cb 0x2134425869f163a)) (q (w 0xfa664387f0868f 0x8a408d817b0351 0x28f208dc4db1a46 0x12d613b81310946) (w 0x13361ff82dd1935 0x231c3c483991745 0x312c1e5806905ba 0x21ba269c3fb07fe)))) (q (q (q (w 0x195424d82890a6a 0x23e413b87f089b7 0x212c3258491097a 0x13de4c5884a89eb) (w 0x1d0c2b7832d06a1 0x79c27b88170dc2 0x13dc40b8177044e 0x5740bc878883cf)) (q (w 0x23ec2b583e30042 0x1264310862b042a 0x860bb81e7044a 0x133c27681310fe1) (w 0x8408541798922 0xfa44204021906a 0x79e24884bb099e 0x51c15e82ad0a15))) (q (q (w 0x21ac08e829911ce 0x84359842103a2 0x10840e942999096 0x74e14c810f1572) (w 0x220c41d84151551 0xa40a38b650fa6 0x18d4085888715ce 0x2dec14c884f1096)) (q (w 0xa6621083fb076e 0x14bc0d381910401 0x249458185f90a4e 0x21dc4ae83d5054a) (w 0x51c2238a0d0f1a 0x315c28584150efe 0xac679883b023a 0xedc3148299109a))))) (q (q (q (q (w 0xfec47386250c3e 0x210c326842110d6 0x176c42586350042 0x21320c8c1d309ba) (w 0x13742ed84f5030a 0x61625d884f0922 0x18d432684150efd 0xce45b2816883a7)) (q (w 0x15cc39382b10fb2 0x27640e9883b0403 0x12ec05781850f5e 0x212c01088430322) (w 0x342c24c884e815f 0xf5c30782a5096a 0x1d6c4ae84d51752 0x84421864d190e))) (q (q (w 0x4c442584b10c6a 0x2104015884d08a6 0x15cc2694185815e 0x61621181850922) (w 0x2d43c481750439 0x5140ff806700ba 0x1f4c3de837509aa 0x4c45368a5d09da)) (q (w 0x20ec3bf87950ec2 0x84421864d030a 0x18d405788410962 0x19c093405d9096) (w 0x1f4a0c8c3830f7a 0x114c22a884d105a 0x12640c884ef088e 0x1dfc3ca876109aa)))) (q (q (q (w 0x12c401088430c9a 0x1be20c8c84b0c6a 0x8762ed844708a6 0x1742518191109d) (w 0x210409881851076 0x1ac093405d815e 0x205c09884db109e 0x72c44d855b1082)) (q (w 0x1a7c10f80b10812 0x84421805d107e 0x133202ec3d11096 0x123c1c0883b0846) (w 0x210c326813108a6 0x5943e983d1043e 0x18d401082cf1092 0x2b9a057c05d1096))) (q (q (w 0x18b439281470842 0x10841de8baf07f6 0x1d840f380af1082 0x87c31a84c70f2a) (w 0x21240b287d307a2 0x212c010805d059e 0x51c435847a815f 0x210441d84bb175e)) (q (w 0x2bc2018413082a 0x87c42481650fa6 0x212c010805d059e 0xda401c40af87a2) (w 0x844248335068e 0x168c0db4127909a 0x18fc2d585a504ce 0x1e04332883718da)))))) (q (q (q (q (q (w 0x21241c081790f26 0xf44167821f1082 0x19343bf87950ec2 0x20ec20a80211086) (w 0x212c31a884d0056 0x111c17f82f5092e 0x1d84424838109de 0x49c42081310f2a)) (q (w 0x19343bf878b1236 0xb3c10f86351086 0x105402e83d10042 0x2bc426802b1076) (w 0xe042778a631096 0x212409388410262 0xf4402e82cf043e 0x1e543b0878b1236))) (q (q (w 0x84421864d0efe 0x2134015883b082a 0x2be4258635015e 0xb042488b1d1081) (w 0x246c1258bfb17fa 0x49e13b80211086 0x51c42681650fa5 0x20ec64a88410056)) (q (w 0x131c0e984d50826 0x2bc42781270f16 0x17442482cf043e 0x18d41e880211086) (w 0x327c420405d9096 0x74c209883b09aa 0x212c2ed8635098e 0x21f407d40af9086)))) (q (q (q (w 0x189416086f3109e 0x245c25e81430f36 0x154c2ed864d0842 0x278401088431096) (w 0x154c3268cc481f7 0x176c43e88431096 0x2f5420041278042 0x196428f884c82cb)) (q (w 0x2f345578cc10fa6 0x1d8448d849103b2 0x1a3c35d88410f2a 0x2bc3c580fb0bb6) (w 0x210c4258553043e 0x1743f883d10042 0x1bbc08281e282f3 0x278c26b81ab1076))) (q (q (w 0x4241368d230846 0x20dc422816507fe 0x1e043c6895d0c6a 0x87c07d88410f26) (w 0x21f45b783d10aa6 0x2bc3c5891b0bb6 0x210c326805d0fe2 0x4260bc884b0042)) (q (w 0xb04125826d024d 0x2bc3c589e10212 0x84421884b0aa6 0x1ef2084c05d0fe2) (w 0x29e40a085ab1892 0xac332883b0de6 0xa0c26781970d7a 0x1e0407d8109109e))))) (q (q (q (q (w 0x87c057878b0f26 0x210c42585db0aa6 0x1743f883d10042 0x50452c84ee815f) (w 0x18b44ad40fb824a 0x133c2e382ed0802 0xdc41768c0a8213 0x1cb43de80850212)) (q (w 0x212410e80fb0242 0x213c2678283015e 0x1d84179805d0fe2 0x210c326877f0f2a) (w 0x212c31a84150042 0x1acc210823281f7 0x15e42694109899e 0x3ec41d8423000e))) (q (q (w 0x213c26781091082 0x2bc424805d0fe2 0x88c6838d22800f 0x187c31686290216) (w 0x212402e87f107f6 0x3ee1e8821f015e 0x15d4685846b02e1 0xf4413c8d231a66)) (q (w 0x42601080cd0d1e 0x33408484810445 0x212c07d842309aa 0x2bc424805d0fe2) (w 0x1e1e8821f000e 0xe0c426802b1075 0x4e427484ed08a6 0x135207dc84b0962)))) (q (q (q (w 0x1b2a084c84b03fe 0x284052811900ce 0x1ec043804f0212 0x4ec07d87bd0742) (w 0x1e543b08bcd0fa6 0x76442084b10cae 0x87c0038491097a 0xf4401088430c9a)) (q (w 0x1743f8884b0c6a 0x2d82003c0af1092 0x67c6678025016a 0x7fc64a8085014a) (w 0x1ac0a083a71512 0x88c08b84d2804b 0x136c41f8423192a 0x1ef409c848119a6))) (q (q (w 0x33442084b1004a 0xac40b884d193e 0x1c2a8889b0ab6 0x210c42580af1092) (w 0x1e02e87f10042 0x472012c6210d15 0x9d2015c13f0386 0x5443c5827b04e2)) (q (w 0x18cc326840f0efe 0x20ec212823280bb 0x20dc015888300ba 0x19434f884d107e) (w 0x8fa015c84b107a 0x276415c84d5193e 0x40c55780910f5e 0x193401584910982))))))))) (q (q (q (q (q (q (q (q (w 0x213432d86331086 0x1a7c35b82cf1092 0x1a3c425883d00ca 0x24cc263402b821e) (w 0x212c31984b109b2 0x794483405d90fa 0x103c26a883b010f 0x1fc413b84af12aa)) (q (w 0xb3c02e88410056 0x19434f884d107e 0x212a015c84b107a 0xe8c003883d03aa) (w 0x20fc207883b00bb 0x212c003883d00ca 0x195c02e889a8143 0x84421864d0142))) (q (q (w 0x19434f884d0c66 0x1764258007107a 0x29fc14284470f2d 0x212c032869f109a) (w 0x111c36840a19202 0x15cc53f8365015f 0x1e3448086330142 0x1e2c48d869704da)) (q (w 0x210c326802b00ba 0x1a7c426865b0042 0x212c003883d00ca 0x226c43c8cc48143) (w 0x193434b826d0142 0x213432d883f1086 0x212c41e80650d3e 0x1743c5891b13c2)))) (q (q (q (w 0x28601080070056 0xefa066c3ab09a9 0x1e842c2861316a2 0x18cc3268837108a) (w 0x5a07dc84b081e 0x70c0a1850d06ea 0x1b74520871b088e 0x3ec24884a50492)) (q (w 0x226c43c840f014e 0x18cc41b88451076 0x1a7c4268a9b0fe2 0x20f4032883f1096) (w 0x210c2db85b9000e 0x2bc28640fb8042 0x12440a184250b1a 0x2a6c3f88633150e))) (q (q (w 0x20fc425869f109a 0x111c53f40af80ca 0x213431988831482 0x42642580650d3e) (w 0x14c31083070235 0x1e240818437055e 0x33c2c684b70aca 0x42423b80bd027e)) (q (w 0x10941d180af04da 0x2a6c3f880a101f6 0x1a244f0891b149a 0x1e343c587951202) (w 0x213441f868f00ba 0x212c41e80650d3e 0xae01080070056 0x12c424d82391329))))) (q (q (q (q (w 0x213432d8633107e 0x1c41e80650d3e 0xac42040539096 0x111c1f7402b80a6) (w 0x212416782c880a7 0x1914066405d9096 0x1a7c426802100ba 0x212c003883d00ca)) (q (w 0x137c0e6405d8506 0x19434f884d107e 0x2652050c84b107a 0xac42787f100ba) (w 0x284410405d800e 0x1dfc3ca87610d9e 0x18cc258864d0ab2 0x20fc425869f109a))) (q (q (w 0x1b3a050c83d00ca 0x195c3ca876100a6 0x213431984b10c9a 0x19441f884b0d3e) (w 0x156c2444053907a 0x174050883b00a6 0x210c4258065107e 0x2104003883d0042)) (q (w 0x269c23a83ce80a7 0x286043887880bb 0x20f4029808709a9 0x27fa043c84b000e) (w 0x19f406283e51106 0x23842d882a50c8a 0x7c462482fb0bce 0x1e04043883b070a)))) (q (q (q (w 0x1e543c98901149a 0x212416784c70f1a 0x109c3198843106e 0x135462c883f0142) (w 0x124402e884d1096 0x1ef4010802b109e 0x1c41e80530362 0x239c07b8c42810f)) (q (w 0x132404881a50a16 0x74410580f105be 0x193421380870d66 0x17426e80211086) (w 0xac42780530922 0x1764258007107a 0xc2a043c2551075 0x20ec057c1e509ba))) (q (q (w 0x17418e883f081e 0x1c41e884b0922 0x2bc029405d80a6 0x2be41d8007107a) (w 0x212c032883f081e 0x3c205ec007107a 0x33621384dd0392 0xdd400480490601)) (q (w 0x2441f6850b0de2 0xd343c580d701aa 0x1fc43bf87a10416 0x334264808703a2) (w 0x210c32688370d66 0x17426e802b109e 0x2841188633084e 0x213405e883f09aa)))))) (q (q (q (q (q (w 0x8442580650d3e 0x20f402981b10f7a 0x1c7400b4009800e 0xfb4526858b0de2) (w 0xe143c58795147e 0xb3c26380af03e2 0x2843de80091092 0x18cc11884d50362)) (q (w 0x19441f869f109a 0x1934029805d017a 0x20f442580211086 0x164440b4009800e) (w 0x1c41e8009078e 0x1e41a884b0462 0xbaa004c381091d 0xdac65d40178652))) (q (q (w 0xae2ff8b2a8043 0x22ca029c0bf01a1 0x1ad44f3405d88aa 0x21e2658b2c80cb) (w 0x246327840f0cad 0x55a01bc037000d 0x188450140a19742 0x308c59c839f08e6)) (q (w 0x21641e18c9910d6 0x216c20a8857081e 0x2be1798403082e 0x9643a5860f1449) (w 0x13bc3ad895d0c72 0x72c45940bd88a6 0x131400b40bf9186 0x33622983d8802f)))) (q (q (q (w 0x312a067c49b08dd 0x104c4ea40d1898a 0x3c610a815681ab 0x32545738bb302ad) (w 0x88a07bc42305ae 0xec18940f181e2 0xb6c5d340fb8086 0x193445c41038ada)) (q (w 0x2c43ee41098c9e 0x15e464c410b8fbe 0x35631a80d48233 0x46e229845b0fb9) (w 0x3200ec01d064d 0x4d41c9411d8576 0x4d631c83a8824f 0x18e41dc84050199))) (q (q (w 0x13a09fc01b0396 0x2514440404f8282 0xbba0b2c3970716 0x250a0b8c0130022) (w 0x97442b41798b66 0x17342658a14830b 0x6c600888808323 0xa520dbc69d09d1)) (q (w 0x11fc0b841c392ba 0xe5c0b841c988da 0x257424f8294839b 0x144c0a3848c83a3) (w 0x75619483210a16 0xaaa0ecc1f115f9 0x78e32886891236 0x132c30d83691429))))) (q (q (q (q (w 0x79e268835283cb 0x3152105c2d51681 0xf43af421d85aa 0x8403c8a7b0136) (w 0x1961ce8064843f 0x8ce2e48c3f0d4d 0x199435387010b89 0x30e0618006847f)) (q (w 0x412124c8a9000d 0x1e9c529424b92ba 0x40212ac6390e8a 0x97623082550dd2) (w 0x1a0acc159000d 0x191c00340cb8196 0x34e10c80d284cf 0x1a05bc0b7000d))) (q (q (w 0x190c00340c7818e 0x836106800684e3 0x1a134c21904d1 0x58c003415f82be) (w 0x5a610c816882c7 0x1a131c263000d 0x19b4003427b94ae 0xa6650e8006850b)) (q (w 0x1a101c203000d 0x98400342ab9212 0x3d607a800684c3 0x31a2156c219183d) (w 0x8640d342af8432 0xaee5538006834f 0x1a15ec45d000d 0x2a400342c999fe)))) (q (q (q (w 0xb3e10c85b48153 0x194a175c2190b89 0x1bc00342ed8432 0xbbe10c83f280df) (w 0x80217fcd1f000d 0x9ac00342018432 0x1e029800684d7 0x14aa029c219047d)) (q (w 0x8662cb85fd0676 0x33220e6c38b0399 0x126c3a6423f8c0a 0xc2e16d83fe860f) (w 0xc7622d890313f9 0xcb612b86390ced 0x18a406482ef0a5d 0x183c11c42ef87ca))) (q (q (w 0x196c25442398c06 0x119c4908012866b 0x7219dc29b08e6 0x12e415a831318de) (w 0x107c0b881cd118e 0xcec14d847308ce 0xc421a3cbd7003b 0x3414f829d0232)) (q (w 0x741d183470022 0xa6c23384730676 0x1314352401d883e 0x6c0e541198cd6) (w 0x72e11782488037 0x2b7a14dc40702a1 0x2ce219dc63904b2 0x1fa21a3c8c70e92))))))) (q (q (q (q (q (q (w 0x2d4191410b8216 0x104405e434d8182 0xd4e2d68c4c86a3 0xd9653a81b50be9) (w 0xdae460880310b1 0x10a418982d905f1 0xbe615a80b900d2 0xbe417880fb0449)) (q (w 0xad418d83130ad2 0x1a41e1862d0852 0xcf424540fb8172 0x2e3419f85a885e3) (w 0x1914273896502ba 0x3ec1e28629056a 0xd7c00642f9812a 0xbe637e82f886e3))) (q (q (w 0xc5c19f835f0361 0xad4322857712ca 0x1a41e286290852 0xdc21afc0fb0172) (w 0x18a418b82ad0666 0xcfc17780b2855b 0x189432281b10392 0xbbc34540b3878a)) (q (w 0x169447841b18c8a 0x18941f081b085df 0x1cbc0b58b0e8363 0x246c31685ad060e) (w 0x7bc2f3877d05de 0x233447488d70f9a 0x168c37e88c1105e 0xe3c1b081b10b12)))) (q (q (q (w 0x15cc2b480b306c6 0xad417c82ad0aa2 0x1a41e186250852 0xf1407d816506ea) (w 0x2ce065835f0172 0x11cc4a28b3302e1 0x15c1f782b5090a 0x2cc06480b902ae)) (q (w 0x10d417840fb8852 0x8741ff83130392 0x59602b842905ba 0xec407180990339) (w 0xc5c45e833d0086 0x2662bb8107120e 0x59402b80cb0dfa 0x32405c815701f6))) (q (q (w 0x2cc06283ef0852 0x15c04c4107856a 0x2e40ab80fb02ca 0x3141f784290192) (w 0x32a04cc2b50166 0x26604c8107012a 0xc6c1888057053d 0x32405c89be820f)) (q (w 0xb7423e809482cb 0x32c0b28057062e 0x3242b981070746 0x26415a80b90852) (w 0x41c1d1847c812b 0xc5c16e80b90192 0x10a402b80990ae6 0x32c04a86fd056a))))) (q (q (q (q (w 0x122c03582ce80af 0xa7c19582a3062e 0x41c19e83a300ae 0xfbc06480990ae6) (w 0x10a405980cb018a 0xa5a02bc2b50172 0x15fa04ac6650d42 0x25ac08940998706)) (q (w 0x41e230832c8167 0x1422089c3810f6d 0x10841fd41658702 0x1b6036801a8363) (w 0xa520e4c02d0529 0x23402241ef8c7a 0x23623c89c0808b 0x8764508be11181))) (q (q (w 0x77214bc4b30f85 0x1ac434685a11346 0x8dc64c42ad88ea 0xbcc02683e70482) (w 0xad613a88d6846f 0x1c3415682cd11e2 0x4940a487cd152a 0x26c4340826d01c6)) (q (w 0x26fc11b88e9003e 0x1fa412780c90172 0x1340658865018a 0xf9c120840305e6) (w 0x7e179804d1932 0x19941e681a70d0d 0x22844e28984834f 0x12ac1ab423787ce)))) (q (q (q (w 0x246c344834f0b6e 0x5ee0bd844c855b 0x278448d823f1465 0xfc428e42cd8b5a) (w 0xaf615e851c859f 0x1faa177c65d0895 0x152a02ec11b00ba 0x249a178c5490a0e)) (q (w 0x24ba08ec00d023a 0x326217cc40302a2 0xc1e07180b90d02 0x5244328c490f99) (w 0x33043d88781060e 0x155400f88b111de 0xbe42d681510536 0x230447888d709ba))) (q (q (w 0x5460af851c803f 0x57e1908329090d 0x334214dc2ab0531 0x67c28e42f9870a) (w 0xc460b1827a860f 0x2189c49d131d 0x15c45843178abe 0xcce2ad8000865b)) (q (w 0xcea02ac0550a39 0x3164460433f8cb6 0x1f0a1a7c4910936 0x66c28e435786de) (w 0x11fc23680108337 0x15542ae88d686bf 0x1a3c06182c886c3 0x1f7a164c1370262)))))) (q (q (q (q (q (w 0x1f743f08355160a 0xd5458287fc86c7 0xd8c09487ff0ff6 0x67c06580c30aa2) (w 0x19c09281f902b2 0x67e14282c90406 0x2dc3cc812d0fed 0x67c17f8285018e)) (q (w 0x1fec0588806833f 0x2ebc21382ff8ffa 0xaec0c0804315b6 0x4a43ff82850556) (w 0x67c14282c9024a 0x1f845d7810a86ab 0x60402180c30196 0x67c1aa82ab0576))) (q (q (w 0x4dc00a40438592 0x4c43e7419f8f0e 0x4a43fb42c9826e 0x5606380b7002a) (w 0xbfa021c0370085 0x109c210810b0252 0xbfc4b9801485ff 0x1f1a00ac125041a)) (q (w 0xbfe3e487cd0162 0x2aaa1aac20d1339 0x26d464c436384ae 0x42c09982ff010a) (w 0xd2417483550196 0x83400788ff08be 0x1ea2007c015024a 0x3d421089bf0162)))) (q (q (q (w 0x5607180c7016e 0xcac3d480b10f85 0x3d419183270ce6 0x5406380b701be) (w 0x3e0618125001e 0x222a00ac4d51199 0x26bc00a40f5837a 0x83406180b7033e)) (q (w 0x3d200ac0c7001e 0x348c13c827b137a 0x9c40bd82490532 0x7443c640f5841a) (w 0x280413681d312aa 0xb5c4d782490832 0x23fc3f1802d0fca 0x265431a80c3041a))) (q (q (w 0x4fc0f1873c8217 0x41dc849b02f7 0x1f8c4ca810b0fbe 0x1fa4061820d11fe) (w 0x100c07a826b00ba 0x53c3f6819f17ee 0x30c06580b70592 0x31c0078043024a)) (q (w 0x232007c015026e 0x15d44b140158d6a 0x1763598c3c8087 0x1bf2046c5790a39) (w 0xa7415181570086 0xc8c19587c30ec6 0xe8c0e64043864e 0x42e211820a81eb))))) (q (q (q (q (w 0x6a0a7c2890035 0x132c18540cf819e 0x73631c82ee833f 0x6a0e8ca9f0035) (w 0x11bc00d41e3995e 0xa2620882f48417 0x682066c6390199 0x207400d41a18af6)) (q (w 0xbbe2bd86be85d3 0x762089c4110225 0x271c00d41d9825a 0xbfe357836485eb) (w 0xd5a156c2cb0559 0x19541f642cb8c8a 0x14e35780528617 0x1e941dc84050661))) (q (q (w 0xc8e00d865b0676 0x14720fcc1f90a39 0x56c28e41fb83f6 0x5660ac851c82b7) (w 0x1472193c5750a39 0x15dc28e432b8ad6 0xd262b7851c8663 0x14721aac5710a39)) (q (w 0x61c28e41ff83fe 0x7d60fa851c830f 0x14720f9c1f30a39 0x19c28e418f831e) (w 0x1ae035851c80cf 0x1472030c0610a39 0x16428e405180a2 0x6360c6851c80b3)))) (q (q (q (w 0x14720b7c16f0a39 0x57428e417782ee 0x5860b0851c82bb 0x14720c4c1890a39) (w 0x65428e417582ea 0x6760ce851c832b 0x5a20c0c1830301 0x194419a41698306)) (q (w 0xcd611887568307 0x149c1abc327137e 0x55c14e82a30b2a 0x10e3b1804304e2) (w 0x55a1b2c491190d 0x544296435786ae 0xa8c324836f84ce 0xcd44df8357053a))) (q (q (w 0x5d43ab4335937e 0xdc606d830686af 0xfe43b083650fed 0x1de43ca84230fa2) (w 0x10c31980010cae 0x34043c1864d0542 0x104c0ab82a3053e 0x15442ad836e8087)) (q (w 0x1e0c14e87570086 0x55c151829f1a02 0x15c39c40438c92 0x5dc11340438086) (w 0xa76322852e82af 0xcd214fc2c70615 0xc2e03082a398be 0x6721b2c22d10cd)))))))) (q (q (q (q (q (q (w 0x1ac0cd436f80d6 0xe3e0ae81948717 0xcd21cfc17500a2 0x5dc4ab43a982ea) (w 0xec64e283fe8757 0xefe0fd81f50351 0xf9c45089c506fd 0x10021bfc3290642)) (q (w 0x77c09086250042 0x204a0efc13b099e 0x5d45f543c588a6 0x108c38382dd078f) (w 0x1ac046831885bb 0x1540c682a28633 0x12e414b418d80c2 0xa8e35785be852f))) (q (q (w 0x17ba17cc58905f1 0x89c112826d0c56 0xf3e48d868902ee 0x2b9c3eb80b50669) (w 0x2e04611821087ab 0x8b442c42118786 0xf8e03380e287c3 0x2b12057c0af10a9)) (q (w 0xfa619a80d1118e 0x32a1f6c8531199 0xe8404f43ef845a 0x2a841a2809e87e3) (w 0x2340ff819d0636 0x2332190c39b0642 0x5d43c34345845a 0xd1415d80c7016e)))) (q (q (q (w 0x9ca1a2c85b07da 0xce40b442738b5a 0x31040bb89e482d3 0x67410983be8673) (w 0x15cc17243ed844a 0xd9c65642e58562 0xfce0bb830a86cf 0xba21fcc26d1365)) (q (w 0xa340ce44198252 0x6a2146c227044a 0x1e14109822702de 0x8541d441a990e2) (w 0xcd2212c95b12ae 0x48407680ef0116 0x5dc15d408b823e 0x47e02a830a81df))) (q (q (w 0x672090c1750575 0x2b4a214c1770692 0x10d61a485c102ee 0x10de0bb832b1575) (w 0x66a225c0511771 0x5d402c828d851a 0xc561fb831480b3 0x1a0c14c833d0465)) (q (w 0x9c4332859b0ee2 0x2ce42e481188467 0xfde06e82330532 0x1cf44f08ae50a75) (w 0x18ac28b82a507ae 0x193419385290a56 0x104c0dd822f089b 0x16ac42b82eb10ba))))) (q (q (q (q (w 0x4642368a8b1826 0x18fc2ca8665098a 0x3743e0818b088e 0xefa0ddc73307ee) (w 0x17f40ae818709e6 0x16ac1178327089a 0x33dc029841310ba 0xbdc1a0833d10ae)) (q (w 0x18fc2ca81bb1672 0x3743e0818b088e 0xb92029c73307ee 0x242c393818f062a) (w 0x15c5028341067a 0xc345228b38830f 0x26b423282b1060a 0x156442a81871516))) (q (q (w 0xbfc2e0885d0ab6 0x3740c580530aa2 0x61e39985950f82 0x62e562836716f5) (w 0x184070830b066a 0x2342b040e180aa 0x440098334831f 0x11e4234800d801a)) (q (w 0x4e25c888e8023 0x63c2f981f50bb1 0x187c0d8418f811a 0x12ec0c8801103ba) (w 0x64661b82de8023 0xc9c2cc81fb0bf9 0x7561c881d48377 0x54619381510a55)))) (q (q (q (w 0xef43ec89dd0669 0x15342cb815083eb 0xb7e2b3883882a3 0x170445d8a49039d) (w 0x1a2c51d87d4839f 0x1bca17fc44708aa 0x7e40e24305899e 0x1002185c15d00f2)) (q (w 0xedc0fc87d5043e 0xf643df812b0922 0xe041c3848f09ca 0x215443187f305fe) (w 0x68c332822d10ae 0x1d843c6895d0352 0x18dc01786570f2a 0x38c2d184031a5e))) (q (q (w 0x19940d4818d060a 0xc1635e863f0c9a 0xc1414dc29b0579 0x12c29e42bd8d7a) (w 0x10041fd82c10806 0x3cc11286a102d6 0x193431586290a2e 0x168c0ae85288097)) (q (w 0x18419a43058c7e 0x6fc183430d80aa 0x2a8404d41bf8372 0xc1c0ce81bd101a) (w 0x6a204dc06703f2 0x23d41a241bd860a 0x12c15e81bc862b 0x12e31b86bd005e)))))) (q (q (q (q (w 0x12c0dec22d10b9 0x218c17f80088097 0xc54116885710aa 0x68c31b8665005e) (w 0x6a42d1863f024a 0x6f43268d2f0d7a 0x8b4222404b8096 0x1af4017804b057b)) (q (w 0xa640ac827a8097 0x56613882ab0406 0x2dc15d80c70751 0x1af4025829a85ff) (w 0x5d402881948097 0xa6e107889c80a3 0x2eb40ee83691921 0x123c2488447142a))) (q (q (w 0x2174326802f0cf2 0xd0642a88630702 0x7e403c880d1671 0x1f543df843b00ce) (w 0xd04092812b025e 0x6940d180170fe6 0x68c1e68283045a 0x12c31b83150352)) (q (w 0x5e01782bd1a5e 0x1d5a0d2c4cf1a1d 0x30410f8b9100a2 0x1f543df849103f2) (w 0x494095812f0226 0x1e54247815d0ec2 0x114c32681d30702 0x217442a88630fe6)))) (w 0x694116886710ae 0x12c01783150352 0x5e69780170c6e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,67),(2,1148557009375469775),(3,1135024213079326772),(4,20106967047816328580752111692056961056),(5,4685909879624235917343),(6,14631420108),(7,4362502177),(8,9445881522747994808535),(9,77380144799410672119767247),(10,1139543211977056444),(11,42374010713469195699938767849518440488),(13,8322211925),(14,123709488275657),(15,628943061493599690294137962569),(16,126457260597391),(18,9335178530961013309619),(21,2576170582233345875309090914680864),(23,1080990367828877417),(25,54504960150234700260387877024921362500),(26,139102516093015),(27,1892404),(28,77078356133924276428005582),(33,77076437249149462861783137),(34,7637843850512110256263),(38,123158724812887),(39,936836143399403655),(40,792723704102576168),(41,5192928284428313562079965504872512),(42,9195020328),(43,1745097),(44,127556838809640),(45,1843241),(46,77077913344507014826090704),(47,515043811359123902082040602744),(48,9195003944),(50,9335137992517187469517),(51,9731907624),(52,116011966808201),(53,13490004008),(54,4685864854623413854237),(55,9445872497402972512308),(64,515044718053547153251739172996),(67,1148540514956050552),(69,67102393526067036335349892),(70,132506789158952),(71,10884056434532395089986),(72,13872496542763149090889),(74,9408979022452981727423),(75,9371954918371362455710),(76,106389051217824415411085329),(77,8560068460908301656104),(80,72544072545535535401287812),(83,314474553374930035568724746310),(84,1013420427748245556),(85,1148538314254704797),(86,106389641527148872540364817),(87,109959283679296),(88,123703179010133),(89,21103786600415720133422095515993243679),(91,1204276),(93,8191138089630942093469),(94,309514329519480530407497400349),(95,138552828133500),(97,1286196),(99,1089588),(101,1744948),(102,12544348973408136634450),(103,572010484829167648),(104,140202431152343),(105,954848892708487221),(106,299617156656100326264434589725),(108,4295393308),(110,1148557009375387855),(112,8486470657788246827048),(115,876630),(117,47189744013587044282383003897085272081),(119,15502573608),(120,131954147115140),(121,1859774),(122,123709689569481),(123,131955825385632),(124,4868370109736605151514842136567954),(125,131956496572617),(126,109959283540021),(129,72846304000439192561197189),(130,102762974748764479068676169),(131,14020088513048594620445),(132,126458199482487),(133,118211393167519),(134,42540468476323464228437028212485521542),(136,1085494518957596873),(140,1153061708313092311),(141,954848891298914397),(142,8892375598502147031173),(143,11141193768),(144,9060122664),(145,11678351519),(147,314474552489441284032781590545),(154,38388006967742993797931093),(159,186923486994517),(166,267898183872861566806644866236431474238642938836221975),(167,4685909891720541683777),(168,72845824371577529225871400),(169,8377635460247557398709697350615090),(171,15503704104),(172,140204711510056),(173,95118829854760),(174,11611185192),(175,1008927826794635420),(176,11074052136),(177,11611185204),(178,111225640025578960065405001),(179,131949516423209),(180,42207877501359258044382718646785843241),(182,1080995317645107374),(183,11745419304),(184,131956026753228),(185,9335178522161833042077),(186,11208286248),(187,15503515688),(188,2576145823432560149684795973550112),(189,21104029994284537610027601967402623058),(190,2535600813381616266737337235660829),(191,1044962122311327879),(192,1035923583015108649),(193,63473212974265539158703144723340951583),(194,139102583947328),(195,5192928284428313602664040338563136),(196,91820295004200),(197,8486475169636828897427),(198,15637487656),(199,42540448193915069502559200045826646056),(200,77380661434357070828372156),(201,1148557008301646014),(202,792724804889280552),(203,9445881515600565166270),(204,9335065931074389057742),(205,1044926384022028328),(206,1044931881714384936),(207,9408879927867479810249),(208,4132561606655657492524),(211,42540468506037652317751948210573901877),(212,17114169384),(214,13577312605488242360365),(216,123709958054098),(218,12819341489),(219,314470019017617731374748778528),(221,1153054009718054952),(222,126451958202421),(223,1067480666646577192),(225,8458052038851789592070517758173190),(228,6896353544114934889763710626807881),(229,12751675433),(230,1711436583985127484),(231,633902378396466153429483135184),(232,4501397413886855389213),(233,1693419987257696329),(234,633901471333094497890808266959),(235,122057536045215),(236,96718751551107552250159121),(237,10883889788148015767558),(238,9445881522748867199196),(239,631421964071191475739228889245),(241,12986944728738264948768),(242,77380661434343326463181007),(243,9408771827179080376465),(244,106390158035981836896297033),(247,6896281736338437305702642130264070),(249,97318524297256),(250,1148550411231879369),(251,1148557009375060127),(252,97318390079528),(253,132503030833192),(254,77380144857966262831390865),(255,132503030603816),(256,76775681912124103710023733),(257,17114169396),(258,9372026958370261155984),(261,436900846740611104),(262,1466420),(263,13577884560991651110985),(264,8486475169637701583038),(267,1148557009375174813),(268,9445818460806594298020),(270,846815671781787608762110640150),(271,569512871704852527901645709457),(272,8855473070164419616798),(281,9445881522748665733172),(282,76775645027646455489609894),(283,999917323836915784),(284,37782510954694210417598493),(285,115465624213973144286584926),(286,9445872500154973249752),(287,13208422760010325221414),(288,139102583947384),(289,279808000370424893023302664236),(292,1556532),(293,126034796776346090681770057),(297,1148550411634614491),(298,15938549880221915062332),(301,14020088508101261893661),(302,37782178872753090413699084),(303,9445881522747256512685),(304,11611119668),(305,139100905906228),(306,1080990362527146048),(307,2007092),(308,851282595698409525),(309,16912449588),(311,2576145825245948775514051426123793),(312,16980549684),(313,1022603762376655270768664182887),(314,124826276857168573095288894),(317,134153036398644),(318,140200551743647),(322,17114062900),(324,12986944723789791436832),(326,127554490007592),(327,77078356066364783855329478),(329,127008694263967),(330,6896306499370610969426579409149958),(331,1013432526134935672),(332,139100905914420),(333,13577884612119143186529),(334,1062973771169169572),(335,8377363106487111451338147499679784),(336,116008275722372),(337,1148557009375305885),(341,1433652),(342,1022576860456727882156028387407),(343,116558702633013),(346,1022607990370365437049978822718),(349,1359924),(351,954875284611965060),(353,9408839379524223492253),(356,711654509541597217),(357,68010121106633660036661368),(358,124826276857169123924754470),(359,15973802024),(360,32702493085679603648086193128502408789881203933228),(361,972895731307323527),(363,118210990178439),(366,968384431340322856),(367,9445818464106874413261),(370,1085486271211053192),(372,255041945365640239256397144093),(373,860291444220592181),(374,9372085527150213128245),(375,33853944744784538091667500),(376,631419546256495281921452195974),(378,255044968012293737145826770982),(379,1148557009375371469),(380,111229919670200759797424145),(383,426024),(385,9408979020803647176917),(386,1139538264241578024),(387,1044931881580167208),(388,122060220809417),(389,8707709974639147098152),(390,9799016488),(391,123709421158464),(392,134153036472372),(393,19608202266204861409618545732804149279),(394,1008922878186299481),(395,544997683157966889),(396,8892303535410215698472),(398,314474552489441279634735104029),(399,15053020595190753755202),(400,596752388493882863093980135464),(401,4685909891720541544477),(402,1139543212044132516),(403,16175145000),(405,15638257704),(406,13489864788),(408,15638011944),(409,544992185599828009),(410,9798992004),(412,127008023060520),(413,14020088513048594522141),(415,14020097521897116704797),(418,1835104),(419,4888635184552708119442056862040128),(420,132506789404712),(422,13758603398),(423,959336547672137823),(424,309514329408777544118812540957),(425,911162256478245238451875618857),(426,128108608430120),(427,752181410978594856),(428,115759001155155279460483110),(429,968384434159108228),(430,124825649582289029129879566),(431,1139532216055480455),(432,126451421356105),(433,38388006855146405641068573),(434,138546787590197),(437,1753174),(439,1044945626281066536),(440,1044931881580372008),(441,65893467737977604552229006),(444,69521536635570077278822537),(445,1720513054888607838),(447,999917328668753992),(452,140754602959007),(453,1044945625609961512),(455,792728653314195496),(457,314474552489441284032781615133),(463,792728651904901160),(466,1099002567047127213),(468,91819019894824),(469,140203235991592),(471,13872523567109692366921),(472,8191322751506630492232),(473,8191327264453851922564),(474,19948899517284195091136516),(478,140202833797267),(479,132503634845736),(482,114852565035850290759737397),(483,972895730300674088),(487,1022608292601811323062724517928),(490,118761685516445),(491,1531274456747122756),(495,287231408959931151598462992416),(496,117655865049141),(497,118757994405928),(500,77076990962258535974486148),(501,1139532216055480440),(502,1085495064686297128),(503,14295179329),(504,72845344589564887233036424),(505,127002788020264),(506,963836847690784832),(508,1204287),(517,4685981958111478079561),(524,255041945365640245854876196893),(530,140198403932200),(532,1085494515601571880),(538,140203907670056),(539,15503769640),(540,9408979022454189424813),(541,9445872489157440684189),(542,76775054659769705311027358),(543,1148557009375322301),(544,9445746397715736666272),(545,10537189460),(549,53198639737299335484858408),(561,111225344864159682556985361),(565,628946386297930151885222052014),(577,17114816671),(583,2454463750953809599533818548191264),(585,76473819329044928821534840),(595,116556353404981),(598,8560262142083712229512),(602,314473646569853337156956200991),(632,134705074340055),(633,140200283308198),(642,9408884439711766380710),(648,21103786620225480697445307646606786604),(652,1153060607593136285),(661,129757942939812),(664,70126220901799928511668391),(667,2576175540340142186356811485421599),(678,119861063303365),(713,1139534415615606904),(722,1148555359906676908),(734,1148541614467653767),(737,9445872500154771898583),(746,1711436585126035516),(748,1144045712428351662),(771,4464580494630958309449),(773,1720444882952634419),(776,37782326460230224746815524),(778,812122821726039217393512292420),(816,15033172021),(817,10537074772),(825,972895726811005060),(828,4868347825001697317721844404977696),(829,4685909879623765975069),(836,3383639),(838,1148557009039925461),(841,106391412684806372062855232),(864,15827698255900247826451),(865,139646433435701),(867,1013429776952729720),(868,1842008532686258180),(870,126035128817741066922393660),(873,3547445),(875,140202431144134),(877,1035946126091026566),(878,14352044320389790793794),(879,12544330959009425801245),(882,3416349),(883,619037123143192010986097950840),(884,3547421),(885,1747420847360221188),(889,77078245453459833968918687),(893,262470492037476332793191841836),(897,3416373),(899,10537189496),(911,3252551),(912,1144046262788145329),(914,109413353537668),(915,132504910110884),(918,106389051208817216156344337),(921,140204713058492),(928,1085494518890438791),(931,549710667369788647087642116230),(933,102762273731957281459183645),(935,69521425950599287018160262),(936,500916748117353100495127143215725992837186),(937,1139527817807634633),(938,103366958002694580072947734),(943,1035942826683719814),(944,3514721),(950,127558852419759),(951,140202833797333),(953,37480722203628425615786028),(960,3481969),(962,17114325164),(973,123709488152735),(975,844309262747459104540889522244),(988,88512699531280),(989,37783396443445744883957789),(992,140204713058524),(993,119860593524856),(997,124523528879920601868279825),(1018,14056991010046415265854),(1030,7637744768020833730696),(1031,14093884496543895789647),(1032,1035937873579024448),(1033,14020088505352482988085),(1040,106389051190802268360810527),(1043,16040575151),(1044,120411020517535),(1045,69521536635570077950345353),(1059,122060220711091),(1065,123153423269929),(1077,123709756735703),(1078,1022576859644949537476464681022),(1081,108203214796074095909396553),(1090,76473561164703735578198173),(1097,9408924968811891458255),(1099,1004420928699408543),(1103,109413420802182),(1106,1139548159443574941),(1107,1008923978503233625),(1115,119303454769224),(1130,1040450275608535175),(1146,954873080286290009),(1147,103366958043230825345597513),(1148,14093884498194169839678),(1150,1720444882952806462),(1152,3416445),(1165,3383679),(1168,123709488226505),(1172,123709554942088),(1174,119305065365576),(1178,77380144799408473029337248),(1180,12580972226334580670496),(1182,725165859790389301),(1184,3137889),(1185,314470019017617729175188652064),(1191,140202162692255),(1194,38388007003775639510253630),(1195,17114120351),(1197,17114218655),(1198,3416405),(1200,128097936998440),(1203,2393564522011669832017055712854048),(1206,1040450275608510665),(1207,3449173),(1212,1153061709319880876),(1218,999917878962102407),(1219,9408812373322373521543),(1224,972852290597928988),(1227,999886538988011662),(1234,139104663568468),(1241,1556627),(1244,17046626391),(1245,8560262140434176327816),(1247,80273342496888),(1254,1139543210366369956),(1255,3514709),(1260,3449209),(1264,3383655),(1266,1728678),(1268,1148557008301629628),(1273,1153060608667254963),(1278,14020097521897922011165),(1288,3449161),(1289,2109610787560398836092710112460808),(1291,127243279833567804797796360),(1293,127008023060627),(1298,2535603292888472287334577115463712),(1303,1139531116677685405),(1305,14093884496544566927422),(1308,314474552120375782775898505247),(1309,139100905914525),(1312,14020097521899197399100),(1313,2535588435190149223542019976560672),(1314,1148538315999994054),(1318,3514697),(1327,14020088509750529646652),(1332,119311306784854),(1334,106389936675054051691593757),(1336,69273527943198),(1339,15436013655),(1340,1148555359906676895),(1346,127004800712744),(1350,954816452953907229),(1354,96718234826099057001496593),(1355,702630265642000437),(1357,14093884498192089227295),(1360,113260906135695),(1361,108203214782563847118676038),(1365,38388006855146405641027613),(1367,14093884496544566927454),(1368,38388007003775639376035900),(1369,102763306749625409194074141),(1372,139650795937950),(1373,127558852591782),(1378,118761685827731),(1380,13356122247),(1382,314470321470415540720478142508),(1395,14496825477),(1397,37783396443447944108728380),(1400,314472436869243447634991497248),(1408,1148557009174143198),(1409,1153060609606951100),(1411,8855473099851636269140),(1414,299617157098894243277373513760),(1418,1148541614534877394),(1422,123709958054086),(1425,8053497897),(1435,1004420928095117432),(1441,14020088509750529499195),(1447,1004420922859847710),(1453,1157494381789184064),(1469,122060287959187),(1472,118761685950662),(1474,1139532215585316984),(1475,69521536667095274670841990),(1477,72846304000439192561197192),(1478,1085487370991116408),(1482,122408425186410819356295234),(1483,119688342092277903713206338),(1489,70125667467949770584162437),(1490,72846340893919642727358599),(1493,1080995317645164735),(1495,140202833797318),(1502,515036254945552998896938057792),(1517,38388007003775089955758153),(1519,314474553264218049226603929629),(1521,309514329740854972839673200669),(1525,118761685827750),(1530,139653412757623),(1533,14093884491596093440062),(1535,2292184663456931934276724996833312),(1536,972895730502000735),(1542,14315015698960621871108),(1545,9445881521099398504670),(1548,123314344747336099095494722),(1553,118761685926095),(1556,999917878962151559),(1568,127008023134409),(1572,111225344864159680946511889),(1575,72845344589573134576918664),(1580,14899929301),(1583,1360019),(1590,61147003104704681136571173945312116802),(1595,118760745992232),(1604,963883583378350217),(1605,140203907670182),(1606,1062977070576328868),(1607,71335183601388607151308932),(1614,122060287959206),(1616,15089914069593136472110),(1619,122060220711078),(1620,972895731106242695),(1622,1035941177416278183),(1626,1035941177416278194),(1627,1035943926598009031),(1642,9371648620262064889941),(1644,9408924972109151125670),(1651,88521356574736),(1652,1157564208629153856),(1664,9408924972110828871878),(1671,140754602934431),(1681,12819202207),(1687,123153423269941),(1691,88521222651934),(1694,123705863176220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611284 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b4025c3f510ad 0x5e17f8017005e 0xbe2678283032d 0xf5a089c22d05fd) (w 0x65e229895d054a 0x12c00b86af030d 0x44c42a885d0ab2 0x5740cb852a830f)) (q (w 0xc540d483270b32 0x21740e9878d002e 0x215c0c3886710aa 0x34bc17f40178226) (w 0xedc1ec4017802e 0x13c40ee81e5088e 0x12ec21086b10072 0x2574116830f10ce))) (q (q (w 0x18d400b81d30f1a 0x1bca01cc1bd082a 0x34f20c3c4c30906 0x6c407183b71566) (w 0xc343c6895d0842 0x217425d83bd03a6 0x5c01c822d061e 0x162c1214039882a)) (q (w 0xbfc01c80fc832f 0x61e0a181868073 0xe601c811310ad 0x32da0d2c0650019) (w 0x10840d88b1d03aa 0x776044800c837b 0x6c458e80dd196d 0xe425d86b3037a)))) (q (q (q (w 0x5e0898017061e 0x226201cc599191d 0x300402141138ab2 0x108c05a80c10d26) (w 0xedc24883088087 0x10c3ea874b01aa 0x1e343ca895d0ec2 0x216c431864d0cae)) (q (w 0x8b4092863710ba 0x5c211806b01c6 0x7ec0ae83708087 0x38c0d48043011a) (w 0x10e00b842300d6 0x14ac15882b707d1 0x6a40df842302ba 0x1ac021855100b2))) (q (q (w 0x3440064043802e 0x6f6211810b0363 0x6420f2c1f108c5 0x85c00684c508e2) (w 0x64635780dd0546 0x10c10bc4130689 0x90e4b0831a8087 0x21ac1ad802901ea)) (q (w 0x1ac20f82f3175e 0x5c021822d077a 0x2d41d44017894e 0xa0c021c2270182) (w 0x10ac0a38c768547 0x4fe4ae813e857b 0x4bc0d4809b0f7d 0x12743ad81e3024a))))) (q (q (q (q (w 0x574646409b8fe6 0x6a44ad80f30b32 0x99409f809b0506 0x12c42c885b0aa2) (w 0x5e00b822d061e 0x50405581e70019 0x2ae2d1830a8137 0x5e17f8017094d)) (q (w 0x25744808a5f0199 0x157402540cd88a6 0xa3209fc85510c6 0x146c0bf817707e6) (w 0x79e00b817f8656 0x4fe0f3822d027d 0xc3a008c6b10021 0x108464e41e7845a))) (q (q (w 0x67c4dd81708613 0xd540358423148a 0x1e14282417185b6 0x1ac1c5819d0366) (w 0x5c09f817706aa 0x4fc5428c8a827f 0x3209fc22d002e 0x37435782330232)) (q (w 0x4fc01b80168233 0x67e2258442827f 0xa320d9c4bb0611 0xcac55d82f1007a) (w 0x169201ec1770a36 0x8ce0d18281104e 0x88c356816d108d 0x4fa0b6c6270466)))) (q (q (q (w 0x98c1884233845e 0x8cc13582710406 0x9ae118813e84c7 0x2dec4c280c70541) (w 0x2154138c42307f6 0x9843ea42a18702 0x1a3c1018a710256 0xc2e09580d885e3)) (q (w 0x1d8415082f109dd 0x217432686570f2a 0x4fc2af82330c6a 0x9ac1318453042e) (w 0x195c326885c8543 0x157c274875d13b2 0xc2c5a7430f827e 0x9ac1508491061e))) (q (q (w 0x85c11986350d1e 0xda131c26308a6 0x98e13182a18466 0x16c1318853027d) (w 0x59c09f4263827e 0xc5c1b5426384c6 0x4fc0b3813f04c6 0x98e135885682cf)) (q (w 0xdc42e416782ce 0x68619b81a08617 0x14a0e5c1cb027d 0x219c2ed868f16b6) (w 0x4fc135885302ce 0x1e341bb81c280a7 0x19340e9802d091e 0x18d4178885d0302)))))) (q (q (q (q (q (w 0xdc15d800101ce 0x4fc140827110aa 0x1efa0c0c23308a6 0x1e14097859f03fa) (w 0x1a8c350868f169e 0xdd426284cb001a 0x12440b384e509d2 0x8bc326830a8387)) (q (w 0x70c3ae89d90cae 0x18d409f84530302 0x85c029826b10b6 0x6000836b0396) (w 0x1acc002823d0349 0x16c00040058976 0x156c42e4001827e 0x413582a1027e))) (q (q (w 0x1b345a181a08003 0x9444808453078a 0x4642e4829880a7 0xb7c00641198e66) (w 0x4fe2e086b304a6 0x842000c00104c5 0xfbc0004181883a 0x69662c80008343)) (q (w 0x38c31b81250cf1 0x1b6c20e82ff05a6 0x69424881c38002 0x2e41ad41a18342) (w 0x106c1e180c907fa 0x68600081a10397 0xc1a0b6c16d0445 0x8b440841d382c2)))) (q (q (q (w 0x1e090800683fb 0x70a108c0c90669 0x8b425d849102ae 0x3423f809505ee) (w 0x19040d284cb098a 0xbcc11688670002 0x2540ac8006812b 0x317c05040078002)) (q (w 0x68420e81770192 0x69425d80010786 0x2864d98334812b 0x5f20abc0c50001) (w 0x8b421a87d51022 0x1c17981a50922 0x1e0ab8417012a 0x1a3c003822d169d))) (q (q (w 0x69425d8d2f034a 0x12ec07781a0800f 0x340a881a5000e 0x1c0d284cb098a) (w 0x4065822f0002 0x8b40e58854800f 0x2a5a003c0070002 0x4ac3f9409584a2)) (q (w 0x32a077c2c90faa 0x1fca003c001000e 0x21a443384a3145e 0x8b426e80070cf2) (w 0x114c004412b8c6e 0x2fd4116885710c6 0x23d4003812b0c6e 0x8b43ea400982fe))))) (q (q (q (q (w 0x22d20a8c4550257 0x1d443f1415799aa 0x1e543b0828908aa 0x5661c087930f02) (w 0x5940d684590ee5 0x127c0ac8b070fba 0xe04586848f02ae 0x2fd432b87930f02)) (q (w 0xb43a741598c6e 0x29b40f482950922 0x22bc47687e708aa 0x1e344ae83c90652) (w 0x1e0410787950ec2 0x1c5fa86570f26 0x123a0b2c8f50c6e 0x5941c081590236))) (q (q (w 0x23d431b800717ea 0xc004817f085e 0xb8c0ba8ca68013 0x56600386c28237) (w 0x1e041c0875110b9 0x114411681658f26 0x564218834b08a6 0x23d41c0848f0cae)) (q (w 0x18dc0038bf5161a 0x153a0bec003094e 0x2794315840106da 0x5f41708177044a) (w 0x686116886282fb 0x5fc5fa417d82fa 0x23b40ab8381091e 0x55e47a8637000e)))) (q (q (q (w 0x26004817d0019 0x5f6060811b0669 0x592004c00901f9 0x18dc3258657065e) (w 0x1b24016834c82cb 0xf4c63681530412 0x59429980330552 0x1e4c3c0878b07ce)) (q (w 0x2e5c38f8b95045a 0xc7c1c0848f08a6 0x2c3424f832f092a 0x192c32b8795149a) (w 0x1e0414d80030c6e 0x192c47a86570f26 0x215c00481590c6e 0x2607e81a1045a))) (q (q (w 0x192c1c08151091d 0x68411688570c6e 0x3f400488f502ae 0x5dc08f83ec8013) (w 0x5f400640338692 0x1fcc4338a2f016a 0x47e25184530922 0x7ec03f815d0389)) (q (w 0x166c0eb8a3b0176 0x12443f98867023e 0x8b425184531a6e 0x1fe3258637091e) (w 0x19c0ff80b51779 0xdd411687f30f7e 0x24251807f0706 0xfb203fc8f502b2))))))) (q (q (q (q (q (q (w 0x2d41ab80bb864e 0x29403b811f80ce 0x1efc033814503fe 0x1e543b084ed06ea) (w 0x8b431b864b0cae 0x2403f84ed0706 0x192c32b87950ec2 0x1fe47a863702b2)) (q (w 0x129a0a9c1dd0145 0x313c0a9407f80fe 0x1fc07e413d827a 0x54e22a87d480ff) (w 0x1e543b0815109dd 0x2243a74151875e 0x50405183b70852 0x1fcc3a5806703fe))) (q (q (w 0x1e344ae87d50f7e 0xb411684a30922 0xdd41c184df03de 0xebc3c6895d02a2) (w 0x2403f8159093e 0x261f380e711ea 0x1d840048a6d0255 0x1fc0ac83af0f2a)) (q (w 0x32004c0fd094e 0x7fc627813d072a 0xa54016833480ff 0x22631b80b50182) (w 0x8ec09ec17f10b9 0x1e2c48d89e110c6 0x8b41d7800909c2 0x30408f415182b2)))) (q (q (q (w 0x47e3f9812f0f7e 0x10c1bd827f02e5 0x246c325811f10ce 0x8b40ac83af0f16) (w 0x114c00484e1088e 0x39c044411f82a2 0x7a43c6895d07ce 0x5641d787950ec2)) (q (w 0x22607e88f5023e 0x348c03c81f9033d 0x4c409c87fb0f8e 0x47e0218857024a) (w 0x22097c15d060d 0x21a2044c089023e 0x47e00387ed026e 0xc04018853d0279))) (q (q (w 0xa541db84010582 0x1e344ae860707b2 0x1e54526878b13c2 0x124432586370cae) (w 0x8b427084e3093e 0xf9c0738009023e 0x8b442a88f50112 0x34c1fc88fc8063)) (q (w 0x19c052802307b2 0x25743df886303fe 0xdd43c5891b0f1a 0x54c27283810706) (w 0x195c3ca8761024a 0x8b401886370c96 0x23d40048089023e 0x1f72011c22d10aa))))) (q (q (q (q (w 0x240448023151a 0x240bf88108013 0xe041a94009845a 0x199445281a88047) (w 0x114c47788f1088e 0x22624f81788063 0x296021827f0a31 0x9dc4a180890a21)) (q (w 0x2c098824d048e 0x1aec05288070946 0x112426e84470702 0x10441f380e708a2) (w 0x23a400180310d1e 0xc416e88a08063 0x1e413e808a8063 0x28bc03f407780ee))) (q (q (w 0x4c43e6880700ce 0x10a044c1250272 0x16dc4a1408b84da 0x9208fc49f06ee) (w 0x5d438340258c4e 0x28ec2ce8025044a 0x96021827f1a46 0x18fc2ca80ab1109)) (q (w 0x71c4a183830f9a 0x9341238ca1159a 0x201c251800b048a 0x235c08f8c19004a) (w 0x222446f808b0066 0x2284208819111e2 0x111c22484510062 0x96018808905ba)))) (q (q (q (w 0xc618182f7010d 0x29a2012c0250cc5 0xae459b408987ce 0x19ec40383c307f6) (w 0x4f6611854c8157 0x4f2055c0ab07c9 0x4f61e183e501a2 0x22c20a8c8f10112)) (q (w 0x1fa40a880ab0112 0x115445883c3134a 0x9601284470fd2 0x116c044c6630fd1) (w 0x9601288ef08a6 0x92055c28302d9 0x5bc09140258456 0x3ce0798227060a))) (q (q (w 0xf520a8c60f1465 0x23340a9c421028e 0x2ae41754157804a 0x170c009800c82b3) (w 0x22c2009c6b500ca 0x88a032c4610ede 0x540ac859b13e6 0x4c35a84bd052e)) (q (w 0xf8a009c68f0842 0x8140ca40158292 0x89c62f8155061a 0x1c0c0bb860b0436) (w 0x1c3438788d71236 0x543e681d904de 0x664458863d00b6 0x23a43478421049e)))))) (q (q (q (q (q (w 0x4a425984b90922 0x59625e880704ee 0x1c341b885510599 0x235c54a8027040a) (w 0x2b9c3e6826d1252 0x88c186816b02ee 0x16c64e8725002a 0x93c1fd8b7b0c5a)) (q (w 0x10841ff88e90d1e 0x1f3443586c682e7 0x5cc09281330a1a 0x1fa4223801302ca) (w 0x94466842102ae 0x20ac65680ba82f3 0x741e1805b0066 0xb2a0bec4211702))) (q (q (w 0xf0c21084b90966 0x23bc23088b118b2 0x23340ab87e902f2 0xe740d84179804a) (w 0x2eaa02ec05d1126 0x64c147801106d2 0x108402e84bb1602 0x4403288ee8023)) (q (w 0x55c3f4817911e2 0x462238025119a 0x96010875f0139 0x1df2008c01110c9) (w 0x19442d685e504e6 0x19644b880680bb 0xe0c36e8c0d0201 0x125424f86e906fa)))) (q (q (q (w 0x196c1c987a7144a 0x27612c863b13fa 0xc606e83eb0061 0x23bc06e8b850f81) (w 0x5e6414800c82af 0x107c490886b0019 0x246c0a883d88323 0x2e4186415192ba)) (q (w 0xf9c24883b08327 0xa2c31e81508333 0x2ffc458875b0eb2 0xf9c2018a6909de) (w 0x5462d681370022 0x13ac208834f1161 0x544139875909de 0xe0409b80110ca2))) (q (q (w 0x1baa0a8c36111ae 0x86c43986dd0356 0x182430983bb0352 0xaa415383d90c2e) (w 0xf7c369895d13c2 0x1d943ad87590c7a 0x100c53484ef1162 0x222446f801107ce)) (q (w 0x67e1c0824f026e 0x1b6c09e8c2306bd 0x4f645889a50786 0x18ac6118cb507f9) (w 0x5741ec852f076e 0x1d6c31f895d0b46 0x10441ef84ef054a 0x440d4813d0c7a))))) (q (q (q (q (w 0x23c40cf8381026e 0x233445088d702a2 0x7e41cf413d91d2 0x1b6c02a80e30296) (w 0x6841a888b08343 0x23bc35e81a9005e 0x544478819f027a 0xe0443287e9026e)) (q (w 0x235c46688e91142 0x8ac0bf88650456 0x1df40f2402f90ca 0x4f632885ad04e6) (w 0x5460df815d0a55 0xa340b782b10246 0x1f0c3e6813d0aa2 0x201c08588290282))) (q (q (w 0x67e03584230cf6 0x4ba055c4cf0155 0x132c1bf412f8662 0x1f41cd809e8343) (w 0x7e40d087c30126 0x3440d180ab0296 0xabc0cf88f10352 0x23a403580f70396)) (q (w 0xbc46b842305e6 0x8ac3f488cd10ca 0x2cdc1d8409390ca 0x26ec478867b100e) (w 0xf9c035835502e2 0x8ac16d842305e6 0x2334432802f0126 0x16c4624402f8fd2)))) (q (q (q (w 0x1c4c372878101d6 0x9b41a58a950e1e 0x6cc0b68807195a 0x23c425d8187175e) (w 0x222446f801100ba 0x4cc1b088d7049e 0x1f341c2886503e2 0x23a44508421002a)) (q (w 0x65202ec7e9005e 0xc3410282e7113e 0x317c113822517d6 0x5dc14980150366) (w 0xbc210805d0127 0x5ca02ec02f00b6 0x5942c9850d024a 0x50c22040ab8842))) (q (q (w 0x2abc13b8491100e 0x196c3ce891b1466 0x2ac47786b7067e 0x2ae21088e90d1e) (w 0x2c5403483310635 0xef419a82b3072e 0x8ac21081910b7a 0x22c446b80ab11e2)) (q (w 0xe5c4908865003a 0x16c19c401d8322 0x1fa4017805d003a 0xf9433d8064803b) (w 0x2694018835f11e2 0xf443f48865003a 0xbe1f38a690786 0x1f34114814106e5)))))))) (q (q (q (q (q (q (q (w 0x2f7c1c1882904da 0x19ec328831d100e 0x21943f481371142 0x12445c080411952) (w 0x29a4611802f11de 0x1b6c62c83c307ce 0x1f41f8402f91ae 0x38c0d4814b03f6)) (q (w 0x253c043822b0063 0xb4c020802f11e2 0x29a436d8c591702 0x2334432801d07ce) (w 0x18423582be805f 0x7ec0ae83070a56 0xc9c079827f1a46 0x6404e40418b2a))) (q (q (w 0x23bc12e8611035e 0x19ec403822b0082 0x93c44488df11e2 0x22844588411026e) (w 0xcf403383ac80bb 0x1f040dd815d060e 0x37435781fb064e 0x10cc36e40658352)) (q (w 0x1ba403a80ff0db2 0xdf41bb83830032 0x9743088be304aa 0x6ac03288ef017a) (w 0x93c44488df0352 0x22844588411026e 0x2194466802f00ba 0x8ac00887e9003a)))) (q (q (q (w 0x564581401990ca 0x50c312862d0446 0x4c2c989351846 0x7435a800511e2) (w 0x5f2002c0190842 0x4e21083c31846 0x18a401481610a59 0x308c5bd83350c3e)) (q (w 0xbe21084b91852 0x17613b80e90305 0x12f40a182af0e8d 0x1c4039805d100e) (w 0x246c07f810101ca 0x29043d3879d0dd2 0x108412788890022 0x1fa431d87cd0266))) (q (q (w 0x6cc0ea8cac80bb 0x23c425d86b3175e 0x14477801300ba 0x235c432801d002a) (w 0x7401980190842 0x17da002c8650456 0x48c2ec859f03f6 0x23403583ed02de)) (q (w 0x18c0b440138216 0x4c2b982e50e4e 0x42c4148b8d0f86 0x74478800b100e) (w 0x1fa412780050846 0xe645d189be8033 0x133c4c381bd16f6 0x176035808d0846))))) (q (q (q (q (w 0x34455080310f85 0x1ac02e83ed0342 0x108c179801d011a 0x23344328019000a) (w 0x2e2a00cc8650456 0x20a44b68b8d00d2 0x442018ca1b0846 0x108c620843d0c52)) (q (w 0x1400c803105b6 0x2e342984031803a 0x340466c8a450c52 0x642b682db0062) (w 0x660028423003a 0x6400e82010321 0x6400e81f5000a 0x40c4df4031800a))) (q (q (w 0xe8c0188a1b0e82 0x7400284230032 0x10040108996800b 0x1c1a00cc3cb01da) (w 0x10ec5c28b370236 0x10c13f8279014a 0x1fd4520401d800a 0x22c00e88ef04a2)) (q (w 0x4420e88b10c7a 0x23c446b88e9000a 0x1aec002813b07aa 0x128c059401d90ca) (w 0x8ac00e40218262 0x23c44328021100e 0x23a41c088d70022 0x1c1a00ec8a1119a)))) (q (q (q (w 0xc32010c8df0392 0x77a018c0e3016a 0x2a8a021c0050506 0xf642d782c50c12) (w 0x1202ec5550042 0x278402e40638cc6 0x13bc3ad875912ba 0x4c4031863d0822)) (q (w 0x140088043100e 0x2284474838111ae 0x764668865003a 0x10e407894103d1) (w 0x82020c41d0081 0x290402187a312de 0x10447782510cb6 0x219445080050022))) (q (q (w 0x18f420188d711e2 0x1bea010c41d1162 0x183c3ad85b90496 0x6dc1268247023e) (w 0x9dc25a8af109d2 0x194409884a30016 0x8ac010400b8c7a 0x1074458800b100e)) (q (w 0x237c44480110806 0x235c47888651142 0x10606280048043 0x2c403813b07a9) (w 0x4402088b10822 0x228400288df1112 0x219446b88f10042 0x7dc21d87c28017)))))) (q (q (q (q (q (w 0x8606e86af145e 0x1dc36b844b0049 0x133c16183bf00fe 0x1cb4066875a804b) (w 0x23bc12880250f9a 0xb0c00c830d0042 0x14008813b099e 0x100c00588651142)) (q (w 0x6620e88b10c7a 0x16ec16284a106b9 0x41402982ef0106 0x1d64307865d12ba) (w 0x1cb45128a430eb6 0x944098863d0706 0x1b5c40687c28043 0x51410f8079189e))) (q (q (w 0x7ec01087cd00ce 0x201c0ab81a90356 0x1444480110032 0x21942ed88a111ae) (w 0x107445884030016 0xc200cc8650456 0x1f32012c0050276 0x6a40a281ab0042)) (q (w 0x18c208815707aa 0x22240088025100e 0x176c45088d7000a 0x8ac00c800b10ca) (w 0x2e466801d10ca 0x219411582dd0009 0xb5418c400b8016 0x2a008c423071a)))) (q (q (q (w 0x2c8c0bf800502a6 0x2e3288272800b 0x4ec3f6813d19cd 0xe9c0ff805e8033) (w 0x8616c8044803b 0xcb2012c0c50859 0x8ac1e74041880a 0x126c09b84ed0eb2)) (q (w 0x941f140438702 0x2b441087cd0f72 0x13424d83cf0eb2 0x102c46b838109ba) (w 0x8ac3f488a11182 0x23a420588d70086 0x228447888651372 0x137400288c1009a))) (q (q (w 0x10e05c8210804b 0x50403380a3010a 0x13b40f087cd06ea 0x1c343ac82910132) (w 0x2284478849b10da 0x10a022c4dd009a 0x114136822702ea 0x201c458803311ae)) (q (w 0x4dc127867b0646 0x1446088f110ca 0x53c3314045804a 0x22844788865058e) (w 0x1143f480051182 0x11401988d6808b 0x96432822b004a 0x45c08a87530dcd))))) (q (q (q (q (w 0xfac11389e50926 0x26fc47781750042 0x38c3f480b9024e 0x22c449680c50192) (w 0x126c4328139019e 0xbcc00288c111e2 0x72010c02500d6 0xc8c47487e9016a)) (q (w 0x38c496801b026a 0x230401087cd0282 0x1ac17988f1000a 0x33c044401d804a) (w 0x7440381310cf6 0x23c443280051182 0x230402088650456 0xc1a00ec025000a))) (q (q (w 0x29e407c81fb0bda 0x84c31381a91a1e 0x5dc1418223042a 0x22c2010c95702de) (w 0x8424882f50192 0x5dc030815b11ae 0x255c21281a902d6 0x228400e822b004b)) (q (w 0x219412780051182 0x228401e83608083 0x35c0ed404591d2 0x185414f8a130782) (w 0x222416388f7043a 0x230424e84dd009a 0x14e34488a10702 0x14e029803d11ad)))) (q (q (q (w 0x1d643ae8a11008a 0x7447483811042 0x4dc26e804d1142 0x23044328041100e) (w 0x8e44b3405d800a 0x25e202fc13708b6 0xfac21f85c70872 0x23bc4d286af0f82)) (q (w 0xb1c17488b100be 0x17421a88d714ee 0x137402688a1003a 0x104403849d026e) (w 0x8ac00288c110ca 0x314120404190ca 0x17600280410fd2 0x1d643ae8a1100a5))) (q (q (w 0x9440381311042 0x11402e88ef04a2 0x23040268865003a 0x23a41c084dd000a) (w 0x14e432822b1142 0x17602080c50fd1 0x235c53b8313100d 0x228400e8435004a)) (q (w 0xee402984dd009a 0x22c400d825108a6 0x219400288c100ba 0x1c1a012c8650456) (w 0x26c03d83a1009e 0x4c43e688070506 0x1fa402980250272 0x96432801d0082))))))) (q (q (q (q (q (q (w 0x4dc5f1404180ae 0x5540108806809b 0x1343088491093a 0x9442298405003a) (w 0x230402088b10036 0x940358865000a 0x4c424e820a8043 0x843f482a3100e)) (q (w 0x230402088b1003a 0x21941158865000a 0x860c980e2803b 0xad2012c4270286) (w 0x7447882ed04ee 0x1a32020c0051182 0x1e04020804505f2 0x2284474870d0e26))) (q (q (w 0x94403800510ca 0x13ca020c01d119a 0x69c12f826902ee 0x9b447886b113d2) (w 0x11d40208a9503b2 0x4a412788e9134a 0x219401288070fd2 0x10600e88cd1162)) (q (w 0x86c17e80490769 0x1c543818a110d82 0x2a54152870f0e22 0x81c315826d053a) (w 0x65411282270372 0x6ac0ae802d02ea 0x4a412781a90086 0xf446b82c7070a)))) (q (q (q (w 0x11431d88a11112 0x93c4778a3911e2 0x38c0a487cd03e2 0x4a446088e9084e) (w 0x23344328025100e 0x1f340208005003a 0x1fa421380e30292 0x64c00e88cd1162)) (q (w 0x51c01840419162 0x22c421380410093 0x235a020c01d119a 0x11412d881305a2) (w 0x23c44f087a5007a 0x197432f873d139e 0x7445598aab0c1a 0xee4474888908c2))) (q (q (w 0x219412888a1080e 0x1446080410036 0x16b413a87ca809b 0xcac0fc88d70f9a) (w 0x5740cd81950aa2 0x5d4113826d1a46 0x37c00288c10e0e 0x7446681470062)) (q (w 0x7c1608436809f 0x13c40384af0a6e 0x7446688f11372 0x230400d84070772) (w 0xeac0c3401f800a 0xe143cf83da809f 0x7e41d287cd054a 0xf40ae88d7032a))))) (q (q (q (q (w 0x230445084070772 0x5d411286210c56 0x285a029c1a90e0e 0x2a5446b8711058e) (w 0x4b41c2826d02ee 0x8543e68223044a 0x14c023830d00ce 0x6c12884070c7a)) (q (w 0x228400f80051182 0x7c022804f100e 0x104432804d0fd2 0x7446680051142) (w 0x233407d801f91d2 0x9b449c4041803a 0xa9401480f107ba 0x11e1988150808b))) (q (q (w 0x1f3415781f1008a 0x18f447481a9002a 0x6c12c84610772 0x201c03688f10252) (w 0x1fa4215806b1252 0x74466801f057a 0x22c443280051182 0x5d405d401f8082)) (q (w 0x64c00f80430083 0x348c0fd838e808b 0x1fa43838175044e 0x196c29b81d1100e) (w 0x101c00d83b910ca 0xb1c53b80451162 0x230400f803311ae 0x1c1a026c8a1000a)))) (q (q (q (w 0x201c20c87e90082 0x13447886b30712 0x74466803311ae 0x1144588865003e) (w 0x13600288c11142 0x196c0e887070fd1 0x15402288b10036 0x228400288c1009a)) (q (w 0x62410c8038809f 0x6a40c6822503f6 0x85402788f10d66 0x114026830d00c2) (w 0xe600f801d119a 0x2304478806d0659 0x201c15e87e9000a 0x1ac21588651252))) (q (q (w 0x11601c801d119a 0x6a402c81fb0219 0x1401980450d66 0x7c1d18319011a) (w 0x7446680390856 0x1600e88cd00b6 0x218a006c3a10019 0x8b4002401d8aba)) (q (w 0x231400488b8803f 0x1c42c4039800a 0xcdc2ea404590d2 0x1361be845705f6) (w 0x22fa027c0011169 0x12b2029c17f0066 0x304a02ac19101ea 0xf840024059839e)))))) (q (q (q (q (q (w 0x17e210809280bb 0x1661c884bf00b1 0x14c030c01f10b9 0x14c2ed805e80a7) (w 0x14e1a2806100ba 0x672012c0250fe5 0x8d41b48c890eda 0xcac0bb82cf086e)) (q (w 0xf9c347805f8a36 0x18e02b80530066 0x1663598059027d 0x21a202fc03d00bd) (w 0x7c02f832b00b2 0xf9c02b834500c6 0x1c841b7405980a6 0xb3c1b4803300be))) (q (q (w 0x4195843702ee 0xf9c02c800500bf 0x10a02cc06100a6 0x21a2021c41d11aa) (w 0x15c1f3801f007a 0xf600f8005008a 0x1442a80330039 0x1e2c32b8057003e)) (q (w 0x10343258637079e 0x16401e849b000a 0x10c42c401d8a66 0x2200ec01f003a) (w 0x8b40c240338672 0x7402f403d817e 0x42c0bc4043800a 0xcc021405f8846)))) (q (q (q (w 0x142998059003a 0x1d54306814c803b 0x134575867711ee 0x3143ea809508b6) (w 0x2174163885f0006 0x1e34480840f003a 0x29343c589e10d12 0x1431b80910f2a)) (q (w 0xa941c286148067 0x18ac19383a510c6 0xd5c112828d032a 0x6a4064815d0172) (w 0x1efc01080db0c8a 0xcc1a28427002a 0x103c0488795149a 0x2174408886910aa))) (q (q (w 0x1400e81090c6e 0x1401a8365003e 0x18200ac05d00ae 0x2f6c07e4033803a) (w 0x23c14f4043800a 0x2ac43c5844f055a 0x103c04884af014e 0x21540128d3d058e)) (q (w 0xc002863710be 0x109c0108147012a 0xd140fe8005045a 0x1400e80330086) (w 0x219a001c057002a 0x1401a8003003e 0xee40bd400380ba 0xc00b86c2802b))))) (q (q (q (q (w 0x12a00bc005003a 0x142068857002a 0x74030822d0936 0x5600b8003000a) (w 0x1400a81e70689 0xc002803d0006 0xd0c0c7400380ba 0x234008831b068e)) (q (w 0x56210806b0746 0x215a00bc12b0009 0x128c00b867b01aa 0x1400e800717ea) (w 0x1ac07181250396 0x4a012c0030846 0x17c3f380138732 0x1f3c4c887e30032))) (q (q (w 0x38c0028007003a 0x66001842300d6 0x1e2a009c01300bd 0x129c002400b8016) (w 0x1b7a019c0030396 0x1e341fd895d076e 0x104c06a86570922 0x18dc01280190066)) (q (w 0x1400e800717ea 0x108c03580e3024a 0xd6c1e340198006 0x108c05a80c10ce6) (w 0x216c6748014804b 0x5ac1ac8bfa802b 0x2b1462f826d0582 0x1c5fa86730142)))) (q (q (q (w 0x108c1578005003a 0x6402985ad0396 0xce00183e7004a 0xcc014c0290485) (w 0x21ac07a806b05e6 0x64211886310b6 0xeca019c003004a 0xcc2488b7b0052)) (q (w 0x216c435801501ea 0x1c00e801f10ce 0x1ac15782f3000a 0x9400c81cb0846) (w 0x80443140158006 0xcec0c8879d04e6 0x7c42b87d510b6 0x1c5fa80150cb6))) (q (q (w 0x108c0e58005003a 0xf9c012801900a6 0x148402840158006 0x314143814b03e6) (w 0xa34310821307ca 0x5d45648117012e 0x31645c08c2301c2 0xf0c01086db0302)) (q (w 0x7426e8009083a 0x260018005000e 0x24002893d0061 0xc9c0e94019802a) (w 0x242108d2e8043 0x140018019002a 0xc245c38bea8033 0xc9c017811c8053))))))))) (q (q (q (q (q (q (w 0xa40c580d3004e 0x21ac00e80410db6 0xde418640278006 0x19840138003003a) (w 0x6600a80090032 0x2bc431800b0cad 0x2fd431b8019003e 0x14c002801d000e)) (q (w 0x54004800307ce 0x2400186610842 0x8b4022400b802a 0x141f3800b002b) (w 0x12444c400b8006 0x240298559116e 0xc1f38005004a 0x4bc04040198016))) (q (q (w 0xe9c550801f8042 0x994172801103fe 0x43c00b814b0cf6 0x38c00c801d000a) (w 0xc004806b051a 0x7a00bc00b0aa2 0x52c0ff83a70642 0x7400880131542)) (q (w 0x38c00c8005000e 0x1544001806b051a 0xac402340078016 0x1c110812300be) (w 0x1ac146816f002e 0xc00e80050012 0x232a008c00b0aa2 0x15642a98899000e)))) (q (q (q (w 0xf9c002801100a6 0x152003c00b0006 0xc435855100d6 0x74002800703fa) (w 0x2408940078016 0x108420e84230072 0xc1f3801d000a 0x1c00a40098016)) (q (w 0xc00283e70012 0xdc001c005045e 0x1e00180ca800b 0xff2004c0030509) (w 0x273431482b706b6 0xc21180b7064a 0x4600182668017 0x58a009c0030419))) (q (q (w 0xc13d40158006 0x660018248802f 0xaaa00ec0030531 0xc130401f8006) (w 0x9600180c68043 0xaea013c0030185 0xc06c40298006 0xc600180a8805f)) (q (w 0x3a019c00300dd 0xc101400f8006 0xde00180b6806b 0x46201cc0030241) (w 0x13c45840038006 0x1060228864807b 0x10e46881671199 0xe401280370669))))) (q (q (q (q (w 0x11613680188073 0xe2023c00710ad 0x8c445840498462 0x52a026c039000e) (w 0x5416b8ba50246 0x2c21183350e4a 0x940138037003e 0x5a005c5730026)) (q (w 0x12d2027c01d002a 0x348c40384a30056 0x115400b8411002a 0x1fa4136801d1142) (w 0x9c00c801f0016 0x1944026800f0022 0x23bc466800511ae 0x23c2005c04911d2))) (q (q (w 0x12447488ef0006 0xe01c805b0016 0x57c04b8023046d 0x54019877d0246) (w 0x740b58017059a 0x7c014826d066a 0x940138019006e 0x235c2ab80070022)) (q (w 0x176c35d8039000a 0x12447788cd0d1e 0xe01c805b0006 0x4400f804f0069) (w 0x124477800311e2 0x66420882948007 0x25bc46688f9101e 0x1e743d1805b1236)))) (q (q (q (w 0x1fa412b84611482 0x1c94136802d004e 0x9400c8037066a 0xf9c07380390026) (w 0xc32d804d0c72 0x1402488d70ca2 0x27c1ca800c8017 0x100c066870e801b)) (q (w 0x52c0f580e30522 0x6d40e0800d0f9a 0xec3f4801704ae 0x9c00a86d7007e) (w 0x243928029066a 0x9400c8037006a 0x3c01c80130022 0x2c478804d0c72))) (q (q (w 0x23a40018049119a 0xe402d80450092 0x17540cb823e801b 0x24040838b43039a) (w 0xa44386870f13c2 0x6ac3f4816b04ae 0xd4010802904da 0x1c02184530032)) (q (w 0x22240268639001e 0x7b42ed800b11e2 0x235c00685570006 0xe01c80050092) (w 0xe001805b0071 0x1c05f82310481 0x2552005c0030072 0x22ac458855b114e)))))) (q (q (q (q (w 0x2a6c3d9876103c6 0xe4002800704ee 0xd141b5849d001e 0xccc478400d8006) (w 0xf401c800511b6 0x82c01e4019800e 0x3c003800b001a 0xc1b58345093a)) (q (w 0xdaa005c03900b6 0xc445040038006 0x101c2028345100e 0xd8c3f4400d8812) (w 0x33c1a280b1004e 0x3e1dc801b001e 0x640008009100d 0x1c026800d001e))) (q (q (w 0x11c000c0030016 0xbc07780d48007 0x156c32884a3004e 0x217443287f310b6) (w 0xc0008039000a 0x12a004c03900b6 0xf9c42e88650ab6 0x401c8005000e)) (q (w 0x1c0008040800f 0x85c3dd88668017 0x1f543cd8245003a 0x540108725002e) (w 0x156c0128123006e 0x2442e8865003e 0xc003836b0016 0xe400280130022)))) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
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
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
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
  have u10 := (R u74 Z459 74)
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
  have good : Claims4 f s2611284 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3974,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1229 u96 96),(R (R Z2222 u75 75) u123 123),(R u57 Z2916 57)⟩,⟨⟨(R Z298 u69 69),Z4093,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u91 Z1597 91),Z2374,Z3204⟩,⟨(R Z697 u10 10),Z1843,Z2476,Z3563⟩,⟨(R Z985 u81 81),Z2028,(R u37 (R u21 Z2720 21) 37),Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4023,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u76 Z2256 76),(R u121 Z2934 121)⟩,⟨⟨Z403,(R Z4111 u124 124),Z403,Z403⟩,(R u101 (R u65 Z1703 65) 101),Z2391,Z3247⟩,⟨(R Z775 u75 75),(R u101 Z1889 101),(R u114 Z2583 114),Z3645⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2053,(R u114 Z2796 114),Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4041,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1488 85),(R u101 Z2317 101),(R u121 Z2978 121)⟩,⟨⟨(R u76 (R u74 Z496 74) 76),(R Z4130 u124 124),(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,Z1765,Z2417,Z3319⟩,⟨(R u76 Z808 76),(R u101 Z1936 101),Z2620,Z3710⟩,⟨(R u85 Z1110 85),(R u57 Z2080 57),Z2837,Z3904⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4074 u96 96),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1543,Z2348,(R u57 Z3117 57)⟩,⟨⟨(R u76 Z609 76),(R Z4157 u124 124),(R u76 Z609 76),(R u76 Z609 76)⟩,Z1808,Z2439,Z3427⟩,⟨(R u114 Z925 114),(R u101 Z1986 101),Z2666,Z3762⟩,⟨Z1182,(R u74 Z2150 74),(R Z2880 u64 64),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3979,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1245 57),Z2226,(R u57 Z2921 57)⟩,⟨⟨Z335,(R Z4097 u124 124),Z335,Z335⟩,Z1609,Z2378,Z3208⟩,⟨(R u74 Z709 74),Z1849,Z2481,Z3570⟩,⟨Z1018,Z2034,Z2753,Z3854⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4028,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R u76 Z2264 76),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z420 1),Z4115,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1727,Z2398,(R Z3260 u123 123)⟩,⟨Z780,(R u101 Z1895 101),(R u114 Z2589 114),Z3658⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2057,Z2803,Z3880⟩⟩,⟨⟨⟨Z154,Z4046,Z154,Z154⟩,Z1504,Z2330,(R u121 Z2982 121)⟩,⟨⟨(R u76 (R u74 Z500 74) 76),Z4136,(R u76 (R u74 Z500 74) 76),(R u76 (R u74 Z500 74) 76)⟩,Z1774,Z2424,Z3327⟩,⟨(R u76 Z821 76),Z1957,(R Z2642 u123 123),Z3718⟩,⟨(R u21 Z1133 21),(R u121 Z2102 121),Z2841,Z3908⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4078 u96 96),(R u76 Z185 76),(R u76 Z185 76)⟩,(R Z1547 u96 96),Z2358,(R u121 Z3138 121)⟩,⟨⟨Z621,(R Z4162 u124 124),Z621,Z621⟩,Z1812,(R Z2458 u64 64),Z3458⟩,⟨(R Z930 u81 81),(R u101 Z1996 101),(R u114 Z2676 114),Z3784⟩,⟨Z1197,Z2188,Z2887,(R Z3958 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3987 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1271 121),Z2234,(R u57 Z2925 57)⟩,⟨⟨(R Z350 u69 69),Z4101,(R Z350 u69 69),(R Z350 u69 69)⟩,(R Z1630 u64 64),Z2382,Z3225⟩,⟨Z730,Z1865,Z2485,Z3616⟩,⟨Z1028,Z2045,(R Z2776 u50 50),Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u28 Z1412 28),(R u37 Z2278 37),Z2946⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4121 u124 124),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u114 Z1750 114),Z2406,Z3293⟩,⟨Z787,(R u37 Z1907 37),(R u114 Z2593 114),Z3665⟩,⟨(R u21 Z1085 21),Z2061,Z2813,Z3884⟩⟩,⟨⟨⟨Z173,(R Z4065 u96 96),Z173,Z173⟩,Z1513,Z2340,(R u57 Z3010 57)⟩,⟨⟨(R u74 Z505 74),Z4140,(R u74 Z505 74),(R u74 Z505 74)⟩,Z1788,Z2428,Z3337⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1961 37),Z2647,Z3742⟩,⟨(R u85 Z1157 85),Z2117,Z2851,Z3943⟩⟩,⟨⟨⟨Z261,Z4082,Z261,Z261⟩,Z1557,Z2365,Z3158⟩,⟨⟨Z648,(R Z4166 u124 124),Z648,Z648⟩,Z1817,Z2465,Z3500⟩,⟨Z968,(R u101 Z2000 101),Z2683,Z3810⟩,⟨Z1202,Z2193,Z2901,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4019 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1288,Z2250,(R u57 Z2929 57)⟩,⟨⟨Z399,Z4105,Z399,Z399⟩,(R u37 (R u1 Z1677 1) 37),Z2387,(R Z3234 u64 64)⟩,⟨Z770,Z1869,(R Z2511 u50 50),Z3620⟩,⟨Z1038,Z2049,(R u114 Z2792 114),Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4037,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1475 85),(R u101 Z2310 101),(R u57 Z2952 57)⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z4126,(R u76 (R u74 Z489 74) 76),(R u76 (R u74 Z489 74) 76)⟩,(R u114 Z1755 114),Z2413,(R (R Z3313 u96 96) u124 124)⟩,⟨Z797,(R u37 Z1914 37),Z2615,Z3680⟩,⟨(R u85 Z1106 85),(R u57 Z2067 57),Z2824,Z3897⟩⟩,⟨⟨⟨Z177,(R Z4069 u96 96),Z177,Z177⟩,Z1519,Z2344,Z3105⟩,⟨⟨(R (R Z533 u12 12) u27 27),Z4152,(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,Z1798,Z2433,Z3372⟩,⟨Z920,(R u37 Z1972 37),Z2655,Z3758⟩,⟨(R u85 Z1168 85),(R Z2140 u10 10),Z2858,Z3948⟩⟩,⟨⟨⟨Z287,Z4086,Z287,Z287⟩,(R u91 Z1591 91),Z2369,(R Z3182 u64 64)⟩,⟨(R Z669 u69 69),Z1830,Z2471,Z3521⟩,⟨Z972,Z2017,Z2692,Z3823⟩,⟨Z1220,(R Z2217 u123 123),Z2909,Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3975,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1230 u96 96),Z2223,(R u57 Z2917 57)⟩,⟨⟨Z308,Z4094,Z308,Z308⟩,(R u91 Z1598 91),Z2375,Z3205⟩,⟨(R u74 Z698 74),Z1844,Z2477,Z3564⟩,⟨Z989,Z2029,(R u101 (R u85 Z2736 85) 101),Z3830⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4024,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R u76 Z2258 76),(R u121 Z2939 121)⟩,⟨⟨Z404,Z4112,Z404,Z404⟩,(R u101 (R u65 Z1704 65) 101),Z2392,Z3257⟩,⟨(R Z776 u75 75),(R u101 Z1890 101),(R u114 Z2586 114),Z3652⟩,⟨(R u85 Z1060 85),Z2054,(R u114 Z2797 114),Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1496,(R u101 Z2320 101),(R u121 Z2979 121)⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z4131,(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,Z1770,Z2418,Z3321⟩,⟨(R u76 Z810 76),(R u101 Z1937 101),Z2630,Z3713⟩,⟨(R u85 Z1111 85),(R u121 Z2093 121),Z2838,Z3905⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4075 u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,Z1544,Z2353,(R u57 Z3118 57)⟩,⟨⟨(R (R u76 (R Z616 u75 75) 76) u92 92),Z4158,(R (R u76 (R Z616 u75 75) 76) u92 92),(R (R u76 (R Z616 u75 75) 76) u92 92)⟩,Z1809,Z2444,Z3430⟩,⟨(R u114 Z927 114),(R u101 Z1987 101),Z2667,Z3763⟩,⟨Z1191,(R u74 Z2152 74),(R Z2881 u64 64),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3980,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1256 u27 27),Z2228,(R u57 Z2922 57)⟩,⟨⟨Z343,(R Z4098 u124 124),Z343,Z343⟩,(R u28 Z1611 28),Z2379,Z3209⟩,⟨(R u74 Z710 74),Z1851,Z2482,Z3586⟩,⟨Z1022,Z2042,Z2767,Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4029,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 Z1405 28),(R u76 Z2267 76),(R u121 Z2943 121)⟩,⟨⟨(R Z429 u10 10),Z4117,(R Z429 u10 10),(R Z429 u10 10)⟩,(R Z1735 u50 50),Z2399,(R Z3262 u123 123)⟩,⟨Z781,(R u101 Z1898 101),(R u114 Z2590 114),Z3660⟩,⟨Z1076,Z2058,Z2806,Z3881⟩⟩,⟨⟨⟨Z160,(R Z4047 u124 124),Z160,Z160⟩,Z1510,Z2335,(R u57 Z3000 57)⟩,⟨⟨(R u76 (R u74 Z501 74) 76),Z4137,(R u76 (R u74 Z501 74) 76),(R u76 (R u74 Z501 74) 76)⟩,Z1782,Z2425,Z3328⟩,⟨(R Z827 u96 96),Z1958,(R Z2644 u123 123),Z3719⟩,⟨(R u21 Z1140 21),(R u121 Z2106 121),Z2842,Z3914⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4079,(R u76 Z187 76),(R u76 Z187 76)⟩,(R Z1550 u96 96),Z2359,(R u121 Z3143 121)⟩,⟨⟨Z622,Z4163,Z622,Z622⟩,Z1813,(R Z2459 u64 64),Z3488⟩,⟨Z936,(R u101 Z1997 101),(R u114 Z2677 114),Z3787⟩,⟨Z1199,Z2189,Z2888,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3990,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2235,(R u57 Z2926 57)⟩,⟨⟨(R Z352 u69 69),Z4102,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1659,Z2383,Z3228⟩,⟨Z737,Z1866,Z2486,Z3617⟩,⟨Z1034,Z2046,(R Z2778 u50 50),Z3862⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4033,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u37 Z2291 37),(R u57 Z2947 57)⟩,⟨⟨(R u65 Z450 65),Z4122,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1751,Z2409,Z3298⟩,⟨Z791,(R u37 Z1908 37),Z2594,Z3666⟩,⟨(R u85 Z1103 85),Z2062,Z2814,Z3885⟩⟩,⟨⟨⟨Z174,(R Z4066 u96 96),Z174,Z174⟩,Z1514,Z2341,(R u57 Z3011 57)⟩,⟨⟨(R u74 Z510 74),Z4148,(R u74 Z510 74),(R u74 Z510 74)⟩,Z1791,Z2430,Z3339⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1969 37),Z2652,Z3746⟩,⟨(R u85 Z1159 85),Z2122,Z2854,Z3944⟩⟩,⟨⟨⟨Z262,Z4083,Z262,Z262⟩,Z1561,Z2366,(R Z3179 u64 64)⟩,⟨⟨Z654,Z4167,Z654,Z654⟩,Z1818,Z2467,Z3501⟩,⟨Z969,Z2009,(R u114 Z2685 114),Z3816⟩,⟨Z1214,Z2194,Z2906,(R Z3966 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4020,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1313 u10 10),Z2251,(R u121 Z2931 121)⟩,⟨⟨Z400,Z4107,Z400,Z400⟩,(R u37 (R u1 Z1678 1) 37),Z2388,(R Z3235 u64 64)⟩,⟨(R Z771 u75 75),Z1870,(R u121 (R u114 Z2516 114) 121),Z3632⟩,⟨(R Z1039 u92 92),Z2050,Z2793,Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4038,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1478 85),(R u101 Z2311 101),(R u57 Z2953 57)⟩,⟨⟨(R u74 Z491 74),Z4127,(R u74 Z491 74),(R u74 Z491 74)⟩,(R u114 Z1757 114),Z2414,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u76 Z804 76),(R u101 Z1932 101),Z2616,Z3690⟩,⟨(R u85 Z1107 85),(R u57 Z2070 57),Z2825,Z3900⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4070 u96 96),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1520,Z2345,(R u57 Z3106 57)⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4153,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,Z1799,Z2434,Z3395⟩,⟨Z921,(R u37 Z1974 37),Z2656,Z3759⟩,⟨(R u85 Z1169 85),(R Z2141 u10 10),Z2859,Z3949⟩⟩,⟨⟨⟨Z288,Z4089,Z288,Z288⟩,(R u91 Z1592 91),Z2370,(R Z3184 u64 64)⟩,⟨(R Z670 u69 69),Z1839,Z2472,Z3524⟩,⟨(R u91 Z979 91),Z2019,(R u37 (R u21 Z2710 21) 37),Z3824⟩,⟨Z1221,(R (R Z2219 u75 75) u123 123),Z2910,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3977,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1232 u96 96),Z2224,(R u57 Z2919 57)⟩,⟨⟨Z331,Z4095,Z331,Z331⟩,Z1599,Z2376,Z3206⟩,⟨Z707,Z1845,Z2478,Z3566⟩,⟨(R u28 Z997 28),Z2030,(R u101 (R u85 Z2742 85) 101),Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4025,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2260,(R u121 Z2940 121)⟩,⟨⟨Z405,Z4113,Z405,Z405⟩,Z1712,Z2394,(R Z3258 u123 123)⟩,⟨Z777,(R u101 Z1891 101),(R u114 Z2587 114),Z3653⟩,⟨(R u85 Z1062 85),Z2055,(R u114 Z2798 114),Z3878⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4044,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1500,Z2325,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u76 (R u74 Z498 74) 76),Z4134,(R u76 (R u74 Z498 74) 76),(R u76 (R u74 Z498 74) 76)⟩,Z1771,Z2420,Z3322⟩,⟨(R u76 Z814 76),(R u101 Z1938 101),Z2639,Z3715⟩,⟨Z1128,(R u121 Z2096 121),Z2839,Z3906⟩⟩,⟨⟨⟨Z183,(R (R Z4076 u96 96) u124 124),Z183,Z183⟩,Z1545,Z2354,(R u121 Z3132 121)⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,Z1810,(R Z2456 u64 64),Z3452⟩,⟨(R u114 Z928 114),(R u101 Z1988 101),(R Z2670 u50 50),Z3764⟩,⟨Z1192,Z2164,(R Z2884 u64 64),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3981,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2229,(R u57 Z2923 57)⟩,⟨⟨Z344,Z4099,Z344,Z344⟩,(R u28 Z1612 28),Z2380,Z3210⟩,⟨Z721,Z1855,Z2483,Z3614⟩,⟨Z1025,Z2043,Z2768,Z3859⟩⟩,⟨⟨⟨Z88,Z4030,Z88,Z88⟩,(R u28 Z1407 28),(R Z2270 u124 124),(R u121 Z2944 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4118,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R Z1737 u50 50),Z2400,(R Z3263 u123 123)⟩,⟨Z785,(R u101 (R Z1904 u69 69) 101),(R u114 Z2591 114),Z3661⟩,⟨(R u21 Z1080 21),Z2059,Z2811,Z3882⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4048,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1511,Z2336,(R u57 Z3001 57)⟩,⟨⟨(R u74 Z502 74),(R Z4138 u124 124),(R u74 Z502 74),(R u74 Z502 74)⟩,Z1785,Z2426,Z3331⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1959 37),(R Z2645 u123 123),Z3721⟩,⟨(R u21 Z1142 21),(R u121 Z2109 121),Z2849,(R Z3915 u124 124)⟩⟩,⟨⟨⟨Z190,Z4080,Z190,Z190⟩,Z1553,Z2361,(R u121 Z3144 121)⟩,⟨⟨Z645,Z4164,Z645,Z645⟩,Z1814,(R Z2460 u64 64),Z3491⟩,⟨(R Z957 u27 27),(R u101 Z1998 101),Z2679,Z3789⟩,⟨Z1200,Z2191,Z2890,Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4011 u124 124),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u121 (R u91 Z1277 91) 121),Z2237,(R u57 Z2927 57)⟩,⟨⟨Z353,Z4103,Z353,Z353⟩,(R u37 (R u1 Z1666 1) 37),Z2385,(R Z3232 u64 64)⟩,⟨Z753,Z1867,Z2487,Z3618⟩,⟨(R Z1036 u92 92),Z2047,(R u114 Z2790 114),Z3863⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4035 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1447,(R u101 Z2304 101),(R u57 Z2949 57)⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4123,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,(R u114 Z1752 114),Z2411,Z3304⟩,⟨Z792,(R u37 Z1910 37),Z2600,Z3668⟩,⟨(R u85 Z1104 85),Z2063,Z2815,Z3886⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4067 u96 96),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1515,Z2342,(R u57 Z3013 57)⟩,⟨⟨Z525,Z4150,Z525,Z525⟩,Z1796,Z2431,Z3341⟩,⟨Z883,(R u37 Z1970 37),Z2653,Z3752⟩,⟨(R u85 Z1166 85),Z2138,Z2855,(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4084,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1562,Z2367,(R Z3180 u64 64)⟩,⟨Z656,Z1819,Z2468,Z3505⟩,⟨(R u91 Z970 91),Z2011,(R u114 Z2686 114),Z3820⟩,⟨Z1215,Z2195,Z2907,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4021,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u74 Z1331 74),(R u76 Z2253 76),(R u121 Z2932 121)⟩,⟨⟨Z401,Z4108,Z401,Z401⟩,(R u101 (R u65 Z1692 65) 101),Z2389,(R Z3236 u64 64)⟩,⟨(R Z772 u75 75),(R u37 Z1878 37),(R u114 Z2574 114),Z3633⟩,⟨(R Z1040 u92 92),Z2051,Z2794,Z3873⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4039,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1481 85),(R u101 Z2313 101),(R u57 Z2956 57)⟩,⟨⟨(R u74 Z492 74),Z4128,(R u74 Z492 74),(R u74 Z492 74)⟩,(R u114 Z1758 114),Z2415,(R (R Z3316 u96 96) u124 124)⟩,⟨Z805,(R u101 Z1933 101),Z2618,Z3707⟩,⟨(R u85 Z1108 85),(R u57 Z2074 57),Z2829,Z3901⟩⟩,⟨⟨⟨Z179,(R Z4072 u96 96),Z179,Z179⟩,Z1533,Z2346,(R u57 Z3111 57)⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z4154,(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,Z1800,Z2435,Z3408⟩,⟨(R u114 Z922 114),Z1983,Z2664,Z3760⟩,⟨(R u85 Z1170 85),(R Z2142 u10 10),Z2862,Z3950⟩⟩,⟨⟨⟨Z289,Z4090,Z289,Z289⟩,Z1595,Z2371,Z3193⟩,⟨Z671,Z1841,Z2473,Z3525⟩,⟨(R u91 Z980 91),Z2022,(R u37 (R u21 Z2716 21) 37),Z3826⟩,⟨Z1224,(R (R Z2220 u75 75) u123 123),Z2911,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3978 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1235,Z2225,(R u57 Z2920 57)⟩,⟨⟨Z334,Z4096,Z334,Z334⟩,(R Z1603 u96 96),Z2377,Z3207⟩,⟨(R u74 Z708 74),Z1848,Z2480,Z3569⟩,⟨Z1016,Z2031,(R u101 (R u85 Z2746 85) 101),Z3835⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4027,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R u76 Z2262 76),(R u121 Z2941 121)⟩,⟨⟨Z406,Z4114,Z406,Z406⟩,Z1723,Z2395,(R Z3259 u123 123)⟩,⟨Z779,(R u101 Z1894 101),(R u114 Z2588 114),Z3654⟩,⟨(R u85 Z1066 85),Z2056,Z2799,Z3879⟩⟩,⟨⟨⟨Z141,Z4045,Z141,Z141⟩,Z1501,Z2329,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u76 (R u74 Z499 74) 76),Z4135,(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,Z1773,Z2421,Z3325⟩,⟨(R u76 Z816 76),(R u101 Z1939 101),(R Z2641 u123 123),Z3716⟩,⟨Z1129,(R u121 Z2100 121),Z2840,Z3907⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4077 u96 96),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1546,Z2356,(R u121 Z3137 121)⟩,⟨⟨Z619,Z4161,Z619,Z619⟩,Z1811,Z2457,Z3454⟩,⟨(R u114 Z929 114),(R u101 Z1995 101),(R u114 Z2674 114),Z3773⟩,⟨Z1196,Z2170,(R Z2885 u64 64),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3983,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1268 121),Z2231,(R u57 Z2924 57)⟩,⟨⟨(R Z349 u69 69),Z4100,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1614,Z2381,Z3211⟩,⟨Z724,Z1857,Z2484,Z3615⟩,⟨Z1027,Z2044,Z2769,Z3860⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4031 u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u28 Z1409 28),Z2276,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4120,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,Z1749,Z2401,Z3292⟩,⟨Z786,Z1905,(R u114 Z2592 114),Z3663⟩,⟨(R u21 Z1082 21),Z2060,Z2812,Z3883⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4049,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1512,Z2339,(R u57 Z3002 57)⟩,⟨⟨(R u74 Z503 74),Z4139,(R u74 Z503 74),(R u74 Z503 74)⟩,Z1787,Z2427,Z3333⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1960 37),(R Z2646 u123 123),Z3722⟩,⟨(R u85 Z1156 85),Z2112,Z2850,Z3940⟩⟩,⟨⟨⟨Z258,Z4081,Z258,Z258⟩,Z1556,Z2362,(R u121 Z3150 121)⟩,⟨⟨Z647,(R Z4165 u124 124),Z647,Z647⟩,Z1815,(R Z2461 u64 64),Z3495⟩,⟨(R u91 Z967 91),(R u101 Z1999 101),Z2680,Z3793⟩,⟨Z1201,Z2192,Z2899,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4017,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1280 121),Z2240,(R u57 Z2928 57)⟩,⟨⟨Z379,Z4104,Z379,Z379⟩,(R u37 (R u1 Z1672 1) 37),Z2386,(R Z3233 u64 64)⟩,⟨Z760,Z1868,Z2488,Z3619⟩,⟨(R Z1037 u92 92),Z2048,(R u114 Z2791 114),Z3864⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1458 21),(R u101 Z2307 101),(R u57 Z2950 57)⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z4124,(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,(R u114 Z1754 114),Z2412,(R (R Z3312 u96 96) u124 124)⟩,⟨Z793,(R u37 Z1911 37),Z2606,Z3670⟩,⟨(R u85 Z1105 85),Z2064,Z2823,Z3896⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4068 u96 96),(R u76 Z176 76),(R u76 Z176 76)⟩,Z1516,Z2343,(R Z3073 u64 64)⟩,⟨⟨Z530,(R Z4151 u124 124),Z530,Z530⟩,Z1797,Z2432,Z3357⟩,⟨(R Z906 u50 50),(R u37 Z1971 37),Z2654,Z3756⟩,⟨(R u85 Z1167 85),(R Z2139 u10 10),Z2856,Z3947⟩⟩,⟨⟨⟨Z284,Z4085,Z284,Z284⟩,Z1563,Z2368,(R Z3181 u64 64)⟩,⟨(R Z665 u69 69),Z1824,Z2470,Z3517⟩,⟨(R u91 Z971 91),Z2016,(R u114 Z2689 114),Z3822⟩,⟨Z1218,Z2201,Z2908,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4022,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1336 u92 92),Z2254,(R u121 Z2933 121)⟩,⟨⟨Z402,Z4110,Z402,Z402⟩,(R u101 (R u65 Z1698 65) 101),Z2390,Z3246⟩,⟨(R Z773 u75 75),(R u37 (R Z1888 u5 5) 37),(R u114 Z2580 114),Z3642⟩,⟨(R Z1041 u92 92),Z2052,Z2795,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1487 85),(R u101 Z2316 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u74 Z495 74),Z4129,(R u74 Z495 74),(R u74 Z495 74)⟩,Z1760,Z2416,Z3318⟩,⟨Z807,(R u101 Z1934 101),Z2619,Z3708⟩,⟨(R u85 Z1109 85),(R u57 Z2076 57),Z2830,(R Z3903 u96 96)⟩⟩,⟨⟨⟨Z180,(R Z4073 u96 96),Z180,Z180⟩,Z1536,Z2347,(R u57 Z3112 57)⟩,⟨⟨(R u76 (R u74 Z606 74) 76),(R Z4156 u124 124),(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,Z1801,Z2437,Z3410⟩,⟨(R u114 Z924 114),(R u101 Z1985 101),Z2665,Z3761⟩,⟨(R u85 Z1171 85),(R Z2143 u10 10),Z2869,Z3951⟩⟩,⟨⟨⟨Z293,Z4092,Z293,Z293⟩,(R u91 Z1596 91),Z2372,Z3199⟩,⟨(R Z694 u10 10),Z1842,Z2475,Z3560⟩,⟨(R u91 Z982 91),Z2025,(R u37 (R u21 Z2719 21) 37),Z3828⟩,⟨Z1227,(R (R Z2221 u75 75) u123 123),(R u57 Z2915 57),Z3972⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
