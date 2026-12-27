import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2598907 : Store4 := (node (node (node (node (node (lf 57349) (lf 1044928033423917192) (lf 12544200348022960848916) (lf 3490121)) (node (lf 7379454313395251101828) (lf 3691405331) (lf 122060556402896) (lf 3211649)) (node (lf 117108525670533) (lf 35738356211759) (lf 958563) (lf 11274838056)) (node (lf 1318945) (lf 7969930299079227113608) (lf 3522841) (lf 138551887888456))) (node (node (lf 4630618117) (lf 3020201997) (lf 14564368585) (lf 3473751)) (node (lf 96217938927759) (lf 170427993702438) (lf 56631493189671) (lf 109961363914776)) (node (lf 1261025489527668744) (lf 869299194305052832) (lf 206716307144808) (lf 12080431156)) (node (lf 10805829785) (lf 1053962173398220994) (lf 3260711) (lf 917606))) (node (node (lf 13355786375) (lf 11879702695) (lf 68725718605909) (lf 3228003)) (node (lf 3422724115) (lf 68723570860085) (lf 15638012073) (lf 109961632350236)) (node (lf 120407194837147) (lf 46734412128261) (lf 8389599297) (lf 983094)) (node (lf 29140078370853) (lf 1695823) (lf 3391797) (lf 29140078370853))) (node (node (lf 79791760533807327459983364) (lf 35737416572945) (lf 121510330736797) (lf 3252619)) (node (lf 46731190509573) (lf 139100906021021) (lf 1135037413930401964) (lf 138549069316126)) (node (lf 103914386186381) (lf 98531217785703672605851654) (lf 3178761) (lf 704579)) (node (lf 56628540203047) (lf 14027448521) (lf 3473729) (lf 56628540203047)))) (node (node (node (lf 155655) (lf 876589) (lf 12544308438262509764628) (lf 3244363)) (node (lf 9887797121271134789636) (lf 11363716799950764785700) (lf 122060287901856) (lf 9664552976)) (node (lf 7822230220957683957892) (lf 11732417495893935505438) (lf 1007699) (lf 11275124776)) (node (lf 18144022437905) (lf 647245) (lf 3490077) (lf 15772319828))) (node (node (lf 10000343173) (lf 11879686285) (lf 119311240331416) (lf 3178845)) (node (lf 1187857) (lf 4094124083) (lf 13208364209916567142438) (lf 10201423896)) (node (lf 119307280490633) (lf 106115624206496) (lf 13946297033705294348346) (lf 12080578612)) (node (lf 10805813401) (lf 6241755205) (lf 3457321) (lf 1925232))) (node (node (lf 7305658333200028598407) (lf 16040452263) (lf 68725718556701) (lf 3457383)) (node (lf 10403111059) (lf 33538661785629) (lf 876643) (lf 10469859356)) (node (lf 981886983952629915) (lf 14295834821) (lf 3162371) (lf 109964048269376)) (node (lf 11611218085) (lf 6375989263) (lf 3408183) (lf 11611218085))) (node (node (lf 110511187370119) (lf 91882494649641645491191824) (lf 1826911) (lf 3506553)) (node (lf 99516071190675) (lf 106115557073053) (lf 13503521126143666798638) (lf 12885426211)) (node (lf 8117414157133615939732) (lf 1646665) (lf 3522833) (lf 1925187)) (node (lf 96218610196615) (lf 114912724066449) (lf 3178821) (lf 96218610196615)))) (node (node (node (lf 1597573) (lf 1433773) (lf 118761551593620) (lf 3490127)) (node (lf 918828892453707908) (lf 103915996881045) (lf 15906709669) (lf 85772107743256)) (node (lf 83573018345606) (lf 12953575599) (lf 679987) (lf 138549740404776)) (node (lf 35736342732825) (lf 876635) (lf 3211553) (lf 835670))) (node (node (lf 11074183301) (lf 15906349229) (lf 6376087635) (lf 3211615)) (node (lf 82209907429036952849072136) (lf 12819341499) (lf 62129454243881) (lf 138548666662936)) (node (lf 972865490711117960) (lf 581699) (lf 8389369917) (lf 1597494)) (node (lf 10805780625) (lf 14027432133) (lf 3244331) (lf 16913358972))) (node (node (lf 40134925950983) (lf 35737416622121) (lf 14832853149) (lf 3211631)) (node (lf 29139004465171) (lf 95507501207548606221221916) (lf 1941613) (lf 138548935098396)) (node (lf 51131384602653) (lf 14295801989) (lf 3252619) (lf 12885778496)) (node (lf 12148056197) (lf 14966972615) (lf 3178813) (lf 12148056197))) (node (node (lf 92919001325701) (lf 106114751766697) (lf 1827035) (lf 3277179)) (node (lf 117110136283283) (lf 139100905971885) (lf 7584211053) (lf 835619)) (node (lf 52231030448159) (lf 12101532526851584983048) (lf 3522835) (lf 1597560)) (node (lf 10920940892388331929636) (lf 5839167571) (lf 3211591) (lf 10920940892388331929636)))) (node (node (node (lf 106662426886276) (lf 3288703013) (lf 188022797295698) (lf 3490133)) (node (lf 9961593105864873598982) (lf 103366241058964) (lf 15570862244) (lf 10200989720)) (node (lf 1261025489527668744) (lf 1581121) (lf 8121131061) (lf 13087703092)) (node (lf 88521357631633) (lf 1794253) (lf 3260709) (lf 983126))) (node (node (lf 4765048839) (lf 4228259887) (lf 14832853147) (lf 3342687)) (node (lf 7674638256168252850316) (lf 1548349) (lf 66528037642313) (lf 98966515908636)) (node (lf 50029859676187) (lf 1630403) (lf 16980345020) (lf 835638)) (node (lf 319523) (lf 15906611405) (lf 3391789) (lf 319523))) (node (node (lf 22541666230281) (lf 26941055115281) (lf 14832803997) (lf 3457393)) (node (lf 46731190542357) (lf 106115557187741) (lf 16980484301) (lf 10603905054)) (node (lf 88521223397525) (lf 47833655336967) (lf 3350935) (lf 138551351017536)) (node (lf 56628003282983) (lf 1712209) (lf 3277119) (lf 56628003282983))) (node (node (lf 110511187435657) (lf 3691421747) (lf 1826975) (lf 3391869)) (node (lf 99516071190661) (lf 9298023808194401632412) (lf 7584194641) (lf 16912449571)) (node (lf 87421577519247) (lf 128107132035269) (lf 3375385) (lf 13422608456)) (node (lf 128104984289445) (lf 5839151123) (lf 3342663) (lf 128104984289445))))) (node (node (node (node (lf 155653) (lf 1044931881915941000) (lf 12544308438262509879316) (lf 3539273)) (node (lf 15944059559941) (lf 92484965266054652776169490) (lf 999920078052524192) (lf 105562780467216)) (node (lf 117110136348821) (lf 35738356211743) (lf 958547) (lf 109962437656616)) (node (lf 18144022470681) (lf 8560226109437932765320) (lf 3326235) (lf 14227783764))) (node (node (lf 2483200005) (lf 7315234853) (lf 14564368537) (lf 3490135)) (node (lf 113810124972175) (lf 170428463505446) (lf 13208364209916567371846) (lf 116558433779736)) (node (lf 119307280507017) (lf 106115624304816) (lf 8389615707) (lf 12080472116)) (node (lf 10805829777) (lf 1679437) (lf 3309863) (lf 983142))) (node (node (lf 13355835527) (lf 12819243183) (lf 51133398294557) (lf 3309923)) (node (lf 10109185075051814354963) (lf 35738221977645) (lf 15638003880) (lf 116558702215196)) (node (lf 120407060603027) (lf 11953832472922519257092) (lf 8389533761) (lf 16912449590)) (node (lf 29139809902597) (lf 6376005711) (lf 3506485) (lf 29139809902597))) (node (node (lf 92918464454791) (lf 62126769446953) (lf 139103053717661) (lf 3375481)) (node (lf 46732801187861) (lf 106115557138605) (lf 1957999) (lf 11274616867)) (node (lf 121506572181645) (lf 113812943986823) (lf 3178765) (lf 1597526)) (node (lf 56628540137479) (lf 114912858284177) (lf 3506497) (lf 56628540137479)))) (node (node (node (lf 9518817198302440767492) (lf 483363) (lf 121510330671253) (lf 3260747)) (node (lf 86321394720901) (lf 11363716799950764785684) (lf 120960776274080) (lf 9664593936)) (node (lf 87421443301523) (lf 106115691405471) (lf 1007667) (lf 11275165736)) (node (lf 35736342749209) (lf 745549) (lf 3522845) (lf 14227996756))) (node (node (lf 11074084997) (lf 15906250925) (lf 1794139) (lf 3244381)) (node (lf 26940249612297) (lf 8254890043) (lf 1908841) (lf 15771828248)) (node (lf 720660063086346376) (lf 106115489988768) (lf 2072701) (lf 138550545711156)) (node (lf 106113677893777) (lf 7315497029) (lf 3522857) (lf 983147))) (node (node (lf 1122313) (lf 12819226767) (lf 12839492372788972978204) (lf 3506535)) (node (lf 1220629) (lf 68723570810925) (lf 1007723) (lf 15771861020)) (node (lf 981886983818403986) (lf 117111478853765) (lf 3187075) (lf 116561118134336)) (node (lf 12148088997) (lf 100949364644900102929432590) (lf 3473719) (lf 12148088997))) (node (node (lf 110512261111943) (lf 106114751783081) (lf 52232909938719) (lf 3539321)) (node (lf 117108257235091) (lf 139101174472877) (lf 13503516619794991923246) (lf 548899)) (node (lf 8117414157133615890572) (lf 44535120453701) (lf 3358995) (lf 917571)) (node (lf 1384489) (lf 14027432081) (lf 3260741) (lf 1384489)))) (node (node (node (lf 1204359) (lf 1532079) (lf 120960574849172) (lf 3178833)) (node (lf 17043571204103) (lf 12617949348) (lf 15906414757) (lf 10200834072)) (node (lf 86871620378758) (lf 12953575583) (lf 13651140117477859147826) (lf 12080037940)) (node (lf 35736342700049) (lf 12175328519692063703106) (lf 3178789) (lf 876630))) (node (node (lf 7231862348606289805445) (lf 15906218125) (lf 8255168603) (lf 3277151)) (node (lf 82209907429036952849055752) (lf 12685107355) (lf 66527500755017) (lf 86871887822876)) (node (lf 1269787) (lf 680003) (lf 114852565098911132447113276) (lf 13422362678)) (node (lf 12953329817) (lf 14832771277) (lf 3260715) (lf 983152))) (node (node (lf 22541666164741) (lf 26941189333009) (lf 121510733455517) (lf 3260783)) (node (lf 46731190509587) (lf 95509714830349899919687708) (lf 68727060930637) (lf 98966650126366)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 3260675) (lf 15772155968)) (node (lf 810742502202318980) (lf 16040714439) (lf 3244349) (lf 810742502202318980))) (node (node (lf 110511187370117) (lf 106114751766673) (lf 14967070879) (lf 3309947)) (node (lf 86321931657349) (lf 139100905971869) (lf 7584211025) (lf 1925155)) (node (lf 52231030431771) (lf 12101532530700077023240) (lf 3178773) (lf 16912449603)) (node (lf 10920940888539839889416) (lf 6107603027) (lf 3227975) (lf 10920940888539839889416)))) (node (node (node (lf 1409359877) (lf 4094042157) (lf 188022327492678) (lf 3539285)) (node (lf 87420906365063) (lf 103366241058964) (lf 15839297700) (lf 105563317338136)) (node (lf 153933775577108) (lf 35738356260897) (lf 8389566549) (lf 109963242962996)) (node (lf 106113677910173) (lf 1695939) (lf 3309861) (lf 16912449622))) (node (node (lf 9597689991) (lf 4228243495) (lf 14967070875) (lf 3514795)) (node (lf 7674638256168252850312) (lf 35738222026805) (lf 66528037642281) (lf 10469425180)) (node (lf 10404369013426501156891) (lf 1613893) (lf 139104060407996) (lf 876598)) (node (lf 417827) (lf 14832738445) (lf 3178801) (lf 417827))) (node (node (lf 40133852274697) (lf 62125695672361) (lf 16980353229) (lf 3482023)) (node (lf 29138736029701) (lf 139101174472891) (lf 16980484269) (lf 10604077086)) (node (lf 103914654638235) (lf 56630687948871) (lf 3514795) (lf 13422362691)) (node (lf 30239321546759) (lf 62127843418185) (lf 3326271) (lf 30239321546759))) (node (node (lf 110512261177481) (lf 3959857203) (lf 14967070879) (lf 3416479)) (node (lf 117108257235077) (lf 9298010295745849426076) (lf 7584194609) (lf 98967321215016)) (node (lf 8191210140627843104910) (lf 128107132035209) (lf 3408153) (lf 13422649416)) (node (lf 792726454291169416) (lf 1744981) (lf 3375433) (lf 792726454291169416))))) (node (node (node (node (lf 286725) (lf 385069) (lf 12544308434414017740820) (lf 3162443)) (node (lf 24740957921293) (lf 1482805) (lf 122060556402848) (lf 116557896908816)) (node (lf 117110136283269) (lf 34638576148511) (lf 958515) (lf 116559507521576)) (node (lf 18144022470673) (lf 8560262138234951729288) (lf 3375389) (lf 14227914836))) (node (node (lf 4630683653) (lf 90673421238059478307602444) (lf 119311307448473) (lf 3539287)) (node (lf 96217938911367) (lf 1396149973036711974) (lf 13208364209916567371814) (lf 10201251864)) (node (lf 88520954912905) (lf 106115624304800) (lf 8389615675) (lf 15772057652)) (node (lf 12953329823) (lf 5436448837) (lf 3375401) (lf 16912449638))) (node (node (lf 11208417415) (lf 11879702671) (lf 68725718556749) (lf 3342691)) (node (lf 10134659219) (lf 35738221977629) (lf 893035) (lf 10469687324)) (node (lf 837756402579759250) (lf 117111747322053) (lf 8121098305) (lf 12885450816)) (node (lf 10773096719422698307588) (lf 6375989319) (lf 3522869) (lf 10773096719422698307588))) (node (node (lf 110510650499207) (lf 62125695639569) (lf 139103053652125) (lf 3408249)) (node (lf 46732801122309) (lf 106115557138589) (lf 62129856897103) (lf 12080021539)) (node (lf 6936696433977169445004) (lf 113263121064130) (lf 3211535) (lf 835651)) (node (lf 88859811084653856798556166) (lf 14027448465) (lf 3522881) (lf 88859811084653856798556166)))) (node (node (node (lf 1106053) (lf 876603) (lf 120960776315076) (lf 3293515)) (node (lf 95118293082253) (lf 11363716796102272647188) (lf 13060772241828601151522) (lf 9664659472)) (node (lf 87421443301511) (lf 12953575611) (lf 811091) (lf 11275206696)) (node (lf 35736342749201) (lf 745551) (lf 3522847) (lf 14228062292))) (node (node (lf 13221568645) (lf 12684992677) (lf 6376104027) (lf 3277149)) (node (lf 82209907429028706310520840) (lf 4228341787) (lf 66528037642343) (lf 10201464856)) (node (lf 972865490711134356) (lf 1597507) (lf 8389615677) (lf 12885426230)) (node (lf 10805813393) (lf 5167947789) (lf 3162411) (lf 1925240))) (node (node (lf 22541666164743) (lf 16040452239) (lf 14832853205) (lf 3539303)) (node (lf 29138736029715) (lf 68723570810909) (lf 1941739) (lf 10469900316)) (node (lf 1286173) (lf 13490495621) (lf 3195139) (lf 12885606464)) (node (lf 11342749829) (lf 14966989007) (lf 3506487) (lf 11342749829))) (node (node (lf 92918464454789) (lf 97318524493969) (lf 52232641437727) (lf 3187075)) (node (lf 99516339626131) (lf 139101174472861) (lf 16040714415) (lf 14227767331)) (node (lf 1302559) (lf 40136939708425) (lf 3473683) (lf 1597552)) (node (lf 22542605918217) (lf 14027399313) (lf 3342661) (lf 22542605918217)))) (node (node (node (lf 1597575) (lf 1925295) (lf 990910679573102740) (lf 3375445)) (node (lf 25840603766799) (lf 12617949332) (lf 15839592644) (lf 92369177608216)) (node (lf 86871553228934) (lf 12819325087) (lf 8389599349) (lf 105565196386356)) (node (lf 10625612834976808796184) (lf 1695949) (lf 3195173) (lf 1925206))) (node (node (lf 2617319431) (lf 1433647) (lf 104576584825608357357961242) (lf 3293535)) (node (lf 6493974569610265067656) (lf 12819325083) (lf 66527500754985) (lf 10469269532)) (node (lf 17044376608787) (lf 811075) (lf 16980476124) (lf 14227767350)) (node (lf 12953329809) (lf 15906513101) (lf 3309867) (lf 16912449648))) (node (node (lf 40133852209157) (lf 62125695688745) (lf 14832804045) (lf 3285391)) (node (lf 46732801122323) (lf 95509714830349899919622172) (lf 68727060930605) (lf 10603642910)) (node (lf 85837127663781805736280076) (lf 47834058006599) (lf 3293443) (lf 12885819456)) (node (lf 1368103) (lf 16040714383) (lf 3277117) (lf 1368103))) (node (node (lf 110512261111941) (lf 106114751733905) (lf 1827023) (lf 3342715)) (node (lf 99516339658901) (lf 139100905906333) (lf 7584210993) (lf 917539)) (node (lf 52231030431759) (lf 12101532530700077006856) (lf 3195157) (lf 16913031292)) (node (lf 10920940892388331929608) (lf 5704933395) (lf 3260743) (lf 10920940892388331929608)))) (node (node (node (lf 2483101701) (lf 7315267629) (lf 188022797295686) (lf 3359063)) (node (lf 96216999387271) (lf 1396149973036711974) (lf 129757942939812) (lf 10201096216)) (node (lf 153933305774088) (lf 4362592317) (lf 8389566517) (lf 116560312827956)) (node (lf 10805829789) (lf 1794255) (lf 3326245) (lf 876646))) (node (node (lf 10134560903) (lf 7449468967) (lf 122060556427418) (lf 3162467)) (node (lf 7674638256168252833928) (lf 35738222026781) (lf 62129453998121) (lf 105563585773596)) (node (lf 87421711769747) (lf 46734412161093) (lf 15973728446) (lf 1925174)) (node (lf 811043) (lf 15906480269) (lf 3277107) (lf 811043))) (node (node (lf 40134926016521) (lf 35737416605713) (lf 14832738461) (lf 3359091)) (node (lf 46730922074117) (lf 103916399665309) (lf 15906480301) (lf 10604118046)) (node (lf 103914386186389) (lf 56630687883271) (lf 3547567) (lf 14227767363)) (node (lf 56628540153895) (lf 62127843385361) (lf 3350935) (lf 56628540153895))) (node (node (lf 110512261243017) (lf 3557187603) (lf 14966972575) (lf 3539325)) (node (lf 117110136316053) (lf 1564735) (lf 7584161841) (lf 11274731560)) (node (lf 8191210140627843072142) (lf 128107668906121) (lf 3473689) (lf 13422690376)) (node (lf 1044931881915957412) (lf 51132995510293) (lf 3408201) (lf 1044931881915957412))))) (node (node (node (node (lf 548869) (lf 483373) (lf 102762974726246480931749908) (lf 3195211)) (node (lf 42333143965709) (lf 11363464594523139899412) (lf 122060556337312) (lf 9664380944)) (node (lf 6641530511650192507012) (lf 34638307647519) (lf 1007715) (lf 11274993704)) (node (lf 35736342749213) (lf 8560262142083443753096) (lf 3391773) (lf 14227955796))) (node (node (lf 4630814725) (lf 11879686309) (lf 14564270233) (lf 3359067)) (node (lf 927837191354310790) (lf 4228358203) (lf 13208337187768711561254) (lf 10201382936)) (node (lf 119307817394325) (lf 869299194305052832) (lf 8255135803) (lf 12080513076)) (node (lf 106113677893785) (lf 6241787981) (lf 3408169) (lf 917611))) (node (node (lf 13355901063) (lf 16040468655) (lf 51132995575837) (lf 3359079)) (node (lf 10403094675) (lf 35738221912093) (lf 909419) (lf 10469818396)) (node (lf 981871590655615122) (lf 13758963909) (lf 211114555015232) (lf 13087801408)) (node (lf 10773132750418740527108) (lf 7449862223) (lf 3359031) (lf 10773132750418740527108))) (node (node (lf 92919001325703) (lf 62126769446929) (lf 9298154428528259072156) (lf 3473785)) (node (lf 83417800140907063963435012) (lf 139101174472885) (lf 62129856897071) (lf 442403)) (node (lf 8117288054694580748428) (lf 113263053914246) (lf 3457297) (lf 876611)) (node (lf 88859811120685952352403462) (lf 14027432137) (lf 3547567) (lf 88859811120685952352403462)))) (node (node (node (lf 1204357) (lf 10994736881380318609442) (lf 120960776315028) (lf 3342667)) (node (lf 112710479126669) (lf 11363716799950764670996) (lf 15906709701) (lf 138548129792016)) (node (lf 86871620378770) (lf 106115691307167) (lf 811059) (lf 11275272232)) (node (lf 18143888220177) (lf 745539) (lf 3178785) (lf 138552693194836))) (node (node (lf 10000375941) (lf 15906218149) (lf 8255152219) (lf 3342685)) (node (lf 82209907429036952849072140) (lf 8254906427) (lf 62129454243913) (lf 10201530392)) (node (lf 972865490711134344) (lf 565315) (lf 68727731888189) (lf 548918)) (node (lf 12953329821) (lf 7315628109) (lf 3195179) (lf 16912449643))) (node (node (lf 40133852209159) (lf 1450033) (lf 16980353243) (lf 3244397)) (node (lf 46730922074131) (lf 68723570745373) (lf 1958123) (lf 10469965852)) (node (lf 51131384569883) (lf 14295867589) (lf 3227907) (lf 12885737536)) (node (lf 12148121765) (lf 16040730831) (lf 3522871) (lf 12148121765))) (node (node (lf 110510650499205) (lf 106114751783057) (lf 1576312102422429726) (lf 3219847)) (node (lf 117108525670547) (lf 103915996946589) (lf 131407344681134) (lf 704547)) (node (lf 34636831121435) (lf 12101532530700077023300) (lf 3490067) (lf 983107)) (node (lf 10920688686960707141640) (lf 941365585509941392) (lf 3162439) (lf 10920688686960707141640)))) (node (node (node (lf 1597587) (lf 128655344124076) (lf 1540282755446358086) (lf 3391829)) (node (lf 43432789811215) (lf 12148048020) (lf 15839592612) (lf 98966247473176)) (node (lf 1253401) (lf 12819226783) (lf 8121131093) (lf 12080144436)) (node (lf 10625612834976808796176) (lf 1679555) (lf 3227941) (lf 917590))) (node (node (lf 4764803079) (lf 3288719399) (lf 14967087323) (lf 3318163)) (node (lf 7674566190327676371080) (lf 104466222637210) (lf 57731273269289) (lf 92369446043676)) (node (lf 32437673631771) (lf 1614019) (lf 16980476092) (lf 704566)) (node (lf 303139) (lf 14832738501) (lf 3326251) (lf 16912449656))) (node (node (lf 40134925950981) (lf 35737416605737) (lf 16980353237) (lf 3342703)) (node (lf 29139004497941) (lf 106115557187765) (lf 13429734148749316948012) (lf 105563719991326)) (node (lf 85837127663781805736230924) (lf 56630687899719) (lf 3326211) (lf 12885884992)) (node (lf 30239724216359) (lf 8781650092566125265038) (lf 3309885) (lf 30239724216359))) (node (node (lf 92919001391241) (lf 797232803100295312) (lf 14966972575) (lf 3375485)) (node (lf 117108525703317) (lf 7084401006900703232156) (lf 7584194665) (lf 983075)) (node (lf 10551960982613844549658) (lf 128106595147913) (lf 3227925) (lf 13422477384)) (node (lf 10920940892388331913224) (lf 6107619411) (lf 3293511) (lf 10920940892388331913224)))) (node (node (node (lf 4630585349) (lf 4094009381) (lf 1540282755446358086) (lf 3408215)) (node (lf 113809185431687) (lf 170428463505458) (lf 57731273252903) (lf 13087473688)) (node (lf 153933775577096) (lf 11806208975238779502624) (lf 7852433461) (lf 12080300084)) (node (lf 106113677910169) (lf 1794243) (lf 3211559) (lf 1925222))) (node (node (lf 11208302727) (lf 7449600047) (lf 1810525) (lf 3195235)) (node (lf 1204243) (lf 33539064504349) (lf 66527500509225) (lf 10469531676)) (node (lf 102815008792731) (lf 46734143692805) (lf 8389599345) (lf 917558)) (node (lf 1351717) (lf 8707854109071898083468) (lf 3375413) (lf 1351717))) (node (node (lf 40134926082057) (lf 62126769446957) (lf 16980353181) (lf 3391859)) (node (lf 46732801155093) (lf 139100906021045) (lf 139104127393965) (lf 10604183582)) (node (lf 121506572230805) (lf 98530627489893313900199942) (lf 3383707) (lf 14228676692)) (node (lf 56627600613383) (lf 12396716465226540220432) (lf 3375425) (lf 56627600613383))) (node (node (lf 6198790635083801870468) (lf 3959873587) (lf 14832771233) (lf 3383707)) (node (lf 99516339626117) (lf 35738356244535) (lf 111225344864161882050265136) (lf 105564391079976)) (node (lf 8191210140077751713934) (lf 8560262142083443769540) (lf 3490073) (lf 13422755912)) (node (lf 8560081976655523119240) (lf 12544308438262509879364) (lf 3457353) (lf 8560081976655523119240))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cfa294c4cb0a51 0x10623dcc739095a 0xc4410b47bb87e2 0x37c145430d861a) (w 0xa523dec2790a3e 0x19fc30e47bf85ca 0x171a3e1c5fb0f83 0xa7c2bc85c78cfe)) (q (w 0x37c3e2c2790236 0x19e633d86788f8f 0x5660ac80c70289 0x10623e4c7c10af1) (w 0x9e414f47cb8a22 0x1f3e1f884028f9b 0x10423e8c3f10835 0xa2a3e9c1050696))) (q (q (w 0x19542d047d581ae 0x1d640d286e08b43 0x1f660d0812e8faf 0xc2e185830f042d) (w 0x1abc3edc4270efd 0x161e33d85868fbb 0x18523efc0fd081d 0x1d5a3f0c61d0cfe)) (q (w 0x14e23f1c6df034a 0x1f8420247e585ce 0xfc428b84170fcf 0x157c32e85128fd3) (w 0x197623c84848abf 0x18823f5c4270eed 0x16fa3f6c6490cb6 0x19ec30b47ef8b8e)))) (q (q (q (w 0xd161a2840c8c2f 0x177a3f8c4270e91 0x9c410b47f38b8e 0x1fde13c828c8feb) (w 0xa1e1478505050d 0xa3e39480fd0f19 0x1e2a2adc55b0b11 0x18322c4c72701fa)) (q (w 0x83c1c985b50c6e 0x100428184088ff3 0x67c18983288803 0x1fee15c85388813) (w 0x16de10785590b6d 0x1ff62e0867b0cc9 0x14e23ffc31302f9 0x118c207480185e6))) (q (q (w 0x201611382169007 0x62403c67b0b81 0x18ec2e147718ee2 0x18ec30c48098c32) (w 0x202e0d987148c33 0x1992406c1b30e99 0x2046202880f8c2e 0x1012323c67f0c8d)) (q (w 0x16d410748138a22 0x205622b85388b6b 0x200240bc4390909 0x50c21e481988be) (w 0x206e2a286ac8287 0x1ffe0d284790ffd 0x20760d382ed0655 0x169a40fc3490821))))) (q (q (q (q (w 0x1262410c5c10cf6 0x19842a748238692 0x209e00585b1104b 0x125424c822f09c1) (w 0x8ac11782029053 0xbc410b482b89c2 0x209430442f185be 0x1252412c3930016)) (q (w 0xae414a482d89b2 0x20c613c829c905f 0x20ce17082f5042d 0x188a2abc5590aad) (w 0x20d62e685598c76 0x20de2a585e90685 0x126241cc3930c0a 0xae4193483b837e))) (q (q (w 0x20fe41a82a0907b 0x1602300c63b0c01 0xba418545818aba 0x21060cd832b0652) (w 0x2a421c0d90d71 0x12722a7c5510a9e 0x15742d54551837e 0x173a422c1f50b57)) (q (w 0x37c3fb45cf8aba 0x15762ae85c4908f 0x83a2e2c827041d 0x18241c945b18b62) (w 0x209e16b82168c13 0xbbe17782dd042d 0x10f232cc65b0cb1 0x212e23d88498282)))) (q (q (q (w 0x17062e0867b0af5 0x213628f80df0519 0x15f42ffc65b0bfd 0x210e06f8842909f) (w 0x1014428c6170af5 0x152c2a4800a90a7 0x21563e085be8a97 0x15f42d4c65b0b51)) (q (w 0x2c41b854890af 0x1f263e4841a8a93 0x106a41bc3f10236 0x216e13c8859907e) (w 0x217620188510235 0x2132428c8510805 0xa8a426c1b70376 0x12c08f485f8606))) (q (q (w 0x218e1a8849890c3 0x1032432c84f023d 0x19fc2d248678692 0x21ae03e813090d3) (w 0x21b615288350835 0xa5a413c2e3104d 0x1fbc145486f83a2 0x7d442b81208fdf)) (q (w 0x106c28684a290af 0xc94137882690e3 0x11243e748738652 0xc3243bc0d910eb) (w 0xb9c29b832509b6 0xcac139830c90f3 0xf741b9487b864a 0x21fe224840290fb)))))) (q (q (q (q (q (w 0x4de09b81390ff1 0x89e19582270535 0x100a30ec8690c39 0x21da434c7bb0fc2) (w 0x1ec441348778a36 0xba410b488185ce 0x214408c488385b2 0x214628684a68233)) (q (w 0x4ba442c4b10f65 0x1f8420d4887807e 0x1f861f883570f9e 0x143c31d864b094d) (w 0x13c429946238c46 0x106c311886c89e3 0x21b61f3848a8c47 0x4e421a488988b6))) (q (q (w 0x189c33f8584886b 0xfdc09c843502a6 0xfde32d86488273 0x10d609780290259) (w 0x198a2c2c8510835 0x4fc15b46278f82 0x19264078402856f 0x203e3cb83570ef9)) (q (w 0x1b3a402c2431009 0x146c06580f510fe 0xc34171822690a3 0x222e0d98328844f) (w 0xdd2446c0fd0821 0xed4245488f87ba 0x155e2ab800a9123 0x54c0ab8085026d)))) (q (q (q (w 0xbf41924137830a 0xd5c31141538572 0x22560e8829a9127 0x1d6444bc53f0ea9) (w 0x3c00681149133 0x21be07c886e9137 0xf5a2f2c5e70bc9 0x9943da40a38146)) (q (w 0x4c08743d78d1e 0xc2c194410f8226 0x145443a4113834a 0x227622b840e90eb) (w 0x227e395853f0e4d 0x228617582db042d 0x228e28f80e310fd 0x84e108821305f5))) (q (q (w 0x1042434c3f110d1 0x179c2c6402d805a 0x22962a287b48b1b 0x12ec3be48a78a82) (w 0xb9c14a48a9897e 0x1b3443f87b49157 0xd9e19c836690ff 0xd92267c4cf09dd)) (q (w 0x133427043398672 0x138607a87be86cb 0x79a26bc4c509ad 0x6e40f241e78372) (w 0xa0e0dd828283cb 0xd7a1a1c32f0685 0xcc41b0435f8662 0x13a626384e886c3))))) (q (q (q (q (w 0x1232275c4c709d5 0x6dc0e2448d8992 0x71e0db81c6838b 0x211a277c5190fed) (w 0x133441547bf8a3e 0x4e623581388fef 0x2a2aac5550015 0x154c005454d8a9a)) (q (w 0x154e2b580c28017 0x30a2b5c56f0185 0x15c4061456d8ada 0x15be2d6820e8187) (w 0x83a2b8c5af041d 0x16e4112420f8b66 0xa0e2de8282844b 0xe4a2d6c6050725))) (q (q (w 0x182c1c945af8c0e 0x16e630683928b67 0xf2a1c9c60f0725 0x190424643cb8c22) (w 0x1816322848c8b7b 0x1232303c63f0919 0x18f4246460b8c86 0x144e32f8512891b)) (q (w 0x14a2306c6710a51 0x19cc294460f8cea 0x154e33f85528a53 0x144a112c67b0449) (w 0x196c2b345138cf6 0x15fe31d857e8acf 0xf2a2b5c63b0ad5 0x179c2c543cb8c76)))) (q (q (q (w 0x15a62f385688b17 0x17ba061c5e70185 0x19b42b745e78cda 0x16b633685ac8adf) (w 0x15d2246c66d0919 0x19bc2ca45758cde 0x1536337854c8b2b 0x16ba2b8c66f0ae1)) (q (w 0x19bc30345af8cde 0x15de33085768bdf 0x17ca2cbc6610b2d 0x19842de45f38cc2) (w 0x166632a85988b7b 0x17aa303c6550ca5 0x19542fa45eb8caa 0x2e32a800a8beb))) (q (q (w 0x16ca107c655041d 0x18dc2fb45b38caa 0x184631b86348bef 0x16e22aac6370aa9) (w 0x17742ed45b98c6e 0x16762ee859c8bb7 0x622c1c5dd0b05 0xcdc00c439b8736)) (q (w 0xcb61968018866f 0x621cbc3970031 0x1d7c00c439f873e 0x18d63a380188bbb) (w 0x6231bc7750031 0x1d8c00c463b8eda 0x18fe39880188c7b 0x62320c69f0031))))))) (q (q (q (q (q (q (w 0x5c1d040198e32 0x4600883a0802f 0x181200ac0150741 0x6f430543a1837a) (w 0x12360de848c8c0b 0x16f22f7c1bd0bdd 0x1fcc18f45bd837a 0x1712305c3030f9a)) (q (w 0xa2c0e1827d04f6 0x5c3b84643850e 0x19163d68011002a 0xa7a329c303053d) (w 0x11d400a46558b9e 0x1ff4145465b88e2 0x19860e582968cbf 0x38c336c8110a41))) (q (q (w 0x1c6c1ab87208cdf 0x11b423585b88ce3 0x9f409a85528ce7 0x182e162860a8aa7) (w 0x19d613c87ef0f99 0xc44194467b8606 0x1a7e19d84128cff 0x2092018c0310525)) (q (w 0xa2a1fac3f507e6 0x1c6640386171026 0x7660ec81df0b89 0x9be139826f042d) (w 0x1712139c1dd0949 0x9bc34645c584fe 0xa0414f426f8f5a 0x134626885368e63)))) (q (q (q (w 0x46a3a3c3130da9 0x144414f475f819e 0x1db60df82988ec7 0xcb23bac1dd094d) (w 0xe023f7c0f1020a 0x5c31a47f386c6 0xa823fec011002a 0x1bc05e481183b6)) (q (w 0x83c2ec48138116 0x166a412c2a70612 0xffa415c1c70aaa 0x16ea423c333065e) (w 0xa8a134c2690ade 0x1b422b7c239046e 0x19aa2ddc2e705ca 0xbf414e48ad8b02))) (q (q (w 0x22c61578308915f 0x22ce3d787e50ea1 0x22d637c87e50dd1 0x22de3b987e50e89) (w 0x7ca45cc04d023d 0x1d4c3fe48bb8046 0x14841fb86668ffb 0x94412b85b4917b)) (q (w 0x4400a863c84a3 0x207a12bc795002e 0xfcc1ff463d81e2 0x19362e7864c917f) (w 0x18ea460c2e50535 0x230e3d48017002a 0xa52462c0f10821 0x26c05a40318062))))) (q (q (q (q (w 0x211e423875c918f 0x7fa1afc03906bd 0x6fc14b48c98096 0x23361f084889197) (w 0x58c048447788ee 0x2ec114802f0776 0xf441b3402f816e 0x1cc07c81308123)) (q (w 0x1c4429f870c82c7 0x233e26d85368453 0xf6096803d0261 0x1c32468c1a70649) (w 0x1f043dd48d38972 0x235e249841291ab 0x107246cc3490829 0x118c29c48db86ae))) (q (q (w 0x129a46fc2ed11bb 0x91c44148e18fda 0x66c18983250a7a 0x1f9438848e39082) (w 0x219e210886691cb 0x21c2473c42111b1 0x14f2438c7c10c8e 0x23542bc48e9848e)) (q (w 0x23ae22b853a91ab 0x17120bbc14f02ed 0xa8c14f873103c2 0x23b61f084808b8b) (w 0x10c621684310805 0x23be0dc81bb0539 0xcac19282b51009 0x23c60d98484900b)))) (q (q (q (w 0x20da479c0d70235 0x31c19648f581b2 0xccc198841a91ef 0x23ee404828a91f3) (w 0x23f629e824d02f9 0x106a47bc0fb11ed 0x23fe19983310f82 0xdbc480c4b90ed5)) (q (w 0x1f42481c32f0662 0x1d6c48185fb0f82 0x108c21387610eba 0xcc4243848507b2) (w 0x240e0d984390876 0x1dba3efc4230fbd 0x14fc3b549039206 0x2004483c773120b))) (q (q (w 0x185420280d90d7e 0x145c21c832f0666 0x1f0447c87609213 0x1482484c9091217) (w 0x1dcc28a890d9202 0x106c3e086630fca 0x103c210875b0ec2 0xcc4484875d0fde)) (q (w 0x1d6a484c4390666 0x1d9420784b30842 0x144c296828b0196 0x106c312861f0aba) (w 0x9e419a83330662 0x198c290440f8a32 0xcc420d840f0f82 0x10e43b085190666)))))) (q (q (q (q (q (w 0x240c34e89090e2e 0x1ef2207c76f0e5e 0x18542ae855f0a5a 0x1d7406f84050c36) (w 0xcd41978333081e 0x242438b851904f2 0x1dbc39789030d3a 0x15743fd87bc881f)) (q (w 0x37c202861b121f 0x244628c832f0666 0x244e3e0841b0ec1 0x1afc06b828b0b7e) (w 0x1dcc29c82b905da 0x10e41998331081e 0x242438b851904f2 0x1dbc39789030d3a))) (q (q (w 0x10e62a2876a881f 0x103c3a289038ede 0x24260e5829a881f 0x1c41b884bf0e01) (w 0x12fe19783310096 0x14f248ac4390e89 0x44196491788ea 0x115c3ae4919802e)) (q (w 0x246e28a85170ee6 0x52c15982b50649 0x6cc063815f123b 0x24760d9891c82bf) (w 0x241a14dc8050535 0x4b2402c91d08be 0x24043ad491d8366 0x148448e8901884e)))) (q (q (q (w 0x247e064875d0a2e 0x247a490c0e30515 0xccc1ff86170cca 0x1d7428b843f065e) (w 0x52a0afc15f100a 0x2254402c2b305ca 0x4b244ac8f7065a 0x5240cf891f8846)) (q (w 0x32414a84e10566 0x24720a4c8f7112a 0x57a44ac0c90846 0x247620789150846) (w 0x1cc25fc4bf0eb5 0x67c31081310bfe 0xccc19881150836 0x67c0a34923865a))) (q (q (w 0x24744914147834e 0x23dc44a8147123e 0x1d84207891502be 0x2256176853a82bf) (w 0x198a485c90b0cc5 0x1cc09848ff91fe 0xcb425f832d028e 0x4b609681310192)) (q (w 0x51e19a83310ee9 0x246225fc2ed0a71 0x121420a83b1079a 0x1da40d984230916) (w 0x17fc096477591ee 0x121423484170c42 0x4b60d983330662 0x4b423480cb0fd1))))) (q (q (q (q (w 0xcc40d98901090a 0x14843ba875d065e 0x2454207890b0ec2 0x52438b412d82be) (w 0x4b428b85190eba 0x23aa096c40f122a 0x1d743f7891b11ae 0x14543b982e70a2e)) (q (w 0x1d7417387ef0532 0x52628a85170ee6 0x12ec29089130cc5 0x1c0419983310ed6) (w 0x241c0a482e71212 0x57e23c853c8293 0x31c19688050061 0x14da018c40f0292))) (q (q (w 0xbf414f414985d6 0x52626d8148881f 0x237c35f4417861a 0x1ef4145875d01ae) (w 0x117c35f477584f2 0x1dd415c82c90a72 0x24143b9860f0b6e 0x144c14f82af0476)) (q (w 0x189430f85cf0aba 0xcc43b0885b0836 0xcd43b386eb0666 0x9e4096869d071e) (w 0xc438b85190e5e 0x4b632a86248063 0xa2a018c0311229 0x117c29c45b78aba)))) (q (q (q (w 0x105622a84148cab 0x1212018c0310edd 0x37c20246eb833a 0x1d9e19783330a3e) (w 0x205a32ec1a10cb9 0x3dc40147e98876 0x1fbe173890881ef 0x1a7431280d70b6d)) (q (w 0x6940be810d11f2 0x51418780a50876 0x228413c85190296 0x14e438b82b90566) (w 0x115c48187450fca 0x1afc3b7872f0ed2 0x23e2018c0310026 0xccc06c814b8fce))) (q (q (w 0xccc0a5430f865e 0xa6a0a5c517065e 0x32c071871705ce 0x1a743b481b30296) (w 0x245435f8517061e 0xc63b780310eba 0x52e29084ad0ec9 0x117c21c84bf0e89)) (q (w 0x1c5a018c76f0062 0x10ee22f88191222 0x14ea018c0310ec1 0x9e428945b79122) (w 0x200e13c828a8fcf 0xc63b78031120d 0x201621f8459108d 0x205e0d782e502d1)))))))) (q (q (q (q (q (q (q (w 0x1d9c0658717122a 0x1afc30b8805080a 0x106c28b830f0c3e 0xcc421087610eba) (w 0xc3e018832f0666 0x10ee2a0843b0ee5 0x1afa402c479090d 0x32c06c8717102e)) (q (w 0x211c2028767087e 0x1d9e3ae832f0666 0x106c3e086631219 0x1d6c19983310ec2) (w 0x1f9438b430f861e 0x145428c891b0ee6 0xc3e21c8745061e 0x145c213890d0eb5))) (q (q (w 0x1a74211890b0eba 0x214c08d430f861e 0x214e07e88d8908f 0x1d1406c843b0d7d) (w 0x199430b8767080a 0x1cbc018832f0666 0x51a21dc51707f6 0x5448c4147917a)) (q (w 0x1d940a387008ecf 0x1d963b48766828f 0x51e25584c1028d 0x1d8428b88ff0295) (w 0x1d941f087f28ecf 0x214c22684550692 0x1d9e03487670eba 0x2232119c23306c9)))) (q (q (q (w 0x14fc3b948538692 0xf840a3838690b7 0x145c0a3488d8a2e 0x1cbc18788530eba) (w 0x51c1b38384828f 0x1d9c429875d111a 0x51e397830f0ed6 0x12ec1c2c8ff0a41)) (q (w 0x1d8414b81cb0e02 0x51c1a6832d01d2 0x1d9c429875d0a2e 0x14820a3c30f0ed6) (w 0x1d7447f88538a2e 0x12ec0748761103e 0x1f40398701065a 0x1dac1878767028e))) (q (q (w 0x151429f88b680e7 0x1dac21d814a828f 0x1ce28b80730d3a 0x19a40a5891b0819) (w 0xcc43b0841b0ab2 0x1cc3ae83490666 0x51a039c76b061e 0x22ac3a2414788ae)) (q (w 0x1dac48287730a8a 0x51e0a3885a8297 0x51c3ae85170cd9 0x1d6c25c814b0196) (w 0xcbc199876b00e6 0x7142cc860c80e7 0x1e1c780070976 0xaac10f852d0ed6))))) (q (q (q (q (w 0x1994277828b0a42 0x185430b855d0abe 0xccc06584050c36 0x146413c8335065e) (w 0x10120a3c75d0e2e 0x52e197833311f6 0xc40b482ed10b5 0x1dac3978073028e)) (q (w 0x216a0a3c4390e8a 0x51e3b5814708be 0x199427780070a41 0xafc164855d0abe) (w 0x186c30a8617059a 0xccc07184050296 0x146413c8335065e 0x1afc0d78146800f))) (q (q (w 0x1dac21c8745000e 0x1cc38b872f0eba 0x51e238843c800f 0x1d843ba885511f1) (w 0xae424581b30d3a 0xf3c29e414b8a72 0x51c3b2432d879a 0xc340a583b5065a)) (q (w 0x115c29a85390462 0x151429f87450ee6 0xc3c01887690ed6 0x1cc38b85190e5e) (w 0xec42064007800e 0x1ce11883648063 0x5a2003c0070edd 0x207a0a5c1a701ea)))) (q (q (q (w 0x115c206423181d6 0xd9622b8534861f 0xe3e0e580e9052d 0xec6213807d025d) (w 0x10e63ab85430f6d 0x37c08d443b8f66 0x1a763e582a08cdb 0x5400880170bb9)) (q (w 0xc5415b45dd8f12 0x1afe0e58292856f 0xd9a397c26b0fe9 0xdfc1c383d30082) (w 0x1af4400871486cf 0x1af23a2c0d901be 0xf8c051475b85e6 0x1d76282829e8147))) (q (q (w 0x1d9606a80e50aad 0x4400a80170c81 0xf9c00a46418d56 0x12e43d0476787c2) (w 0x146429047698966 0x1ea400888c28ee7 0x1f2e0c188f28eeb 0x7121a2c4550689)) (q (w 0x16c42aa85971022 0xf5426747f58b6a 0xe420d485b849a 0x198c2e787c10542) (w 0x15643dd488d8cd6 0x1482448c7cd0b9a 0x1bd2456c11b115a 0x22f637b88b78a7e)))))) (q (q (q (q (q (w 0x1bd2461c5450de9 0x22dc37c48d78976 0x172c1fb84a4916f 0x23ae46186e891b3) (w 0x23ce33585cf0541 0x1b9c0dd81b90a42 0x1bb422b88b491ef 0x230c29588f70a2e)) (q (w 0x1bd425686f0916b 0xa82378c6f7116a 0x14f20dcc1bb0372 0x23de27188b588d2) (w 0x1bc637b86f1116d 0x183216bc2d70d7d 0x1bd425c83430bd6 0x1484002c20b000a))) (q (q (w 0xea421788070cca 0x37c2018405109a 0x6f40dd855f117a 0xfc437886e50a3e) (w 0x1b9c17e88ee8417 0xc7446886e88deb 0x1b9a45bc2b905fa 0x38c35a88b711de)) (q (w 0x1574144828d116f 0x6dc0dd88530cd6 0x234637886e50a3e 0x1bd617686f50649) (w 0x10141d4842f0009 0x1bd435a80e30806 0x1bc4372851f0366 0x22f446888eb0df2)))) (q (q (q (w 0x6f40dd855f0b8e 0xfc437886e50a3e 0x1ad2002c20b0d26 0x10fc22f840301c6) (w 0x6f637886e50a3e 0xd82105c42710d5 0x1437b46f58be2 0xc9415a872e800b)) (q (w 0x5a446b86e3103a 0x1ba437981a7037a 0xae435a88c30196 0xa24290869301c6) (w 0x16fc331884d051a 0x1be40db81bb000a 0x1b9428f83f1117a 0x1a4a002c6f70de2))) (q (q (w 0x21341468289116e 0x1b9428f81b70376 0x186c2e7855d0de2 0xf342454005800a) (w 0x6f60d988f102d3 0x16fc2e381b90dcd 0x115c29c82b90512 0x1437681b70376)) (q (w 0x1bdc28c88bd0df2 0x100a002c6f10dca 0x1437741b79012 0x6e622d85b6800b) (w 0x16f20ddc3350c09 0xcd41d042b5866a 0xf3619a848c8743 0x8ca19ac3350bdd))))) (q (q (q (q (w 0x10941184233877a 0xc61d980308463 0x154a0a5c2e50295 0x61c30540d181a2) (w 0x154e28f8718891b 0x1a322dbc5170cdd 0x1dc22dec70f00f6 0x23722f7c70f00d6)) (q (w 0x197c3b9460585e6 0x142a4460b8a32 0x100c40482868a93 0x14d429b843f0572) (w 0x19be22f86bc8cbf 0x1a4e2e387c10d39 0x47234ec0f10cc1 0x122a35ac3570f92))) (q (q (w 0xfe420d46e387da 0x235408d43f986ae 0xa9c154829c8dcb 0x1b9e1ab84a28553) (w 0x1ba6009800d0211 0x1bb62d7863108dd 0xffa377c3570835 0x155c2a483930882)) (q (w 0xa0415046f1800a 0x13ae11e84ea8de7 0x142a5857301cd 0x1bde10c81c68ae7) (w 0xf7e12d825907bd 0x37406f80cf1055 0x7d40f9811d0432 0x214a37cc00500be)))) (q (q (q (w 0x1c663dd86278c4e 0x1f2621181b30261 0x121a0b4c1690909 0x95a404c3e108ea) (w 0x6cc242888908e2 0x10623f5c7770fd6 0x17e41b0481d88d6 0xdc06e85571057)) (q (w 0x143af811f0236 0x3741a08404909b 0xd842f885af0a9a 0x5c415187310072) (w 0x185c3e0841b109a 0x198c23585cf0b02 0x214c38c866b0cca 0xd06002851707e2))) (q (q (w 0x47a426c4db0a69 0x1409b486b8316 0x190e0028642826f 0x152a0ecc00503b1) (w 0x14005454b800a 0x1536002854c8017 0x155a1fac00507e9 0x142a74557800a)) (q (w 0x155600285548a9f 0x16c22dac0050b69 0x142b845b1800a 0x83e002820e8ae3) (w 0x9423fcc0050ff1 0x141344251800a 0x2096002882484d3 0x1d922e2c0050b89))))))) (q (q (q (q (q (q (w 0x143fa4765800a 0x15542d181e4800b 0x15862a585608feb 0x22de0e285550b35) (w 0xe4a45ec0d90dc9 0x113c32048c38aae 0x143c25248d18772 0x173c46ac6470542)) (q (w 0x2376335866311af 0x9da475c2e70645 0x23ac115821705ae 0xb9c19286ab036a) (w 0xb9c29b88d109da 0x11d4320422b8fca 0xee4115853d086e 0x105c17385370fca))) (q (q (w 0x35c361422b8d56 0xa2c01188b684ef 0x1d941d043b98512 0x248220bc35706b2) (w 0x1d6221bc51f058a 0x104a320c5450a7e 0x133429b46ab820a 0x1eb429f87a891a3)) (q (w 0x18242f9836091d7 0x23be15a86088be7 0x23e609780c50261 0x1ea247fc1dd1061) (w 0x7741514901895a 0x24160c4811e9207 0x7d226ac4d50ff1 0x2204468490783ba)))) (q (q (q (w 0xdba10ac2150f62 0x1640fa48d186ae 0x20ae2ab882a9217 0x243615085110835) (w 0xa62022c045110d 0x116424348878572 0x244e26685349223 0x173c3b1c7630835)) (q (w 0x245633187c10cd6 0x1d4e3a985450f51 0x1612030c56100c1 0x165c2d8456186ba) (w 0x1ea627387f88b0b 0x129a48cc7c10ddd 0x17c1ba491b83b2 0x247e1f68482923b))) (q (q (w 0x248e2d881db0a9d 0x14ea489c4571225 0x100c145843f0572 0xdc01a890c924b) (w 0x12141f68428806b 0xe42ab490d890e 0x4ee156813a924f 0x249244ac45f1129)) (q (w 0x19ac332855d0c2e 0x1464266852107e2 0x1eb2492c2790f5a 0x23ac10a47538ea6) (w 0x38c49242158ea6 0x225448986cb0f12 0x23ac3d844cd899a 0x1c943a9873d099a))))) (q (q (q (q (w 0x1eb210ac795042a 0x8563cf82151202 0x22d2266c5070949 0x13408e450785fa) (w 0x1c9601c81f48d97 0x22b239ec361006e 0xf1420d47538316 0x1e562a483fe8f13)) (q (w 0x1e7e2ab835d0835 0xe4c1a1842d117d 0xa0c2af47ad8bda 0x229a141c4cb041a) (w 0x12923d8c6cd1032 0x10bc2af489589d2 0x16cc316844a916b 0x22fe1c6844a8b67))) (q (q (w 0x1cfa475c5450f61 0x13439249018a8a 0xa0a392c5570836 0x18cc23742838992) (w 0x1d6e173875a9227 0x7cc0fb823703cd 0x24961f68486846f 0x7ca494c8190d75)) (q (w 0x13420d892b8072 0x7d410281e6809b 0x79e11b86f7038e 0x20e43bd89250d11) (w 0x17c02980590302 0x106c08e88ad078a 0x10c421f832f0752 0xfc428b8403080a)))) (q (q (q (w 0x199430b866b0b02 0x11a442986630f82 0x1bdc02642058e32 0x8de2ce87250aae) (w 0x166400581c70099 0x71e3e082090506 0x106c1e2842d08dd 0x8dc31c87190507)) (q (w 0x3740678517070a 0x16ac33187c1040a 0xfc414288530cd6 0x1af440087588d13) (w 0x1dee294855e8e4b 0xe4c22288eb0e49 0xe1411b80d9038e 0x1f0406e80cf0a2e))) (q (q (w 0x214c33585ab0cc6 0x249621f83f1050a 0x1d4439284450725 0x240c415492d887e) (w 0x21ac18188b900be 0x1a24492892d0316 0x3642c085cf085a 0x8dc38c841b078a)) (q (w 0x3740678517070a 0x16ac33187c1040a 0xfc414288530cd6 0x167c2cd81e68d13) (w 0xd5c1ac854d0aaa 0x11bc1c587ad00be 0x1eb41ab874e9173 0xf143a8846f0716)))))) (q (q (q (q (q (w 0x8dc31c87190836 0x81406e80cf070a 0x19ac2d586630f82 0x214c3328617050a) (w 0x22e2492c51707e2 0xf143328617038e 0xe1411b86390836 0x1f0406e80cf0a2e)) (q (w 0x214c33585ab0cc6 0x232c0fb48b987e2 0x15542af827f04a2 0x17c1ab83590742) (w 0xe441c584330f5a 0x32c49288b908de 0x18e438c841b078a 0x3740678385046e))) (q (q (w 0x16ac33187c1040a 0x199430b82850cd6 0x22e628b83f110a6 0xd7402686f70e79) (w 0x17442ea854b0b32 0x7ca2ccc2370bf2 0x166c0ee89070dee 0x22622e8c5551056)) (q (w 0x17e61f6848708be 0x47c0c081890d06 0x1d2435e866b0b02 0x199430b83ff067a) (w 0x232e28b83f110a6 0x16434181ad0bf1 0xe4c19e87491196 0xe1411b87510d7a)))) (q (q (q (w 0xffc142866b0b56 0x207428b86650c2e 0xfc442986630f82 0x151406c87b08bf3) (w 0x11a434488b90bf2 0x81406780dd01b2 0x198c3e0841b078a 0x17e638c83f110a6)) (q (w 0x19ac2d5876d0099 0xa0a026c6630f82 0x145c1c282370c72 0x198c3e080dd019e) (w 0xa14429866b0b56 0xe2c237428387e2 0x17b420d83c50686 0x1f041c282370c72))) (q (q (w 0xa1433585ab0cc6 0x214c332861707fe 0x2b2344c51707e2 0x16d412c81f70442) (w 0xe44219855f04fe 0x79c0eb809908de 0x16442cf859b032e 0x15342aa86f90aca)) (q (w 0xdac1ac811f0742 0xffc344805f06ae 0x185c2b485810506 0x106c1e280d90cca) (w 0x145c1c282370c72 0x198c3e080dd019e 0xa14429866b0b56 0x20aa04cc31907e2))))) (q (q (q (q (w 0x71c172804d04e6 0xa1426384c90d92 0x198c323866b0b56 0x71e3f28742832f) (w 0x6fc274825b03e1 0x143c2da8299094a 0x240c1508307060a 0x1341a0855503ba)) (q (w 0xe4c22285bb038e 0x106c32385cf032e 0x145c1c282370cae 0x2074142866b0b56) (w 0xfc442986630f82 0x604241404d887e 0x2474214811f07b2 0xff4026836900be))) (q (q (w 0x160408b83fb087e 0x32c33486010cd6 0x214c06780dd01b2 0x1aec22f8742809b) (w 0x1bdc0fa41e7838e 0x14fc39f422183e6 0x8920f3c1e704e7 0x96c2dd82d30eda)) (q (w 0x16d425284e90a7e 0xa8418383050a1e 0xd740ee89030aaa 0xeac1d681e70682) (w 0x173c1a18599032e 0x195c2f6841b0c8e 0x198c3e08385046e 0xc64142866b0b56)))) (q (q (q (w 0x214c332861707fe 0x1eba0cbc51707e2 0xb44299848508be 0x83410486c90bae) (w 0x15540c084c50996 0xd64214811f0726 0x65c1b4805f067a 0x26440e804d07fe)) (q (w 0x185c2c0811707f6 0x32c23486650cf2 0x8dc20d83c501b2 0x3740678517070a) (w 0x19ac2d586630f82 0xc641f8828510a6 0x13638c82050bf2 0x26600f836d0a91))) (q (q (w 0xf1400f836d1071 0x10c40cbc41b023a 0x1c2c380871903cf 0x198c3e0866b0b02) (w 0x145c20184050752 0x214c332861707e2 0x79c3dd4205809a 0xfc420184050752)) (q (w 0xfba104c51703cf 0x2064114420d865a 0x13410280d90d6e 0xb5410785d4809b) (w 0x6600b8018840b 0xcbc3e08723032d 0x132413e855e832f 0x4740f380990996))))))))) (q (q (q (q (q (q (q (q (w 0x1b2c3e081970836 0x10141d4832f0862 0x160428b83f10806 0x198c33286170cd6) (w 0x65e38c804d10a6 0x37c107c5450e4d 0x65c02680df0e2a 0x8de22f84be844b)) (q (w 0x37c1128843113e 0x4720cbc04d032e 0x79a029c0dd00a6 0x198c3e0866b0b02) (w 0x1bec06f870b0e02 0x214c3328617032e 0x1ac2026c517009a 0x89634b86911032))) (q (q (w 0x663b380110031 0xa0e3f8865d0dad 0x7742a4802703e5 0x230a168c09906ae) (w 0xa6a169c33f06aa 0x6a407a814b05ca 0xd0638982150d76 0x157a1d5c5450f4d)) (q (w 0x8ac35844838556 0x111c461422b8d2e 0x22ea221c0e10886 0x8c0fb45658036) (w 0x13242af40238036 0xcf41c945918996 0x94e12985b08b33 0x17560e082c3050d)))) (q (q (q (w 0x18210ec21d03ed 0x8f427f40af815e 0x1d6211ec25503ea 0xd541a145d7914e) (w 0x18a431685ad0bd6 0x23ba2f5c3a90896 0xf322f6c35506ae 0xd0c41c85e906b6)) (q (w 0x17ac297855f0bda 0x16e43bd43cd8752 0x122a2fcc3550bda 0x1df435683ed084e) (w 0xbb439646298d16 0x6cc245462d8d76 0x96c12a85b08cbb 0x1114220860884ab))) (q (q (w 0x94e12c825284b7 0x7d212cc389117d 0x22d2344c007015e 0x10141d482d30376) (w 0xfc413c85910806 0xdd236bc3570a2e 0x16c237cc83103da 0x1522380c1f103ae)) (q (w 0x1db620184050752 0x1e523bdc1dd0541 0x183a3cac38904b2 0x207621787b18556) (w 0x14e2141c2830d35 0x22d610a86b11142 0x22e607281c309dd 0xb0c15d82510e01))))) (q (q (q (q (w 0x20c2128c2790512 0xabc37c42bb83da 0x10bc225860f074e 0xb0e071862f07fa) (w 0x75c418823903e9 0xcf41c98527000a 0x70416183ff06da 0xb0e1aa827907e2)) (q (w 0xffc10d836d03ed 0xa24155881d05aa 0x38c13c83f10586 0x148c2cc83fe8437) (w 0x105c2af821b04b6 0x174c1f882790b22 0x18bc3ca421b86aa 0x22cc39142ab8aae))) (q (q (w 0xa7415681548587 0x2ac129827f0552 0x20ac2e881dd00c2 0xff42a48389075a) (w 0xa2a030c0070a9e 0xb4c13e85f90906 0x1d52055c3f10bda 0x2aa0aac7270fca)) (q (w 0xd6416940ab86b2 0xfc420d829d867a 0xb5623582ad81aa 0x24aa1aac1a10d65) (w 0x1a42217c41b006e 0x2ac20d444b846e 0xfc414381c31072 0x14e43a140ab8f82)))) (q (q (q (w 0x1c23680ab0572 0x1292055c3a9087e 0x143c13e827b03b2 0xa2c39c81c30382) (w 0x14f415c84e3050e 0x1c39687470a72 0x191c055874308d2 0x100c2028431087e)) (q (w 0x1aea055c73b07e2 0x12120e1c62d0caa 0x70c3a141d988be 0x1c6428b80ab01c6) (w 0x185c335855d0cc6 0x2ae48088530cca 0x70e0e082c9050d 0x106a241c27d0aad))) (q (q (w 0x12a40dd45278bd6 0xe4c0eb855f078e 0x155c002860d0dae 0x15ac00585550eda) (w 0x173c33482bf029e 0x198c2c888b90c8e 0x9e41458431111a 0x145c20184050752)) (q (w 0x704332861707e2 0x214c335855d09de 0x100c20284310a4e 0x22e43e086650c2e) (w 0x198c2c8866b0aba 0xfc442982790a2e 0xbfc15d8372857f 0x183c1e283c30556)))))) (q (q (q (q (q (w 0x157c219863908de 0x194c128877b0742 0x199430b85ab0b9e 0x198c2c886690c02) (w 0x15543b280e30a2e 0x223415f80d50a9e 0x22e400383f104f2 0x946429866b0aba)) (q (w 0xa8415dc1dd1055 0xfc423682d50836 0x13a22a4c0d504f2 0x77447f84a9047e) (w 0x1eb42af84170376 0x191c1c6838b0866 0x195c1f882790b22 0x157c157860e847f))) (q (q (w 0x191c41884a90742 0x1ec42af42af84f2 0x7740f683a10512 0xf1c1558373055e) (w 0x9e423783c50786 0x20ec14441ed8c72 0x12a427383090552 0x6ec0ee88ff0986)) (q (w 0x1eb42af8369082e 0xe341c58433047e 0x1d94071864703da 0x35400585d90aaa) (w 0x9e42c885490676 0x6ee00387c107e2 0x106c150821b0575 0x1d9413c87c107e2)))) (q (q (q (w 0xffc12c80d50a9e 0x16ac2e782510376 0x19a430086650c2e 0x18bc07185170cc6) (w 0x22e438c82bf0eca 0x9e4446866b0aba 0x1c05583f110a6 0x14e422f86c68157)) (q (w 0x7b613980aa8377 0xfc43b287890725 0x1441b8421b800e 0xf3420d425186b2) (w 0x100c20284310516 0x199430b88a30f82 0x1644335855d1172 0x214c13c85170cc6))) (q (q (w 0x77425442a987e2 0x20c411c86888557 0x704044800503ae 0x1c2a5856304f2) (w 0x142978288800b 0xaac1d0855f0a4a 0x11b41b78541032a 0xf141e183c9078e)) (q (w 0x173c1fe844504b6 0x180432385690b56 0x199430b88a30cd2 0x1d9428b86630b22) (w 0x3542a5858f0a9e 0xfc413c888d0552 0x19ac2ae88b9000e 0x14fc11f400590a6))))) (q (q (q (q (w 0x3542aa86170b9e 0x1d94335855d1172 0x198c13c888d0552 0x214c332851707e2) (w 0x65631c846e8113 0xf1c155853f0f41 0x15240448195078a 0xaa43b2800507fe)) (q (w 0x173c38c804d000e 0x185c05586470f82 0x19ac2ae88b90cca 0x223428b86630b22) (w 0x7b41f8885304f2 0x1cb40e38712800b 0x2ae09a856a8113 0x106a09ac22303ed))) (q (q (w 0x1e2441c819586b2 0x10fc04440018002 0x199430b84031202 0xfc400288530a2e) (w 0x106c1ae873c8113 0x110c21782510dee 0x166c2f880d301c2 0xfc42dc85af0b66)) (q (w 0x446141c187fa 0x1cb20f6c46b08da 0x1d0c48087131156 0x22604480050196) (w 0x77414082d30be5 0x11b442f86530836 0xa04055423987e2 0x138c15540ab83da)))) (q (q (q (w 0xc4c29e87210ce2 0xcfc29380ab0da6 0x1c5447884270e36 0x1c34b8723041e) (w 0x198c32387c108d2 0xea421f84310cd2 0xfc428b8403080a 0x8fe42986650c2e)) (q (w 0x217c0ed83ab0471 0x198c3e0866b0b9e 0x100c20283a90862 0x199430b83f10a2e) (w 0xb441b0423990a6 0x2ac2f88003067e 0xb0c00085b30b5e 0x16ac236841b0472))) (q (q (w 0x19a433187c10cd6 0x10141d4843f0862 0x185c1f885170806 0x1e82001c8530cca) (w 0xf1c15580ab8a8a 0xeac3764239878a 0x94633186470472 0xaac144c7e50e9d)) (q (w 0xb0c37683c5078e 0x7c0f942a9800e 0x7ce3798557004e 0x191c11f82510551) (w 0xea421f84310cc6 0xfc428b8403080a 0xc42986650c2e 0x1e24376423f800e))))))) (q (q (q (q (q (q (w 0x1ebc33187c104a3 0x10c41d48003047e 0xfc428b8403080a 0x214c3328617000e) (w 0x9414e882a8007 0x217c0ee80aa847f 0xaa6429866b0b9e 0x1ae438d80d30539)) (q (w 0x14e447882ed084e 0xf8400c42af8e46 0xa7438d84270912 0x117c22786b901a6) (w 0x85439182af08b6 0x111c17686b88033 0xffc21f81c10a72 0x1c8c38a880b0032))) (q (q (w 0x6600383f10d2e 0x1840b88175015d 0xe941d682a30ba2 0x7b414e81dd06ba) (w 0x1f9439280d30512 0x15a42c585cf000e 0xfc420d82a90032 0x19a4300846d08d6)) (q (w 0x199430b86630f82 0x11a4429866b0b56 0x2be00180250a2e 0x30439883050bf1) (w 0x11ac23681ed1072 0xabe01287c10836 0x8540d982270649 0xafe45587548577)))) (q (q (q (w 0x1a0c3a78265120d 0x12241c081b10096 0x1ff43a487f107c2 0xafc22788ab0d36) (w 0x2bc157845b067a 0x641a985cf000e 0x19a430083f10836 0x199430b86630f82)) (q (w 0x145c429866b0b56 0x32c236846b0552 0x2be19d84690006 0x1c9215fc8ab0ea1) (w 0x10fc0e087e5088e 0x6415f80af07fe 0x11a400385170552 0x199430b866b0b56))) (q (q (w 0xc06586690c02 0x1f0420d846b08da 0x661f888530cc6 0x2fc2e880930159) (w 0x18dc025868f07ae 0x122401e813107da 0xeb43c0842702c6 0x9415783a5067a)) (q (w 0x16ac2e784690a2e 0x11b4065866b0ad2 0x214c33187c10836 0x1cac0d987af07e2) (w 0x111c2dd82ba815b 0x1d6405683ff0382 0x1ebc39586b1114a 0x145c236846b0032))))) (q (q (q (q (w 0x19ac2d5800707e2 0x198c3e086650c2e 0x32c42986690c02 0xdc11040198006) (w 0x106a057c1db015b 0x16542a681db015a 0x70626d81d2815b 0xd82055c6ef0155)) (q (w 0x2bc0f985e703ba 0x1eb41a1859d0bd2 0x2aa154c38b0722 0xfc442986630f82) (w 0x173c00385170552 0x199430b866b0b56 0x14f2055c02510a6 0x129c271850f115e))) (q (q (w 0x106a157c1dd0556 0x1438c83f10156 0x2ae42986630f82 0x774376833d06c1) (w 0x304379841b0b22 0x18cc05685f50012 0x145c055846f0c62 0x1438c800707e2)) (q (w 0x1f0433585ab0b9e 0x8e401288530cc6 0xc42986630c8e 0x1c6400280890032) (w 0xc0444a40ab809a 0x77415082a30a1e 0x18cc30385450f42 0x19ac2e783c508de)))) (q (q (q (w 0x10b442986630c8e 0x199430b83ff0836 0x198c3e080190a2e 0x22405583f110a6) (w 0x2ae0268719000a 0x1e8412a813509fd 0x9fc0eb84eb0b62 0xe842c9855f0442)) (q (w 0xdb42ab854f0a96 0x10cc154835906d6 0x18c4328846f0722 0x1f0400383f1015a) (w 0x6ec3ad8720826b 0x9409a80d30377 0x2c1548912826b 0x7741ae86ef0de6))) (q (q (w 0x1f0400383f1026a 0x1f041f8841b004a 0x2e3e083f10f12 0x85a09ac2150619) (w 0x8541854217842a 0x95610a88408473 0xbba15fc2151065 0x85441442d3842a)) (q (w 0xc2e10a882685df 0x21e2186c2151105 0x8540894343842a 0xdae10a88a08227) (w 0x21ca178c21505e1 0x854008436d842a 0xe3610a887a8023 0x5a00ac2150029)))))) (q (q (q (q (q (w 0x85432d4017842a 0x89e10a82268723 0x238a14dc2150535 0x85439743c7842a) (w 0x85610a87668793 0x15bc129821904d1 0x2bc39e827f0b2e 0x8fc14e888d085e)) (q (w 0x173c1f880ad0be2 0x198c3e0866b0b56 0x111c0dd40af804a 0xb0c21680070dda) (w 0x6400583ff087e 0x16ac33386590006 0x1c64331866b0b9e 0x214c3328617032e))) (q (q (w 0x2ac28b83f10112 0x6ee0f580050a56 0xdbc14187e50e41 0x10fc0dd83c50786) (w 0x64055800b07fe 0x180433386590006 0x19ac2e785ab0cd2 0x65c38c80050cc6)) (q (w 0x22442986650c2e 0x145c1f881eb0a56 0x176c11e83088377 0xe9c31c827f0036) (w 0xa8c1508573075e 0xf1422186ed08de 0x77415786f30ac2 0x10b416181550376)))) (q (q (q (w 0xfc400583ff087e 0x173c23480070a2e 0x199430b866b0b56 0x196433186470f82) (w 0x2ac00c88530cce 0x1429580890006 0x2e0f581970e32 0x157a0aac27f0abd)) (q (w 0x159407341bb9162 0x6ec39842198de6 0x7cc2ab81d70182 0x106a0ddc5db004a) (w 0x7ce21786f70e7a 0x8f60f582730111 0x94211fc3c50dd9 0xaa2129c7c1000e))) (q (q (w 0xfc4000841b06b2 0x1c00287190a2e 0x19ac2d585cf03d6 0x198c3e086650c2e) (w 0x88c10e426990a6 0x75c2da82cf0a66 0x9fc20d80990442 0xe4c2c984330abe)) (q (w 0x155c2a585550742 0x19e438c851704d2 0x16ac33187c10cca 0x1c00288530cd6) (w 0x34c3c483f103d6 0x198c3e0871907e2 0x941fe823d10a6 0x14cc29f84d68133))))) (q (q (q (q (w 0x193c1848207054e 0x157c1d082b50bb6 0x1cc40eb86ed0866 0x9a42b980c10de6) (w 0xfc404c841b078a 0x1c00287190a2e 0x19ac2e781eb032e 0x198c3e086650cf2)) (q (w 0x941fe823d10a6 0x14cc15c82ba8133 0x132c35487230ea2 0x65c28b8099098a) (w 0x19e406581eb000a 0x1e941fe88530cca 0x7cc0dd40998016 0x18e42ca83350bea))) (q (q (w 0x1f0423786310c66 0xe241c5833d004a 0x1c6428b83f10132 0x198c0f58007000a) (w 0x214c33585ab0b9e 0x91c1854025847a 0x2660d982bb0652 0xc920ddc53d0d4e)) (q (w 0x20bc29941f385ca 0x19e426284cb0e46 0xbf40dd42078cca 0x1c05781bb8e62) (w 0x11b433585cf08d2 0x64103874f08d6 0x145c06583fd0e32 0x198c3e080250836)))) (q (q (q (w 0x141f8823d10a6 0x62057c1eb032e 0x8f438c80250a7e 0x960f58197000a) (w 0x1401280af0e4d 0x11143d2402583d6 0x1c6421680070dda 0x185c01283ff0016)) (q (w 0x145c1f888530cca 0x198c3e087190f12 0x6ea057c3f110a6 0x14940aa41bb8196) (w 0x8c1ef837482ab 0x6ec44b40238036 0x8c073853f0e4e 0x75c2f981550b6a))) (q (q (w 0xad4309821903b6 0x96c33985ad0aee 0x6420d8449088a 0x1c00280af08da) (w 0x16ac2e78469032e 0x180433187c10cd6 0x941ff842d0cd2 0x8f442986650c2e)) (q (w 0x7ac38c851707e2 0x112427086c88047 0x1c8c3d78751015f 0x941ff80230d52) (w 0xfc442986650c2e 0x7ac00281970a2e 0x216c0be40238016 0x26429e40258a7a)))))))) (q (q (q (q (q (q (q (w 0x6ee0d98155844e 0x65c389872d0d32 0x7ac38c8469000a 0x11a415742198196) (w 0xd5c154846e843b 0x2b4318821d078a 0x15cc22483ff0e32 0x65c00385ab0aca)) (q (w 0x191c2b081eb000a 0x77437986630f82 0x86433585cf0046 0xfc442986650c2e) (w 0x18434440ad8a2e 0xe941d6817102ea 0x7b415186ef0836 0x15a42c5871907e2))) (q (q (w 0x1c2d585650ae6 0x15840f58005032e 0x1bcc33187c10c8e 0x214c33585cf03ba) (w 0x15cc22483ff015a 0x77437985610aca 0x1428b83f10432 0x8c0f58197000e)) (q (w 0x185c33585ab0b9e 0x198c32387c10cca 0x2bc103406190a6 0x18435487230ea2) (w 0x140cb851710a6 0x1e02030c0cb03d6 0x12c09884270dde 0x15842a585930442)))) (q (q (q (w 0x1f0432386f30aca 0x19ac33185cf0b56 0x643eb81dd10a6 0x8c03080890d62) (w 0x1438c83f10196 0x2c0f58197000e 0x2e00588988033 0x21d421f83410d31)) (q (w 0x214c33286170806 0x140cb851707e2 0x8e00c800b03d6 0x1c6421882530cc5) (w 0xfc428b8403088a 0x6442986650c2e 0x1b241e386da80c3 0x2c38c846900c2))) (q (q (w 0x214c332861710ea 0x5cc39840618032 0x17ca056c2810ad6 0xfc4000829d05a2) (w 0x19ac2d580070e32 0x642986630f82 0x436480f50375 0x184236841b015a)) (q (w 0x173c334800b08d2 0x101433187c10cd6 0x111443a87190862 0x214c33286170806) (w 0x641f885170046 0x2e29f86ac8003 0x60f581970002 0x1c6400383f104a1))))) (q (q (q (q (w 0x1c8c42986630f82 0x7b2030c1eb000a 0x1c6c19f8061015a 0x1c8c4058485084e) (w 0x10fc22280010d2e 0x1f0420184050862 0x198c33485cf0c2e 0x8c429866b0cca)) (q (w 0x1c002851707e2 0x7ac38c8469032e 0xc04440018032 0x65c00287190002) (w 0x1504000c01903d6 0x60f580010156 0x18da001c4470dd9 0x8540088005802e))) (q (q (w 0x76200cc3e707c2 0x13434a4023884e 0xc4c0f9404d8002 0x1b843688061833a) (w 0x1dca055c7590113 0x1c5434d80df0c92 0x9e444640ad8a2e 0x38c1e386cc815f)) (q (w 0x1d920b9c7270dba 0xb8c09a4175815e 0x6ee194832b032f 0x9c418581350649) (w 0x1b320ddc1bb04d6 0x1ab448480d905ca 0x3642dd41d98196 0x7620f6c6b11212)))) (q (q (q (w 0x32c0f6804d0a7e 0x199442941d9809a 0x7640f6c4030c2e 0x1ac20ecc51707e2) (w 0x9c409a41f38016 0x227a103c3250656 0x76410cc1f301be 0x19943b9889e843b)) (q (w 0x76410e84030c2e 0x8a20ecc51707e2 0x32c330421d8002 0x1f0416a83fe8443) (w 0x1994331877d0c2e 0x69c0b988530416 0xfc439380e30d9a 0x32c00384690a2e))) (q (q (w 0x5ce0ec821d0442 0x1b42111c53f0e55 0x11a429f86e1078e 0x1f0415683fe8453) (w 0x1e0433286630c2e 0x11ac29f820b0a42 0x1c28b83f10452 0x5cc0d9822301c6)) (q (w 0x76410e80cb0442 0x7662e787cc82e7 0x5cc28b83f103d9 0xf2419041739132) (w 0x112c071822a843b 0x8dc42142238a56 0x32c11187ef0453 0x5cc28b83f103da)))))) (q (q (q (q (q (w 0xf241944223809a 0xbac16d823d826a 0x9a64058253840e 0x1ada139c1b304a5) (w 0x26437d80e3046e 0x185c29e84030196 0x214c0a48665026a 0xa0e000851707e2)) (q (w 0x5241e481350645 0xa0a154c2e705ae 0x88c0b9846904e6 0xa0e16b83c88447) (w 0x206435e80d903d9 0x145c1f8869b015a 0x1bfa056c1730446 0xab606580010cc2))) (q (q (w 0x148433189190e9d 0x19bc0d484850fe2 0xab438a80e30d7a 0x7b4234851707e2) (w 0x5cc056851707e2 0xfc40ba40ad8446 0xce045803282e7 0x21ac2ab80370835)) (q (w 0x106a01bc3f1019e 0xc0c42f8731124e 0x120bac6ed0726 0x2b2002c011002a) (w 0x12840f241ed914e 0xa7c15083010447 0x1bb401b8392855b 0xbfc2948512806f)))) (q (q (q (w 0x304398841b055a 0x2422004c0e70012 0x11ac0ba40c185e6 0x68410540e788da) (w 0x920bac6b30d82 0x23f2012c217062a 0x233c01242ad862e 0x960d082ad05e2)) (q (w 0x32c2a286610e19 0x214c33286170806 0x2b4000851707e2 0x1ab406f8726855f) (w 0x185c2018545056b 0x2b415788530cca 0x2b215dc3f10a2e 0x6a401142c39202))) (q (q (w 0x138c29e40238e06 0x2b4157820e859f 0xb460d48354855f 0x1dd216ac5450e19) (w 0x85c18b832d1096 0x1b7417082f509b2 0x117c29c84870a6a 0x194c16885450d9a)) (q (w 0xb0c157827901c6 0x19ac2e781ed08d2 0x214c33286170806 0xaec1f88517015a) (w 0x7b615f8538815b 0x1bfa011c0230d6d 0x3d43f2875b1212 0x1cb2157c7e50d7a))))) (q (q (q (q (w 0x106a030c6d500c2 0xb0e1f882bb8c4e 0x10b4170c6ed078a 0xb8e0568445000e) (w 0x3742c087c1006d 0x214c3a9866b0cc6 0x1c056842d0a2e 0x6bc0dd403788da)) (q (w 0x1a6401b872d05e7 0xd42ab42f5809a 0x46c08f875f01ba 0x153c06e81e685ff) (w 0x5c439882a30072 0x160430b87c105fe 0x19ac33286630b9e 0xbfe28b82c310a6))) (q (q (w 0xe4c30482f50016 0x10b4222800708da 0xbfc348400b815a 0x18241c9800b0d76) (w 0x10b422282e308da 0x175a005c007015a 0x72c44340898112 0x20ac2e2825d063e)) (q (w 0x1a3c01a805b0606 0x6bc0d6811f0eb2 0x173c2f282c30302 0x198c3e0866b0b02) (w 0xa6c40b403590a6 0xd43da86410b76 0x32c06e80cf0112 0x19941d48617080a)))) (q (q (q (w 0xb0c1e288530b66 0x2c3a186b10da2 0x10b421f851707e2 0x2e0268007015a) (w 0x22b41e281830dd9 0x111c35880d90586 0x10b428b800b0892 0x1cb2005c007015a)) (q (w 0x10fc40040359202 0x1e7c363404d815a 0x1f0420280dd019e 0x198c1d486390c2e) (w 0x214c2d9846f0cca 0xfc411282c3078a 0x14ac056842d0a2e 0x33e22382e08113))) (q (q (w 0x2b4216804d0112 0xda026c00b000e 0x1a64494872d088e 0x2b421f800b0fca) (w 0x10144758744806f 0xea442986650c2e 0x145c1f882250b66 0x10fc3f2852b085a)) (q (w 0x1a6a044c46d015a 0x18241c982ff1036 0x11b401b8089088e 0x10fc00587e5009a) (w 0x2e00380ad085a 0x1aec3a1854100c1 0x71c01a40379252 0x2b421f80370892))))))) (q (q (q (q (w 0x13615780aa806f 0x186388820b0f01 0x18401180c102e9 0x32c004801b06ea) (w 0x185c3e08601080a 0x199433186690b9e 0x168402688530cd6 0x18c431986110aea)) (q (w 0x11bc22283a70752 0x428b83f10dda 0x2b4216843f08d2 0xb4401b8117000e) (w 0x55437f40098016 0x52c172829a8037 0x8e21f889701ea 0xfc400483c50575))) (q (q (w 0xde2a286dc8013 0x22026c8e50dfd 0x1c056842d019e 0x6a42a0801a8013) (w 0x11a400086b701ea 0x150435e401b8892 0x11240d981a900c3 0x2242a080228113)) (q (w 0x182011c0ad0016 0x6c04480230376 0x6e00580ad0892 0x54011c2430659) (w 0x51c0f483b503f6 0x56431f848100c3 0x3e409281270522 0x198437e408981d2)))) (q (q (q (w 0x19c03040ab8002 0x22431f8145090e 0x2ac07480f90522 0x53429a82df05e2) (w 0x1bf43a189290a72 0x2b421f84690002 0x6c004816d0016 0x416a804c80c3)) (q (w 0x1b32026c0ad087e 0x7ea044c6bd0a8a 0xed4011c7fd0046 0x18d4240814703d2) (w 0xa44092812702b2 0xbc433080e901f2 0x1d6429c853505be 0x97434540ab8366))) (q (q (w 0x1fe4163831f0a8a 0x101414e85f303c2 0x106c01c827f01c2 0x217c329873101ce) (w 0x17942e786170f82 0x214c33586650cc6 0x22422380ab0606 0x6040d981a90362)) (w 0x10fc234851707e2 0x11b40b680ad085a 0x44c007009a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(1,2150170654705387390012889210535965),(2,1135026966690889852),(3,67),(4,3671415751790830979205781847965726),(5,3671492508606812323850774664355892),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,1135026966892191868),(13,3671425659844690913315930111647796),(17,36225702413883691660645627133227499584),(18,9335052399930783244438),(22,972894627433619589),(23,66800826099900788803485832),(24,118761551700173),(25,59243416400319521383055493),(26,12885893174),(27,86869539299358),(30,972865490711117959),(34,972869339471618183),(38,3671532123595317232064902197862485),(41,1261054627659587589),(48,3671415751790830979205781847982132),(57,138554371571901),(68,2018436607735319216470351671972213591405682719),(72,14966907014),(76,8818412966427000774804),(81,71939277553794800009076881),(86,36573917221512753183383637),(87,13909236889828251312135),(96,1139510222869733524),(97,15975249690491451768851),(104,15237379929192672763923),(115,3813849396697916509386137252962443995298127876),(123,1139529467276009625),(135,10604445847),(137,106114684649631),(140,287229897544375165541547147272),(150,188570405363762),(154,12953575596),(155,3166850113202627131669033295454382120826470417),(156,2474681780119004701627357191184404),(157,10404369016175280226331),(161,999920078253432979),(163,14765744282),(164,16980123821),(169,106113610014781),(172,837758051981418645),(175,15973466271),(177,7969898762884168753285),(180,120960776265888),(185,1012748896604056054748563283989),(187,708130115659372115452030607389),(202,1540278906820042759),(203,106115691421877),(219,11400610305692517679124),(220,1139529466739392672),(221,106115020169376),(222,990910679170424985),(224,9335119953376042066052),(225,11363433064927097757716),(226,1315075283132653572),(236,238048428613685),(242,10847144907794660253702),(243,56831393532351879894265275609677766676),(246,139102986289309),(249,138548666638360),(258,307041168638452088749129302044),(259,106115489931424),(260,56831393532353391051539793896146149396),(261,905316444572688532),(262,941364485729796240),(263,98964167204916),(265,1135011022027219100),(266,119860794826887),(267,12483674284),(268,9297969744653545283605),(269,56826646990458952148982588201672810502),(270,7121298999747663962272),(272,12148088853),(273,88859700516782703827542022),(275,869299743590973588),(276,9334921794986866581525),(277,869278299288141848),(280,117111478493331),(281,16913375373),(283,16980123805),(284,106115691282591),(286,869296994207998112),(287,32040039506527430614990878),(296,6936846556452508807247201831501854),(297,139101174309024),(298,106114684543133),(299,119860593524822),(300,1567320846287626268),(301,119688268305299409180672066),(308,76471679344578599114506292),(311,869296994543140880),(313,139101174309017),(315,7822122094977765023765),(321,106115020234921),(323,1387141674136010772),(324,1139531664151330880),(327,689132664657707060),(334,2150158273491421285300415744196626),(340,139101174407337),(341,108202919607636518030991401),(342,999895335282401430),(346,810731503327289365),(347,103366643671197),(351,139100905914525),(353,544992735355641926),(359,14899724399),(361,103915996954781),(363,106115422920873),(369,309521583738566581477628878878),(375,138554036027588),(376,139100905971886),(377,106115020169373),(383,4561042781604906511909117250059467474549858329),(389,106115557138606),(390,106115557081245),(391,139102718173380),(406,14027448510),(411,108311694327940),(412,13826064583),(417,139101174407328),(418,118761551667401),(431,12027664488512367419431),(432,12027736546106405347334),(434,16980476117),(435,8818588621107931717828),(437,139101174472878),(438,869299193835159697),(450,544999333566275651),(454,106115489857681),(455,99517144965267),(456,14966947975),(457,15053020595190753755202),(459,112709740839044),(461,113809252466820),(463,120406322233476),(469,8121049153),(472,905316444572688534),(476,51177630760659505729110241412768743430),(484,106115355779241),(485,129661352860747545828704270),(506,262468981064678267941168398340),(507,3481959),(508,1540287703248609299),(512,1531274456545656852),(516,106114684543129),(519,170437120548914),(522,972894631259308180),(536,12544308439912179998740),(538,972865490711134341),(539,11363577191111095369757),(540,138551350984817),(541,16913006712),(571,972891332455694495),(577,15089733919010300411908),(582,2398324456702026702877),(607,139102986444957),(614,13208422760010325221414),(615,16040706222),(616,16980082797),(618,20771479616327491572077834781940203566),(631,11363739315200122454036),(632,940872213290279999756806357052),(643,15972687935),(678,1769950938648330244),(679,1787965337157812228),(680,129757942939685),(681,15384967400829514850324),(682,1823994134176776196),(683,1842008532686258180),(684,3514711),(685,3514653),(686,3547445),(687,15237560107816880586802),(691,3481873),(692,3547409),(693,15827675737901775355923),(694,15643208297164679839763),(696,1769972931565568044),(703,3514649),(704,3547417),(705,3350811),(706,1319612968828518444),(707,3416349),(708,689132664120836148),(709,3547421),(710,3547423),(712,1860050424959746098),(724,3481897),(725,3547433),(727,14499618272979467206722),(728,1783483730447679532),(729,307041169708493860410606764060),(730,1819512527466643500),(731,36573843348960916988665885),(734,905298849701363728),(736,2531609),(739,3383607),(743,3547447),(746,11363487112520941248532),(750,981901280825409620),(754,3547457),(757,20605184100368234455149270467235512324),(759,7416248718502241697832),(761,2150187984958800258232302042628102),(763,3318087),(767,3481929),(768,3514697),(770,139102516584605),(773,4464580473187864035348),(775,1837536825943212090),(779,3416405),(780,3514709),(782,2810153),(785,257522661221316976362241056806),(788,8117288029950065180688),(790,1139514613868970012),(794,864771401797632064),(795,1134987379439861884),(797,80273342496880),(798,972894630990749843),(800,138551350993009),(801,419247152002633912475140212974033521770502),(802,119860593524856),(803,3383655),(806,2941239),(809,1396151622304153631),(810,16980082845),(812,3481969),(814,990910679237533849),(815,626468990781787158372740792340),(816,12148088980),(822,1261054628464951321),(824,900818887359651892),(825,122407650373614628820762655),(826,4279923881266553200660),(828,3416445),(829,35061247115800046077206548),(831,106114684674208),(841,1860038328989442086),(846,117110136447123),(847,120960574455877),(853,990909029164687493),(858,31133049957880830007345160),(863,12617949353),(869,1261030437329993735),(881,990910678767501457),(882,3468379745756368805908),(883,108202919607636519910301769),(884,954862087519248519),(885,999920078052122781),(886,32040039506528530462162974),(887,1540287703248683081),(888,31058303747765227422242107913627348262702691696644),(889,170427993604115),(890,14462706763836066160646),(908,544992735825420373),(920,170428463505427),(942,170432154550327),(945,12618969110135272095799),(946,15089819494550180372486),(948,8121032777),(952,80273342496888),(953,206716307046453),(954,119860593524848),(980,18777597050402363529304283675741339692),(988,8121032758),(989,188022797295701),(990,11363577188362450542617),(991,11363577185613537116185),(992,3383639),(993,2810185),(994,2287643992258695602196),(995,3136225745947647541273),(996,959372833770864776),(997,1261037034802487321),(998,170428463505461),(999,12544308438262644121620),(1000,188022327517254),(1001,972894630990749829),(1002,93091568025196665124397081),(1004,972864940955320456),(1005,119307280253000),(1006,119305065267224),(1007,120960574726297),(1008,35062649212482430412857364),(1009,88518739623966),(1010,139102986444981),(1011,126035018222850514941829173),(1012,120411020066971),(1013,76472675585865363881640008),(1014,2941271),(1015,1139516820744904852),(1017,65289669037080275546341511),(1018,252559716987521837668862312452),(1019,9298226493818341236872),(1020,262470492037476332793191841836),(1021,16980344893),(1022,981897982156210240),(1023,106113543618702),(1025,11363716799950899027988),(1026,120960239009951),(1027,3416373),(1028,120960172236960),(1030,88520954396736),(1031,109958679814215),(1032,1396146124410396679),(1033,62871559003799854209179781),(1034,16980287676),(1036,16980025501),(1039,118761551634580),(1040,2531625),(1041,127557644656804),(1042,32038895686789422668677150),(1045,252563344724350999821138575364),(1046,139103791849668),(1050,2810167),(1051,3210116313278843133972),(1052,262470492037476336092465086468),(1054,869299193499615293),(1055,188569935560742),(1057,810733700538114069),(1058,15975348768584749072392),(1059,35061985084649331677667348),(1060,999920078253449373),(1061,120960977199261),(1062,16980345005),(1063,2695449),(1064,841853936252770940528691421266),(1065,206716307046485),(1066,2810165),(1067,257506036793998641153001553928),(1068,3210102802481504731174),(1069,1958031),(1070,35062243352584859074895892),(1071,1396151622304055327),(1072,153940822065177),(1073,127557644353669),(1074,180871810457608),(1075,14765695177),(1076,4280068014048962846740),(1078,990910679036272800),(1079,12147957893),(1080,15237506058024617959494),(1082,102763306898245296610058260),(1083,12544348967910376710169),(1086,99136086640974748803276808),(1087,841875394796600938701922123796),(1088,869298644079460476),(1090,65977744941097),(1092,1139529466739499168),(1093,106115624206489),(1095,99136086640974748669059080),(1096,3468379745758382317621),(1097,257522661221316978011508498470),(1101,10604437637),(1102,139102718173332),(1105,12544348966810663952413),(1107,16912425025),(1108,109959283810345),(1110,4464634540571238801428),(1114,8117436682827998396440),(1115,19948899517284195091136516),(1118,3468379745756368838681),(1120,869294244891959444),(1121,262470492037476332790507159556),(1122,972894630655205523),(1123,53198639737299335484866695),(1124,8560081976655523119113),(1126,999917878425231520),(1128,99135754595085519656919108),(1129,756671264898752552),(1130,124833028351989302738477094),(1131,130881457479341632779640870),(1132,11474370266987869519910),(1133,1540287703718486089),(1134,13909340484717529980966),(1135,139102516682909),(1136,12654934865557425012774),(1139,120960574890132),(1140,122058542817455),(1141,99513923018780),(1142,999920078052516041),(1144,999920078052401305),(1145,207261633232934),(1146,3210116313278843166745),(1147,12751593567),(1148,972865490711109768),(1149,12581201908815595192340),(1152,8120705078),(1153,1396172513494884393),(1154,1261024939771830280),(1155,89464348038150891925479432),(1157,89464347790445215167488017),(1158,8191345277204033634449),(1159,130875555016623556152172569),(1160,999916229224562845),(1162,1697904892972613687),(1163,15973605566),(1165,3991977687542609296293890848450006720660520964),(1167,8191345279405808418961),(1168,93091568137790504300855325),(1169,17613609726801645310645872814238875652)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598907,get4 s2598907 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598907 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199430b82210809 0xfc42d983a910a6 0x8a055c0070a2e 0x51431a814703d2) (w 0x3a407c82910252 0xed416f82f10cc2 0x14d429c8487090a 0x18a2011c1bb0eb2)) (q (w 0xb1c18f854504ba 0xa742f981e10ff2 0xe413f80e1080a 0x194c07387310836) (w 0x173c30b87c110be 0x19ac33286630bca 0x8c181818710a6 0x224055814d088e))) (q (q (w 0x11b400d8061009a 0x2c08b800902da 0x11a428b83f1000e 0x26056842d087e) (w 0x96c1c982ff0dd9 0xf14056842d088a 0x10fc25f400b8586 0x6c42181e68037)) (q (w 0x1cac39385450e2a 0x160430b87c10016 0x214c33586650cc6 0x1c5c05685170d2e) (w 0xba411e400b8012 0x1c5200dc20705b2 0x437d801b0a82 0x2c22486b90352)))) (q (q (q (w 0x2d2011c009015a 0x5ac0bc82bf04da 0x1c52026c08b02ce 0x437d820f04d2) (w 0x2400580230e56 0x15aa004c0090e26 0x9c2a787310276 0x9e40b9828d080a)) (q (w 0x19a428b83f1015e 0x185c335855d0b9e 0x1012005c5830cca 0x11bc1d486390eca) (w 0x18aa011c42d0dda 0x8c12c862f0016 0xfc4057842d0a2e 0x6a005c6650c2e))) (q (q (w 0x1f040f34023835e 0x198c1c285810c2e 0x37c3b9866b0cca 0x18634c80090a2e) (w 0x1cb2044c1831159 0x6a437e86bb0036 0x240403080010d76 0x2ae213891e8117)) (q (w 0x1014145833f0905 0x145c1f881950436 0x2d6003846d0726 0x33e03081b30e59) (w 0x20e201bc1a1006d 0x9c01b846d016a 0x157430b87c1050e 0x214c33586650cc6))))) (q (q (q (q (w 0xfc406782c50b6e 0x38c0308007085a 0x2b404584470012 0x1cb41298742806f) (w 0x22c22480010dfa 0x1df2067c037015a 0x2d42a28485084e 0x157430b87c104a2)) (q (w 0x214c33586650cc6 0x111c01b80cf058a 0xfc403080070116 0x2b4216843f08d2) (w 0x5cc14540378012 0x10b423683930a62 0x19ac2ae800704f2 0xb8c22285170a42))) (q (q (w 0x1860048037015a 0x183c2cf82230abd 0x39406a81730a9a 0xc1c18283a9080a) (w 0x1f342d982a10836 0x4030800b08da 0xfc405780ad085a 0x19ac2e7800704f2)) (q (w 0x198c3e086650c2e 0x2428b80370a42 0xb242b588b68017 0xa2c2028027029e) (w 0x185c00580e309de 0x19ac33286690aba 0x14840578279000e 0x145c1f88009006e)))) (q (q (q (w 0x872004c0ad0002 0x294024400b827e 0x2438c403783d2 0x18621387d88013) (w 0x2a012c4790049 0xab40f6400b861a 0x2b623c808b88be 0x792057c0d910e9)) (q (w 0xf2410140b58476 0x33e0e582d70982 0x356033810d0255 0x7ea06ec32f1071) (w 0x182072c2f10486 0x87c0e2406180fa 0x2429f87a681cf 0x4a61d58008824f))) (q (q (w 0x1ebc09482a90ea1 0x1c8c000870b024e 0x164433140018012 0x439d82790a42) (w 0x600483f10a2e 0x2636780d90d5d 0x392093c3a90b65 0x216c0bd40e58522)) (q (w 0x42c08687708253 0x43622886448217 0x4ee1f283eb0c89 0x211a09fc2b7042d) (w 0x238420d414587e2 0x240c8885c8297 0x19120a7c6af0d9e 0x15640f3415588f6)))))) (q (q (q (q (q (w 0x17242e686170afe 0x4ac038877082cf 0x33c3bf40d581aa 0x23a2095c04b00b6) (w 0x7a41c881fb01ca 0x14e429a82f109b2 0xf440be41738396 0x29401b80e50672)) (q (w 0x19c14982f103d2 0x68406a80f90ee2 0x42c0e5838f00c2 0x90417886be806f) (w 0x1304030c2010406 0x5fa052c1cb00fa 0x2943bf40d5849a 0x1860e5806082eb))) (q (q (w 0x5e606c81910289 0x5a0bec4d309a9 0x19120bfc45108ba 0x171c3ae41959096) (w 0x17fc1b941c78af2 0x80622f86ea83cb 0x10ea107c0010e81 0x86e29580010632)) (q (w 0x24346812b0231 0x6cc0da84490d5e 0xbcc0dd86cf0302 0xfc428d821b0eae) (w 0x39429e41198002 0xfdc373829309c6 0xe4431081d50a02 0xd5c37786230fc2)))) (q (q (q (w 0x5cc3d1843f08b6 0x1dc436f80670606 0x198406580f9006e 0x41f881cb071e) (w 0xde00087b702ea 0x3963bf83570f45 0xc0c29e80d50dbd 0x314063831f05fa)) (q (w 0x16f403a85ef04ce 0x1afc03082b905e2 0x72c14b80e50982 0x46c234857f0bc6) (w 0x240c888bd106e 0x1b3c0f580370d5e 0x43db87b31032 0xdc1548756806f))) (q (q (w 0x410781190f6e 0x18622e810c806f 0x31623884750c89 0x2172063c47d02a9) (w 0x439440d5831e 0x59c3e64037806e 0x7341a6849c81cb 0x18640f3410d8982)) (q (w 0x16fc2e187c10afe 0x2242095c7bd0233 0x8ec41241cd8606 0x86e000843a83cf) (w 0xf2429e82b30251 0x81c204831308f2 0x1f843d1421d8366 0x1b3c110c0e30892))))) (q (q (q (q (w 0x1abc28f81b30036 0x401b87b70436 0x1ba410e81148447 0xec410588f90036) (w 0xa141fd87dd0366 0x88c357877f00fa 0x6e10d8001006e 0x217208ac1890d19)) (q (w 0x4a210ec4490306 0xecc19686450fd2 0x14f40d284850912 0x652094c31308f2) (w 0x694404848707ce 0x2c0bd422388f2 0x88c03084ed07aa 0xc4c23c853d034a))) (q (q (w 0x15743de87408017 0x1b3c45182cd0c36 0xfec09484290016 0x86c3db803707e2) (w 0x2e000801b022e 0x217430d817103b1 0x147c1f8840310d2 0x11c4322406181be)) (q (w 0x8c10e86ce83b3 0x1edc06f851f07e2 0x86c000800b0dbe 0x46a005c0370036) (w 0x20d4329401b8316 0x147c095421b8fa2 0xc0c3e3412b81be 0xb2c0f342238316)))) (q (q (q (w 0x69c186832a83cf 0x8ec10f8824844b 0x9c2f5423d8542 0xa3420284030836) (w 0x201c30b8559086e 0xfc414f85c90b9a 0x1eea120c2790a3e 0x116c322412d825a)) (q (w 0xf3c322424d889e 0x22242428489089e 0x1d5a128c77f0fba 0x113c322425984e6) (w 0x1f74444848508ee 0xd7442c425b8efe 0x1f74444425d83c6 0x11dc0aa42698efe))) (q (q (w 0xc5c026820c82ab 0xd5c10d86df0216 0x7b429a87a309b2 0x121421384870246) (w 0x9e40d4846908be 0xd5c10d41238e82 0x48c05687a30dbe 0x12143a087dd04f2)) (q (w 0x38c367845f0352 0x1abc00580370196 0x832056c4690002 0x13421384d9062e) (w 0x804243853503da 0x136038845f01e6 0x10c420183c50005 0x170c3e086190836))))))) (q (q (q (q (q (q (w 0xe36784370b7e 0xfc40b6810b009a 0x9e4234876f0a3e 0xc0c12040f38e82) (w 0x684079412388d6 0x14ac3a081230dbe 0x117c0f640f38ede 0x1b7c0d082ad0006)) (q (w 0x3cc10782790246 0xdc28f83f1015a 0x2c357876f0a56 0x96a001c4690002) (w 0x1b3a056c6af0342 0x68423c810b009a 0xc0c2ae86df086e 0x9e43dd812d0c4a))) (q (q (w 0x11e404586ce809b 0x157436f84370342 0x1eec09686250606 0x9a40aa408b84f2) (w 0x6843bf87dd015a 0x6dc21b40ad8d5e 0x10fc22f86cf01c6 0x13404540f38a3e)) (q (w 0x1abc01b8003041e 0x5da001c0010016 0xc12c404d82a2 0xe00086af0016) (w 0xc5c29e84ed0329 0x14d429c84d9057e 0x14d426c80c68117 0x11b4093408b8116)))) (q (q (q (w 0x136429a40c788d6 0x10ac1e2812682ab 0x19140a2883710ba 0x1a341f383e10326) (w 0x80448684870852 0x14ac1f883fb08d2 0x6740a681170ede 0x18942ae87bc824f)) (q (w 0x1b943dd812d0636 0x19b20bbc27901be 0x9e40c884370b82 0xfc40798126832b) (w 0x1b7c13c80df0a3e 0x65436781770446 0x4005820f01e7 0x1ef2093c0370006))) (q (q (w 0xea411f41778592 0x63c0a2883710ba 0x191421584bf0d9e 0x10a434683e707c2) (w 0xfec242890d090e 0x45c3b7851f07e2 0x6940b6846901be 0x9d417e883c832b)) (q (w 0x157434687cd0f7a 0x1b3c30d818f0b9e 0x10fc22f885d0806 0x147c1f881a5032a) (w 0x4540a2419581be 0x5340d780c7121a 0x11a408b876f07f6 0x5dc2da40c7887e))))) (q (q (q (q (w 0x19cc1828307100e 0x1f2c22387c70af6 0x18406386cf0306 0x14ac28f81950dbe) (w 0x812063c0df0ede 0x8ec0a882a7043e 0x157415087bd0f7e 0x21a409686250b9e)) (q (w 0x9e406386e50f76 0x2c295851f0e82 0x1d5c01b800301be 0x1892001c001024e) (w 0x21a420c843f121e 0x2e06f851f07e2 0xde030843f0a71 0x4d2030c83f0831))) (q (q (w 0x147c07241158292 0x141403040e581be 0x4b61f881dd10d2 0xa820a4c1c30c85) (w 0x147c0a6c27902ce 0x147c3f3415181be 0x65600087a282ef 0x67624a81c10931)) (q (w 0x1c0a0dbc4bd0f65 0x12ec3d041c19152 0x1c22100c7090387 0x65435381c304e6) (w 0x6cc1a141958f46 0x1c3413986ac840b 0x14f40d98250841b 0x83e357806108d2)))) (q (q (q (w 0xfc40ee8279022a 0x1d043d580030e1e 0x86c10287288437 0x6cc10342058d5e) (w 0x814442870f0d5e 0x12b41064205832a 0x814103c001096a 0x9e41074205832a)) (q (w 0x4d43a083f103ba 0xbac0ca80030e1e 0x81417387290f56 0x2214139870e840b) (w 0x8163578195040a 0x21e0ab8087026d 0x4de0ca82070409 0x6cc102c1150649))) (q (q (w 0x83625787b2840f 0x1aba107c70f0006 0x20841454207840e 0x77413c805d03ea) (w 0xca43a0824f04de 0x147c07184b7022a 0x1b3c10787290366 0xae416d82ed05ce)) (q (w 0x1eac09b8195040e 0x12cc00042078d5e 0x4de0ca8137040e 0x5463a081dd02a1) (w 0x1dbc3d581370e52 0x81e11b8008832b 0x141428088d90541 0x45c40c8008841f)))))) (q (q (q (q (q (w 0x1d043f2843f025a 0x186c46b8614825b 0x46a10dc20f0806 0x1b7c2e681830afe) (w 0x14f417e83130546 0x2064367821b09c6 0xfc40968469040e 0x1f9421f8885022e)) (q (w 0x4dc0ca874103ba 0x65635f8728825b 0x2e3d580c70015 0x4b43878741032a) (w 0x542063c7a3026e 0x4dc3d1876f0f56 0x4b606382e70e52 0x1ca409b800b0e81))) (q (q (w 0x31c096870f05ce 0x425a81c28017 0x1efc07387bc818f 0x4b60bb872281cf) (w 0x4ac3df823d0f99 0x1c28b811902ce 0x546390811984f2 0x1e740a880370e41)) (q (w 0xdc08c4151826e 0x54425687a70e4e 0x4dc00580010452 0xde00580010f72) (w 0x46638684ad0401 0x10fc0c080cb10b9 0x4643f282530fde 0xdc28b800107e2)))) (q (q (q (w 0xde09b800b018e 0x16442bf86190411 0x1ef42df85c30f82 0x31e28b83f104f2) (w 0x31c39084ad0e4d 0xbb44218001000e 0x43dc82b905ce 0x2e09b800b006e)) (q (w 0x1e8a01bc2350291 0x1ad43d14119895e 0x1e8a02fc3f100be 0x1c0634137841a) (w 0xd1c41640c781be 0x1d54256874e8293 0x2e00587570002 0x143c13e827b1235))) (q (q (w 0xedc2a8865e82a3 0x55628f815509b2 0x5de26c84650a69 0x190c02881df03e9) (w 0x7b429c82350572 0x185c2ea87cf087e 0x189430f85ab0aba 0xcfc0a840518a3e)) (q (w 0x154c1fb85d5086e 0x189430f86210aba 0xac417b4151858a 0x70e29c884d032b) (w 0x1d020efc4e50f51 0x1eac00580ad01e6 0x7b60ec848481e7 0x1b3c346845f0dc5))))) (q (q (q (q (w 0x62c0c3818d0fba 0x1d020c6c77f0302 0x117c29c82b90cf6 0x2c07986df0a3e) (w 0x1b3c2468740840f 0x1ca407986df040e 0x1c3c00587b304c6 0x5a413481d8840f)) (q (w 0x1f740d4845f090a 0x37c07186af0d9e 0x81e394820703b3 0x1eac00580510ddd) (w 0x1bba028c3f10ede 0xd5c02886cf02a2 0x98c3b787ab0f46 0x1ca438787b3097a))) (q (q (w 0x1461f882070016 0x1d0413c81dd10b1 0x1c3c1f887a306ae 0x2aa0a8c729040e) (w 0x146440140ab8362 0x82619983f4840f 0x20aa106c4b5120d 0xb4c09f421b8662)) (q (w 0x88e19885f2827f 0x77a0bec4c502f9 0x35c04441df898e 0x146c10486f08453) (w 0x8d618186228413 0x11da111c3a90445 0x15c46142378342 0x16c090405787b6)))) (q (q (q (w 0x46407941218326 0x14409387290f66 0x732028c7ab0016 0x1b7c3a080f38246) (w 0x1eac295872900a2 0x129a028c00b0ede 0x15c1b841238c9a 0x1e8a02bc4bd06de)) (q (w 0x64408d41cd83ba 0x1d740268868847b 0x1b7c181818d063e 0x16042c6823d015a) (w 0x106431285e50b9e 0x2c387826307e2 0x206436787410f66 0xea4376404d80a2))) (q (q (w 0xfc40a2814f0862 0xf1408b876f0f56 0x15ec30b819111ea 0xa8211fc6cf047a) (w 0x171c11f8505039a 0x5b4056823d0af2 0x1b3c3a0870f0016 0x90602680511032)) (q (w 0x76c0a28223029d 0x171c42f875d1206 0x1abc00d88f50af2 0xc0c36787ab07e2) (w 0x75c2b886f4828b 0xaf416381db03ba 0x1f0418f885f0836 0x186c30a85e50b9e)))))))) (q (q (q (q (q (q (q (w 0x159c2f042238606 0x8400f831f0166 0x37415c83d90d1a 0x111c29c84810156) (w 0x1dfc2018405087e 0x5143ed830308d2 0x11b40c6822308d6 0x1b3c12086df009a)) (q (w 0x98c3a080511032 0x1eac005870f0f66 0x49414b401f87e2 0xdfc1c084890922) (w 0x1004322833b07c2 0x14dc21f844f08b6 0xc7c1a982b90a72 0x171c2ac85df0836))) (q (q (w 0x88c00f875d0b9a 0x11b40c681450fb6 0x90436f830308d6 0x2064367804d08d2) (w 0xfc438782630e82 0x1ecc028800b0f56 0x294357401f8efe 0x10643128581047a)) (q (w 0x7c005877f07e2 0x8602888190d9e 0x171c150849f0f45 0x8fc41b85790a0a) (w 0x5b40568191047a 0x1eac00581270e82 0x14440c86cf003e 0x13f418f40218042)))) (q (q (q (w 0x15fc29c85e30572 0x1abc0a7801b087e 0x1d04181881907e2 0x1ecc00f87ab024e) (w 0x8436f818d00a2 0x71c00d404d8016 0xc0c05286af009a 0x7c3a080210dbe)) (q (w 0x7e028800b0efe 0x42a010c70f00be 0x8d2012c02510de 0x1b7c3d1835703ba) (w 0x1d0401086af004a 0x2c1f8870f097a 0x8600f87b300a2 0x7c0108119024d))) (q (q (w 0x7e00587ab0f66 0x2332010c16903d9 0x84126804d88ea 0xa4a010c77f04d2) (w 0x172c2d481f1037e 0x1e8c0ee84b110be 0x1a3413086df0f66 0x1d040d987570362)) (q (w 0x52c287885880a3 0x77425b889280bf 0x774236821a8157 0x217c20c841b03b6) (w 0xc7c2ef85c70f82 0x206439440ad8572 0x7c357800901be 0x374012815081bb))))) (q (q (q (q (w 0x840568050804b 0x1b7c18181170fb6 0x14405587a280a3 0xc0c07080d3030e) (w 0xfc440c87410d9e 0x9436f80dd003e 0x1c3c3d9826302a2 0x1f7401040258016)) (q (w 0x4dc0ec801e8043 0x1ca43d580250006 0x7c06580c080a3 0x5d2055c051004a) (w 0x2ac00487b30232 0x9400f800300a2 0x12d438640038f56 0x234c0e0401f895a))) (q (q (w 0x11cc24240259152 0x7c1004051889e 0xc056c0010157 0x59c18e829e8183) (w 0x1dd2069c2790256 0x109c0d0823700a2 0x14407986dc80a3 0x14ac0aa80d30d5a)) (q (w 0x1c255851707e2 0x1df439f87270f4e 0x2c2a280010ed2 0x11c43ba40518006) (w 0x5dc242816901a7 0x1b34213845f0352 0x1df402880e3056a 0x42a287270ed2)))) (q (q (q (w 0x1de2028c0030016 0x1bb206ec77d095a 0xd6c1d4842d10be 0x20dc0b3885d093e) (w 0x6443dc81790dca 0x1df405286ad01b2 0x1dac3d387690f42 0x304028854511d6)) (q (w 0xc00085170016 0xdc1b5400387e2 0x1b8a005c2b90c5a 0x116c2ee40378842) (w 0xc640054051889e 0x15f2005c73b000e 0x48402d83dd03ca 0x5400b8336814b))) (q (q (w 0x2122060c351069e 0x115c47340e188c6 0xacc17b40f38d82 0x26e04d80b68217) (w 0x1bf4396800b0a71 0x5c19b830e8017 0xb2441241218022 0x49e1678870824b)) (q (w 0x81a095c1dd0d25 0x1dca0a2c11b0b82 0x9e425a81dd11e6 0x83c46e85208297) (w 0x1a3402d877e829f 0x44083841280b7 0x54626c80c1002e 0x48a0aac86506e5)))))) (q (q (q (q (q (w 0x48e42c82a10a1a 0x245a02fc05f0a22 0x35c103416d8622 0x5de13c860a82eb) (w 0x32c272869f00ad 0x204410382ab0de6 0x15742e7827903ba 0x180433186470cd6)) (q (w 0xd5c28c85210cd2 0x5e6211865c80af 0x81c0a580d70d6d 0x1cfc0a587a0830f) (w 0x115c3f287270e1a 0x11c41c88120831b 0x136422b842311e2 0x15c353412186ca))) (q (q (w 0x1a5435486990d42 0x1b2c0054057800e 0xc6437e86bb01ae 0x1484335855d0b02) (w 0x35c363400b8a32 0x15c0058207030e 0x1464290866b0aba 0x237c22b85390572)) (q (w 0x15e0ee805e8017 0x1bec38987210ce2 0x94215818d0016 0xd94090815110ce) (w 0x2e22b87e511be 0x51c3ef80f70215 0x3de21184570a72 0x42e3ba85450ff9)))) (q (q (q (w 0x61e0ee835700bd 0x1c3439f877d0f42 0xd5c02b872c831b 0x151437f87490e9e) (w 0x2c4338025031a 0x108c0de400b88ae 0x5b6276816c831b 0x6f622b853906d6)) (q (w 0x6a419687df0329 0x11d421181690902 0x17c433880e832b 0x1cfc3d0801f03ba) (w 0x1d2200fc4570e1a 0x77402f835710ce 0x1d3c37f872d095a 0x115c0de801f0a8a))) (q (q (w 0x21c4331400b8016 0xd5c29e852109c6 0xc4428c86a70972 0x22d4356822b0d42) (w 0x23241b8401f8a56 0x124c1ab83c903aa 0x1b1c150833b091e 0x173c300841301e6)) (q (w 0x19ac33480cb01ae 0x3ce13c87730c16 0x140c25187ed0835 0x21c433185210a02) (w 0x1c84338853d09c6 0x237c42680f3026a 0x143c37340f38fca 0x198c30584e30c8e))))) (q (q (q (q (w 0x1dcc06b87390a7a 0x1c4c39986bb026a 0x1f9446f884d01e6 0x3763b480dc81e7) (w 0x11c4433801f01e6 0xae416d812102a2 0xd9429c88df0fca 0x7e0de800b08ae)) (q (w 0x157410380cb0825 0x27402440f38cd6 0x85c1cf81e900c6 0x121c1a883ef0672) (w 0x5740ad810f0826 0xd9426c80e10286 0x219c42680f708e2 0x115c29c81470566))) (q (q (w 0x27617e82ce8093 0x386331891510e2 0xfdc3ae809d0dcd 0x106c31286210b9e) (w 0x38429085010a06 0x1df43d0880f013b 0x1d241ab809c821f 0x1514087409d8512)) (q (w 0x12417b809d813a 0x51c15984710016 0x136408588670a72 0x7c22b884d06ca) (w 0x3ca005c01f006a 0x1c9c08787730692 0xd241ab87488093 0x1d3c3b980f301c2)))) (q (q (q (w 0xae402485450e2a 0x115c29c800b08ea 0x10844764049803e 0x3cc04e804881e7) (w 0x115c005801f08ea 0x372005c01f006a 0x2e22b800b10ce 0x153437383f70ad9)) (q (w 0xa2c02a85010a06 0x78c2bc85bf023a 0xd5c13c805f10e2 0x4cc3bf874109c6) (w 0x11c40a388670a7a 0xae41b2876f02a2 0x35c3d1884d026a 0xdac0b681210d5e))) (q (q (w 0x115c3f287290a72 0x1dfa00fc8df0d9e 0x1a0400f84af10ce 0x14ac18c85470f46) (w 0x7e22b800b0f66 0x14e407b81950c89 0x15e201ac457109a 0xd5c11e8475024e)) (q (w 0x1e8c0a3877f0c8a 0xbdc06b82b310ce 0x213429c86cf0386 0xd4357875708ae) (w 0x126394836509b2 0xee428086e70f45 0x6c08f80cd009e 0x1a340d680370efe))))))) (q (q (q (q (q (q (w 0x13d4133825f04c6 0xfdc2bf85df063e 0x172c2e685c7100e 0xc0c0c586530b92) (w 0x9e4024808b0dbe 0xae43d9876f0e52 0x1abc3ab84570a72 0x7c1b284d9006a)) (q (w 0x61c3bf401b8016 0x7fc2bc88608093 0x22e271824710e2 0x12c08f884f06e1) (w 0x22c29e824303fe 0x22e1ab833b091e 0x1dc4346806302e5 0x1aac06580f1014a))) (q (q (w 0x75404584570826 0xd5c387805f0396 0x1b3c0c887a30092 0x1ecc00d860505e2) (w 0x219c3bf87570a72 0xd43578457018a 0x2c00f836509b2 0x1dfa00dc00b0e82)) (q (w 0x115c00d88670232 0x61a005c00b0f66 0x15143c5401b896e 0x1f04234841c803f) (w 0x182a01ac66301c2 0x12615c82ed04ee 0x1f9429e847500a1 0x52c0a7871d09c6)))) (q (q (q (w 0x12ec08a878503ba 0x2c001878b0e0a 0x1cd400580030f1a 0x1e32045c00b0006) (w 0xc045874b003e 0x494103408b8016 0x195436180d70f96 0x1f3402482a10476)) (q (w 0x16042e7878704f2 0x12b43b9866b0aba 0x1a8c154871d0f0a 0x1e2c00f874b04e6) (w 0x1cd4001800b0116 0x2c3c6800b0006 0x1094206400b8006 0xd5c01a401f8692))) (q (q (w 0x36c06685568093 0x2762fb85a28117 0x1ab2052c06b019d 0x1072066c6a7095a) (w 0x3863e08693093e 0x3ce36384ad0d99 0x46a069c47501a5 0x75c49140f782e2)) (q (w 0x38c47d88a28217 0xe741f7410f8a36 0x1e3422788670732 0x48600187988233) (w 0x12140d184810232 0x15143cb4119889e 0x2c093c74d024b 0x113c24281a50232))))) (q (q (q (q (w 0x49600181248233 0x4ce227880d0909 0x50e45684ad0f21 0x1e5c3f281af1086) (w 0x12140c0874d0d4a 0x4cc28b8003089e 0x4960908003024a 0x562099c00b0f05)) (q (w 0x113c44e843d0566 0x113c24285390266 0x14ea08cc1250232 0x1464114412585d6) (w 0x51e0db877e8267 0x177202cc0591209 0x23420a8c2570006 0xb340ba4159895e))) (q (q (w 0x78c1ae805e82b7 0x5ce0e8886282bb 0x5d60d7830d0649 0x1c7a0c3c28303f5) (w 0x1154436418b8016 0x12941af84a2832b 0x6de42a841a8347 0x19120b2c08d02c9)) (q (w 0x95c00586370a7e 0x6f61cf83970736 0x706001851b0f6d 0xbe20e1c00b0f6d) (w 0x71e15882110622 0xe0a0ebc00b0875 0x8bc1da81d30056 0x1042015c2ef092a)))) (q (q (q (w 0x440de41d381f6 0x85400b80118eea 0x19404d41d987ce 0xfc40db87bc83b7) (w 0x43e166810e836f 0x48e0ee83570245 0x1fda0e9c34b03a5 0xd34086838707ce)) (q (w 0x1ce1738072821b 0x41a0f1c34f0829 0x235c33b400d801a 0xcb424441e58cfa) (w 0x69c33f822483d3 0x7b6132890a834f 0x153a0a0c14102f5 0x239a027c055009e))) (q (q (w 0x3ec016405581de 0x36009800c805b 0x1b120edc3e903b5 0x7fe38f86a501ae) (w 0xde0d68459006d 0x6b624c8863066d 0x744100c1bd0c75 0x14fc38841ad835a)) (q (w 0x8462a18756841f 0x1d5210bc1d70f31 0x1e6210dc641114e 0x86c21d4127824e) (w 0x3b407f82008447 0x1e5c29f879a81ff 0x8a60608494844b 0x1c3a087c3f1021d)))))) (q (q (q (q (q (w 0x1e32012c025028e 0x114c00641218242 0x2d2006c411081a 0x49204ec361013a) (w 0x115432240b589be 0x145c0e04125889a 0x14622b8050828f 0xd1208cc4710231)) (q (w 0xe404e41c18842 0x27625b81228073 0x21a086c0750219 0x9140534087830a) (w 0x1e92091c0bd016e 0x422115c7810966 0x4c408683fb0046 0x12ac001807d11f2))) (q (q (w 0x2ac0d984270002 0x1f406740238002 0x802011c023015a 0x12b43d240a5814a) (w 0x185c057887f015b 0x334079811d0af6 0x32c07680cf0096 0x51c00180a50cc2)) (q (w 0x296011800107e2 0x1d60528075019d 0x132c264812d0e75 0x1cfc1038726814b) (w 0x1612057c53f0a62 0xa840e2823b054e 0x59c10f829f004e 0x1d0c06382790f7e)))) (q (q (q (w 0x101420180af0e56 0xc4038617014a 0x9e00383f1028e 0x1eec01cc3c50071) (w 0x9e43e682a10836 0x1cac3da8743095a 0x17241f880030002 0x127c01c40a58c3e)) (q (w 0x1f34150841b0f76 0x14fc39f872704f2 0x42e4861f014a 0x9c358403987e2) (w 0x100c4038003015e 0x8c0a383f10c2e 0xc10c807503d6 0x1d401c80750046))) (q (q (w 0x4055836903d6 0x1ed2011c0030446 0xacc0bd4027815a 0x1d629f877c8073) (w 0x601180dd0001 0x29613c851d0515 0x1d5c3a580010e99 0x147416687d48157)) (q (w 0x2be04781da815b 0x31e24283b30911 0x1e3c21080cb103d 0x3363cd87b70002) (w 0xd2446287d30c6d 0x3ce2268866819f 0x9c26080570e21 0x641a48421070e))))) (q (q (q (q (w 0x1edc000878f01e6 0x1f3417e853c821b 0x15e42e380cf0e56 0x10408e83670122) (w 0x64086804b06ee 0x10841a480cd01e6 0x1e6c3db80010f1e 0x141c151409186a6)) (q (w 0x19ac33185cf0d26 0x7740a784e30a42 0x13d410640cd8f6e 0x141415085cb0b52) (w 0x1ed40ee814f019a 0x12c25584c10e22 0x3cc00c838106fe 0x1e3c21080910692))) (q (q (w 0x663cd87b70002 0x72c16b83c903f9 0x14640e5872a8123 0x33e00087b6819b) (w 0x43628f81dd0299 0x1f7a096c4590915 0x3f40f1414d889a 0x89c0f4414f8846)) (q (w 0x3f423a82230366 0x5340a780050846 0x1e3c067879a800b 0x1e3a002c005029b) (w 0x53e28b80cd1046 0x1d8a0e2c53f0e51 0x1c9a0edc5c70f82 0x62e0c5872b038a)))) (q (q (q (w 0x11a438f86710839 0x6340188256838b 0x115c11240318916 0x1340a840318062) (w 0x46412b404d8232 0x10842458169076a 0x16ba0c6c45706ca 0x68c27f85f1074a)) (q (w 0x14f419384e3049e 0x103c26887610f26 0x100c288850d07e6 0x185c32386590802) (w 0x199433186670b9e 0x12b406c85210cd6 0x117c1b587910d8a 0x202423a816d087e))) (q (q (w 0x1e0c28b83690782 0x182a0d1c737031a 0x1e4422784ad0ff6 0x1f940c5827901be) (w 0x1a940d18257089e 0x1cdc3cb804d084e 0x1a1a026c18d0f06 0xae40c4832704ea)) (q (w 0x52c30588ad0e0e 0x37c36c8791095a 0x1a940c5847904f2 0x1fac3f28487026a) (w 0xe5422d83e7016a 0x6343c18517009a 0x13639b879706d2 0x1f9415c87bd0389))))))))) (q (q (q (q (q (q (q (q (w 0x54422d81b9090a 0x198c08c855d0f82 0xfec42984290cd6 0x62c15c8176816b) (w 0x237c3f2853903fe 0x1cdc05a878300a2 0x45419640518d4a 0xdac40a84290912)) (q (w 0x146028847502da 0x95c0b6836b0409 0x81a05ac44f08b6 0x14e436282b901c6) (w 0x2d43f2818b097e 0x1cdc429866b0aba 0x49c02687770972 0x2d63cb853f0f36))) (q (q (w 0x1e0c21181190061 0x1ddc25c8051016a 0x49c29f879b009a 0x11c447840318f2e) (w 0x146185818a809b 0x1e0c28b80d90285 0x2d60188181102a 0xb9c0c581ff0289)) (q (w 0x1a940d781810572 0x1cdc0188319101a 0x6bc35286c5016a 0xc640188797101a) (w 0x2d609382250063 0x14f208ac2e70315 0xbf414988810492 0x75434982a308d2)))) (q (q (q (w 0x46633585cf0cc6 0x13043c080490f49 0x14840e581190122 0x1a7431b41198016) (w 0x5cc0488203007e 0xb5c1e481190956 0x24201fc00b0396 0x13cc25140918982)) (q (w 0x18842ff83f706e6 0x61c3da804b0836 0x8ac2808503019a 0x1e94048878106ae) (w 0xfc3a140918016 0x246048803f8016 0x75442c83570f49 0xfc28285030122))) (q (q (w 0x13040a740918016 0x2c01f80910f02 0x1e9201fc00b0e86 0x1d0c00286b10032) (w 0x1e0400d87a48033 0x1d0c3cd87110032 0x34c46687748033 0x33600587968123)) (q (w 0x11a424483ed0d15 0x5140708181031e 0x56c16685bf0c16 0x34a070c27901ae) (w 0x1164245848507ce 0x108407086cd035e 0x1ed43cb80230f16 0x1ecc3be87a1019a))))) (q (q (q (q (w 0x1e5c011878a819b 0x23c208cc42101c3 0x34c0488127889a 0x1e5c011878b032a) (w 0x1e5a069c4270366 0x3cc07041438046 0x1e2c0ca8090828b 0x1ab2048c1450286)) (q (w 0x1df43d980cd01a6 0x18f401e8200819b 0x1e5c011878b0b12 0x62c0d9842702c6) (w 0x1ecc048877c8047 0x12ac1b1837e8123 0x3c420580890402 0x1dd428a881f0196))) (q (q (w 0x115c23f844d0f6a 0x69436e81af0d9a 0x62c43381c10fa6 0x24407080230d5a) (w 0x4643d9877d019a 0x8e39f877d0f66 0x22636280010d85 0x1e6c0a6803f0031)) (q (w 0xc600580308033 0xfe0c581031181 0x1f3415081e70515 0x147413c85cd0b86) (w 0xe340cb836c8123 0x28418b817a819b 0x4fc16981648143 0x286076813d0142)))) (q (q (q (w 0x1144008c0150021 0x4200ac45d02fe 0x17040524011802e 0x11c400840178236) (w 0x386166867481a7 0x119a076c183002d 0xe5424084890352 0xb940c54119873a)) (q (w 0xfc406c80d48237 0x366005870681ab 0x39e2aa859b01cd 0x1c3438780d9041d) (w 0x40e081818a81b3 0x62a07ac0f50315 0xa5c0c5413d8526 0x3f607e818a8287))) (q (q (w 0x41a0a2c2990315 0xa140844107850a 0x3a6074818a8213 0x62a078c0f10315) (w 0x4140c540f981f2 0x52e14282fa820b 0x62a0a7c2dd0315 0x73c0c541518396)) (q (w 0x5960e8818a82b7 0x84a0b6c8510315 0x18f40c54173850a 0x5fe14286e882ef) (w 0x62a0b1c1630315 0x4fc0c540998132 0x61e0dd818a827f 0x6720c6c2950315)))))) (q (q (q (q (q (w 0xa140154197850a 0x1ce039818a8057 0x62a0cec8c50315 0xa1400641a3835a) (w 0x3fe07f818a801b 0x62a002c0050315 0x3340c540198032 0x286050818a819b)) (q (w 0x24820c5c0b50f31 0x5fc01e41ad84f2 0x114c230801082ff 0x6ee210881e8373) (w 0x5120e2c3e103b1 0x38c070414f829e 0x1040d140e18a36 0x68e0ce837f070e))) (q (q (w 0x6743b881050821 0x6763e18158820b 0x1d520b1c1b302c5 0xc06740238046) (w 0x33e1f081188007 0x5a2044c0890d9d 0x4661ca839d08ce 0x1e620e5c89b0869)) (q (w 0x1fcc00841cf8016 0xd240798455042a 0x8c41008069003e 0x14f200fc42503a6) (w 0xdc34641d1826a 0x1d5c0c881930d9e 0x4b201bc01f0d5e 0x3cc0e284210302)))) (q (q (q (w 0xdc2108128825b 0x4b436781830dbe 0x5a201bc01f0d5e 0x239a096c4590842) (w 0x208a0c0c12d0372 0xae1a481490056 0xac1bd837d0915 0x4043b8806b0082)) (q (w 0x40c09681b900aa 0x65c177402b8302 0xac008800d06fa 0x1ac081801f0692) (w 0x1540c081010ee2 0x85c0d7812d0372 0x1d040ee8856801b 0x1e8c255868d04ca))) (q (q (w 0x17bc10081a300ca 0xd240658029020e 0xdc00f86af0f66 0x714210800d0096) (w 0xbba006c1bb01e6 0x3c054807f0982 0xc3c00f81c10026 0x362108349001a)) (q (w 0x6d4007c0c50911 0x3434685430eae 0x70407981c50f66 0x10841a4830f0f6e) (w 0x4941b18104801b 0xd2407981c50702 0x4e4338421001a 0x14f417e86750e81))))) (q (q (q (q (w 0xf4c06b851d059a 0x49436787b707a2 0xe04433845908ae 0xd2421080f3038a) (w 0x4c006801f0d5e 0x7e01881ce801b 0xa63bf88db0f31 0x36403680630ee1)) (q (w 0x126c1bc84968057 0x1cd400087368063 0x1060a880d8806f 0x7ba02ac20301b1) (w 0x13c4252406b839a 0x774150850b0a1e 0xd4c1bf87a30956 0x171c3e08647083e))) (q (q (w 0x1ac2d385a50cf2 0x3140df81c5068e 0x14f40a1846908e2 0x112413281c70132) (w 0x1e3434683f1028e 0x62c044853f0e82 0x454002811b0572 0x4c403c804b01b2)) (q (w 0x14418c83690046 0x58c0c6820102ee 0x109c0d9820b007a 0x1fe0d980cc80d7) (w 0x1e34054c53f0f15 0x3ce0c68115000a 0x108c016803d0101 0x1eea016c1b30f92)))) (q (q (q (w 0x93c23481f70c3a 0xca429e8025037e 0x71c04c814300ba 0x43bf868d00a2) (w 0x63408d811501e6 0xb40c580d90366 0x6cc0c3806b00fe 0x7c0548004804b)) (q (w 0x62c01280fd0002 0xa8c0a98086805b 0x173c2c584e709ca 0x77a01ec67d03ca) (w 0x101c26683ad010a 0x161c30b83f702ae 0x14b415085c90b96 0x146c28585230a4a))) (q (q (w 0x1cc018406b8892 0x6fc1c083e7027a 0x16a420381f10676 0x3642e485cb0c2e) (w 0xd6c1e5864a8063 0x5f42528469012e 0x14cc278853d09f2 0xae402882470272)) (q (w 0xc1428783250652 0xa8c15082fd060e 0x11c01e806b0062 0x1f843bf8069025e) (w 0x112413286df030a 0x1eac346812903ba 0x32c00387410112 0xc28d83f1005a))))))) (q (q (q (q (q (q (w 0x33407c80e9037a 0x6cc0c380d90962 0x62c01280fd01ea 0x77413288448063) (w 0x1d04346805d0c36 0x12c401887dd02da 0x45c0c380cd01b2 0xfc4001802d0366)) (q (w 0xb414780250316 0xb601687b3004a 0x362018c0010315 0xc43d1403d80ce) (w 0x14fc002402d805a 0xb40c5878d0016 0xb42c4802501fa 0x12e43d14005804a))) (q (q (w 0x43424025895e 0x2012016c6870d1a 0x21dc0014031834a 0x1460cc80ae808f) (w 0x6b202ec4210329 0x38400140678a3e 0x1ae13880d880d3 0x362039c26b01b1)) (q (w 0x130406c407f84ea 0x21e0fc80d88103 0x36203bc07701b1 0x1f406c407b80f6) (w 0x1c603880d880fb 0x362036c06d01b1 0x72406c406380c6 0x2660fd80d8812f)))) (q (q (q (w 0x36c08e801d0519 0x2c03a8780803b 0x1da421080758eee 0x2bc09b877e815f) (w 0x16c43e40af8842 0xe5411440d98d1a 0x55206dc3bd0732 0x1a3402d83dd0312)) (q (w 0x38608986df0efe 0x3840da81350651 0x2bc24d8087012e 0x1e8c1ab84230d5e) (w 0x10843bf834f0f32 0x21e06d83bd0f66 0xc8206cc0d90efd 0xc405381730496))) (q (q (w 0x1364100841301de 0x2e41df806d00c6 0x6d403f83eb017a 0x29e22a834f072a) (w 0x21c423484e303a1 0x36e3e08357083a 0x25c24d40e18f46 0x3642fd80e109ba)) (q (w 0x25e3bf87a306ae 0xd3c22a8087077d 0x21c09d8096810f 0x108c35780af0732) (w 0x1ecc210834f0f32 0x36406d85fa810f 0x25e3bf87a306ae 0x18c10080f10825))))) (q (q (q (q (w 0x1fc05380bd00da 0x8cc26e8097036a 0x1ecc04383b509b2 0xd3c3cc80af0842) (w 0x1b621186af08aa 0x1e64036801b0e81 0x85c3d184210efe 0x21e18c821680db)) (q (w 0xee05e803b0171 0x13a031c063118d 0x2c05a404f87f2 0x2a204bc21b0017) (w 0x2c05a814d0002 0x2a60da80cc814f 0x1d0a057c00b03e5 0x1cfa05cc7a50092))) (q (q (w 0x2e429f87a10092 0x1d400580b50ee6 0xd4290404981ba 0x14543d0873f101e) (w 0x12405a80190a7e 0xd606e800b012e 0x19a024c1b30655 0x11340e24067859a)) (q (w 0x1d62108489090a 0x17403a847501a5 0x1d601a80a700bb 0x1b8436880270265) (w 0x2c01180af0a7e 0x6940d783690632 0xd404b80750366 0x6429f8022804f)))) (q (q (q (w 0xda404b83190016 0x802005c035004e 0x4200cc03d00e2 0xec05d808f013e) (w 0xfac1f280108047 0xce1a68032804f 0xd603f807b00a9 0x6bc194807302e9)) (q (w 0x4c40e581088077 0x1bc019403d91f2 0x3ec100403382ca 0xb0418387f880ab) (w 0xe4c04580170f8a 0x22c165801680e3 0x16c200bc39300e2 0x262038c2c10596))) (q (q (w 0x20c085407580fe 0x8e4192407b810a 0x21612a819b00d6 0x22e3db800d0241) (w 0x2412047c1c30f31 0x15fc046868d00b6 0xba42e680cb02d6 0x4d43e686750dbe)) (q (w 0x3b202dc2fd0626 0x1b40f1409781ae 0x18c0b0817280db 0x324088832701b2) (w 0x1ffc0bd80730bf6 0x138c42d84cf10e2 0xc4c018815f065a 0x23c29586df0fc6)))))) (q (q (q (q (q (w 0x6c3d984af06ae 0x1e8c3bf86af0e82 0xfba031c7570f32 0x27e196832700fe) (w 0x1b3c43885bf0159 0xc4c0af845909c6 0x23c3ab86df00c6 0x1dfc3d184af06ae)) (q (w 0x1e64357874104f2 0x32c34f40a78f66 0x16fc2fd80a502b2 0xf6429e84e310e2) (w 0x6bc22c891100b6 0xd5c28e80970d9e 0x1e643bf87b3095e 0x1564027837280b7))) (q (q (w 0x1f340ed85cd0bf6 0xe8c1ed809f05fa 0x1b3c3fc81af1222 0xb3416082cb00e2) (w 0x11ac236805b0572 0x1eac3b78469014e 0x78400d808f0eae 0x12bc357835700be)) (q (w 0x1e643a087a30efe 0x11e4031404f8f66 0x2b436784590dbe 0x13c01486250aba) (w 0x9e404786af0f46 0x1b406240638e82 0x294065806300b6 0x1fc0d583270572)))) (q (q (q (w 0x2b406c82fd0d9e 0x173c2ae85ff0f9a 0x13c01486250c42 0x6c13c808f0eae) (w 0x12bc357879906ae 0x1d043d1877f0f66 0x6dc29887e0809f 0x1d04027878d01be)) (q (w 0xd5c047851d0d5e 0x13e3bf87a30f32 0x5040e2400d801a 0x11e40af803110b6) (w 0x5c400b4031835e 0x74073401788da 0x189406185810aba 0x5c37287bb02de))) (q (q (w 0x43417e80310dbe 0x14743d5876f01ca 0x1b3c1f8825d01be 0x11043cc8279021e) (w 0x10fc006878d088a 0x13c3d1808b0eae 0x3dc3e640178d5e 0x18642e785810122)) (q (w 0xfc420188690c36 0x5c006878d01be 0x1abc3d5808b0a3a 0x21c3a08799009e) (w 0x214039830c801b 0xe40a5401784aa 0x5c192885b00d6 0xc4c0cf853d0812))))) (q (q (q (q (w 0x760758054802f 0x7400c80450131 0x8b409a401d81d6 0x6cc4458049003a) (w 0x11e400b401d8846 0xec0358134802f 0x8843c64031834e 0x1e6428e800d0846)) (q (w 0x17f4012888e8073 0x1e8c0ce86ee8077 0x24c04a87f4808b 0x2cc05886e70106) (w 0x173c2b48647054a 0x13ec44786030bf6 0x143429984f109ee 0xec33c80450a12))) (q (q (w 0x10fc19d81850ede 0x1a3447883d90822 0x1dc062800f017e 0x1f240f1804b0032) (w 0x9e4445801d05fa 0x1e643a0851d0366 0x5c36f8039059a 0x7c3db87b3001a)) (q (w 0x30420640198eae 0x760d9804d02d2 0x49422a832d001d 0x640358135003a) (w 0x1edc00680390366 0x663bf8757003e 0x1dc06383ef0911 0x1dc443488f908d2)))) (q (q (q (w 0x5fc08c80e30892 0xe40e580190f1a 0x5c28e81b30efe 0x343ab801f0f6e) (w 0xf200cc6cf0f32 0x64213807d00ba 0x1d5c00f80170366 0x1d5c0068031001a)) (q (w 0xfac0bc4017810e 0x2743d1401988aa 0x1d0413c80170efe 0x49c013401d8f32) (w 0x6cc00c800f018a 0x8421c40198846 0xda408b81a10252 0x1ecc006801d084e))) (q (q (w 0xa8403d8156804f 0xc142e380d10ab6 0x19c03485bf0b86 0x1e341f880e30892) (w 0x7c3db805d059a 0x9e424687570366 0x1e643d5876f0e82 0x61400e8017001a)) (q (w 0x1a3413280270dbe 0x5e36787b3002e 0x48c05b80430701 0x3c08c83bb076e) (w 0xfb421380190cba 0x9c10881b100f2 0x5c0d880210f6e 0x741b4800d022e)))))))) (q (q (q (q (q (w 0x33c00a400f8f66 0x6a402e842711e2 0xf9c22e865c802b 0x85c2138015018a) (w 0x6a408b83690042 0x3600e800d001e 0x57a007c3e30021 0x2c00640158626)) (q (w 0x3e1f4800e801b 0x204c10080650045 0x2c3574017801e 0x7600582168033) (w 0x2a200fc00d000a 0x7c00c4021801a 0x8e07881428033 0x8a013c00d007d))) (q (q (w 0x2c0434023801a 0x36402580748063 0xe62bc85fb023e 0x21c401482fd11ed) (w 0x75401c87c103b6 0x943d1835700be 0xac04c40298efe 0x17c34681d500fe)) (q (w 0x1e8c0148357031e 0x8c36787b3004a 0x62c0188757004e 0x10400580130efe) (w 0x1e8a011c00d0032 0x4c3bf818b0036 0x1d0400680230016 0x171c46a40138016)))) (q (q (q (w 0x10408d813c8047 0x340194025801a 0x1940378200804f 0x28c123813e8057) (w 0x26c008808d06c6 0x664050802b00a2 0x9c1004011801a 0x28400b801101fe)) (q (w 0x3e007800d0332 0x512008c00b0f19 0x340ad4017801a 0xae006811a804f) (w 0x102019c00d029d 0x340024039801a 0x1e6400d877e800b 0x1e5c00087b2801b))) (q (q (w 0x822000c0130f16 0x4840a6403b80a6 0xb422480d4807b 0x4c01280350112) (w 0x96040851b0072 0x16357800503ad 0x1dfc002802503ad 0x440c580030016)) (q (w 0x62401640038026 0xa409480210dbe 0x1abc21480310156 0xda40c5800b003e) (w 0x4c01c80010006 0x6fc01780328007 0x7c4016826f0096 0xf84404805903ea))))) (q (q (q (w 0x8c26785790b4a 0x138c42d824f048e 0x774009853d064e 0x6bc01587a3001a) (w 0x1854140803a800b 0x7e03083a30af2 0x45c04480090439 0x1e641f8803d0a36)) (q (w 0x59c06580168013 0xbf409a8903004e 0xf428d87ab000e 0x1b7c00481d70056) (w 0x4c00580110f32 0x7a00bc0190006 0x1423480c50256 0x15c0ae835b002e))) (q (q (w 0x1e8c0ee84b10036 0xfc43d5803d000e 0x6400186df0012 0x2c3cc81d70022) (w 0x3a002c0130002 0x11c01680890282 0x8c2d2861503da 0xc4c0d284e310b6)) (q (w 0x12c4006801d002a 0xc00887a303ba 0x1423c80190f32 0x600980010016) (w 0x4c00080370e81 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  intro h11 h28 h44 h64 h81 h92 h112 h114 h120 h122 h123 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2598907 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1039 u92 92),(R Z2139 u44 44),Z3658⟩,⟨Z190,(R u57 Z1251 57),(R (R u112 Z2482 112) u128 128),Z3888⟩,⟨Z503,Z1558,(R u57 Z2916 57),Z4020⟩,⟨Z777,Z1866,Z3439,Z4112⟩⟩,⟨⟨(R u1 Z42 1),(R u21 Z1082 21),(R u112 Z2260 112),Z3721⟩,⟨Z334,(R (R (R Z1365 u11 11) u28 28) u59 59),Z2610,Z3928⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1653 u92 92),(R (R (R Z3076 u28 28) u44 44) u59 59),(R Z4043 u115 115)⟩,⟨(R u112 Z810 112),(R u101 (R Z1904 u69 69) 101),Z3503,(R (R Z4150 u115 115) u120 120)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1156 85),Z2335,Z3769⟩,⟨(R u1 Z414 1),Z1507,(R u114 Z2689 114),Z3949⟩,⟨Z648,Z1730,(R u64 Z3277 64),(R (R Z4062 u91 91) u124 124)⟩,⟨Z894,Z1958,Z3564,Z894⟩⟩,⟨⟨Z163,Z1199,Z2373,Z3854⟩,⟨Z477,Z1536,(R Z2803 u120 120),Z3979⟩,⟨Z705,Z1788,Z3351,(R Z4083 u107 107)⟩,⟨Z954,(R u112 Z2042 112),Z3617,Z954⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u21 Z1048 21),(R Z2143 u44 44),Z3665⟩,⟨(R Z272 u5 5),(R Z1310 u28 28),(R (R u112 Z2486 112) u128 128),Z3912⟩,⟨Z510,(R Z1577 u63 63),(R u57 Z2924 57),(R Z4027 u115 115)⟩,⟨Z782,(R u37 Z1873 37),Z3456,Z4119⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1105 85),(R (R Z2273 u107 107) u124 124),Z3742⟩,⟨Z353,(R u21 Z1452 21),(R Z2619 u59 59),Z3934⟩,⟨Z606,(R (R Z1657 u92 92) u128 128),(R Z3129 u63 63),(R Z4047 u124 124)⟩,⟨(R u112 Z816 112),(R u37 Z1910 37),Z3512,(R Z4155 u120 120)⟩⟩,⟨⟨Z139,(R u85 Z1168 85),Z2348,Z3789⟩,⟨(R u65 Z443 65),Z1517,(R u37 (R u21 Z2719 21) 37),Z3955⟩,⟨(R Z668 u69 69),(R u114 Z1752 114),Z3317,Z4067⟩,⟨(R u114 Z922 114),(R u37 Z1973 37),Z3574,(R u114 Z922 114)⟩⟩,⟨⟨Z176,Z1206,Z2382,Z3863⟩,⟨Z488,Z1540,(R Z2830 u63 63),Z3987⟩,⟨Z720,Z1818,Z3399,Z4092⟩,⟨Z968,Z2050,Z3632,Z968⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1060 85),(R (R Z2167 u105 105) u122 122),Z3686⟩,⟨(R Z298 u69 69),Z1331,(R u114 Z2580 114),Z3918⟩,⟨(R (R Z562 u91 91) u107 107),(R u127 Z1588 127),(R u57 Z2928 57),Z4032⟩,⟨Z789,(R u37 Z1885 37),Z3470,(R (R Z4126 u107 107) u115 115)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1111 85),(R u37 Z2287 37),Z3752⟩,⟨Z378,(R u85 Z1475 85),Z2654,Z3938⟩,⟨(R Z617 u92 92),(R u37 (R u1 Z1672 1) 37),(R u64 Z3174 64),(R Z4052 u91 91)⟩,⟨(R u112 Z821 112),(R u101 Z1932 101),Z3521,Z4159⟩⟩,⟨⟨Z151,Z1187,(R u112 Z2359 112),Z3820⟩,⟨Z465,Z1521,Z2753,Z3959⟩,⟨Z687,(R u114 Z1758 114),Z3322,Z4073⟩,⟨(R u114 Z929 114),(R u101 Z1995 101),Z3598,(R u114 Z929 114)⟩⟩,⟨⟨Z181,Z1219,(R u127 (R u112 Z2411 112) 127),Z3870⟩,⟨Z495,Z1544,(R u64 Z2861 64),(R Z4003 u115 115)⟩,⟨Z734,(R Z1842 u44 44),Z3410,(R Z4098 u124 124)⟩,⟨(R Z1011 u28 28),(R u57 Z2067 57),Z3644,(R Z1011 u28 28)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u21 Z1077 21),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3713⟩,⟨(R Z326 u5 5),(R (R Z1339 u89 89) u122 122),(R (R u114 (R Z2591 u113 113) 114) u122 122),(R Z3924 u91 91)⟩,⟨(R (R Z587 u11 11) u44 44),Z1606,(R u57 Z2950 57),Z4037⟩,⟨Z805,(R u101 Z1891 101),Z3493,(R (R Z4130 u107 107) u124 124)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1131 21),(R u101 Z2311 101),Z3757⟩,⟨Z403,Z1500,Z2664,Z3944⟩,⟨Z622,(R u101 (R u65 Z1698 65) 101),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R Z4058 u91 91) u115 115)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1939 101),Z3528,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨Z158,Z1194,(R u112 Z2368 112),Z3829⟩,⟨Z472,Z1529,(R u114 Z2796 114),(R Z3971 u107 107)⟩,⟨Z698,Z1774,Z3328,Z4077⟩,⟨Z943,Z2011,Z3610,Z943⟩⟩,⟨⟨Z185,(R u57 Z1239 57),(R u127 (R u112 Z2418 112) 127),Z3874⟩,⟨Z499,Z1550,(R u64 Z2873 64),Z4013⟩,⟨Z761,Z1856,Z3432,(R Z4107 u115 115)⟩,⟨Z1028,(R u57 Z2080 57),Z3651,Z1028⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1041 u92 92),(R Z2140 u44 44),Z3660⟩,⟨Z258,Z1256,(R u112 Z2483 112),Z3903⟩,⟨Z504,Z1559,(R u57 Z2917 57),Z4022⟩,⟨Z778,Z1867,Z3449,(R Z4114 u107 107)⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1083 21),(R u112 Z2262 112),Z3722⟩,⟨Z335,(R (R (R Z1366 u11 11) u28 28) u59 59),(R Z2615 u59 59),Z3929⟩,⟨Z600,(R (R Z1654 u92 92) u128 128),(R u57 Z3111 57),Z4044⟩,⟨(R u112 Z812 112),Z1905,Z3505,(R (R Z4151 u115 115) u124 124)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1157 85),Z2336,Z3773⟩,⟨(R Z429 u11 11),Z1511,(R (R (R Z2698 u115 115) u120 120) u124 124),Z3950⟩,⟨Z651,(R Z1735 u50 50),(R u64 Z3279 64),(R Z4063 u91 91)⟩,⟨Z897,(R u37 Z1960 37),Z3569,Z897⟩⟩,⟨⟨Z173,Z1200,Z2374,Z3858⟩,⟨Z478,Z1537,Z2806,Z3981⟩,⟨Z715,Z1798,Z3372,(R Z4084 u107 107)⟩,⟨Z956,Z2044,Z3618,Z956⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1053 21),Z2161,Z3666⟩,⟨Z284,(R Z1311 u28 28),(R (R u112 Z2487 112) u128 128),(R Z3914 u120 120)⟩,⟨Z539,Z1582,(R u57 Z2925 57),Z4028⟩,⟨Z783,(R u37 Z1875 37),Z3458,(R Z4120 u120 120)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1106 85),Z2276,Z3745⟩,⟨Z370,(R u21 Z1456 21),Z2647,Z3935⟩,⟨(R Z612 u92 92),(R (R Z1658 u92 92) u128 128),Z3158,Z4048⟩,⟨Z817,(R u37 Z1911 37),Z3515,(R Z4156 u124 124)⟩⟩,⟨⟨Z141,(R u85 Z1169 85),(R Z2353 u48 48),Z3791⟩,⟨Z459,Z1518,(R u37 (R u21 Z2720 21) 37),Z3956⟩,⟨(R Z669 u69 69),Z1753,Z3318,Z4068⟩,⟨(R u114 Z924 114),Z1983,Z3577,(R u114 Z924 114)⟩⟩,⟨⟨Z177,Z1213,Z2395,Z3864⟩,⟨Z489,Z1541,(R Z2832 u63 63),Z3989⟩,⟨Z723,Z1819,Z3401,(R Z4095 u120 120)⟩,⟨Z989,(R u112 Z2052 112),Z3637,Z989⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1066 85),(R (R Z2168 u105 105) u122 122),Z3689⟩,⟨Z305,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u114 Z2586 114),Z3920⟩,⟨(R (R Z563 u91 91) u107 107),(R u127 Z1589 127),(R (R u57 Z2929 57) u59 59),(R Z4034 u91 91)⟩,⟨Z794,(R u37 (R Z1888 u5 5) 37),Z3488,(R Z4127 u107 107)⟩⟩,⟨⟨Z87,(R u85 Z1112 85),(R u37 Z2290 37),Z3754⟩,⟨Z379,(R u85 Z1481 85),Z2655,Z3940⟩,⟨Z618,(R u37 (R u1 Z1677 1) 37),Z3183,(R Z4053 u91 91)⟩,⟨(R u112 Z822 112),(R u101 Z1933 101),Z3522,(R (R Z4162 u120 120) u124 124)⟩⟩,⟨⟨Z155,Z1188,Z2362,Z3822⟩,⟨Z466,Z1523,Z2767,Z3964⟩,⟨Z694,Z1765,Z3323,Z4074⟩,⟨(R Z930 u81 81),(R u101 Z1996 101),Z3601,(R Z930 u81 81)⟩⟩,⟨⟨Z182,Z1222,(R u112 Z2412 112),Z3871⟩,⟨Z496,Z1545,(R u64 Z2867 64),Z4006⟩,⟨Z740,(R Z1843 u44 44),Z3412,Z4099⟩,⟨(R Z1013 u28 28),(R u57 Z2070 57),Z3645,(R Z1013 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1078 21),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3715⟩,⟨Z331,(R (R Z1340 u92 92) u122 122),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3925⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z1609,(R u57 Z2952 57),Z4038⟩,⟨Z806,(R u101 Z1894 101),Z3495,(R Z4131 u107 107)⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1140 21),(R u101 Z2317 101),Z3763⟩,⟨Z404,Z1501,Z2665,(R Z3945 u91 91)⟩,⟨(R Z642 u5 5),Z1712,(R (R Z3210 u122 122) u128 128),(R Z4059 u91 91)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1940 101),Z3545,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨Z159,Z1195,(R u112 Z2369 112),Z3830⟩,⟨Z473,Z1530,(R u114 Z2797 114),Z3975⟩,⟨Z700,Z1782,Z3337,Z4079⟩,⟨Z944,Z2023,Z3612,Z944⟩⟩,⟨⟨Z186,(R u57 Z1242 57),(R u127 Z2424 127),Z3875⟩,⟨Z500,Z1551,(R u64 Z2874 64),Z4017⟩,⟨Z774,Z1863,Z3433,Z4108⟩,⟨(R Z1036 u92 92),Z2117,Z3652,(R Z1036 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1044 21),(R Z2141 u44 44),Z3661⟩,⟨Z261,Z1288,(R (R u112 Z2484 112) u128 128),Z3907⟩,⟨Z505,Z1565,(R u57 Z2918 57),Z4023⟩,⟨Z779,Z1868,Z3451,(R Z4117 u115 115)⟩⟩,⟨⟨(R u1 Z44 1),Z1102,Z2264,Z3724⟩,⟨Z343,(R (R Z1367 u11 11) u59 59),(R Z2616 u59 59),(R Z3930 u107 107)⟩,⟨Z602,(R (R Z1655 u92 92) u128 128),(R u57 Z3112 57),Z4045⟩,⟨(R u112 Z813 112),(R u37 Z1906 37),Z3508,(R Z4152 u115 115)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1158 85),Z2346,Z3774⟩,⟨(R u65 Z434 65),Z1512,(R u37 (R u21 Z2710 21) 37),(R Z3951 u107 107)⟩,⟨(R Z665 u69 69),Z1749,(R u64 Z3282 64),Z4065⟩,⟨(R Z906 u50 50),(R u37 Z1969 37),Z3570,(R Z906 u50 50)⟩⟩,⟨⟨Z174,Z1201,Z2375,Z3859⟩,⟨Z479,Z1538,Z2812,Z3983⟩,⟨Z718,(R (R Z1812 u107 107) u115 115),Z3384,(R Z4089 u115 115)⟩,⟨Z959,(R u112 Z2046 112),Z3619,Z959⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1057 21),(R (R Z2164 u105 105) u122 122),Z3668⟩,⟨Z287,(R Z1312 u28 28),(R Z2511 u50 50),(R Z3915 u124 124)⟩,⟨Z543,(R u127 Z1583 127),(R u57 Z2926 57),(R Z4030 u120 120)⟩,⟨Z785,(R u37 Z1879 37),Z3467,(R Z4121 u124 124)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1107 85),(R u37 Z2278 37),Z3746⟩,⟨Z376,(R u21 Z1461 21),Z2652,(R Z3936 u120 120)⟩,⟨(R Z614 u92 92),Z1659,(R u64 Z3162 64),(R Z4050 u91 91)⟩,⟨(R u112 Z818 112),(R u37 Z1912 37),Z3517,(R Z4157 u124 124)⟩⟩,⟨⟨Z149,(R u85 Z1171 85),(R u112 Z2356 112),Z3792⟩,⟨Z462,Z1519,(R u101 (R u85 Z2736 85) 101),(R Z3957 u120 120)⟩,⟨Z671,(R u114 Z1754 114),Z3319,(R Z4069 u107 107)⟩,⟨(R u114 Z925 114),(R u101 Z1986 101),Z3578,(R u114 Z925 114)⟩⟩,⟨⟨Z179,Z1214,Z2400,Z3866⟩,⟨Z491,Z1542,(R u127 Z2852 127),Z3995⟩,⟨Z724,Z1822,Z3407,(R Z4096 u120 120)⟩,⟨Z992,(R u112 Z2055 112),Z3641,Z992⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1068 85),(R Z2169 u122 122),Z3707⟩,⟨Z308,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3922⟩,⟨(R (R Z564 u91 91) u107 107),(R u127 Z1595 127),(R u57 Z2947 57),Z4035⟩,⟨(R Z800 u48 48),(R u101 Z1889 101),Z3489,(R Z4128 u107 107)⟩⟩,⟨⟨(R u1 Z91 1),Z1129,Z2299,Z3755⟩,⟨Z400,(R u85 Z1487 85),Z2656,Z3941⟩,⟨Z619,(R u37 (R u1 Z1678 1) 37),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4054 u91 91)⟩,⟨(R u112 Z823 112),(R u101 Z1934 101),Z3524,(R Z4163 u120 120)⟩⟩,⟨⟨Z156,Z1189,(R u112 Z2366 112),Z3823⟩,⟨Z469,Z1524,Z2768,(R Z3965 u91 91)⟩,⟨Z695,Z1770,Z3325,(R Z4075 u120 120)⟩,⟨Z936,(R u101 Z2000 101),Z3602,Z936⟩⟩,⟨⟨Z183,Z1225,(R u127 (R u112 Z2416 112) 127),Z3872⟩,⟨Z497,Z1546,(R u64 Z2868 64),(R Z4009 u120 120)⟩,⟨Z744,(R Z1844 u44 44),Z3413,Z4100⟩,⟨(R Z1014 u28 28),(R u57 Z2074 57),Z3647,(R Z1014 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1080 21),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3716⟩,⟨Z332,(R (R Z1363 u28 28) u59 59),(R (R u114 Z2593 114) u122 122),Z3926⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),(R u64 Z1610 64),(R u57 Z2953 57),Z4039⟩,⟨(R u112 Z807 112),(R u101 Z1895 101),Z3496,(R Z4148 u115 115)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1142 21),(R (R Z2325 u105 105) u125 125),Z3765⟩,⟨Z405,Z1503,Z2666,Z3946⟩,⟨Z645,Z1723,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z4060 u91 91)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1941 101),Z3559,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨Z160,Z1196,(R u112 Z2370 112),Z3833⟩,⟨Z474,Z1532,(R u114 Z2798 114),(R Z3977 u120 120)⟩,⟨Z703,Z1785,Z3339,Z4081⟩,⟨Z945,Z2030,Z3613,Z945⟩⟩,⟨⟨Z187,(R u57 Z1245 57),(R u127 Z2428 127),Z3879⟩,⟨Z501,Z1553,(R u64 Z2877 64),(R Z4018 u91 91)⟩,⟨Z775,Z1864,Z3436,(R Z4110 u120 120)⟩,⟨(R Z1037 u92 92),Z2135,Z3653,(R Z1037 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1046 21),Z2142,Z3663⟩,⟨Z262,(R Z1309 u28 28),(R (R u112 Z2485 112) u128 128),(R Z3908 u107 107)⟩,⟨Z506,Z1570,(R u57 Z2923 57),(R Z4024 u107 107)⟩,⟨Z780,Z1870,Z3452,Z4118⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1103 85),(R u112 Z2267 112),Z3733⟩,⟨(R Z352 u69 69),(R u21 Z1449 21),(R Z2618 u59 59),(R Z3933 u115 115)⟩,⟨Z604,(R Z1656 u128 128),(R u57 Z3124 57),(R Z4046 u120 120)⟩,⟨Z815,(R u37 Z1907 37),Z3509,(R Z4154 u120 120)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1159 85),Z2347,Z3784⟩,⟨(R u65 Z437 65),Z1514,(R u37 (R u21 Z2716 21) 37),(R Z3954 u115 115)⟩,⟨(R Z666 u69 69),(R u114 Z1750 114),(R u64 (R (R Z3287 u48 48) u63 63) 64),Z4066⟩,⟨(R Z908 u50 50),(R u37 Z1972 37),Z3572,(R Z908 u50 50)⟩⟩,⟨⟨Z175,Z1202,Z2380,Z3862⟩,⟨Z480,Z1539,Z2813,(R Z3985 u91 91)⟩,⟨Z719,(R (R Z1817 u107 107) u115 115),Z3395,Z4091⟩,⟨Z962,(R u112 Z2048 112),Z3620,Z962⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 (R Z1059 u5 5) 21),(R (R Z2166 u105 105) u122 122),Z3670⟩,⟨Z288,(R Z1314 u28 28),(R u114 Z2579 114),Z3916⟩,⟨(R (R Z561 u91 91) u107 107),Z1587,(R u57 Z2927 57),(R Z4031 u124 124)⟩,⟨Z788,(R u37 Z1882 37),Z3469,Z4122⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1109 85),(R u37 Z2284 37),Z3749⟩,⟨Z377,(R u21 Z1462 21),Z2653,(R Z3937 u124 124)⟩,⟨(R Z616 u92 92),(R u37 (R u1 Z1666 1) 37),Z3168,(R Z4051 u91 91)⟩,⟨(R u112 Z819 112),(R u37 Z1913 37),Z3519,Z4158⟩⟩,⟨⟨Z150,Z1182,(R u112 Z2358 112),Z3813⟩,⟨Z463,Z1520,(R u101 (R u85 Z2742 85) 101),(R Z3958 u124 124)⟩,⟨Z681,(R u114 Z1755 114),Z3321,(R Z4072 u115 115)⟩,⟨(R u114 Z927 114),(R u101 Z1987 101),Z3579,(R u114 Z927 114)⟩⟩,⟨⟨Z180,Z1216,(R (R Z2406 u48 48) u63 63),Z3868⟩,⟨Z492,Z1543,(R (R Z2855 u115 115) u120 120),(R Z3997 u107 107)⟩,⟨Z727,(R Z1839 u44 44),Z3408,(R Z4097 u124 124)⟩,⟨(R Z1010 u28 28),(R Z2060 u120 120),Z3642,(R Z1010 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2191 u44 44) u59 59),Z3708⟩,⟨Z309,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3923⟩,⟨Z565,(R u127 Z1599 127),(R u57 Z2949 57),Z4036⟩,⟨(R Z801 u48 48),(R u101 Z1890 101),Z3491,(R (R Z4129 u107 107) u120 120)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1130 21),(R u101 Z2304 101),Z3756⟩,⟨Z401,(R (R Z1496 u89 89) u125 125),Z2657,Z3943⟩,⟨Z621,(R u101 (R u65 Z1692 65) 101),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z4055 u91 91) u107 107)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1936 101),Z3525,(R Z4165 u124 124)⟩⟩,⟨⟨Z157,Z1193,(R u112 Z2367 112),Z3825⟩,⟨Z471,Z1527,(R Z2776 u50 50),Z3966⟩,⟨Z697,Z1773,Z3327,(R Z4076 u124 124)⟩,⟨Z941,Z2009,Z3603,Z941⟩⟩,⟨⟨Z184,(R Z1231 u120 120),(R u112 Z2417 112),Z3873⟩,⟨Z498,Z1547,(R u64 Z2870 64),(R Z4011 u124 124)⟩,⟨(R Z747 u11 11),Z1854,Z3415,(R Z4104 u107 107)⟩,⟨(R Z1015 u28 28),(R u57 Z2076 57),Z3649,(R Z1015 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1081 21),(R (R Z2196 u11 11) u59 59),Z3718⟩,⟨Z333,(R (R (R Z1364 u11 11) u28 28) u59 59),Z2604,Z3927⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),(R Z1627 u28 28),(R u57 Z2956 57),(R Z4040 u107 107)⟩,⟨Z809,(R u101 Z1898 101),Z3500,(R Z4149 u115 115)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1144 21),Z2329,Z3767⟩,⟨Z406,Z1506,Z2667,Z3947⟩,⟨Z647,Z1727,(R u64 Z3275 64),(R (R Z4061 u91 91) u120 120)⟩,⟨Z883,Z1957,Z3563,Z883⟩⟩,⟨⟨Z161,Z1197,(R u112 Z2371 112),Z3835⟩,⟨Z475,Z1533,Z2799,(R Z3978 u124 124)⟩,⟨Z704,Z1787,Z3341,Z4082⟩,⟨Z946,(R Z2035 u48 48),Z3614,Z946⟩⟩,⟨⟨Z188,(R u57 Z1248 57),(R u112 Z2476 112),Z3881⟩,⟨Z502,Z1554,Z2882,Z4019⟩,⟨Z776,Z1865,Z3437,(R Z4111 u124 124)⟩,⟨Z1038,(R Z2138 u44 44),Z3656,Z1038⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
