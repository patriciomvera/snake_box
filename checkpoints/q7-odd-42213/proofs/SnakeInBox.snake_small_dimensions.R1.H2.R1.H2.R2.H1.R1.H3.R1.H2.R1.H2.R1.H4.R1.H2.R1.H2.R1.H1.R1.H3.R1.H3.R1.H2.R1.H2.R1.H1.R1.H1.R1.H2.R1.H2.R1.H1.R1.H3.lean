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
private def s2613616 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375433) (lf 57349) (lf 57349)) (lf 7084274890716363292816) (lf 1614019) (lf 1892455)) (node (node (lf 6198790635083801870468) (lf 3342721) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1925295) (lf 876621) (lf 111225344864161882050265136)) (node (node (lf 99516339626131) (lf 138549069316126) (lf 99516339626131) (lf 99516339626131)) (lf 3959873587) (lf 14295916691) (lf 8389615677)) (node (node (lf 51131384602653) (lf 13422362691) (lf 51131384602653) (lf 51131384602653)) (lf 106115557187741) (lf 51133398294557) (lf 3522845))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (lf 12148121765) (lf 7822338331541218279556) (lf 66528037642343)) (node (node (lf 87420906365063) (lf 10200834072) (lf 87420906365063) (lf 87420906365063)) (lf 12684992653) (lf 6241755205) (lf 2056403)) (node (node (lf 7822230218758660702340) (lf 105564391079976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11363716796102272647188) (lf 972894631594852500) (lf 137455464071358)) (node (node (lf 2214846491) (lf 117661166649416) (lf 2214846491) (lf 2214846491)) (lf 9298023808194401632412) (lf 139103053717709) (lf 3326247))) (node (node (node (lf 319495) (lf 3162467) (lf 319495) (lf 319495)) (lf 127005338443943) (lf 127008023109831) (lf 16712016041)) (node (node (lf 6493974569610265067656) (lf 86871887822876) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702671) (lf 5436465223) (lf 7986798679)) (node (node (lf 10256632915856673882118) (lf 109963242962996) (lf 10256632915856673882118) (lf 10256632915856673882118)) (lf 135252212596902) (lf 14564384969) (lf 3318163)) (node (node (lf 18144022470673) (lf 14362214486) (lf 18144022470673) (lf 18144022470673)) (lf 12953575607) (lf 14966972575) (lf 3309875))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 40134926082057) (lf 40134926082057)) (lf 97318121824393) (lf 114912455614661) (lf 15906480301)) (node (node (lf 1220629) (lf 138548935098396) (lf 1220629) (lf 1220629)) (lf 35737416572945) (lf 16040714383) (lf 16712122600)) (node (node (lf 10404369013426501148690) (lf 12214689846) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1548349) (lf 1794139) (lf 3178773)) (node (lf 10805829789) (lf 4362575921) (lf 999920078052524192) (lf 3244351)))) (node (node (node (node (lf 155655) (lf 3162443) (lf 155655) (lf 155655)) (lf 811043) (lf 46734412161093) (lf 108203214782563847118798918)) (node (node (lf 9887797121271134789636) (lf 92368640737296) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4094042157) (lf 12175328519692063703106) (lf 974931)) (node (node (lf 99516339658901) (lf 12885426211) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 8043744303020015894674) (lf 114852565098911132447113276)) (node (node (lf 85837127663781805736280084) (lf 14362001475) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021021) (lf 12839492372788972978204) (lf 3244321))) (node (node (node (lf 9463472261) (lf 3473751) (lf 9463472261) (lf 9463472261)) (lf 1368103) (lf 56630687899719) (lf 66527500754985)) (node (node (lf 96217938911367) (lf 105563317338136) (lf 96217938911367) (lf 96217938911367)) (lf 1433647) (lf 14027432133) (lf 1728691)) (node (node (lf 5838675987) (lf 116559507521576) (lf 5838675987) (lf 5838675987)) (lf 103366241173652) (lf 6376054855) (lf 8389599345)) (node (node (lf 6375596059) (lf 13422690376) (lf 6375596059) (lf 6375596059)) (lf 35738356244511) (lf 9298154428528259072156) (lf 3506473))) (node (node (node (lf 13355786375) (lf 3359079) (lf 13355786375) (lf 13355786375)) (lf 127005875364007) (lf 7896134315035445444742) (lf 893035)) (node (node (lf 7674638256168252833928) (lf 100066027552796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 5302181903) (lf 16712130791)) (node (node (lf 1261025489527668744) (lf 12080472116) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4228358203) (lf 119311441666201) (lf 3547567)) (node (node (lf 35736342749201) (lf 15435956326) (lf 35736342749201) (lf 35736342749201)) (lf 105015911309471) (lf 14967038159) (lf 3506485))) (node (node (node (lf 110510650499207) (lf 3506553) (lf 110510650499207) (lf 110510650499207)) (lf 1044931881915957384) (lf 114912455614601) (lf 62129856897103)) (node (node (lf 15944596496389) (lf 100066161770526) (lf 15944596496389) (lf 15944596496389)) (lf 97318524493969) (lf 14027448521) (lf 8389615707)) (node (node (lf 120407060603027) (lf 138550679928886) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860085) (lf 6376087635) (lf 3227927)) (node (lf 106113677910161) (lf 106115691421857) (lf 120960776274080) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 1597573) (lf 1597573)) (lf 10773096719422698307588) (lf 13758963909) (lf 131407277777095)) (node (node (lf 95118293082253) (lf 109960827043856) (lf 95118293082253) (lf 95118293082253)) (lf 90673421238059478307602444) (lf 1695939) (lf 811059)) (node (node (lf 117110136316053) (lf 14362001443) (lf 117110136316053) (lf 117110136316053)) (lf 837769598330101906) (lf 12544200348022960848916) (lf 139105000063164)) (node (node (lf 103914654638235) (lf 1925187) (lf 103914654638235) (lf 103914654638235)) (lf 106115557073053) (lf 139103053766869) (lf 3260709))) (node (node (node (lf 11074117765) (lf 3244381) (lf 11074117765) (lf 11074117765)) (lf 56628540153895) (lf 98530627489893313900199942) (lf 62129453998121)) (node (node (lf 927837191354310790) (lf 116558433779736) (lf 927837191354310790) (lf 927837191354310790)) (lf 3154436111) (lf 14832738501) (lf 8121131061)) (node (node (lf 3691192327) (lf 15771959336) (lf 3691192327) (lf 3691192327)) (lf 1499191) (lf 1108007568621101266) (lf 211114554949696)) (node (node (lf 86441664369572614550798350) (lf 126458065109076) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 11732417495893935570990) (lf 1576312102422429726) (lf 3244331))) (node (node (node (lf 891803995215036551) (lf 3342701) (lf 891803995215036551) (lf 891803995215036551)) (lf 1384489) (lf 44535120453701) (lf 1941739)) (node (node (lf 417811) (lf 109961632350236) (lf 417811) (lf 417811)) (lf 8781505959783715618958) (lf 14966989007) (lf 2023639)) (node (node (lf 972865490711117960) (lf 138550545711156) (lf 972865490711117960) (lf 972865490711117960)) (lf 3959840795) (lf 14564368537) (lf 3326217)) (node (node (lf 35736342700049) (lf 1925232) (lf 35736342700049) (lf 35736342700049)) (lf 12819292335) (lf 14967087321) (lf 3359035))) (node (node (node (lf 84122371432581) (lf 3219847) (lf 84122371432581) (lf 84122371432581)) (lf 876589) (lf 8560262142083443769540) (lf 13503516619794991923246)) (node (node (lf 46732801155093) (lf 109961766567966) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766673) (lf 14027399313) (lf 2072827)) (node (node (lf 837756402579759250) (lf 116561118134336) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311925) (lf 14967087323) (lf 3408153)) (node (lf 10805813401) (lf 869299194305052832) (lf 15906709731) (lf 3178821)))) (node (node (node (node (lf 106662426886276) (lf 3375445) (lf 106662426886276) (lf 106662426886276)) (lf 99517145063557) (lf 14295867589) (lf 9076870068535266394278)) (node (node (lf 918828892453707908) (lf 136349106503696) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906250925) (lf 1053962173398220994) (lf 2023651)) (node (node (lf 117110136283269) (lf 16643981347) (lf 117110136283269) (lf 117110136283269)) (lf 33538661720085) (lf 121510330785941) (lf 16846282943)) (node (node (lf 8117414157133615939732) (lf 16644595832) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905971885) (lf 14832803997) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3211615) (lf 13221798021) (lf 13221798021)) (lf 88859811120682653817520134) (lf 113812943986823) (lf 15638257833)) (node (node (lf 82209907356971112272592904) (lf 15771828248) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 7449468943) (lf 14832738445) (lf 2023543)) (node (node (lf 5838921747) (lf 100067638165556) (lf 5838921747) (lf 5838921747)) (lf 11437512784544503578662) (lf 14564384981) (lf 3227907)) (node (node (lf 8191210140627843104910) (lf 138552693194836) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115691405471) (lf 14967038159) (lf 3391789))) (node (node (node (lf 22541666164741) (lf 3482023) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331929636) (lf 12101424440460528091144) (lf 13429734148749316948012)) (node (node (lf 14161191059) (lf 10469859356) (lf 14161191059) (lf 14161191059)) (lf 62125695688745) (lf 16040714439) (lf 16577650871)) (node (node (lf 972865490711117960) (lf 109963377180726) (lf 972865490711117960) (lf 972865490711117960)) (lf 12685107355) (lf 16711885001) (lf 3244303)) (node (node (lf 10625612834976674545680) (lf 16913358972) (lf 10625612834976674545680) (lf 10625612834976674545680)) (lf 1581121) (lf 14832836817) (lf 3309885))) (node (node (node (lf 110512261111941) (lf 3391869) (lf 110512261111941) (lf 110512261111941)) (lf 10994736881380318609442) (lf 8560262142083443769480) (lf 1076488969238724782)) (node (node (lf 83417800140907063963435012) (lf 10604077086) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1466419) (lf 6107603027) (lf 2056379)) (node (node (lf 981886983952621714) (lf 15772155968) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570810909) (lf 16846119067) (lf 3522841)) (node (lf 106113677861009) (lf 565315) (lf 129757943185572) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (lf 303139) (lf 1630403) (lf 61029808365639)) (node (node (lf 7379382255801213173892) (lf 83572547584016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128655344124076) (lf 745551) (lf 958563)) (node (node (lf 117108525670547) (lf 11274616867) (lf 117108525670547) (lf 117108525670547)) (lf 92484965266054652776169490) (lf 14698602707) (lf 68727731888189)) (node (node (lf 51129237020685) (lf 13423370312) (lf 51129237020685) (lf 51129237020685)) (lf 139101174472891) (lf 68725718556749) (lf 3522847))) (node (node (node (lf 2483200005) (lf 3539285) (lf 2483200005) (lf 2483200005)) (lf 11611185285) (lf 1630279) (lf 62129454243913)) (node (node (lf 96216999387271) (lf 92369177608216) (lf 96216999387271) (lf 96216999387271)) (lf 15906349229) (lf 7315497029) (lf 2056371)) (node (node (lf 7822230220957683957892) (lf 11274838056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363716799950764670996) (lf 990909030104334484) (lf 137454927200446)) (node (node (lf 6375612447) (lf 126457259802696) (lf 6375612447) (lf 6375612447)) (lf 9298010295745849426076) (lf 121510330736797) (lf 3375401))) (node (node (node (lf 581639) (lf 3228003) (lf 581639) (lf 581639)) (lf 100616656707719) (lf 118211393151111) (lf 15638012073)) (node (node (lf 7674566190327676371080) (lf 10469269532) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040468655) (lf 6376005711) (lf 7986798647)) (node (node (lf 1253401) (lf 116560312827956) (lf 1253401) (lf 1253401)) (lf 135252682399910) (lf 16711885015) (lf 3326211)) (node (node (lf 35736342749213) (lf 136353804124246) (lf 35736342749213) (lf 35736342749213)) (lf 106115691307167) (lf 1826975) (lf 3375413))) (node (node (node (lf 79790579942186610048679940) (lf 3408249) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 792726454291169416) (lf 119310502125765) (lf 139104127393965)) (node (node (lf 46730922074131) (lf 10603487262) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446953) (lf 1712209) (lf 16712122584)) (node (node (lf 87421711769747) (lf 15772074038) (lf 87421711769747) (lf 87421711769747)) (lf 35738222026805) (lf 6376104027) (lf 3277077)) (node (lf 88521357598865) (lf 4362477601) (lf 122060556402848) (lf 3277119)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351717) (lf 46734143692805) (lf 108203214782563847118798886)) (node (node (lf 86321394720901) (lf 98965710602256) (lf 86321394720901) (lf 86321394720901)) (lf 4094009381) (lf 1695949) (lf 974899)) (node (node (lf 117108525703317) (lf 1597475) (lf 117108525703317) (lf 117108525703317)) (lf 12550856883) (lf 1744981) (lf 139105067180221)) (node (node (lf 85837127663781805736280076) (lf 14362894422) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115557138605) (lf 14832853205) (lf 3326241))) (node (node (node (lf 10000343173) (lf 3539287) (lf 10000343173) (lf 10000343173)) (lf 30239724216359) (lf 47833655336967) (lf 57731273269289)) (node (node (lf 113810124955783) (lf 10201096216) (lf 113810124955783) (lf 113810124955783)) (lf 3288719399) (lf 14832771277) (lf 1126035161941164210)) (node (node (lf 2080579591) (lf 117659019165736) (lf 2080579591) (lf 2080579591)) (lf 99517749035156) (lf 12618104422856248672326) (lf 8389599297)) (node (node (lf 4228112399) (lf 136352864600136) (lf 4228112399) (lf 4228112399)) (lf 35738356211759) (lf 1826911) (lf 3522857))) (node (node (node (lf 11208351879) (lf 3408231) (lf 11208351879) (lf 11208351879)) (lf 127005875298439) (lf 8486430125394151096454) (lf 909419)) (node (node (lf 1204243) (lf 105563585773596) (lf 1204243) (lf 1204243)) (lf 12819226767) (lf 7449862223) (lf 16712130775)) (node (node (lf 88520954912905) (lf 15772057652) (lf 88520954912905) (lf 88520954912905)) (lf 4094124083) (lf 136903762043033) (lf 3383707)) (node (node (lf 18143888220177) (lf 136354877866086) (lf 18143888220177) (lf 18143888220177)) (lf 12819325111) (lf 122609976598687) (lf 3522869))) (node (node (node (lf 92919001325703) (lf 3539321) (lf 92919001325703) (lf 92919001325703)) (lf 1044931881915941000) (lf 128107668971721) (lf 62129856897071)) (node (node (lf 29139004497941) (lf 105563719991326) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783057) (lf 14027448465) (lf 8389615675)) (node (node (lf 120409073885339) (lf 12885450816) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860061) (lf 8255168603) (lf 3277079)) (node (lf 10805829777) (lf 869299194305052832) (lf 1859683) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (lf 10773132750418740527108) (lf 14295834821) (lf 131407277777063)) (node (node (lf 112710479126669) (lf 116557896908816) (lf 112710479126669) (lf 112710479126669)) (lf 11879686309) (lf 1794255) (lf 679987)) (node (node (lf 99516339626117) (lf 15435874339) (lf 99516339626117) (lf 99516339626117)) (lf 1482805) (lf 12544308438262509879316) (lf 139104999932092)) (node (node (lf 86322065875085) (lf 917571) (lf 86322065875085) (lf 86322065875085)) (lf 139101174472877) (lf 121510733455517) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3277149) (lf 13221601413) (lf 13221601413)) (lf 56627600613383) (lf 98531217785703672605851654) (lf 66527500509225)) (node (node (lf 1187857) (lf 117657945423896) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 15906480325) (lf 8389566549)) (node (node (lf 5838675975) (lf 11275206696) (lf 5838675975) (lf 5838675975)) (lf 4228309043) (lf 1108004270019068102) (lf 3162371)) (node (node (lf 855771900802187406) (lf 15772319828) (lf 855771900802187406) (lf 855771900802187406)) (lf 11732417495893935505438) (lf 14967070935) (lf 3260715))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (lf 26940786663461) (lf 40136939708425) (lf 1958123)) (node (node (lf 679955) (lf 116558702215196) (lf 679955) (lf 679955)) (lf 1450033) (lf 16040730831) (lf 2023607)) (node (node (lf 118757994471572) (lf 105565330604086) (lf 118757994471572) (lf 118757994471572)) (lf 8254873627) (lf 136903762026697) (lf 3178765)) (node (node (lf 10625612834976808796184) (lf 16643981419) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 12819292319) (lf 14967087313) (lf 3522875))) (node (node (node (lf 92918464454789) (lf 3277179) (lf 92918464454789) (lf 92918464454789)) (lf 483375) (lf 7969930299079227113608) (lf 16040911055)) (node (node (lf 46731190509573) (lf 116558836432926) (lf 46731190509573) (lf 46731190509573)) (lf 106114751733905) (lf 941365585509941392) (lf 16980599003)) (node (node (lf 981871590655615122) (lf 117660629778496) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738221912093) (lf 14832853147) (lf 3424537)) (node (lf 106113677893777) (lf 106115624206496) (lf 15906709701) (lf 3260741)))) (node (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (lf 12148088997) (lf 117111747289221) (lf 9076843046387410583718)) (node (node (lf 17043571204103) (lf 138548129792016) (lf 17043571204103) (lf 17043571204103)) (lf 12684992677) (lf 1679437) (lf 2023635)) (node (node (lf 6641530511650192507012) (lf 16912449571) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363464594523139899412) (lf 117112149942421) (lf 16040845503)) (node (node (lf 8117414157133615939724) (lf 16912449603) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100905971869) (lf 16980353229) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88859811120685952352403462) (lf 127008023060679) (lf 136904835915945)) (node (node (lf 82209907429028706310520840) (lf 10201464856) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 91277957943850287122137102) (lf 15906480269) (lf 8121147495)) (node (node (lf 5838725127) (lf 105565196386356) (lf 5838725127) (lf 5838725127)) (lf 104465887019174) (lf 119311441764553) (lf 3252619)) (node (node (lf 999903581619609742) (lf 126458199326806) (lf 999903581619609742) (lf 999903581619609742)) (lf 12953575611) (lf 1827031) (lf 3522861))) (node (node (node (lf 22541666230281) (lf 3359091) (lf 22541666230281) (lf 22541666230281)) (lf 10920940888539839889416) (lf 12101532526851584983048) (lf 13429788191944845393964)) (node (node (lf 12013756563) (lf 15771861020) (lf 12013756563) (lf 12013756563)) (lf 35737416605737) (lf 13893165199) (lf 2039929)) (node (node (lf 32437673631771) (lf 116560447045686) (lf 32437673631771) (lf 32437673631771)) (lf 12819325083) (lf 14564270233) (lf 3326223)) (node (node (lf 88521357631641) (lf 16643981424) (lf 88521357631641) (lf 88521357631641)) (lf 35738356260897) (lf 14832836769) (lf 3326269))) (node (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (lf 1433773) (lf 8560262142083443753096) (lf 7584211025)) (node (node (lf 86321931657363) (lf 15771877406) (lf 86321931657363) (lf 86321931657363)) (lf 3691421747) (lf 5704933395) (lf 16846119099)) (node (node (lf 1286173) (lf 12885819456) (lf 1286173) (lf 1286173)) (lf 68723570745373) (lf 9224371956933029675162) (lf 3244315)) (node (lf 10805780625) (lf 581699) (lf 127558517031076) (lf 3211591))))) (node (node (node (node (node (lf 286725) (lf 3490121) (lf 286725) (lf 286725)) (lf 319523) (lf 1728707) (lf 56631493189671)) (node (node (lf 7379454313395251101828) (lf 85771570872336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1417261) (lf 745539) (lf 958547)) (node (node (lf 117110136283283) (lf 12080021539) (lf 117110136283283) (lf 117110136283283)) (lf 12282405043) (lf 14430134419) (lf 8389501021)) (node (node (lf 51131384569877) (lf 14227767363) (lf 51131384569877) (lf 51131384569877)) (lf 103916399665309) (lf 51132995575837) (lf 3178785))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (lf 12148056197) (lf 47834058006599) (lf 62129454243881)) (node (node (lf 96217938927759) (lf 98966247473176) (lf 96217938927759) (lf 96217938927759)) (lf 15906218125) (lf 5167947789) (lf 1859795)) (node (node (lf 7822230220957885309060) (lf 13087604776) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103915996881045) (lf 990910679573102740) (lf 135255903944894)) (node (node (lf 2080595983) (lf 13422649416) (lf 2080595983) (lf 2080595983)) (lf 1564735) (lf 139103053717661) (lf 3408169))) (node (node (node (lf 4765048839) (lf 3309923) (lf 4765048839) (lf 4765048839)) (lf 127005875314855) (lf 127008023044231) (lf 136904835670185)) (node (node (lf 7674638256168252850316) (lf 92369446043676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226791) (lf 6375989319) (lf 7986667575)) (node (node (lf 2214797333) (lf 117659824472116) (lf 2214797333) (lf 2214797333)) (lf 1107989974220161190) (lf 14564384921) (lf 3350935)) (node (node (lf 18144022437905) (lf 138552827412566) (lf 18144022437905) (lf 18144022437905)) (lf 12953575599) (lf 14967070935) (lf 3391797))) (node (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1044931881915957412) (lf 110514274869385) (lf 1135037413930401964)) (node (node (lf 46731190509587) (lf 92369580261406) (lf 46731190509587) (lf 46731190509587)) (lf 62125695639569) (lf 62127843385361) (lf 16712007896)) (node (node (lf 102815008792731) (lf 12214730806) (lf 102815008792731) (lf 102815008792731)) (lf 35738222026781) (lf 8255152219) (lf 3293461)) (node (lf 106113677910169) (lf 11806208975238779502624) (lf 122060556337312) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (lf 29140078370853) (lf 11953832472922519257092) (lf 108203214755541699262988326)) (node (node (lf 95117487743109) (lf 100065222246416) (lf 95117487743109) (lf 95117487743109)) (lf 3020201997) (lf 1679555) (lf 1007715)) (node (node (lf 99516071190661) (lf 13422362659) (lf 99516071190661) (lf 99516071190661)) (lf 12282388627) (lf 51132995510293) (lf 139104127525053)) (node (node (lf 85837127663781805736230924) (lf 15435874371) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115557138589) (lf 16980353243) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3178845) (lf 11074084997) (lf 11074084997)) (lf 56628003282983) (lf 56629748359175) (lf 66528037642313)) (node (node (lf 113811198828687) (lf 13087473688) (lf 113811198828687) (lf 113811198828687)) (lf 4228259887) (lf 15906513101) (lf 8389599349)) (node (node (lf 3691241497) (lf 126455112319016) (lf 3691241497) (lf 3691241497)) (lf 846776247694688404) (lf 9076798002144061571270) (lf 8389533761)) (node (node (lf 6375596047) (lf 138551887888456) (lf 6375596047) (lf 6375596047)) (lf 35738356211743) (lf 52232909938719) (lf 3162411))) (node (node (node (lf 13355835527) (lf 3457383) (lf 13355835527) (lf 13355835527)) (lf 819750800968704134) (lf 8486466157489704943750) (lf 876643)) (node (node (lf 172051) (lf 10469531676) (lf 172051) (lf 172051)) (lf 16040583343) (lf 6375989263) (lf 16712130743)) (node (node (lf 119307817394325) (lf 12080513076) (lf 119307817394325) (lf 119307817394325)) (lf 8254890043) (lf 14564368585) (lf 3178761)) (node (node (lf 35736342732825) (lf 138553901154406) (lf 35736342732825) (lf 35736342732825)) (lf 12819325087) (lf 14967038111) (lf 3359031))) (node (node (node (lf 110511187370119) (lf 3162491) (lf 110511187370119) (lf 110511187370119)) (lf 385069) (lf 128107132035209) (lf 13503521126143666995278)) (node (node (lf 46731190542357) (lf 10603749406) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766697) (lf 14027432137) (lf 8255135803)) (node (node (lf 120407194820755) (lf 13087801408) (lf 120407194820755) (lf 120407194820755)) (lf 35738221977645) (lf 6376087579) (lf 3293463)) (node (lf 12953329823) (lf 106115624304816) (lf 13060772241828601151522) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 1597575) (lf 1597575)) (lf 99517413531813) (lf 117111478853765) (lf 131407143297191)) (node (node (lf 112711552868493) (lf 117657408552976) (lf 112711552868493) (lf 112711552868493)) (lf 12685025453) (lf 1925327) (lf 111830139851395718072385586)) (node (node (lf 117108525670533) (lf 1925155) (lf 117108525670533) (lf 117108525670533)) (lf 33538661834773) (lf 12544308434414017740820) (lf 1139548160517701820)) (node (node (lf 121506572230805) (lf 1597552) (lf 121506572230805) (lf 121506572230805)) (lf 139101174472861) (lf 14832804045) (lf 3326245))) (node (node (node (lf 11074183301) (lf 3293533) (lf 11074183301) (lf 11074183301)) (lf 56628540203047) (lf 118211393167559) (lf 16712016103)) (node (node (lf 44531361898505) (lf 126454038577176) (lf 44531361898505) (lf 44531361898505)) (lf 4228243471) (lf 13758931085) (lf 8389566517)) (node (node (lf 5838921753) (lf 136350717116456) (lf 5838921753) (lf 5838921753)) (lf 3691405351) (lf 1108007568621101254) (lf 3187075)) (node (node (lf 999887088878043278) (lf 14227996756) (lf 999887088878043278) (lf 999887088878043278)) (lf 11732412989545260630046) (lf 1827035) (lf 3309867))) (node (node (node (lf 22541666164743) (lf 3342703) (lf 22541666164743) (lf 22541666164743)) (lf 22542605918217) (lf 44535120453641) (lf 2056427)) (node (node (lf 10403094675) (lf 117658213859356) (lf 10403094675) (lf 10403094675)) (lf 35737416622121) (lf 14027448463) (lf 16577781975)) (node (node (lf 118757524668552) (lf 12214362166) (lf 118757524668552) (lf 118757524668552)) (lf 94905178124558541550665754) (lf 119311307448473) (lf 3244301)) (node (node (lf 10625612834976808796176) (lf 16644923512) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 12819226783) (lf 14967054545) (lf 3178813))) (node (node (node (lf 92919001325701) (lf 3309947) (lf 92919001325701) (lf 92919001325701)) (lf 483363) (lf 8560226109437932765320) (lf 16040911023)) (node (node (lf 46732801187861) (lf 117658348077086) (lf 46732801187861) (lf 46732801187861)) (lf 797232803100295312) (lf 1728595) (lf 16980598971)) (node (node (lf 981886983952629915) (lf 126456722931776) (lf 981886983952629915) (lf 981886983952629915)) (lf 33538661785629) (lf 14967070875) (lf 3473689)) (node (lf 10805813393) (lf 106115489988768) (lf 15906709669) (lf 3293509)))) (node (node (node (node (lf 1409359877) (lf 3424597) (lf 1409359877) (lf 1409359877)) (lf 11342749829) (lf 13758931077) (lf 9076870067985174806694)) (node (node (lf 9961593105863934074886) (lf 85772107743256) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11611185293) (lf 5436448837) (lf 2023603)) (node (node (lf 7822122132367603810436) (lf 98967321215016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363716799950764785700) (lf 990910679573217476) (lf 137455464202462)) (node (node (lf 8117414157133615890572) (lf 16913031292) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905906333) (lf 14832738461) (lf 3260711))) (node (node (node (lf 73735) (lf 3342687) (lf 73735) (lf 73735)) (lf 100617059377319) (lf 118210990497927) (lf 128108608430249)) (node (node (lf 82209907429036952849072140) (lf 136349643374616) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879702695) (lf 8707854109071898083468) (lf 8121147479)) (node (node (lf 5838921759) (lf 12080144436) (lf 5838921759) (lf 5838921759)) (lf 1107989974220161190) (lf 136903762043093) (lf 3260675)) (node (node (lf 1318945) (lf 14362173526) (lf 1318945) (lf 1318945)) (lf 106115691372719) (lf 14967038111) (lf 3522863))) (node (node (node (lf 40133852274697) (lf 3391859) (lf 40133852274697) (lf 40133852274697)) (lf 10920940892388331929608) (lf 12101532530700077023240) (lf 16980484301)) (node (node (lf 14161240211) (lf 10469900316) (lf 14161240211) (lf 14161240211)) (lf 26941055115281) (lf 16040845519) (lf 1693419988264583272)) (node (node (lf 50029859676187) (lf 117659958689846) (lf 50029859676187) (lf 50029859676187)) (lf 16845889723) (lf 16711884953) (lf 3457297)) (node (node (lf 88521357631633) (lf 16912449648) (lf 88521357631633) (lf 88521357631633)) (lf 4362592317) (lf 14832771233) (lf 3162431))) (node (node (node (lf 110511187435657) (lf 3441021) (lf 110511187435657) (lf 110511187435657)) (lf 1532077) (lf 647245) (lf 7584210993)) (node (node (lf 99516071190675) (lf 10604118046) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 14430150867) (lf 2072701)) (node (node (lf 51129237069845) (lf 136352327729216) (lf 51129237069845) (lf 51129237069845)) (lf 95509714830349899919622172) (lf 1810525) (lf 3440925)) (node (lf 12953329817) (lf 680003) (lf 129757540286628) (lf 3293511))))) (node (node (node (node (node (lf 548869) (lf 3539273) (lf 548869) (lf 548869)) (lf 417827) (lf 1613893) (lf 61029808136231)) (node (node (lf 9887797121270329483268) (lf 86871082516496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288703013) (lf 876635) (lf 958515)) (node (node (lf 86321931657349) (lf 12214255651) (lf 86321931657349) (lf 86321931657349)) (lf 12550840499) (lf 14698569875) (lf 8389369917)) (node (node (lf 85835946946058649289785356) (lf 14228676692) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139100906021045) (lf 68725718556701) (lf 3211553))) (node (node (node (lf 4630814725) (lf 3408215) (lf 4630814725) (lf 4630814725)) (lf 810742502202318980) (lf 56630151028807) (lf 66527500755017)) (node (node (lf 113810124972175) (lf 100065759117336) (lf 113810124972175) (lf 113810124972175)) (lf 8707709976289488437388) (lf 7315628109) (lf 1859763)) (node (node (lf 3691192339) (lf 109962437656616) (lf 3691192339) (lf 3691192339)) (lf 103366241173668) (lf 1761367) (lf 1126035162746568894)) (node (node (lf 4228112411) (lf 15772221512) (lf 4228112411) (lf 4228112411)) (lf 35738356244535) (lf 139103053652125) (lf 3457321))) (node (node (node (lf 11208302727) (lf 3342691) (lf 11208302727) (lf 11208302727)) (lf 127004935774343) (lf 8486466157489772093634) (lf 1117020816129196200)) (node (node (lf 7674638256168252850312) (lf 98966515908636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11745419407) (lf 7449731143) (lf 2040055)) (node (node (lf 1677893641) (lf 126455917625396) (lf 1677893641) (lf 1677893641)) (lf 1531963) (lf 136903762043081) (lf 3514795)) (node (node (lf 35736342749209) (lf 15435915366) (lf 35736342749209) (lf 35736342749209)) (lf 12953575583) (lf 14967070879) (lf 3473717))) (node (node (node (lf 84122371432583) (lf 3473785) (lf 84122371432583) (lf 84122371432583)) (lf 1044928033423917192) (lf 128107132035271) (lf 1957999)) (node (node (lf 46732801122323) (lf 98966650126366) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783081) (lf 12396716465226540220432) (lf 2056315)) (node (node (lf 120407194837147) (lf 136351656640566) (lf 120407194837147) (lf 120407194837147)) (lf 33539064504349) (lf 6241869851) (lf 3211543)) (node (lf 10805829785) (lf 106115691421873) (lf 122060287901856) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 1204357) (lf 1204357)) (lf 29139809902597) (lf 117111747322053) (lf 108203214782563847118569510)) (node (node (lf 112709673787525) (lf 105562780467216) (lf 112709673787525) (lf 112709673787525)) (lf 7315234853) (lf 1794253) (lf 811091)) (node (node (lf 117108257235077) (lf 14227767331) (lf 117108257235077) (lf 117108257235077)) (lf 12550824083) (lf 12544308438262509879364) (lf 139105000063196)) (node (node (lf 88521223397525) (lf 15436636262) (lf 88521223397525) (lf 88521223397525)) (lf 139101174472885) (lf 14832853149) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3195229) (lf 13221568645) (lf 13221568645)) (lf 30239321546759) (lf 56630687948871) (lf 66528037642281)) (node (node (lf 927837190414786694) (lf 109961363914776) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449485359) (lf 14027432077) (lf 8121131093)) (node (node (lf 5838725145) (lf 11275165736) (lf 5838725145) (lf 5838725145)) (lf 103366241058964) (lf 999917878962176198) (lf 8121098305)) (node (node (lf 6375858207) (lf 117661971955796) (lf 6375858207) (lf 6375858207)) (lf 35738356146207) (lf 52232641437727) (lf 3195179))) (node (node (node (lf 13356032135) (lf 3506535) (lf 13356032135) (lf 13356032135)) (lf 1035923583082487942) (lf 1646665) (lf 1007723)) (node (node (lf 3422724115) (lf 13087506460) (lf 3422724115) (lf 3422724115)) (lf 16040452239) (lf 14027448519) (lf 2023655)) (node (node (lf 87971199090824) (lf 136351522422836) (lf 87971199090824) (lf 87971199090824)) (lf 8254906427) (lf 16711885013) (lf 3211529)) (node (node (lf 35736342732817) (lf 917611) (lf 35736342732817) (lf 35736342732817)) (lf 105015642808479) (lf 14966972575) (lf 3522871))) (node (node (node (lf 110512261111943) (lf 3187075) (lf 110512261111943) (lf 110512261111943)) (lf 483373) (lf 128107668906121) (lf 13503521126143666798638)) (node (node (lf 46730922074117) (lf 13087522846) (lf 46730922074117) (lf 46730922074117)) (lf 97318390276241) (lf 14027432081) (lf 13946297033705294348346)) (node (node (lf 120409073901723) (lf 109964048269376) (lf 120409073901723) (lf 120409073901723)) (lf 35738221977629) (lf 8255135771) (lf 3375385)) (node (lf 106113677893785) (lf 106115624304800) (lf 1892579) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (lf 11611218085) (lf 13490495621) (lf 9076870068535266394310)) (node (node (lf 918828891648401540) (lf 9664593936) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686285) (lf 1794243) (lf 2056439)) (node (node (lf 117110136348821) (lf 917539) (lf 117110136348821) (lf 117110136348821)) (lf 29140480991253) (lf 12544308438262509764628) (lf 139104060407996)) (node (node (lf 8117288054694580748428) (lf 16643981379) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103915996946589) (lf 16980353237) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3342685) (lf 13221666949) (lf 13221666949)) (lf 56628540137479) (lf 127007486189767) (lf 15638257865)) (node (node (lf 82208726765350394861289480) (lf 10201423896) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7449600047) (lf 15906611405) (lf 7852433461)) (node (node (lf 5838725139) (lf 138549740404776) (lf 5838725139) (lf 5838725139)) (lf 4228309031) (lf 1108007568553951430) (lf 3195139)) (node (node (lf 999903581619609754) (lf 136353669906516) (lf 999903581619609754) (lf 999903581619609754)) (lf 106115691405495) (lf 14967070879) (lf 3326251))) (node (node (node (lf 40134925950983) (lf 3457393) (lf 40134925950983) (lf 40134925950983)) (lf 26940786647049) (lf 12101532530700077023300) (lf 1941613)) (node (node (lf 12013707411) (lf 126454307012636) (lf 12013707411) (lf 12013707411)) (lf 26941189333009) (lf 14966972615) (lf 16577781943)) (node (node (lf 118757994471560) (lf 13087719478) (lf 118757994471560) (lf 118757994471560)) (lf 12819341499) (lf 136903762026649) (lf 3211535)) (node (node (lf 10625612834976808763408) (lf 16912449643) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 7084410014100092207262) (lf 14967054497) (lf 3277117))) (node (node (node (lf 110511187370117) (lf 3342715) (lf 110511187370117) (lf 110511187370117)) (lf 876603) (lf 8560262138234951729288) (lf 16040714415)) (node (node (lf 46732801122309) (lf 126454441230366) (lf 46732801122309) (lf 46732801122309)) (lf 864788446912544912) (lf 5839167571) (lf 2056411)) (node (node (lf 981886983818403986) (lf 12885778496) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570810925) (lf 14698569883) (lf 3490073)) (node (lf 12953329821) (lf 1597507) (lf 129757943185604) (lf 3342661)))) (node (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 14295801989) (lf 1908841)) (node (node (lf 9961593105864873598982) (lf 86871619387416) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 15906218149) (lf 6241787981) (lf 2056419)) (node (node (lf 7822230220957885309074) (lf 100066832859176) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11363716799950764785684) (lf 990910679573217428) (lf 137455464202430)) (node (node (lf 1302559) (lf 116561655005256) (lf 1302559) (lf 1302559)) (lf 7084401006900703232156) (lf 16980353181) (lf 3309863))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (lf 96218610196615) (lf 127007083520135) (lf 16712016073)) (node (node (lf 82209907429036952849072136) (lf 138548666662936) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12819243183) (lf 1695823) (lf 8121147447)) (node (node (lf 5838921735) (lf 13087703092) (lf 5838921735) (lf 5838921735)) (lf 135252682399922) (lf 119311441764505) (lf 3293443)) (node (node (lf 18144022470681) (lf 15772336214) (lf 18144022470681) (lf 18144022470681)) (lf 106115691372703) (lf 1827023) (lf 3277107))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 40134926016521) (lf 40134926016521)) (lf 10920940892388331913224) (lf 12101532530700077006856) (lf 16980484269)) (node (node (lf 945853788618653843) (lf 136349911810076) (lf 945853788618653843) (lf 945853788618653843)) (lf 62125695672361) (lf 14966972559) (lf 136905708339416)) (node (node (lf 10404369013426366930962) (lf 126456051843126) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9224227824150620029082) (lf 9150562459341049888920) (lf 3522833)) (node (node (lf 106113677910173) (lf 138555109113976) (lf 106113677910173) (lf 106113677910173)) (lf 35738221944865) (lf 122060556402896) (lf 3211583))) (node (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (lf 1532079) (lf 745549) (lf 7583965233)) (node (node (lf 117108257235091) (lf 136350046027806) (lf 117108257235091) (lf 117108257235091)) (lf 3557187603) (lf 14698586323) (lf 8389615709)) (node (node (lf 51129505521685) (lf 138551351017536) (lf 51129505521685) (lf 51129505521685)) (lf 106115557187765) (lf 68725718605909) (lf 3490077)) (node (lf 12953329809) (lf 811075) (lf 129757942939812) (lf 3342663))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2592377c64f0ddd 0xd0a4f0c95f0c42 0xcfa19dc33b0d3a 0x8641974343860a) (w 0xf1414142198226 0x3c418f43bb8776 0xca24f1c2fb0d6e 0x172429649e5871a)) (q (w 0x20924f4c6d113cf 0x21fc3e649eb90fe 0x21e643d88788f9b 0x1c724f6c2cf015d) (w 0x5c24f7c69b0d42 0x1c3a0c7c18f01aa 0x13dc28949f18de2 0x27d6368853093e7))) (q (q (w 0x14be297869b0a69 0xc7a29ac5b9086a 0x214c3ce49f781d6 0x25fc0f689008f3b) (w 0x27ee0f3815693f3 0xee61dc83c30505 0x27f62ae855b1355 0x27f445e8559115d)) (q (w 0x27fe378871293fb 0x2062500c1110a3d 0x25f2412c82510fe 0x1f9a501c8ff03da) (w 0xe3c4ff47e790f6 0x14ac4128514940b 0x1a52503c4f70d5e 0x178a3a5c74b10b6)))) (q (q (q (w 0x28260f6885b8b86 0x1c4a322c6450dc9 0x2682505c6f10732 0x1c82506c5450ab6) (w 0x1f343e14a0f878e 0xcfa509c3391423 0x206a50ac6d307a6 0x18fc45e481b90f6)) (q (w 0x190c4b74a17915e 0x1f9c3e24a199242 0x15bc1a981608fcf 0x15be50a895286a7) (w 0x207250dc43b0a65 0x1df63be881d90ca 0x25ba50ec40f0a39 0x156c4784a1f8ab6))) (q (q (w 0x288e37887109443 0x281a512c43d0a5d 0x16ec5124a078d7a 0x28a60f788c0944f) (w 0xca23b3c7670281 0xbb41414a2b8d3a 0x28be36386e0945b 0xad615a82b10671)) (q (w 0x6d2207c40f0a49 0x156c4684a3183b6 0x28d617d83209467 0xc6e19186870635) (w 0xc8e4a78111136d 0x1dfa343c7410ed9 0x4444da47418e8e 0x20ec4084747929a))))) (q (q (q (q (w 0x1db613c84890f6a 0x1b8a3bfc6cb0dc5 0xe3c3894a378d9a 0x144434285169473) (w 0x7941e383f28a23 0x1a161b087128a2f 0x1ede13c87450f6d 0x218a509ca131469)) (q (w 0x147a51dc7c510f6 0x1afc5094a3d89fa 0x1b4c19f4a1385f6 0x2906121833a947f) (w 0x1c4a521c3c70375 0x1bd41414a458736 0x1da642f8768948f 0xa0a524c5a50a3d))) (q (q (w 0x21ec3e24a4b8526 0x26664cc8018949b 0x293e410883f0f91 0xc3400c4a518642) (w 0x29561cd832894a7 0xa0a52bc23d0675 0x1b1c36f4a598796 0x208641f882094b7)) (q (w 0x25ca52ec1fd1275 0x206c4314a5f83fa 0x2892531c51514c3 0x165c2f14a658b66) (w 0x21fc4244a6783ce 0x29a6379857a9093 0x1452535c6d30681 0x1ed413c4a6d8d26)))) (q (q (q (w 0x29be36386e28f6b 0x179a538c59713fd 0x178a539c1e70b86 0x167c5224a758ae6) (w 0x29e614982f694ef 0x1b5c21f8a530681 0xf4453c4a53848a 0x9a619d826904ce)) (q (w 0x5a628381690af5 0x290a53cc72f1175 0x62521c1ed0b86 0xc1452a48ef91de) (w 0x7bc1ca83f494ab 0x29f6209852094f7 0x17da53fc07d02a1 0x1e92540c4a9095a))) (q (q (w 0x17ea3d2c7c510f6 0x1a4c18f4a838826 0x2a1e378871c950b 0x1ec4544c85f0e71) (w 0xa7c3324a8b8016 0x9aa546c5f70bf6 0x2a3e3328299053e 0x2a461c383990505)) (q (w 0x12240058a891019 0x2a4e182832a9513 0x17e254ac65d0bed 0xbec19c4a978cba) (w 0xe241ce82829533 0x1d0e3a287429537 0xca41e4829b0505 0x1d1618283430656)))))) (q (q (q (q (q (w 0x2a7639a87f10819 0xa0a54fc4891012 0x82c2fd4aa18616 0x2a961db83ee9547) (w 0x2a9e27b86c50a55 0x2012554c6f90505 0x11743d48805907e 0x1d243bc47a984ba)) (q (w 0xfcc1c883b88ef3 0x231a555c1df07ea 0x207443e4aad81da 0x1cec39c800a903b) (w 0x1cee10585fe8e73 0x21f616282bd07d9 0x2abe16282bd07e1 0xcfa558c165036d))) (q (q (w 0xc9a559c2491542 0x1d243d54ab5860a 0x1f3a55bc25d0f57 0x90414147cf8e92) (w 0x1d263a487ca9573 0x2ad23e5ca8b04f1 0x1ec413c4a8b8442 0x2aee34883388f63)) (q (w 0x52255ec06108b5 0x20342444abf837a 0x2b061bf8282901b 0xe161cb83850505) (w 0x215a561c9791196 0x59c2bd485790b2 0x17e2562c6f70b8e 0x21ec3b84ac78cc2)))) (q (q (q (w 0xa6c19447c58f8a 0x1adc07883209593 0x200e42c88029597 0x17e2556c0f11559) (w 0x1ccc0054acd8cbe 0x58c0db47358e6a 0x1e9e42c87a6959f 0x2a743994ad18eea)) (q (w 0xf0438f47338016 0x2aa632a8aa8953b 0x2b4e10182071595 0x1dce3f488650ee5) (w 0x23a23f4c6f10e3d 0x107c2fd4865825e 0x2b5e20f852495ab 0x248256cc4130a39))) (q (q (w 0x2a6256dc953048a 0x13f429843ad875a 0x2b7e16380ae95bb 0x2b02570c07f02b1) (w 0xa6c1d04ac18716 0x2b8e16380b08743 0x974572cad10291 0x972573c0610c62)) (q (w 0x1b92574c63100c2 0x2bb62ac8aeb8c7e 0xfcc1f782eb1581 0x2bc62c389f295df) (w 0x197c1dd4af381da 0x1bc41c7871107de 0xfd417883ba95eb 0x150c3bf4af787de))))) (q (q (q (q (w 0x1a8c149832695f3 0x117257dc2990e22 0x161c2894afd89ca 0x56c0ae876c95ff) (w 0x2c06110828282bb 0xa0a581c54f0dc5 0xa541f74b058cea 0xa5417a4b0787e6)) (q (w 0xa541c082829613 0x25ca585c3f307de 0x16cc2964b0d95f2 0xa4c1974b0f8a06) (w 0x16ec3904b1187ea 0xfca589c6d90782 0x16c4484b1583da 0x1acc579489180c2))) (q (q (w 0xe3c4ec8ac095e7 0x2c6631a86e0962f 0x2c6e1c083910505 0x23aa58ec5c30e41) (w 0x2c622b7c12f0ade 0x7dc1fa4b198d92 0x2c061db8b00963f 0x1b8a590c04f0681)) (q (w 0x17bc30c4b238ab2 0x2c9e162824e964b 0x2c9a594c04702ad 0x14cc1a0833f1642) (w 0x2c9e2ae86e29643 0xfcc1fa83bd1635 0x2cb6351871e9657 0x166c597c4ed0bd1)))) (q (q (q (w 0x207640e87089663 0x239a426c8591099 0x15745374b33878e 0x187259bc8b5166b) (w 0x18d43724b398846 0x55c01581529677 0xca41ab83a0967b 0x42419743a18656)) (q (w 0x2d062ae8b3a967f 0xee45a1c2bd07e5 0xee25a2c38b1582 0x2d1e1f783f505e2) (w 0xee417580a505a1 0x2d1c1c58ac1168a 0x2d161db828285a3 0x2d2636983c10679))) (q (q (w 0xd0a56ec53915b9 0x1b4c1a14b4b8dae 0x29865308512969b 0x27625a7c1fd07dd) (w 0xa0c32a86510e22 0x2c5c55a83f50526 0x292e15f8a4a96a3 0xca4197830707ea)) (q (w 0x42457f88de96a7 0x2c425aac6b301c2 0x6ea588c3bb0716 0x7f41f94b578152) (w 0x2d6e088852096b3 0x186a5aec6a7064d 0x12dc2f44b5f8d9e 0x2d8e272845e96c3))))))) (q (q (q (q (q (q (w 0x1c7a5b2c6a70655 0x12b42f44b678586 0x1d0e3a1800a96d3 0x17f25b5c5bb0a5d) (w 0xe941f74b6d8532 0xef45a1833c96df 0x2dc61e083f29687 0x2dce4b2813d11f9)) (q (w 0xfd41f9838b0775 0x2dde112832e96eb 0x2fa5bcc0a50375 0xf4452c409b8136) (w 0x2966164833c817f 0x1b4c37883d10e3e 0xd0c162834096f7 0x2dec14142c5860a))) (q (q (w 0xcaa5bec399070e 0x1ca44bd4ac99592 0x27d25c0c97f16ff 0xb8444b4b838b76) (w 0x1fbc3f64b8585c6 0x2e1e15e833a8fdb 0x2e2636980bf0685 0x2d325c5c3051592)) (q (w 0xc145be4b4d8782 0x226c17289dc96fb 0x224c17289b4971b 0x7b41dc83f2971f) (w 0x2e4e31a88b49723 0x476009800d0239 0x28da5cac6ad15e1 0x165c28f4b978aba)))) (q (q (q (w 0x2e6e36987e89733 0x25325cec2c31551 0x2e864a88b9f8e52 0x2e8e1c983830505) (w 0x2bfa5d2c3c107dd 0xe8a5d3c6b701ea 0x1fa25d4c27b04fe 0x2cb25d5cba30586)) (q (w 0xf041f98b430586 0xfbc58483f29687 0xfca584c3c11686 0x14aa5a1c3bd170e) (w 0xefc19d4b878852 0x1e0e3f78782975b 0x1cac5d7c72f13b9 0x18cc31789a89763))) (q (q (w 0x2ed61828a149767 0x2ede480813d12d1 0x1c3c5dcc69f0bf9 0xa0c1e687209777) (w 0x19443884bbd9552 0xfbc1948b530d46 0x1a5c3924b53871e 0x4f44af47238e46)) (q (w 0x2bfc4ee472591ee 0x13844f64bbf91ba 0x2b8e0258ae293db 0x113256fc04b15bd) (w 0x194c33c444d8806 0x111e20184468cf3 0x1122225c4030895 0x101428444498806))))) (q (q (q (q (w 0x108620084208a13 0x199229ac5410a69 0x1b341a146658ca2 0x2f0e36686e09783) (w 0x196a4f2c10913c9 0x192432c465b8c92 0x8e610282388cb3 0xc0a11dc2050475)) (q (w 0xfe42064303840e 0x10c61fd8430881b 0x19ba219c3fb0865 0x192c338466f8c96) (w 0x19b6325866c8ce3 0x8422f6c64d0bd9 0x80c10942118406 0x28d63588a348427))) (q (q (w 0x284a513c541144d 0x1acc57f4a138d62 0xe661cc8afa95ff 0x2a3a559c6d71565) (w 0x4d42b74a8f8ca2 0x2bee0f48b468adf 0xb42529c40314a5 0xb143a242d183d2)) (q (w 0x1cfe39f800a8e8b 0x2a39bc7370015 0x1eb413c400b8e7a 0x1eb63d782788e7b) (w 0xa4213cc7b304f1 0x1eec14847af8f72 0xaee3de82ba8523 0xc0a3d9c7bf0605)))) (q (q (q (w 0x1f441aa43038f82 0xd563e983548f73 0x12223ddc8090911 0x203c24447bd9016) (w 0x1f0640884888f7f 0x17b2244c8130911 0x211c2f647d19086 0x202642285ec8fa7)) (q (w 0x1a522f6c8410bd9 0x21cc377469590ba 0x203e43b86ee9017 0x1bba408c8750ddd) (w 0x21fc3dc46ef90da 0x1ebe43d87ae8f73 0x1d7234ac87b0d29 0x20fc3bb475d90b2))) (q (q (w 0x1e063f787808eef 0xa423afc7ef0ebd 0x1fbc15d42918fde 0xd563f783548577) (w 0x1e5a3eec86f0fb9 0x21bc3fc479790de 0x1cf6437873c8fdf 0x17b23ddc86f0f75)) (q (w 0x21bc37745ed90de 0x1e3e438878e8ddf 0x1cda3fcc871105d 0x21c43d6473790e2) (w 0x1ef643887bc8f5b 0x1f423cdc85f0f35 0x214c3c847d190be 0x1fce42987f28f23)))))) (q (q (q (q (q (w 0x9e2005c8530015 0x214c3df427990a6 0x1d9641d87648f7f 0x1ff23fac83b0fe9) (w 0x20ec41a47fd9076 0x1cfe41d873e9027 0x1d6a3e0c83b0f81 0x1f943ca475b8fca)) (q (w 0x1e863f287a08f2b 0x1f6a3a8c7e50ea1 0x1f943c547db8fca 0x124624880188f17) (w 0x62202c4050031 0x242c00c44018802 0xfde1fb80188fcb 0x62201c4030031))) (q (q (w 0x125c00c448d891a 0x20be4928018892f 0x6241ac9830031 0x25b400c483b930e) (w 0x21064ce8018907f 0x62421c9950031 0x255c00c48459316 0x214e4c78018908f)) (q (w 0x6242cc8ad0031 0x233c00c485d927e 0x5e00b84988033 0x1262008c0110931) (w 0x8243e94015802a 0x1f4e10488088933 0x1f422f6c2090bd9 0x2acc19d47d18412)))) (q (q (q (w 0xf9e1f38baa9013 0x1f2a42fc6d91641 0xc7c10782ff05fa 0x5c4cc486d8636) (w 0x21be4ea8011002a 0x21c612286d70c35 0x21ce2da85bf0029 0xc7a17bc2bf05ed)) (q (w 0xc2419548759476 0x2fc51f48778436 0x21fe53186dc90f7 0x10a44a348ad81ea) (w 0xb341eb48cf9282 0xf5e3788a870e42 0x1c8c485c2951739 0xfcc1f78721124b))) (q (q (w 0x24fe36885cd078e 0x2e8c1f383c507e5 0xbac1788b4487cf 0xfca4abc3f507de) (w 0x2e8c175896d877a 0xf9c1f7498392ae 0x206c536831e87cf 0xa645234987949a)) (q (w 0x1b8a4c5c7170e26 0x1f2a4c7c6cb0a7a 0x1c824cac22d0466 0xbac141499d8de2) (w 0x3a40a44a3b85e2 0x814101825881d3 0x275451d8898948f 0x22344b18a3a94c7))))) (q (q (q (q (w 0x2ace3d3886694db 0x2672590c23b04b1 0x26725a2c6d10b9a 0x195c5114b478da2) (w 0xf041e388e8973b 0x2f162e2886e9757 0x2f1e2e683c7168d 0x2f2644781dd1195)) (q (w 0xfda5e5c2310c19 0x11ca5e6c1050232 0x12dc3894bcf8872 0x5400b883e97a3) (w 0xf1c1f84bd38022 0x2f5e1df83ea97ab 0x7ce0f981df110d 0x143a0cdc1790335))) (q (q (w 0x2f525ecc3fd07f2 0x110c00a4bd583be 0x20563dd881497b7 0x26725eec3050651) (w 0x1a443064bdf87a6 0x814101825a97c3 0x2f96021860c97c7 0x2f9e02c80ef0291)) (q (w 0x2fa61c7838d11c1 0x2f925f5c38f17b9 0x1de44354be58082 0x2fbe2e6890097db) (w 0x6c25f8c3a50671 0x18412d4bf382be 0x2fde1c78ab497eb 0x25da5fcc6a30e25)))) (q (q (q (w 0x24225fdc9d7140a 0x25aa5fec91b140a 0x61a5ffc99b140a 0x18422e4c0186ca) (w 0xe601c84009807 0x96a602c0610291 0x34c2894c078046 0x1b641a140d381c6)) (q (w 0x13f408b85229813 0x2f4e4bc8bd29817 0x283e4808bef141d 0x2fbe36e884d10cd) (w 0x100a606c2290689 0xb6c3da4c0f802e 0x5442242d585aa 0x21164df80170022))) (q (q (w 0x14c2608c3bd07d9 0x8a412d4c138db2 0x305e27c850e982b 0x2b0260cc23104b5) (w 0x2bec1688aef059a 0x1a8c19542d183d2 0x307621185369837 0x303e21a843d181d)) (q (w 0x210a60fc6c31795 0x30864e88017002a 0x186c30b82c90499 0x11e40178470849b) (w 0x41608285209847 0x2a1c612c2cd0cf1 0x2f445114b47968e 0x309e282840497a3)))))))) (q (q (q (q (q (q (q (w 0x2bfa614c12d11e9 0x2f644c24c2b81da 0x10c6022843097b3 0x1b0c1d582350671) (w 0xfe422b8980846b 0x8f419e4c2d87f6 0x1b2c2a586e2985f 0x2c3b581409863)) (q (w 0x31c01480989867 0x13a42f34029818a 0x2ba61bc5c1186b 0x16dc0db81b50596) (w 0x30e627484ed002e 0x56261dc4d70899 0x24ca61ec077021a 0x149261fc9370e52))) (q (q (w 0x4c0424c418b2e 0x54c0ab8c438246 0x1b4c1f34c45967a 0x2d0c58543e78782) (w 0x444174b0b8782 0x312632f8710988f 0x1012625c65f0e2d 0x109c3044c4d80da)) (q (w 0x27b439344278cd2 0x313e34c85fa8cd3 0x31461ca81ef1749 0x19a2629c1ef07dd) (w 0x18b449946698d46 0x29661668a5898ab 0x149262bc101105d 0x137433c4c598826)))) (q (q (q (w 0x19d45968b4898b7 0x16944ff4b2d8492 0x4cc3a14c5d872a 0x147262fc4890252) (w 0xb0c58d4c6189fa 0x77c1e383ef0e46 0x1b1c4ce4c639556 0x1c8452c8aa898cb)) (q (w 0x24da633c0bf0e46 0x153456c4c69940a 0x31ae2a68c5895b3 0x1c5a636c54f14dd) (w 0x2be44954c6f8b2e 0x31ce351872098e3 0x2b224c1c1ff1305 0xe5c5454c7581c2))) (q (q (w 0x315e0898c5698ef 0x162c2ca85350029 0x16e427485de98f3 0x158c2b4851298f7) (w 0x81410383388ad3 0xfbc1ad8a4a98fb 0x7f42f14c7f87ea 0x179427184589903)) (q (w 0x320e27185e488b3 0x2622642c61f0dc1 0x3541fb4c87826a 0x321c2ae88aa9913) (w 0x1b8c4aa8c8b95f2 0x293c18f4c8d8d8e 0x1c8c16781ba991f 0x32260878c889923))))) (q (q (q (q (w 0x1c8c36782cf0cf1 0x23b452183c7163a 0x178c2a28989027a 0x15cc0fe85790926) (w 0x264a649c9550aea 0x15445004c958c5a 0x325e39489929403 0x4b44764c999336)) (q (w 0x15e43688721078e 0x326e09a89890aea 0x22aa64ec539190d 0x324e4aa8c931936) (w 0x208c3a4868513c5 0xfe41fe80f10a2a 0x105429246858d62 0x1cbc4c94c9b822a))) (q (q (w 0x3234650c997193f 0xcb2646cc9312d6 0x10dc30b4c93844a 0x6ea21bc6cf0ce6) (w 0x86c19740ad815a 0x7c40f381729947 0x329e64f896a994b 0xfda654c5bf0e45)) (q (w 0x2612655c0170022 0x1ab4357899b0b2e 0xd641ad83ee995b 0x7f406a819502ee) (w 0x31fe63f832e832b 0x2602657c1fd02a5 0x32bc658c55b192a 0x261435786bf0dba)))) (q (q (q (w 0x32d607a831e9967 0x143c40d88631965 0x1abc2be83f907fa 0x5da0cac195130a) (w 0xfdc5bb8359071a 0x15440a94b779912 0x27941ac817503ca 0x32245bb80db0652)) (q (w 0x5d62a88cae81b7 0x329c4aa81951912 0x17bc1264195991a 0x26044c686d50876) (w 0x248c30f86330c52 0x32ce1ca871696ef 0x16ac0a7805308b1 0xfec4c4852b03fa))) (q (q (w 0x21844f583f907fa 0x15144c08869100a 0x261428a80e10ab6 0x206c35f83f907fa) (w 0x54a22cc55110c6 0x322409e88ed03ca 0x32dc51e8988996f 0x286a51ec4591912)) (q (w 0xfec5e54a1b8daa 0x16ec2f14bcb87fe 0x7f422c8152996f 0x32e66538955032a) (w 0x261465c80e10a29 0xff4431881b147a 0x654653895507f2 0x35459e83f6947b)))))) (q (q (q (q (q (w 0x329c0fe854502a6 0x12a42688caa81ab 0x15442f485e30a4a 0x3226644899103fa) (w 0x32bc2d580e1140d 0xfec0fe8cb10bc6 0x1b74644898507f2 0x323451e80d51312)) (q (w 0x65465389550d7e 0x261406d893c81ab 0x329c06a86af0d62 0x170405640d5991a) (w 0x36e2e18722815b 0x197c37883930e21 0x1c8451ec3bb032b 0x266c37886d10b76))) (q (q (w 0x321c4c889930e52 0x3564aa80d51156 0x329a644c6f114ed 0x197c51140d581aa) (w 0x32c61b089fe991b 0x1b1c37883d51639 0x32ee2cf89fe9973 0x14ca65ec4eb0bcd)) (q (w 0x32ba299c53109ae 0x13645434caf8aba 0x29fe0f18a7e997f 0x1ee0f1807b029d) (w 0x78e28f84b10a41 0x330606a8b35132d 0x1492661c1f70bc9 0x2be44c44cc58b2a)))) (q (q (q (w 0x265c66088ab026a 0x179a06ac95501aa 0x110c2974cc183d6 0x2602221c59b002a) (w 0x152c2a388ab157a 0x2f2c42788050efe 0x187c1fc83fb1246 0x255431a898d0c82)) (q (w 0x1b2e36586e0909f 0x150c5b5484f909e 0x213c361898d088a 0x178a427c0d512aa) (w 0x3c428a4b6b83c2 0x331e1fc83fd0d6e 0x33262ae81351155 0x1a74665c21b0655))) (q (q (w 0x33266648a6e999b 0x32960098ca50375 0x2622667c1e710b5 0x30943904cc99992) (w 0x33463638c258e3a 0x332253ac57514e9 0x2f62427c955109e 0x2d5c1414cc98afa)) (q (w 0x5da5abc9910772 0x2922669c6f50af2 0x18cc36e410b8216 0x335e1c78ca299ab) (w 0x3282664c81b1991 0x7b40dd4ca1909e 0x5c41e180a90aea 0x1c4c1ac8ba302ee))))) (q (q (q (q (w 0x26442cb8ca112d6 0x328606a801319a6 0x156c4c08c951859 0x7f42f285e309c6) (w 0xd6c0558ca4985b 0x15cc2cd8177002a 0x200c09e88ed185a 0x1454503881f0b56)) (q (w 0xfe41fe899107f6 0x1abc09a88ab0026 0x24f41c78c7e940f 0x7f450380e101ea) (w 0x233409a88ab1322 0x3546508985194e 0x281e4aa884f132e 0x10fc2f7824716bd))) (q (q (w 0x26044c68923185b 0x187c31686210c5e 0xe544ff4ca18dba 0x167c64f896b194b) (w 0x281e4278997140e 0x179429b84ad17b5 0x1bd42bc81790b7a 0x1c4c00986970d42)) (q (w 0x167c0fb83950e2e 0x16f40b941799322 0xd6438945758aea 0x2f6e66981770af3) (w 0x1c4a342c6851279 0x7b40b78b570726 0x2d5c2bc817096af 0x4c2ba8cd317b6)))) (q (q (q (w 0xd6c05581ba8af3 0x166c0b98177002a 0x15e42b984430bb6 0x4c4c881790aea) (w 0x29dc3424173994e 0x26220bcc59f0de2 0x213c4cb8a0702e6 0x2da438b40d581aa)) (q (w 0x110e2de8a2482e7 0x32622b9c2fb063d 0x356427899701aa 0x15d6276841108e5) (w 0x15e60fb838d0331 0x1a164aa8541190d 0x5e639581791335 0x2332427c5c30bc9))) (q (q (w 0x384076893d0af2 0x2f6428a8cc70afa 0x15e64c283f907fa 0x218c503cc950db9) (w 0x15e2512c9811036 0x1afc06a8a25193a 0x327c4b5868512aa 0x266c502893c8d0b)) (q (w 0x1a1435686b1195a 0x1162342cc9f12d6 0x261435788631992 0x260435f8a0688b3) (w 0x11644c286af0ab6 0x1a144558ca70aa2 0x44462c445992aa 0x3b40bc88cc8d0b))))))) (q (q (q (q (q (q (w 0x206c2bc851512d6 0x3541fc83fd10c6 0x5e6357850b12aa 0x3f4184850501bd) (w 0x14d4532801481bf 0x1afc5f78bca8af3 0x22ac0f388ec940f 0x147a512c135027a)) (q (w 0x54655451f8a02 0x2634503892294cb 0x29964c88a64940f 0x1b421e85750af1) (w 0x18dc3218a06887b 0x3840a845758c3e 0x206c28a8a250af3 0x32841fc83fd10c6))) (q (q (w 0x262403686bf0d5e 0x2f3a21ec991087a 0x16542098a6509d2 0x10f44c286850b16) (w 0xa94332443d80da 0x89401d85fd140f 0x2d6c3528501080a 0x165420981110b2e)) (q (w 0x1ca44cd46858d0a 0x13a42ba847a96af 0x1abc2ba4b5b8d5e 0x264c21e8685130a) (w 0x15ea5b4c95508b2 0x17ec64c869f0b1a 0x140c2d983f7044a 0x2d6c53280d501be)))) (q (q (q (w 0x264c21e8685130a 0x2f2e5b4895508b2 0xc2428386cf0d55 0x2a3411286f307ee) (w 0x2f2c22685ef0bf6 0x26445328b6908ee 0x10f4342898516b6 0x11de4aa84591326)) (q (w 0x12ec3948bbb1335 0x434112803b0972 0x18dc22680df07ee 0x11dc276847308f6) (w 0x1a144c280d516b6 0x11644aa8993087a 0x2624512815088ef 0x105c1fb80fd01be))) (q (q (w 0x264c21e80d508ee 0x1b7223bc95508b2 0x140453e46858d5e 0x23b461c85e096b7) (w 0x2a9c09e857d0b56 0x206c4f58bd9144a 0x1abc342886310c2 0x37c4c48b5b130a)) (q (w 0x248c1fb862f01fa 0x11dc03f807d00ee 0x3544c883fb087a 0x264c22c89550d7e) (w 0x10f609a895481bf 0x11de397872917fd 0x21dc5bb4b699326 0x2f6440d88630dba))))) (q (q (q (q (w 0x1afc0098b690afa 0x2624357850b12aa 0x17bc2fd443d887a 0x89420b898d10ef) (w 0x328436e83f70c42 0x1afc21e817907ef 0x37c45585751326 0x2e0a21ec9550d5e)) (q (w 0x4d41fb898901b2 0x38428a881b10c6 0xff43578575087a 0x264c22c86bf07f2) (w 0xfde4aa80df1156 0x321c27e8c790a39 0x2a3221ec991179a 0x32b42ca86a50aea))) (q (q (w 0x10f42928a7d1882 0x22ac1fb89850826 0x11644aa899101be 0xfde2d98a6881bf) (w 0x1afc35781790db9 0x26044aa89930c5a 0x165c23b417981be 0x264c0bc8985087b)) (q (w 0x2d4a0bcc99316ae 0x1cbc4b5847783fa 0x22ac4c98c971336 0x10f45ab417982f2) (w 0x206c43186dc887b 0x2614357887e8aeb 0x18b40bc80e1087a 0xff44c980df1302)))) (q (q (q (w 0x37e4aa86bf07f2 0x18bc10887911015 0x264c0bcc485000e 0x1b741a6828b0e02) (w 0x1d2c4318a35063e 0x208c40c881b0e92 0xfe41fe80e10a2a 0x1ac417d86bf07fe)) (q (w 0x145221ec985127a 0xfe41fe8485991e 0x6641ca8b5690ff 0x255406f843d01aa) (w 0x10f664f896b1326 0x264c21e859f16ad 0x28d40bc86dc887b 0xdd43a4874b10c6))) (q (q (w 0x206440d837906ce 0x3d428a887f1046 0x1afc1ff83f907fa 0x10f20bcc6b105f6) (w 0x25ac0bc88cd03ee 0x25544c28993193e 0x15ea06fc0df127a 0x26220bcc5b50dee)) (q (w 0x17a42ef85bb144a 0x1344269872287fb 0x299427f8178887b 0xeec1fe84ad087a) (w 0x165c4f889ff0546 0x1cbc394896b1336 0x116406a89911326 0x1c3a06ac0df12aa)))))) (q (q (q (q (q (w 0x12b406fc51d0d42 0x29bc4cb43fd8952 0x170c660445981aa 0x24f6151866490ff) (w 0x11624c0c5030a61 0x255406a89971916 0x11662828a1a81ab 0x25560f781090331)) (q (w 0x9724c2c41318c1 0x1bc4589498d8452 0x289612282669437 0x266c532c1fd07cd) (w 0x2644397872912d6 0x3fc5ad499181aa 0x2d5e036815694d3 0x264a5adca3701a9))) (q (q (w 0x28524c8c9971322 0xcea5b4c3d318e6 0x165c28e4b778782 0x2f362cb89f09797) (w 0x2e0a5ecc2450681 0xbe418f4bdb8a0a 0x26442ae8b5a97df 0x86c07e832a9323)) (q (w 0x2ffe03f815696b7 0x16ec38e4c398ab6 0x316614e82269883 0x318636983d30689) (w 0x2332639c21b1525 0x3840768329071a 0x35418289911156 0x25c439689b8919b)))) (q (q (q (w 0x321e39689de98f3 0x32564ed8c8b92fa 0x5400880171075 0x1114613483b9366) (w 0x325e36a852f0a62 0x8d41d380cd0f95 0xc1c19347cb8672 0xb9c5164c998436)) (q (w 0x327636b833c945b 0x11ec26c80490899 0x1b3c30b4c9f88e2 0x329e1cd88ca9943) (w 0x2ad2655c5ef10e1 0x1bc45be87110bea 0x188c21345f59786 0x32b60f6893e884f))) (q (q (w 0x330607380f70e85 0x4400a801710b1 0x140c1fb4cc99172 0xd6c0bb43f78b1a) (w 0x1a8434d8b1c82ef 0x13a4276801499a7 0x189c31689c899b3 0x2e6e05f8b9a99b7)) (q (w 0xa0a66ec6b10db9 0x1c3c1518cdf86ae 0x446104ce18e26 0x27445cd4c2193a2) (w 0x33963688b0e99c7 0x2b220bbc1770369 0x9c6194ce7821a 0xc7c18d82fb05fe))))) (q (q (q (q (w 0x15142974c338a1a 0x33ae31c8caa99d3 0x1cfa50ec5951439 0x19e2676c7b5027e) (w 0x10ca677c2cf09c2 0x24542fa4cf18982 0x33ce2a78a368beb 0x33d636686410dc1)) (q (w 0x1840a48ad117c5 0x1b8430f863f121a 0x7340708cf51206 0xe1448488c30742) (w 0xb142fa89151582 0x2b465e086cd060a 0x17d448d872d122d 0x17d458089088beb))) (q (q (w 0x245436682c51782 0x17d61828ad1064e 0x17d62fa8b971141 0x1832568cc750a25) (w 0x82410286c10852 0x2f8e39589089603 0x245a63ac5bb19d1 0x33d648c8ce98e52)) (q (w 0x1f9267bc72f122d 0x52267cc0fd021a 0x2f8c48d4bed97da 0x33ee1de8a5697c7) (w 0xb12592c2491649 0x18bc48b4cfd8da6 0x2f8a680c90319ff 0x246448a8ac11522)))) (q (q (q (w 0x2e225f1ccfd0bea 0xc9c48a8a23053e 0x246a5f1c30517c6 0x24645f18cfd99d2) (w 0x443f245f58bea 0xbd25f1c873002e 0xafc0ab806b00ce 0xfd41f78cf90732)) (q (w 0x33e61c781fd16a6 0x340e36885bb1339 0x33e4682ccf71211 0x299a67cca6f1232) (w 0x5c3f24a678b86 0x2c723f2c011002a 0x2c041d289130d9e 0x1a544248c7d0dce))) (q (q (w 0x218c43088e30f9e 0x81c342813d10d6 0x1abc27b86bf0412 0x341c31689169a0f) (w 0x157448c85f5120e 0x1544487855b121a 0x33e667c85451222 0x238c63e81ed16dd)) (q (w 0x1b74435812d0f9e 0x2dbe2fa89070d7e 0x1abc487859717f9 0x33e445086fd16de) (w 0x2dbe67b8909071e 0xa0c516824104c9 0x240c489821b1932 0x197c48b862f0c42))))))))) (q (q (q (q (q (q (q (q (w 0x2ff630f838f122a 0x1a7c2fc821b1a01 0x24241c78bfd0e22 0x2dbe5b7861f19ee) (w 0x241c57c81351221 0x246467c88a10bea 0x19045174b6f96de 0x33e61108acc97fb)) (q (w 0x340627e853b14f9 0x31f447183a51689 0x1b3c3f44b45825a 0x342625984209a0f) (w 0x342e39386a10a6d 0x241c59a81351141 0x17d657c89110bea 0x17d448c8b6f19f9))) (q (q (w 0x2dbe1bf8c988beb 0x112267ec1cb0291 0x53a224c61909b2 0xb4c1f84d0d80d6) (w 0x344620985229a1f 0x2fd2224c44910e1 0x17a2438c203040a 0x31b467a4bf583ee)) (q (w 0x21c44814d13921e 0x18ee58089130c76 0x2f0a580cb3519e9 0x1bfc2894bc38c7e) (w 0x1f0c3e4874b1042 0x2c0445080f115a6 0x81c35a8d1309ee 0x2c062fa89050412)))) (q (q (q (w 0x18b420687f31015 0x1613a8005122e 0x159452688630dba 0x144c28a8ad30942) (w 0x81c3a58b0101e2 0x17d448286b70412 0xe9463e427589ee 0x29ec4614cf5920e)) (q (w 0xb4c1f080f51212 0x1d24523831d0642 0x33fc342886b0f56 0x81c580891b0406) (w 0x22842fa89050d6e 0x314c4844a4784ea 0xf761b083a507ba 0x29ec0f78aa51459))) (q (q (w 0x241c6828aa5922a 0x230c1eec3dd18fa 0xc74190836101ea 0x81c342886b0e92) (w 0x1adc580891b0406 0xfba629c5f5120a 0x2a961ca8aa519ea 0x145425085650009)) (q (w 0x2a9446180f50a26 0x17d448286b703fa 0x240c6298d051236 0x1d2c3e68b01148e) (w 0x241435b8209040e 0x9d445084f70bea 0x144c07a88c2800b 0x241435b857d0b3e))))) (q (q (q (q (w 0xe541f742098bea 0x291e2ad8ae084eb 0x28b2002c0051231 0x240c53d83ef06b6) (w 0x7bc104819919fe 0x33dc0708909122a 0x228407a83611186 0x2b4c190831d0dba)) (q (w 0x81c00287c310c2 0x13dc580891b0406 0x24642fa89050d6e 0x33fc1ee8902800b) (w 0x228407a83611186 0x2b4c190831d0dba 0x241435b8203040e 0x1f3c3a488630bea))) (q (q (w 0x246400288231036 0x2432002cb011236 0x157445042098c76 0x145378005026a) (w 0xf762cf871286b7 0x1b842ac861f0411 0x1f1c42487a70dc6 0x2e5c4508ad30f86)) (q (w 0x141ad89070d9a 0x1c4a002c5f5120a 0x154453342098b4a 0x144878b011236) (w 0xd6e450813d11c6 0x3204268c4d10bd1 0x24545f1463b83fa 0x267426e865d0b6a)))) (q (q (q (w 0x27c415180bf1736 0x165c48a86d313fe 0x243c580891b11c7 0xd6e1ad8907000a) (w 0x2c92533c3cf0375 0x238c4834aa58dae 0x246c002890f026a 0x2462002c35b1602)) (q (w 0x1b0448986bd0c6a 0x246435c86e1000a 0x144a002c0050d7a 0x1b2c488435b949e) (w 0x2b4c48246cb800a 0x263c48848e38bea 0x19043654913800a 0x243431888708d97))) (q (q (w 0x24442a585471142 0x1f1c3d38917000a 0x24422a3c6cb1206 0x151e2a380050efe) (w 0x152e0028c311221 0x243c2a588e31141 0x1f922a3c5471226 0x16342cd84d3122a)) (q (w 0x7f4640871d0bce 0x242436886f10b76 0x246400289110e5e 0x24442a289170a8e) (w 0x824487454b800a 0x81c18e8ad306c2 0x151c48c86b10406 0x2422103c5f5120a)))))) (q (q (q (q (q (w 0x14488872f1626 0x82648b85471232 0x284410346cb8de2 0x241c35f86f1168a) (w 0x228400289110d96 0x81e2a389190a96 0x241a365c053157d 0x26741d28a130412)) (q (w 0x230c07582050b76 0x24642a588a1040e 0x80c2fa89050a8e 0x1bc400289110da2) (w 0x80e1698a7a800b 0x246a0b9c59b02e5 0x151c48c8ce9000a 0x8164c888aa800b))) (q (q (w 0x1f42103c3ff0fa5 0xffc24c420987fe 0x151e1ff85ec8933 0x110a2a5c4bb140d) (w 0x331c10244438a82 0x17d629d89848bdb 0x11623bfc55514d1 0x1af434244598a92)) (q (w 0xff625583fc8fa3 0x25523e9c6c70e41 0x1bc45e847e5871a 0x22862a08c7a90e3) (w 0x2d1a455c6b7130d 0x1b5c59648c38da2 0x240e0f78b0a91c7 0x319a482c1f71615)))) (q (q (q (w 0x1abc45649078da6 0x47c0078124915b 0x4961848b5a823f 0x2222471c3d111c5) (w 0x2662034cc5700d2 0x3372484c93500de 0x1cca43ac6b110ea 0x293c18d4733800a)) (q (w 0x1c442be83610a26 0x167c465490d8e1e 0x244627885e8921f 0xce2489c6d317bd) (w 0x182a1a4c3490696 0x1b044e549159576 0x10a430449178d7a 0x1bc436986aa9233))) (q (q (w 0x25a45da89009237 0x1a44190495592a2 0x3409146838d06 0x10bc54441238026) (w 0x2616002852b0252 0x261e3de88390b61 0x2646244857f0a1d 0x281e00287430e66)) (q (w 0x3e2508c2b30ce1 0x1d8600287350ec2 0x109455384c308b9 0x293e14382129427) (w 0x29a616f82dd09cd 0x56253dc0fd02a5 0xea544c55103fa 0x1afc4ae4aa78a96))))) (q (q (q (q (w 0x13442f14abb8d7a 0x4e409f876089a3 0x16ec29b4abf826a 0x14e45e54ad38da2) (w 0x13a42df85e495c3 0x2c2e1e38b1c9603 0x178c59885b51089 0x28364d08a0d03fa)) (q (w 0x337a592c2451691 0x65c0cc82cb0542 0x14ba0cbc1b71462 0x10ec58742cb8092) (w 0x1ffc2194a318daa 0x13bc2758010961f 0x2d1632f870e965b 0x5725a3c6a50a45))) (q (q (w 0x14436415d800a 0x2656002899490db 0x2a39ac0050e69 0x1439b400b800a) (w 0x1d0e00287428e6f 0x1cfa39cc0050e71 0x143da473f800a 0x1ede00287b68f6b)) (q (w 0x1cf23d8c0050f61 0x143d6473d800a 0x9e600282788f5b 0xb523b6c0050ed9) (w 0x1462f42d5800a 0x1f2e00287ca96b7 0x33025dac0051865 0x146764bd1800a)))) (q (q (q (w 0x22f429f89c2800b 0x14f42ab88b297bf 0x2740d8453d97be 0x2f7e03f826a8aaf) (w 0x1ed43bd82b917e5 0x1d3215cc73f0e72 0x1cfc3c9474d8e6a 0x1d0c2444be38422)) (q (w 0x2c7e58d8b1e97e7 0x30ce25b858d1991 0xbd2629c38f07d9 0x314c14c828316de) (w 0xe3c1f788b903fe 0xe3c5118c330cee 0x16fc6644c33940a 0x12dc61987230ae2))) (q (q (w 0x28f41c78a23140a 0x4f444f4a3d9172 0xf041e38c33914e 0x317e35f86dc98a7) (w 0x234a633c6a30e1d 0x17a263dc0f101d6 0x67263ec1fd0a8a 0x302660c2a50546)) (q (w 0x331e0388a3b011a 0xa66151829907e1 0x10a42158bd10931 0x1d9e39b876699bf) (w 0x9fe13d827f073d 0x2a82674c0cd0ec1 0x2a8619d887b047a 0x32d635b836f1969))))))) (q (q (q (q (q (q (w 0x33b6397872912fd 0x39467ac40917e5 0x1ab45ca850f01e6 0x33de215842509ee) (w 0x11ca5ecc6d717b1 0x33fe20a85250056 0x1c4259cc2291671 0x2742682c6510caa)) (q (w 0x2742689c9d50e52 0x27424d3c9a70c5a 0x8244064d158c5e 0x346622285369a2f) (w 0x97247dc13d11f5 0x2a62559c6dd1566 0x7140a44d1b8462 0xc4618886aa9a3b))) (q (q (w 0x1c7a47dc8fb12c5 0x8c412e4d1f8d8e 0x276458b8d049a43 0x43c54442818502) (w 0x34163d2831c9513 0x1c3a587c743161d 0x2b82691c6510caa 0x1cbc4e84ae189fa)) (q (w 0x19543688c409a4b 0x34944bc4c418ca6 0xbf417f89949a4b 0x1d363a680649a4f) (w 0x34a636983d31639 0x15e627b85790a25 0x962695c06104bd 0x9841274d2d932a)))) (q (q (q (w 0x170c38e4261808e 0x34be32986550d8e 0x347c69783c111f5 0x2be44df86530caa) (w 0x29bc2e88cd091f7 0x18d439689d90e1e 0x28bc32884950caa 0x12564e888fb12f2)) (q (w 0x23ee0f38b3d192d 0x2a7268fc04d0895 0x194e32986550da6 0x183232ac035044d) (w 0x20542734a9d932a 0x34be030845e902b 0x34c609481330e85 0x1c5a691c5971a45))) (q (q (w 0x144c18f857d06c2 0x258c09a89be8e2f 0x1cbc4bc86531882 0x274445c849513aa) (w 0x25e62cf8cb29173 0x218c3a4881b0e2d 0x194436e84f710d6 0xbec24a89d50d62)) (q (w 0x274608a8ad68e2f 0x32ce24a8d2513a9 0xa04689c4951a25 0x3d438b42819966) (w 0x25e469188db1366 0x12544ea86bd0ca2 0x194468989d88ca3 0x252c659865312c6))))) (q (q (q (q (w 0x31044df42818502 0x34544ea42818502 0x30e2328c281092a 0x24c445c865383fa) (w 0x12544ea89a70ca2 0x12544ea8d250502 0x1256346860a8503 0xc7412c82f91819)) (q (w 0x1082328c7490f56 0x15245ff402f805e 0xfc022825c8e2f 0x10c67440458866) (w 0x27ac27b86bd0a56 0x22e610287d110c2 0x58c37d83c906bd 0x20bc1c28283002e))) (q (q (w 0xc1405080a5014e 0x170c48946fb8502 0x24c6399850e91b7 0x12242068563182d) (w 0xb1c127494b8fee 0x31841e981bb0096 0x318446042c783c2 0x1ecc3a549639192)) (q (w 0x26424d3c64f04ee 0x1d2a4c8c7f7081a 0x170c16349b38aca 0x1efc4198588858f) (w 0x15a441b8588937f 0x21844f5852b1a62 0x144c28a84a107f2 0x2756431881b09ee)))) (q (q (q (w 0x16224ecc6cf150d 0x20dc0228c0d8906 0x236c47e40458ffe 0x305e3978bb112ca) (w 0x26324d3c64d134d 0x2f5c1df833b05a6 0x25a44bf890117d2 0x31061c78ca6931b)) (q (w 0x329e4648b4d1195 0x2632659cc1518c1 0x25fc48088e103be 0x29163788a44931b) (w 0x344e4a988db11d5 0x33644f64d15940a 0x1794391816709e2 0x7b42e18a43036e))) (q (q (w 0xaac11d4d238502 0x2322692c25b04be 0x16c12f4d339912 0x20b426287ba9a6b) (w 0x12842b4858913aa 0x206c27b85130a2a 0x16bc68a49d590c6 0x34e651c89369a6f)) (q (w 0x1ccc00f80271965 0x4a443587ab0852 0x1af429583fb0266 0x1454250886113d6) (w 0x206c27b86af0a26 0x4d44a987d110c6 0xc0a659c12f11d6 0x1d2c69dc21304de)))))) (q (q (q (q (q (w 0x1e643c985651a4a 0x1264030842516b6 0x34c439987370e7e 0xfec0998129026a) (w 0x34f625089eb0a56 0x96c31b82290c35 0x102c00f802712de 0x25d436b85ef1a7a)) (q (w 0x27ac27b852b0846 0x34fe09a895312ee 0x4d44a983051965 0x13dc28985151a7e) (w 0x21ac3d588631036 0x1af418987d110c2 0xf8c12f4cb38d5e 0x34fe00f802717ce))) (q (q (w 0x35061fd84290e66 0x4d400589a71a79 0x14ac1fd81330252 0xc146304d3d93d6) (w 0x35164b489011a87 0x34f26a0c4a11a81 0x14546598d411a7e 0x1de418986af0a26)) (q (w 0x218c40d886b0f56 0x27ac27b86bd0a56 0x4cc09487d110c2 0x34fe30082c69967) (w 0x84c12e826d0475 0x34fa6a0cd25149e 0x254c47588cb060a 0x1e6439f87931a82)))) (q (q (q (w 0x1af429583fb0e6e 0x1eac43089eb09ee 0x34fe18987d110d6 0x9b414583b507c9) (w 0xed6527821304de 0x25941828c8912c5 0x258c3958d4492c7 0x1cbc1da825b0452)) (q (w 0x1cfc3ef87931a7e 0x3bc0a281470e6e 0x1fb41898cb301da 0x4a409a886b0f56) (w 0x14ac1fd812f0266 0x21844f584f70d7a 0xe3c1fa49638fa2 0x6f469fc2d31967))) (q (q (w 0x7c0138be704be 0x1de421487331a8b 0x4cc094886b0f56 0x27ac35e852b07f6) (w 0x144c28a84a110c2 0x218c40d84f70d5e 0x351469e4d478fa2 0x1eac3bc83131a8e)) (q (w 0x145443086bd10d6 0x206c27b86af0a26 0x1cca6a2c7d110c6 0x4cc0948d3d0852) (w 0x12844f5852b07f6 0x2eac1c683f09a7b 0x24026a3c3d9194e 0x34926a4c969175a))))) (q (q (q (q (w 0x2e546a34d4b8f42 0x6f411482d31a92 0x9c5f3825b04be 0x14546a28d3d003e) (w 0x1de418986af0a26 0x218c40d886b0f56 0x13dc35e812f026a 0xfc26a2c7d110c2)) (q (w 0x27c1dc80b714da 0xcb4142826d060e 0x82c5278213051a 0xe3c435875f0626) (w 0xa045f588e903be 0x2dc69f825e816f 0x2fac47488c903be 0x1e4c6a0842f0eae))) (q (q (w 0xfec39b87990e7e 0x14ac189886b0f56 0x21844f584f70d7a 0x82c19740b78fa2) (w 0x2e40f983f094db 0x97c15582d3013e 0x2eac1c68a6d04b6 0x143c24e84a5194e)) (q (w 0x2dc4c68a070b06 0x269c6a08429085e 0x2c3ab87990f26 0x5140a387370e7e) (w 0x351407080ed01de 0x4bc1fd896307b2 0x14ac09a81290266 0xc4c27b86bd0d5e)))) (q (q (q (w 0x206c435875f0f56 0x1f4443089eb10c6 0x300c2618488816f 0x34c40058733134e) (w 0x14a4094813507f2 0x232c18282c68173 0x23aa3abc95311d6 0xf8c4b1c9531a86)) (q (w 0x8a45f3812f026a 0x1eac013825f04b6 0x144c25080b9003e 0x15a443587790266) (w 0x21844348805016e 0x13dc28a86bd0626 0x1abc3e888631036 0xb4c0de8d46931b))) (q (q (w 0x1f4443587ab04be 0x2bfc6598d48940f 0x8a4169898d140e 0x2f9c12d825f037a) (w 0x4bc05c801f004e 0x218418986bd026a 0x15a443488050f56 0x21ac3bc8133016e)) (q (w 0x1abc28985150942 0x1f44431881b09ee 0x8a43958962931b 0x252c2c484cb0c1e) (w 0x3b442488631036 0x1cd44168743025e 0x13dc430800b134e 0x1e4c6a086af0d7a)))))))) (q (q (q (q (q (q (q (w 0x38c39b87990e7e 0x1eac09a813301de 0x116c2b1831310d6 0x1f4443488050a1a) (w 0x16c222dc529028e 0x2dc2b1845b08fa 0x38c39b8839025e 0x116e099898d01de)) (q (w 0x97c17082e309cd 0x120c6018757076a 0x14a409780b90e66 0x350430088170fbe) (w 0x1cdc3cc873f0f26 0x2e618981350266 0x1cdc41c812f0b61 0x2e423e847f0266))) (q (q (w 0x1af4357845b0a1e 0x1eac3f6886109ee 0x2014431881b10d6 0x3b405b87d110d2) (w 0x51c0a280e301de 0x29b412f40b7931a 0xe340fb8d4705a6 0x4bc09a83d9194e)) (q (w 0x1f4443587ab016e 0x26340a380ed01c2 0x264c171825c816f 0x23344b58c610452) (w 0x2dc06a88ed060a 0x21ac3d5812f028e 0x25da05bc98d0fa2 0x1e4c6a040b98e56)))) (q (q (q (w 0x38e39b873f0f32 0x8c46908a4f04b5 0x51639f8b0f0f26 0x178222dca0512d1) (w 0x972273c4e3037a 0x30a3abc25b149e 0x1a405081b50326 0x299a034c88918ae)) (q (w 0x59404982830df6 0xcb40cc819d0442 0xe14649882e8327 0x92c124816318ae) (w 0x31842e182c7036e 0x239446281e107a6 0x4d448f8305025e 0x1cca0ccc281016e))) (q (q (w 0x6620dac01f08a6 0x4cc0da8149039a 0x248c35e852b0252 0x21844f5886b0ef2) (w 0x1abc28985150942 0x1f44431881b09ee 0x58c6234199816e 0x6dc12584ef02ce)) (q (w 0xf4c63082c71112 0x157c22e85e700ba 0x122422784bf0986 0x142c36d8d310e66) (w 0x24bc49181430a4e 0x14542508869100a 0x15a42d584f70a26 0x7843e888631036))))) (q (q (q (q (w 0x4a4357812f11ca 0xc140cc85290266 0xa0405b8135123e 0xa041828192858f) (w 0xe141e78b788327 0x222427880690326 0x7c493814903a2 0x247c163801b0816)) (q (w 0x14544358779026a 0x206c27b85130afa 0x6642d587d110c6 0x1abc09788e503c2) (w 0x24da034c281016e 0x1a44628aff11b6 0x4bc4728135123e 0x1f44431881b09ee))) (q (q (w 0x5940d94069816e 0x315c15e804b0506 0xefc5eb833b18ee 0x4bc48f88e517ba) (w 0x77c140838d026a 0x34e2025c12f11ca 0x23141a18aff0d2e 0x247c472804b077e)) (q (w 0x1a44908135025e 0x13dc35785130afa 0x2dc3e888631036 0x1a6367824c8097) (w 0x3b44628c89187d 0x239a025c0b70096 0x305c2b740b7942a 0x16242b2874b05f2)))) (q (q (q (w 0x5ec6988837025e 0x1ccc214873f040e 0x14ac1fd81330252 0x144c09a84a113d6) (w 0x2184431881b0a2a 0x1abc35e84f70fa2 0x15fc05c8b5a8327 0x4a439984250326)) (q (w 0x1af429583fb0266 0x1454250886113d6 0x206c27b86af0a26 0x254205cc7d110c6) (w 0x64e49c88e711b6 0x232446088db11c1 0x7344bb8b5a8333 0x14ac21283fb0b02))) (q (q (w 0x15fc24441b389ee 0x10940d988d90332 0x2e40da87330292 0x4d443587791a62) (w 0xfec09781330252 0x21844f586bd0a56 0x1abc28985150942 0x1f44431881b09ee)) (q (w 0xdf413c87d68173 0x2b2c18d82fd0512 0xc6a0ccc9771276 0xf8c49d81990302) (w 0x13dc289886b0e92 0x1abc3e888631036 0x1c1c18d41998556 0x2532126c93b0367)))))) (q (q (q (q (q (w 0x93417183df0636 0x2f9c12d825f0332 0x145405c801f004e 0x1de427b86af0a26) (w 0x206c43587490f56 0x64a05cc7d110c6 0x3c449d81998e56 0x12c09781350172)) (q (w 0x93600b885c8173 0xb5c12e82b10175 0x15943a582fd0f6a 0x162404481d5090e) (w 0x258446d89d684f3 0x9e42c08b5b11f2 0x10941038d25041a 0x1ccc0a4842908a2))) (q (q (w 0x1eac3bc8d3d036a 0x4bc09a886b0ebe 0x34c441b873f07b2 0x1d4c39b87990f0e) (w 0x14ac1fd81290e6a 0x4cc43089eb0d7a 0x1abc28985150942 0x1f44431881b09ee)) (q (w 0x157c42d88f884f3 0x113c2128b5b037a 0x15fc0da87330292 0x14542be84a104f2) (w 0x1abc28586db0a26 0x21ac3bc81430a4e 0x4cc09488631036 0x1af429583fb025e)))) (q (q (q (w 0x1f4443089eb09ee 0x1d5c1148bac84f3 0x3c40a3893911ce 0x1eac39f879304f2) (w 0x4cc094813510d6 0x1af429583fb025e 0x1f4443089eb09ee 0x2842db824c828f)) (q (w 0x13c401485e509be 0x72c5dd888b0cba 0xe541c988c7044e 0x25044a883bf07e2) (w 0xa040de893911ce 0x93624385888053 0x1f543ec873d1026 0xbf40c0828906fa))) (q (q (w 0xf640148acb0636 0x348a0c0c2d30afa 0x239c4a088c7077e 0x2e540d9857d1272) (w 0x96c12f82ab0302 0x101c250840b004e 0x1645f385130a2a 0x2e40a3801b01de)) (q (w 0x13dc3578135025e 0x21ac3a487ab0ef2 0x12c3e888631036 0x157c27381488173) (w 0x1ccc22780611806 0x50c29381290a52 0x142c1fc81330b56 0x144c28a84a10afa))))) (q (q (q (q (w 0x21ac3bc86af09ee 0x21a440288631036 0x51e05c86db0fa2 0x25320c0c73f0605) (w 0x24ec07881b38e5e 0x9e60a3804b01e2 0x13a42788011012d 0xa9432e86f30abe)) (q (w 0x1c4c2f2819d0bc6 0x7dc2cf8979072a 0x2ab45d080978502 0x142c29385ab01c2) (w 0x9e436d81430172 0x51e025814701e2 0x231a13cc3e31275 0xa41df8b951a46))) (q (q (w 0x24e4473894104f2 0x2f9c0d181350036 0x144c203857d0172 0x97c16987790816) (w 0x13dc0778515004e 0x1eac35788631036 0x16402587d110d6 0x1824692401b828e)) (q (w 0x1db43d684cb0f32 0xa612d825f0556 0x18241df8c9d138d 0xa4325896111f2) (w 0xbf41ef82890ade 0x2b2c18d82f90d22 0x96c12f82290036 0x68c25080270a52)))) (q (q (q (w 0x144c28a8569026a 0x4077805917ce 0x1abc05c8147000e 0x1eac3bc84f70d7a) (w 0x218c40d886b0e92 0x1e3e888611092 0x34c439984250911 0x6e1fd81330252)) (q (w 0x24dc17c837110e9 0x3c449088db142a 0x4d448f86bd123a 0x1c025812f11ca) (w 0x13440b984f28053 0x157c1ca80b30bd2 0x113c46281d5126e 0x1ccc2c0857f0f0e))) (q (q (w 0x149c285801b0e6e 0x15f449789230286 0xf6409981290942 0x6e09788e503da) (w 0x1a5c4c58aaf0689 0x2e6140871307e2 0xd8405c8707126d 0x9c565831b05f2)) (q (w 0xefc0da81490036 0x247c472802903da 0x4d40948133025e 0x1d243bc86bd0a56) (w 0x248c43089eb10d6 0x144c28a84a10afa 0x13dc357891d01e2 0x12c3e888631036))))))) (q (q (q (q (q (q (w 0x2a3200dc0070db6 0x1a7c2af84ed08d6 0x236c39085e30bca 0x23940f683bf0da6) (w 0xa409a812f123e 0x149c285801b0b56 0x144c28a84070afa 0x1abc003891d01e2)) (q (w 0x1f44431881b09ee 0xa0436d81430096 0x30f45ab883e8037 0x32c09b88eb03ce) (w 0x227464488be8053 0x236c44f404b914a 0x4e409b80b9914e 0x2e6c1ea8c328197))) (q (q (w 0x22d436786750fd2 0x32c3a18489085e 0x81450589ff1522 0x13dc35e852b0086) (w 0x236c47840ef8502 0x282c5c4414792b2 0x9e6140897f12a6 0x2324158c2811711)) (q (w 0x15f43788a0b14ee 0x287c66788ea858f 0x11ae2768c20870b 0x227c273c3c71a45) (w 0x22745a688a7027a 0x1d2a325c8af114a 0x1e6c6a046fb8c06 0x1f5e3dd880d0f1a)))) (q (q (q (w 0x22ec01382e304bd 0x32c2c081b501de 0x1eac10288bf0096 0x10c250857d10d6) (w 0x1f4443089eb0a56 0x32e45284f70d7a 0x1e843a181391a81 0x33223ecc4890f2a)) (q (w 0x1cac06547df8b6a 0x218c40d85130a2a 0x32e27b86af0fa2 0x7b4691855f0bc5) (w 0x22742e18813878e 0x22fc09e8b95113e 0x22a45a68a05114e 0x142c36d88a50196))) (q (q (w 0x206c289857d0a4e 0x13dc35787d110c6 0x25bc50f80288197 0x42452a40298e66) (w 0x1d2c19a875690b7 0x1cfc24c87931113 0x216c4a981390e86 0x13dc2b285811196)) (q (w 0x114c21487d91276 0x24ec4bf8029084a 0x3502014c0430942 0x151c24c878d0f42) (w 0x14c4fd88c08fb3 0x18144ff87570736 0x2a7c2b285810e96 0x1e542be84f7085e))))) (q (q (q (q (w 0x156c250840d0fee 0x9cc590485b828e 0xb840e786ef076a 0x120c032874b058e) (w 0x216c2198d41040e 0x64c3fa80d109ee 0x1ccc09c813712aa 0x1e5c3ee82050086)) (q (w 0x1d443ca87f10fde 0xb1e250840d0fee 0x1f643a585650fad 0x22221dac0e301a2) (w 0x1bbe24c87930aca 0x4e43a1873f0912 0x10942298429076a 0x81427b8029058e))) (q (q (w 0x9e2014c0430942 0xb1e49d8385027a 0x1d2c17c8a6b12c9 0xea40d843b58aca) (w 0x50404e81c302ba 0x20b43b4875b0b12 0x1eec40684890eda 0x352c24c409d840a)) (q (w 0x6c23a8c25b0c0a 0x5040e183a902b6 0x1fe43d686870b12 0x10bc69287990f3e) (w 0x1d441da809d0992 0x8a4155804309ee 0xb8c16d82e104b6 0x1ff4103409d84be)))) (q (q (q (w 0x120c2b284330e96 0x156c2788a72876b 0xb8c4d48b8516e6 0x97c163809d0662) (w 0xc205801f004e 0x1eac3f686af0052 0x12842be886b0f06 0x1f4443089eb0a56)) (q (w 0x2e2a014c4f70d7a 0x24ec65389530212 0x9c12d409d8502 0x6d421482310e66) (w 0x102c2128bf2858f 0x1da62ad8a7e8eb7 0xa437e872b1701 0x218c40d85130a2a))) (q (q (w 0x32c27b87d10d5e 0x1cfc37740298036 0x13dc205875b0e86 0x10c09c82c7036a) (w 0x2d3422d42c78942 0x1bbc5bb89388ddf 0x255468a81928ddf 0x293c3c68735026e)) (q (w 0x81412e825b004e 0x28140c947ad8086 0x1eb40da813712aa 0x15f410286ef0452) (w 0x1bbe1ec80430942 0x7f465985171201 0x156c2e18c808f5b 0xb4c3d6894111ce)))))) (q (q (q (q (w 0x6d4399802704be 0x1bbc09e8139058e 0x21ac3d582050d5e 0x14ac02184a10afa) (w 0x1af43e8886113d6 0xe3463f46ef89ee 0x329c0f881090fca 0x231a3ebc28107b2)) (q (w 0xa043eb8939120a 0xa040fe8b748faf 0x18dc2f78b5e8fb3 0x239c27389408fbb) (w 0xb4c273c7d9118e 0xb1c399802704be 0x1abc3eb813d0272 0x15f443587ab040a))) (q (q (w 0x27ac29580430942 0x13dc35e87d110c2 0x4e43eb42c78036 0x1bbc5ca82c7036a) (w 0x6c10280cb0052 0x144c28a84a10afa 0x10c35788631036 0x1f4443089eb0a56)) (q (w 0x273a014c4f70d7a 0x1bd452540cb8e5e 0x28e4659832707de 0x236457f89d7071e) (w 0x32c4bb81fd13ca 0x22dc4a4874b05f2 0x6c014864f0c9a 0x218c40d85130afa)))) (q (q (q (w 0x1af43e888610d5e 0x1db2014c28109ee 0x1d2a163c42f045a 0x1f744e446ef869a) (w 0x28f445f476d9352 0xf0419f47dd914a 0x1ff65a689688ff3 0xa0a42dc24b0c35)) (q (w 0xa0419f83b7077a 0x23365a689649113 0x3cc2c0858517e5 0x248e00e8c06920b) (w 0x258e00e802304bd 0x29ac00e80231829 0x254c2c383051172 0x21ac3d5857d04f2))) (q (q (w 0x241462042798fa2 0x15f41c289ff084a 0x117c50f498d92ee 0x742f285e309c6) (w 0x26344bf85871172 0x4f447581e70b86 0x15f410288a904f2 0x21a440280cd0a1a)) (w 0x21844f5852b0086 0x9e627b86bd0fa2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150150839503328814783444000325636),(3,50779349004302458756079641),(5,1805979735667294212),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(13,6198651001501764984857),(20,3407744426338527382975780057587732),(23,954875284611965065),(28,108312969494662),(34,4549754935427825069846881310641578529901584412),(37,684615316571127832),(52,70126220951332925597876358),(61,761195758468890769),(75,5132063715086637315819705837224084),(77,673463561658670725436381659143),(78,7084238810235451899932),(86,932349588215693471),(91,824257699801104414),(92,1139494272232570904),(95,128655679742124),(101,8121049153),(105,12544308438262509412371),(106,1491011),(109,15973466271),(111,9335115471769868869828),(113,402911604467305548627056548968544038076420),(116,10330320812410021150725),(119,255937895151159081021337783677990684667168083878805508),(130,7969952822025031950483),(133,9335025395928627650713),(142,954848893111279751),(143,954862087519273109),(145,954862087519248519),(146,99517144965267),(162,27038940035552090550680900675133361399526603145220),(163,1139520661719793694),(174,2150128559605231334346751075393563),(180,9224371956933029240979),(185,1139529466739392672),(186,117110941622420),(187,549711270947254738864305225870),(188,120960977617050),(192,163425616602537183589726994436),(199,837758051981418645),(201,810716106271916062),(202,16980123821),(203,4746633559128757341112566428147860),(204,6641372837828102619166),(205,4462669911486872350414054800638092),(217,98964167204916),(218,22972210321121080456060934),(241,972894631594926228),(249,869283249304879120),(257,1139516819134160945),(258,548888),(259,27112816739),(260,26643054691),(264,1315075283132653572),(265,1315079681447600132),(268,846776247090651269),(282,11437445232199360462895),(284,10847144912192706764806),(285,10847144912193109417990),(294,12839492380485755699228),(304,1035925232752582793),(308,70124781911624448283377800),(314,1139516821348810909),(316,17540038030125249500294733085557042353201177886741),(319,864795044384989340),(320,235),(328,130870204740245898366582796),(332,1067459227310989472),(344,12282405036),(346,11437512780695877312527),(348,1753257968495126248690778603419513006452332608870556942340),(349,130870278536229392593764366),(354,135252212621487),(355,144296839210555928168030771995941166981159),(357,999917878961578119),(360,1053948427824783505),(362,14905446628855839596585),(379,864796143695265936),(385,14905230450026009223186),(392,619044376919470616649068347538),(397,1387141674136010772),(401,9150274193224595308596),(413,12752183462),(417,135252682399925),(420,11437512783995016241190),(425,1270082716897075218),(426,130870721258093759498174490),(429,11400610305692517679124),(450,8117432167678129733662),(460,139100369068205),(464,76169411045732989051043988),(470,93696104744499372399837215),(474,562166078619340251053111152181680869359622),(476,1053948428495978655),(477,128655814025388),(491,76473634888614243275817118),(494,139104999669917),(499,1139539361538695328),(507,139102919516314),(510,1139529467276435661),(512,108311694327940),(513,109411205955716),(514,116008275722372),(518,1459208065542299652),(519,8117540287063462060180),(528,954875284611965060),(531,108203214796074095909396553),(536,12027664488512367419431),(537,12027736546106405347334),(539,1044962122311262409),(542,14027448510),(545,118210990170247),(547,1035945575865450695),(548,40878466961410820634091620507504132230),(549,1035941177416278150),(550,1035945575865442438),(556,1040449724912705683),(557,8117436687227991064630),(565,981899631557943408),(571,1139516820744773780),(578,287227781813447340498492997652),(580,15053020595190753755202),(582,112709740839044),(584,113809252466820),(586,108203399286036679835312166),(587,120406322233476),(588,27381252195),(616,120960776265888),(627,544751954450306731087952592924),(644,981902380739747986),(648,1531274456545656852),(651,106114684543129),(655,990910679572709523),(663,122060287959238),(665,1108004270019068111),(666,14430101705),(670,977398225181523992),(675,26106183779),(677,16913375373),(683,389327891109150983242244042177918917541894),(692,12544308439912179998740),(695,864788990829002777),(697,11363716799950899027988),(698,1535794001306615912),(700,6896554103701217329245871141478485),(758,186922681524277),(762,120960709206217),(797,990910679170424985),(802,136903694819497),(805,544751953564565777974487646232),(808,589409937122046750692538403706212561788964),(809,110513871986841),(810,810742502202318997),(812,1639371844329504812),(813,1639378441399271468),(818,138554371571884),(820,74357129116450766441275526),(822,1648379043718676558),(823,1648379043718479918),(824,1648378493358686254),(828,131407076245678),(833,1387163114612752404),(834,1693419988264484949),(835,3318039),(842,126035018231867610875183154),(869,1261096415543894036),(887,1022574140041488761575499587634),(893,8376937259345317341090140427706418),(907,968384432145957017),(913,15973728446),(914,1035927980457377879),(921,22972247214609227875139588),(922,1751936540138848260),(923,1769950938648330244),(924,1787965337157812228),(925,129757942939685),(926,1751958533056086060),(927,1823994134176776196),(928,3514653),(929,1842008532686258180),(930,9076852027195366039700),(931,689132664120836148),(932,3547445),(933,124826092412252981700476978),(934,178283313818643190094904737796),(936,6003850764132599520923026511167494),(939,732948758678933967724783665156),(941,144294679154210597108698960016868626284550),(942,3481873),(943,3547409),(944,163423802254450952530827460612),(946,3318037),(947,19949268407122526182883332),(948,905310946544746641),(950,891803993201492040),(953,2629913),(955,3514649),(956,3547417),(958,2793757),(959,117111478493331),(960,3547421),(961,3547423),(965,3350817),(967,3219749),(968,3285285),(970,3350821),(971,3186983),(973,3252519),(974,3285287),(976,3350823),(978,2531625),(979,3481897),(980,257515709381291302889053274120),(981,3547433),(982,7121258460751732899870),(983,126034501461787381667758092),(984,1783483730447679532),(985,14757656497436332810258),(986,1819512527466643500),(987,1842030525603495980),(988,124826092160020613624643610),(989,14352044320389790793794),(990,14499618272979467206722),(991,14794766178158820032578),(992,14942340130748496445506),(994,2531609),(997,28317910111549796070685366212282779530186689921028),(998,3383607),(999,3547447),(1000,1693419987324821589),(1001,137455665397950),(1003,8117436671276549046300),(1004,106115020226713),(1005,3350845),(1006,869278299288141848),(1007,1004415980292735000),(1010,8117436686676624883865),(1011,2629941),(1012,139104731644094),(1014,3547457),(1015,3187015),(1017,3285317),(1018,3318085),(1020,135252883726514),(1022,1135013221117165622),(1025,3481929),(1026,3514697),(1028,1053969319149887660),(1029,1801508028924248122),(1030,14610298737421724516418),(1031,1837536825943212090),(1032,1819522427433730106),(1033,5030587293581873214118360373239960),(1034,277330608654923736974124138512),(1037,3416405),(1038,103065538357668497993728060),(1040,3514709),(1042,2810197),(1047,756685010740740136),(1050,900800198816596040),(1053,981901280825409620),(1055,864771401797632064),(1056,1134987379439861884),(1057,80273342496880),(1058,981902380337037398),(1059,819735405523927094),(1060,3383655),(1062,3481959),(1063,120960239009951),(1065,1035908187637710950),(1067,3481969),(1068,684627416702812184),(1069,74357498236005667501957255),(1070,810728206269186100),(1071,69521204589670400959856808),(1074,819741999438938137),(1078,419247152002633912475140212974033521770502),(1079,1117012568181407864),(1080,16980222140),(1081,128657827397767),(1082,36574359943351278141587476),(1083,127558852575396),(1084,3416445),(1085,128655142830252),(1086,106115489980583),(1087,118761215746193),(1092,1107991623487602860),(1096,900799093062967305),(1104,120960709157065),(1109,15384967400829514850324),(1110,299617156656046276470695698461),(1116,20106683039604657009802977272479784964),(1121,1139537164461859022),(1126,106115019702326),(1127,8486403092793753395252),(1133,16980041887),(1137,127006546518191),(1143,711649014467035166),(1149,8523395679932774604953),(1153,1053948427958984857),(1154,2150165700526935801809428260470790),(1155,1053964370877759660),(1156,74960817064825511073480744),(1157,138004749852849),(1158,5132068671074418692135377921409044),(1159,1139532214645030940),(1160,990910678767501457),(1161,139103120580767),(1162,7261870196599025378302320429162534),(1163,136354877857879),(1164,886400735498763035597200875593),(1165,1139534964633034930),(1169,10920940888539839766533),(1170,1130525565012910257),(1176,462803294684607349718762296454018997731332),(1182,138554371571901),(1183,118210453307551),(1189,555397317357814417323872554587398131433476),(1194,1134975279442591774),(1195,8633945524590527905937),(1201,10920940892388331790341),(1206,869295345209041056),(1212,139104060186781),(1216,1108007568822436055),(1217,1139539361538695313),(1218,31240913386211602475062111454513679122098863259652),(1219,32040039506528530462162974),(1221,9335106464568734785710),(1223,16711868629),(1224,4549814825290800053305911852762315944169586692),(1226,2150190453584585897409895756611588),(1228,1116972980930379896),(1230,139104731513022),(1235,8377625554007159994497039079997458),(1241,1022574140041488767624826994738),(1247,307041169708493860410606764060),(1256,990910679572783237),(1258,34438015136444262051601588012094350313549832814596),(1260,139104194715870),(1264,1035927977974374454),(1265,11363577188362450542617),(1266,869294245831483545),(1267,9076770979996205965510),(1268,972895731106570438),(1269,3383639),(1270,131401304367238),(1271,15973728467),(1272,16980476124),(1273,12544308438262644121620),(1274,122060287959250),(1275,93091568025196665124397081),(1276,1134995625105424414),(1277,118757927362696),(1278,119305065267224),(1279,16980345020),(1280,990909030104211609),(1281,1116981226327506974),(1282,139102986444981),(1284,120960776151199),(1285,139102986346669),(1286,626464158694615534887632552008),(1287,76171551115762211568451614),(1288,1648378493358686247),(1289,6937396204549923920748881704837128),(1290,12282380447),(1291,1049422284114690072),(1292,1049444271125954600),(1293,139102650900663),(1294,972894631594926281),(1295,977386682523910208),(1296,977367990826237982),(1297,16980476092),(1298,8560329682331811217544),(1299,14430052487),(1300,7121168378863580069916),(1301,135802303979668),(1302,1053948428160475305),(1303,2040040),(1304,1040451924943102153),(1305,977366891314610204),(1306,11363739315200122454036),(1307,16711876791),(1308,1139548159443738805),(1309,1053948428160475281),(1311,12752183474),(1312,104465886945415),(1313,12953313422),(1314,139102986346653),(1315,905316444572688532),(1316,9335025395928627650708),(1318,3416373),(1319,1315079681783144452),(1320,12581201904967103053844),(1321,8523301094992603586692),(1323,104465886994601),(1324,1108016912255041711),(1325,16712007896),(1326,810736453880905780),(1327,963858841211682880),(1328,13909367499717016698900),(1329,9150454357554480742416),(1330,1139539361538695321),(1332,101552757571491347288137769),(1333,12282380454),(1335,2040024),(1336,16980287676),(1337,118761215746201),(1338,120411020066971),(1339,139104999612573),(1340,83571004416024),(1341,972877036053012627),(1342,972894631594893460),(1344,127558517137613),(1345,1044959372659728548),(1346,11363716812595618291732),(1347,139104731644126),(1348,959372833770766469),(1349,103366375415981),(1350,9298212983020935807172),(1351,9298226493818341236872),(1352,1139539361270243502),(1353,100617461989524),(1354,1139538264241840324),(1355,1139538264241840292),(1356,11437512784544503603238),(1357,1139539361270186141),(1358,32702415023542671729326757736682564768141433520132),(1359,262470492037476336092465086468),(1360,1053946778691666089),(1361,127558517030949),(1362,1071984270166646959),(1363,76171071275208273185276037),(1364,16845750444),(1365,1053948427489239197),(1366,810733700538114069),(1368,8191210155471317229725),(1369,299617157098853683939135242248),(1370,103366375415972),(1371,15975348768584749072392),(1372,8634116660276118233255),(1373,117659958976631),(1374,99135754459968184181399577),(1375,26296571794562482897592324),(1376,1053948428361834670),(1377,7084401004151520624668),(1378,990912328638914717),(1379,1044959372122628260),(1380,99517749108884),(1382,1139538264241578148),(1383,8191210140627843129491),(1384,841853937175216225655544520786),(1385,14430126278),(1386,1044959372659425413),(1387,990910679572709509),(1388,120960574963913),(1389,8523260544995784310824),(1390,135254830145749),(1391,113260906021007),(1392,139102651064516),(1393,113260906135695),(1394,1337586683192967176),(1395,279796513545776008663348224020),(1396,89464679944432381115809817),(1397,16711876809),(1398,2040009),(1399,8633945525689905315985),(1400,102763306875727298473205780),(1401,12544348967910376710169),(1402,1139539361538678944),(1403,1053948428294553745),(1404,2040023),(1405,1053948428294545553),(1406,99136086640974748803276808),(1407,12544348966810663755796),(1408,120960172236960),(1409,16712122581),(1410,1076488969305669804),(1411,106115624181920),(1412,9076667379609771442320),(1413,137455463833759),(1414,136902083264576),(1415,252563344724350999821138575364),(1416,8633945526239661129876),(1417,137453383458999),(1418,106115624206495),(1419,869298644079460476),(1420,2040039),(1421,1053948428361777309),(1422,137455463809183),(1423,1053948427489362077),(1425,16712122569),(1426,1040437629077045417),(1427,16712122521),(1428,972869339471618183),(1429,8633945521841279074461),(1430,1053962173599064197),(1431,990910679036272800),(1432,1139529466739499168),(1433,869299743522979870),(1434,2039961),(1435,136904633532440),(1436,9076870067985173766183),(1437,16711999704),(1438,118757994471557),(1439,846776246755106969),(1440,16711999641),(1441,106115154436256),(1442,139104999932077),(1443,1022438075987951764),(1444,106115154460838),(1445,127006345191605),(1446,12953510069),(1447,106115624304793),(1448,58337533809459526922141820),(1449,1139516820744831124),(1450,6896633338210592205112012689809490),(1451,972888031169290375),(1452,106115624206489),(1454,124807187701924),(1455,1044962122311188646),(1456,1067471872902930592),(1457,99136086640974748669059080),(1458,124806717800596),(1459,1126035159524974767),(1460,135254829883551),(1461,999920078052122781),(1462,1017921279804940452),(1463,106115422920873),(1464,106115154444448),(1465,100066162245719),(1467,12953510054),(1468,8191210148874247463057),(1469,139100503294127),(1470,1139539361270259893),(1471,105561505865792),(1472,138551350992960),(1473,14497276114),(1474,79169199677481),(1475,103367511472574634396368969),(1477,128655142854804),(1478,1134986279256465449),(1479,954842291477291049),(1480,1053948427489345695),(1481,1121524410521272344),(1482,102763306898245296610058260),(1483,16711606425),(1484,1139529467276443796),(1485,1139541563313414316),(1486,16980082797),(1487,98964436099124),(1488,138550545686580),(1489,1139539361538744494),(1490,106115490046112),(1491,12544348966810663952413),(1492,1135011022027219100),(1493,106115690315806),(1494,106115154362527),(1495,138546787590209),(1496,16912425025),(1497,109959283810345),(1498,419247151739009632069724114447339360550918),(1499,1135007172259709015),(1500,138004548583588),(1501,1139540462862368932),(1502,9076852048635373125791),(1503,841875394796600938701922123796),(1504,136901949841589),(1505,16711753911),(1506,9150589481488167305336),(1507,139102650900639),(1508,7084274891259944075280),(1509,1139529467276443844),(1510,16980476117),(1511,65289669037080275546341511),(1512,15089819494550180372486),(1513,981897982156210240),(1514,869298093987979421),(1516,127005875388585),(1517,14497276051),(1518,103366375415956),(1519,8560194570494699405465),(1520,108203214755541697383784486),(1521,19948899517284195091136516),(1522,13208400238713586335751),(1524,869298644079050780),(1525,1139516820879220884),(1526,1697874653382606856),(1527,11364000557514084491284),(1528,11437841578103627202598),(1529,262470492037476332790507159556),(1530,990910679237533853),(1531,1139516820879220900),(1532,139102986404019),(1533,990891432146198592),(1534,2039977),(1535,972888031773327513),(1536,703169589535524665697258078220),(1537,99135754491495030974652441),(1538,10330505466592283009044),(1540,118210252169397),(1541,8117535783463230546077),(1542,12839492372788234780700),(1543,70730204196258027646017668),(1544,869298094457880751),(1545,999917878962176183),(1547,66524815999006),(1548,89464348038150891455676424),(1549,138000857333908),(1550,1108007568553951303),(1551,108202698242201285109932073),(1552,119860593524848),(1553,8560262142083443769477),(1554,1126035162209697998),(1555,118211661054084),(1556,963857187447693337),(1557,12544348966810663755801),(1558,1044962120633229447),(1559,9076653868811560542377),(1560,16711868569),(1562,999917878425231520),(1563,972891332455694495),(1564,110512261300377),(1565,1035950524204638342),(1566,7969898762884168753285),(1567,138549740380200),(1568,1139514621720789020),(1569,4300366066397728973297321344311428),(1570,4381525421418350378099866479042704),(1572,139104999669933),(1573,139102986404013),(1574,7785431306752970793092),(1575,135805256892580),(1576,1139516820879024281),(1577,869299741644218392),(1578,756671264898752552),(1580,810740302977540228),(1581,131407076384942),(1582,139102516682909),(1583,1693419988130267191),(1585,1053964371548692637),(1586,139104932839614),(1587,139104060407987),(1588,8117436686677362835496),(1589,120960574890132),(1590,2040021),(1591,139104060350652),(1592,136900472651816),(1593,100617462030484),(1594,14430027929),(1595,100617462063261),(1596,1135023667215736916),(1597,954848886466486293),(1598,990910129481719961),(1599,70729281737444505093890196),(1600,999920078052401305),(1601,122060555944017),(1602,16712122473),(1603,1135043453593198657),(1604,16980025501),(1605,1135043458425094257),(1606,16980082861),(1607,12581201908815595192340),(1608,999903582626250911),(1610,138555109671032),(1611,1040453574210543748),(1612,103366643851433),(1613,8117540287063193264261),(1615,591805464962424588981524570308),(1616,1071984270166999238),(1617,103366241099924),(1618,139102986444957),(1620,15973605566),(1621,1044962120432017577),(1622,14429986975),(1623,136902150922388),(1624,16980344893),(1626,11363577191111095369757),(1627,120960776331424),(1628,139104932454559),(1629,16980082845),(1630,999917878424895633),(1631,1139545960554815687),(1632,8744747577974843482260),(1633,999920077515530397),(1634,972894631259308180),(1635,4746561748331088942179590742327429),(1636,981897982155882520),(1637,99517749076116),(1638,135801834119316),(1640,1126036811477139662),(1641,14161526943),(1642,13872496543863465910313),(1643,1139516820744904852),(1644,1053962173599522951),(1645,126451958227017),(1646,1693419988264484917),(1647,245138425051357206955090681877),(1648,9335178529861501706414),(1649,1139541559890772080),(1650,120411020517574),(1651,815249400700018821),(1652,19949194611139032291262468),(1653,127006882062505),(1654,138551350993009),(1655,16040902799),(1656,12027736547755672788998),(1657,16711852215),(1658,17614096571487847391846150224063021060),(1659,3791296845040390002765814717956572204096831517),(1660,1139538264241643693),(1661,106115154436265),(1662,10330307299411780313096),(1663,66498890031625530464845957),(1664,118211795820692),(1665,16980304062),(1666,10957888430329154650148),(1667,139104194715838),(1668,1067469673342738564),(1669,9076870063036634284222),(1670,761196308224704647),(1671,869299194304921649),(1672,990909030104375444),(1673,1139516263136411678),(1675,32040297801484556246286402),(1676,9076838537839242788999),(1677,93696104915640006664953897),(1678,10330316306611035054088),(1679,1035941177416278159),(1680,89464348038150891925479432),(1682,6004321182859828938078344638955526),(1683,2150190453584401461496005454520324),(1684,16778715295),(1685,89464347903039054343864345),(1686,3300654586388159899674493626128887334977028100),(1687,99135754491495030840434713),(1689,1139510773430009884),(1690,89464347790445215033270289),(1691,626464157476630468185081511990),(1693,1000343805319901705229530447876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613616,get4 s2613616 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613616 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34cc4c6c30514d5 0x1cac4c68968938f 0x109440a845e940f 0x8a44e38a06902b) (w 0x22e400e802304b6 0x271e3e8886b0f56 0xb5412e80bd00c9 0x6c41d783a90476)) (q (w 0x13042648425085e 0x1d3c3cc89a7120a 0x1d9c39b873f0016 0x3cc0bf818302fa) (w 0x33410286af138e 0x21ac3af87830f56 0x21844f5852b0086 0x19627b86bd0fa2))) (q (q (w 0x1d2a0c1ca4511b9 0x26a24e3c64f0c9a 0x205444b8b730ed2 0x27742c1857f138e) (w 0xb8c19a81831176 0x8c4b1825b05c2 0x81435788b9003a 0x1eac286857d01c2)) (q (w 0x14ac434880510d6 0x19419884f70d7a 0x1da63e8886113d6 0x221a077c8b701dd) (w 0x2de240ac1e703f6 0x2dcc54885c307aa 0xb841718815112e 0x2056140857d13fe)))) (q (q (q (w 0x1d2c482842f0931 0xe9c1998811138e 0x6140bf84f707ca 0x1cfc3a185870b02) (w 0x61602180cd01e6 0xcc42be881501dd 0x3cc2c28581027a 0x13dc4f5852b030a)) (q (w 0x1f44430886b0fda 0x277435786bd040a 0x1da42c3818505c6 0x814357827900ca) (w 0x21ac3f680290036 0x1f4443089eb0a56 0x26b2032c4f70d7a 0x287c2bc40ef8ab6))) (q (q (w 0x206c287805308a6 0x27ac29586af10c6 0xcce27b86bd10c2 0x15e65f58477114d) (w 0xc6a16bc2d70f61 0xc6a408c20d06da 0x1d2a40ac20d0512 0x940714a3d99be)) (q (w 0x231c1018962948b 0x291428789051172 0x14c4a084250852 0x1abc0a9814f0ab6) (w 0x206c43587ab040a 0x27ac295804310c6 0x13dc35e87d110c2 0x3340708949114a))))) (q (q (q (q (w 0x292e2148d248407 0x2f43a64a5588a6 0x114c077815694cf 0xb4c114825d00a6) (w 0x27e41df83eb0676 0xf6445f89691202 0x29fe2c0837c94db 0x156c0298a4b1359)) (q (w 0x22fc0fe8153029e 0xb1c3cd8d249497 0x27fa163c25b0f62 0xa04557c8dd1536) (w 0x97415986809597 0x2b2c5d842b385b2 0x1ed415482b30e62 0x15fc3a5865b05fa))) (q (q (w 0x114410385650b02 0x6d439984290eb6 0x13dc35e86af041a 0x215c43587ab10c2) (w 0x12842be87d110ce 0x1d0c44088510e7e 0x6d452a8732836b 0x1eac10287370f32)) (q (w 0x144c28a84a110d6 0x10c35788631036 0x1f4443089eb0a56 0x25fa0dac4f70d7a) (w 0x1c1c4ff8a6d1762 0xbfc09b831f06c2 0x1f5453f4a6d8afa 0xaac1f0873d058e)))) (q (q (q (w 0x97c17e8707102a 0x7c190831b04b6 0x128410281b5041e 0x27ac2958a6d0086) (w 0x144c28a86bd10c2 0x1d2427b88631036 0x1abc3e8886b0f56 0xb1e0658976836b)) (q (w 0x271c36982f90ff2 0x218435e81b512c2 0x6d627b86af0fa2 0x10323eac6d30ff1) (w 0x20cc3dd87f3084a 0x1eee2508589105a 0x1fce21284291a2d 0x2a7c3f8842f0a8d))) (q (q (w 0x1c0c3a587f3081a 0xa23ddc4a10f76 0xf920dac01b036a 0x9741d7874d0392) (w 0x1cfc39c82d50f62 0xea43dc43af840a 0x337c1038605075e 0x13dc2b285670e96)) (q (w 0x3dc10280e70e7e 0x1fce18c8317041a 0x25946718b051391 0x2ec4140872f168a) (w 0x1d2c373880f068e 0x1af4357842919be 0xeba1a3c72b09ee 0x17a21d7c205132a)))))) (q (q (q (q (q (w 0x26a445d84f10ab6 0x6f40e48815912e 0x2124305825307ca 0x22ec0fd881494db) (w 0x6841f282e1170a 0x686536868d0f72 0xebc13983a90cde 0x162423e8347161e)) (q (w 0x83418b83190fe6 0x218407a86bd0d5e 0x1f4443587ab0fda 0x20dc07380f70ece) (w 0x8140218bd110aa 0xd1e397872b0afa 0x2ec4140872f155d 0xb5412c823b0552))) (q (q (w 0x159440747b985fa 0x1ee418e874b06c6 0x1af4357842919be 0x1eac43080f509ee) (w 0x2f443e8886b0e92 0x3dc39b87990e7e 0x1ee6395857d01ce 0x1cbc4b286d30ca1)) (q (w 0x1d340e483e5074a 0xbf418a82d504be 0x81439f87ab0fda 0x2c3c23e80448ca3) (w 0xdb41b18259132a 0x1ee4328831d07c2 0x39c07b80f50d5e 0x1f4443587490f56)))) (q (q (q (w 0xd1c395820517a2 0x10c07380f70ece 0x12041264045840a 0x20dc07a872b008a) (w 0x116102804317a2 0x117c33882570d01 0x203c253849f04e6 0x1bfc2b287310b12)) (q (w 0x10942148cdf0e96 0x215441b80f509ee 0x93618b850d1102 0x26443a5842f040d) (w 0xd1e27b85830dfe 0x254a328c6d30689 0x1fa23dcc8c9072a 0x1ee4369872118b6))) (q (q (w 0x17a23f9c6f10e26 0xe943f9481583fa 0x1a043a680b50576 0x81415482d904ba) (w 0xb2419d40b58f56 0x1c4c13d87b91736 0x1fce14086f10fe6 0x2d41d283550f61)) (q (w 0x2d610287390fe6 0x26b40fe855b02a5 0x2d21aac8bf19da 0x1d2c30086030c0a) (w 0x195c2b28567076a 0x2d62be86f10e1e 0x94c1dac6070d01 0x159e1408b9a84a7))))) (q (q (q (q (w 0x1fcc302c281017d 0x11f458786010c0f 0x1ee415180b50b12 0xd5437887130e1e) (w 0xc6412683470e62 0x1af4357820d062e 0x21ac07a80e109ee 0x2014431881b10c2)) (q (w 0x1f44433885710d2 0x20dc07b80e70e7e 0x15f41028bd11102 0xb7c16c87b0816b) (w 0x129e253865a8fe7 0x8ec508826d0d02 0x8ee39887f304b2 0x28462c1857f1019))) (q (q (w 0xbf4377c6ef0639 0x349422a8a110476 0x13dc212842919be 0x220442a88510e72) (w 0x3dc39b879917a2 0x1814328423b81ce 0x1c3c11487b90546 0x1fcc37882590e26)) (q (w 0x1db222ac73106aa 0x19463d582590452 0x194416bc2dd05ad 0x26442178d250e9a) (w 0xbf422a85830e52 0x206c07a84f705f2 0x220439c842310c6 0x3dc39b879917a2)))) (q (q (q (w 0x2d411d857d01ce 0x1eac3a4886710ae 0x8143e8886110d6 0x115607086af0d7a) (w 0xd8439889ff06a9 0x8ec22a831d068e 0x38435e86af016a 0x21ac3a487ab10c2)) (q (w 0x219c42b88631036 0x3dc073873f0fa2 0x15f41028bd11102 0x23644818976816b) (w 0x8ee14088b712c2 0x10c07a8045016a 0x237454d83dc808b 0xaa45d882810e5e))) (q (q (w 0x1d2c37386ed0f62 0x109466f8409101a 0x3d427b86bd0d5e 0xc5c10687d110c2) (w 0x6861d481a0816b 0x23721d4c59f11a1 0x2ec40d084558b3e 0x2c3c1d782730cde)) (q (w 0xc6405a873308fa 0x3d435e820d062e 0x21ac3d587ed10c2 0x3dc07387390ece) (w 0x8140218bd110aa 0x218c40d80450a1e 0x1cbc35784f70fa2 0xb543d783ae816b))))))) (q (q (q (q (q (q (w 0x81439f82fd062a 0xdb41b18d2c8343 0x2c3c0d0831d07c2 0x1ccc23e84a3094a) (w 0x1eac3f680b514aa 0x1e643b3886b0e92 0x39c07b80430e6e 0x206c022850f040a)) (q (w 0x1abc27b87d110c6 0x27ac295872f139e 0x13dc3e886bd10c2 0x196c15987b0816b) (w 0x1d2c37486ed0e62 0x114466f8409101a 0x83427b842508a6 0x53c45d41a1862e))) (q (q (w 0xae412e81bd00a6 0x265430582b7055e 0x1c24375868d0f62 0x21ac3c187ab0e62) (w 0x1ce43b3884910f2 0x2c3c251847f0476 0x206c287873308fa 0x81402186af10c6)) (q (w 0x1f4443089eb0a56 0x1a02157c4f70d7a 0xace3f987b10cd6 0x1c4c5a285670f71) (w 0x167c46442b98de2 0x243c0ca8567062b 0x181c3dc42b98572 0xfb218bc6f10e26)))) (q (q (q (w 0x243c38683150c0a 0x17ac2fe865f062e 0x199c340860b05a6 0x1ca41aa82530572) (w 0x128c5878601055e 0x684399847d093a 0x384105820d0632 0x215c424886b0f56)) (q (w 0x3dc073873910ce 0x10c5e8888110a2 0x1142878407040a 0x1af443089eb0a56) (w 0x13dc3e888631036 0x3d405a823b0d5e 0xabc1b4899484a7 0x1ccc23e8b0f0476))) (q (q (w 0x1abc431881b0a1e 0x27ac29582050086 0x13dc35e87d110c2 0xddc14843158e62) (w 0x12942518259062a 0x1cdc3cc8a550e66 0x14ac021886b0f56 0x81435e886113d6)) (q (w 0x1f44431881b0a1e 0xa4639886af09ee 0xda412d82d70e99 0x8ec39c82af062a) (w 0x81439b879914aa 0x1abc431881b0a1e 0x21844f5852b0086 0x21ac3d584f70d7a))))) (q (q (q (q (w 0xabe14887310fa2 0x57c1d881d90aad 0xabc137826d05ba 0x1f843b387830522) (w 0x1ce43c4877b0eb2 0x2954399847f08fa 0x21ac3d587370f32 0x21844f5852b0086)) (q (w 0x218c40d850f0d7a 0x81435784f70fa2 0xbf43a886ee82bf 0x1a0417287f30e9a) (w 0x1ca41aa82b90cce 0x1ccc24e84a302be 0x1eac070825314aa 0x219c42b886b0e92))) (q (q (w 0x1e645e888810e72 0x39c07b80430e6e 0x14ac022850f040a 0x206c35e886113d6) (w 0x1abc27b87d110c6 0x11607a80b50476 0x96a05ac3331151 0x1ec416b82ab0e9a)) (q (w 0x1120afc2050e72 0x2532022c1b50036 0x69c0c5406580ca 0x293c1b9828d07ca) (w 0x26520d3c1c30426 0x6ac1f2837306ca 0x97c12c874d017a 0x62a0d5c1c3040a)))) (q (q (q (w 0x6ac1f082d502b6 0x11f424e84a5161e 0x269c0d38a550e66 0x2c0e187990f26) (w 0x33a43b387370e7e 0x1abc032850f004a 0xf64022801b040a 0x1fb40da80cd0e5e)) (q (w 0x21ac3af87810f56 0x14ac02188631036 0x1af43e8886113d6 0x13240d8415b89ee) (w 0x5f60bf817d120a 0x8a44b286050675 0x11f4587866f0c16 0x1a343748cf70e66))) (q (q (w 0x215435e87310e12 0x143c10287431102 0x29120bfc6af09ee 0x1a020d3c42908a6) (w 0x1274587880f0df6 0x69c399847d08fe 0x5f4287817f0e52 0xa2c14783030762)) (q (w 0x293c142826f04da 0x1f843c989a70426 0x1d0c39c873f0016 0x1abc0118ce90ece) (w 0x1e0c3d580cd040a 0x218c43c881b10d6 0x10c43388571092 0x1f4443089eb0a56)))))) (q (q (q (q (q (w 0x1cc20bec4f70d7a 0x1e843cd88811422 0x10a422f8d250cfe 0x9e449d41ab884a) (w 0x6ac3eb864a8363 0x22e411d801d12c6 0x201443587ab040a 0x27ac295804310d2)) (q (w 0x13dc35e87d110c2 0x6c4286857d02fa 0x15e452e82028357 0x1f743cc8a4b03b3) (w 0x6ac07985870e6e 0x33407082050362 0x14ac021886b0f56 0x1af43e8886113d6))) (q (q (w 0x9620d5c17d09ee 0x26344a94203876a 0x7643ee42539276 0x1d343ab822904a6) (w 0x1cc41aa820305ca 0x3840be886710ae 0x1cfc3c987431102 0x11f458784a3093a)) (q (w 0x143c0d380250e66 0x1abc431881b0356 0x81443587ab0086 0x1f4443089eb0a56) (w 0x76606684f70d7a 0x62c1bd836b0f61 0x8b40e080bd034a 0x1ce412f82590e9a)))) (q (q (q (w 0xdac38441a5840a 0xdec0bf41c18dd6 0x81439c87b1050a 0x5fe35781c10e52) (w 0x7040bf826d02bd 0x129458781d9034a 0x269c23e849d0946 0x33a43b3800b0e66)) (q (w 0x6ac2878025034e 0x33410286af02fa 0x21ac3af87810f56 0x212443188791036) (w 0x21844f5852b0086 0x5f627b86bd0fa2 0x5fe1828b7d0651 0x1140da801b02f9))) (q (q (w 0x11f4606404582b6 0x5f6533825c82b7 0x8144ca815f04b1 0x5f6102817c82bf) (w 0x12843ad82071365 0xbec4e385130a2a 0x10a435786bd09ee 0x2a6412a845e834b)) (q (w 0x203c2c483a7093e 0x13dc66f874b0aca 0x69e286883705f6 0x6ae12c822b0f61) (w 0xc741f0836d06c6 0xad415d41b585f6 0x1416a83ab0456 0x1d2c204875b0dda))))) (q (q (q (q (w 0x6940d38cdf0a1e 0x1f3c21284290cda 0x21a440288631036 0x1af427b8861138e) (w 0x1d0c42a873f0d5e 0x1f444358749196a 0x1cca0d3c20d05f6 0x76628985150942)) (q (w 0x24c2101c2310f95 0x2c3c129c47d02b6 0x69c0ec820304f3 0x1cbc65a81b5041a) (w 0x1d243d587cf0e56 0x271c431881b10d6 0x13dc3e8886105f6 0x20dc39c86af0d7a))) (q (q (w 0xd3440741a78e86 0xc7451e8565036b 0x6c1028a11049a 0x21a4402886b0e92) (w 0xbec4e3886710ae 0x1af427b87d110c2 0x1ec2126c4250d5e 0x1d2c1158289069a)) (q (w 0x81c12d825f063a 0x93428784530342 0x1d243d58429034a 0x215c431881b10d6) (w 0x218417d89c710ce 0x1abc35e84f70fa2 0x2204428873f0e72 0x6c10281a70e86)))) (q (q (q (w 0x93635781d88343 0x2882148c3851151 0x7f40a885e50b86 0x22fc5d189fe8557) (w 0x138c15582af8502 0x81400282b30552 0x22740fb8274856b 0x1a0427182ab117e)) (q (w 0xad41a7874b0c06 0xbec4e38d2100a6 0x1af468d83a5041a 0x2274555889e84eb) (w 0xb4c155cb590502 0xe9414884a704ea 0x1cc40ad8b0f1a36 0x1eac3e7857d068e))) (q (q (w 0xbec4e3886710ae 0x1ce435786bd10c2 0x220442888370e7e 0x3d407081a70e86) (w 0x218c40d81a1049a 0x6c10287d110d6 0xa4213ac20d09ee 0xad6465897f0b3e)) (q (w 0xad215cc70d0bf9 0x27c0be82d30556 0x271c39882b304e6 0x1d643a188810d7a) (w 0x81439c878903a6 0xadc0024273874a 0x1c2434686eb0c16 0x2c3c1188d1b04e6)))))))) (q (q (q (q (q (q (q (w 0x11f424e84a3094a 0xc6413a850f0e66 0x1eac3e7813d041a 0x215c42488790ebe) (w 0x218417d89c710ce 0x3d40d386af0d7a 0x218c40d81a1049a 0x4e409f87d110d6)) (q (w 0x9ce27b801b040a 0x9d61a487f304b1 0x1cc413a823104f1 0x1d0c44088370e72) (w 0x1d2c0af820684eb 0x9d4380836906ee 0x81439f82fb138e 0x24042cf88c082bf))) (q (q (w 0x9cc0af831c84eb 0x69c0d0824d01ea 0x4fc09c801b040a 0x21ac3a487ab0f9e) (w 0x218417d88631036 0x1abc35e84f70fa2 0x3dc1078a3482bf 0xd8c16a81aa8343)) (q (w 0x69e17d831d06da 0x94a0d5c2551531 0x57a126c743106e 0x1f4443587490342) (w 0x19742758c2082bf 0x17944ee8bbb112e 0x2a1a129c8fd0b86 0x1b3c6108bbd0cee)))) (q (q (q (w 0x2dcc4e4859b0b86 0x6f4129828113ba 0xcdc398856107ca 0x2ec12e86810912) (w 0x101c22984510812 0x27c33889050a1e 0x9c4145828f051a 0x84c527828504da)) (q (w 0xcc427b86af0416 0x1d7c3d587ed027a 0x215c431881b10d6 0x220442a87d110ce) (w 0x1e4c39c87590e86 0x4fc09c873f084a 0x271c48242538852 0x96422983350a1e))) (q (q (w 0xd4c3a5427384be 0x96c04383350316 0x19428784530812 0x1cbc1f082e107c6) (w 0x1d543c0813d07b2 0x1cfc10387390ef6 0x109412982730852 0x14ac0af80291172)) (q (w 0x1eac431881b13d6 0x218409c813f10d6 0x6c10280450fa2 0x21e35786bd09ee) (w 0x22dc4a487ad12ed 0x1d2c376848884f3 0x1ec428783010812 0x1cc416c8279120a))))) (q (q (q (q (w 0x220439c813d010e 0x10a439f82070e86 0x1094129827305a6 0x14ac0af80291172) (w 0x1eac431881b13d6 0x218409c813f10d6 0x6c10280450fa2 0x21e35786bd09ee)) (q (w 0x21c16d82df0e61 0x1eac357825304e6 0x22e4431881b10d6 0x1d0c440815f0052) (w 0x4e400d8205027e 0x21844f5852b084a 0x13dc35e80450fa2 0x1d2c3748cf6810f))) (q (q (w 0x114c3ab8335138e 0x81c04385870a1e 0x206c43587ab0d5e 0x57c01488b910c6) (w 0x81409c873f0f26 0x14ac214813f0036 0x1143e8886113d6 0x1cc2043c4f70d7a)) (q (w 0x196c2878681030a 0x33c423e84c70e66 0x84c12c8231161e 0x220442887ff09ee) (w 0x4e439f87930e86 0x73c0c54253827e 0x11fc0a281610e9a 0x614287873308fa)))) (q (q (q (w 0x218427b86bd0d5e 0x1e043d587ed027a 0x1f44431881b10d6 0x4fc09c87390ef6) (w 0x53c3ee4161840a 0x12740be81bd016a 0x8c4029850f0e66 0x2c3c0a2809f120a)) (q (w 0x1d7c3d5813d0d5e 0x14ac431881b10d6 0x1af43e8886113d6 0x1d6445c80e109ee) (w 0x81409f81390e72 0x13042638680813f 0xa340b08731013e 0x1d0c440828b051e))) (q (q (w 0x9b41378139027e 0x14ac45c825304e2 0x219c42b84f713d6 0x1fb43d588631036) (w 0x8143e8886110d6 0x1d2a04fc6af0d7a 0x2c3c1038483101e 0x27c12c8231066a)) (q (w 0x1fb4357825304de 0x218c40d886b0f56 0x27ac295886710ae 0x13dc35e87d110c2) (w 0x4e439f87431172 0x1cc204fc13f040a 0x19205ac2e105ca 0x14ac0af83d90e5e)))))) (q (q (q (q (q (w 0x1af43e8886113d6 0x2c2a0b0c04509ee 0x61647389470d9e 0x5840d887dd0f5a) (w 0x1ccc3a5850f0dce 0x8c419a847d040e 0x2d43a68757028a 0x4f4357809f05a6)) (q (w 0x218c40d886b0f56 0x27ac295815f0052 0x13dc35e87d110c2 0x1cfc3c987431102) (w 0x4fc00d82050272 0x125204fc087008a 0xa2c13687090cde 0x1d3416b82590426))) (q (q (w 0x2c3c0a281c10462 0x1ccc23e84810946 0x27c39485870a1e 0x206c43587ab0d5e) (w 0x22e4424886310f2 0x27ac295815f0052 0x13dc35e87d110c2 0x1e4c3a188550e72)) (q (w 0x6c10281390e7e 0x21e0438045027e 0x19204fcbfb1291 0x1eac4b183d905c6) (w 0x21c012850f10d6 0x27ac295815f0052 0x218c40d86bd10c2 0x1abc27b80450fa2)))) (q (q (q (w 0x1eb442788e680cb 0x12c03281b103fa 0xb4c079813d0036 0x15f443587ab12c6) (w 0xa404380250a1e 0x21844f5852b02be 0x1f44431881b0d7a 0x12e35784f7008a)) (q (w 0x205c3758a690f6d 0x82424487bd0e96 0x127c0258a110afe 0x814212845f09c6) (w 0x258c43488050036 0x218c40d80250a1e 0xcd44e382310456 0x21ac3d5801d04b6))) (q (q (w 0x57c01480870046 0x1f4443089eb0a56 0x1abc35e84f7008a 0xb8c3b4894c8097) (w 0x6c4273864a80cb 0x4f400d804b00ca 0x1eac4b182d301e6 0x94287857d10d6)) (q (w 0x14ac0af8029010e 0x206c35e886113d6 0x13dc02287d110c6 0x2fc4ce40298d5e) (w 0x1c3c4b2865f0da6 0x16ac022c2810de2 0x13dc28989dd0afa 0x1abc3e888631036))))) (q (q (q (q (w 0x1024215875a8097 0x16ac22a804480cb 0x4ec5e8408781ea 0x16b405ac4090912) (w 0x21c4ee40bf8b5e 0x2302025c0290096 0xf412d408783ce 0x240c46e41458082)) (q (w 0xa0445d897b12ca 0x58604b889c82bf 0xc62fe803118b1 0x2672025c72f0095) (w 0x73e36981b18782 0x83c17f813b0e85 0x94e244831b063e 0x22fc4b483c1169d))) (q (q (w 0x94c1b089ff12fe 0x12842be82050b5e 0xbf44ca860a84a7 0x83c106869105fe) (w 0x199c18d831f12be 0x1c8c1b086d30d9e 0x344c5d589ff133a 0x1fe2136c5ab040a)) (q (w 0x24043698b0b0d46 0x94c136897f12d2 0x2582129c57d1092 0x22dc4bb89d714ca) (w 0x15a4129426d8502 0x9b427b85130a2a 0x18144878b4484a7 0x1bc4369899d0782)))) (q (q (q (w 0x1ee465d88c884df 0x167c2f1426f84de 0x25a448188e084e3 0x9ce140897f117e) (w 0x16ac12980f504de 0xa400d86bd0d5e 0x206c435874910c2 0x12e02587d110c6)) (q (w 0xc6a129c05708b9 0x1d0a137c20d06ea 0x4e439a427985fe 0xa162508589105a) (w 0x1d2c265860f040d 0x202c0d284890456 0x1cfc0ec8743000a 0x21241b381390016))) (q (q (w 0x1af443089c70342 0xbec18f8569027e 0x1abc28985150942 0x834431881b09ee) (w 0x1f444358749146a 0x144c28a8569050a 0x1d240d088631036 0x1f4409f86af10d6)) (q (w 0x6ac22e41a589ee 0x1314261824d074e 0x15ac41e85b1101e 0x83410184990e96) (w 0x1eac3e7813d034e 0x21a440288631036 0x1abc35e8861138e 0x1ce439f8bd101ea))))))) (q (q (q (q (q (q (w 0xbec09f81a501ce 0x1d240d0820509ee 0x19ba0d3c7d110d6 0x8c468d860f056e) (w 0x252c3a58cdf040e 0x2124241847f0ad6 0x215427b82fb138e 0x1d2c1a7880e8357)) (q (w 0x212454c860f0932 0x6d43a5420385f6 0x8c412a8499063a 0x132c126845d0406) (w 0xbec2d884c50986 0x2a8c18e41b5907a 0x183c33583b30692 0x18041188d1b0c8e))) (q (q (w 0x113c66f85eb040e 0x15ac0d5894b0e96 0x21240da848308fe 0x1f8c39f8bd101ea) (w 0x4f420380e70016 0x81427b82fb138e 0x13dc09e81b48407 0x158c0738bd101ea)) (q (w 0x1b6c0d382030a1e 0x2014431881b0f9e 0x1abc35e886110d2 0x1d240d08029034a) (w 0x13dc3e8813f10d6 0x12e00d82050096 0x1b3c389859f11ad 0x16c20d2c6f10e42)))) (q (q (q (w 0x1ef43a18839026e 0x95422e41a78912 0x1fdc24c840d0c1e 0x21a440288611092) (w 0x1b4c1e08720836b 0x57e394815e8407 0x218c40d8ba70e56 0x6c02584f70fa2)) (q (w 0x1dac2d78140849b 0x8145e8800b0912 0x6d2005c0e701ee 0x4e426184cb0e86) (w 0x1c0c3dd874b034e 0x28d42b4831f0b06 0x206c5d385130a2a 0x21ac3a481a110c6))) (q (q (w 0x1abc35e8861138e 0x13dc3e882fb027e 0x6d6118860e834f 0x8ac54c82ad02f9) (w 0x1d4c1068089000a 0xc72044c2050e6a 0x1d2c37580890e06 0x1cac0e981b50932)) (q (w 0x133426585af08ae 0x160c50884c50986 0x1d7c3d587cf0a1a 0x2e9c43488051092) (w 0x21844e388631036 0x1ce45e886af0d7a 0x69c07387350f0a 0x81427b82fb027e))))) (q (q (q (q (w 0x1f4443587490342 0x1f3c39481aa8113 0x684073873f1036 0x69c5e8886b0e92) (w 0x1abc35e8861027e 0x16c20bec7d110c6 0x1b3c4e441ab907a 0xaec1d287290e42)) (q (w 0x83412b8255000a 0x1d242d58205063a 0x74e26584cd05f6 0x8ac54c82ad04b1) (w 0x74c18c83770f6a 0x12643a586e70dd6 0x132c206845d036a 0x6ac23e84c50986))) (q (q (w 0x224287813d02fa 0x39c5e8873f0fee 0xa400d8205034e 0x201442487ab0f9e) (w 0x218c40d804b10d2 0x271c43587490342 0x4fc35786bd10c2 0x93427b87d105f6)) (q (w 0x22606887428097 0x24e20beca6b12a5 0x5f60be8b4908b6 0x15f42c4818707c6) (w 0x81412f87bf1066 0xd441a5825b0452 0x9c00f80210606 0x1f0424480890006)))) (q (q (q (w 0x1e043d582f9040a 0x1454250856910d6 0x1f44431881b0a26 0x3492044c4f70d5e) (w 0x1dac013801f0f3a 0x182406881410ece 0x22426284cb0b5e 0x212434882050d7a)) (q (w 0x206c28a886b0f56 0x1abc27b87d110c6 0x3463c98d3a8113 0x103426284c304a5) (w 0x51406887f50f82 0x128404480090002 0x201428985150ad2 0x218c43487ab1036))) (q (q (w 0x13dc35787d110d6 0x12c014801b040a 0x273c397826c8113 0x21843e841878036) (w 0x3002044c1870112 0x8b416d82d502ba 0x84692825b04be 0x4dc3a18027003e)) (q (w 0x1e7c41c85b10386 0x1f043de8489137e 0x16bc60b415d8942 0x1eac00d820502ba) (w 0x21844e3886b0f02 0xa42b486bd0112 0x218c40d85130a2a 0x57627b86af0fa2)))))) (q (q (q (q (q (w 0x1ef441c813b0b61 0x10343fa8792830f 0xf4020845d0eae 0x68600084c50986) (w 0x1e4c02b80410ead 0x40d087c1153e 0x24e40d8893a834f 0xc1451c89528357)) (q (w 0x6ae351869d0356 0x6ac4a8830512d1 0x7c12d822902fa 0x16c409b8743004e) (w 0x122441c85ab040a 0x69c0ae857d0f7a 0x14542b485130942 0x21a440288631036))) (q (q (w 0x21843578089138e 0x12c3e8886b0f56 0x13dc00d82050052 0x34dc4aa417d8d7a) (w 0x5740be85af0326 0x15a42be84a1034e 0x271c40285130a2a 0x218443487ab1036)) (q (w 0x1abc3e8886b10c6 0x6c10284f70d7a 0x226044804b0052 0xa044a88b8b12d1) (w 0x16bc0d38bf282bb 0x94066817d8b5a 0x6c6140817e8357 0x3840e9c15d12ca)))) (q (q (q (w 0x1d9a115c1b30e5e 0x24ea126c025040a 0x254a129c939039e 0x8ac129857902fe) (w 0xa0407085ab02ba 0x8ae066824c82ff 0x2a7c1028409034e 0x512126c025040a)) (q (w 0x33c0c08a930416 0x3841028277138e 0x95634f85f68303 0x5fa12bc0e51209) (w 0x22402580290036 0x201409b817c8113 0x233c33381b482ff 0xf1c3678723128e))) (q (q (w 0x239c13bc6f11616 0x156c4a0840b02fe 0x25240d9893b1902 0x16ac10286bd114a) (w 0x2184424886b0f56 0x1454250857d10d2 0x206c27b86af0a26 0x2a1a0bfc7d110c6)) (q (w 0x2a44142c6cf0cea 0x1bc438989c9051f 0xab639782ab8502 0x1314159c4cb036a) (w 0x32c4c342b78b56 0x218442486bd056e 0x27fc147897485b3 0x6d4147c281140a))))) (q (q (q (q (w 0x27c4c384c50996 0x96a16dc5ab040a 0x4e43a18027003e 0x5fc16c82da84b7) (w 0x15a443088490d7a 0x144c28a84a10afa 0x218c40d84f70d5e 0x5fe102813d0fa2)) (q (w 0x290c1f782c1162d 0x2ec44bf87ad078e 0x254445f890103ce 0x5fe09e817f05b3) (w 0xa040fe8b1107dd 0x8bc01f875685b7 0xb7e09f873685bb 0x6ca170c65f044d))) (q (q (w 0x8c421943038096 0x1fc416e825b0fde 0x121c4a5840d0f2a 0x2fc4391425b88fe) (w 0x6d430686670d22 0x17bc32342dd8462 0x1c3418ac5fd0bfe 0xb5412c820b065a)) (q (w 0x1d2c17c8301066a 0x1b6c16e8499055a 0x1d0c20380e11092 0x9410280cd0e7e) (w 0x1f3c01485ab0d5e 0x218409f886b0f56 0x6c27b86bd0fa2 0x33409f8733089e)))) (q (q (q (w 0x121c23f856b0a52 0x94014801b040a 0x20e409c82de855b 0x6c10282ad0b62) (w 0x3082156c0250052 0xadc2cd858d0e5e 0x212435e82ad097e 0x4f40bf87d110c2)) (q (w 0x6c014804b0112 0x3cc0c142ad8606 0x16c4397883905be 0x143c06685630afa) (w 0x4f435788631036 0x5fc27b87d1040a 0x143c2be85290566 0x13dc35e86af055a))) (q (q (w 0x2124431881b0b56 0x12c04487d110c2 0x2ebc181801b0052 0x60e3398c2081e7) (w 0x25d2156c6cf150e 0x166c15688b508ee 0x251a155c94d0556 0x26740d286cf1882)) (q (w 0xa34145818a834b 0xaac3f982590426 0xcd43ab805f03ae 0x15b4399874b0602) (w 0x121c23f85610ad6 0x20e424c878d0b62 0x1d0c39c87350f0e 0x33409f8abf05be))))))))) (q (q (q (q (q (q (q (q (w 0x81427b852905ba 0x9428688490b56 0x9dc49d418b81c2 0x11dc66441d791ce) (w 0xa3c2c6859b17a6 0x334399844f03ae 0x11f426281a105ba 0x16ac102818b097e)) (q (w 0x62e01280e11092 0xa0a0ebc2810775 0xa041dc42138502 0x9de140880884b3) (w 0x2aaa141c2810e89 0xa0454d428d8502 0xaae1408a8c851f 0x2c6a159c2811581))) (q (q (w 0xa0457a42b78502 0xc061408b2a85ab 0x2e42181c28115f5 0xa045d143178502) (w 0xc761408a908633 0x2df2199c2811779 0xa0457743378502 0xd26140887a868f)) (q (w 0x255a008c2810021 0xa0457b434b8502 0xd3e140898a869b 0x521a8c2811475) (w 0xa0400b40158502 0xd4e1408872802f 0xb421aac2811621 0xa041f342d18502)))) (q (q (q (w 0xd9e1408c0e86cb 0x31fa1b4c281120d 0xa04631436b8502 0xdee140898286e7) (w 0x33821c2c2811205 0xa0451643ab8502 0xec61408cd8875f 0x65a1d9c2811659)) (q (w 0xa0458f41978502 0xee61408cc6876b 0x2a821ddc2811571 0x281459942818502) (w 0xb7c00e845f056a 0x127c41c81a50272 0x8144c385b10b0a 0x15f404f85630b56))) (q (q (w 0x5fc09e818b0a1e 0x1eac3c08869100a 0xa4430886b0f9e 0x218c40d86bd000e) (w 0x1abc27b80890fa2 0x94402586fd01e6 0xa445028184813f 0x27c26284c308ae)) (q (w 0x62c287857d0de2 0x20140bf813d01e6 0x1f3c3d5878110d2 0xa4025886110d6) (w 0x218c40d86bd000e 0x94437e80890fa2 0xb7204fc6af09ee 0x16ac35e809f0a52))))) (q (q (q (q (w 0x2184424886b0f9e 0xa437e80890fa2 0x18dc155409f84a2 0x9409c8742830b) (w 0x19640e087b28317 0x1d94428874b01f2 0x1e543c882870a8e 0x1d5c12e878d0f26)) (q (w 0x51400480570082 0x151c068874a834b 0x69420687f10fea 0x3460a28009004a) (w 0x344327856b0499 0x1abc27b81a10e52 0x12c01480070d7a 0x21ac3d582510112))) (q (q (w 0x2014430886310f2 0x34628687d110d2 0x34412880070455 0x814066876681a3) (w 0x25240c08960828b 0x10401e87568303 0x20e43c78145007b 0x34423e847f0b62)) (q (w 0x9440258029000e 0x943e8886b0f56 0x1d3416b80bc8083 0x33a407187390382) (w 0x81406681a3035a 0x102425184a50276 0x60402081ab093a 0x1abc27b850d004a)))) (q (q (q (w 0x22401482050d7a 0x21e4435875f0f56 0x21a4402886110c6 0x944003804b0fa2) (w 0x1d8c3c8803c8083 0x26004800101f2 0x34943cf86870281 0x514001801d0046)) (q (w 0x27445440038012 0x33c37f874a813b 0x349205ec2050ec2 0x82405e801d0046) (w 0x16bc11d8a110f36 0x143c2c380090006 0x21843d5881b0082 0x2243e8886b10c6))) (q (q (w 0x12c35e86af09ee 0x9440148007040a 0x22ec0fe814e8007 0x26029872912f6) (w 0x12c00383350eae 0x9443e8886b0f56 0x12243c6856b0e96 0x4fc3a187350932)) (q (w 0x1f4443080290d5e 0x13dc1288007040a 0x2450940238d7a 0x39401181a10e66) (w 0xa400382050096 0x21ac3d580e104a2 0x21a4402886113d6 0x2afc01280030fa2)))))) (q (q (q (q (q (w 0x94400382050096 0xb6a004c0250006 0x25244bb870906c2 0x24324864f116e) (w 0x94402580070d5e 0x1f44431887901c2 0x19d458b40098a1a 0x8e1e3872307de)) (q (w 0x25fc4e6890113f2 0x12c004804192a2 0x27c12880290b56 0x1e3c01e818a8013) (w 0x942d88839107a 0xa4004847d08fe 0x94400382050096 0xc3e8886b0f56))) (q (q (w 0xfcc16182b28013 0xfba012c1fd05b6 0x17bc0c2403d871a 0xc09e8008817b) (w 0x261c2c180408013 0x1c2b185ab040a 0x27c128804b0052 0x218c40d80090a1e)) (q (w 0x10635784f70fa2 0x17840a884690c35 0x79c2f786cf0c6e 0x23ac4ba896f143e) (w 0x1f6445d40cd9152 0x8a40668729129a 0x2afc4b1892305a6 0x1c102804b0b0e)))) (q (q (q (w 0x21ac3d580e10b56 0x218c40d850f0afa 0x130c00484570d5e 0x1042628869100a) (w 0xc3e882510052 0x1c02582d909ee 0xc09e8251013e 0x161c4f288d88007)) (q (w 0x271c4eb897705f2 0x143c00188b71292 0x218c430881b0012 0x1af435784f70fa2) (w 0x27c128804b000e 0x7f40f6889e8007 0x1c8c67781ba8013 0x28fa066c3d30083))) (q (q (w 0x23344a983050742 0x9440258729129a 0x33e0bd80e1013e 0x1c8a068c38d17b9) (w 0x7f4071c355004a 0x229c068889c81cb 0xcfa04ec09d01ca 0x3461e082030d46)) (q (w 0x27449c893b0da6 0x16ac0258007019e 0x27607082510052 0x16c2067c5ab05b9) (w 0x33c262842904b6 0x143c01482df1072 0x1eac49187610b0e 0x9440258007040a))))) (q (q (q (q (w 0x4e44308849027e 0x21ac3e780030462 0x218c40d86bd013a 0x4f435784f70fa2) (w 0x14c0a7409d813a 0x4fc39a878d0eae 0x21ac3d581391246 0x4f44fc82310fa2)) (q (w 0xc04e8089117e 0x1c102804b01c2 0x2e02001c09f04a2 0x31dc1b4409d813e) (w 0x1f5c453889d060a 0x24e41c288c6813f 0x2e542be809f114a 0x1f44431881b0a26))) (q (q (w 0x12c00386af09ee 0x27412880290b56 0x343c12f409f8006 0x2884013838d078e) (w 0x14c22e81d91466 0x7f428a814f02a6 0x2a41c582f4819f 0x290c28b82d107de)) (q (w 0x3f44608019078e 0x4e40678109021a 0x69c4c384c50986 0x1eac00382050096) (w 0x1454434880510d6 0x7f42c180290ad2 0x94427b86af0a26 0x218c40d8b95013a)))) (q (q (q (w 0x33e001809f0fa2 0x33c46c837311f1 0x27412880290b56 0x1f44431881b172a) (w 0x33e04f813d0006 0x33c072c7291175 0x2172067c251000e 0x2840b381630022)) (q (w 0x222c52181b709de 0x12fc50983c700be 0x1c102898711ce 0x21844f580290b56) (w 0x25243e88869100a 0x5f2050c2510096 0x250420580a10272 0x231c2f285e30ab6))) (q (q (w 0x33c452894914ba 0x15a45ca857d0b06 0x206c40285130a2a 0x21ac43188690f56) (w 0x1abc27b809f0fa2 0x16ac00382050096 0x27400182510052 0x2740bf8088813b)) (q (w 0x944003804b0052 0x3cc39580038006 0x1452001c2510006 0x5c423400784ae) (w 0x181439040298022 0x1bc4505804b8da6 0x229445f88a70113 0x27e00b8840813b))))))) (q (q (q (q (q (q (w 0x214a050c55b04e1 0xab40088017002a 0x228a067c58d0b36 0x1c7200dc0030036) (w 0x77c44240f38d3e 0xfba07ccbc903d2 0xf1c01e41418566 0xdfc1d7403d83c2)) (q (w 0x241e383f307de 0x2ad20a2c8a9113e 0xc141b482150716 0x3c45308cdc82fb) (w 0x5fe357893b1152 0x23f407a837311b9 0x130c22b4181929a 0x4fc5e84185898a))) (q (q (w 0x6861c581d68317 0xfba0d2c3f307ea 0xb9c17682b303ae 0xe3446e41a5834a) (w 0x38445d8ca301da 0x328c0768be8834f 0x7b446041ab917e 0x1ca40d341ad83ee)) (q (w 0x6c07081ab0036 0x206c43187d0834f 0x69c0e0c5130357 0x22fa0d3c6af09ee) (w 0xbb40eb41e981ca 0x2e82104c3ef07ea 0x69c114c1e901e2 0x218c66e8ba08457)))) (q (q (q (w 0x69c11585131036 0x69e35e86af09ee 0x1c82115c003187d 0x1a74351823b83ae) (w 0x86c651832b0716 0x143a126c0e10b56 0x218c4d4881b017e 0x7bc0c087d1148e)) (q (w 0x13dc4a680f511ba 0x50c10285ab0d5e 0x69c115824d01c2 0x96e39489508303) (w 0x1ca4480837311c1 0x2d428742718b56 0x317c4d688631036 0x16b43948273148e))) (q (q (w 0x1abc27b82710b5e 0x96c07a8143040a 0x384126818103fa 0x69205ac1a70456) (w 0x13dc0e0418183fa 0x2d65c080b50d5e 0x2da20d3c3d30501 0x19a40dd422b8da6)) (q (w 0x34341e98a1500f6 0xebc1f5424d8da6 0x58407a87dc84b7 0x58607086fd0a16) (w 0x38428580971559 0x704070816119ae 0x1abc36d84f70a4e 0x25e00d80b50b56))))) (q (q (q (q (w 0x5860088017105d 0x9c60eb83af07e5 0xa1e10483930706 0x7f4143429194ba) (w 0xa1c0f28a28856b 0xb5e1ca8cba85a3 0x9448e80f5118a 0x206c391851301c2)) (q (w 0x1f440ca886303ae 0x9600186af09ee 0x6541d781d707d9 0x9216cc38f16de) (w 0x25c05a85ab056a 0xfbc1db83ae804b 0xebc4b6409787ea 0xb6e04b83830632))) (q (q (w 0x29dc46580ed0381 0x1abc27b88a902fe 0x2d401286f10d7a 0xb761ea821282ff) (w 0xb7e34e830707ad 0x33344ce43359996 0x328c18e833507aa 0x24842d581b1066b)) (q (w 0x1c3a1bfc0e10006 0x10f45628bd3095a 0xe8637883d519a6 0x12c475813d12a5) (w 0x27fc1ce828f0742 0x232c48781f10bca 0x16ac1bf893b01ea 0x5dc0dd437f8de2)))) (q (q (q (w 0x323430240ab8156 0xdfc2ba851282ef 0x5fc35786bd09ee 0x229a012c025016a) (w 0x239a05ac93901e2 0x26b20bfc89f01e2 0x53c52380531426 0x24dc2d7890103ce)) (q (w 0x18e443b437f8006 0x4400a809e8743 0xf865d88024813f 0x19cc1d5859b1991) (w 0x1b3c543899d0cea 0x197466443e38de2 0xfae1028abe87cf 0x291a204c39b1945))) (q (q (w 0x103646088d103ce 0x102215c72f12c9 0xccc10986cf079a 0x10ce1ea8c908083) (w 0x10cc18e8c490081 0x24ca228c6f103ce 0x144c070872f066a 0x13dc3e888631036)) (q (w 0xf642d580030d5e 0x2b42229c3e1004a 0x1f4443183691036 0xda618286af09ee) (w 0x2532229c5ab08a6 0x229222ac8bb01e2 0x11de556889d01ea 0x206c289872f08a9)))))) (q (q (q (q (q (w 0x9422987d110c6 0x9223ec4f70d5e 0x7c4050447f8856 0x199c39140a1924e) (w 0x10621980408903 0x120e01284530365 0x24ca043c1f1010d 0x125600184878e5e)) (q (w 0x334c21e8ac51841 0xe7432e821307aa 0x179438788fd0712 0x2374378859f13fe) (w 0x3d409e80870e5e 0xf842d5847f0906 0x1f44431881b0a26 0x11f427b86af004a))) (q (q (w 0x206c22a851288fb 0x1abc27b87d110c6 0x120e14789fe88ff 0x237223fc72f08fd) (w 0x128e07a849983e2 0x129e37e82750089 0x13064998a471351 0x3d425184a7017e)) (q (w 0x206c289850f01c2 0x244c4a687d110c6 0xcc400186af09ee 0x11f423f8143040a) (w 0x16ac01283e108a6 0x230413a8482817f 0x26741e888db0dfa 0x28446242758da6)))) (q (q (q (w 0x9439780be8143 0x2fe10d8ab4804b 0xf6474803d12a5 0x6c0a281351192) (w 0x4bc45343e18e56 0xf861f08453827a 0x11f64b48135117d 0x161c23e43e187c2)) (q (w 0x344a1f0c02507c2 0xf84502847d982e 0x5121f0c0250afa 0x6c1f0813514f2) (w 0xf8653c88a8828b 0xf20a2c4530289 0x34cc46489550e56 0x25a422d847c807b))) (q (q (w 0x942be803d0b0e 0x24dc52389ac807b 0x284204840c88a7 0xfac00e845f08a6) (w 0x206c402851501c2 0x12843e8886310d2 0x13dc4c38583093e 0x158c2d580030d5e)) (q (w 0xf40a180d5004a 0x248200ec145010e 0xe341b540a181c6 0x15f45bf81090fca) (w 0x232a1b5c08701c7 0xc1b588c5034a 0x23921b5c72b010e 0xdfa1f5c93708a2))))) (q (q (q (q (w 0xc08483eb0812 0x102c22b43eb8b56 0x1cd41f585e31466 0x27ac402813f0272) (w 0x20b43e8886110d2 0x1314261836b02b6 0x15f42d58087003a 0xf40a280d5004a)) (q (w 0xdae39788fc803b 0xfae0fe81e711d6 0xc7223ecc691241 0x1c4c475847f8866) (w 0x25fa251c6f1140a 0xc23e84a3034a 0x2394505804088fb 0x10cc47844a3926e))) (q (q (w 0x14c4ff8a13063a 0x128c523837f029e 0x5e21bfc0030b56 0x5c41eb80150d36) (w 0xe1c18e843311de 0x1c3c38985e5095a 0x3f40868baf0de2 0x21a44f5880506fe)) (q (w 0x11f41ec87d110c2 0x16144c384bf07d6 0xf400e817b0b0e 0x942b1857d0b56) (w 0x28200ec14501aa 0x231408481f10e56 0xf62c385ab0006 0x7c4050c72b1195)))) (q (q (q (w 0xe821bfc58703fa 0x1cac07143eb8436 0x38e012814506fe 0xdfc07181a50141) (w 0x5140128587007a 0x5415f843c807b 0x5e411f84ad04c6 0x63c42385df01c7)) (q (w 0x4340a5814d064a 0xcd448f414b81fa 0x38a0a6c5ab0006 0x211c0b885e500d6) (w 0x3f408683250296 0xc741eb869b029a 0x27fc0bd870f070e 0x25a422d86f11a66))) (q (q (w 0x15f42d58003123e 0x740cf8145004a 0x1cbc46e403d807a 0x7409e803c81c7) (w 0x231463b82b0803b 0x1814617403d8006 0x1b4c18283971586 0xcf463b8604828b)) (q (w 0x406080883f0486 0xc140a2821917ba 0x942c3803d0da6 0x52e39581f7003a) (w 0x674197829d0561 0x1b4c0a282190202 0x5f4050814b060a 0x15f42c3801d007a)))))))) (q (q (q (w 0xf639585ab004a 0x24da050c24314d5 0x27fa080c0030112 0x28544804145866e) (w 0xcc404e8089025e 0x156c0aa409d860a 0xcc40ae414b80fe 0x4340508840829b)) (q (w 0x274044814d01fa 0x74182803d0202 0x76012857d0b56 0xf600e81351149) (w 0x8241c0839104e1 0x224395893a8113 0x231c0f88003123a 0x74012803d0b0e))) (w 0x6cc148893a813b 0x2744a88003123a 0x1ec01d007a 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,544992735355641897),(2,2150150839503328814783444000325636),(3,462803294968580892117430001136235794636806),(4,106113676853272),(5,144295509982560145972425375716587975385094),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(13,6198790622437203173461),(14,448170868138529172266330791988),(17,69823657306407806503739516),(18,36573917221512753183383637),(20,8043708269823003770934),(23,954875284611965065),(24,8707881124070914588813),(28,108312969494662),(30,299613529878632471329365221428),(32,122057334718623),(34,1139532766280286262),(37,137453853139116),(50,2150158273491421285300415744196626),(52,70126220951332925597876358),(61,761195758468890769),(67,88520953937948),(68,106114214789277),(75,869298094457823392),(77,673463561658670725436381659143),(79,1135026966690889852),(85,549711271537550549223010877575),(86,932349588215693471),(90,6715425574331791884309),(91,824257699801104414),(92,1139494272232570904),(94,1135034113382228164),(95,103366375415977),(101,8121049153),(102,1035949972368130207),(103,9335052421924169580646),(104,135254829965495),(105,12544308438262509412371),(106,1491011),(109,15973466271),(111,9335115471769868869828),(113,85770027671580),(114,83571273310232),(116,10330320812410021150725),(119,1135026413377650760),(121,135255903985886),(124,725166955476254736),(130,7969952822025031950483),(133,9335025395928627650713),(142,954848893111279751),(143,954862087519273109),(145,954862087519248519),(146,99517144965267),(160,869299193835274400),(162,139102986363061),(163,1139520661719793694),(165,110512261243028),(173,1567320846287626268),(175,4612230989170295930904),(176,8043708269822064246824),(180,9224371956933029240979),(185,1139529466739392672),(186,117110941622420),(187,139101040246967),(188,120960977617050),(191,6641539518845151330325),(192,106115020169369),(193,1076487319165960304),(194,12101532538946816909380),(195,262472003637522255042868428807),(197,123615875171906914477318165),(199,837758051981418645),(201,810716106271916062),(202,16980123821),(203,549711874266461908909627220116),(204,6641372837828102619166),(205,4462669911486872350414054800638092),(208,106115691421877),(210,106115020169376),(211,100616858050719),(213,1535794000366854229),(214,106113676853276),(216,139100503318676),(217,98964167204916),(218,886400735498763035595321565225),(224,299616552193167997103420096532),(231,139103120662711),(233,6678387955604946075700),(235,12953575596),(236,56494542790847540506626119759902588932),(241,972894631594926228),(244,138548666638360),(249,869283249304879120),(257,137453853221047),(258,548888),(259,27112816739),(260,106115489931424),(264,1315075283132653572),(265,12483674284),(276,9297969744653545283605),(277,14899667103),(282,11437445232199360462895),(284,10847144912192706764806),(285,1126035161672589484),(294,67102135258139205519483028),(297,9335052399374651277364),(298,138004548878532),(299,262471398990104467994314973190),(300,106115691282591),(301,7121298999747663962272),(304,1035925232752582793),(308,70124781911624448283377800),(310,558505181961437208),(311,11363433064927097757716),(313,9297717494691404152856),(314,1139532763796586524),(315,127006345191596),(316,15089733919010300411908),(319,864795044384989340),(320,104465886970025),(321,1107986125795090580),(322,139103724880047),(323,139101174309024),(326,106114684543133),(327,139100905914525),(328,76471679344578599114506292),(332,1067459227310989472),(341,1135034664614461636),(342,9335092954871377789040),(343,8117436682827998396440),(344,12282405036),(345,106115557138606),(346,139101174309017),(347,106115557081245),(348,9335070436322008604836),(349,130870278536229392593764366),(354,135252212621487),(355,12885893227),(357,999917878961578119),(360,9334921788944116072476),(362,139101174407328),(363,16980123805),(364,139101174407337),(365,1139516820879122592),(366,105015844110495),(367,76472749309785218502516894),(368,9335119953376042066052),(379,864796143695265936),(384,869295345208918173),(385,106115489849489),(392,619044376919470616649068347538),(394,9150648020036314529956),(395,106114684649631),(396,139101174472878),(397,1387141674136010772),(398,139100905971886),(401,9150274193224595308596),(409,1108007565802176671),(410,76472749309785218502434964),(411,139100905988277),(413,12752183462),(417,135252682399925),(419,869299193835159697),(420,12282380460),(421,869298094457749649),(422,106115489857681),(423,1139531664621707438),(424,106115355779217),(425,14966947975),(426,869299743590973588),(429,11400610305692517679124),(434,139101174423712),(435,8043748802220925706372),(436,549700692477222558758502850645),(437,86869539299358),(441,122058743996573),(445,139101174423697),(450,106115154288793),(460,139100369068205),(464,127006747730084),(468,1139532215181967388),(469,1139548159443722414),(470,93696104744499372399837215),(471,106115355779241),(472,119860794826887),(473,119860794368133),(474,106114684666013),(476,477901076598062975933941399685),(477,1040433780048076967),(491,76473634888614243275817118),(494,139104999669917),(496,105563317805080),(497,9335092954871377362968),(499,9335119974269313024024),(501,127006747828393),(507,139102919516314),(510,1139529467276435661),(512,108311694327940),(513,109411205955716),(514,116008275722372),(516,1139510222869733524),(518,51082871952001191691665436),(519,8117540287063462060180),(528,954875284611965060),(531,108203214796074095909396553),(533,100063678832694),(536,12027664488512367419431),(537,122057536045215),(539,1044962122311262409),(542,14027448510),(545,118210990170247),(547,1035945575865450695),(548,40878466961410820634091620507504132230),(549,1035941177416278150),(550,1035945575865442438),(552,1139532763663425689),(553,76168230282957340233236520),(554,810731503327289365),(556,1040449724912705683),(565,981899631557943408),(571,810733705034899477),(575,9335052404330306207903),(576,14899724399),(577,139102986289309),(578,287227781813447340498492997652),(579,92367097438248),(580,15053020595190753755202),(582,112709740839044),(584,113809252466820),(586,6198651001501764984897),(587,120406322233476),(588,88520954609692),(608,5903647235701421441064),(616,120960776265888),(644,981902380739747986),(648,1531274456545656852),(651,106114684543129),(655,990910679572709523),(663,122060287959238),(665,1108004270019068111),(666,14430101705),(670,977398225181523992),(677,16913375373),(691,139104194322604),(695,864788990829002777),(697,11363716799950899027988),(698,1535794001306615912),(758,186922681524277),(762,120960709206217),(770,12819292332),(797,990910679170424985),(802,136903694819497),(809,110513871986841),(810,810742502202318997),(818,138554371571884),(828,131407076245678),(833,1387163114612752404),(834,1693419988264484949),(842,126035018231867610875183154),(869,1261096415543894036),(907,968384432145957017),(913,15973728446),(914,1035927980457377879),(921,22972247214609227875139588),(922,1751936540138848260),(923,1769950938648330244),(924,1787965337157812228),(925,129757942939685),(926,1751958533056086060),(927,1823994134176776196),(928,3514653),(931,689132664120836148),(932,3547445),(933,124826092412252981700476978),(939,732948758678933967724783665156),(941,144294679154210597108698960016868626284550),(942,3481873),(943,3547409),(953,2629913),(955,3514649),(956,3547417),(958,2793757),(959,117111478493331),(965,3350817),(971,3186983),(978,2531625),(979,3481897),(980,257515709381291302889053274120),(981,3547433),(989,2531770942190438314583259836992748445617471973827037855748),(990,14499618272979467206722),(994,2531609),(998,3383607),(999,3547447),(1000,1693419987324821589),(1001,137455665397950),(1002,12953510066),(1005,3350845),(1006,869278299288141848),(1007,1004415980292735000),(1011,2629941),(1012,139104731644094),(1014,3547457),(1022,1135013221117165622),(1025,3481929),(1026,3514697),(1030,14610298737421724516418),(1032,11363487112520941248532),(1033,5030587293581873214118360373239960),(1034,990910679237533849),(1037,3416405),(1038,103065538357668497993728060),(1040,3514709),(1042,2810197),(1047,756685010740740136),(1050,900800198816596040),(1053,981901280825409620),(1055,864771401797632064),(1056,1134987379439861884),(1057,80273342496880),(1058,981902380337037398),(1059,819735405523927094),(1060,3383655),(1062,3481959),(1063,120960239009951),(1067,3481969),(1068,684627416702812184),(1069,74357498236005667501957255),(1071,69521204589670400959856808),(1074,819741999438938137),(1078,419247152002633912475140212974033521770502),(1079,1117012568181407864),(1080,16980222140),(1082,36574359943351278141587476),(1086,106115489980583),(1087,118761215746193),(1092,1107991623487602860),(1096,900799093062967305),(1104,120960709157065),(1109,15384967400829514850324),(1110,299617156656046276470695698461),(1121,1139537164461859022),(1126,106115019702326),(1133,16980041887),(1137,127006546518191),(1143,711649014467035166),(1149,8523395679932774604953),(1156,74960817064825511073480744),(1157,138004749852849),(1158,5132068671074418692135377921409044),(1159,1139532214645030940),(1160,990910678767501457),(1162,7261870196599025378302320429162534),(1163,136354877857879),(1164,886400735498763035597200875593),(1165,1139534964633034930),(1170,1130525565012910257),(1182,138554371571901),(1183,118210453307551),(1212,139104060186781),(1216,1108007568822436055),(1218,31240913386211602475062111454513679122098863259652),(1219,32040039506528530462162974),(1223,16711868629),(1226,2150190453584585897409895756611588),(1228,1116972980930379896),(1230,139104731513022),(1247,307041169708493860410606764060),(1251,15237542093418975084594),(1256,990910679572783237),(1258,34438015136444262051601588012094350313549832814596),(1260,139104194715870),(1264,1035927977974374454),(1265,11363577188362450542617),(1266,869294245831483545),(1267,9076770979996205965510),(1268,972895731106570438),(1269,3383639),(1270,131401304367238),(1271,15973728467),(1272,16980476124),(1273,12544308438262644121620),(1274,122060287959250),(1275,93091568025196665124397081),(1276,1134995625105424414),(1277,118757927362696),(1278,119305065267224),(1279,16980345020),(1280,990909030104211609),(1281,1116981226327506974),(1282,139102986444981),(1283,9297974255949753884726),(1284,120960776151199),(1285,139102986346669),(1286,626464158694615534887632552008),(1287,76171551115762211568451614),(1288,119688268305299409180672066),(1290,12282380447),(1291,1049422284114690072),(1292,1049444271125954600),(1293,139102650900663),(1294,972894631594926281),(1295,977386682523910208),(1297,16980476092),(1298,8560329682331811217544),(1299,14430052487),(1301,135802303979668),(1303,2040040),(1304,1040451924943102153),(1306,11363739315200122454036),(1307,16711876791),(1308,1139548159443738805),(1311,12752183474),(1312,104465886945415),(1313,12953313422),(1315,905316444572688532),(1316,9335025395928627650708),(1318,3416373),(1320,12581201904967103053844),(1321,8523301094992603586692),(1323,104465886994601),(1324,1108016912255041711),(1325,16712007896),(1327,963858841211682880),(1329,9150454357554480742416),(1333,12282380454),(1335,2040024),(1336,16980287676),(1337,118761215746201),(1338,120411020066971),(1339,139104999612573),(1340,83571004416024),(1341,972877036053012627),(1342,972894631594893460),(1344,127558517137613),(1345,1044959372659728548),(1346,11363716812595618291732),(1347,139104731644126),(1348,959372833770766469),(1349,103366375415981),(1351,9298226493818341236872),(1354,1139538264241840324),(1355,1139538264241840292),(1358,32702415023542671729326757736682564768141433520132),(1359,262470492037476336092465086468),(1361,127558517030949),(1362,1071984270166646959),(1363,76171071275208273185276037),(1364,16845750444),(1366,810733700538114069),(1368,8191210155471317229725),(1369,299617157098853683939135242248),(1370,103366375415972),(1371,15975348768584749072392),(1373,117659958976631),(1374,99135754459968184181399577),(1378,990912328638914717),(1379,1044959372122628260),(1380,99517749108884),(1382,1139538264241578148),(1383,8191210140627843129491),(1385,14430126278),(1386,1044959372659425413),(1387,990910679572709509),(1388,120960574963913),(1389,8523260544995784310824),(1390,135254830145749),(1391,113260906021007),(1392,139102651064516),(1393,113260906135695),(1394,1337586683192967176),(1395,279796513545776008663348224020),(1396,89464679944432381115809817),(1397,16711876809),(1398,2040009),(1400,102763306875727298473205780),(1401,12544348967910376710169),(1404,2040023),(1406,99136086640974748803276808),(1407,12544348966810663755796),(1408,120960172236960),(1409,16712122581),(1411,106115624181920),(1412,9076667379609771442320),(1413,137455463833759),(1414,136902083264576),(1417,137453383458999),(1418,106115624206495),(1420,2040039),(1422,137455463809183),(1425,16712122569),(1426,1040437629077045417),(1427,16712122521),(1428,972869339471618183),(1431,990910679036272800),(1432,1139529466739499168),(1434,2039961),(1435,136904633532440),(1436,9076870067985173766183),(1437,16711999704),(1438,118757994471557),(1439,846776246755106969),(1440,16711999641),(1441,106115154436256),(1442,139104999932077),(1443,1022438075987951764),(1444,106115154460838),(1445,127006345191605),(1446,12953510069),(1448,58337533809459526922141820),(1449,1139516820744831124),(1450,6896633338210592205112012689809490),(1451,972888031169290375),(1454,124807187701924),(1455,1044962122311188646),(1456,1067471872902930592),(1457,99136086640974748669059080),(1458,124806717800596),(1459,1126035159524974767),(1461,999920078052122781),(1462,1017921279804940452),(1463,106115422920873),(1464,106115154444448),(1465,100066162245719),(1467,12953510054),(1468,8191210148874247463057),(1469,139100503294127),(1471,105561505865792),(1472,138551350992960),(1473,14497276114),(1475,103367511472574634396368969),(1478,1134986279256465449),(1479,954842291477291049),(1481,1121524410521272344),(1483,16711606425),(1484,1139529467276443796),(1486,16980082797),(1487,98964436099124),(1488,138550545686580),(1490,106115490046112),(1491,12544348966810663952413),(1492,1135011022027219100),(1493,106115690315806),(1494,106115154362527),(1496,16912425025),(1497,109959283810345),(1498,419247151739009632069724114447339360550918),(1499,1135007172259709015),(1500,138004548583588),(1501,1139540462862368932),(1503,841875394796600938701922123796),(1504,136901949841589),(1505,16711753911),(1506,9150589481488167305336),(1507,139102650900639),(1509,1139529467276443844),(1510,16980476117),(1511,65289669037080275546341511),(1512,15089819494550180372486),(1513,981897982156210240),(1514,869298093987979421),(1516,127005875388585),(1517,14497276051),(1518,103366375415956),(1519,8560194570494699405465),(1520,108203214755541697383784486),(1521,19948899517284195091136516),(1522,13208400238713586335751),(1524,869298644079050780),(1525,1139516820879220884),(1526,1697874653382606856),(1527,11364000557514084491284),(1530,990910679237533853),(1531,1139516820879220900),(1532,139102986404019),(1534,2039977),(1535,972888031773327513),(1537,99135754491495030974652441),(1538,10330505466592283009044),(1540,118210252169397),(1541,8117535783463230546077),(1544,869298094457880751),(1545,999917878962176183),(1547,66524815999006),(1548,89464348038150891455676424),(1549,138000857333908),(1550,1108007568553951303),(1551,108202698242201285109932073),(1552,119860593524848),(1553,8560262142083443769477),(1554,1126035162209697998),(1555,118211661054084),(1556,963857187447693337),(1557,12544348966810663755801),(1558,1044962120633229447),(1560,16711868569),(1562,999917878425231520),(1563,972891332455694495),(1564,110512261300377),(1565,1035950524204638342),(1566,7969898762884168753285),(1569,4300366066397728973297321344311428),(1570,4381525421418350378099866479042704),(1572,139104999669933),(1573,139102986404013),(1574,7785431306752970793092),(1575,135805256892580),(1576,1139516820879024281),(1577,869299741644218392),(1578,756671264898752552),(1581,131407076384942),(1582,139102516682909),(1583,1693419988130267191),(1586,139104932839614),(1587,139104060407987),(1589,120960574890132),(1590,2040021),(1591,139104060350652),(1592,136900472651816),(1593,100617462030484),(1594,14430027929),(1595,100617462063261),(1596,1135023667215736916),(1597,954848886466486293),(1598,990910129481719961),(1600,999920078052401305),(1601,122060555944017),(1602,16712122473),(1603,1135043453593198657),(1604,16980025501),(1605,1135043458425094257),(1606,16980082861),(1607,12581201908815595192340),(1610,138555109671032),(1611,1040453574210543748),(1612,103366643851433),(1613,8117540287063193264261),(1615,591805464962424588981524570308),(1616,1071984270166999238),(1617,103366241099924),(1618,139102986444957),(1620,15973605566),(1621,1044962120432017577),(1622,14429986975),(1623,136902150922388),(1624,16980344893),(1626,11363577191111095369757),(1627,120960776331424),(1628,139104932454559),(1629,16980082845),(1630,999917878424895633),(1631,1139545960554815687),(1632,8744747577974843482260),(1633,999920077515530397),(1634,972894631259308180),(1640,1126036811477139662),(1642,13872496543863465910313),(1645,126451958227017),(1646,1693419988264484917),(1647,245138425051357206955090681877),(1650,120411020517574),(1651,815249400700018821),(1653,127006882062505),(1654,138551350993009),(1655,16040902799),(1657,16711852215),(1658,17614096571487847391846150224063021060),(1660,1139538264241643693),(1661,106115154436265),(1662,10330307299411780313096),(1663,66498890031625530464845957),(1664,118211795820692),(1665,16980304062),(1666,10957888430329154650148),(1667,139104194715838),(1668,1067469673342738564),(1669,9076870063036634284222),(1670,761196308224704647),(1672,990909030104375444),(1673,1139516263136411678),(1676,9076838537839242788999),(1677,93696104915640006664953897),(1678,10330316306611035054088),(1679,1035941177416278159),(1683,2150190453584401461496005454520324),(1684,16778715295),(1685,89464347903039054343864345),(1687,99135754491495030840434713),(1689,1139510773430009884),(1690,89464347790445215033270289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613616 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e7a04ec24519dd 0xf4424140a1803a 0x1b4c080c6f10e42 0x1c841e883aa829b) (w 0x25440bec6f102bb 0xf449c86d30142 0x942be85ab003a 0x9c0c38738803b)) (q (w 0x145418f831b05fe 0x9c09c8738807b 0xbec0c583210a2a 0x1d2435784f7027e) (w 0x286431881b10d6 0x61e49b824d1201 0x86647082d11195 0x290418681071081))) (q (q (w 0x76c1e98a15030e 0x112083c9371202 0x2f4428a41878e5e 0x261c2d884a1107a) (w 0x28441842718ac6 0x1abc138815b106e 0x218c40d84f7027e 0x232440989528143)) (q (w 0x7dc475429d91d2 0x2245bf42d183c2 0xe0600d82d106ff 0x232c50a86a30405) (w 0x142c14e83811182 0x15f42d586db0a4e 0x1e34108429d804a 0xa76395829c8703)))) (q (q (q (w 0xbf405d828906f9 0xc6c3ed878b03aa 0x8441b81490642 0x13340ad801f004e) (w 0x206c13885150986 0x43bc87490ebe 0x33744ea886b10c6 0x1af435784f701e2)) (q (w 0x22fa010c01d004a 0x8e415d40b98172 0xf6c1b687970e7a 0x20b417e860907be) (w 0xc6c26284cd0996 0x16240a483210d06 0x7c0138001137e 0x145401089d50942))) (q (q (w 0x1d2440d88490bda 0x21ac43188610ef2 0xa7405c80f119ba 0xc35e86af09ee) (w 0x600e80250ac6 0x22a4010c1f70111 0x4ec00540b9913a 0xdc401e85830ac6)) (q (w 0x1abc27b85831422 0x8142d780250ac6 0x218c40d886b0e92 0x409780b90fa2) (w 0x22fa01ec01d0036 0x229c369803d0202 0x16ac000812f113a 0x23a2000c0250afa))))) (q (q (q (q (w 0x1b3c677403d83da 0xf1c521899d0e46 0x2ee474896912a6 0x2eb4521809d0e45) (w 0x276480897f07a6 0x2ec04e81cf1a25 0x6c2d58c17013b 0x2ee01280010b0e)) (q (w 0x229c45f81cf1151 0x4bc45f818702b7 0x16ac00085870176 0x254a000c0250afa) (w 0x2ee48f88c90112 0x75646283851241 0x8e646481f10175 0xa260fe81f11195))) (q (q (w 0xa7650f8bff12dd 0xc11c837f03a9 0xbb455442bb8512 0x25c10183f31752) (w 0xaec46583718782 0x16ac00e83130dfa 0xa24001823903aa 0x53446541d58002)) (q (w 0x8e40ea8273039e 0x942be85ab0006 0x23820eac0010286 0x7c40c3c72b030e) (w 0x75215dc57d0b56 0xfc138437d8e56 0x206c0c2845f08ae 0xfe434880510c6)))) (q (q (q (w 0x9e20c2c42b03a9 0x2c28a831f0816 0x122435784f70276 0x41a005c2050b5e) (w 0x40449b427184ea 0x5344d641018da6 0x179426984f284eb 0x18c0598bb1150e)) (q (w 0x4ec22f87370e9e 0x39c0808a4704ea 0x128428a80e101ee 0x16bc4df849b093e) (w 0x614369837d04e2 0x16ac00186af09ee 0x50c10285630afa 0x21a440288631036))) (q (q (w 0x40ea82bb0fa2 0x2fba031c025003a 0x4061268a1501c2 0x16ac0ea8063030d) (w 0x572031c0250afa 0x25fc4a986f10da6 0x18c2c3857d0b56 0x57600081fd004a)) (q (w 0x2a7a0c2c1e706d5 0x9c0c285af0016 0x218c3a4881b0636 0xdbc45687d110d6) (w 0x158c35e84f702ba 0x3d40008143040a 0x940318585003a 0x247c46d88e482bb)))))) (q (q (q (q (q (w 0xa1c4b44185926e 0x73c490418792a6 0x25fa0eac937123e 0x61c369817d06e2) (w 0x15f42d5800303aa 0x161c00e817b0626 0x5f60ae802500c6 0x132c3048bd911ed)) (q (w 0x26a20eac987098a 0x2c39785e30ab6 0x1254215810103aa 0x212465a82f90d22) (w 0x218c43087491036 0x5f41b787d110d6 0x814031858502ba 0x1af435780010286))) (q (q (w 0x942b1857d0b56 0x1c1c18f4001803a 0x21ac3a4803f0a1a 0x156c2718927027a) (w 0x15f400185e30bca 0x1abc62f82fb09ee 0x35409a80e50512 0x9400e80010662)) (q (w 0x9c399400b8b56 0x291c0708a350a2a 0x1d2419880d5089e 0x317c431881b10d6) (w 0x2244b740638d5e 0x1cd41bb83808203 0x14342058bb5146a 0x317c4358749007e)))) (q (q (q (w 0x3544c384c30d5e 0xfe2c185630662 0xfc080c10111a1 0x4fc001813900c6) (w 0x394144858309ee 0x9400e8001026a 0x62c18f400b8016 0x158c2d784890e0e)) (q (w 0x1d2419880d505f6 0x160c3578c5f10d6 0xfc395800a807f 0x2e00e8001004a) (w 0x94005813d0141 0x462f833101aa 0x2f8a005c01d0d5e 0x145401383750272))) (q (q (w 0x2c07a8a35063e 0x21ac43187491036 0x317c09f82fb01aa 0x13dc00e80010662) (w 0x84a000c0030d5e 0x96a005c3cf0792 0x1f74454401d82ca 0xfe5a6856e804b)) (q (w 0xf041f682ed0501 0x247c5a6892080c7 0x1c72050c003123a 0x57622684d709b2) (w 0x23120bec6050501 0x247c490893718a2 0x75601381d88317 0x14611f80a900a1))))) (q (q (q (q (w 0x5ec4a981f70175 0x237407688ba8177 0xfe182803e849b 0x69401ec12f0079) (w 0x96e45389531272 0xfe5a6803f1151 0x2dc47386a31639 0x229449d812f0782)) (q (w 0x96c01fc6d3007e 0xacc03140b78036 0x96e1828b49047a 0x920c9c12f0325) (w 0x2de05b813501ca 0x3964a981811271 0x31cc07e810d107d 0xc145358b4d0486))) (q (q (w 0x2e82072c0a101ca 0x284138c93b0522 0x10cc0a040a181ca 0x4f447285c3078e) (w 0xc490891d03fa 0x1ac092883e81cb 0x5060f3814f00ea 0x85413183991701)) (q (w 0x25d436782470666 0x1ac4f5852b0852 0x434289883f1032 0x10cc0a080e101fa) (w 0x23ac2e181e7053a 0x1abc27b813d0302 0x16d45e941418d7a 0x1c3c19a865d0b7e)))) (q (q (q (w 0x15f45bf897f0de2 0x19741a942758302 0xba417b82c30e46 0xc74192823f04c6) (w 0x1bc4505870f0e26 0x20fc2c3806b12fe 0x42407e810d1196 0x6042be833104ea)) (q (w 0x65a0a0c0010282 0x504072418182c6 0x39413880b70142 0x22fa050c0b70142) (w 0x6c405bc901025e 0x3964b28305142a 0x1cbc07280e10381 0x28435784f70e56))) (q (q (w 0xa144c2895e81cb 0x14540a4831d003e 0x3b40e687130b86 0x34cc47485850b02) (w 0x229c4b4812f0de2 0x10c1fd857d0d5e 0x7e27b86bd0a56 0x5f450a8a0b016d)) (q (w 0x206c4f5801f060a 0x21ac43188610ef2 0x3942be872b0fa2 0x7e00d80a10002) (w 0x7c452812f0331 0x29e4050401f8142 0x60200fc01f026a 0x1d45b988430b86))))))) (q (q (q (q (q (q (w 0x320a05bc14f00d6 0x1034460845f0b86 0x2de0a78053016e 0x20ba072c55b13f5) (w 0x16d42cd80fd002a 0x282c5648ce70b7e 0x24dc18282b106d2 0x17ea0a0c003123e)) (q (w 0x65e5b281818c72 0x1cbc4b281b11761 0xd0412188428333 0x1cbc4b286d3060a) (w 0x5040cc80fd021a 0x6662e184508283 0x27320d8c93711ca 0x86c2148b650302))) (q (q (w 0x328a0c0c407135a 0x7062e181e708fe 0x10a410d81970e49 0x52c0c081c111e2) (w 0x14ac07084070362 0x206c4f585130a1e 0x4f43e8886310c2 0x1abc27b81410662)) (q (w 0x7c39580030d7a 0x2840d980010142 0x247c0a289368283 0x90c42041458006) (w 0x25920cbc969140e 0x4340cb8a0b02fa 0x51439781d301fa 0x28439581410afa)))) (q (q (q (w 0x79c0204145803e 0x24dc4728a0b0b86 0x2d8c12b80b6832f 0x226c28a8053084a) (w 0x1ec0c0814f08a6 0x81435784f70296 0xc2be81970286 0x27ea03dcbb703ce)) (q (w 0x1604035875b01de 0x145447088410942 0x38408480fd021a 0x1abc27b8bb700f6) (w 0x15f40cb8143040a 0x1d6c003407b8006 0x23c42c28581084a 0x13dc0a581c11182))) (q (q (w 0x29dc0a182050d5e 0x1ac02840b78de2 0x1cbc4218b73063a 0x27fc05b80fd021a) (w 0x14ac211819700f6 0x4fc40d89eb100a 0x2184434813d0272 0x51419887d110c6)) (q (w 0x1cac00186bd09ee 0x15f400080a1003e 0x194003401f8282 0x160435784f7084a) (w 0x28400f81b2800f 0x9c2bf87ba803f 0x2e9c28985150a56 0x76203dca35063e))))) (q (q (q (q (w 0xc82050c02700ca 0x2e205bc51503aa 0x2322077c0f101ea 0x2eac51f40bb8176) (w 0x1eea0a0c12f0ade 0x1af443a8321004e 0x50405d414587f6 0x60667787228177)) (q (w 0x2e40a282f90175 0x1d240018ba70afe 0x1454289886110d6 0x13dc3e888631036) (w 0x1abc00f801b01de 0x23040d680888177 0x4bc04e85c311d6 0xf40c3409d8172))) (q (q (w 0x2da05cc8a712a6 0x4a40a0800705f2 0x1abc289804307f6 0xe4c031414589ee) (w 0x5f40a288a9117e 0x2ec04e80ef0172 0x21ac43187491036 0x27600f801b0fa2)) (q (w 0x14ac4f5886119b9 0x435e84f7013a 0xadc00e409d803e 0x2dc0038512803b) (w 0x10cc00e889d08ee 0x314c29585c3036e 0x206c4f5889f0012 0x218409e81390e92)))) (q (q (q (w 0x354454886b10c6 0x4d417d8c5f027e 0x1abc27b809d0662 0x7c18980010d7a) (w 0x2653c80078036 0x273200dc12f182d 0x6c004409d99d6 0x1cac0034009800e)) (q (w 0x2ee21984828173 0x2e445f80ef8b3e 0x32d444e81e10b86 0x1f44435874905f6) (w 0x7c003813d113e 0x57a003c009026a 0x7c07a80098286 0x167400a40b9800e))) (q (q (w 0xd4414b80af033a 0x5940b383f10426 0x6dc39184e1056e 0x170c1e38a430866) (w 0x2be49088e5118a 0x1a52080c2890201 0x143c0328cdf0dd2 0x291c08084251422)) (q (w 0x4f44f5852b015e 0x4fc43188610e72 0x13dc05c82fb18be 0x400186bd0d5e) (w 0x39c0708143040a 0x7c07a828901ee 0x1af43578575000e 0x27c4660817c8173)))))) (q (q (q (q (q (w 0x9cc1b2890f1196 0xa240a1818b0472 0x243c142848281cf 0x23ac4bf89750b86) (w 0x10a410c82890112 0x2bc2958a470202 0x317c430813d13d6 0x3d414480b901ce)) (q (w 0x1af435784f701c2 0x1c00f80010006 0xf0417683f2815f 0x240d58ba68173) (w 0x26003801f09ee 0x1d2440d89eb00f5 0x317c435886310c2 0x1abc27b800905f6))) (q (q (w 0x81400f80010d7a 0x2605780070286 0x2f4c4f8866302f9 0x232c0a685bf0b6a) (w 0x62c1398365121e 0x1ee0a182890472 0x24dc073c1fd06c9 0x1c3a07bc921123e)) (q (w 0x286423c865f0bba 0x113c0fe817d0de2 0x9a2080c55b00fe 0x4040ae8adb0c7a) (w 0x142c03f814b0246 0x1b4c0fd80030a4e 0x40637881fd12a6 0x516289857d1689)))) (q (q (q (w 0x16342cd867317a5 0xcec35383ab0c3a 0x10a44ba8adb17b2 0x20644f5852b0846) (w 0x4044b78145828a 0x1b4c378817d04f6 0x13dc0fe895312fe 0xc07b86bd0d5e)) (q (w 0xa7437881448203 0x5f413d80b912fe 0x3dc08081870da6 0x1abc27b807b02f6) (w 0x2f8a03dc0030d7a 0xc7c28a80270516 0x4e43a4881b146a 0x317c09f886b10c6))) (q (q (w 0x2bc004807b05f6 0x400186af09ee 0x50c102801f0626 0x7c40714009800e) (w 0x186c120828e80f7 0x167c31c85ef13fe 0x3de4af80af8d9e 0x25a446489590852)) (q (w 0x27c2080c0f50846 0x235a0a2c59f1982 0x64214830d17b2 0x1d45d8814511a2) (w 0x404686817d029e 0xc243807b148e 0x6607a80e10e56 0x2314077c5c301dd))))) (q (q (q (q (w 0x2ea080c93711ca 0x2ee2cf88f10b86 0x10a407780af11ed 0x291c2118bb10176) (w 0x384001872b0202 0x14ac00c813d010e 0x1af43e8886113d6 0x3d4000800909ee)) (q (w 0x3d40718007003e 0xc6a00cc01f0012 0xdbc2c082ff0142 0x50c102807b196a) (w 0x144c021886b0e92 0x218c40d84f70a2a 0x58203dc6af0fa2 0x12540044087802a))) (q (q (w 0x41c2e189008143 0x30e40a340af92d2 0x30e44d640af815e 0xa600a80288177) (w 0xa942da80fb0335 0x27c40a68145073a 0x2dc17c833f0796 0x814057819f026e)) (q (w 0x25640be86d30286 0x144c2be80bb1872 0x2be61c88d109ee 0x2ed204ec09d12d1) (w 0x2de2be82051962 0x1b4c19f8b7b0755 0x3dc46440bb8de2 0x81c3a582f90176)))) (q (q (q (w 0x27405b81370e7e 0x109420589bf0aca 0x50c10280af0852 0x12842be80430846) (w 0x27627b85150a26 0x25642178bd91345 0x9c39c8c39101a 0xbe417f831b00ca)) (q (w 0x27465a836f0b02 0x814001807b0142 0x10c43587490286 0x21844f5852b0e56) (w 0x128400380010d7a 0x13dc00c85150a26 0x243e888631036 0x2f8a032c6af003e))) (q (q (w 0x28d418f802706da 0x145403282fb0272 0x27ac29580430032 0x218c43087491036) (w 0x81400487d110d6 0x13dc00f80070286 0x400186bd0d5e 0x1e1db82128003)) (q (w 0x3042004c63d1955 0x6637a8213075e 0x9aa00fc35f0425 0x86c5b78643075e) (w 0x1e1de80068087 0x98a032c40b19e9 0x99a03dc31d057e 0x39204ec2470c72)))))))) (q (q (q (q (q (q (q (w 0x3c445d40a180fe 0x2c5588212815f 0x2ee18c83ee816f 0x273a004ca530011) (w 0x2071c0010e52 0xb644bb40cb8196 0x24bc07189d70196 0x38e00089490006)) (q (w 0x532072c12f11f1 0xb9c15b40f78b3e 0x2182080c0970602 0x41e17d8c5f138e) (w 0x2e9c2c383791039 0x9b446d80e4826f 0x8446c813713ae 0x32c4bb864f0c92))) (q (q (w 0x13dc35e810712c2 0x1abc001892f01c6 0x3b445e40018002 0x1564322400391be) (w 0x38e55385fe8197 0x1ea072c1f70201 0x33bc0dc407b864a 0x41e10b8acc8203)) (q (w 0x163c43741378d4e 0x13ac277886e828b 0x434055899882bf 0x171c437416181fa) (w 0x53c03a899882cf 0x190c23c414f9a1a 0x62e1cd8b3e830f 0x1ec22384d70375)))) (q (q (q (w 0xc7411f80a900a2 0x17440b0886e80a3 0x1a8c389858d0b36 0x2744fd8051064e) (w 0x53c086899900d6 0x62c09280a103ce 0x2b3410940518436 0xaf418e8c9916ba)) (q (w 0x190c035c26704d6 0x26ac03dc21b00fe 0x28668485f8813b 0x3422035c21b00d5) (w 0x4962fd85f9006e 0x53e34c869d0656 0x5862c7859d002d 0xcca0c5cac510dd))) (q (q (w 0x2c720cbc5c31972 0x167c5b5419b8de2 0x1bf412d8c948357 0xcdc05f41b18002) (w 0x44b381b113be 0x86c0a786e08363 0x142c0d880cb0c82 0x41ec8c948197)) (q (w 0x4f4501414f8dfa 0x32c0a7897d034a 0x19cc4ec414f8002 0x6ce09e88fe8363) (w 0x277c000852700a2 0x4d445e40518002 0x53c00080510383 0x16740a240518196))))) (q (q (q (q (w 0x16d42df886e8197 0x53e2e78166828b 0x253a028cbfd00a1 0x146028800117fa) (w 0x13020e9c13d12cd 0x75607084550932 0x7660dd8cef0e4d 0x190c10e84170bfd)) (q (w 0x87420b8aa7040f 0x464a421980f2 0x8ae2e1822a8473 0x316a11fc6b70909) (w 0xc2c101871f164a 0xf0405c83a31552 0x39404b8ba90da6 0x1b3c08040978626))) (q (q (w 0xccc391835901cb 0xf1c2e182ed075e 0x6cc0fe82090a2e 0x259c04482091752) (w 0x22f418981fd012e 0x22600080510472 0x1bdc53a80e51615 0x179c255843d10de)) (q (w 0x170c39181ed0bc6 0x1a6c58540e5878e 0x13b443786f7158a 0x170c0f68b010bca) (w 0x138400e81b88203 0x7b408080cb0cee 0x761e385c30e46 0x1d244f1809712cd)))) (q (q (q (w 0x237c5d383791046 0x7b4072855f003a 0x14427b85270a16 0x2240a1823913be) (w 0x16d4437401d8002 0x32e09788fe812f 0x760448001003a 0x257a044c3a507c9)) (q (w 0x2daa080c6c10d8a 0x2ff400e42398b86 0x7bc15b8208803b 0xf1417383f28413) (w 0x33420f7c1ef0412 0x190c616420989a6 0x95e32e886e848f 0xc7c190836d0421))) (q (q (w 0x167c2d5814c8423 0x16342cd886e84b7 0x9a615a897c84cf 0x17944fe84e308ad) (w 0x200c46f859f0356 0x145411f881f06de 0x163443741ab8d6e 0x27f459885e3186e)) (q (w 0x27f4598423f9356 0x30dc0b3426d9356 0x16d4331886e82cf 0x167c0a689f10b7e) (w 0x3bc0d9414d82fa 0x237c0f8825b12ce 0x22f400e805101ea 0x167c24142718002)))))) (q (q (q (q (q (w 0x3d412d88de84e7 0x6243be851284b7 0xdbc0e181a90afa 0x9ec46f88ff0756) (w 0x5f407b822b133a 0x16ac35b86f10da6 0x427b896704b6 0x22f40f3823e8313)) (q (w 0x8fe3788b448353 0x2084289857d0082 0x1cfc3c982110f92 0x9c40d581a90816) (w 0x4fc09c88ff03ce 0x14a40c482fb027a 0x1adc12884f70b56 0x7445e899700a2))) (q (q (w 0x16d412b413f8002 0x1bc407b870f0b7e 0x3de07a88df0b3e 0x26ac4fe807f030d) (w 0x245c4e5852b0852 0x2a1c269867309b2 0x21bc40c85bf13d6 0x15f42c6859b0a26)) (q (w 0x197c46f870f01ea 0x1bc4369817d029a 0x22f435b84f712ce 0x9b40b341878002) (w 0x79c4d589fd0352 0xd6c65a4167917a 0x15f42cf88df01ea 0xa8c02041898d6e)))) (q (q (q (w 0x1bc42e189ff0e1e 0x4f447f81e70312 0x13dc09f818705f6 0x400e88bd00a2) (w 0x445e801d04d2 0x1a6c33b818a827f 0xa3c1ea87210e46 0x1bc438787130cba)) (q (w 0x1c3c32e814e830f 0x259a0a7c6f1030e 0x32c000801d11b6 0x1c3a00ec001027e) (w 0x61e32e841104aa 0x7609f81350039 0x257a09fc13512cd 0x15742f3418b972e))) (q (q (w 0x6ae46d88f68353 0xeaa108c27308ed 0x26741f182850b1a 0xd4462142558de2) (w 0xe4c1c18395062e 0xfbc15f834e84af 0xd842be825b87ea 0x9a635b831f0a26)) (q (w 0x310a138cb411145 0x1c9412b83dd0606 0x1a5c3648157167a 0x7f4593855d195e) (w 0x95e19883130a16 0x113c12b8b191169 0x9d61ca83dc84af 0x1b8213cca510a25))))) (q (q (q (q (w 0x2d8a140c6cd1726 0x1a44304428780be 0x1d2440d884d04d2 0x9a641588271052) (w 0x1c84145c19503ad 0xc4c13a8476851f 0x285c51742758de2 0x95c45342918db6)) (q (w 0x9a429542578502 0x267433385ab0bae 0x10a40ca81d70e3e 0xa4453782570d82) (w 0x13dc37886c704ea 0x267212bcb3517fa 0x9a6378871f09ba 0x95c13acb351151))) (q (q (w 0x1b1c593802484af 0x223a12bc2570dfa 0x199c340428180be 0xa5e1bd88908523) (w 0x24e2032c3f900c9 0x15c4014429d826a 0xaee137886c854b 0xd9215fc13504ad)) (q (w 0x2c2c43281cf0bae 0x95c15f86f10dc6 0x4bc68942bf8d8e 0x95e15f8257026a) (w 0xf5418e8c8d0665 0x1b0448c42bf933a 0xba6164867885b3 0x239212bcc8504ad)))) (q (q (q (w 0xa6c11342f783da 0x95e3638256864b 0x21ba054c0a90425 0x288c4ff84b70ae2) (w 0x341c13486750632 0x1b3c0ca81d7133a 0xcd60f288fe8667 0x4199c3331395)) (q (w 0xb842fd435b84ae 0x95c19942e18bee 0xd7e31889da8667 0xda620b82250bf5) (w 0xdae451862f1175 0xc642b883e71445 0x341c1348675055e 0x1b3c0ca81d7133a))) (q (q (w 0x249a1b6c6fd116a 0x18bc46e43719766 0x18bc4e44375918a 0xb821bec92d06ef) (w 0x5400b80110802 0xa2c4ce82690ae2 0x1b3c4ff8a23096e 0x341a1bfc61f0bde)) (q (w 0xe0614583190cea 0x19d430c437f86fe 0xc4c15a837e8733 0xddc15a892c8737) (w 0xccc1ad836d0736 0x2534317891c86db 0xebc1dd82648737 0x17bc5b7821b020e))))))) (q (q (q (q (q (q (w 0xdfc0fe82d48793 0xdb401282b506fa 0x96199835b0dfa 0xcce49982b51175) (w 0xd6e20b821d0741 0xa2c1f7813d0669 0xb0c33c4335917a 0x1b4c1f682690fd2)) (q (w 0x180419a89670782 0xcca19ac257004a 0xcce00086290c42 0xdb609e816711fd) (w 0x22f41b680e712cd 0xcce012833304ae 0x276a1b6c28b07dd 0x24d400e83a18c46))) (q (q (w 0x9743d2831e8797 0x298c11882fb00be 0xd941f9896705a6 0x1adc07a862b0516) (w 0x237c1e5894f03fa 0xd841c18395071e 0x22f41998025066a 0x189c000433584ae)) (q (w 0x960128333066a 0x4d44b388db0195 0xcd612b80250667 0x944189837f06ed) (w 0x25321b2c0010c52 0x4d446643778c5e 0x4317836506ee 0xdde1bf837c86cb)))) (q (q (q (w 0x5c00880151069 0xf609a803c86ff 0x1b5c1828cf91111 0x187c1be891f0bde) (w 0x187c1e489e08797 0xf4e09a89648793 0xa921eac93300c6 0x288c3908269096e)) (q (w 0x1bc4367828b13fe 0xddc09a806313c2 0xa9600083d50c42 0x4d41e580630791) (w 0x41ea8621054a 0xa96012833506ca 0xc6a1e4c00714ad 0x18844a643cb8f8a))) (q (q (w 0x188449943d5928e 0xe044f0437786ee 0xc6409a83770792 0xe3c1c983650002) (w 0x960128335054a 0x25ea152c3a11395 0x166c5e943358c5e 0x18b44bd43658b1a)) (q (w 0x84c1dd839886ef 0x104454a43998d9e 0x1aac2838bd30743 0x41c21b8399061e) (w 0x1b3c2f7835b107e 0x25ec3108975048e 0x24841bb896f0de2 0x25f4000861f066a))))) (q (q (q (q (w 0x12012c257004a 0x346c11a8139074e 0x208c106820f0f9e 0x1adc27b851304f2) (w 0xbf454e400585f6 0x8d6348813985fe 0x21b2123c3cd05b9 0x19e43f442579022)) (q (w 0x12c439d890c84f3 0x61e35b81870cba 0x51a16ecaed1351 0x51e09a8aed025e) (w 0x197c09e819711e1 0x268c002857d0e1e 0x296c4ac86350d8a 0x22bc5cb86f10d8e))) (q (q (w 0x8144fe8aeb134a 0x1c3a0a3c025028e 0xdfa0cbc65d0b4e 0x65c26885e30b6a) (w 0x285c46883a903e2 0x1bc436386df0c7e 0x51c07a80f113fa 0x51c5768926828f)) (q (w 0x1b1c5918940828f 0xd8c4ca4147828e 0x4cc574812910da 0x1d2440887ab05c6) (w 0x206c28a840b1056 0x10a4360852b104e 0xaea17ec4f70d6e 0x4cc1168771149a)))) (q (q (q (w 0x1840e68ae70292 0x22ea17fc36f05c6 0x25945cb830f825e 0x9cc65c88fd027a) (w 0x15c119825c866b 0x1c4c154836110da 0x20444f9857d0906 0x209c3d587491036)) (q (w 0x23da02bc6b71056 0x4bc47688f905fa 0x10a402b852a8467 0x81445b88b50d82) (w 0x9cc1548cb90466 0x94171863109ee 0x142418842058de2 0xf5c2f885b5002e))) (q (q (w 0x7c452d823909a2 0x1c3c363855d172e 0x65c1ee83890b3e 0xb3413942338de2) (w 0x8142d58a8718ca 0x149c28583350466 0x81601286c707b2 0x204465a840b0469)) (q (w 0x20a43a488ab109a 0x8d61b7882b104e 0x236c5cb830f11f9 0xeac2be800512ca) (w 0x16ac5438c65059a 0x18ac21482350a56 0x264c4e488dd0d82 0x1b1c3788025139e)))))) (q (q (q (q (q (w 0x4bc0d5400589ee 0x6ae45a813512be 0x27ca11cc26904f1 0x10a42be852b104a) (w 0x13dc0d583ab0d82 0x27ca13cc6f10d6e 0x32d42be87c91042 0x62c46b82fb0756)) (q (w 0x15f41d542fd8d6e 0x14ac413881b13e6 0x2e5c08082fd0852 0x9427b823904f2) (w 0x9e636386f10d6e 0x62a187c6c1170d 0xc3c0d588f7027a 0x15f44f9881913d6))) (q (q (w 0x9e465c827f13fe 0x1adc01283d909ee 0x5243b983e48317 0x22d41b78061039a) (w 0x4a44ca41ab91ae 0xc8444e8363041e 0x19341ff8cb5063e 0x204448c860f0d22)) (q (w 0x208c40c87491092 0x10a436086b713e6 0x9e61ab839e8253 0xc4637889ff168a) (w 0xf92094c1290355 0x346c0de88c906de 0x2e5c17e81a90202 0x208c3f687cf0252)))) (q (q (q (w 0x134c188857d13e6 0x334433383a5059a 0x62c2d58a8718ca 0x814002863105c6) (w 0x1bc401286b707b2 0x9a43ef40058d8e 0x2d2094c6c718ca 0x65c0948605027a)) (q (w 0x3c437883dd073a 0x8cc1088cb902fe 0x941ec85270a16 0x82454340b5800a) (w 0x2304094c5c314e6 0x15745cb88c9027a 0x1407a80b508ee 0x1658c86f10d8e))) (q (q (w 0x1bf409a812f0309 0x23920bfc271016b 0x2e5c48f813d0252 0x5fc05a88a30aba) (w 0x1600286c70de2 0x32d205ac29b0bf9 0xcc40c9412985f6 0x2cd4452417f853a)) (q (w 0x1437e817f030b 0x4bc4734005828e 0x5fe33a8aa4828f 0x4fa0c5c48303a6) (w 0x25a0b3c16711b6 0x7c42f1826d1602 0xc420c9c8bd13fa 0x16d42c6899d0316))))) (q (q (q (q (w 0x18dc0c3843710de 0xf6427b86cf0bde 0x23fc37889ab004a 0x62e002894f02ce) (w 0x64a0d5c0970bc5 0x64e4d5859f025e 0x237c44c859f1221 0x71c0e181c913fa)) (q (w 0x23fa0e4c9ab037a 0x2220c9c1670326 0x21bc41182690fda 0x15f42c6859b0a26) (w 0x9fc1d582388113 0x259c36980890e26 0x64c46f836f027a 0x59c47f818b0392))) (q (q (w 0x253c35b83d909ee 0x24d401289db05c6 0x25a0c5c0050de2 0x167c2f184d104da) (w 0x22f446f89fd03e2 0x253c0c580f101ea 0x32ec46f418b800a 0xa20c9c36106de)) (q (w 0x16fc2da8567027a 0x9ec142867511fe 0x167c1398197029e 0x9a404b40298de2) (w 0x9fc32e83ab0e42 0x25e37889ff0e1e 0x1aac2df867313dd 0x16342cd82f910de)))) (q (q (q (w 0x17bc01480970312 0x944a783d90d9e 0xa600286f109ee 0x95a0c9c1930049) (w 0x4ec0d183e50fce 0xaa418788ff035e 0x167c1398057029e 0x1adc4cb89d3004a)) (q (w 0x22202bc6f109ee 0x1b4c47f80970386 0x253c35b83d911b6 0x197c020408991be) (w 0x62447f870f03ce 0x2244b382fb027a 0x8d445e830f0b56 0x64c02b88df05fe))) (q (q (w 0xa44e589170852 0x1adc4cb89d30de2 0x24d44ed863105c6 0x13dc0c58025129e) (w 0x15dc2844029800a 0x76c077405781ba 0x3dc4b3813d11fe 0x3d446f80f1117a)) (q (w 0x144a780290113 0x3be15e826081bb 0x317a07bc5411461 0x1ac42b9413b8d62) (w 0x64e1fc87328317 0x346a0d1c6b119a9 0x1b0c0da41af8d86 0x7263188286836b))))))))) (q (q (q (q (q (q (q (q (w 0xb7a0edc5bd11f5 0x4c0554205860a 0x50619881408157 0x952011c1ed0045) (w 0x17cc37242098d9e 0x1c3c2a7869b0a3a 0x84658186970b2e 0x76a119c1f90771)) (q (w 0x124c05541db8a8a 0x8e2e180228157 0x8d64ce82850755 0x5de19f833702ed) (w 0x1411cc3050d9a 0x95e2e182be84ab 0x986363812f11d2 0x984138cb35114d))) (q (q (w 0x227a13fc13504c3 0x9fc09e8b3504ae 0x1412a86c704c2 0x9560f38c36800b) (w 0x986318862b1391 0x1c3a13fcbfd0009 0x1a8c1a242878962 0xccc45e429d8d2e)) (q (w 0x4dc50a42bd84fe 0x9fc00e861f034e 0x1b3c04b41378052 0x59c311814f1396) (w 0x259c17d818913b6 0xf644a784f7026e 0x9fc0128029003a 0x28940ae8478826f)))) (q (q (q (w 0x48c10b80970bba 0x52c0be814d1872 0x1bc430f807f0ab6 0x5f204bc9670da6) (w 0x272c091c5ef020e 0x276c04b89ab0c46 0x23fc09e861f12ce 0xa415e8137003a)) (q (w 0xf6413f850b0a4e 0x2de405b4029804a 0x2a5c01740978016 0x17bc10d83eb00d6) (w 0xc143698176805f 0x66445e40b78052 0x259c09e813511fe 0xa6014827f016e))) (q (q (w 0x187c311802f1395 0x13440d5402f889e 0x4de2df8c34816f 0x26ac13680b704ce) (w 0xc1456482b0816f 0x53627585e48297 0x253a0a7c7eb07c9 0x22f400180f11912)) (q (w 0x3720b3c0050052 0x74a0b3c1670332 0x23fc01480e10296 0x1600280dd02ce) (w 0xa205bc9fd016d 0x9fc4a7827f0112 0xa407084088113 0x27206ec089000a))))) (q (q (q (q (w 0x37400189db005e 0xa4285801d0112 0x24ca002c27f000a 0x239200ec6210c52) (w 0xdc2014c8fd0c5e 0x112017cbb318aa 0x11661085b50b1a 0x22648f862f12c9)) (q (w 0x2762c685b70bc5 0x37634c86a7067d 0x30842da858d0469 0x1bc436784370e5e) (w 0xdf42f783a1004a 0x430f802f003a 0x2f7c45d414b800a 0x85c51182950036))) (q (q (w 0x11413486050cbe 0xcc401284f7030e 0x336c4d486d30de2 0x430f814b0246) (w 0x3d40ea4167800a 0x25340918cdb02ce 0x430f80250e5e 0x48e0a58251000a)) (q (w 0x4f447e83cd1639 0x17bc36781070732 0x1bc40a580010c3e 0x14012872f12ca) (w 0x27461041678246 0x2dcc2ad81e704aa 0x13dc0c381351176 0x25944a686f10c3e)))) (q (q (q (w 0x59c66d89a90246 0x14012872f0002 0x48e2da8c20813b 0x7c40cb85e309a2) (w 0x115446e855b0b3e 0x336c4d4809d01ea 0x1cbc378894d02ce 0x27600280250002)) (q (w 0x59e45d807f1351 0x18844d1807f1169 0xcc4035801b02ce 0x2740a5861f004a) (w 0x6e002800119b6 0x1ae4d486211345 0x41c1cc83871931 0x52c000861f0bde))) (q (q (w 0x27820b3c005013a 0x22ec00d8177826a 0x59c66d89a900f6 0x940a5809d0e5e) (w 0x21a002c0050002 0x292200dc5910b42 0x9a2012c1030a02 0xe044ff407b8782)) (q (w 0x170405381ba813b 0x16342cd883a8297 0x197420c85fc82cf 0x91436b8448830f) (w 0x165c2cf88d28313 0x5400b84008333 0x31aa0d3c41f0832 0x4d443241ab8b2e)))))) (q (q (q (q (q (w 0x8d61ac839e83ab 0x2f2a051c0a30181 0x4400b84050802 0x9b6003827684ab) (w 0x9a203dc6d300f5 0x3fc42142778516 0x85610a832684ff 0xac644c805d1355)) (q (w 0xaf609e8135113d 0x54202811b0a45 0x19740d380170022 0xb7e1e58148857f) (w 0xbf62fe86550a45 0x21d217fc3c51951 0x154440a431185f6 0x16d41a982548643))) (q (q (w 0x19742cb85511902 0x42c11a4255979a 0x27fc27f81791402 0x2f4a085c5510b2e) (w 0x22ea11acc210e5e 0x254a022c045026a 0x1cbc454804b026a 0x8d42da86f1008a)) (q (w 0x28a022c2350216 0x18ea033c49700ce 0x19dc17f40a38aa2 0x165c4ff8319046b) (w 0x27bc500827885ff 0x177c0f884d3087a 0x9e62df855109a2 0x33bc09e8a43113d)))) (q (q (q (w 0x8240ad83c50e46 0x56e1ec86fd055e 0x199c424869105b1 0x257c391886110ea) (w 0x2740eb8cdd01d6 0x4d412989591192 0x317411f83d90d7a 0x1aa104c1cf140a)) (q (w 0x82404e806b99b6 0x13fc2da8ad902b6 0x28141b08255057e 0x165c5e689ff18ba) (w 0x10ac4a9415b85fe 0x94e09a83e08413 0x112025c04b0411 0x2f3432e8597047e))) (q (q (w 0x9e4129404582b6 0x165c11f89ff008a 0x1142df804b02b6 0x165c0ad823f0de2) (w 0x16d40e7813e808b 0x95445e8bcd057e 0x28144ff8319046a 0x12e0228c5d0b2e)) (q (w 0x27fc085827910dd 0xe62085c597047e 0x42c0e0415b8c72 0x1140258bcd0cba) (w 0x1b4c302899c8097 0x19740a2804b12ce 0x165c11f8bcd008a 0x69c15f80de808b))))) (q (q (q (q (w 0x54202404b8b2e 0x944e886a1032e 0x165c0d3804b1796 0x26a431289a2804b) (w 0x188c4ba404b84c2 0x11206fc97b12de 0x16fc0d840458422 0x23cc2e180408217)) (q (w 0x4d445881fd027a 0x1c3c32e883a8363 0x1ec0e781670b6a 0x6540d8895b039f) (w 0x65602280050de2 0x6544b8872f1369 0x6560028045136e 0x22c20d8cb191361))) (q (q (w 0x140ca8135166a 0x4bc4794209808a 0x256c5cb88db1162 0x11400281950412) (w 0x65637881ce808b 0x181413441cf92b6 0x155428e42098da6 0x164074423f8826)) (q (w 0x3a635285fc80b3 0x11ea129c10f04fd 0x104c2aa807f0c86 0x986037804284ab) (w 0x256213cc6431505 0x22ea13fc9650c5a 0x2372157c8b50c42 0x237215fc8d70c42)))) (q (q (q (w 0x101216cc8d10c5a 0x10a455e42ff8022 0x2d605a82fc8667 0x48a17bc2f71241) (w 0xb9469a41238b7e 0x185426c867885fb 0x1a8414e85370592 0xcd636987210e46)) (q (w 0xcde2dd85410a59 0xd4e3948a1b13ad 0x1b6458986a1066d 0x26f41a989ce86b7) (w 0x19e2163c2c712c2 0x2be44e9435394b2 0x14b2163c9bd058e 0x1b721b1c4fd0a72))) (q (q (w 0x2a14289437197da 0x3d46478ba686ff 0x170c1b943818d66 0xe2634c82aa86e7) (w 0x110c23383691331 0x123c24984f2873b 0xea62c68ad9074f 0x1c4c5a2839d073d)) (q (w 0x5bc4c0852f0d32 0x78437983f702da 0x16342ef85e303da 0xea627f83a8873b) (w 0xe7427943b9936e 0x124c1dc80051386 0x178c0f585df091e 0x2bb41d3439d8b1a))))))) (q (q (q (q (q (q (w 0x178c0f585df073a 0x1cbc4e0439d8b1a 0x313c1128496874f 0x14bc23084671302) (w 0xe9c4b943b98886 0xe7402283b90793 0x5bc1cf816d0bbe 0xa8c2f181ed03c2)) (q (w 0x1bcc2c687130e1e 0x7ac247849309e6 0x5b62c685df0bc6 0x1140b683f70791) (w 0x16342f181ed073a 0x6441fb83a682db 0x80400286f30e26 0x178c1ec85df09e2))) (q (q (w 0x5520b7c16d0b1a 0x11a43898359031e 0x5b437983f70a5e 0x6462c685e30bbe) (w 0x5be002816f074e 0x16342f1819114bd 0x8061f4899c8323 0x1c4a1cec12d12b9)) (q (w 0x16c495439f8de6 0xe9e1ce837114ae 0xe9c31082851375 0xc641f482010d72) (w 0x28e40fb8aad073e 0x25cc47a88b31382 0x16342f181bd0de6 0x806357800502da)))) (q (q (q (w 0x804142c0f71185 0x14249816f0322 0x5bc142889482df 0x16342ef849309e2) (w 0x4c225416f800a 0x1c4c1ac81710a5e 0x64600283c882e3 0x5c60b886d51301)) (q (w 0x7fc0fa819107ee 0x123c249816f09e6 0x16342f185df0de6 0x124c0b8416f82da) (w 0xfdc0b6858d0de6 0x5c40fa84f282e3 0x177c2f1848f0926 0x2cec66841718b1a))) (q (q (w 0x1bcc24981711386 0x270a0c8c16f000a 0x124c0c88aed050a 0x26ba0b7c16f000a) (w 0xd640c74191808a 0x1bcc27f8b990af6 0x5c438981910b1a 0x5b42c685e30de6)) (q (w 0x2e0c4d7416d82de 0x5bc27883a9008a 0x5c62c685df02da 0xea40b885030321) (w 0x16342ef816d09e2 0x1b44585416d82de 0x250c002894482df 0x63e2da820282e3))))) (q (q (q (q (w 0x1744cf41f58de6 0x18bc4e042019126 0xbd443e833a850b 0xe3c110800707da) (w 0x14b21cfc37b17ee 0x2744dd43a7886a 0xee650d89ae8753 0x14e460985b90049)) (q (w 0x1a8405a43cb89fa 0x19743878c6f0d3e 0xf2c03d81a7108a 0x7d41cf81950b2e) (w 0x295c18c40b5808a 0xf2e16d819587d2 0x31bc389865f0031 0xee42cb80b50796))) (q (q (w 0x1741b84019808a 0x65403140b58c5a 0x1a2c5f0406385b6 0xc6c0138d27085a) (w 0x212413782bb063e 0x1dbc4dd8a4d1156 0x1adc0a4826d0ee2 0x251455682a90396)) (q (w 0xe541c7831911aa 0x144c483610726 0xcf42ed8bf8804f 0x6561de887d07de) (w 0xfb405d85db069d 0x139404d40bb832a 0x12fc4e082d300ca 0x21141fa84fb09f2)))) (q (q (q (w 0x166c2ed85110a26 0xcc416381f50afa 0x26e002837b112a 0x26c5a886b71289) (w 0x206c3ae8c4b0bb6 0x1bf40a487710eea 0x23d400383b7032a 0x225401380bb077e)) (q (w 0xa5c370861f06f6 0x22cc4958bc31342 0x28dc19882c700c6 0x9e00c80050d9a) (w 0x3840788beb1289 0x18c1cf409b800a 0x26ec2be809c8177 0x1434486bb0a26))) (q (q (w 0x1b720cac81b0d6e 0x1ddc4348195050a 0x251435b892b0ee2 0xdec44a4195800a) (w 0x6540a4805b04df 0x26c01389c30176 0x14031892b1166 0x72c13740278032)) (q (w 0x14459897911aa 0x2112013c0270032 0x7d4013865d00f6 0xe9a00cc019000a) (w 0x26aa013c5b90a82 0x16f42f2405b86be 0x15042dc8c3480c7 0x39c50d801880f7)))))) (q (q (q (q (q (w 0x2114002883a8033 0x2ee3688a868137 0x167c2a281fd1889 0x97c3588d0481cf) (w 0x2eec618820b136e 0xd844da8b8f0c62 0x12b4254805f05f6 0x224c4a1895b02e6)) (q (w 0x644cf883b1252 0x178c2d984d118fa 0x32da0cac1fd0a8a 0x39e2a281fd01ce) (w 0x7d62a281fd196d 0x100c20286d10a59 0x174c1d98015002e 0x16342cd854509d6))) (q (q (w 0x7f42dd85e684df 0x9bc07342858a8a 0x7d614281f50a16 0x59c2dc8cbd01cd) (w 0x7d42a281fd0b2e 0x5c2008ae081cf 0x13bc1d9883b002a 0x6541fe84f284df)) (q (w 0x178c26885b304de 0x7f40fa80e718fa 0xad40fe82d50a8a 0x6562d9816c81cf) (w 0x10141b386d1066d 0x2cc40088015002e 0x39c03d8545032a 0x110465040e783fa)))) (q (q (q (w 0xadc1f741f58ce6 0x251214bc1f704df 0x16ec05d42a9808a 0x136c2708d0a8177) (w 0x10b430742b58da2 0x1b7211bc6c3046e 0x165459742c78c52 0x182c218860885ab)) (q (w 0xc6e2dd8adc85b7 0x147219bc58b0bc5 0x100c569434f8a72 0x1b1c068435f880a) (w 0xfcc48583ee81a3 0x4d4423437b8e46 0x1234248835f108a 0x21bc42c80d1092e))) (q (q (w 0x21043968bd30e52 0x12441af8845008a 0x23ba1c9c48d092e 0x21641c985c3025e) (w 0x1234248835f108a 0x1ca44378b35092e 0xd7c42280451082 0xe4e24b848d0922)) (q (w 0x2db21cfc63f0555 0x79c05542938526 0x1acc4ef40ab8b82 0x1144ef43a7800a) (w 0xede0228c948767 0x12b4113802d08e9 0xee615585f7053e 0xe4a1e5c10f0a41))))) (q (q (q (q (w 0x5c1e6cc210022 0xe021ebc4ed0762 0xbac15b438186f2 0x2224185821285d7) (w 0x136426e852e87b7 0xf7e0308c1887bb 0xf8e36a844113cd 0x4121f2c06106e1)) (q (w 0x18cc69541058a02 0xfd62d9898087cf 0x2a3a1e5c4150795 0x105c103847b09da) (w 0xfde1c7893c840f 0x15403084a50325 0x5240c6851101a6 0x1ddc3a0882100b2))) (q (q (w 0x10d4008405581da 0x1064662405986ce 0x63616780b081a7 0x64e4a8898f0551) (w 0x25440c98af902e1 0x64e006811a82e3 0x253a167c43d0bcd 0x170c068436795f2)) (q (w 0x4d4097893911ce 0x6141b38945129e 0x12ac2d44185929e 0xc04175834a86cf) (w 0xd601a852285d7 0x25320c6c4e10319 0x9e2180c9410c5a 0x27bc4f44279843a)))) (q (q (q (w 0xe7a1a5c4d3099e 0x154c53e84130d4a 0x9de3688276873f 0x230a147c6d1051d) (w 0x1dc62643f98b76 0x266150809887f7 0xa8628081031a21 0x30920c9c0130325)) (q (w 0xb3454343ff8dee 0x102637887210756 0x41e2f78639020d 0xce01984b50841) (w 0x2352018c0310979 0x10364a288b301d6 0x23e20d808f0979 0x105636b843f10b5))) (q (q (w 0x92455282cd0689 0xd5c5ee44258dae 0x2d2a1abc0d91696 0x1b5c1ab86ab06ba) (w 0x2ad21abc3050bde 0x84c11085f90546 0xd761ab85ef0492 0x3641a287190d55)) (q (w 0x17bc1ae8619060a 0xa8c19640d98dae 0x84a151c2210bf2 0x186406c82a314b2) (w 0x17bc36b835706ba 0xe1c10940d9860a 0x1074151832d0cca 0xda42fd85f9024a)))))))) (q (q (q (q (q (q (w 0x2a941258403044a 0x17bc36b86190c2e 0x7a1abc0d9060a 0x19d43028057063a) (w 0x17bc67c891b0de2 0x108200fc357060a 0x17e41128039082a 0x142424786650556)) (q (w 0x17bc36b8aa90d56 0x7e00f80d9060a 0xdc09284150801 0x17bc11082a30bf6) (w 0x7c02bc0d9060a 0x100200fc305084a 0x8941abc5fb15aa 0x186430b824b0806))) (q (q (w 0x1b5c00f80d90bde 0x10561c9884286bb 0x17ea1abc357044a 0x1aac11082a30a36) (w 0x92c1a287190c0a 0x36418285ef06ae 0x7e1ae86d7003e 0xa8e2f780d906ad)) (q (w 0xd5e36b844510b5 0xcb42fc83870cc9 0x100401b8039083a 0x8941af40378bde) (w 0x15c10980370bf6 0xc1436b861b0492 0x7c1ab82a301b2 0x1c2c33240378bde)))) (q (q (q (w 0xcb400885030d56 0x17ec2fc8125083a 0x1b5c02b8403044a 0xd5c15180d9060a) (w 0xdc220843b0bde 0x1ca44d64011803e 0xde3948936803f 0x270a01cc72d12f9)) (q (w 0x168438a4057876e 0x1c1598a8a81b3 0x33b45d8897a8493 0xd5e1e489c28547) (w 0x340c1aec6750755 0x1cbc08580bb06ca 0x33c204435f8de2 0x18041af810b0b76))) (q (q (w 0x340c378835c819f 0x99e08580bb04ce 0x9b2067c357019e 0x1140678bf70442) (w 0x33e00886350dae 0x1b5c5a582c50491 0xd7e1518c9486bb 0xd740088635019e)) (q (w 0x22c400288b28023 0x12c419282b8819f 0x1bc438d84090e22 0xc9406c42b98cba) (w 0x18742228509030e 0xd1430281070572 0x442f786d71236 0x36632e86f10496))))) (q (q (q (q (w 0xc942fe84b10755 0xf4430281070e22 0x197437880110bde 0x17e430887e8820f) (w 0x56a0c3c65d0bde 0x61c51183250536 0x442f786d7020e 0xa1c2fe41078cba)) (q (w 0x41c6758a23064a 0x442f780d90616 0x36600a865d0de2 0x41e19d83c106bd) (w 0x56e4e087291389 0x27040c3c4f70701 0xa1e4da89dd11ba 0x92e1258b19020d))) (q (q (w 0xbe017805b1269 0x16e20a80d90495 0x3664db80051385 0x92e4da8477177d) (w 0x148428e85930325 0x3ac67e429b89fe 0x1a7c37c83988573 0xc6e368831a86bb)) (q (w 0x21ba1b2c59f0811 0xe9a1c3c58b0b2a 0x741be43998d5e 0x59e2cb8166803b) (w 0x8ca0b6c5b502d9 0xe2c10a423384fa 0x52e0f5814a842b 0x63a13ec54d1439)))) (q (q (q (w 0x137c15a418f8dee 0xdf62e4834a856b 0xb1a124c3bd0491 0x18ac19942c78d76) (w 0x25e0ee80968667 0xdc20eec62b07bd 0x1e410343718d5e 0x30c16080b0840f)) (q (w 0xeec15742c18192 0x2dda1d3cb6f0716 0x156c0ab43ab848a 0x18bc4ee43bb83fa) (w 0x1f5404443bd926e 0x35c1ba838105f6 0x10541de815301f6 0x13dc1dd807700da))) (q (q (w 0x194c1cd81fd0ab6 0x1a203bc001000a 0xaaa034c61f0026 0x119423485f716c2) (w 0x156c30f800502ae 0x35e000801d0bde 0x7400885ef00d1 0x2ca45af40698002)) (q (w 0x17bc06b8069082a 0x156c000861f003a 0x1a403f804280d3 0x156c0fe8077187a) (w 0x1de130841480d3 0x33ec1d3824102ed 0xc9c1d7821304ca 0xc2410d8b6f042a)))))) (q (q (q (q (q (w 0x1a4000861f00ee 0x1dc03c804280ef 0x142c010811e8087 0x253203bc04300d2) (w 0x1ca438389650316 0x3ee09a896881af 0x293440d851301ae 0x13dc36d8399000a)) (q (w 0x85600280fa82ef 0x854120c72907a5 0x35c0bb88be842b 0x206c2898a4d000a) (w 0x1a436d839909ee 0x3c44a840d78086 0x8a406b4177917e 0x35e0218069000a))) (q (q (w 0x2732114c02108ed 0x92c15f8621174e 0x428583d50042 0x13dc36d8399000a) (w 0x10c06b881b0012 0x1dc002821900d2 0x2e4365826a8013 0xabc0be82ed042e)) (q (w 0x430f82290756 0x243b8804300d2 0x2410a81e88013 0x222004c069000a) (w 0x24034836b026a 0xa642fb40438002 0xa40f685c30082 0x742f7861f025e)))) (q (q (q (w 0x63c61084110782 0xef430f8729086e 0x7402185ef000a 0x1a4000800906d6) (w 0x2636d800506be 0x157a00ec3590371 0x3402d402983fa 0x122c2f781890026)) (q (w 0x18b44d64043891e 0x142c16c82870702 0x26b431689dc80d3 0x1cac11d897a80ef) (w 0x17bc2fb866106ba 0x1ac30f80770d9e 0x1400486db005e 0x7bc4b740898002))) (q (q (w 0x18b409a88af0e56 0xc0417d80690112 0x1403b84f707d6 0xbc035804304fe) (w 0x24293861f0db6 0x1ca44d440698002 0x179401485de8113 0x1a425884a906be)) (q (w 0x2436d80050a16 0x1ca45b940298a4e 0x1ac021800500ee 0x187c00486db005e) (w 0xa42e185270002 0x23c431688fc8053 0x1b6c12281068087 0x1c8c37b818280d3))))) (q (q (w 0xd7c39483c71616 0x9fc09e80430b86 0x1b3c36d802f00d2 0x14004807700d6) (w 0x2dca014c0290002 0x86c0504043878e 0xc7a034c5ef07d6 0xcf2050c2fb0d6a)) (q (w 0xde44fb40b9800e 0x40c28f40d78d6a 0x41e02289368207 0x2aa20bec5b7066d) (w 0x2be44e241838cea 0x62659a88bf026a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,9150287705672744869909),(2,16979255381),(3,106115691372716),(4,110509039476821),(5,105015642783903),(8,15503646901),(10,119860593524871),(11,119860593524883),(12,16980123831),(13,9335047913926496157736),(14,67102393602643073474748558),(15,1135017065381240904),(16,12953395357),(17,1040437628942671996),(18,76472601843936063990956184),(19,1108003719927685321),(20,8120885333),(23,136352864993385),(24,584376010969011970168549965992),(25,116561655931021),(26,8117526774614708232325),(27,1134999473195196456),(28,1116998269093740657),(30,869294794445873177),(31,824242300531507252),(32,122057334718623),(33,869299743657689175),(34,2072663),(37,126457259827241),(40,761165517469425716),(42,8701440949864110887964668818858009),(43,136353804714104),(44,981902929958609095),(45,8523377660034559393924),(49,990910129481449631),(50,262470492295739760873408970758),(51,4442283510989952532075843041722500),(52,70126220888283630259216516),(53,126457259958377),(59,1135017065582633065),(61,118211393167520),(67,981897982156013608),(68,109959552376904),(71,71334740884036637108084869),(75,8191178622027521302673),(76,918838238302544004),(77,9335034403677772824780),(78,139103724863681),(79,1135026966690889852),(80,11363757332347545362452),(81,990909029902983321),(84,837764099362381959),(85,932332544510337159),(86,932349588215693471),(87,684608721716158485),(90,2454463750954141532807764686045201),(91,9335169481973604876312),(92,9076667379610442629286),(93,16980492503),(94,1135034113382228164),(95,103366375415977),(101,1116979577060253721),(102,1035949972368130207),(103,1139528367697231896),(104,136904097407159),(105,118761551667348),(106,1491011),(107,11363757328498918924313),(108,1139547059529613432),(109,15973466271),(110,15235268791),(111,1035937878343753792),(113,76170886807767536089759877),(114,1117011467796996216),(115,139102650900633),(116,129756533653668),(119,126455716831369),(121,135255903985886),(123,127008291610825),(124,725166955476254736),(125,1135007169977704473),(128,126456051982423),(129,990910679572783251),(130,972894630655205523),(131,92367298945064),(133,16980435151),(142,954848893111279751),(143,954862087519273109),(145,14966947952),(146,8560307180278673342613),(148,11363577191111229612061),(155,118761148981408),(156,32702415023542671729326757736682542253991788879876),(157,1693419987324559413),(159,1116992771199787033),(160,824256594182668313),(162,136354408792184),(163,810734800184180761),(165,113812205461649),(166,999920077448151185),(167,15790705695160042651680),(173,138552827387990),(174,9224480048821309071494),(175,1117012568382251128),(176,121509860581523),(179,139103053660244),(180,9224371956933029240979),(182,16980336856),(183,137453383458975),(184,136901278269492),(185,1139529466739392672),(186,117110941622420),(187,9297969744653746610197),(188,120960977617050),(190,986407079945437343),(191,127558852468911),(192,126458736918671),(193,138004750196908),(194,106114952658996),(195,4612077878327770497053),(196,138555176222775),(197,11363739317949035880468),(198,131402243891334),(199,14698422455),(200,139102583947348),(201,810733705035423879),(202,139102919524567),(203,139104999809181),(204,139103052660764),(205,139104731250847),(208,106115691421877),(209,13872496543860580065321),(210,106115020169376),(211,119861063303365),(212,1121518366965891225),(213,139102516748436),(214,106113676853276),(215,11437445230550093045801),(216,136903425572948),(217,1116979577060253751),(218,108202919607636518030991401),(224,1116976278525370423),(228,12101573059248096878609),(231,1139527266909978678),(233,1116992771199787039),(234,100066162040857),(235,12953575596),(236,75566940559948561356423327),(237,127008022716569),(238,89464311009554755215458329),(241,972894631594926228),(244,138548666638360),(249,869283249304879120),(250,1044962122311327951),(256,7822320286348798533641),(257,137453853221047),(258,9335052405979573805214),(259,9298203967023910035589),(260,139102113947820),(264,16980582613),(265,12483674284),(277,1499295),(281,7121222419309793493125),(282,13893116079),(283,108202919607636518232317959),(284,139104932520117),(287,990909030104375449),(288,819723859779051545),(291,12819202207),(292,106115691372725),(293,6896643251101077745887608832917586),(294,702645112270397461),(297,959350843269759088),(298,959381083329470617),(299,139104731177119),(300,106115691282591),(301,1139531664957341856),(307,1139547060670488696),(308,139104731390142),(310,127006546518188),(311,869299193365397661),(312,136901411913752),(313,16979968157),(314,136902083084312),(315,139102651015361),(316,1017930627264356485),(318,117112082899145),(320,7084198282787278888969),(321,1107986125795090580),(322,118211460210841),(324,88520954216476),(325,16980123839),(326,106114684543133),(327,1139548159578136769),(328,111229993457179255739383856),(329,124257968726189),(331,106115624190109),(333,66196658576715274691739783),(334,138001461469350),(336,990909029500035219),(337,16913006713),(338,1117019159479001161),(340,139102583685172),(341,1135034664614461636),(342,9335092954871377789040),(344,9150485859658302169097),(345,106115557138606),(346,118211393077391),(347,106115557081245),(348,10330415388002196004872),(349,419247152002633912475140212972383449022470),(350,86871619854391),(352,515045321926098099812703469702),(354,135252212621487),(355,1693419988130258985),(357,999917878961578119),(359,999917878425141408),(360,88521222651934),(362,972894631259349152),(363,16980123805),(365,59489565169092874325779411905010057288),(366,16711024712),(367,18135842811238431282331656),(368,76473118397796776538341508),(372,131407076245671),(373,869295344135151761),(379,756693252379574302),(382,89464680084040120937947153),(383,8043730788922128744582),(385,106115489849489),(391,12618036868861838114889),(392,36574359943351278275829780),(394,9150648020036314529956),(395,106114684649631),(396,139101174472878),(397,1761493),(398,139100905971886),(400,990909029970092185),(401,9150274193224595308596),(402,851279296895164548),(409,99135717629532080812924953),(410,122060220645559),(413,12752183462),(417,135252682399925),(419,869299193835159697),(420,12282380460),(421,999917878962168015),(422,106115489857681),(423,990910129817403588),(424,106115355779217),(425,9076874571033704063154),(426,869299743590973588),(427,136353804714070),(429,968384434092384439),(431,16913465536),(433,1108007568553976006),(434,139104731512989),(435,9298154428528259113116),(436,1044959371854258309),(438,139101174464672),(440,299617156656046248980019052552),(441,12953313437),(443,864757655955644480),(445,1130525565214245024),(446,118761685917903),(447,841892318282227916377462054932),(448,4612068869479248314397),(450,106115154288793),(451,1117014217918627960),(452,1135042911354323140),(457,80273342496881),(462,963870381587030041),(463,9298280526568509481108),(464,1139538264241840329),(468,9335043410875751645270),(470,93696104744499372399837215),(472,119860794826887),(473,136347764326487),(474,106114684666013),(475,136352327729239),(476,5111741692610174654446930568216741),(477,110513871855752),(485,7969952822025367265413),(486,981897982155833478),(489,100063075033113),(491,119860794867913),(493,1107991623487570092),(494,131406136795343),(496,105563317805080),(497,1040450275608510671),(498,2454463750953809491419386186244116),(499,89464975092337560468619289),(506,135254628827351),(507,1067465274826399925),(508,139103657713870),(509,950370032562618505),(510,1139529467276435661),(511,1108011967070298318),(514,116008275722372),(516,139104731513052),(518,7896017197252722999317),(519,8117540287063462060180),(522,9798992004),(531,108203214796074095909396553),(542,14027448510),(550,1035945575865442438),(556,1040449724912705683),(565,981899631557943408),(571,810733705034899477),(576,14899724399),(577,139102986289309),(579,92367097438248),(584,113809252466820),(616,120960776265888),(648,1531274456545656852),(651,106114684543129),(663,122060287959238),(665,1108004270019068111),(666,14430101705),(670,977398225181523992),(677,16913375373),(762,120960709206217),(770,12819292332),(828,131407076245678),(834,1693419988264484949),(907,968384432145957017),(913,15973728446),(927,1823994134176776196),(931,689132664120836148),(932,3547445),(939,732948758678933967724783665156),(956,3547417),(959,117111478493331),(979,3481897),(980,257515709381291302889053274120),(981,3547433),(990,14499618272979467206722),(994,2531609),(998,3383607),(999,3547447),(1001,137455665397950),(1002,12953510066),(1022,1135013221117165622),(1025,3481929),(1026,3514697),(1034,990910679237533849),(1037,3416405),(1040,3514709),(1058,981902380337037398),(1060,3383655),(1063,120960239009951),(1067,3481969),(1071,69521204589670400959856808),(1079,1117012568181407864),(1080,16980222140),(1082,36574359943351278141587476),(1087,118761215746193),(1104,120960709157065),(1137,127006546518191),(1156,74960817064825511073480744),(1162,7261870196599025378302320429162534),(1170,1130525565012910257),(1183,118210453307551),(1228,1116972980930379896),(1265,11363577188362450542617),(1266,869294245831483545),(1268,972895731106570438),(1269,3383639),(1270,131401304367238),(1271,15973728467),(1272,16980476124),(1274,122060287959250),(1276,1134995625105424414),(1278,119305065267224),(1279,16980345020),(1280,990909030104211609),(1281,1116981226327506974),(1282,139102986444981),(1284,120960776151199),(1286,626464158694615534887632552008),(1287,76171551115762211568451614),(1297,16980476092),(1299,14430052487),(1301,135802303979668),(1307,16711876791),(1311,12752183474),(1313,12953313422),(1318,3416373),(1325,16712007896),(1327,963858841211682880),(1329,9150454357554480742416),(1335,2040024),(1336,16980287676),(1337,118761215746201),(1338,120411020066971),(1339,139104999612573),(1341,972877036053012627),(1342,972894631594893460),(1344,127558517137613),(1345,1044959372659728548),(1347,139104731644126),(1348,959372833770766469),(1361,127558517030949),(1364,16845750444),(1369,299617157098853683939135242248),(1371,15975348768584749072392),(1373,117659958976631),(1379,1044959372122628260),(1383,8191210140627843129491),(1385,14430126278),(1387,990910679572709509),(1388,120960574963913),(1391,113260906021007),(1392,139102651064516),(1393,113260906135695),(1394,1337586683192967176),(1396,89464679944432381115809817),(1398,2040009),(1400,102763306875727298473205780),(1401,12544348967910376710169),(1404,2040023),(1406,99136086640974748803276808),(1407,12544348966810663755796),(1408,120960172236960),(1411,106115624181920),(1412,9076667379609771442320),(1413,137455463833759),(1414,136902083264576),(1417,137453383458999),(1418,106115624206495),(1420,2040039),(1425,16712122569),(1427,16712122521),(1432,1139529466739499168),(1434,2039961),(1435,136904633532440),(1436,9076870067985173766183),(1438,118757994471557),(1441,106115154436256),(1443,1022438075987951764),(1444,106115154460838),(1446,12953510069),(1449,1139516820744831124),(1450,6896633338210592205112012689809490),(1451,972888031169290375),(1459,1126035159524974767),(1464,106115154444448),(1465,100066162245719),(1467,12953510054),(1473,14497276114),(1478,1134986279256465449),(1483,16711606425),(1484,1139529467276443796),(1486,16980082797),(1490,106115490046112),(1491,12544348966810663952413),(1492,1135011022027219100),(1493,106115690315806),(1497,109959283810345),(1499,1135007172259709015),(1500,138004548583588),(1504,136901949841589),(1506,9150589481488167305336),(1507,139102650900639),(1509,1139529467276443844),(1510,16980476117),(1511,65289669037080275546341511),(1514,869298093987979421),(1517,14497276051),(1522,13208400238713586335751),(1524,869298644079050780),(1527,11364000557514084491284),(1530,990910679237533853),(1534,2039977),(1537,99135754491495030974652441),(1538,10330505466592283009044),(1540,118210252169397),(1541,8117535783463230546077),(1547,66524815999006),(1549,138000857333908),(1550,1108007568553951303),(1551,108202698242201285109932073),(1552,119860593524848),(1553,8560262142083443769477),(1554,1126035162209697998),(1555,118211661054084),(1556,963857187447693337),(1557,12544348966810663755801),(1560,16711868569),(1562,999917878425231520),(1565,1035950524204638342),(1572,139104999669933),(1582,139102516682909),(1587,139104060407987),(1589,120960574890132),(1590,2040021),(1592,136900472651816),(1594,14430027929),(1595,100617462063261),(1596,1135023667215736916),(1597,954848886466486293),(1600,999920078052401305),(1603,1135043453593198657),(1605,1135043458425094257),(1611,1040453574210543748),(1613,8117540287063193264261),(1615,591805464962424588981524570308),(1618,139102986444957),(1620,15973605566),(1622,14429986975),(1624,16980344893),(1626,11363577191111095369757),(1631,1139545960554815687),(1633,999920077515530397),(1640,1126036811477139662),(1646,1693419988264484917),(1650,120411020517574),(1655,16040902799),(1657,16711852215),(1663,66498890031625530464845957),(1664,118211795820692),(1665,16980304062),(1672,990909030104375444),(1676,9076838537839242788999),(1678,10330316306611035054088),(1679,1035941177416278159),(1684,16778715295),(1687,99135754491495030840434713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613616 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24040c4822b12d1 0x22fc2a189c5025e 0x6244b48a37166a 0x13fc2c58ad88313) (w 0x62401489de8373 0x13fc2c58a0083df 0x154408880d2842b 0x8a60c4835e8433)) (q (w 0x8a40fe8355059d 0x27c2a881110b7e 0x19204fc2150432 0x144428984f909f6) (w 0x8562a48b5680cb 0x320414289e506cd 0x1aa41af85bb0a8a 0x1b442a283f51706))) (q (q (w 0x26e40f789c50db6 0x30c44ef4219813e 0x26e40f789c50432 0x61449d409f813e) (w 0x14920c2c72d0e52 0x6144a642198836 0x17fa0b8c171030b 0x18cc6014229895a)) (q (w 0xaa40c289508477 0x996397893a84c3 0x16ec2e181471289 0x841758b08828f) (w 0x1a3c60e860c8043 0x108c569427f89ea 0xa662548524850f 0xa3a154c49307fd)))) (q (q (q (w 0x1bc4130828f8b76 0x2534132818512a2 0x308a0b8c171129e 0x136c68f41858c6e) (w 0x21141fe815a84c3 0x56a132c5e90146 0x5e2132c2650b2e 0xabe2c584ff14ea)) (q (w 0x4de0b681370135 0x5b442242bf9662 0x15342f484d1095a 0x1ef216cc597179a) (w 0xb6c34087fb093a 0x1c8c1f8866705a6 0x30a216dc989137a 0x2e7416d42eb878e))) (q (q (w 0x144c34784f905d6 0x206c42488570a22 0x1b74431886110ce 0x26ec46a862101da) (w 0x42c2be859f0632 0x12fc58085bf046a 0x26bc357844f1576 0x42e00c895d05b2)) (q (w 0x16343108cb110e9 0x5c417d80f10752 0x42c422858d140a 0x270409b855b1166) (w 0x26bc00c8abb12ba 0x170c614410b85b2 0x13b450685e51166 0x113c085848b0b36))))) (q (q (q (q (w 0x51a085c01912ba 0x178c502836113c6 0x1d2404d859b02e6 0x1a142af886b02da) (w 0x6455d86db0a16 0x5c41b083108137 0x317450289ff081a 0x257404d89af02ce)) (q (w 0x26e45980191576 0x157c2f3828b0879 0x16fc11a831914e2 0xdb204dc6db0136) (w 0x166c42282350632 0x3d40c541378b1a 0x32944ff88d506c2 0x1d2409b8a0502e2))) (q (q (w 0x2aec4ae868510d6 0x42c4d0862d0032 0x1ca44e286db06ae 0x5b413240f59382) (w 0x26c07a89af0aa2 0x271408589a10c5a 0x270436d83570e52 0x3d62e188f48137)) (q (w 0x23d2085c2b302e1 0x644598137873a 0xf6404d8a5f03da 0x21120a3c15b0137) (w 0xd5a0adc58d0b36 0x5c20b9c6db028e 0x16fc422418b871e 0x6244ef42658b6a)))) (q (q (q (w 0xb6e1248c088567 0x2402175c1351389 0xc6c1754301825a 0xbae04f88bf0ffa) (w 0xc261c582f107e1 0x1b3c188c6f70e41 0xcf62e48bc4866f 0x862008c01102e1)) (q (w 0x7bc4dc42198b2a 0x30d46104357938a 0x16cc23543598246 0x1ee03d85e30bd2) (w 0xae21aec5c50551 0x23f21b3c0d70f8a 0xdb60f6836b825a 0xdd6096893f11f9))) (q (q (w 0xdb61b681351382 0x2702147c6f1051d 0xd74610438f826a 0x10d414286d109da) (w 0x162c64043998876 0xb5409183590737 0xe644e08009136a 0x2702091c55b03fa)) (q (w 0x6e44da800919ca 0xd621ccc8bb0ab6 0x244e0828509da 0x48c1cc855b03fa) (w 0xb541ac40099176 0xe6400489b506b3 0x22ec0fe855b0246 0x26a416e89db06da)))))) (q (q (q (q (q (w 0x48e2ca840e8013 0xdb647e812d1175 0x217a157c2af06b1 0x105418684590a0a) (w 0x152410a8717167a 0x2d5c1298152842b 0x7b415741538aaa 0x26d42a6812f11fa)) (q (w 0x11c23942538052 0x94c4ed404f809e 0x6e413e8c2084a7 0x9e36c84fd004e) (w 0x15040fb859d00f5 0x92c34980d680f7 0xb6c0b8807b11ba 0x21ac43187491036))) (q (q (w 0x277435689c9058e 0x61203dc1430032 0x1504276807b0876 0xfd402c835a80f7) (w 0x9c36c854100f6 0x15045ed402793b6 0x1ec513841480f7 0x259412989c1004e)) (q (w 0x10541868a3e804f 0x24cc1e0833b0486 0x1504321820680f7 0x37413c41858032) (w 0x270401483c1136a 0x9c499807b030a 0x26d2013c96513b6 0x8544e0802902a6)))) (q (q (q (w 0x9c45d407b83fa 0x26a4004896500f6 0x16a2004c2dd13b6 0x10d42dc88a106c6) (w 0x26ea013c48b0926 0xcea03dc6bd0d76 0x153409140dd808e 0x54e17583568247)) (q (w 0x124204dc0450135 0x2e5c45841858056 0x8562da8336840f 0x40e64d81030725) (w 0x32a2010c1f70041 0x1cb40c4424b8ce6 0xd340d0834684a7 0x9e609a8c288343))) (q (q (w 0x13b427483b105fd 0xb6e00a83cc855f 0x5862ce81610b1e 0x2a1a16dc01705b5) (w 0x24ca16ec6730b92 0xbfa175c9210e5a 0x15c416d4015802a 0xbfe37888710e26)) (q (w 0x27c4204865d04c9 0x7cc07c88c0869b 0x6f40a4812d00ba 0x16d416d40f987b2) (w 0x179c0f885a883e7 0xd66249848b0bbe 0xd8e0028af103dd 0x2d0c1c9cb0707b5))))) (q (q (q (q (w 0x247c3668399877e 0x1b44154439d826a 0xe361c68170874f 0x7b459a839d1145) (w 0x57467f439d98e2 0x1b1c2da82a88753 0x4bc49542a99632 0x1b8c2ae85431146)) (q (w 0xe76363839d11ca 0x1921d5c0451255 0x27a21d7c68f084e 0xef636885c9197e) (w 0x102428e85c5034d 0x1b4427e83bd0036 0x2b3a00dc0451256 0xefe0ef83c70b9a))) (q (q (w 0xda1d5cbc70755 0x4f449543c98032 0x4b445143cd8b76 0x23941d5803687ab) (w 0x24d468180368757 0x1ca408343df873a 0x24d41ef81079256 0x165c01b43df873a)) (q (w 0xf1c47283cd0bca 0x24d41ef83c1123e 0xa141ea43cd873a 0xf3449480291256) (w 0xf1c1e088e5123e 0xf361ce893507be 0xdf4043858d006d 0x24ac1e685d90956)))) (q (q (q (w 0x21e1ce89350052 0x24d409683c9123d 0x228c1d583c9873a 0x16ec04385e30a8a) (w 0xe7449a80291256 0x24d429c8106810f 0x41e0438929073a 0x24a4083801b006d)) (q (w 0x6e1ce8935010e 0x228c1ec83c905ed 0x6e499801b03fa 0x24da01bc11702e1) (w 0xe74495804505d6 0x121c49a408795f2 0x6c4904087810e 0x4240b8401b810e))) (q (q (w 0x41e5e08170810f 0x4262a8810f0431 0x5c208bc37d0509 0x87c0b84219872e) (w 0xbae1938170843f 0x5c217bc32b02e1 0xe2c0b843278652 0x44608881708653)) (q (w 0x5c2195c32d02e1 0xc4c08d432d865e 0x48618981208237 0x5c2089c11302e1) (w 0x4340b840fd81fa 0x46608c8170821b 0xe8a182c30502e1 0xc1c0b8432f8626))))))) (q (q (q (q (q (q (w 0x86e10d8170860f 0x5c2110c22102e1 0xc4c1134225844a 0xa0e1418170844f) (w 0x5c21becb4d02e1 0x2d540b8431d863a 0xb1616281708717 0x2ea21a3c34702e1)) (q (w 0x2d4c0b843978626 0xd0e1a18170873b 0x5c21d1cc0b02e1 0x2fa40b843ab940a) (w 0xd561aa81708793 0x5c21e6ca7702e1 0x29ec0b843d598ee 0x47e189811e87bf))) (q (q (w 0x11da102c20502e1 0x8c0b843eb8626 0x2fe05f81708047 0x5c20d2c1a502e1) (w 0x95c0b843ff9456 0xb8618982e084af 0x921b4c36902e1 0x8e40b840258626)) (q (w 0xee618983b88473 0xc921fbc3f702e1 0x4140b843258626 0x9261248170820b) (w 0x5c20bbc31302ed 0xc4c018406980d2 0xa6e189829a8063 0x5c20c9c3130325)))) (q (q (q (w 0x306c0b8409f813e 0x54e0a981708627 0x5c2184c30902e1 0x5cc4e141718342) (w 0x6c60d889b68343 0x9ba200c54507e9 0x2ce422e426f9686 0x17415c440384ba)) (q (w 0x164c2d182da80bb 0x9a417f8720881b 0xbfe36386f10516 0xa2c1a6826902b5) (w 0x16fc1e082ce8517 0x103e57688bc859f 0x2ec2a083dd07f1 0x6ac06c82670837))) (q (q (w 0x4fa0d5caed13be 0x1c841af82678782 0x1a6c68089c3081e 0x153453e81450d42) (w 0x48c0d586fd073e 0xe7e27483d68357 0x179c1cf80f7074d 0x152c07440f78b76)) (q (w 0x89408c803b0a42 0x26aa01dc1051332 0x43c56b40e9980a 0x162c29a8016820b) (w 0x61200bc5f50b2a 0x104c53e84730596 0x244bd410f89fa 0x1642dc810e8013))))) (q (q (q (q (w 0x162c2a082db073e 0x5e00b85f50b2a 0x212419c8691183d 0x21ac43087cf00b3) (w 0x1bdc2e2871c821f 0x140f741198da2 0x14cc1fa81a6830b 0x7be27e853915c2)) (q (w 0x89658c837712f9 0xd6219cc69d05ed 0x1b0c087435989d2 0x12040da410f8462) (w 0x21840878849074a 0xf044718392821f 0x7f418789cb0dae 0x13dc5d3881913d6))) (q (q (w 0xc3e0c2838511be 0x16ac1e0837b0405 0xc3e1be81fd061e 0x259c187812f1179) (w 0xc343ea430f8052 0xe165a183da86ef 0xe145d2829516e1 0xdfa1c2c1fd0db2)) (q (w 0xdfe35b8a4d1036 0xc3c4b383851385 0x124c2d484d0861f 0x12ac64043858916) (w 0xfb21c9c5bb050a 0xe9e0eb821316ce 0xe94363819b11e9 0x1f0c3e681af075a)))) (q (q (q (w 0x8c436182fb196a 0x270a0cdcb191376 0xf5e0b983ad966a 0x5721edc0451385) (w 0x11cc23d86370872 0x13f43bf83fb0826 0x5762aa869b0d42 0xfec2aa811102a9)) (q (w 0x14640aa43f58efe 0xf641af41558aaa 0x1dfc1fd81548843 0x155440a835e82ab) (w 0xfd40aa80310cba 0x11ec31f815d002a 0x1a942aa841304aa 0xabc3bf83fb09fe))) (q (q (w 0xeb20aac77f09fe 0x2f3c16d415d808a 0x104c0dc85950762 0x1dfc20a806d047e) (w 0x5562aa81550796 0x5209bc1d5026d 0x134200ac50109fe 0xe320eac5990a9a)) (q (w 0x26640ce806f064a 0x2a0c2fb802d0976 0x34445a3846f002a 0x103415084130a4a) (w 0xee4541423f83aa 0x17a212ac4130742 0x12412a846d08de 0xa8408a899900de)))))) (q (q (q (q (q (w 0x8fc01b81d5081a 0x11bc17082aa8093 0x104c02482db0536 0x2664037803702aa) (w 0x1034150823f022a 0x1a9456c404983aa 0x1260ea840d0092 0x321a037c53b00ad)) (q (w 0x1a94037851d0b4a 0x1be4be89db0826 0x4fa08ac5a506bd 0x1a6c35480470682) (w 0x17d428e81031386 0x22f44ed8413022a 0x1694155410382aa 0x94448482a10b46))) (q (q (w 0x17dc016829f044e 0x1bc081846f1506 0x340402b406f8826 0x12201bc06f006e) (w 0xcea01bc03703ee 0x259c1db80498492 0x46c20a8047026a 0xdc0aa88bd0056)) (q (w 0x5540d580171386 0xe2461d80f2806f 0x190c64f84710556 0x6e41cf80b30102) (w 0x9f4009800f002e 0xdc2808bcb02aa 0x3e300854d0826 0x7fc009c1450bcd)))) (q (q (q (w 0x3c44c872d12fa 0x9f40dc839f13b6 0xdc2808bcb13be 0x272a007c54d0826) (w 0x9f45e5800f017a 0x104c2a680370a02 0x13c00c803a801f 0x1242a681b9073e)) (q (w 0x270a01bc00f0826 0x259c00b803b826a 0xde0aa88bd006e 0xde01b801700ad) (w 0x64c2108bf512f9 0x122c018865d089a 0x5426b85de8063 0x2b6463586a50062))) (q (q (w 0x11cc00b803702aa 0x153423d86430c6e 0x104c00781b9073e 0xde11682ba8063) (w 0x1cb44be82670e45 0xe1c4ef84d709b2 0x11cc4e180310b2e 0x15340dc8017073e)) (q (w 0x55445e89db0826 0x87c195400f801e 0xe7c2ef40318432 0x126070832a808f) (w 0x15042dd816d008d 0x19425f82da808f 0x13e2be859b0b1a 0x106c2cd867305b5))))) (q (q (q (q (w 0x15040ca80470176 0x14041d48404808f 0x48c13e81930d36 0x5b411a886f07fa) (w 0x31741d5809d0632 0x3642cb8a710a9a 0x1be0a18aed0de2 0x1ba040c005028d)) (q (w 0xafa037c0470136 0x276458855b03fa 0x1144598a5f05b1 0x2761ec8081013a) (w 0x2bb405b40b3881e 0x11c04e80b303fa 0xeb2037c06f089e 0xa2a04ec0050102))) (q (q (w 0x2f602280b38d8e 0x7b419885b9026d 0x9e2079c59709a2 0x177c267852f03da) (w 0x3ce2cb84d101e6 0x3cc2a7853907b5 0x4562e0814c8207 0x3cc29c809b0205)) (q (w 0x14e41a585de81e7 0x3cc02288b30b72 0x55a051c5970146 0x39c04d40f380a6) (w 0x40c13b80ce8207 0x2be445e41038146 0x46e08180a3019e 0x40c08d80e702b9)))) (q (q (q (w 0x28c05e80d88207 0x120c1e180ac817b 0x2f613b80bc815b 0x234a08dc12d0205) (w 0x224c15c8199015a 0x21d41b083030402 0xb5c63d40ad83da 0x33744358779015a)) (q (w 0x46c47989b50c5a 0x1afc05182fb00de 0x202056c0bd0206 0x2f4056810384ee) (w 0x221c05a88fc815b 0x2b4081899e816b 0x28e03780a3017a 0x9629c81950049))) (q (q (w 0x2b663d83eb1161 0x26e04d80a30049 0x26c02282111385 0x270a012c0a3004a) (w 0xa3c00280810166 0x96012828f0322 0x2740b381fd04b5 0x26e051802501ce)) (q (w 0x94073809d0321 0x2e6407f80668167 0x26416d801506a2 0x17a408283fd09e6) (w 0xe5418c80b30aa2 0x2740b3809b0706 0x28c01280e703fa 0x4440c8401580de)))))))) (q (q (q (q (q (q (q (w 0x39c0fe809d073a 0x2f1c4794025802a 0x944588191025a 0x540c58a7080cf) (w 0x2d4478406780ce 0xb6a037c6bf025a 0xeac2cd858d04ee 0x62c17f4099802a)) (q (w 0x142c00a808101b2 0x6a00ac09900ce 0xa44ae4067817e 0x2b940ee408192b6) (w 0x86c00d409980c2 0x5400c895c8137 0x1541d2814e813b 0x235413486b706de))) (q (q (w 0x165c2cf815b135e 0x2704171834d0afa 0xeb4459809d12e6 0x8e4366801b0db6) (w 0x25e13d809680ab 0x30c06280ef0689 0x197404984ef18ce 0xf3c04b85b705b6)) (q (w 0x1b3458c8273014a 0x73446a859f022a 0x74444a81c711ea 0x25cc36d83ad1166) (w 0x15602a81bd013a 0x4da049c6c70699 0x1b6c1d688b300aa 0x26bc46a819b04ae)))) (q (q (q (w 0x1b1c04985970b3e 0x257404e89730036 0x6a02acbfd00aa 0xd54390409384d6) (w 0xb418983390b76 0x4340fe854502b2 0xf7c20a402d87ae 0xc4204bc54503fa)) (q (w 0xb404b409d8da2 0x16ec165402d87ae 0xb40fe854502ae 0x1a8c193402d87ae) (w 0xc1c11083a6812f 0xcb404b83ff064e 0x28e39489b4812f 0x25c0c5809f136e))) (q (q (w 0x74c47f40a5966a 0xb459a80a50052 0xb0c06d40a582ea 0xca40858259062e) (w 0x25e1be8097014a 0x256c01280a3013d 0x25c088802906fa 0x2cd41914025805a)) (q (w 0x2ce07281b2814b 0xdf40128b3512ce 0xb9455b40b5805a 0x226402f88230462) (w 0x15744fe838b12ce 0x5c400d8625016a 0x7f40a1837d034a 0xb427b8185004a))))) (q (q (q (q (w 0x25c01280a5012e 0x2d659a89da814b 0xb2012c025014a 0x7f40ab40a58052) (w 0x50c227806d13fa 0x25c07e810d1332 0x1a401740bd814a 0x2944e580bd0c3e)) (q (w 0x9404b8111021a 0x100c32b8290805f 0x97c10585ef062a 0x13940e4805f080e) (w 0x5c44ed889905ca 0x200c42b81fd0d9e 0xd8c411881f0f56 0x61435980e11356))) (q (q (w 0x21c46f80510036 0xbc00089cb012e 0xeea028c025005a 0x4344cc805100da) (w 0xbc000809701fa 0x1ca404f4001805a 0x9401681b1008a 0x1d1c04b81110002)) (q (w 0x659a80970002 0x6a012c37b0fa5 0x8c43d4402d97fa 0x32426a80b0805f) (w 0x7e413d82f10466 0x190400d405180e2 0x1b62a2811680d3 0x1c646f81cd1179)))) (q (q (q (w 0x152043c1ed109d 0x16ec1324097808a 0x2965798184813f 0xb52058c6d106b9) (w 0x1b3c16e40bd8a9a 0x3162a080f6817f 0x3342064c5450725 0xc1405c40e79632)) (q (w 0x3be36884008173 0x272006c00d00a1 0x1a2413f405183ae 0x3de176801a813b) (w 0x6a07ec2ef0035 0xbcc00d40ff85ce 0x41631c801a8207 0x6a086c6430035))) (q (q (w 0x1d400d407f80fe 0x1ce039801a80eb 0x6a08ac23d0035 0x85c00d4117848a) (w 0x48e10e801a8237 0x6a03cc0790035 0x98c00d41478486 0x536128824e8037)) (q (w 0xbd20a7c251044d 0x944323415984a2 0x216128808482b7 0x53a0aec2490685) (w 0x59e2fd85f7053e 0x2f542e682930081 0x1d5c11889cd0bde 0x21ac39f87ab0f26)))))) (q (q (q (q (q (w 0x1afc4cd86850816 0x49c1e488e100c2 0x101c0968901138a 0x49e4ee862f1a5e) (w 0x14dc36a815b0711 0xe8c20685a30b96 0x108c09389b909fa 0x1b6c697823b080e)) (q (w 0x238422789dd0c5e 0x49e0968901138a 0x5b607681cb06e1 0xc635181130061) (w 0x44e29b84630a61 0x38a0bacb19166d 0x270a071c123082e 0x45c5a4418b825e))) (q (q (w 0x64e27e834e822f 0x268402280891359 0x15342ca84190326 0x66609788fc8113) (w 0x2a043958225010e 0x22ec02285ef13ba 0x189c31689c11392 0x165420c81930112)) (q (w 0x4fa044c61f0aa2 0x16540c989c304da 0x17dc3308551117a 0x153c20c861f0bde) (w 0x17dc32e835f0112 0x153c20c861f0bde 0x153404489ab054a 0xac457e40898a9e)))) (q (q (q (w 0x23fa0cdc9ab1132 0x12bc0c581a5810e 0x10640c98551117a 0x21a0d5c54f0b2a) (w 0x175402041b1895a 0x280c47f81b1097a 0x30920d8c3d9025e 0x17f45dc85d50d32)) (q (w 0x6c4330811b097a 0x6ac25e41b18916 0x6c20d5c4190b2a 0x154445e81ab095e) (w 0x165420c81931386 0x4bc0d241ab8a9e 0x270c0d581a5895a 0x22f42ca84190326))) (q (q (w 0xd1a0d5c54f0aa2 0x69445e41b183fe 0x10640c989c30aa2 0xbf20d2c54f0b2a) (w 0x201c2ff87ab0416 0x276c44c819b02b6 0x22f40d584290112 0x272c2a689ab0aa2)) (q (w 0x165420c81931386 0x17fa044c1a50a9e 0x66e2a7854d02b6 0x1c0cd814f0361) (w 0x13bc04784bd012a 0x4d44b381a50112 0x10640c989c30356 0x153c2a888bd0b2a))))) (q (q (q (q (w 0x165420c819300ae 0xf6402b40078a9e 0x165420c81930113 0x60c390408f8a9e) (w 0xec45e40958e46 0x2a04309829c829f 0x23fc0438b0b01b6 0x259c36b83c1025e)) (q (w 0x10640c989c3029e 0x17bc2a888bd0b2a 0x153c047897d000e 0x24044fc8062800f) (w 0x1d603a8a8880c7 0x23e0ab80dd0829 0x296a06ec019114d 0x51c5bb415780d2))) (q (q (w 0x60e3d1825c828f 0x84a034c0690dc1 0x1814185833b022a 0x2a420a41938692) (w 0x6dc0dd816302ca 0x58e39681848153 0x2e2006c08d0019 0x236194810b022a)) (q (w 0x95c03282050091 0x4a411b809b063a 0x126204857d07b2 0xf84126812b009d) (w 0x21240248c1718ea 0x218c43087491036 0x26a4035868510d6 0x199c35789cf07b2)))) (q (q (q (w 0xd9446e8d03059a 0x2ec16d84d9097e 0x166c15689c90d76 0x16ec36884090b1a) (w 0x14d4397804502e6 0x10242cd858d05b6 0x1140b986d10b76 0x2452024c72f136a)) (q (w 0x212443587cf0462 0x9341f2404f90c2 0x305c63a81c307c2 0x1abc1ec8685009e) (w 0x18a435d872f11ba 0x2e429a89a88173 0xab416d89c909b2 0xd94204859b0b1a))) (q (q (w 0x340c1d286d10b76 0x5cc39780bb0cce 0x1cbc4da8049008a 0x166c2c682da8093) (w 0xf0400a88a68173 0x644af411587c2 0x59635d86bf12ea 0x5cc36885bb0811)) (q (w 0x136463a419b808a 0x1140b980bb07f2 0x1943478be4834b 0x218440d88490a26) (w 0x3b43578cdd10c6 0x197c104895281db 0xc744758a23025a 0x25d446580ed04ae))))))) (q (q (q (q (q (q (w 0x1b4413b897712de 0x12fc03580bb059a 0x340c08a816507f2 0x167c2be804502e6) (w 0x3b60d280490336 0x4564b88015039d 0x2fc05cc0b90811 0x16ec024811501da)) (q (w 0x11c02281730da2 0xfe2024c04502e6 0xf8c0d340bf877a 0x14e427e80be81db) (w 0x3b402281730092 0x13f429c8ae1032a 0x12602281730092 0x4b44fc40bf8546))) (q (q (w 0xbec43a836107e2 0x22fc4b486bb02ee 0xf6402489cd1372 0x3e41f840ed817e) (w 0x21ac1b083790ef2 0x1aec17d813b10ea 0x27244b288bb015e 0x2fc0768729136a)) (q (w 0xac08e8082815f 0xbdc00d838d03fe 0x2bc04d83ed07e6 0x1c6433c80ff0592) (w 0x6e351806b017e 0xa9c1f484b10bc9 0x46c2fe80330952 0x2fc0eb80f70cc2)))) (q (q (q (w 0x12400f80088057 0xb6a00fc0bf07b2 0x28a019c0b10192 0x1240b983570052) (w 0xac00d87228107 0xb6c05f8033003e 0x1b44612869f0162 0x1c8a00dc0830b76)) (q (w 0x6c1e08b4905d2 0x1b4461286a3017e 0x240200dc0830b76 0x22fc4b4812d1486) (w 0x43a015c0bf0092 0x27244b282c7050e 0x33bc01587290d5a 0x5dc04c40a38b76))) (q (q (w 0x27344dc88bf12d2 0x22ec1268098815f 0x1ca44da89c912ca 0x179466181bd015e) (w 0x17e4258820b0442 0x2fc54086610bee 0x75c02480830b76 0x16ec05f80a30e46)) (q (w 0x1a8c1a940998106 0x2641e087230147 0x1a8400d86db02b6 0x16ec3688c250d3e) (w 0x20c01980b105b6 0x6e00f806b017e 0x1942be812d00c5 0x275c05f83d902ee))))) (q (q (q (q (w 0x22fc36e88631036 0x283a031c6af0092 0x42c17586a3025a 0x212411b80630136) (w 0x1aec35786dd10c2 0x27344dc88bf12d2 0x18e36880bf0092 0x3c4050870700c9)) (q (w 0x161c66188dc8133 0xcb407080650afa 0x8dc04c809b0216 0x21843a4881b1092) (w 0x1aec36e886b10c6 0x26d44e489651176 0x18c39486ad139e 0x12fc2dd866709a6))) (q (q (w 0x2fc11a808300da 0x22fc180896880c7 0x1ca41b68964815f 0x18c39183c7015e) (w 0x20c024806d0b76 0x6c035801f017e 0x2be1e0833480c7 0x2fc04185bb00c6)) (q (w 0xac1d282b480c7 0x8c4559867d009e 0x1aec3578061058e 0x27344dc88bf12d2) (w 0x20c024806d13ba 0x2f5447e402b817e 0x30ac08588dd025a 0x10b4169809d0132)))) (q (q (q (w 0x2acc3a4881b1092 0x21ac4318861021e 0xb1c35d823100c2 0x26d44e489651176) (w 0xac39486ad139e 0x1b425f86d10b76 0x2bc05f82350106 0x2fc035801b00c6)) (q (w 0x6e04185bb003e 0xb6c279800d00a1 0xa1406481db192e 0x362dd806d0a8a) (w 0x6f40f681ff00dd 0x3dc109402b817e 0x1c8c1f886f90cea 0xf1c180404f8e42))) (q (q (w 0xd84015804f00a3 0x1b442dd817713c6 0x1afc36e886b0e92 0x26e435788bf00ee) (w 0x124041801b001a 0x7fc0b84063817e 0x18c011830080df 0x6c00688bf12d2)) (q (w 0x8e05f80490106 0x13c031c3c706d5 0x16ec015887506c2 0x3c435f86ad0da2) (w 0x6c00688bb136a 0x259417d80bf0106 0x2b1a04cc0230e52 0xb6c33a82130236)))))) (q (q (q (q (q (w 0x1c8419b87230df2 0x187c031809d8bde 0x22ec36885bb0132 0x2fc041801b001a) (w 0x3b6011872912ca 0x84c08580f707d9 0x1c8439186f90cea 0x3e639480bf00c6)) (q (w 0x3b430f85ef03e9 0x259445d80f90132 0x1b442dd80230e52 0x2fc041801b001a) (w 0x80c35181168047 0x20c2dd80bf0046 0x1240f440238036 0xac49f83008133))) (q (q (w 0x2644dc896902ee 0x20c00d800d0d62 0xdd2076c0bf0092 0x26d44b280f10056) (w 0x26435880ed0e52 0x2fc041801b001a 0x3b60ff83088057 0x139411789f9024d)) (q (w 0x226c574816d025a 0x19d410980ed171a 0xf6439087230df2 0x1244ee8061017e) (w 0x1eac40280510d7e 0x1afc36e886b10d2 0x2fc4dc89690d5e 0x20c36885bb0a4e)))) (q (q (q (w 0x346420a40518092 0x237447e83bf0062 0x3b444b816d025a 0x1a8437c86750426) (w 0x16ec05f87210e46 0x259403186bf0da2 0xac0288729136a 0x3404c80611766)) (q (w 0x7c05f80830036 0x10745dc400d8046 0x3200dc6610446 0x2fc04185bb015e) (w 0x8e0368032801b 0x179c27180f308b9 0xae21481fd0aa2 0x201401585c3176d))) (q (q (w 0x27344b4813b10d2 0x2fc024802302e6 0xac2e18b728063 0x259409d8869100a) (w 0x5cc01887291392 0x3400f80bf0046 0xc6c006402380d6 0x5cc12080fa8057)) (q (w 0x12401180990056 0x5cc12081528047 0x8c00080990636 0x8e0068049017e) (w 0x7f403a8377011d 0xfca018c3c10aa2 0x1744fc889b0206 0xf6402488e1025e))))) (q (q (q (q (w 0xbe40a04033817e 0xcc39488dd01ae 0x337443587790e92 0x2fc01083c107b2) (w 0xc404c837d0da6 0xce03d8173017e 0xb3c047810905b5 0xf042a881fd06ee)) (q (w 0x17ac5514051831e 0x19ec33f860907ce 0x10a4199823b080e 0x1eac02489dd139a) (w 0x2014430884910d6 0x165401a406390d2 0x1a8415585fb02ce 0x2c2c0cc40358d3e))) (q (q (w 0x27241998407006a 0x21a440280630e52 0x56c0b9807b0346 0xcc02880990db6) (w 0x12436980bf0636 0x7c006806b0046 0x7e05f802306fa 0xc7c19080e10531)) (q (w 0xfbc16d83610b2a 0x7f42a8824b042a 0x2fc1e38bb68047 0x4d404c40338092) (w 0x1d240198023006b 0x25a409d82fb10d6 0x3402480bf00ee 0x1ac40158173003e)))) (q (q (q (w 0x15445048b728047 0x85416d8595017e 0x7c00680350496 0x1ca44b2802b02e6) (w 0x8c39480430046 0x8e0158173017e 0xae125821505b5 0x2fc00080fb0131)) (q (w 0x34011831b02e6 0xc6c0b982410092 0x2fc01180010132 0x13bc56f4023801a) (w 0x2404019c0871486 0x80c351812f068a 0x165405f83c10092 0x10e0978900806b))) (q (q (w 0xd602480350b86 0x4bc1a2803311f9 0x2641e082030d46 0x165418d817300a2) (w 0x170c0cc4033817e 0x1b3c01a87290066 0x5cc02880990496 0x7c1e0802b0636)) (q (w 0x3605f800d0046 0x32403680ef05b5 0x8e0468066803f 0xce0be85c105b5) (w 0x179c2f1858b073d 0x16fc0f940358a9a 0x20c01ac0bd006a 0x28a031c00d018a))))))))) (q (q (q (q (q (q (q (w 0xd6c58987230876 0x1ae36885bb0782 0x2404035812d12d1 0x26439486d1004e) (w 0xf6402480090106 0x7b40fb800d089e 0x9e05f806303fa 0x2404c87290085)) (q (w 0x7b422783d90092 0x5cc05f806303fa 0x26013800d002e 0x1bc41b28197013d) (w 0x13bc27582da801b 0x1a841308ad2802f 0x1b442dd81d90376 0x10e06e88be804f))) (q (q (w 0x38a011c6d30045 0x1bc41e64049821a 0x24c07b819280c7 0xddc0a384150246) (w 0xa5a035c10d00fe 0x1b60fb83f301fe 0x186430d84450319 0x5a4090407595c6)) (q (w 0xb6c0ce80730dee 0x58427780910182 0x12cc1fb832c80e7 0x26c2fc85fb024a) (w 0x2e203bc5ef020a 0x2494027407b8b76 0x170c1e38b0b0a2e 0xf7403d404f8d9e)))) (q (q (q (w 0x78a03fc6d10176 0x20e27e853f0222 0x22c04882470151 0x22d431188ae810f) (w 0x1b44293800c8117 0x2363688408801b 0x15f42dd83d906be 0xc6c4db408f95f2)) (q (w 0x1b5468c40918b0e 0x5400c89668127 0x277c04888de8033 0x246047897d0032) (w 0x9e06283c7004d 0x9c04cc12d11fd 0x13cc2548228813f 0xe4408d807500e6))) (q (q (w 0x2740eb83c701ee 0x27c2f7810503ea 0x22f40fb80c50b76 0x14e4368802112ce) (w 0x2440fb8cc30bc6 0x23c4be857d0b76 0x1e9c401840280e7 0x1a7c54084f280eb)) (q (w 0x259c1e08203087a 0x56c058809f02be 0xed204ec0c50b76 0x4640b5867514c6) (w 0x22640af850302f2 0x1d204fc5bb1986 0x1c143ba88570522 0x27c17281c50292))))) (q (q (q (q (w 0x2742f78cad11fe 0x18431889b701e2 0x178c27189ab0a72 0x2440fb8cc3018a) (w 0x276c03986d10b76 0x644ef88bd0afa 0x1ce57c808f12fa 0x1cc047801f12f9)) (q (w 0xac468e407395f2 0x4b44b340759132 0x32b447f80af117a 0x122047c97d0b76) (w 0x2084032404980f2 0x1adc09487c90262 0xc6c03d89b7097e 0x3ac4e980730da2))) (q (q (w 0x19604788df117a 0x134c2ed80fd018d 0x23403f84e10c0a 0x16ec5438d0300f6) (w 0x1dc40a480530562 0x1b640f789b706fe 0x26ac039806512ce 0xdbc45e80eb00e2)) (q (w 0xf641af808f11be 0xf641af800d011e 0xdfc3b84065811e 0xdbc18d89b701d2) (w 0x1cc46f807101d6 0x3445e8065011e 0x34210808e801b 0x340238420801b)))) (q (q (q (w 0x25f400f800d811e 0x151403f835e803f 0x7c1ec800d008f 0x3dc12c83ee801b) (w 0x3200fc28d03be 0x29bc00640658a86 0x2e5c4ad400d80ca 0x1c61d989c280cb)) (q (w 0x1ce006813f1385 0x270c065800701c9 0x1cc45e4007801a 0xac00388bc80e7) (w 0x32a003c9cb0782 0x1cc003855f01ca 0x22f4006897d1386 0x25f452188fe800f))) (q (q (w 0x344e1812f00f3 0x180445e872319de 0x1cc4be80070782 0x170c0c588fe800f) (w 0x1e00688bd000e 0x1a03dc00d029d 0x12402d400f801e 0x8408b811f061a)) (q (w 0xf04125818f0d9e 0x2aa400d81668093 0x6c58580ca8037 0x17bc31b817f0822) (w 0xf04015800f0092 0x272c02286cf00e6 0x25f445e800d1386 0x33bc03c4007800e)))))) (q (q (q (q (q (w 0x25f41e0819f01b6 0x344e186010196 0x22f4003807b12ce 0x3e0068088800f) (w 0x212409c4007800e 0x1dbc348820f041a 0x72c02e836705be 0xde4075862b00c2)) (q (w 0x1d2401b860c8037 0xdfc41186911096 0xde42c380a50702 0x61427b80f10d6e) (w 0x7c07f82b68057 0x74197401f851a 0x7c1f78cef01ee 0xf1c0f287230a2e))) (q (q (w 0x760fe804f0b86 0x1c4be80190366 0x6600689c312ce 0x6200fc00d00ad) (w 0xc400f4019801e 0xc600c8007136e 0xcc4187801d11fd 0x144d580070032)) (q (w 0x15c00689c30062 0x1ac003401d801a 0x6600f801d0032 0x762ca84ef0641) (w 0x154400680b31385 0x344b38057000e 0x237c1b981b28063 0x6144b382fb030e)))) (q (q (q (w 0x344e18031136e 0xbe214802e8063 0xc6006803100ad 0x4c0a2839b002d) (w 0x762a881fd003a 0x15a017c62b005d 0x26dc018800700a2 0x8ac47f4037801a)) (q (w 0x26ac003835f061e 0xdc00280310662 0x362002c00d1386 0x2dc645403182aa) (w 0x113c0a181e701ca 0x276c00380050ab6 0x340e989c2806f 0xe5c14a8158808b))) (q (q (w 0x7f41e083f307de 0x114018800f12fa 0x1c006803711fe 0x11ca007c0050032) (w 0x12c416080c3009a 0x205400983850972 0x1f4278855b003a 0x277c01b803903f6)) (q (w 0x50c00781fb016e 0x276c002844f000e 0x32041ac8160801f 0x4e0f880350ab6) (w 0x514276859d1029 0x2dc00f855b0026 0x3c0f88143089e 0x1a2002c005000e))))) (q (q (q (q (w 0x25c0c440078d9a 0xb4002400f801a 0x9e41698b148027 0x8c40d7825d074a) (w 0x1f343d3801300c2 0x3ac05087c30f8e 0xde458c89bb0c46 0x140068055138a)) (q (w 0x6fc07a80d08033 0x1841bf87710292 0x33cc4d7858700d2 0xde400c895d0d9a) (w 0x1544d089c512e6 0x3ac002800d1382 0x3e00780048033 0xca00ec54f02ad))) (q (q (w 0x5c2f385e90b2a 0xac4ad854f02fa 0xf40998137111a 0x257c4a984290036) (w 0x12c09a896112b2 0x6408080d5001a 0x3c01680051632 0x84408a401f800a)) (q (w 0x12018c1850312 0x34a44794033800e 0xcfc17c86a3030e 0x1b34198812f1756) (w 0x21fa01ac03119e6 0x25c42a782a9002e 0x4bc447802b11d6 0x1b04214801b0266)))) (q (q (q (w 0x25ac4b7897512ee 0x2c64019804b006a 0x7c00280190062 0x6e1d688b28033) (w 0x60200ec01d0009 0xaf452185c3078e 0x2c6459a88a7003f 0x3400d80050057)) (q (w 0x36c47540318032 0x6d41d2813d0cce 0xce3e68849035e 0x2ac0a884eb0109) (w 0x148201ac1e714e6 0xd4269841f13de 0xd62df855d14e6 0xb6c01a813d11d5))) (q (q (w 0x1f0c05080e101a6 0xde400e82a90066 0x25bc2148b1901be 0x15740ba800d0036) (w 0x7600280191152 0xbec00e818712e1 0x3400d803112a6 0x22ea00ec019001e)) (q (w 0x1d245f74031966a 0x2b41b18823067e 0xf0435a8379040e 0xcc459a804319e6) (w 0x2e5c45440358d9a 0x6400d801d006a 0x3a00cc005001a 0xd600c801d8e5a))))))) (q (q (q (q (q (q (w 0x3401a83d31381 0xe611588fc806f 0xdc00e89c1025e 0x1200cc019001a) (w 0x6401a88bb166a 0xd657680048033 0x6b41cc40198032 0x232409786cd1182)) (q (w 0x235459a889d026a 0x232a01bc005001a 0x6446e8037003a 0x7602a89c48033) (w 0xaf201bcb35115d 0x3dc1da403d966a 0x10e03681d7078a 0x9e2010c6cd0041))) (q (q (w 0x116006801906e6 0x25cc022802112b9 0x1160028019001a 0x2eac5218cef01b5) (w 0x4d44a9812f026e 0x1140028b19001a 0x1362e180cc8093 0x13e1988bab04dd)) (q (w 0xb44027804d11d5 0x1140248b19025e 0x1172022c019000a 0x200427180170502) (w 0xaa401985c30352 0x254c454803d0512 0xae0ba84290056 0xdc015802104e9)))) (q (q (q (w 0x3402580450036 0x640bd80051632 0x3c39680350026 0x23f40f0804c801f) (w 0x6409a8965025e 0x3c4e080051632 0x140078031001a 0x361e380da800b)) (q (w 0x1c2002c0090009 0x624007c31b0012 0x3e18d800f012e 0x22f2009c3d71165) (w 0xcf44fa40198012 0x6c29e84fd0106 0x1f3402c4021800a 0x241db80208057))) (q (q (w 0x1ba010c0050002 0x8400c4033800a 0xd600489da8043 0x3e01a872d001d) (w 0x4d4004831b1385 0xdf44be40218042 0x240108967001e 0x17ea007cc6d000a)) (q (w 0x26c35386a90226 0x1aaa010c005021a 0xde0028369184e 0x26da01ec1850039) (w 0x1418240458012 0x12e00282208093 0xa0a026c005020d 0x1418e404f800a))))) (q (q (q (q (w 0x15600282c480a3 0xfa02cc00507a9 0x1412b403f800a 0x176002823880b7) (w 0x42030c0050491 0x141844011800a 0x6002800080d3 0x8a035c00502b9)) (q (w 0x140334023800a 0x1b6002807680cf 0x276a002c00500c5 0xaa031c00915f2) (w 0x2d2015c2310d86 0xe3a037c8bb0012 0x18e4b2806f00c6 0x161c35983af15fd))) (q (q (w 0x22bc59a89aa80df 0xd5c01e80d880e3 0x1a84352803680e7 0x15045138b830042) (w 0x26ac2dd86d1021a 0xeda010c1a10012 0x4d445e80378002 0x11a010c0210012)) (q (w 0x244e188bd0002 0xacc3968062808f 0x25f2002c009000a 0x1600480050086) (w 0xf641af805b0131 0x206c424806e8087 0x1b0c3b8876f0256 0xcc4e588ff00ea)))) (q (q (q (w 0x5403682b3195a 0x237c001804312fa 0x1b440238143000a 0x18c00489c313a6) (w 0x84227800f008a 0xc00480368007 0xb400180090382 0x17c272802e8007)) (q (w 0x149c0048056800b 0x640008047002b 0x660eb80948003 0x8600480990001) (w 0x24c03489ed1485 0x7b435080270032 0xd7c0b7800d078e 0x1b442dd802100b6))) (q (q (w 0x34004803a801b 0x3657c80018002 0xe94029802b0305 0x21c053814b0186) (w 0x7ac2e1823102c2 0x12c45dc80e68033 0x642d4848b0cc2 0x5c02085e50096)) (q (w 0xb8c002888303d6 0x7c15e88a90b86 0x33c038808b0852 0x1b1c5938b23116a) (w 0x18c007801b0552 0x436d8b190006 0x25c1294003801a 0x18c000800d000b)))))) (q (q (q (q (w 0xf1c0f68024802f 0x4d44b940198b86 0xc00b82790032 0x259a000c001001a) (w 0xe000800915f2 0xc040827112cd 0xc09b8001001e 0x259c0028062801b)) (q (w 0x3c00080030102 0x5c00c8952802f 0xc0408967001a 0x276a000c00f0002) (w 0xe0008009000e 0x142006c00900e5 0x19c00489df00aa 0xc39680010db2))) (q (q (w 0x11200bc001000e 0x5c0c84019801e 0xc0078c79001e 0x3c006401b87b2) (w 0xa00bc01b002e 0x25f2001c0170e5a 0xc00080090046 0x3122001c001000e)) (q (w 0x340c1e8860500a2 0x400489df0de2 0x472003c0350e5a 0x154005814d00b2) (w 0x1e57c80068017 0x4c00c802913b5 0x5200bc031000e 0x14003801307b2)))) (q (q (q (w 0x32002c007002e 0x3c01a80450e5a 0x4bc002400d800e 0x31e2002c0071382) (w 0x14006800100ba 0xf2009c00f07b2 0x3400980050e5a 0x2c0274005800e)) (q (w 0x124007804d0682 0x436680030022 0x1401c80008007 0x1c396801c8017) (w 0x23ca003c00d0016 0xcc400780650006 0x58c000800d000a 0x25f2001c00b000e))) (q (q (w 0x400486d300d6 0xc58680058006 0x1b34593803e800f 0x40018005000e) (w 0xc030804c8007 0x1000a 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  intro h11 h28 h44 h64 h81 h92 h112 h114 h120 h122 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613616 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3652,(R u1 Z3 1),(R u1 Z3 1)⟩,Z824,(R u101 (R u65 Z1692 65) 101),Z2594⟩,⟨⟨Z188,Z3892,Z188,Z188⟩,(R u85 Z1068 85),(R u37 Z1876 37),Z2882⟩,⟨⟨Z491,Z3979,Z491,Z491⟩,(R u57 Z1248 57),(R u121 Z2100 121),(R u64 Z3162 64)⟩,⟨⟨Z687,Z4079,Z687,Z687⟩,Z1529,Z2336,Z3458⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u114 Z927 114),Z1760,Z2652⟩,⟨⟨Z331,Z3920,Z331,Z331⟩,(R u85 Z1110 85),(R u37 Z1910 37),(R u121 Z2940 121)⟩,⟨⟨Z509,Z4019,Z509,Z509⟩,(R Z1312 u28 28),(R Z2167 u122 122),(R (R u127 Z3260 127) u128 128)⟩,⟨⟨(R u11 Z725 11),Z4104,(R u11 Z725 11),(R u11 Z725 11)⟩,Z1550,Z2372,Z3506⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3765,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z969,Z1808,(R u114 Z2688 114)⟩,⟨⟨Z400,Z3940,Z400,Z400⟩,(R u85 Z1158 85),(R u37 Z1959 37),(R u57 Z3013 57)⟩,⟨⟨(R u11 Z533 11),Z4038,(R u11 Z533 11),(R u11 Z533 11)⟩,(R (R Z1391 u75 75) u92 92),(R u112 Z2254 112),Z3326⟩,⟨⟨Z779,(R Z4129 u120 120),Z779,Z779⟩,(R u127 Z1586 127),(R u112 Z2417 112),Z3560⟩⟩,⟨⟨⟨Z161,Z3858,Z161,Z161⟩,Z1021,Z1845,(R u114 Z2798 114)⟩,⟨⟨Z459,Z3959,Z459,Z459⟩,Z1199,(R u101 Z2000 101),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z644 u5 5),Z4059,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1500,Z2276,Z3412⟩,⟨(R u112 Z807 112),(R u64 Z1621 64),(R u112 Z2483 112),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z849 1) 21),Z1723,Z2615⟩,⟨⟨(R Z272 u5 5),Z3900,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1078 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z2921 57)⟩,⟨⟨Z497,Z3987,Z497,Z497⟩,(R u121 Z1271 121),Z2112,Z3183⟩,⟨⟨Z694,Z4083,Z694,Z694⟩,Z1536,(R Z2353 u48 48),Z3471⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3721,(R u65 Z62 65),(R u65 Z62 65)⟩,Z936,Z1773,Z2656⟩,⟨⟨Z343,Z3925,Z343,Z343⟩,Z1129,(R u101 Z1932 101),(R u121 Z2944 121)⟩,⟨⟨(R u11 Z516 11),Z4023,(R u11 Z516 11),(R u11 Z516 11)⟩,(R (R Z1337 u92 92) u122 122),(R u11 Z2188 11),(R u64 Z3275 64)⟩,⟨⟨(R u11 Z737 11),(R Z4110 u120 120),(R u11 Z737 11),(R u11 Z737 11)⟩,Z1556,Z2380,Z3514⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3784,(R u65 Z118 65),(R u65 Z118 65)⟩,Z980,Z1813,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z405,Z3945,Z405,Z405⟩,(R u85 Z1168 85),(R u37 Z1971 37),(R u121 Z3027 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4044,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u21 Z1449 21),Z2258,Z3339⟩,⟨⟨Z785,(R Z4150 u120 120),Z785,Z785⟩,Z1591,(R u127 Z2425 127),Z3569⟩⟩,⟨⟨⟨Z174,Z3863,Z174,Z174⟩,(R Z1040 u92 92),Z1851,Z2812⟩,⟨⟨Z470,Z3965,Z470,Z470⟩,Z1214,(R u112 Z2042 112),(R u57 Z3111 57)⟩,⟨⟨Z651,Z4063,Z651,Z651⟩,Z1507,(R u37 Z2287 37),Z3425⟩,⟨Z811,Z1635,(R (R u112 Z2487 112) u128 128),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z906 u50 50),(R u114 Z1750 114),Z2626⟩,⟨⟨Z287,Z3906,Z287,Z287⟩,Z1102,(R u101 Z1894 101),(R u57 Z2927 57)⟩,⟨⟨Z501,Z3997,Z501,Z501⟩,(R Z1282 u81 81),(R Z2139 u44 44),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z700,Z4092,Z700,Z700⟩,Z1540,Z2361,Z3493⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3745,(R u65 Z67 65),(R u65 Z67 65)⟩,Z945,Z1787,Z2666⟩,⟨⟨(R Z352 u69 69),Z3929,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1141 21),(R u101 Z1936 101),(R u57 Z2950 57)⟩,⟨⟨(R u11 Z520 11),Z4029,(R u11 Z520 11),(R u11 Z520 11)⟩,Z1341,(R Z2219 u75 75),(R u64 (R (R Z3288 u48 48) u63 63) 64)⟩,⟨⟨Z748,Z4117,Z748,Z748⟩,(R Z1575 u63 63),(R (R Z2406 u48 48) u63 63),Z3521⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3817,(R Z139 u75 75),(R Z139 u75 75)⟩,Z989,Z1819,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z3949,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,Z1180,(R u101 Z1986 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨(R Z613 u75 75),Z4048,(R Z613 u75 75),(R Z613 u75 75)⟩,(R u21 Z1464 21),(R u112 Z2262 112),Z3359⟩,⟨⟨Z794,(R Z4155 u120 120),Z794,Z794⟩,(R u127 Z1597 127),(R u112 Z2462 112),Z3589⟩⟩,⟨⟨⟨Z178,Z3868,Z178,Z178⟩,(R u21 Z1048 21),Z1865,(R Z2832 u63 63)⟩,⟨⟨Z475,Z3969,Z475,Z475⟩,Z1222,(R u112 Z2055 112),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R Z665 u69 69),Z4068,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1513,(R u101 Z2304 101),Z3433⟩,⟨(R u112 Z816 112),(R Z1656 u128 128),(R u114 Z2568 114),Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3707,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z923,(R u114 Z1755 114),Z2642⟩,⟨⟨(R Z298 u69 69),Z3915,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1106 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121)⟩,⟨⟨Z505,Z4011,Z505,Z505⟩,Z1305,Z2150,(R u127 Z3252 127)⟩,⟨⟨Z720,Z4098,Z720,Z720⟩,Z1544,(R u112 Z2368 112),Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3752,(R u65 Z71 65),(R u65 Z71 65)⟩,Z960,Z1798,(R u114 Z2677 114)⟩,⟨⟨Z375,Z3935,Z375,Z375⟩,(R u21 Z1145 21),(R u101 Z1940 101),Z2999⟩,⟨⟨(R u11 Z528 11),Z4034,(R u11 Z528 11),(R u11 Z528 11)⟩,(R Z1363 u28 28),(R u112 Z2250 112),Z3321⟩,⟨⟨Z774,Z4122,Z774,Z774⟩,Z1582,(R u112 Z2413 112),Z3528⟩⟩,⟨⟨⟨Z155,Z3830,Z155,Z155⟩,(R Z1011 u28 28),(R Z1840 u44 44),(R Z2776 u50 50)⟩,⟨⟨(R u65 Z441 65),Z3955,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1189,(R u101 Z1996 101),(R u121 Z3041 121)⟩,⟨⟨(R Z617 u92 92),Z4053,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u85 Z1481 85),(R u112 Z2266 112),Z3385⟩,⟨⟨(R Z803 u48 48),Z4159,(R Z803 u48 48),(R Z803 u48 48)⟩,Z1606,(R u112 Z2472 112),Z3603⟩⟩,⟨⟨⟨Z183,Z3874,Z183,Z183⟩,(R u21 (R Z1059 u5 5) 21),Z1869,(R Z2855 u120 120)⟩,⟨⟨Z480,Z3975,Z480,Z480⟩,Z1235,(R u57 Z2070 57),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z670 u69 69),Z4074,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1519,(R u101 Z2322 101),Z3439⟩,⟨Z820,(R u37 (R u1 Z1666 1) 37),(R (R u114 Z2589 114) u122 122),Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),Z2606⟩,⟨⟨Z189,Z3895,Z189,Z189⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1879 37),(R u57 Z2916 57)⟩,⟨⟨Z492,Z3981,Z492,Z492⟩,Z1256,(R u121 Z2102 121),Z3168⟩,⟨⟨Z689,Z4080,Z689,Z689⟩,Z1530,Z2346,Z3467⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u114 Z928 114),Z1765,Z2653⟩,⟨⟨Z332,Z3922,Z332,Z332⟩,(R u85 Z1111 85),(R u37 Z1911 37),(R u121 Z2941 121)⟩,⟨⟨Z510,Z4020,Z510,Z510⟩,(R Z1314 u28 28),(R Z2168 u122 122),(R (R u127 Z3261 127) u128 128)⟩,⟨⟨(R u11 Z731 11),Z4107,(R u11 Z731 11),(R u11 Z731 11)⟩,Z1551,Z2373,Z3508⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3769,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,Z970,Z1809,(R u114 Z2689 114)⟩,⟨⟨Z401,Z3941,Z401,Z401⟩,(R u85 Z1159 85),(R u37 Z1960 37),(R u57 Z3014 57)⟩,⟨⟨Z565,Z4039,Z565,Z565⟩,(R (R Z1392 u75 75) u92 92),(R u112 Z2255 112),Z3327⟩,⟨⟨Z780,Z4130,Z780,Z780⟩,Z1587,(R u127 (R u112 Z2418 112) 127),Z3563⟩⟩,⟨⟨⟨Z162,Z3859,Z162,Z162⟩,(R Z1036 u92 92),Z1846,Z2799⟩,⟨⟨Z463,Z3961,Z463,Z463⟩,Z1200,Z2011,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z645,Z4060,Z645,Z645⟩,Z1501,(R u37 Z2278 37),Z3417⟩,⟨Z808,(R u64 Z1626 64),(R (R u112 Z2484 112) u128 128),Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z883,Z1727,Z2616⟩,⟨⟨Z284,Z3901,Z284,Z284⟩,(R u21 Z1081 21),(R u101 Z1889 101),(R u57 Z2922 57)⟩,⟨⟨Z498,Z3990,Z498,Z498⟩,(R u121 Z1274 121),Z2117,Z3193⟩,⟨⟨Z695,Z4084,Z695,Z695⟩,Z1537,(R u112 Z2356 112),Z3475⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R u65 Z63 65),(R u65 Z63 65)⟩,Z941,Z1774,Z2657⟩,⟨⟨Z344,Z3926,Z344,Z344⟩,(R u21 Z1130 21),(R u101 Z1933 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u11 Z517 11),Z4024,(R u11 Z517 11),(R u11 Z517 11)⟩,(R (R Z1338 u92 92) u122 122),(R Z2191 u44 44),(R u64 Z3277 64)⟩,⟨⟨(R u11 Z741 11),Z4111,(R u11 Z741 11),(R u11 Z741 11)⟩,Z1558,Z2382,Z3515⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3786,(R u65 Z126 65),(R u65 Z126 65)⟩,Z982,Z1814,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z406,Z3946,Z406,Z406⟩,(R u85 Z1169 85),(R u37 Z1972 37),(R u121 Z3028 121)⟩,⟨⟨Z602,Z4045,Z602,Z602⟩,(R u21 Z1452 21),Z2259,Z3341⟩,⟨⟨Z788,Z4151,Z788,Z788⟩,(R u127 Z1592 127),Z2426,Z3570⟩⟩,⟨⟨⟨Z175,Z3864,Z175,Z175⟩,(R Z1041 u92 92),Z1861,Z2813⟩,⟨⟨Z471,Z3966,Z471,Z471⟩,Z1216,(R u112 Z2046 112),(R u57 Z3112 57)⟩,⟨⟨Z654,Z4065,Z654,Z654⟩,Z1510,(R u37 Z2290 37),Z3427⟩,⟨(R u112 Z812 112),(R Z1653 u92 92),Z2488,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z908 u50 50),(R u114 Z1752 114),Z2627⟩,⟨⟨Z288,Z3907,Z288,Z288⟩,(R u85 Z1103 85),(R u101 Z1895 101),(R u57 Z2928 57)⟩,⟨⟨Z502,Z4003,Z502,Z502⟩,Z1288,(R Z2140 u44 44),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z702,(R Z4095 u120 120),Z702,Z702⟩,Z1541,Z2362,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R u65 Z68 65),(R u65 Z68 65)⟩,Z946,Z1788,Z2667⟩,⟨⟨Z353,Z3930,Z353,Z353⟩,(R u21 Z1142 21),(R u101 Z1937 101),(R u57 Z2952 57)⟩,⟨⟨(R u11 Z521 11),(R Z4030 u120 120),(R u11 Z521 11),(R u11 Z521 11)⟩,(R u11 Z1353 11),(R Z2220 u75 75),Z3317⟩,⟨⟨(R Z771 u75 75),Z4119,(R Z771 u75 75),(R Z771 u75 75)⟩,(R Z1577 u63 63),(R u112 Z2409 112),Z3522⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,Z990,Z1822,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z3950,(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,Z1182,(R u101 Z1987 101),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨(R (R Z614 u75 75) u92 92),Z4050,(R (R Z614 u75 75) u92 92),(R (R Z614 u75 75) u92 92)⟩,(R u21 Z1467 21),Z2263,Z3372⟩,⟨⟨(R Z800 u48 48),Z4156,(R Z800 u48 48),(R Z800 u48 48)⟩,(R u127 Z1598 127),(R u112 Z2463 112),Z3596⟩⟩,⟨⟨⟨Z179,Z3870,Z179,Z179⟩,(R u21 Z1050 21),Z1866,(R u127 Z2849 127)⟩,⟨⟨Z477,Z3970,Z477,Z477⟩,Z1225,(R Z2060 u120 120),(R u121 Z3137 121)⟩,⟨⟨(R Z666 u69 69),Z4069,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1514,(R u101 Z2311 101),Z3434⟩,⟨Z817,(R (R Z1657 u92 92) u128 128),(R u114 Z2579 114),Z3637⟩⟩⟩,⟨⟨⟨⟨Z35,Z3708,Z35,Z35⟩,(R u114 Z924 114),Z1756,Z2644⟩,⟨⟨Z305,Z3916,Z305,Z305⟩,(R u85 Z1107 85),Z1905,(R u121 Z2937 121)⟩,⟨⟨Z506,Z4013,Z506,Z506⟩,(R Z1309 u28 28),Z2152,(R u127 Z3257 127)⟩,⟨⟨Z721,Z4099,Z721,Z721⟩,Z1545,(R u112 Z2369 112),Z3501⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,Z962,Z1799,Z2682⟩,⟨⟨Z376,(R Z3936 u120 120),Z376,Z376⟩,Z1154,(R u101 Z1941 101),(R u57 Z3001 57)⟩,⟨⟨(R u11 Z530 11),Z4035,(R u11 Z530 11),(R u11 Z530 11)⟩,(R (R Z1388 u75 75) u92 92),Z2251,Z3322⟩,⟨⟨(R Z775 u75 75),Z4126,(R Z775 u75 75),(R Z775 u75 75)⟩,(R u127 Z1583 127),(R u127 (R u112 Z2414 112) 127),Z3534⟩⟩,⟨⟨⟨Z158,Z3833,Z158,Z158⟩,(R Z1013 u28 28),(R Z1842 u44 44),(R Z2778 u50 50)⟩,⟨⟨(R u65 Z449 65),Z3956,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1193,(R u101 Z1997 101),Z3052⟩,⟨⟨Z621,Z4054,Z621,Z621⟩,(R u85 Z1487 85),(R u112 Z2267 112),Z3390⟩,⟨⟨Z804,(R Z4162 u120 120),Z804,Z804⟩,Z1609,(R u112 Z2474 112),Z3604⟩⟩,⟨⟨⟨Z184,Z3875,Z184,Z184⟩,(R u85 Z1060 85),Z1870,(R u64 Z2867 64)⟩,⟨⟨Z486,Z3976,Z486,Z486⟩,(R u57 Z1239 57),(R u57 Z2074 57),(R u121 Z3150 121)⟩,⟨⟨Z671,(R Z4075 u120 120),Z671,Z671⟩,Z1520,Z2325,Z3445⟩,⟨(R u112 Z821 112),(R u37 (R u1 Z1672 1) 37),(R (R u114 Z2591 114) u122 122),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3658,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),Z2610⟩,⟨⟨Z190,Z3896,Z190,Z190⟩,Z1076,(R u37 Z1882 37),(R u57 Z2917 57)⟩,⟨⟨Z495,Z3983,Z495,Z495⟩,(R u121 Z1265 121),(R u121 Z2106 121),(R u64 Z3172 64)⟩,⟨⟨Z690,Z4081,Z690,Z690⟩,Z1532,Z2347,Z3469⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u114 Z929 114),Z1770,Z2654⟩,⟨⟨Z334,Z3923,Z334,Z334⟩,(R u85 Z1112 85),(R u37 Z1912 37),(R u121 Z2942 121)⟩,⟨⟨Z511,Z4021,Z511,Z511⟩,Z1331,(R Z2169 u122 122),(R (R u127 Z3262 127) u128 128)⟩,⟨⟨(R u11 Z735 11),Z4108,(R u11 Z735 11),(R u11 Z735 11)⟩,Z1553,Z2374,Z3509⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R u1 Z104 1),(R u1 Z104 1)⟩,Z971,Z1811,Z2693⟩,⟨⟨Z403,Z3943,Z403,Z403⟩,(R u85 Z1166 85),(R u37 Z1969 37),(R u57 Z3015 57)⟩,⟨⟨(R u11 Z566 11),Z4040,(R u11 Z566 11),(R u11 Z566 11)⟩,(R Z1393 u75 75),(R u112 Z2256 112),Z3328⟩,⟨⟨Z782,Z4131,Z782,Z782⟩,(R u127 Z1588 127),(R u127 Z2420 127),Z3564⟩⟩,⟨⟨⟨Z163,Z3861,Z163,Z163⟩,(R Z1037 u92 92),Z1848,(R Z2803 u120 120)⟩,⟨⟨Z466,Z3963,Z466,Z466⟩,Z1201,Z2030,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z647,(R Z4061 u120 120),Z647,Z647⟩,Z1503,(R u37 Z2284 37),Z3418⟩,⟨Z809,(R Z1627 u28 28),(R (R u112 Z2485 112) u128 128),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,Z894,(R Z1735 u50 50),Z2618⟩,⟨⟨Z285,Z3902,Z285,Z285⟩,(R u21 Z1082 21),(R u101 Z1890 101),(R u57 Z2923 57)⟩,⟨⟨Z499,Z3993,Z499,Z499⟩,(R u121 Z1277 121),Z2135,Z3204⟩,⟨⟨Z697,Z4089,Z697,Z697⟩,Z1538,(R u112 Z2358 112),Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3742,(R u65 Z64 65),(R u65 Z64 65)⟩,Z943,Z1775,Z2664⟩,⟨⟨Z346,Z3927,Z346,Z346⟩,(R u21 Z1131 21),(R u101 Z1934 101),(R u57 Z2947 57)⟩,⟨⟨(R u11 Z518 11),Z4027,(R u11 Z518 11),(R u11 Z518 11)⟩,(R Z1339 u122 122),Z2217,(R u64 Z3279 64)⟩,⟨⟨(R u11 Z742 11),Z4112,(R u11 Z742 11),(R u11 Z742 11)⟩,Z1559,Z2395,Z3517⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3789,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z983 u81 81),Z1817,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3947,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R u85 Z1170 85),(R u37 Z1973 37),(R u121 Z3029 121)⟩,⟨⟨Z604,(R Z4046 u120 120),Z604,Z604⟩,(R u21 Z1456 21),(R u112 Z2260 112),Z3351⟩,⟨⟨Z789,Z4152,Z789,Z789⟩,(R u127 Z1595 127),(R u127 Z2427 127),Z3572⟩⟩,⟨⟨⟨Z176,Z3865,Z176,Z176⟩,(R u21 Z1044 21),Z1863,(R Z2827 u63 63)⟩,⟨⟨Z472,Z3967,Z472,Z472⟩,Z1219,(R u112 Z2048 112),(R u57 Z3124 57)⟩,⟨⟨Z657,Z4066,Z657,Z657⟩,Z1511,(R u37 Z2291 37),Z3428⟩,⟨(R u112 Z813 112),(R (R Z1654 u92 92) u128 128),(R Z2511 u50 50),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,(R u65 Z27 65),(R u65 Z27 65)⟩,Z920,Z1753,Z2639⟩,⟨⟨Z289,Z3908,Z289,Z289⟩,(R u85 Z1104 85),(R u101 Z1896 101),(R u57 Z2929 57)⟩,⟨⟨Z503,Z4006,Z503,Z503⟩,Z1294,(R Z2141 u44 44),(R Z3209 u122 122)⟩,⟨⟨Z704,(R Z4096 u120 120),Z704,Z704⟩,Z1542,(R u112 Z2366 112),Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3747,(R u65 Z69 65),(R u65 Z69 65)⟩,Z954,Z1796,(R u114 Z2675 114)⟩,⟨⟨Z360,Z3933,Z360,Z360⟩,(R u21 Z1143 21),(R u101 Z1938 101),(R u57 Z2953 57)⟩,⟨⟨(R u11 Z522 11),Z4031,(R u11 Z522 11),(R u11 Z522 11)⟩,(R u11 Z1355 11),(R Z2221 u75 75),Z3318⟩,⟨⟨(R Z772 u75 75),(R Z4120 u120 120),(R Z772 u75 75),(R Z772 u75 75)⟩,(R Z1579 u63 63),(R u127 (R u112 Z2411 112) 127),Z3524⟩⟩,⟨⟨⟨Z149,Z3825,Z149,Z149⟩,Z992,Z1825,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z437 65),Z3951,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1187,(R u101 Z1988 101),(R u121 Z3039 121)⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4051,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,Z1470,Z2264,Z3375⟩,⟨⟨(R Z801 u48 48),Z4157,(R Z801 u48 48),(R Z801 u48 48)⟩,(R u127 Z1599 127),(R u112 Z2466 112),Z3598⟩⟩,⟨⟨⟨Z181,Z3871,Z181,Z181⟩,(R u21 Z1053 21),Z1867,(R u127 Z2850 127)⟩,⟨⟨Z478,Z3971,Z478,Z478⟩,(R Z1231 u120 120),Z2064,(R u121 Z3138 121)⟩,⟨⟨(R Z668 u69 69),Z4072,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1517,(R u101 Z2317 101),Z3436⟩,⟨(R u112 Z818 112),(R (R Z1658 u92 92) u128 128),(R u114 Z2580 114),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3710,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u114 Z925 114),(R u114 Z1757 114),Z2646⟩,⟨⟨(R Z323 u5 5),Z3918,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1108 85),(R u37 Z1906 37),(R u121 Z2938 121)⟩,⟨⟨Z507,Z4017,Z507,Z507⟩,(R Z1310 u28 28),(R Z2164 u122 122),(R (R u127 Z3258 127) u128 128)⟩,⟨⟨Z723,Z4100,Z723,Z723⟩,Z1546,(R u112 Z2370 112),Z3503⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3757,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,Z967,Z1800,Z2683⟩,⟨⟨Z377,Z3937,Z377,Z377⟩,(R u85 Z1156 85),Z1957,(R u57 Z3002 57)⟩,⟨⟨(R u11 Z531 11),Z4036,(R u11 Z531 11),(R u11 Z531 11)⟩,(R Z1389 u92 92),Z2252,Z3323⟩,⟨⟨Z777,Z4127,Z777,Z777⟩,Z1584,(R u112 Z2415 112),Z3543⟩⟩,⟨⟨⟨Z159,Z3835,Z159,Z159⟩,(R Z1014 u28 28),(R Z1843 u44 44),(R u114 Z2796 114)⟩,⟨⟨(R u65 Z450 65),(R Z3957 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1194,(R u101 Z1998 101),(R (R Z3076 u28 28) u44 44)⟩,⟨⟨Z622,Z4055,Z622,Z622⟩,(R u85 Z1488 85),(R u112 Z2268 112),Z3395⟩,⟨⟨Z805,(R Z4163 u120 120),Z805,Z805⟩,(R u64 Z1610 64),(R u112 Z2476 112),Z3606⟩⟩,⟨⟨⟨Z185,Z3876,Z185,Z185⟩,(R u85 Z1062 85),(R u37 Z1873 37),(R u64 Z2868 64)⟩,⟨⟨Z488,(R Z3977 u120 120),Z488,Z488⟩,(R u57 Z1242 57),(R u121 Z2093 121),Z3158⟩,⟨⟨Z678,Z4076,Z678,Z678⟩,Z1524,Z2329,Z3454⟩,⟨(R u112 Z822 112),(R u37 (R u1 Z1677 1) 37),(R (R u114 Z2592 114) u122 122),Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3660,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 (R u1 Z847 1) 21),Z1712,Z2613⟩,⟨⟨(R Z270 u5 5),Z3897,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1077 21),(R u37 Z1885 37),(R u57 Z2918 57)⟩,⟨⟨Z496,Z3985,Z496,Z496⟩,(R u121 Z1268 121),(R u121 Z2109 121),(R u64 Z3174 64)⟩,⟨⟨Z692,Z4082,Z692,Z692⟩,Z1533,Z2348,Z3470⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z930 u81 81),Z1771,Z2655⟩,⟨⟨Z335,Z3924,Z335,Z335⟩,Z1128,(R u37 Z1913 37),(R u121 Z2943 121)⟩,⟨⟨(R u11 Z515 11),Z4022,(R u11 Z515 11),(R u11 Z515 11)⟩,(R (R Z1336 u92 92) u122 122),Z2170,(R u127 Z3263 127)⟩,⟨⟨(R u11 Z736 11),Z4109,(R u11 Z736 11),(R u11 Z736 11)⟩,Z1554,Z2375,Z3512⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R u65 Z117 65),(R u65 Z117 65)⟩,Z972,Z1812,(R Z2698 u120 120)⟩,⟨⟨Z404,Z3944,Z404,Z404⟩,(R u85 Z1167 85),(R u37 Z1970 37),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨(R u11 Z567 11),Z4043,(R u11 Z567 11),(R u11 Z567 11)⟩,Z1447,Z2257,Z3337⟩,⟨⟨Z783,Z4148,Z783,Z783⟩,(R u127 Z1589 127),(R u127 Z2424 127),Z3568⟩⟩,⟨⟨⟨Z172,Z3862,Z172,Z172⟩,(R Z1039 u92 92),Z1850,Z2806⟩,⟨⟨Z469,Z3964,Z469,Z469⟩,Z1213,(R Z2035 u48 48),Z3105⟩,⟨⟨Z648,Z4062,Z648,Z648⟩,Z1506,(R u37 Z2285 37),Z3424⟩,⟨(R u112 Z810 112),Z1634,(R (R u112 Z2486 112) u128 128),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R u65 Z21 65),(R u65 Z21 65)⟩,Z897,Z1749,Z2619⟩,⟨⟨Z286,Z3903,Z286,Z286⟩,(R u21 Z1083 21),(R u101 Z1891 101),(R u57 Z2926 57)⟩,⟨⟨Z500,Z3995,Z500,Z500⟩,(R u121 Z1280 121),(R Z2138 u44 44),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z698,Z4090,Z698,Z698⟩,Z1539,(R u112 Z2359 112),Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3743,(R u65 Z65 65),(R u65 Z65 65)⟩,Z944,Z1782,Z2665⟩,⟨⟨(R Z349 u69 69),Z3928,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1133 21),(R u101 Z1935 101),(R u57 Z2949 57)⟩,⟨⟨(R u11 Z519 11),Z4028,(R u11 Z519 11),(R u11 Z519 11)⟩,(R (R Z1340 u92 92) u122 122),(R Z2218 u75 75),(R u64 Z3282 64)⟩,⟨⟨(R u11 Z743 11),Z4114,(R u11 Z743 11),(R u11 Z743 11)⟩,Z1561,Z2400,Z3519⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3791,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z985 u81 81),Z1818,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u1 Z414 1),Z3948,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1171 85),(R u101 Z1985 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z4047,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,(R u21 Z1462 21),(R u112 Z2261 112),Z3352⟩,⟨⟨Z791,(R Z4154 u120 120),Z791,Z791⟩,Z1596,(R u127 Z2428 127),Z3579⟩⟩,⟨⟨⟨Z177,Z3866,Z177,Z177⟩,(R u21 Z1046 21),Z1864,(R Z2830 u63 63)⟩,⟨⟨Z474,Z3968,Z474,Z474⟩,Z1220,(R u112 Z2052 112),(R Z3129 u63 63)⟩,⟨⟨Z660,Z4067,Z660,Z660⟩,Z1512,(R u37 Z2296 37),Z3432⟩,⟨Z815,(R (R Z1655 u92 92) u128 128),(R u121 (R u114 Z2516 114) 121),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u114 Z922 114),(R u114 Z1754 114),Z2641⟩,⟨⟨(R Z296 u69 69),(R Z3914 u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1105 85),(R u101 Z1898 101),(R u121 Z2935 121)⟩,⟨⟨Z504,(R Z4009 u120 120),Z504,Z504⟩,Z1296,(R Z2143 u44 44),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z719,Z4097,Z719,Z719⟩,Z1543,(R u112 Z2367 112),Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3749,(R u65 Z70 65),(R u65 Z70 65)⟩,Z956,Z1797,(R u114 Z2676 114)⟩,⟨⟨Z374,Z3934,Z374,Z374⟩,(R u21 Z1144 21),(R u101 Z1939 101),(R u57 Z2956 57)⟩,⟨⟨(R u11 Z525 11),Z4032,(R u11 Z525 11),(R u11 Z525 11)⟩,(R u11 Z1358 11),(R Z2222 u75 75),Z3319⟩,⟨⟨(R Z773 u75 75),Z4121,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1580,(R u112 Z2412 112),Z3525⟩⟩,⟨⟨⟨Z151,Z3829,Z151,Z151⟩,Z1001,(R Z1839 u44 44),Z2753⟩,⟨⟨(R u65 Z440 65),Z3954,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1188,(R u101 Z1995 101),(R u121 Z3040 121)⟩,⟨⟨(R (R Z616 u75 75) u92 92),Z4052,(R (R Z616 u75 75) u92 92),(R (R Z616 u75 75) u92 92)⟩,(R u85 Z1475 85),Z2265,Z3384⟩,⟨⟨(R Z802 u48 48),Z4158,(R Z802 u48 48),(R Z802 u48 48)⟩,Z1600,(R u112 Z2468 112),Z3602⟩⟩,⟨⟨⟨Z182,Z3872,Z182,Z182⟩,(R u21 Z1057 21),Z1868,(R u127 Z2852 127)⟩,⟨⟨Z479,Z3974,Z479,Z479⟩,(R Z1232 u120 120),(R u57 Z2067 57),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R Z669 u69 69),Z4073,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1518,(R u101 Z2320 101),Z3437⟩,⟨(R u112 Z819 112),Z1659,(R (R u114 Z2588 114) u122 122),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,Z926,(R u114 Z1758 114),Z2647⟩,⟨⟨(R Z326 u5 5),Z3919,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1109 85),(R u37 Z1907 37),(R u121 Z2939 121)⟩,⟨⟨Z508,Z4018,Z508,Z508⟩,(R Z1311 u28 28),(R Z2166 u122 122),(R (R u127 Z3259 127) u128 128)⟩,⟨⟨Z724,Z4103,Z724,Z724⟩,Z1547,(R u112 Z2371 112),Z3505⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,Z968,Z1801,(R u114 Z2687 114)⟩,⟨⟨Z378,Z3938,Z378,Z378⟩,(R u85 Z1157 85),Z1958,(R u57 Z3003 57)⟩,⟨⟨(R u11 Z532 11),Z4037,(R u11 Z532 11),(R u11 Z532 11)⟩,(R (R Z1390 u75 75) u92 92),Z2253,Z3325⟩,⟨⟨Z778,Z4128,Z778,Z778⟩,Z1585,(R u127 (R u112 Z2416 112) 127),Z3559⟩⟩,⟨⟨⟨Z160,Z3854,Z160,Z160⟩,(R Z1015 u28 28),(R Z1844 u44 44),(R u114 Z2797 114)⟩,⟨⟨(R Z455 u75 75),Z3958,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1195,(R u101 Z1999 101),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R Z643 u5 5),Z4058,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1496,Z2273,Z3399⟩,⟨⟨Z806,Z4165,Z806,Z806⟩,Z1620,(R (R u112 Z2482 112) u128 128),Z3608⟩⟩,⟨⟨⟨Z187,Z3881,Z187,Z187⟩,(R u85 Z1066 85),(R u37 Z1875 37),(R u64 Z2879 64)⟩,⟨⟨Z489,Z3978,Z489,Z489⟩,(R u57 Z1245 57),(R u121 Z2096 121),(R u64 Z3161 64)⟩,⟨⟨Z684,Z4077,Z684,Z684⟩,Z1527,Z2335,Z3456⟩,⟨(R u112 Z823 112),(R u37 (R u1 Z1678 1) 37),(R (R u114 Z2593 114) u122 122),Z3651⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
