import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2514399 : Store4 := (node (node (node (node (node (lf 57349) (lf 11363716799950764785684) (lf 51132995575837) (lf 3473751)) (node (lf 6493974569610265067656) (lf 11732696719070832476190) (lf 128108608413863) (lf 100066027552796)) (node (lf 846764701413228692) (lf 12101532530700077006856) (lf 17114783959) (lf 138552827412566)) (node (lf 57727112224777) (lf 12544308438262509879364) (lf 3473689) (lf 57727112224777))) (node (node (lf 13221666949) (lf 1499317) (lf 123710025195735) (lf 3342691)) (node (lf 46730922074117) (lf 1564861) (lf 15638257833) (lf 1294366)) (node (lf 53328528777241) (lf 1679437) (lf 16980599003) (lf 53328528777241)) (node (lf 4094042157) (lf 188022797295686) (lf 3162411) (lf 4094042157))) (node (node (lf 40133852209159) (lf 94905178124558541550665754) (lf 6510338141) (lf 3187075)) (node (lf 100615582834823) (lf 14295867589) (lf 140203773255855) (lf 123157382692916)) (node (lf 1315075283132653572) (lf 14027448519) (lf 140204578824383) (lf 1315075283132653572)) (node (lf 4228243495) (lf 136904298930391) (lf 3522871) (lf 4228243495))) (node (node (lf 9887797121271134789636) (lf 139100906021021) (lf 15906709731) (lf 86871619387416)) (node (lf 1261025489527668744) (lf 118210990497927) (lf 2056403) (lf 123158724870216)) (node (lf 56628540137479) (lf 123709085524113) (lf 3293443) (lf 56628540137479)) (node (lf 11879702673) (lf 9150593986187708924056) (lf 3457353) (lf 11879702673)))) (node (node (node (lf 1204359) (lf 12685058213) (lf 53332690034775) (lf 3244381)) (node (lf 10134659219) (lf 12819292335) (lf 9076870068535266394278) (lf 123155772080156)) (node (lf 1302559) (lf 7969930299079227113608) (lf 16577650871) (lf 136354475212896)) (node (lf 10920940892388331913224) (lf 12544308438262509764628) (lf 3326235) (lf 10920940892388331913224))) (node (node (lf 2617319431) (lf 1482921) (lf 140202833862871) (lf 3285391)) (node (lf 117108257235091) (lf 104466222547104) (lf 15638012073) (lf 100066832859176)) (node (lf 10805829789) (lf 14027432133) (lf 2072701) (lf 10805829789)) (node (lf 11879686309) (lf 135804250415255) (lf 3326251) (lf 11879686309))) (node (node (lf 22541666230281) (lf 12550824091) (lf 12986944728738600452128) (lf 3342715)) (node (lf 118209782145171) (lf 1630279) (lf 958547) (lf 138550545711156)) (node (lf 11342749829) (lf 14966972615) (lf 1148555359906676926) (lf 11342749829)) (node (lf 11879702671) (lf 123709622493385) (lf 3277117) (lf 11879702671))) (node (node (lf 918828892453732493) (lf 12684992669) (lf 129757943185604) (lf 109961363914776)) (node (lf 87421711769747) (lf 127008023044231) (lf 1126035161941164210) (lf 139651399532616)) (node (lf 127005875314855) (lf 6107603027) (lf 3482023) (lf 127005875314855)) (node (lf 3691421747) (lf 6376087635) (lf 3244363) (lf 3691421747)))) (node (node (node (lf 2483200005) (lf 1499191) (lf 53332690001951) (lf 3318163)) (node (lf 7748434236364146507923) (lf 17114325167) (lf 9076870067985174806694) (lf 138548935098396)) (node (lf 8191210140627843104910) (lf 647245) (lf 2056315) (lf 139653412798566)) (node (lf 385069) (lf 118761551708308) (lf 3227941) (lf 385069))) (node (node (lf 10134610055) (lf 2039977) (lf 140202833862815) (lf 3506547)) (node (lf 99516339626117) (lf 46734412128261) (lf 16980484269) (lf 126455112319016)) (node (lf 10805813393) (lf 13758931085) (lf 16980590828) (lf 10805813393)) (node (lf 15906218149) (lf 9076798002144061571222) (lf 3391797) (lf 15906218149))) (node (node (lf 79791760533807327459983364) (lf 68723570860085) (lf 123709958062288) (lf 83572547584016)) (node (lf 118209782145159) (lf 47833655336967) (lf 811091) (lf 123157516910646)) (node (lf 12148056197) (lf 1712209) (lf 8523817057) (lf 12148056197)) (node (lf 16040452263) (lf 119311307448473) (lf 3547567) (lf 16040452263))) (node (node (lf 96216999387271) (lf 139100905971869) (lf 1892455) (lf 126454038577176)) (node (lf 120409073901723) (lf 44535120453701) (lf 8389566549) (lf 1736788)) (node (lf 127005338427527) (lf 14430150867) (lf 3178761) (lf 127005338427527)) (node (lf 3691405331) (lf 16846119067) (lf 3178833) (lf 3691405331)))) (node (node (node (lf 10000375941) (lf 170428463505446) (lf 69825364418639) (lf 3162467)) (node (lf 46732801122323) (lf 105015642808479) (lf 57731273269289) (lf 100066161770526)) (node (lf 53328528793629) (lf 1695949) (lf 8523833403) (lf 138555109113976)) (node (lf 1532079) (lf 1761367) (lf 3227943) (lf 1532079))) (node (node (lf 13356032135) (lf 4094124083) (lf 140202699579551) (lf 3449251)) (node (lf 7822230220957885309074) (lf 112713432342661) (lf 1648386740299874350) (lf 100067638165556)) (node (lf 15100813457) (lf 6376005711) (lf 2089087) (lf 15100813457)) (node (lf 1433647) (lf 123709622509781) (lf 3359031) (lf 1433647))) (node (node (lf 92918464454789) (lf 11658900734477227884572) (lf 1013431976446263456) (lf 109960827043856)) (node (lf 1261025489527668744) (lf 118211393167559) (lf 2056439) (lf 138550679928886)) (node (lf 30239321546759) (lf 123709085573265) (lf 3195139) (lf 30239321546759)) (node (lf 1450033) (lf 136903761928345) (lf 3211591) (lf 1450033))) (node (node (lf 927837191354318991) (lf 69823216705591) (lf 13208364209916567371814) (lf 139648178307096)) (node (lf 981886983952621714) (lf 57729259970569) (lf 16712130791) (lf 123159664394326)) (node (lf 22542605918217) (lf 14430134419) (lf 3522833) (lf 22542605918217)) (node (lf 1482805) (lf 53332555767885) (lf 3490133) (lf 1482805))))) (node (node (node (node (lf 141838207991812) (lf 11363716796102272647188) (lf 68725718556701) (lf 3490135)) (node (lf 7674566190327676371080) (lf 12819325111) (lf 127008828350631) (lf 109961632350236)) (node (lf 846764701413228684) (lf 119310502125765) (lf 17114783927) (lf 139652339056726)) (node (lf 10920940892388331929636) (lf 12544200348022960848916) (lf 3490073) (lf 10920940892388331929636))) (node (node (lf 13221798021) (lf 1499305) (lf 140202833862875) (lf 3359079)) (node (lf 46732801155093) (lf 12819341473) (lf 136904835915977) (lf 136350046027806)) (node (lf 53328528744465) (lf 5436448837) (lf 16980598971) (lf 53328528744465)) (node (lf 4094009381) (lf 119311441748167) (lf 3244331) (lf 4094009381))) (node (node (lf 22541666164741) (lf 12819341499) (lf 53332690051105) (lf 3219847)) (node (lf 118207768879239) (lf 13758931077) (lf 131407076245678) (lf 126455917625396)) (node (lf 1315079681447600132) (lf 14966989007) (lf 1148555360443678942) (lf 1315079681447600132)) (node (lf 7449600047) (lf 123709622509721) (lf 3359035) (lf 7449600047))) (node (node (lf 86321394720901) (lf 12685058221) (lf 15906709701) (lf 92369177608216)) (node (lf 14563877015) (lf 127007083520135) (lf 2056371) (lf 126457259802696)) (node (lf 10847144907794660253702) (lf 941365585509941392) (lf 3326211) (lf 10847144907794660253702)) (node (lf 11879686313) (lf 1794139) (lf 3490121) (lf 11879686313)))) (node (node (node (lf 9798992004) (lf 12685058197) (lf 69825498701915) (lf 3277149)) (node (lf 10403111059) (lf 12819292319) (lf 8781695141208057757862) (lf 126454307012636)) (node (lf 52231030448159) (lf 8560226109437932765320) (lf 2039929) (lf 139653010145376)) (node (lf 11342766245) (lf 119311307530389) (lf 3178785) (lf 11342766245))) (node (node (lf 4764803079) (lf 1482905) (lf 123710025162911) (lf 3342703)) (node (lf 117108525670547) (lf 1613893) (lf 1117020816129196200) (lf 109962437656616)) (node (lf 10805829785) (lf 15906513101) (lf 68727731888189) (lf 10805829785)) (node (lf 15906250925) (lf 122609976533143) (lf 3522863) (lf 15906250925))) (node (node (lf 40133852274697) (lf 9224227824150620029082) (lf 123710025179345) (lf 3416479)) (node (lf 100615985488007) (lf 47834058006599) (lf 958515) (lf 139650057355316)) (node (lf 99517413499013) (lf 16040714439) (lf 1148553160883421374) (lf 99517413499013)) (node (lf 16040468655) (lf 136904298930389) (lf 3211583) (lf 16040468655))) (node (node (lf 918828892453707908) (lf 16980091053) (lf 129757943185572) (lf 116558433779736)) (node (lf 102815008792731) (lf 963883583378350214) (lf 8389599349) (lf 117661971955796)) (node (lf 127004935774343) (lf 5704933395) (lf 3514795) (lf 127004935774343)) (node (lf 3959857203) (lf 8255168603) (lf 3260747) (lf 3959857203)))) (node (node (node (lf 4630814725) (lf 1396149973036711974) (lf 69825498701903) (lf 3342687)) (node (lf 1220629) (lf 17114325151) (lf 1908841) (lf 139648446742556)) (node (lf 8191210140627843072142) (lf 745549) (lf 8389615707) (lf 2031736)) (node (lf 163831125229612) (lf 972894631594852500) (lf 3309861) (lf 163831125229612))) (node (node (lf 11208351879) (lf 2039961) (lf 140202699612375) (lf 3252619)) (node (lf 117108525670533) (lf 1459208065542299652) (lf 15906480301) (lf 1376296)) (node (lf 123705863938193) (lf 15906480269) (lf 139105000063164) (lf 123705863938193)) (node (lf 15906349229) (lf 9076770979996205891734) (lf 3424565) (lf 15906349229))) (node (node (lf 84122371432583) (lf 33538661785629) (lf 1013431976446263456) (lf 85771570872336)) (node (lf 6715326495144419672198) (lf 56629748359175) (lf 811059) (lf 126456051843126)) (node (lf 810742502202318980) (lf 53331750412361) (lf 8389599329) (lf 810742502202318980)) (node (lf 16040583343) (lf 136903762026649) (lf 3178821) (lf 16040583343))) (node (node (lf 96217938927759) (lf 139100905906333) (lf 57731273252903) (lf 1245208)) (node (lf 120409073868947) (lf 57729259987013) (lf 8389566517) (lf 136353669906516)) (node (lf 127005875298439) (lf 14698586323) (lf 3178765) (lf 127005875298439)) (node (lf 12550856883) (lf 1126021967331868826) (lf 3375445) (lf 12550856883)))) (node (node (node (lf 11074117765) (lf 12282388647) (lf 52232641437727) (lf 3195235)) (node (lf 29139004497941) (lf 140200551833775) (lf 66527500509225) (lf 109961766567966)) (node (lf 18144022437905) (lf 1794253) (lf 8255135803) (lf 139654620758136)) (node (lf 12483674284) (lf 1540282755446358086) (lf 3309863) (lf 12483674284))) (node (node (lf 7305658333200028598407) (lf 8254890043) (lf 140202699514015) (lf 3473785)) (node (lf 7822230218758660702340) (lf 14295834821) (lf 140203773452495) (lf 109963242962996)) (node (lf 1351717) (lf 6375989319) (lf 8523604031) (lf 1351717)) (node (lf 3288719399) (lf 119311441764553) (lf 3408183) (lf 3288719399))) (node (node (lf 110511187370117) (lf 12685107381) (lf 123709555343520) (lf 1179664)) (node (lf 153933775577108) (lf 127007486189767) (lf 2023651) (lf 139650191573046)) (node (lf 56628540153895) (lf 123709085556937) (lf 3227907) (lf 56628540153895)) (node (lf 26941055115281) (lf 8265118743802991411352) (lf 3293511) (lf 26941055115281))) (node (node (lf 927837191354310790) (lf 34638307647519) (lf 13208337187768711561254) (lf 86871887822876)) (node (lf 1286173) (lf 12101532530700077023300) (lf 16712130775) (lf 126458199326806)) (node (lf 57727112241189) (lf 981902380739747986) (lf 3490067) (lf 57727112241189)) (node (lf 33538661720085) (lf 68725987057749) (lf 3539285) (lf 33538661720085))))) (node (node (node (node (lf 1106053) (lf 11363716799950764670996) (lf 105181121531399715726917660) (lf 3539287)) (node (lf 7674638256168252833928) (lf 12819325087) (lf 131407143297191) (lf 116558702215196)) (node (lf 846763051944411276) (lf 119311039013063) (lf 16577781975) (lf 126458870415456)) (node (lf 10920940888539839889416) (lf 12544308438262509879316) (lf 3522841) (lf 10920940888539839889416))) (node (node (lf 7231862348606289805445) (lf 1499289) (lf 123710025195679) (lf 3457383)) (node (lf 46732801187861) (lf 1564833) (lf 16712016073) (lf 138549069316126)) (node (lf 10625756950164884652056) (lf 6241787981) (lf 17114816731) (lf 10625756950164884652056)) (node (lf 3020201997) (lf 122610110881991) (lf 3260715) (lf 3020201997))) (node (node (lf 40133852209157) (lf 12685107355) (lf 6510338081) (lf 3277179)) (node (lf 100615985488019) (lf 14295801989) (lf 139654017433774) (lf 1474612)) (node (lf 11611218085) (lf 16040730831) (lf 1148555360443678910) (lf 11611218085)) (node (lf 91277957943850287122137102) (lf 136903762043081) (lf 3178813) (lf 91277957943850287122137102))) (node (node (lf 112710479126669) (lf 12685058205) (lf 15906709669) (lf 98966247473176)) (node (lf 10404368998033204142098) (lf 127008023109831) (lf 1859795) (lf 1638472)) (node (lf 10847144912193109417990) (lf 1728595) (lf 3350935) (lf 10847144912193109417990)) (node (lf 11879686289) (lf 6376104027) (lf 3162443) (lf 11879686289)))) (node (node (node (lf 1409359877) (lf 12148056213) (lf 53332690001999) (lf 3342685)) (node (lf 12013756563) (lf 17114325175) (lf 9076843046387410583718) (lf 1277980)) (node (lf 7010483411371519295630) (lf 8560262138234951729288) (lf 206716307144808) (lf 1884262)) (node (lf 11879653543) (lf 119311307415701) (lf 3211553) (lf 11879653543))) (node (node (lf 4765048839) (lf 2039989) (lf 140202833862863) (lf 3482023)) (node (lf 117110136283283) (lf 46734412161093) (lf 1941613) (lf 116559507521576)) (node (lf 10805829777) (lf 14027432077) (lf 8389369917) (lf 10805829777)) (node (lf 12684992677) (lf 9076798002144061571270) (lf 3178801) (lf 12684992677))) (node (node (lf 40134926016521) (lf 1548349) (lf 123710025179297) (lf 3441021)) (node (lf 118208171532423) (lf 56630151028807) (lf 1007699) (lf 109963377180726)) (node (lf 12148121765) (lf 16040845519) (lf 8523849849) (lf 12148121765)) (node (lf 12819226791) (lf 123709622493337) (lf 3277119) (lf 12819226791))) (node (node (lf 9961593105864873598982) (lf 16980091037) (lf 127558517031076) (lf 117657945423896)) (node (lf 120407194837147) (lf 1035941177416278150) (lf 8121131093) (lf 123159530176596)) (node (lf 100617059360903) (lf 6107619411) (lf 3547567) (lf 100617059360903)) (node (lf 3557187603) (lf 14967070875) (lf 3293515) (lf 3557187603)))) (node (node (node (lf 10000343173) (lf 170428463505458) (lf 69825364451415) (lf 3514795)) (node (lf 29138736029715) (lf 105015911309471) (lf 66527500755017) (lf 92369580261406)) (node (lf 1318945) (lf 745551) (lf 8389615675) (lf 2064508)) (node (lf 1433773) (lf 117112082825364) (lf 3326245) (lf 1433773))) (node (node (lf 11208417415) (lf 1116992775226982552) (lf 140202699612319) (lf 3375481)) (node (lf 117110136283269) (lf 117111747322053) (lf 138554371571884) (lf 136350717116456)) (node (lf 15100813469) (lf 1062963875027648652) (lf 16980590780) (lf 15100813469)) (node (lf 15906218125) (lf 9076798002144061472918) (lf 3506485) (lf 15906218125))) (node (node (lf 110510650499207) (lf 68723570810925) (lf 123709958062240) (lf 86871082516496)) (node (lf 1253401) (lf 56630687948871) (lf 679987) (lf 1490998)) (node (lf 1368103) (lf 12396644407632502292496) (lf 3162371) (lf 1368103)) (node (lf 16040452239) (lf 136904298930377) (lf 3260741) (lf 16040452239))) (node (node (lf 113811198828687) (lf 1564735) (lf 56631493189671) (lf 136349643374616)) (node (lf 837756402579759250) (lf 40136939708425) (lf 7852433461) (lf 138552693194836)) (node (lf 819750800968704134) (lf 14295916691) (lf 3211535) (lf 819750800968704134)) (node (lf 12282388627) (lf 53332555817045) (lf 3391829) (lf 12282388627)))) (node (node (node (lf 13221601413) (lf 12819292327) (lf 69825364418591) (lf 3228003)) (node (lf 46731190542357) (lf 140200551833759) (lf 16712016103) (lf 123155906297886)) (node (lf 53328528793625) (lf 1794255) (lf 13946306041455445753914) (lf 139654889193596)) (node (lf 1417261) (lf 188022797295698) (lf 3457321) (lf 1417261))) (node (node (lf 1122313) (lf 4228341787) (lf 9371950412022486253726) (lf 3506553)) (node (lf 7822230220957885309060) (lf 117111478853765) (lf 140203773452463) (lf 116560312827956)) (node (lf 29140078370853) (lf 7449862223) (lf 69827243532351) (lf 29140078370853)) (node (lf 4228259887) (lf 136903762043093) (lf 3473719) (lf 4228259887))) (node (node (lf 7379454317793767399558) (lf 12685107357) (lf 23757373539) (lf 136349106503696)) (node (lf 153933305774088) (lf 113812943986823) (lf 2023635) (lf 116561655005256)) (node (lf 56627600613383) (lf 114912724066449) (lf 3252619) (lf 56627600613383)) (node (lf 1369121227842879504) (lf 9150562459341049888920) (lf 3342663) (lf 1369121227842879504))) (node (node (lf 82209907429028706310520840) (lf 69823216672815) (lf 13208364209916567142438) (lf 92369446043676)) (node (lf 51131384569883) (lf 12101532526851584983048) (lf 16712130743) (lf 1753174)) (node (lf 57727112241161) (lf 1744981) (lf 3375385) (lf 57727112241161)) (node (lf 11363464594523139899412) (lf 53332555767837) (lf 3359063) (lf 11363464594523139899412))))) (node (node (node (node (lf 1204357) (lf 12148170917) (lf 1826911) (lf 3178845)) (node (lf 10109185075051814354963) (lf 17114325179) (lf 9076870068535266394310) (lf 117658213859356)) (node (lf 846764701413179532) (lf 8560262142083443769540) (lf 16577781943) (lf 1835104)) (node (lf 10920940892388331929608) (lf 12544308434414017740820) (lf 3277083) (lf 10920940892388331929608))) (node (node (lf 1105927) (lf 2039991) (lf 123710025162959) (lf 3539303)) (node (lf 46732801122309) (lf 1548449) (lf 16712016041) (lf 98967321215016)) (node (lf 10625756950164884652048) (lf 6241755205) (lf 17114816699) (lf 10625756950164884652048)) (node (lf 4094009357) (lf 119311441649815) (lf 3309867) (lf 4094009357))) (node (node (lf 40134925950981) (lf 12819325107) (lf 6510321697) (lf 3309947)) (node (lf 118208171532435) (lf 954875284611965060) (lf 958563) (lf 136351522422836)) (node (lf 12148088997) (lf 14027448463) (lf 1148555360443547838) (lf 12148088997)) (node (lf 11879702695) (lf 119311441666201) (lf 3244349) (lf 11879702695))) (node (node (lf 918828891648401540) (lf 16980091061) (lf 15906414757) (lf 100065759117336)) (node (lf 10404369013426501156891) (lf 127007486173319) (lf 1728691) (lf 136352864600136)) (node (lf 127005338443943) (lf 5839167571) (lf 3416479) (lf 127005338443943)) (node (lf 1466419) (lf 8255152219) (lf 3195211) (lf 1466419)))) (node (node (node (lf 4630585349) (lf 846776247694688404) (lf 69825498701911) (lf 3211615)) (node (lf 14161240211) (lf 12819226783) (lf 9076870068535266164902) (lf 136349911810076)) (node (lf 8191210140627843104918) (lf 8560262142083443769480) (lf 136905708339416) (lf 136354877866086)) (node (lf 8560081976655523119240) (lf 118761551708356) (lf 3178789) (lf 8560081976655523119240))) (node (node (lf 10134560903) (lf 1384601) (lf 123710025097375) (lf 3359091)) (node (lf 117108257235077) (lf 46734143692805) (lf 16980484301) (lf 123156577386536)) (node (lf 15100813471) (lf 15906480325) (lf 114852565098911132447113276) (lf 15100813471)) (node (lf 11611185293) (lf 8191327264458147414166) (lf 3375413) (lf 11611185293))) (node (node (lf 40134926082057) (lf 33539064504349) (lf 123709622460577) (lf 3383707)) (node (lf 118209782210711) (lf 56630687899719) (lf 1007667) (lf 117659958689846)) (node (lf 11611185285) (lf 14966972559) (lf 8523849825) (lf 11611185285)) (node (lf 11745419407) (lf 136903762026697) (lf 3350935) (lf 11745419407))) (node (node (lf 87420906365063) (lf 103915996946589) (lf 129757540286628) (lf 123155503644696)) (node (lf 102814874558611) (lf 1646665) (lf 8121131061) (lf 126458065109076)) (node (lf 127005875364007) (lf 5839151123) (lf 3383707) (lf 127005875364007)) (node (lf 3959873587) (lf 14698569883) (lf 3342667) (lf 3959873587)))) (node (node (node (lf 13221568645) (lf 170427993702438) (lf 52232909938719) (lf 3539297)) (node (lf 46730922074131) (lf 140200551866551) (lf 66527500754985) (lf 98966650126366)) (node (lf 18144022470681) (lf 181425459019852) (lf 8523833435) (lf 2080894)) (node (lf 1532077) (lf 118761551593620) (lf 3211559) (lf 1532077))) (node (node (lf 13355901063) (lf 4228358203) (lf 140202699579599) (lf 3408249)) (node (lf 6641530511650192507012) (lf 13758963909) (lf 1957999) (lf 139649252048936)) (node (lf 15100813465) (lf 1695823) (lf 16980476092) (lf 15100813465)) (node (lf 8707709976289488437388) (lf 9076798001593970114710) (lf 3522869) (lf 8707709976289488437388))) (node (node (lf 110511187370119) (lf 68723570810909) (lf 123709957996704) (lf 92368640737296)) (node (lf 18143619751945) (lf 12027736546106405347334) (lf 13651140117477859147826) (lf 136351656640566)) (node (lf 30239724216359) (lf 123709085573321) (lf 3187075) (lf 30239724216359)) (node (lf 8781505959783715618958) (lf 123709622395033) (lf 3342661) (lf 8781505959783715618958))) (node (node (lf 927837190414786694) (lf 34638576148511) (lf 13208364209916567371846) (lf 138548666662936)) (node (lf 981886983818403986) (lf 57729259986953) (lf 17114800375) (lf 139652204838996)) (node (lf 1384489) (lf 14698602707) (lf 3244303) (lf 1384489)) (node (lf 837769598330101906) (lf 68725718605909) (lf 3424597) (lf 837769598330101906)))) (node (node (node (lf 11074183301) (lf 9076653868811560468630) (lf 105785658228184424664121374) (lf 3309923)) (node (lf 29138736029701) (lf 140200551768223) (lf 15638257865) (lf 126454441230366)) (node (lf 18143888220177) (lf 14631420108) (lf 17114833147) (lf 18143888220177)) (node (lf 3288703013) (lf 188022327492678) (lf 3522857) (lf 3288703013))) (node (node (lf 22541666164743) (lf 8254906427) (lf 1843297) (lf 3539321)) (node (lf 118207768879251) (lf 13490495621) (lf 131407143362735) (lf 117659824472116)) (node (lf 29139809902597) (lf 6375989263) (lf 69826438225983) (lf 29139809902597)) (node (lf 7449485359) (lf 123709622509769) (lf 3506487) (lf 7449485359))) (node (node (lf 7379454317793767399556) (lf 16980091067) (lf 1892579) (lf 85772107743256)) (node (lf 153933775577096) (lf 127008023060679) (lf 2056419) (lf 117661166649416)) (node (lf 56628540203047) (lf 123709085556881) (lf 3260675) (lf 56628540203047)) (node (lf 11879702697) (lf 9150593986187843141784) (lf 3408201) (lf 11879702697))) (node (node (lf 82209907429036952849072140) (lf 69823216672799) (lf 131407277777095) (lf 98966515908636)) (node (lf 720662262378037388) (lf 12101532530700077023240) (lf 17114783975) (lf 136353804124246)) (node (lf 26940786647049) (lf 51132995510293) (lf 3408153) (lf 26940786647049)) (node (lf 11363716799950764785700) (lf 68725718556749) (lf 3408215) (lf 11363716799950764785700))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7238fc2cf0735 0xa440cd472186ce 0xcc40334287850e 0x1c9620883a08e47) (w 0x7a427a80a30401 0x140421b83ac8e4f 0x1cae32785fc8e53 0x16fc23d84d3042d)) (q (w 0x180c2b4856b0c4a 0x12640ad83a10c02 0x193c2dc4569859e 0x854397c57d0e5b) (w 0x28c398c1e901b6 0x9f40ab82128e67 0x163c2d181410326 0x15542ad85570aba))) (q (q (w 0x13842a1458f8006 0x91407c473589ba 0x15f239bc0ff020e 0x1cee1ce87398e56) (w 0xe4239ec4d50739 0x85239fc53109c2 0x147c298474183d2 0x1d161b383848e87)) (q (w 0xe7a3a3c5010761 0x13741da474986ce 0x26c10043af875e 0x7d40f980f6876b) (w 0xa14147819a8e97 0xf4c1ec86dc850b 0x1b9c1e886f287a7 0x147c29a43d387a6)))) (q (q (q (w 0x17f432785f287b3 0x1c2409786a28e9b 0x8cc11786b48e9f 0x4dc095869c8ea3) (w 0x1d4e13383d88d3b 0x13b41cd874d070d 0x18bc26b475586ce 0x10c422a462f8ade)) (q (w 0x18e42d94757825e 0x189431686008b67 0x1d6632585f48c03 0x1aa23adc4a908d1) (w 0x12323aec225045e 0x16c4101475f85be 0x8c433a47618ace 0x17da3a8c7510cc6))) (q (q (w 0xad41c745f78c72 0x10a417083ae8c73 0x1d8e0f1819a85c3 0x7f23b2c1e90405) (w 0x1a9a0fec2050996 0x17b2102c22b045e 0x64c18b85a70c22 0x1da613385348ecf)) (q (w 0xe0e1c184c90711 0x16a21c4c24d0a69 0x18da2d4c1930aca 0xe423b5c5b10c96) (w 0xa4c089476d86e2 0x9c613885348edf 0xc3a3b8c5230335 0x16c2186c30d0652))))) (q (q (q (q (w 0x18542da47738c96 0xa5c0cd47758bf2 0x1dde27b850e852f 0x188a3bcc6150bf1) (w 0x14841f946238c9e 0x1df626a83868ef7 0x1dba2d3c5a70325 0x1b7a3b7c12f0862)) (q (w 0x7da36fc2e505b6 0x8c411681750332 0x16ce2d9864c8eff 0x143a3c0c2bb0725) (w 0xcac234478389f2 0x11b23c3c3290f0b 0xf3c28747898576 0x4ec2d881fc8f17))) (q (q (w 0x147c2a1478d8ace 0x13602686508f1f 0xc2d186330ab5 0x11b40d884b48ca3) (w 0x7a40ff479188d2 0xe6e207839a8f27 0x177e2fa864b0bbd 0x84a3cac4af08d5)) (q (w 0x9cc0cd479783d2 0x15942b1426184c2 0x158e0f984e884e7 0x16fc2b2c6150c05) (w 0x155c2e982b28f33 0x1e7618b85e50f37 0xe123cfc52109d1 0x1e8627a83fd014a)))) (q (q (q (w 0xf6c3d1c30308d9 0x73411881748f4b 0x1bf23d4c0390f4f 0x7a436a47ab86ce) (w 0x17e42b585b50406 0x11b409d87ab070a 0x17e605183fb09e2 0x17e43d5c22d0d89)) (q (w 0x143c1d283db0606 0x120c240843f09f2 0x152a2fcc37d0ce6 0xe427c85f90f4e) (w 0x143a2fcc227090a 0x143a3d3c54b074a 0xf3c37847ad877a 0x71c0c681748f5f))) (q (q (w 0xbac3d7850e831b 0x1ea43d8c54b0692 0x1ec23d4c3990072 0x13e41cc87a9043a) (w 0x17e424284810072 0x1ec63d686f08f53 0x1bf23d9c5270335 0x13e42fc87a90f62)) (q (w 0x1e6410b45f98902 0x1ec60f483a10f53 0x18542f147b5881e 0x1ede2a787168bc7) (w 0x19fa2c2c56d0b09 0x17dc32647b9813a 0x15742ad80028bef 0x15762fc87168ab7)))))) (q (q (q (q (q (w 0xaa22fcc1cd02e9 0x15720e3c1cd038e 0x12406f455d8a9e 0x167e2b6859e8c9b) (w 0x66a2e0c56d0b81 0x28c3b247bb82ce 0x15b62b685b68f7b 0x64a2dbc6510325)) (q (w 0x134c10945a38b46 0x1efe02782fc8ca3 0x66a2f4c5e9062d 0x12cc235425b84b6) (w 0x16c4325857e8f83 0x192e0d681528b63 0x11a401185370412 0x1c3bf42098316))) (q (q (w 0x13a410d820702a6 0x6c4257831f0a42 0xe8c0c580390412 0x120c24084f90a1e) (w 0x28c101418b85ca 0x9fc399420789ea 0x178631685e08413 0x28c3dc477f8b02)) (q (w 0x1f0e04681f68f73 0x83a3cac795063d 0x12c32b47c583ce 0x14843ca47c7809e) (w 0x1f26258846a8f2b 0x13a23e5c2df0dc9 0x120427c821b0f2a 0x143a10dc2e50906)))) (q (q (q (w 0x120427c821b0746 0x15bc2dc82168437 0x28c07083a38afa 0x44c35045b983d2) (w 0x1b142dc8115023a 0x1b54359804f045a 0x73c0aa83a5074e 0x86c01c8175039a)) (q (w 0x19cc0c582310f96 0x62e24084f90a1e 0xa10dc7590afd 0x43a2abc5570aaa) (w 0x9fc10c45b981d2 0x15740c587148f2b 0x159c2fa83848317 0xe7c39585ae8acf))) (q (q (w 0x17d627a83670f7a 0x15522cec62d0b39 0x1b622aac0030f36 0x17d616485f5044e) (w 0x10fc27c87a50a1d 0x62c1be84830902 0x1ce41cf479b8276 0x17d23d2c36701b6)) (q (w 0x1c0411686c90f36 0xe7a2fac6730316 0x1f2e0f4879b8f52 0xe143e6c21b01b5) (w 0x17d62ae85f48f9f 0xe6a3e8c51f0a89 0x9d410c439b86ce 0x1f5611686ca8fa7))))) (q (q (q (q (w 0x16fc10c82750fa2 0x1f2c1cf86030ad6 0x17e43e8456b86ce 0x8442b587030462) (w 0x89c367456b82aa 0x1b6c0e687d08bf3 0x15ac118822702ea 0x180e08a80da8ad7)) (q (w 0x1e84340826d038e 0x89c0ba86b90146 0x15f42f98231045a 0xd9c1cd85fd0ade) (w 0xe4242856b0bf2 0x71a1cdc2c909f2 0x1b122b7c26d0252 0x1bf40aa840f0f62))) (q (q (w 0x17d42b5839b045a 0xe427c82c90316 0xbaa0c5c673090a 0x16c4101439b879e) (w 0x1e3c20787168ad7 0x1b1417583490f62 0xe6416487af0daa 0x85a2fac6fd0a1e)) (q (w 0xef42fa45f983d2 0x8b411386f10a1e 0x120401c815509f2 0x11b22fac18b090a) (w 0x13541cf42c5858a 0x1db61de876c8bfb 0x17d40c5855d0de9 0x1c043da86d88317)))) (q (q (q (w 0x1ed615d838e8f5f 0x1f5e10080930729 0x24605580e90121 0x152c20882930d49) (w 0x1ebc36c871d0f62 0x1b24113870102aa 0x13e41a482e50aba 0x8b42fa84850592)) (q (w 0x143c3d6839a8157 0xe427c818b0156 0xec2055c2330902 0x73c03b40e986e2) (w 0x62e131825a80ef 0x1be43d8822d0d81 0x143c17583d50da2 0x1e9c2a584070692))) (q (q (w 0xb240aa8175039a 0xd9c3e541cd8072 0x13e411881cc84b7 0x73605584850902) (w 0xbac18184b308d1 0x1ecc1a4850f063e 0x1e9c2a2854b0a4a 0x13e40e6816f043a)) (q (w 0x121424184810072 0x1c0c12d86f6839b 0xb243c183c10796 0x55438586db0faa) (w 0x89c24080ab039a 0xb9416d83da839b 0xe7c2688476843b 0xc0e201874484b7))))))) (q (q (q (q (q (q (w 0x12321cdc4030709 0x120627c849d08be 0xeb2241c4bd0335 0x2a2aec3770842) (w 0x10a42a345f58192 0xe12352c509051a 0x196237bc7210e9a 0x66a381c04f0092)) (q (w 0x151a134c25d04d2 0x18041cf470b8862 0xbfc3bf80d88e3b 0x1d3625286cc81b3) (w 0x11ea3c1c34b0989 0x117c24447a789a2 0x1ec61ad845a8f5f 0x18922fbc5f70a5d))) (q (q (w 0x10ac22c46258c5a 0x1f2e21084548c5b 0x1f660aa82c90919 0x3a23edc72b0c69) (w 0x125c37140e98772 0xb3c37247dd8936 0x13fc24647df8dfa 0x1f8e15583008fc3)) (q (w 0xa3f2c32b08b5 0x10a41d7427384e6 0xa5e14d82968fcf 0xc0a14dc4290e8d) (w 0x101c22a430389d6 0x9ac12f819a8e8f 0x13d4052839a8fd3 0x1fb622f84868fd7)))) (q (q (q (w 0x14c237bc3670ded 0x126c37247ef88c6 0x1fce26f846e8fe3 0x13642a547f58a62) (w 0xe6c38a45498a92 0x74391454b8d1a 0x1de01980768e47 0x1f0a3d6c4fb0f59)) (q (w 0x13bc3b242498492 0xb861df82e08ecb 0xe6a3dec4f50f79 0x1584001439b89e2) (w 0x15662ac80028ac3 0x21a001c55f0005 0x16840c940878af6 0x64e2d281928abf))) (q (q (w 0x9020e2c5ab0389 0x179418b42418b86 0x16862f383168af7 0xc5a2d2c5eb062d) (w 0x17bc18b45ab8bda 0x170e30e845c862f 0x11722f2c62108b9 0x187c22e45e78c36)) (q (w 0x117630c845c8bd7 0x147226bc63109ad 0x192428e45ed8c8a 0x1476323851c8bdf) (w 0x160a120c64f0481 0x185404345838c2a 0x15e62e88578810f 0x157a0e2c5d10389))))) (q (q (q (q (w 0x19042bd455f8c82 0x1176320845c8af7 0x16822acc6430ab1 0x190c2f345a18c86) (w 0x164631985908ba3 0x170a2ccc6330b31 0x18a42ea45c38c66 0xe31480028bab)) (q (w 0x16920c9c6290325 0x18442ed45a58c52 0x158630885608bb7 0x16522d5c6110b55) (w 0x173c2c445958b9e 0x7b40f585b68b13 0x7ae0fe8201027e 0x16de0b485070919))) (q (q (w 0xc7a2e7c5c10429 0x1d022f3c423085a 0x1dac100461184fe 0x1aec16786c28c2b) (w 0xdbc168855a8c33 0x16aa30dc39d0742 0xe0a30ec41b082e 0x1886070861f8436)) (q (w 0x1dcc3ac877d0401 0x14d40d587708c53 0x147c2a346318a6e 0x7940f0819a8c67) (w 0x190e27083b28c83 0x191625b84070a85 0x18ea323c1f10429 0x1404319463b8b3a)))) (q (q (q (w 0x193e04b80da8c93 0xe143b5c4d50429 0x15fc2be87590e5a 0xa4c324477181b6) (w 0xcc4035477d8872 0x1f0e0ad847a80d7 0x85a16ec2dd0611 0xa4c15447f782b2)) (q (w 0x1fee02780de8ff3 0x8dc14081930b99 0x1ff613a82a88b9b 0x164a3ffc3bb0721) (w 0x200e0a188018ac2 0x201606380cd0015 0x1fe22fac0d10be9 0x157c2d647f98252))) (q (q (w 0x15ec2f841dd83ba 0x16b614e86328abf 0x1a422f8c13b0f89 0x18fa348c26704ca) (w 0x143406f87c58b0a 0x1ffe1b887fe900f 0x83c404c4e30a69 0xbfa406c2671017)) (q (w 0x5bc10f480f809e 0x16762ce81869023 0xec2409c12901f1 0x11ea40ac5090bea) (w 0xda41c0415d82ba 0x20660ad8184902f 0x17a2313c5c10c4d 0x1dc2205c4130816)))))) (q (q (q (q (q (w 0xb6418f4413813a 0x2076056800a9037 0x123424381d102e9 0xc3c00b8306903f) (w 0xc3e0e984c2802f 0x1312324c6490f1e 0x2741cd478f868a 0x208601e818e8737)) (q (w 0x1222411c4330759 0x13dc29c8487039a 0x20961a582ec839b 0x1162413c08b01f1) (w 0x20ae217882986ae 0xbb2416c2cb0bd1 0x1ac2417c3b10692 0x11b2418c6ab092a))) (q (q (w 0x1e9c38f483389b6 0x1e9e23383948e3f 0x2ae24380ab0911 0x12b424e845f08d1) (w 0xece1b883b2906b 0xf6241bc2bb072d 0x117c055483984da 0x11ea055c4f9093a)) (q (w 0xdc41c746018c02 0x20f627b86329077 0x20da41fc3c90f69 0x188c12d48378792) (w 0xd5c228425b8e56 0xe12421c4271083 0xe421f4c3e507d2 0x143a010c38f0042)))) (q (q (q (w 0x187c06d4845894a 0x211e09b84548c3f 0xe42424c09b01b5 0x1dd4100484b8796) (w 0x15240ea81128eeb 0x2136395839e83ab 0x213e2b683890e4d 0x2ce05982bd072d)) (q (w 0x13fc25d82db090d 0x214e03a811290a3 0x20a242ac42b08a9 0x10b42a44857884e) (w 0x216e052820090b3 0x18d242ec1b102a5 0x9b429b484d909a 0x2186136853490bf))) (q (q (w 0x14ca429c42f10a5 0x14ce258851f04d6 0x502431c2450a69 0x173c30248658b22) (w 0x219e1ac84588b9f 0x21a627d83bd0761 0x1d02435c4af0a6d 0x1274287486d8b82)) (q (w 0x21c609a845690df 0x21ce1d680370761 0x21d627d8371077a 0x131243bc4fb0a1d) (w 0x12342438171069a 0x33606683b690f3 0x54a437c4f910dd 0x118c287487b8966))))) (q (q (q (q (w 0x212c39f839709ba 0x150c18785468e7f 0xfb61f68454861f 0x212e1b883bb0c71) (w 0xfc629183f101ed 0x14d243ec49b0a19 0x218c07a487f84d6 0x1364270887290c7)) (q (w 0x1f963f285369103 0x114a441c1e90401 0x994080445386b6 0x10c422b4885826a) (w 0x22260da84b4910f 0x1e02445c4ed0a19 0x117c236488d86ea 0x1dee210877a911f))) (q (q (w 0xfce211852507e5 0x22461a183450a91 0x14c21f9c37307e5 0xcac449c38f09c2) (w 0x56c10b48958652 0x22660d984b4912f 0x14d244dc37710e5 0xbb41d6489d854e)) (q (w 0x20ee15d883a913f 0x11a21d8c3770761 0x2176272846d10ba 0x54a446c0a91119) (w 0xa7410f41af835e 0x28c06d429d8a06 0x228e39e82169143 0x121a3b1c1df0ec5)))) (q (q (q (w 0x141c2b148a589fe 0x9e413e87668ac7 0x22a61e5850e914f 0x16da455c02302a5) (w 0x29c13948ad88be 0xddc3bd48af8132 0x22c61ad831e8ef7 0x125438648b386ae)) (q (w 0x22de277850c916b 0x1cb445cc73d0429 0x90c0cd48bb8e56 0x90e29a85310366) (w 0x208a45ec1171091 0x22b2411c50106ee 0x1fdc0a048ad8942 0x169c2d185610b22))) (q (q (w 0x85c016839e917f 0x18fc31a85c10e56 0x36c3e2850c9183 0x23163e280e09187) (w 0x3823d7c16f0f5d 0x10a431948c78092 0x189423c48c98a02 0x5343e446258b7a)) (q (w 0x2336264839c9197 0x207a3e8c4ff0fa1 0x101c2a4487990f2 0xfec3a248cf896e) (w 0x234e27f854691a3 0xbaa46ac11f01c1 0x16de2db84890696 0x143a46bc3cf0eed)))))))) (q (q (q (q (q (q (q (w 0x13841ca48d987aa 0x23761a1845a91b7 0x1eba46fc137108e 0x24c1c847af8a0e) (w 0x211a470c3bd06e2 0xccc44448e38852 0x21a61b888689113 0x22321ddc3bb1075)) (q (w 0x13dc2a3483b87a2 0x210e1df8842911b 0x1922314c4f50c51 0x1402f46498a02) (w 0x1c05e405d80ba 0x136c247405f8172 0xfe418b40b98916 0x13843d340bd87ea))) (q (q (w 0xfd629a85371016 0x19a21fcc7dd1061 0x18da026c703009a 0x22da245c8b70c52) (w 0x18ba247c4ef0c2a 0x148413846158bca 0xcbe19785368e07 0x1e9e396872b1145)) (q (w 0x16b23eec36108b5 0x1ce439045ad8a06 0x194423c473981b6 0x11da0dfc1bf037a) (w 0x153438b4651859e 0x147c469480b8e2a 0x1684307841e9063 0x234e167839e8c1f)))) (q (q (q (w 0x85a40ec0b51039 0x67c0a148e583e2 0x28c04b880291cf 0x61406e819f0142) (w 0x222a401c04f030e 0x1c523edc7210fb6 0x120c24848e98aa6 0x237422a448389fe)) (q (w 0x140421483b691bb 0x23b61dc838e91d7 0xeba385c2930e15 0x1572477c0350072) (w 0xe72478c50505be 0x177416b48f3882e 0xac05085dd84e6 0x23d632780df01b6))) (q (q (w 0x156405082b1070d 0xb416b85d90b42 0x23d408582190c8e 0x16143ac872b073e) (w 0x18dc31a84170b82 0xd9c44587db0c7e 0x166c0b142b189da 0x21da2ecc5610b43)) (q (w 0x155c2b84877894a 0x200640081408ae3 0x23d627b84f90e21 0xc5a47bc09d0e71) (w 0x134c23c48f984e6 0x1704311821711f7 0x82247ec63f0c6a 0x1a0c37486dd022e))))) (q (q (q (q (w 0x23fe36686bb0d36 0x19ee08d811f0cf5 0x1a16051809b0d09 0x240609b83c308b5) (w 0x6d60da81b3020d 0xb3c16888af0bc9 0x5ac174848c9207 0x10242f4416b8a0a)) (q (w 0xab447c4409881a 0xe5c00a8308920b 0x170c2f44015857a 0x33617480cc857b) (w 0x170e286863b030d 0x86231dc15b0f2d 0x46c06f490782b6 0x242e05180dc9213))) (q (q (w 0x1942486c58501b9 0x160c45e465189a6 0x244627f8544921f 0x1f8a489c12f0225) (w 0x17f410b4915809e 0x11ac45584688bfb 0xd601a81749157 0x18fc2e0876b073d)) (q (w 0x23b23b5c6350e56 0xdc401048ed86e2 0x102e2ad840a922f 0x14238fc2cf0e3d) (w 0x16442d140518ae2 0x1cac311871e8ae3 0x1c7e09d81fc8b23 0xe8248cc01f02a5)))) (q (q (q (w 0x157c1aa491b881e 0x7d4062809086ab 0x28c245409186ea 0x7d60278300818b) (w 0x122e2d181590ab5 0x17f22afc15b1145 0xf722fec02b0052 0x228e22b845506c2)) (q (w 0x58a073c23d01cd 0x21942d1423d8b2e 0x247601f80dc90cb 0xe0248fc02d030d) (w 0xf9440b49218aaa 0x205e2eb83170566 0x1012491c3e70c5d 0x10122d2c5a50c16))) (q (q (w 0xfc48f4925862a 0x59248fc273073e 0x6ee0c281890376 0xfc1cf802d0309) (w 0x20c61498830830b 0x592493c3d90e2d 0x239c0a181870322 0x10c3ce41438376)) (q (w 0xe7c06e833b009e 0xe141c383e9064e 0x18fc2c2836709da 0x18d439586370eb2) (w 0x1b520b2c7db1116 0x239c0c249298442 0x16562ca891f04e6 0x37a28ec51d0c5d)))))) (q (q (q (q (q (w 0x22cc22b48e7888a 0x1b3436c87030252 0x247e34c86810da2 0x101c18b83ff0442) (w 0xd9c0fc872b0b2a 0x1534202492b87ca 0x17c40c2492d8c1a 0x1cac31f859f1182)) (q (w 0x14fc47d41858c6a 0x17740ad8219042e 0xffc34885f1830a 0x188c2e0892b125a) (w 0xe7c19d83e5083e 0x18d439585950c26 0x7e4445863f0b3e 0xc9449648fb86ce))) (q (q (w 0xf9420f88fb03ea 0x24c31e85e306fe 0x184c1cf833b013a 0x1cac05080970b2a) (w 0x222c31f859f0c6a 0x247a47dc36703f2 0x1a442f88221080e 0xacc189841f0a9a)) (q (w 0xe7c19d86230b82 0x1cac2ca86130bae 0x7e431f859f0c6a 0x222c31b87590702) (w 0xc5a2f8c4ed06ce 0x69403e491f882a 0x7bc2d381db0312 0x247c20f83eb0c5e)))) (q (q (q (w 0x49c0a1815700da 0x15d42c685970b26 0x17942ac85611006 0xab417882d101be) (w 0xe042f8804f059e 0x1d642bc858511f6 0xcec04e80930c6e 0x13b42ca8613073e)) (q (w 0x18d439580a1012e 0x7e4445863f0b3e 0x1d4c36d407d86ce 0x12e423c41278db2) (w 0x241c10b827b09a6 0x49c0a1c2b102b6 0x170418b83ff0442 0x167c2ca862b0c46))) (q (q (w 0x1cac47981f90c7e 0x49e1b3888b0c6a 0x7d42ad83250bd1 0x178c1bf812705a2) (w 0xe7c04b80a10c7a 0x222c31a872b11e6 0x50c494412786ce 0x165431586230b82)) (q (w 0x18fc2cf86350e56 0x50e1b3888b03f2 0x50c0d2c2ad062d 0x107447981270702) (w 0xcec31b875900fa 0x25c2768595073e 0x167c31a872b0142 0xd9c0fc888b0c7e))))) (q (q (q (q (w 0x11e40e1828080fb 0x86410b84d303de 0x15642ee85cb02b6 0x17043488929030a) (w 0x1cac1cf86230c7e 0x49e04985530c6a 0x1044093804f11cd 0xe7c19d807d081e)) (q (w 0x59404e80a1012e 0x18d42c2872b0fb6 0x1f61b3888b0c7e 0xcec00782f50f39) (w 0x1c841f4839f01ba 0xd9c1c28387064e 0x1614093c4ed001f 0x1cac31b87590c7e))) (q (q (w 0x59644581438c6a 0x172203ec07d0d65 0xa720c2c2590326 0xc7a0c9c70b09c6) (w 0x12bc29083dd06ae 0x9b429a845708aa 0x1b120edc13510be 0x1f40b281f58146)) (q (w 0x28402180dc80fb 0xa063f2836282cb 0x136431881c7043d 0x23e20e3c5350552) (w 0x1b1214ec2af0596 0x117c3f042b18456 0x8ec3174479893e 0x1b9423c870c8b1b)))) (q (q (q (w 0x34008818888f3 0x240c28b862e801b 0x2641b382ad053a 0x71e40481c68023) (w 0x1a3228bc2250da9 0x1fc028459384da 0x6840d3818900a3 0x1b409e81ff00ff)) (q (w 0x18ec13e82790b46 0xacc18883230bba 0x15dc45785d70022 0x7a404c80a70ab6) (w 0x7a409e858e8023 0x175416582b2834f 0x1014303860b0af6 0xb3c15e4577864e))) (q (q (w 0xb5422e42bd8596 0xaf4159879d0ba6 0xc9c2bb852b0c5e 0xaf42d5851c85ab) (w 0x9b4340445d8596 0xffc1fb85e88a3b 0x145e28b86728af7 0x61a2cac3111249)) (q (w 0x17ac491405180a2 0xe141c38327053a 0xb3c276836703d2 0x1e5c0bc83008b47) (w 0xe1c19385548b57 0x16544904555870a 0x8ec2f745c98622 0xf622e9c3e70b97))))))) (q (q (q (q (q (q (w 0x9b415445d58fd2 0x29c09f87648bd3 0xc9411f85aa8be3 0xdfc1f384050bde) (w 0x61a192c0a50c1a 0x22fc0ab8797037a 0xbd415683170a36 0xd9c09e83250702)) (q (w 0x6220c3c2cb03d2 0x9641c081a105ea 0x61c0ff823b0ba6 0x61e05281e906ce) (w 0x15ec28981a50701 0x7a4481862f030e 0x61e16585c706ce 0x626139860d0b91))) (q (q (w 0x8020d0c2250ce5 0xa740f6845d0b1a 0x1b120d2c367057a 0xb440d242bd8ed2) (w 0xbd638f87f4834b 0xe7c15682d10539 0xa7620b809906ce 0x6ba192c07d0a2d)) (q (w 0xf9e23781af8036 0x1016281828d0c65 0x6963ce81a5073d 0x117609e825303f9) (w 0x17aa289c577073d 0x55c317833d08fa 0x22fc2f685a3062e 0x15842aa8273034e)))) (q (q (q (w 0x93c07e80870006 0x17c431185c10c7a 0x8041f488c10c6a 0xe141c3832703d2) (w 0x18dc3ac836709da 0x18fc2b68765027a 0x103c0d2424f9116 0xc9c1278513081a)) (q (w 0x1d641c2838707d2 0x15b42f8872b0c6e 0x222c27686350c7e 0x56c2ee41a586ce) (w 0x144e1cf8217049f 0x7a41b3841b053a 0x70c25c429d8132 0x17ac0ad863b08fa))) (q (q (w 0xfac40b862f1206 0x7a431183150626 0x17ba0e1c62b06ce 0x11f42f2862f047e) (w 0xc4e0f486230f2e 0x17940ff85cb0c5d 0xbfc189815b02f2 0xcec19c833d0312)) (q (w 0x70c30981e9083e 0x2642b088af014a 0x6263958367053a 0x163c13c85190481) (w 0x9060f4813d03f6 0x56c31d853f08f9 0x644036807e8627 0x1794317823b04b2))))) (q (q (q (q (w 0xc8c12081ff0626 0x10640728317055a 0x4940c48011082a 0x7a4311872b053a) (w 0x162c45780a506ce 0xc2c385570b8a 0xe04c85590aea 0xe7c10b8187049d)) (q (w 0x22bc0f4872b06ce 0x1852008c0990ab6 0x85c10a815b0a7a 0xe042ca801100db) (w 0x15e42cf85c10006 0x18f42f186370eb2 0x183405284ed0c6a 0x17c43ed81a5115e))) (q (q (w 0x7a4460863f0ada 0x1f419283671116 0xe0415685128007 0xc2068409017a) (w 0x69404c88af0ab6 0x18dc3ac85c10fb6 0x18fc2b685f10e56 0x7a446084ed0c6a)) (q (w 0xe19283671116 0x46281828d0a8d 0x8041fd82d5073d 0x1cac1c2838707d2) (w 0x17c431b87590fd6 0x13b431a863f0ada 0x1fe1b3888b03d2 0x14205ec15b08f9)))) (q (q (q (w 0x22fc0ab8797037a 0x15cc0f4813d00c2 0x14ac0ff40518aae 0x1794317851500a2) (w 0x106c17d8125017a 0xcec19c833f067a 0xfec1bf83ff0af6 0x188c2bc859f0b82)) (q (w 0x1d643f5863d0bc6 0x22bc27686350c6e 0x2642ab858b0ab6 0xd9c0f488c100fe) (w 0x222c31f856d0be2 0x1d642e081c280a3 0x15b42f880990ac2 0x1fc457854d0c7e))) (q (q (w 0xd9c31a81e91182 0x186445863709da 0x3963098553083d 0x1c5c2a384ff0e19) (w 0x5e445f81c504ea 0x101c0ff813d02fe 0xcfc0f4856d0b82 0x6f40c14125867a)) (q (w 0x9542d381570f2e 0x144428a812503f6 0xbfc05e85e50c5e 0xcec19c833d0566) (w 0xa7403080e50622 0x175c2a680510702 0x1fc04c88af0ac2 0x167c2e087db00fa)))))) (q (q (q (q (q (w 0x18f42f186230e56 0x17c431b87590006 0x13b431a863f0ada 0xd9c44581e91182) (w 0xac43394003864a 0x186168839e80a3 0x1fe36584050d71 0x54a072c4df08d1)) (q (w 0x147c15e41258962 0xd9c426888a82ff 0x1b2c41886c28307 0x1f402841878d2e) (w 0x1982001c1770006 0x62634e866f025e 0x229c3b382770c1d 0x61e0c386c88323))) (q (q (w 0x1f6001807d0cc5 0x23020d2c1290d19 0xce417d41bd83d2 0x6f445741c38676) (w 0x7ee114807c838b 0x7ec0fac1f50ce5 0x18dc45b86c48477 0x7ec11d83850eb2)) (q (w 0x1aca11dc4ed06ce 0xa1c2a342418006 0x8ec1178240849f 0x906436863e8477) (w 0x71212cc2290d89 0x128444741c586ce 0xace23a8162853b 0xb4633780a30d81)))) (q (q (q (w 0x19920eac29f03a9 0xa7e3dc865f014a 0x8ea16ac4b70a91 0x17f413942ff8882) (w 0x36c06f864f0142 0x156c050800e8623 0x42c3238219005a 0x16143ac872b0622)) (q (w 0x18fc31b86350b82 0xc4627681831116 0x7ee0fd80030409 0x15ec18b83110c1d) (w 0x8ec1f283fb07fe 0x1b120c1c1830676 0x39c04341fb83f6 0xe1c009855b0c8e))) (q (q (w 0x6f40f481c50406 0x170431e84ed06ce 0x18dc3ac863f0ada 0x50c45b40e78b12) (w 0x7e417f866f05a2 0x3ac0cd414383f6 0x184c4578386840b 0xf94307841f064e)) (q (w 0x1834073860885a3 0xf9427682d10b2a 0x18dc3ac8367037a 0xbfc11786ae81cf) (w 0x199a0a1c0030286 0x1cac00742ff8446 0x18dc31a85850eb2 0x13b405188b70c7e))))) (q (q (q (q (w 0x1f603e82ff03f6 0x230a17fc12f0d31 0xc3ae4311822e 0xac168407d80fa) (w 0x1d640e1830105f6 0xae31e85e30c6e 0xac1bf852d0401 0x1682015c63f0ada)) (q (w 0x187410b88d304f6 0xd44355802b0e82 0xc22a845707ae 0x7a41b381bd087e) (w 0x18d4395863f0b82 0x4dc1ff84ed0a1a 0x7ec03e81830ce6 0xae0a184070476))) (q (q (w 0x60c0e1c22f0ce5 0x18ba015c02b00fa 0x15642f785970566 0xe1c0538099038a) (w 0xe7c13d8277064e 0x106c3a085a5042e 0xf94001802b01ce 0x6f40a1843f0476)) (q (w 0x18fc2e081e906ce 0x18d439586370eb2 0x7ec276807d0a1a 0x94c04388008057) (w 0x8041c3801301fa 0x1d6401580a50eca 0x18fc31b863d0ada 0x1f428681bd03d2)))) (q (q (q (w 0xc276836703f6 0xa540cd40038476 0xc3ed402b8532 0x21e00985548007) (w 0x19ca04cc1ad0a6d 0xc7a053c68d013a 0x21c0fe40e786be 0x3f6141819a810f)) (q (w 0x58a0a1c09d0605 0xbfc36841638382 0x3f614480fc8307 0x9ca0d6c2af1209) (w 0x19ca0dec0970142 0x154438341c58146 0xa0e11186d48477 0x14ec10a42898d66))) (q (q (w 0x18fc2e0829583d2 0x1f40fd84ed0a1a 0x8bc35940038006 0x1f6a0fdc67300fb) (w 0x95c2fb40038006 0x1692159c7eb0806 0x5143e442d1864e 0xd9c3e6838685f7)) (q (w 0xc0e300839e85ff 0x3a189c435063d 0x16fc3ac85830aca 0x174411e43158b76) (w 0xc8e258819a847b 0x1812192c02d0bb9 0xfec3e74339921a 0xa4c446433d89e2))))))))) (q (q (q (q (q (q (q (q (w 0x1c3a1bfc697067f 0x74c12140b98172 0x90e21d831283a7 0xdfa189c54f0e29) (w 0x1d021bfc4070822 0x1cf410043e5862a 0x160c3bc800e87d3 0x3e2d785b50e56)) (q (w 0xcec19243eb8e4e 0xd9c1cf8721042e 0x28c27a83ea864b 0x10260e085cc87d7) (w 0x1972206c1770ea1 0x4bc22a44158236 0x17ec085886c8833 0xd9c1c286f70f9e))) (q (q (w 0xc7a20fc0a309ea 0xc389443b8846 0x11d62d887268883 0xc2e01e82c90615) (w 0x85c0e081a30b99 0x144e2e787208973 0x18c228ac425063d 0x106c168451783be)) (q (w 0x21c31442d1882e 0x14c2043c7730eb2 0x39625782b701ca 0x1c6a043c4f5010d) (w 0x105e203840f0b5a 0x1c9a28cc52110c1 0x183c453851b84a6 0x15fc193833b0ee6)))) (q (q (q (w 0xbfc3d287330f9e 0x1464347811f1142 0xd6c1ab831f07c6 0x228c22b83dd0cba) (w 0xd9c1cc837d08aa 0x101c05180d509ea 0x426384812f0212 0xb44451841505fd)) (q (w 0xe641be80fb026a 0xb46203870901aa 0x9ec3b9851b0b4d 0x1ccc2bf861d04ee) (w 0x1a3c08b88bd0802 0x424351841f05a2 0x426051852909ea 0x1a8a0c2c1a30309))) (q (q (w 0x1f3a168c411082e 0x16ea193c3fd0242 0x9341ec43578ace 0xbfe15582fe8803) (w 0xd9c1ce884f0c09 0x1d042218356882b 0x101c2a382750e66 0xd9c28f84f7082a)) (q (w 0x151a1abc0a309ea 0x69a0e9c54303a6 0x1ea41ce41a7827e 0x1cac3a3839c882f) (w 0x19ca20fc3670b5e 0xb243cd44438466 0x1466244848702aa 0x136427e851d0a69))))) (q (q (q (q (w 0x14ae29982868a37 0x18ca29ec4bd0a89 0x14fe28f8545069a 0x103c39c84470ded) (w 0x1932223c0a309ea 0x47439c45438246 0x110c22386c48aa7 0x19041544447845a)) (q (w 0x48e09188c68aaf 0xf9605184f507c9 0x93415481cb0c61 0xfac28c8275022a) (w 0x1b440f483e50e72 0x37228cc0a306ce 0x18143de858502f2 0x7a4390800f082e))) (q (q (w 0x156605184f506ce 0x13c2adc3390e41 0xf542ac86cd0146 0x1466287845f0a32) (w 0x55409d87a30901 0xc5400782170f7a 0x13d41ea86d103d2 0x15f22b0c45f0146)) (q (w 0x5e42d480dd00da 0x9f410b87bd027a 0xf9418a800f04f2 0x28c27a836703d2) (w 0x121c0e8878e80db 0xe7c16484570902 0xd9c06e857d0e56 0x5e622f80a30a72)))) (q (q (q (w 0x1b43668183009e 0x101c20e856107b6 0xe641be850f0a32 0x135a1edc49d01aa) (w 0x1594014827d047a 0x156c20b85130a22 0x13d41b384150e42 0x2362014c1e90146)) (q (w 0x68c432423d8946 0x1ef4022827904fa 0x3c24e81790e82 0x8f435583eb062a) (w 0x101c20e8695025e 0xf6c35786a90052 0x89c23880a309ea 0x1b603685588053))) (q (q (w 0x60c22a41798da2 0x9f61ea8844847b 0xce446943db82f2 0x1056366804f0673) (w 0xd9c1ed806d0da6 0x155a1edc0290146 0x1d0432b852304ea 0xc540258535022a)) (q (w 0xfac19c87a5049a 0x1aa413e86ab059e 0xd9c1ed86b10d5e 0x89c01480a309ea) (w 0x8b435340298f56 0x8c422380288673 0x20ac34c40298886 0x145411e43db8306)))))) (q (q (q (q (q (w 0x1ce211ec69907b6 0x105e20e83db822e 0x105211ec7b10479 0x105603680a306ce) (w 0x10540c183d50479 0x1b428d86d3082e 0xa427e84f902f2 0x1b622180a3088e)) (q (w 0x1b4354838907d5 0x13f426c84430462 0x9fc28940298052 0xa43d5406d883a) (w 0x5e620885528053 0x1ef40ab813d0b99 0x3c10b821507d6 0x13d40f48179062a))) (q (q (w 0x11740f541838146 0xf64193851c83d7 0x28c27a83670db6 0x110c01482270306) (w 0xd5c11386a88307 0x110c11881830d6e 0x147c3ea41838052 0x9b413387b8847b)) (q (w 0xd5e11e8534864f 0xdfc39c4327864e 0x19fc365823d0242 0xc9c1ab826d04ce) (w 0x60e0c180290886 0x1e9211ec2270d71 0x1734240810b0592 0x5540ad81570e22)))) (q (q (q (w 0x1ef410b8633027a 0x15640078315080e 0x7a41f2827507d6 0x110c05184f50052) (w 0xd5e11386da864f 0x1c2c20383db0d31 0xa84368851d0c66 0xf64150c51f044e)) (q (w 0x110c051832706ae 0x23da193c1830052 0x19fc3198117080e 0x1c2c43082870d2e) (w 0x14cc116851f0d82 0x60c01484430faa 0xc5410b4327864e 0xdfe27a835783d2))) (q (q (w 0x2184349809d0faa 0x13f447a86db02b6 0x110c19384d909ee 0x1c9c15043278052) (w 0x15fc3b983d9049a 0x19f404e811701b6 0x13dc385869510c2 0x1adc19c86af0a3e)) (q (w 0x8c40148183064e 0x12bc29840298886 0xa86051837e8307 0x1ef20d3c1a70405) (w 0x13d4150800f02f6 0x11020bdc6d50146 0x12f42ea42038052 0xa8629982870fa2))))) (q (q (q (q (w 0x11b2036c1e900d9 0x1c4a092c469024a 0x54423643278052 0x1fa415442bf857e) (w 0xdfe28b82a88673 0xc7c1c4c5210a69 0x1a843d8882b07b7 0x1b54383806d07ae)) (q (w 0x10563f886aa87cb 0x4dc0c4806d0da1 0x19cc2a8822507ca 0x1b61018327082a) (w 0xf5c0f4841f0401 0x89415387070daa 0x294126841509da 0x1b4136868d0aa2))) (q (q (w 0x8bc33983270406 0x12f43e8406d8ce6 0x1c5c0c4c52b0fd2 0x12f424443e5924e) (w 0x107e1f2870c882b 0x7ea028c05100da 0xc9c10180510936 0xc24b81fa80a3)) (q (w 0x1a8a028c051064e 0x4d4094870902f2 0x18c40e587ae80db 0x17ec2c2812282f3) (w 0x1d3c09687a10cba 0x1b434784170d46 0x422036c0a306ce 0x9d41bf4109881e)))) (q (q (q (w 0x48e39c8513022a 0x88c36b81e90212 0x78431841098146 0x88c1f586d6825b) (w 0x131c31282168397 0x9340e541e18996 0xa413386c700a2 0x81c0f685548397)) (q (w 0xfc0c0856d0eb2 0x156c30285ff0086 0xc27683670e42 0xb6c43c41818146) (w 0x9c407284d9063e 0x117c346870303b6 0x125c0bb84930e1a 0x154438387f10442))) (q (q (w 0xc1cc837d0a72 0x1b1406a809d124e 0x239449440e58302 0x5f42e087590aaa) (w 0x18142ff8043007e 0x13b41b387210ab6 0x39400181810d8a 0x1c1c0ed868c807f)) (q (w 0xa2c0bc82a88087 0x1c1c0bd86a1025e 0x1c341f2841d081e 0xfc00184970926) (w 0x5e60e4863081cb 0x44c04583f10ed1 0x10c07d81790222 0x232c09782850552))))))) (q (q (q (q (q (q (w 0xdf438686a108be 0x125c24980d50732 0x107407286c5080e 0xc01f840f0e0e) (w 0x39629586328087 0x10c386871709fe 0xc24b803f080e 0x10e0c086c4807f)) (q (w 0x115c22a83050919 0x4bc36a850702de 0x1a84383845f07d6 0x1fa412684930e1a) (w 0x9b413387b9082e 0x103c36280030b26 0x1fc420f8043080e 0xc24b803f04ce))) (q (q (w 0x1b540f48122807f 0xfc05186b30446 0x8a435940438d8a 0x10e01f804301f7) (w 0x1b6a091c1150ff9 0xa520bcc22307b2 0x7d4362817b862a 0x1acc11186d50452)) (q (w 0x10c01f84ed01aa 0x1ef425c87408087 0x13b4007831507d6 0xa720c0c18703d2) (w 0x1d0409d810b05fe 0x13b436587110f7a 0x3c18a818107b2 0x14420384ed0a52)))) (q (q (q (w 0xc9c0218926801f 0x1b12021c02900a2 0x16c40fe418187d6 0x1acc0c08282830f) (w 0xfe01f8267049a 0x1cac2c18779024d 0x49e39385af0b6a 0x144193803f0085)) (q (w 0x1154384403f8052 0xbbc1ee8407081e 0x156c06a839906fa 0x28c01f804f00da) (w 0x10e02880290d8e 0x14401481cb0211 0xa436380430d6a 0xbe417b87548053))) (q (q (w 0x5ec021c0030ab6 0xa22036c4ed0146 0x1b1403680030936 0xa601f80510052) (w 0xc9c001849b01f5 0x10a014c03f0052 0x125436280a3001e 0xc9c001849b0d66)) (q (w 0x5e4028803f0052 0xfc24d80290d66 0x49a007c3270006 0x93414180298146) (w 0x1acc02886c5001e 0xc9c001803f0936 0xc24d86b30452 0x1052007c03f064e))))) (q (q (q (q (w 0xfe27f819b0f76 0x10e45581a908d5 0xc8a028c2430b59 0x137c455406d8a46) (w 0x1b429b40fb8a62 0x492036c2610a6a 0x49e0028109858e 0x26625880990f91)) (q (w 0xdea0bcc13d03fd 0x1aa047c08f07de 0xefc478406b803a 0x6061dc891682f7) (w 0x23ca0d4c4ef1105 0x13bc43e41cb86da 0x7ee27982b283b7 0xc420afc15f037d))) (q (q (w 0x13c06e41bf8136 0x81e26c850e8407 0x1962121c4990e19 0x138c10f426186b2) (w 0x189c23d427189b2 0xa7621188b2852b 0x1e6a159c42d1051 0x73216dc30309a6)) (q (w 0x73622f849d0976 0x1a2a17fc35908ad 0x1aca181c671013a 0x1fc43594305892e) (w 0xc8e26f85348623 0xc7a193c73b01b5 0x7c1cb43e586e6 0x4b609682a887d7)))) (q (q (q (w 0x66a1f7c36d0ecd 0x4fc0dd43f182de 0x6ee1e487dc827f 0x105622f849f0f11) (w 0x105e0b485070b6d 0xb1220fc4af0e85 0x22a2162c45f0292 0x814088442d89f2)) (q (w 0x8161a2834303ae 0xe74264836f034d 0x85c0ac840f04f2 0x128c3c5415983d2) (w 0xb0418f41a789f2 0x1c8c07e812c84f3 0x4b61368107036a 0x236a0dac3650739))) (q (q (w 0x4d442f8535025a 0xa84349412d84da 0x1a2441b86828883 0xdbe1b7839c888f) (w 0x20222ec06f0105 0x15c16e407180e2 0x13743c080af0016 0x20ec15d88910a7e)) (q (w 0xe3c25783e48103 0x14ac15d80810e86 0xb762af86d48103 0x225a23dc373071d) (w 0x14fa251c6d503d2 0xa8438644b98a56 0x1c4c2a887168997 0x1446054800a89fb)))))) (q (q (q (q (q (w 0x144e05e88cf0b21 0x14ac11286d502b6 0x76c31a8623059e 0x8bc35983110996) (w 0x13f404087130dca 0x132e0ad87a68103 0x7a40ad83a301b5 0x11cc10b82828a2b)) (q (w 0x1cb439587250e7a 0x22f40df857d060a 0x1c3433984ef0822 0x85c1298408837f) (w 0x1dcc39681a90e82 0x7a406d857f0afa 0x107c02842538136 0x6fc35082530daa))) (q (q (w 0x20e434681210a72 0x1c4c15080518ce6 0x6a2040c4fd0102 0x8020dfc0db0b62) (w 0x15f43b9872b119a 0x48404d80db0afe 0x1324100425383d2 0x1dcc395839d0e7a)) (q (w 0x22f428bc57f0afa 0x154e33a85198136 0x26c28bc51701b5 0x90612088b68aab) (w 0x46420885550ce9 0x93441c868f0d46 0x16fa08cc3d9045e 0x20ca2abc741121e)))) (q (q (q (w 0xaec319857f0f1a 0x94c20380db0952 0xa4c12682230dae 0x1a3c20681210136) (w 0x8bc1ef83d91072 0x20421f83990232 0x8942b486d68233 0x9342a983d387a6)) (q (w 0x1452206c6b5001e 0x10341ec44a98136 0x1a8c20882a10e1e 0x46441c868f0102) (w 0x26c0908516881b 0xf4c126868f0cea 0x1ad441c8081001e 0x7521e9c70f0232))) (q (q (w 0x12a433a812b01c6 0x101c16884450dae 0x1a3c04087e907a6 0x103408c86b51072) (w 0x48428a40e38e1e 0x38c1ec41198136 0x8bc02840e38542 0x104411282dc8257)) (q (w 0x1cac350870d0d66 0x143431f86350b82 0x4ac02883d107f2 0x144a095c2a109de) (w 0x14340ad86350c46 0xc1437287df0daa 0x8bc1e882250d66 0x13bc1cc870d00a2))))) (q (q (q (q (w 0x38c09582a10526 0x13f40bf84fd0102 0x170439588b880a3 0x206286863f0c6a) (w 0x38e0f088fd0a19 0x235a095c37309d1 0x94c331417f894a 0x94c33841d58cfa)) (q (w 0x94c33441e18d16 0x7540f085690d06 0x1a0408e855483ab 0x8c40ea86990cce) (w 0xf64126817f044e 0x20e441e84070542 0x144362852b0466 0x756257831e82ff))) (q (q (w 0x13dc29f81e18e86 0x5fc149883d086a 0x9fc2ab417f80a2 0x1adc34a867d0ea2) (w 0x9342aa851c84a7 0x1cac0ac88ba85a3 0x15fc2be87730e5a 0x61e0c380e082b3)) (q (w 0x1e6c10b84d10529 0x5fe0bf8716852b 0x21841e784a5040d 0x4642b4868d0dca) (w 0x103c0ac82028233 0x81e290831e82b3 0x1b443084af097e 0x26c04c868d1156)))) (q (q (q (w 0x2ac22f86e502b2 0x46438681a7093a 0x266359840f0886 0x26408cc2270da9) (w 0x14204cc05102fe 0x26636280990462 0x56616d84d50529 0x14604c822d00a1)) (q (w 0x16142b6891d03d5 0x13841c740998c7e 0x7ae20e851882ff 0xa5623789190729) (w 0xb6e20e827f0101 0x17043a081231185 0x123a091c8b70c7e 0x14d4349824d0136))) (q (q (w 0xa4442c42dd90c2 0xf4604d81a88523 0x211a1e9c0510e0d 0x1d0c25783cd0876) (w 0x56c167815887f3 0x2c0298070881b 0x1fa41b180a90c82 0x841c8806b04be)) (q (w 0x14d4430887f107e 0xc7c290837308f6 0xf3409b845b112a 0x13bc04c88b680a7) (w 0x1b1418881b90136 0x20fc12687e90d1a 0xdcc29a88610ed2 0xa52035c6b30a42)))))))) (q (q (q (q (q (q (q (w 0x9ac13384df09c2 0x9e425785370a62 0x14c339806b063e 0xf3446f406b87a6) (w 0x266260829080e3 0xf4c054c3d90fd2 0x22c07b41b980d6 0xa1403a81130222)) (q (w 0x7ac350812f085e 0x97c3f4868d0d8a 0x934135826d04ce 0x84411a41eb863a) (w 0x26c096868c8523 0xa4436a80dd0126 0x1b1445b863f0b0a 0x20fc372804f0622))) (q (q (w 0x19cc359853509c2 0x56c3ef8158825b 0xb9c24841598732 0x24a20b8c4bf02e2) (w 0x2c0b8870d02b2 0x4b41fa80b5015a 0x148c41f819b0622 0xc8c25884d909c2)) (q (w 0x1c5c0f585370a6a 0x6e403886b30ce6 0x1b12035c3d300d6 0xbf205ac68d07a2) (w 0xb3c3b181551042 0x85c155846308ce 0xe5422384410d16 0x24c04d85c10bc6)))) (q (q (q (w 0x22dc247863f0c7a 0x1c7423b412d83d2 0x18d428684c70992 0x18642a484b704b6) (w 0x4b415082870d86 0x1d4c41c85330a72 0x12dc3118650825b 0x1b4c2a48635091e)) (q (w 0xa8414388b70136 0x4b403f86cd0d02 0x1d4c41c85330a72 0x22d4372407f880a) (w 0x19cc03f82a1025b 0x7541b98423107e 0xf64126825f07f2 0x26c349407f8e86))) (q (q (w 0x5c6126826d091e 0xdfc126826d0169 0xa560ea85368373 0x7a416e81710a42) (w 0x14c33986cb0506 0x1ac114805100fe 0x9d40dc42e787a6 0x17042b6812f0e82)) (q (w 0xa0c16d863f0d42 0xb9c36284ef116e 0x1ac11480530ce6 0xbdc37241b987a6) (w 0x196c29d81bb0742 0x45408f874101ba 0x6fc396872b0b06 0x2d404d85af0b6a))))) (q (q (q (q (w 0x1b14126826d0d1a 0x19cc11481b90e2e 0xf4c035807f00a6 0x12bc103405180a2) (w 0x1fe29b80538a6a 0x1ac03f80510505 0x26c09a869280a3 0x1d8c13a812306fe)) (q (w 0x5c42e085230e82 0xa0c0f4863f05ba 0x19cc36584ef116e 0x8a402880710152) (w 0xdfa03fc3d300d6 0xb6c350812f050a 0x14dc27782830962 0x8a403f81eb0d8a))) (q (q (w 0x144038806b0ce6 0x59c244407f87a6 0x20fc0cd812d097e 0x136427085230962) (w 0x7ac29b85350646 0x19cc03f84930e2e 0xf4c02880710152 0x9d416a405180d6)) (q (w 0x1ae31a876b04b6 0x20fa03fc3c91081 0x14438940a986e6 0x2d604480b680a3) (w 0x1fe41f807f07c9 0x48e1e4835b08a1 0xd240388015016d 0x12bc03f831f0686)))) (q (q (q (w 0xdd429888610ed2 0x20fc15d847b09c2 0x204c0824015906e 0x4162b5820280ff) (w 0x1cfa0b8c4d91151 0x8cc02841b98796 0x1a9c12986a88377 0x5660ac870c83d7)) (q (w 0x146c34c811705a1 0x101c113867302b2 0x136429a82a708aa 0x1b0a0acc3cb1152) (w 0x56411e86bb0ad2 0xc7c203842503d6 0xa9c257845511ba 0x136429a853110c2))) (q (q (w 0x21bc28588a90eee 0x11ea0acc3cb044e 0x5fa0f5c5210fde 0x5fe29b853508c6) (w 0x116c46e8895063d 0x5640f5817f054e 0x75444941598796 0x60c18f41eb84f2)) (q (w 0xf4c0dd8158840f 0x5fc0b8415980a2 0x5620b8c3cb0a6a 0x6e40b8820b0462) (w 0x1b920acc05107a6 0x8c435981b98486 0x564249842d0377 0x9f20acc05107a6)))))) (q (q (q (q (q (w 0xf4c0ac883f09ba 0x1264206405180a2 0x1cac20383a082b3 0x1bc2035c63500d6) (w 0x38a028c00f00a2 0x5543e940e382b6 0x2be05785108417 0x9ca035c2cf00d5)) (q (w 0x166a04ac09f012a 0x11cc1d0423d8bb6 0x1efa121c72b0f4e 0x6c0a94253859e) (w 0x9ce15587f48037 0x230a168c0cb043d 0x5cc16842db8136 0x12141a584c285a3))) (q (q (w 0x138413883b703a2 0xb7628185470a92 0xb9e21483bf0759 0xbde28486a509c2) (w 0xd0e1b883b90759 0x11521b9c8c50a19 0x42c06d437f826a 0xf4e13c838e8217)) (q (w 0x5d21f2c1570915 0xfd624484870072 0x100c10085b30a5d 0xfe612b84f3014a) (w 0x13c405287750fd5 0x11541538388880b 0x103602886ea8713 0xb6a212c0510df9)))) (q (q (q (w 0x73c48942db89de 0x21a0e7c299043e 0x1a9a043c4d503da 0x45c1b9804f0446) (w 0x7b635d86970cfe 0x66a14cc52110c5 0x21fc216c0fd1022 0x3cc04683b705da)) (q (w 0x4d414c80090116 0x14243bd831d025e 0xe241df83770a42 0x10b4176408b8842) (w 0xc7400480f3011a 0x3d412281c6811b 0xe9c43f80fd011a 0xe241df85210a12))) (q (q (w 0x218a046c4210ef6 0x148404683b70192 0x10841bb85090ef6 0x1cc3208338811b) (w 0xa2c067811306c6 0x32618d831d01e2 0x148406488610119 0x115c1c483bf0ef6)) (q (w 0x42045c08b0842 0x22c37e408d8846 0xb641d6408b80a2 0x12bc15385368193) (w 0x1fd4135801a81e7 0xadc25783350a6e 0x109c0f5401b86b6 0xdc41dc8181102a))))) (q (q (q (q (w 0x144378808b0dfa 0x3f600786fc81eb 0xefc06441eb81ea 0x89c38940c9884e) (w 0x12bc045831e848b 0x64033429990be 0x33c41381030202 0x115c1ac8341076e)) (q (w 0x13842918299084e 0x4d429a84af0962 0x1424045826d10be 0x22f432a401983d6) (w 0x1614461867b0ca6 0x19cc080c50d0c7e 0x138414cc3b7019e 0x12421d3c5090a6a))) (q (q (w 0xa621dbc45f07e2 0xaac09d802510ba 0x18dc2b6862903fa 0xedc255850d0c7e) (w 0x93412f826b00d2 0xd141a0805d074e 0x142422b831106b2 0x17c12284ed044e)) (q (w 0x88400c829f06fa 0x109c18c80f50446 0x134355402583d6 0x19cc1b9805f8f8e) (w 0x9408a81390622 0x6414f824509da 0x9607a82230442 0x7f4314813b04e5)))) (q (q (q (w 0x18dc29b856d049a 0xc7c0ed84af0c7e 0xbd2034c6630cd2 0x31431f82ab0ada) (w 0x9ac07d84930a1a 0x7542768537049a 0x22c012829f00d2 0x88c1108019048a)) (q (w 0x73c3f4402581ea 0x33c08781c70e96 0x7b4215812f0516 0x199435386bb0936) (w 0x22c00c829f004a 0x91427681eb0a12 0x6607a82230442 0x6c012c843063d))) (q (q (w 0x7ac111808b0442 0xefc42b40198032 0x1a602489088037 0xc7a00cc2250031) (w 0xca43fa408b8682 0x7fc09d831f0656 0xa0412681e909ea 0x237445b863f0ada)) (q (w 0x8cc38940c58622 0x8cc062871281eb 0xf0c22a84211202 0x6436a86f1026e) (w 0x240418f835f0d8a 0xf0c22a842111ba 0xd8a062c37d026e 0x108407386f1112a))))))) (q (q (q (q (q (q (w 0x314480845511ba 0x219a062c3c3026e 0x8ac06240e7884e 0x3ee2108388818b) (w 0xc7a062c22f0189 0x6c1e180fb0f62 0xb9a062c137018a 0x1364321410f8a02)) (q (w 0x180c00d41c78a62 0x75600280d2839f 0x7ae25d82e51149 0x5e20f6c25707a1) (w 0xf04437417984aa 0x8ae24e846c83ff 0x1cac12d86450741 0x10dc219831e848b))) (q (q (w 0x9ae02886be84b7 0x11f2139c3c308b1 0x1432140c16105a6 0x10a41394299892e) (w 0xb9e24e87ac84e7 0x1152074c42901d1 0x4bc31642f5913a 0x121c0e884c48713)) (q (w 0x13c48541d1891a 0xede2138872874f 0x1c621e8c42110e5 0x4aa1f8c00f09e2) (w 0x1e6410c412b8a4a 0x10d63c28790885b 0x15422e4307860e 0x101612b840480ab)))) (q (q (q (w 0xfaa082c1e90209 0xe8c06f40238046 0x492020c04102c2 0x18dc45b40df803e) (w 0xeba092c7650ee6 0x20620b0c34b069a 0x95c0fe43a3809e 0x14440541fd8136)) (q (w 0x6d60da883e87d7 0x10ee20881570b99 0xfa2220c4210761 0x15fc2be87730e56) (w 0x8ae22f822a87d3 0x2b61ba80ad0721 0x7ee26784d503f5 0x7ec20284cd07f1))) (q (q (w 0x1e9c3ec83a083f7 0xb041cb44458e56 0x1176295883c888f 0x21da233c52b1191) (w 0x1405b4477878a 0x1eb4231885e816f 0x1524152845488c7 0x103c27886f688f7)) (q (w 0x12160f783e488fb 0x121c24480390319 0x80c10d87448073 0x1b24275850c8437) (w 0x7c1ca426b84d6 0x208c44d82ec803f 0x12a628287ec8917 0xd04260c7350e51))))) (q (q (q (q (w 0x140425c44c7868a 0x74e28081d28973 0x5aa264c4290c91 0x211a0b5c45f0942) (w 0x2a267c45b053a 0x22643a88690112 0xc3a05bc009016d 0x2243b645118a4a)) (q (w 0x144e1b883bd0042 0xbee22f84a105f5 0x7600e8331058d 0xeb43f3837901a5) (w 0x152069c5010852 0x1dc086405586ba 0x1de0f980eb043e 0x26c12b811f0a2d))) (q (q (w 0x1a3c37f86c50cea 0xcd2075c65d0e32 0x17c06e42c787ce 0x19b404d868680bf) (w 0xf34339435d8d7e 0x11ac0d9820e87cf 0xddc3cf414d829a 0x120e29384828367)) (q (w 0xc7a168c50705a1 0x42095c4bb0256 0x40c05a839509c2 0x65c227844b104e) (w 0x192c0d78153066a 0xf741ef827908de 0x88406080d10196 0x127c24088ad063e)))) (q (q (q (w 0x5cc22f8507091a 0xec0c980788207 0xee19a835f00ba 0xec38988e90e0d) (w 0x12f4246849f0902 0x6bc0b985070922 0x22b4110845f08de 0x40c18f8279044a)) (q (w 0xf8201dc00b03c2 0x139c11283dd11d6 0x40c01d828d043e 0x141c246849f0902) (w 0xee005817308be 0x1cac02f839d06b9 0x17631f86350b0a 0x3ac02e88b704d5))) (q (q (w 0x113439b808307ce 0xdec1c58011080e 0x344017803107be 0x158c10f83650182) (w 0xa5c24181f305a2 0x2224259832b0336 0x124c24f84bd0076 0x123445684810922)) (q (w 0x5cc110845f0a0e 0xbe00581e1063e 0x12cc018c27908d1 0x11fc25e819b07ba) (w 0x87c2a281f3044e 0x117c283828d04e2 0x1bf41b384048077 0x17637887150d1a)))))) (q (q (q (q (w 0xba418f81730075 0x2c017803705c6 0xee1888712805f 0x1afa017c225005d) (w 0x1e635e86c70006 0x306379800f0dfd 0xccc198832d058d 0x10c23f891081a3)) (q (w 0x1fc02e40eb88be 0x11fc235864b0552 0x79c05d845f1222 0xb8c01d807903e6) (w 0x9c407582e9044e 0xa3410f82a10442 0x2c01b850702e6 0x12cc22f822101a2))) (q (q (w 0x7cc138853d0336 0x141c0b9828d043e 0x89418f800b006e 0x1fe273838e80f3) (w 0x9e403f828d043d 0xbc0b9850700f2 0x152a017c00b006e 0xba01bc6f1053e)) (q (w 0x21ec115402f8446 0x127422f82790062 0xb5c11e81628063 0x1fe04d88d480f3) (w 0xfe26f8527007d 0xfc205dc50101d1 0xc1438640d189da 0x3ae25082c481d3)))) (q (q (q (w 0x9ca081c3c90c71 0x14940464163826e 0x5ce1bb83d0811b 0x5e20c9c437098d) (w 0x1264129417989e6 0x78621b84c0835f 0xe8a03cc02d00f1 0x13b41b941f38932)) (q (w 0x94e27688c2847b 0x81202fc0d500bd 0x72403d4205868e 0x202a03dc0850106) (w 0x3c09b83d7099e 0x1b540d486c48107 0x8dc2b840858a5a 0x4c10b81410382))) (q (q (w 0x1ef418a81a3042a 0x1b2436c802903d2 0x1d641c38385010a 0x142c068800f0ee6) (w 0xcec03c401386ce 0xe7c39084730053 0x1b140f48741042e 0xc2dd85ff0daa)) (q (w 0x4c33b407986ce 0xe143b9800f010a 0x142c06883670eb2 0x8a40bb80830027) (w 0x10b 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(6,10920940892388331790341),(7,16979255381),(8,140204511576247),(9,8458215469304316683046177005174804),(10,1139534415280120009),(11,8560262142083443769477),(12,16980385975),(13,1013428127551529120),(14,116561655931021),(15,959382182505521285),(16,118761551708293),(17,118761551339653),(18,1013429777355866313),(20,30831113605845258831462439),(21,105015642783903),(23,631419243545334952107684544644),(24,5050891985501732191076794517225604),(26,819750800968704151),(27,841875396862924529527296000082),(28,74357719601440902302056625),(29,136352864993385),(31,9408970008657193697449),(32,31132533327436932286980103),(33,8707908162161353302184),(38,900803498021822473),(40,2072663),(41,139104127402172),(42,61964864567030737729060999),(46,9298122900028573261874),(47,10331077493571463618580),(48,1540278906820042759),(52,1261030437732687889),(53,113950666806587383521812535),(54,16979968157),(56,123709354008729),(59,40877939517238254298639882952757133456),(60,1030021125451601704268331548712),(61,515045321926098099812703469702),(62,1253416),(63,10330415388002196004872),(64,36574286156393677282852919),(65,8301940140815160107093),(66,8458321938495662799562518016204820),(67,1032467685094275351868130623494),(68,9187478466036428349572),(69,119860794851527),(70,140202833830071),(71,117661972979867),(72,959367336615452819),(74,1842001386330562566),(76,140202833731759),(83,85772108210197),(84,123709756711113),(85,136905171460193),(86,118761551470739),(87,117108257235078),(89,972894630990553221),(90,6641530511650326749316),(91,810733705035423879),(92,74962182511230070920511590),(93,1148541614467752086),(94,108202919607636518030991401),(96,1139547059529613432),(98,139103322169497),(100,9076811512392852299977),(102,74357461301979076927676551),(104,136347294294101),(105,5172571587238781630184716607094918),(108,257515709381291294091886362632),(111,626467785914751193402093904021),(113,4464607518978239553577),(114,140204713099486),(115,8302007728900203085969),(116,126455112474729),(117,127007888580741),(121,16980222113),(122,1253496),(125,1139534415481471191),(126,16980295765),(128,3205006998195015106296657167458324),(129,1013427028241260745),(130,287224154039796752189741015060),(132,5132024102214232180264296217116804),(133,10330604557878645956628),(135,9408852905719624179910),(140,2039862),(145,1013431976244912329),(146,4464580470439084851220),(147,5132024102214232180264296217116807),(149,631423777792034362898995839154),(150,126457259958377),(159,49187399129987718660791845226631184389),(161,102763306898245296610058265),(166,8560307163234766790804),(172,463918595274367017),(174,108202698242201285109817351),(175,108210298305266000844955695),(176,1076479072627450006),(177,1148541614467711129),(178,1261054627659587589),(181,127008022798471),(184,1139547610023633084),(185,9076811514592278274183),(188,11363757328498919055401),(189,1040455223679312073),(191,1139538813326631100),(192,123709488275589),(193,16980590797),(194,4575067281746162917404),(195,18135842811238431282331656),(196,140204712976573),(197,12685058222),(198,100067437764742),(200,1947346557761733558664032065798188),(201,1148536666665394383),(208,1499160),(210,10805829660),(211,136904701550793),(212,11363739317949035880468),(214,27203967239142594794635270),(215,99135717629532080812924953),(217,9335160511064878801074),(218,12618586373444969676887),(220,126457259827241),(221,136904634335337),(222,1842018978516606982),(223,36572219900358496392257556),(225,1384472),(226,83568588398613),(227,9335115469570778382486),(229,188022595969055),(230,140204444541135),(231,84633109376244944354877460),(232,76775866388575340004491462),(233,1148557009979424983),(234,6715326495144419672197),(237,1693419985244168233),(238,261235719509737488),(240,9408911453064871403718),(245,9408884439714182652111),(246,93091900341310668878880793),(249,89464311009554755215458329),(250,98966247743509),(253,563009332753899549),(254,11363757328497979400217),(255,136904701649111),(257,1261048030589820948),(258,4239536171769933726358021428469917),(259,139104999915726),(260,38386530966984125631946777),(261,170437121466423),(269,287229897618175675176329617428),(270,69823731201487537983512728),(277,136904701411492),(285,15033426041),(286,36573843348933426312019976),(288,544992733677674549),(289,15237483539476121313335),(290,1022615550695204519221190647878),(292,100067639189659),(295,1148555360443547820),(297,4464580486930349891604),(300,1384500),(301,140202699579596),(304,8301976199304294498320),(308,12685000861),(316,119861063303365),(318,136905708282057),(320,108202919607636518232317959),(321,1384502),(322,12819202207),(323,17114325164),(324,442408),(328,1116991674909917239),(330,139102852333756),(332,1693419988130258985),(333,9408852906269715611798),(334,1148541615004590281),(336,17114833127),(344,1253428),(345,9408852906269178667168),(350,16980590644),(351,1044959371854258309),(355,71334962222445873614717096),(360,8523251546600273862791),(362,140202632265839),(365,4464580469338163879961),(366,9408839394919399743638),(368,9408852905719019782279),(371,136904701567189),(378,1139548159779520728),(379,9408852905719020175543),(381,139103724478633),(383,1013431975841890449),(385,8486204919017993052181),(386,92367097765991),(387,76170886942904115770474692),(389,8560226109437797523465),(390,8560262140434176327816),(391,9408965512754081022158),(393,16912474209),(394,11474397279238576349204),(395,224306412503116),(401,16980402364),(402,56830784619348350871534151682574401540),(403,3468379744107101364244),(407,139101979844796),(412,1139515171141959840),(414,37782510914158511813500948),(415,1148555360644874399),(417,9076811516241478590662),(426,3542180230654153293840),(427,287228386386979061610884309012),(439,188022797295635),(441,36574286156359588261298184),(447,123709958062237),(449,1531274456545656852),(452,1013428677844271263),(461,12544348966810663755801),(467,10330559527381406916633),(471,999917878962077846),(472,9076798003793396162710),(473,9076770979996407218326),(474,93091568025196665124397081),(475,74357239914028594649227399),(477,14430150857),(489,981903480318476494),(492,17114833084),(493,139102047011004),(498,17531453724441157293981700),(500,84931318895938997894684692),(501,17046642775),(502,1013430327178428571),(503,26297199087456976604872748),(505,1148541614736187546),(506,609138438975003871658447847592),(508,37783433354946639397535773),(512,17114832957),(514,4612068869479248314397),(516,4648863266889389105182),(517,38386973868998523199995908),(518,139102583947348),(521,287229897544285106193853292569),(522,127007888842916),(523,574474002033391393988452622470),(524,123709958062239),(527,17114833101),(530,2072790),(534,188570405363750),(538,1135034664614502596),(541,20937308562578883135629457602369626151),(544,9076811514592278274198),(545,2039832),(546,1022612829947960112727198457911),(547,118761551667348),(553,8302034751047589240992),(558,140204713124062),(561,9335174015816044159133),(563,140204712927447),(570,10367453008382134755353),(571,16711868617),(572,1148526767771533384),(573,1148548761964495064),(574,38388006895682650913808404),(578,16624611785777595736539140),(581,5172623584951930333818784113606856),(583,4464580473187864035348),(593,1396215946955628585),(596,1071984270166909126),(604,140204712845519),(612,9408979014756534509774),(613,15237474527328594223145),(615,9408852906268775678105),(619,15790962430028167135282),(638,17047683169),(648,9408947489558941622478),(649,136904097587413),(673,1261061224729354257),(676,140203706269886),(677,102767992528881948713173012),(684,28412966877248819520938009),(686,9076811514592278274246),(689,9224412492627606724791),(690,3514711),(694,3547445),(695,1139506924200648861),(705,3514649),(706,3547417),(716,3252519),(718,15680200863405396246536),(719,3547433),(728,2531609),(732,67102393472023290916814995),(736,3547447),(737,36574286156368385428209672),(748,30829305680793252013326340),(750,30830486416546749686530052),(751,2793801),(752,3481929),(753,3514697),(754,27381252195),(755,140202833862860),(756,1139515171141845149),(762,118209782145156),(764,170427993727014),(769,153942432620564),(776,1396185707164639263),(781,14648255077280830267396),(783,3394583752916427022356),(784,27808430103891370167140360),(785,3383655),(797,11437445230550093045801),(800,12483698833),(805,851279296895164548),(834,954848886466486293),(879,1040445326731427912),(901,1148555360443572383),(912,188022797295701),(915,11363577188362450542617),(916,9408812373322977894598),(917,3383639),(918,3383607),(919,2547993),(920,2287643992258695602196),(924,3468379745756368805908),(928,170428463505461),(929,17114833132),(931,123709554950239),(932,188022327517254),(934,1121524412534292534),(935,1116981226327769118),(936,8053391384),(937,17114833077),(939,140202833805471),(940,3416405),(941,1062973770363863209),(943,74357498236005668642955430),(944,15385107004170954899476),(945,12483698857),(946,11363739315200122454036),(947,3320765255823988736044),(950,136903627808916),(951,1148541610709139598),(952,287229897544285106193853259796),(953,3416373),(956,3514709),(957,1139534415481462938),(958,140204712845471),(959,2695449),(960,972894631594893460),(961,139654017376430),(963,127558517137613),(964,1044959372659728548),(969,11363716799950899028004),(970,1396185707164516383),(981,2039860),(984,1013428677173125280),(985,140204578291884),(986,118761551708361),(987,17046675553),(992,1044959372122628260),(993,108202698242201285109932073),(994,3088665),(997,1013430327178879136),(999,35062243352584859074895892),(1003,762635447248204008602091298866),(1007,117661166788679),(1009,12101951378660031799304),(1010,9335065929974206136480),(1012,16980091054),(1016,109959283810345),(1017,138004548583588),(1018,139104060211364),(1019,1396146124410396679),(1020,1148521270884950173),(1021,1261048030589878297),(1023,118211795820692),(1026,118208171532420),(1027,4464634540571238801416),(1029,17047715961),(1030,139100368961684),(1031,99135754491495030974652441),(1037,981902929958609095),(1038,117110136283270),(1039,609136625549358428175966994566),(1041,1148538315999994054),(1042,1076486768202145926),(1045,8302007724501753921695),(1046,14610226678178284904519),(1047,4990042280206309504225034221305990),(1050,136904701411437),(1052,17114833053),(1054,1148557009912316094),(1055,123709354033353),(1058,136905708208329),(1059,123709958062233),(1060,1261037034869596185),(1061,118211795853513),(1064,9408884439714182586569),(1065,68009715161149554038136982),(1066,1013428677843878047),(1068,1148548761964372158),(1069,93091568137790504300855325),(1070,8560239617486827618436),(1071,16980476061),(1077,16980222140),(1079,16711999704),(1080,123709957996701),(1081,9076798002144061571207),(1083,136903694934217),(1087,16980590765),(1088,1130525566757953671),(1090,1013409432498028692),(1091,1148541613997555871),(1092,16913375373),(1093,206716307046485),(1100,138554371571901),(1102,16980590753),(1103,4990042282019735149658621567631494),(1104,1261054628464951321),(1106,9408911461862038323398),(1108,1121531562716569813),(1109,8707908162161353261224),(1110,127006882062505),(1112,1013429776953229513),(1113,123709689569481),(1115,206716307046453),(1118,1261037034802487321),(1121,4464634540571238801428),(1128,102763306875732796166021140),(1133,138003005079700),(1134,123709555335328),(1136,136903627808789),(1137,1148541614534877337),(1138,170427993604115),(1140,16912425057),(1142,123709488275652),(1143,999917878961823879),(1151,5152256986357187695228252882272281),(1157,1261054628464893960),(1162,99139185693982980500168729),(1165,1540300898059345990),(1166,1261030437329993735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514399,get4 s2514399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50633b80a30d91 0x8a404181f50109 0x88c03c40858446 0xbbc0bb8229010a) (w 0x1c840be802880f3 0x15fc2ff80dd073e 0xe12014c3670006 0x1dcc3ac87270a5a)) (q (w 0xc5410b82150052 0x142c06880a303d2 0x23c274402986ce 0x12f40cd87b30496) (w 0x202c15484ff0072 0x4d41be839904ea 0x124c074845f029a 0x50c346826503ce))) (q (q (w 0xa436280930eb2 0xc1400787150daa 0x3bc44240398006 0xb8c00584bd0336) (w 0xbbc27f84790912 0x8640aa880b010b 0x1d640a1868d0072 0x117c0f3814d057e)) (q (w 0xa4362849301d2 0x1c5404186730daa 0xc1778305001e 0x207a01cc09300f2) (w 0x202c2ee84ff004e 0xe7c39082c90676 0xd9c00785bf0aca 0x3a422f83050926)))) (q (q (q (w 0x23e04b80a10006 0x8fc042819d07c9 0x6f42f284d71016 0xc943fb81550aca) (w 0x23c01c8217042a 0x34404980a1012e 0x50c34683670a16 0x1b1415f86b30eb2)) (q (w 0x3c38a86d50052 0x124c074845f060a 0xbbc03c80830ce6 0x83408340398006) (w 0xaac23684691112 0x4d41328039070e 0x3443ac81430d1a 0x117c24983670a16))) (q (q (w 0x1b5401486c501d2 0x3c38a80830ce6 0xc03c82ef060a 0x1a84050810a8053) (w 0x864013876f0bba 0x5d401a803311ca 0x229423c84bd02aa 0x1c84164833b1016)) (q (w 0x16ec2bf85ff073e 0x124c1b386d50052 0x19cc007830505de 0x1e4074845f0106) (w 0xc2c1cf40278006 0xc24983671216 0x2472014c5ff0afe 0x804043840707d2))))) (q (q (q (q (w 0xe1409a852d08ae 0xa43b987590a96 0x1acc18f82b706b6 0x3444058851011a) (w 0xbbc24983670a16 0x28c22f800f0e2a 0x3a401382210d8a 0x20c00180790ce6)) (q (w 0xa609b83dc804f 0x105c0048005005d 0xc6c18c845f115a 0x12cc01f824e805f) (w 0x124c27f845f08d2 0x9c285803b025a 0xa422840338006 0xdf4019832908ae))) (q (q (w 0xa61cc80270a16 0x7d400985ff0e41 0xa4203822f0452 0xec2498399005e) (w 0x9c09687f10a16 0x82c24440138006 0x962014c4ff0a92 0x151c13a802f8e82)) (q (w 0xa425d831f0a4a 0x1c8430285c10bce 0x117c285803b0926 0xc013812d09fe) (w 0xec11186d50026 0xa600180270a16 0xffc18b81bd0385 0x16ec3ac8381070e)))) (q (q (q (w 0xbcc24681550432 0x3443a480610592 0x117c01d849306ce 0x1b94285812d09fe) (w 0xce001800f0e2a 0xcc30285c1005d 0x151c35082750836 0xec1f185250e16)) (q (w 0xa4203812d09fe 0xbe00180270a16 0xb240aa842d0e91 0x1524452848904ea) (w 0x124c017831f0976 0x4c09684ff08be 0x9c0018029080e 0xc285803b0506))) (q (q (w 0x3c4054003804e 0xa614582d08027 0xe22001c0030025 0x4e0bd83bf1166) (w 0x802017c42901c9 0xed2019c1e909e6 0x85201ac4f304ae 0x1d7a01cc239046e)) (q (w 0xfe282845f093e 0x21ca02ac06500a9 0x642030c5010852 0x85c1ce833b0382) (w 0x1cb4395839f0e82 0x9b43f2406583d2 0xeb41ad82ec80f3 0x136418c84511102)))))) (q (q (q (q (q (w 0x13ec13e408389c2 0x21e1b883d2810b 0x23e27a815b06ad 0x1ce204bc2eb103d) (w 0xb8440540a18146 0xda41b581ac81a3 0x66a072c383070a 0xac10f807702da)) (q (w 0x158a015c43d0196 0x85a03bc19b0f66 0x11418040ef89aa 0x12c08d88068287) (w 0x5b618e8510829b 0xc7a00bc49f002d 0x2940d441758566 0x5f60c586c4814b))) (q (q (w 0x62e27584030825 0xc7a0c8c2670d89 0x1f2a0d1c173076e 0x79415441a98772) (w 0x14942a341ad84c6 0x88436241bd89fe 0x7260f884848387 0x9f437884dd0f69)) (q (w 0x23e04d83d5011e 0x1c340d3805100b9 0xe6433981e9011e 0x1d1c2ac405d8d1a) (w 0xd6c054831e811f 0x23c378845b11ba 0x19cc3d582270daa 0x8c435983d50466)))) (q (q (q (w 0x1084458408f8dca 0x79600d845508b6 0x1b9404780850df9 0x23e219816c810b) (w 0x1e043c480df060d 0x1c8416486f10576 0x13dc38b840f1236 0x129442284db09ba)) (q (w 0x56c10b85bf0aca 0x37e0f486b303f2 0x1b5406f886f0e19 0x8c443b86fd044e) (w 0x11f421d821681bf 0x15643a0872702f2 0x1acc11386d503d2 0x17ec2e0856d0462))) (q (q (w 0x1c541b383fb070a 0x1bc427a80a3001e 0x37c1e283cf0dfa 0x1b9404287070ce6) (w 0x1022042c7ab0466 0x11f410b839d0216 0x7a4019874104aa 0x16142e0836707f6)) (q (w 0x17cc39585fb0ada 0x37e27a80a311a2 0x1d82085c439067d 0x228419e857f09aa) (w 0x824350416d8146 0x1acc09a805c83cf 0x14438a405d8462 0x21242bf8773006a))))) (q (q (q (q (w 0x7c633986c503d2 0x1bc426581a70e19 0x10442a180a10afa 0x69409886a10cb6) (w 0x17438381f10d1a 0x1b5411886b3022a 0x19cc11686c5044e 0x17604286e50466)) (q (w 0x1b9402e84770df9 0x3540fc829080bb 0x3ec4258024810b 0x1ec40e7831e804b) (w 0x2861df80fb025e 0x3ec00d87e5063d 0x4bc0f3401b877e 0x94378801b022a))) (q (q (w 0x284350401b877e 0x16d439685830c22 0x93405187270b5e 0xefc012801b0de2) (w 0x154438380510dfa 0x1b9438987171016 0x10040df401b80ba 0x1a842338707023a)) (q (w 0x9602886fd0efa 0x24c05187ff0de1 0x14437e80250143 0x23c091881a804b) (w 0x14043838429021e 0x792087c8e906e2 0x1d6a098c3bf026a 0xe0c18782ab09be)))) (q (q (q (w 0x12b41b287790192 0x100c0fd84050b6a 0x10a4098868d03da 0x1bc405188e90e0e) (w 0x1c540f48501021e 0xd8432d410f804a 0x47c20381a788b2 0x123c0df8243022a)) (q (w 0x26c0f682570b5e 0xa7422a41cf83d2 0x73c346813508b6 0x1c1c01386f10792) (w 0x1c5408786fd11d2 0x1c34042801b004a 0x6e02e87130dca 0x960aa83230919))) (q (q (w 0x15f4249872d042e 0x1a8408e80db1186 0x1bf43be80a105be 0x1b9447480510312) (w 0x7a402e871309de 0x1bf2087c01b09fe 0x62627f8051005e 0xefc06988ef007d)) (q (w 0x84416f80130852 0x47c0d341cf81aa 0x16d42c18849022a 0xf241bf868d03da) (w 0x6fc12b868c834f 0x116c0498115026a 0x179c1ad82b5072e 0xc37883c9034e))))))) (q (q (q (q (q (q (w 0x62438a81cf0dfa 0x174389810f0e0e 0x202a087c01b0dca 0x4543d84015802a) (w 0x109c350831f0412 0x9c37e801302f6 0x62638b80150de2 0xf2437e80270de1)) (q (w 0x22cc22c41a7877e 0x5ec3508209022a 0x1bc401386fd0026 0x1c5c0d38189002a) (w 0xe40e081848027 0x8ea00ac217042a 0x6c08787170026 0x4e02e87130dca))) (q (q (w 0x6e02e88e90e25 0xc7c40d816103c1 0x140421983b08073 0x43c20f8038821f) (w 0x4c33983c709fa 0x17400d80510dfa 0x15b405240398dca 0x217c31f824d0d1a)) (q (w 0x124c195850d0a6e 0xae418686f10612 0x14437e84ef1096 0x29425c831e814b) (w 0x14437e83c71046 0xeac187405b80b6 0x2c02d82df05b2 0x147c01c80c3017e)))) (q (q (q (w 0x14437e84fd0a02 0x1b9402e87130036 0xc7a01cc0130ce6 0x58c280835b011e) (w 0xb7c16c880b0e0e 0x211a02dc707018a 0x133c1f540a58bce 0xf5c09b805b0dfa)) (q (w 0x208c405405b8e0e 0x1bc401386fd018a 0x2fe33983d70152 0x202c0b1835b02e9) (w 0x4dc01386fd018a 0x19cc02d80bf07ae 0x1ec40ba40c38e0e 0xf5c46e410f8e0e))) (q (q (w 0x15c0574137826e 0xd6c15a8309072e 0x30c3788137063e 0x1c1c1eb805b017e) (w 0x1c4c00986730072 0x3a2009c6e500ba 0xa6c40540398452 0xd94030871680af)) (q (w 0x100c0c587cf04fe 0x1a3408b84eb014e 0xfb41f9405b8ce6 0x202c057c43f021e) (w 0x14400186f1017f 0x1c4c37281e50dfa 0x24c19340c380ba 0xad40918397080e))))) (q (q (q (q (w 0x179c1528546821f 0x1c542a68717021e 0xd941b886fd00a2 0x20fc08a84dd09c2) (w 0xe2087c2b10ce6 0x16c40580d305be 0x1bf435082110a52 0x943ca405b804e)) (q (w 0x9606d857d0e5a 0xb7c012802f0e2d 0x1c5413380390a0a 0x1bf4129849300b6) (w 0x43c3788027014e 0x45409a812f0d42 0xac433986c50186 0x17438986e50026))) (q (q (w 0x1b9402e8713034e 0x9e02888e8804b 0xbe474877d09f9 0x1c4c474875309f9) (w 0x1b1402e80250e0e 0xf6427e40138026 0x1bf401f816f0fd2 0x6c383402580a2)) (q (w 0x230c01280e88037 0x13bc00986d50446 0x14437e80a1023a 0x6c372805d0e26) (w 0x4c36a81a10e0e 0x6e00986d50386 0x1a84389802f0df9 0x6e02e87070036)))) (q (q (q (w 0x15408680ed063d 0x9c00d402580de 0x6e02e87130e0e 0xf2400c8139017d) (w 0x9e38980030de2 0xa6438680230829 0x8e1e4871509d6 0x18fc2c2807f0385)) (q (w 0x9c32d80490046 0xf2400c80b30d1a 0x8e38980030de2 0x22f4350812f017d) (w 0x161400186f10792 0xaa013c6c50c7e 0x139422982c70966 0xc7c45984dd09ce))) (q (q (w 0xf2405482bb107e 0x20ac00580cb004a 0xe640bb828b0122 0x9c3468135015e) (w 0x6400186f10792 0x10740da40258daa 0x2bc38b80250d42 0x64013868d026a)) (q (w 0xc37883c90daa 0x40a012c6350e56 0x214415d831f10ba 0x1c34249808d08be) (w 0x9414c850d1016 0xc37880230442 0x1b5400c871509d6 0xc7a011c1770e26)))))) (q (q (q (q (q (w 0xdc406480a90206 0x135401a40258a12 0x1b14098868d006e 0x18dc2b687590442) (w 0x13ac38682990c7e 0x9e06a80190e2a 0xd6c01382df002d 0xbdc4054017877e)) (q (w 0x1ea013c0191036 0x1a3432d836100c6 0x22f40348115007a 0x7d42c282531216) (w 0x884350863f0d8a 0x1c3407480cf0532 0x9c18e817b0882 0x6438a84eb002e))) (q (q (w 0x14241df817701aa 0x1c4c01280050de2 0x641bc8056802f 0x3440054025877e) (w 0x1bf400b85f5004a 0x1c4c36a80190046 0x8e11186b2802f 0x89433986d5002e)) (q (w 0x1b9400986d50036 0x125c129401380ba 0x11ac16084b4802f 0x54c24e845f0456) (w 0x960fb81b28037 0x3ea013c5df0705 0x108c0de402b8782 0x12ec17281e0805f)))) (q (q (q (w 0xe61af845a806f 0x4f41ff83f700c9 0xe9c082821b0afa 0x3c38a84f106ce) (w 0x1c012403d8146 0x49a012c109063e 0x1e0c262881f0632 0x108413c403f88be)) (q (w 0xdc41de838e8093 0x6cc123883c80ab 0x72410c40578866 0x13141fa405b842a) (w 0x19625d885880c7 0x7dc095831b0061 0x12fc01f4031832e 0x46410884f9039a))) (q (q (w 0x6ac021403f893a 0x16e0b2805a8087 0xc7a01cc1330071 0x4cc01c87cb01ce) (w 0x1b941e286fc8073 0x3ac04b406f80a2 0x82203dc45f000a 0x1d0c0314091823a)) (q (w 0x9425788ab032a 0x46410884f90462 0x1bc17787ab03f2 0x127422f8425077a) (w 0x131402b831e804b 0x13e445583f5095e 0x1eac0fc81190422 0x6640cb849d08be))))) (q (q (q (q (w 0x9621280250462 0x8742438231007d 0x13e422180d50782 0x1bc177849d08be) (w 0x943d581f9077a 0x160c06e4025884a 0x94437403f8b7e 0x15e39783a6804b)) (q (w 0x7a41f28063842e 0x286097885480df 0x17202bc0570c21 0x8c435640a985de) (w 0x16d42c180da815f 0x26c08c81e9006a 0x2ce22181210f56 0x1334155883507f1))) (q (q (w 0x2fe20184050706 0x16d42c1809b01b9 0x7a40128715006a 0x30e22181190f56) (w 0x16d43bc809b017d 0x4643d581e9006a 0x13c05740358886 0x2a406180350dba)) (q (w 0xd622180250e2a 0x21bc1e583bd0df1 0x2cc38040af806a 0xd417380af004a) (w 0x10e02182a8806b 0x1ba057c0250e29 0x5b413b836b027a 0x13cc08e87710f9e)))) (q (q (q (w 0x1eca037c3fb0146 0x42c14982690086 0x117c3d581f9097a 0x1bc2021c129093a) (w 0xabc30f40b385ce 0x28c350811d00de 0x1edc346804307f6 0x1eac08c81770166)) (q (w 0x10e0558443015e 0x10c037c2310d65 0x1c1a01ac03500ba 0xd637e803503fe) (w 0x10e06d85b10065 0x25c00d80090061 0x2ba004c1cd00f6 0x22a4378401b8a9e))) (q (q (w 0x4643d584f9007a 0x1bc38380350886 0x17424e87170036 0x117c00480aa8037) (w 0x7e410884f90de2 0x12741cc80a9004a 0x2bc08c87ab01be 0xd400d84430462)) (q (w 0x1bc401e806e8013 0x127400487071152 0x464221803509f2 0x2605486e50f56) (w 0x16e200dc4fb0ab9 0x4a41498439018e 0x11404f80dc804b 0xc74219848a8063)))))))) (q (q (q (q (q (q (q (w 0xf60c98162806b 0x1b12022c26f0d89 0x83c362405d8296 0x25e05886c480f7) (w 0x1b1204fc1470d89 0x7e411a40a982a2 0x2be0fc81528157 0x1b12058c1f90491)) (q (w 0x207436240b3901a 0x30e0fc88fe817f 0x1b1205ac1f90169 0x7e432540ad815a) (w 0x32e0fc81408193 0x1b1205bc1f9016d 0x2437740cf835a 0x7a442d40d18de6))) (q (q (w 0x1fe025807e81a7 0x85a06fc38d020d 0x7a4031403f807e 0x21a074c15b01cf) (w 0x134c3e140878772 0x18d42e086230426 0x2f2075c15b0c7e 0x3ac311827505aa)) (q (w 0xbbc00940bd8c6a 0x5540ad80b881d7 0x11402e807a8173 0x6c0b982ec808b) (w 0x22a00dc4fb0782 0x13841d684510106 0x2418e801a80bb 0x45c2e080148037)))) (q (q (q (w 0x494461848f0c7e 0x75200ac1e9116e 0x22dc05c4007800e 0x75c0ef86b30076) (w 0x1cb431e821702aa 0x1cc42be858304ea 0x12c4291819b01b6 0x14dc29a817f02e2)) (q (w 0xd341a482a700f7 0x4540f480eb069e 0x3ac03d408391ba 0x1ee08a82a703d2) (w 0x1ea045c0b5075d 0x11441a383450682 0x1ee04988dd0106 0x1ec1c884e11139))) (q (q (w 0xee4212407b91ba 0xd04045407b80f6 0xee41bf84510722 0x19b4213818106e2) (w 0x1c6038807b00a2 0x19cc03dc0c50849 0xf0421384188107 0x7a403186f08117)) (q (w 0x8c435986e502b6 0x18e041807101d6 0x45408d82ff0cb9 0x18c38940b98412) (w 0x15c045869e80c7 0x12e411887110d66 0x3ac00486fb0dc6 0x20a02bc00f0106))))) (q (q (q (q (w 0x63419c4085810a 0x121c2468285097e 0x2140b584a105f6 0x1c6c05c86a30e9e) (w 0x12e422f850505ca 0x15c060870f084e 0x10fc108806301a2 0x3da02bc08300e2)) (q (w 0x1d44298111018e 0xaa42f4825f0fd2 0x1bc2031c427063a 0x4bc17f407580e2) (w 0x1d8c1024085885e 0x664147856f0156 0x217c03684570962 0x124c254812c8117))) (q (q (w 0x196c025811f06e6 0x1a341ac83450682 0x844045842708ae 0x13bc28580d501d6) (w 0x3f421380830146 0x12e350805700ea 0x12e025812f0d41 0x1234346816700d9)) (q (w 0x1414172845f022e 0x12e438b812d0412 0x3ac249849b0d66 0x15c03a80fd0106) (w 0x28c02580150096 0x13bc041852900ea 0x22c341404b80ae 0x109c28580d50422)))) (q (q (q (w 0x5434d812f01fa 0x1b74051805709de 0x12c294808300e2 0x21432c407581d6) (w 0x13bc00a869b023e 0x1b7429480830146 0x12c075805700e2 0x15c03a82db00ea)) (q (w 0x63403140158106 0x5ac17d848d050a 0xec28286df08be 0x124c285812f025a) (w 0x46c13084568077 0x1a6c0618209026a 0x5425c86e90076 0x1b7400780fd084e))) (q (q (w 0x1c404180570096 0xf4a007c0eb0422 0x561b883b901f6 0xa9c22d83a508ad) (w 0x12bc150853703a2 0xee282845f0f0e 0x12e3bd80b10365 0x1414025803b063d)) (q (w 0x3ac108812d08be 0x1c4c2128493001e 0xec00481ba8077 0x11d403f403b81d6) (w 0x5202bc24d0d1e 0x1c6a00ac425001e 0x1d3c031c6f30412 0x6c29081d3022a)))))) (q (q (q (q (q (w 0x10fc079831f0842 0x14a00dc00f01d6 0x45c347885f04da 0x3c351846700c6) (w 0xbb40e34053802a 0x1fd40648005000e 0x1f94257845b0652 0xf040158231063e)) (q (w 0x3ac10880530012 0x1600a801b001e 0x63a003c3c10141 0x164025815508c2) (w 0x20141d482170292 0x2ac2d781130e5a 0x1fa4142872700e6 0x14d443f8531049a))) (q (q (w 0x115437981e90422 0x3ac1b186410a42 0x5400d800708ae 0xc7c3bd80f10856) (w 0x14da025c005001e 0xcac32e885f00ae 0x1bcc22b804b06be 0x1421580070dce)) (q (w 0x1600a80eb0036 0x197c2dd877301a5 0x9fc126826d0c76 0x198433c80f30fca) (w 0x13243388751063e 0xf04015800709ea 0x1433a866b0012 0x197a002c015001e)))) (q (q (q (w 0x1e126826d01a6 0x18fc2b6866b10d6 0x13bc01d80150a1a 0x3c335800707b6) (w 0x54286863f0ada 0xf6a003c03b09de 0x1c393824d001e 0x13bc286863f0ada)) (q (w 0x93443580050076 0x18fc2b680070e4e 0x1401d84ef0a1a 0x3f4002c0150de2) (w 0x1ec00a8005081a 0x1aca003c2b1000b 0x1412c400f84b2 0x2b40d1800a802b))) (q (q (w 0x23b40c083b9065e 0xaf426c84e1084a 0x6e00281910de2 0x19ca01dc1910529) (w 0x12e02684ed100e 0x14e00287ab0e25 0xea025c1390095 0xee00282bd0a42)) (q (w 0x1c07581150095 0x14c00a86b30036 0x7cc08383028097 0xd043398067090e) (w 0x12c22b8359068a 0x4ec0d880a908ca 0x14dc00380930166 0xaf426c81910646))))) (q (q (q (q (w 0x222c31f859f000a 0x54359849b0036 0xec213831900a6 0xd6402f8672800b) (w 0x3ac003804b08ae 0x6c445863f0b0a 0x14c00a86b30936 0x1b94002803b084e)) (q (w 0x3f400d400581d6 0x9dc3a04005800a 0x1bc41fe868c800f 0x6e04f86b2802b) (w 0xee00280190d9d 0xf2025c4a70d65 0x4bc443403d8786 0x15e280808e80a7))) (q (q (w 0x238a01ac5010069 0x147c0e940598786 0x17626c805c80bf 0x1aca031c4ef0201) (w 0x77c359406783c6 0x1ce0b486b280e3 0x1aca03ac1450d65 0x5dc057407b8292)) (q (w 0x20e0bb84aa80ff 0x772042c1770155 0x17040a6821703de 0x11b2045c50d0c7e) (w 0x6c403f401b8036 0x123203fc46d08d2 0x236a039c50700e6 0x23e04980d70fc6)))) (q (q (q (w 0xb416780310bb1 0x27408f823c805b 0x138c04b80448063 0xb2403986d4808b) (w 0x21c420383a1088a 0x4b43f8849309fe 0xf2437240738e56 0x1a8445e868c812f)) (q (w 0x153438b805300e6 0x1ce2d785b50b06 0x1b5204ec7650511 0x1e4c07c800b0052) (w 0x93412e84e706ea 0x24c07f8107072a 0x7f43468135013a 0x222409d807b00e6))) (q (q (w 0x11b43c3801b09d6 0x14422f871508d2 0x126c37e870d0ce6 0x23b418d8097092a) (w 0x124c1e483cd0582 0x6c1e587128037 0x1c54028803a8037 0x4023813e8053)) (q (w 0xeca000c5990c36 0x81a01dc371105e 0x109428f805f0866 0x1c1c2a8871711d2) (w 0x1c5c47484250972 0x1b52023c7070aa2 0x14602380050032 0x14042148061113d))))))) (q (q (q (q (q (q (w 0xde1dc803680bf 0xaa203dc1151185 0x18fc12685850c06 0x7140f488b7091e) (w 0x3c37886d50ce6 0x202c2a084c300e2 0x115a038c12d00a2 0x7419481b70546)) (q (w 0x19c259807508de 0x1bc200ec047050e 0xe02386fd0006 0x16400e80710a91) (w 0xc3c26f8057063e 0x11c00184290a02 0x7601180511016 0x12dc38680e30da9))) (q (q (w 0x19cc053801680e3 0x21c408a86f10e1a 0x142c041878708ae 0x140418784df003a) (w 0x16402b831f0852 0x11c028880b0006 0x21c409c8062802f 0x10a4065805308ae)) (q (w 0x3c0288677008e 0x39200ec0510dea 0xce05180330a5a 0x1d643118281001e) (w 0x18fc31b86350ada 0x1c3436a86730a1a 0xd1400e84eb0de2 0xc01e8337096e)))) (q (q (q (w 0x76028880b008e 0x9d400782410da9 0x202c214801d0a92 0x1b94001804700a2) (w 0x760118017025a 0x1a82029c0510e29 0x5f4346808b0ff2 0x7cc019839b033e)) (q (w 0xb4c0ec815f01de 0x167c2b687590c46 0x18d405e85c30b82 0x56c027863f0c6e) (w 0x1c3436a86730532 0x10a402984eb0de2 0x264001803d066e 0xce02380511016))) (q (q (w 0x19cc14c87c5074d 0x70c27786f10e1a 0x5c01e801d0066 0x202c00186e5025a) (w 0x66a00bc04700a2 0xaa429384bd00ce 0x1d0200ec5470a92 0x9342e0801d04ea)) (q (w 0x143403d848f0c7e 0x28c27585010852 0x5c03e86730de2 0x11c028880b0006) (w 0xce02986d503d2 0x12f40cd80750f81 0x6f42a48527063e 0xe0a01ec45f0a8e))))) (q (q (q (q (w 0x1c9c485852d05f2 0x16fc3b987590b06 0xf413a87410b76 0x1b9405180330926) (w 0x19cc37885010852 0x202c001801700fa 0x14c36a804700a2 0x124c22f81ea807b)) (q (w 0x5c0078033007a 0x8c028880b0006 0xf628580848067 0x202c00180590066) (w 0x33a02bc04700a2 0x67402d40638272 0x2a02dc275050e 0x1a840128045019a))) (q (q (w 0x196c018814d0d1a 0x149c25e819b00c6 0x10a42a3854909c2 0x1444058501008e) (w 0x18fc2e0858500b6 0x13ac37886d50a1a 0x13c3f8805700a6 0xc00b80590ce6)) (q (w 0x1b9402380511016 0xb0c3f9400b8066 0x12f403b84b3029e 0x137c270831f0bea) (w 0x23416e80650a92 0x5c005828d0022 0x202c02380030852 0xd2c23d400380a2)))) (q (q (q (w 0xdc41dc834300be 0x202c02384290a02 0x1b52005c00300a2 0x1bf445b870d00d6) (w 0x1b94028880b0016 0x11ea005c00f025a 0x11c21483b900e2 0x4b400180511016)) (q (w 0x56436a40118016 0x4437e870d002f 0x17a005c6e50016 0xee41a185490696) (w 0x1fa008c42906e2 0x137c270846d003e 0x1f7c0d782ab048a 0x18d431e85e30e1a))) (q (q (w 0x142c04186fd03b6 0x4401182250ce6 0x1444058503051a 0xc096800b008e) (w 0x2e00581c30dca 0x6a422f82790869 0x123c08a849308b2 0x7a412b809b037e)) (q (w 0xdc02986d50d1a 0xc21483b906fe 0x202c00580590ce6 0x3c008c04700a2) (w 0xca412687d6803f 0x151c22b801d09c2 0xb41d0401d89fe 0x4d400e840706de)))))) (q (q (q (q (q (w 0x17e40f681c10d1a 0x16142b6872b0e82 0x13bc31f86350b82 0x194017831f03d2) (w 0x76028880b008e 0x4ec04980730139 0x9e423684470f0e 0x22dc249801b08be)) (q (w 0xc7c03e8673003a 0x202c0238065005e 0x1bf4005800300a2 0x14c36a86e5003e) (w 0x4d406f837e8037 0x1f433988bd0d1a 0xb0444488990bce 0x117c03a846d08d6))) (q (q (w 0x9042df84930b06 0xa1c14986a10e82 0x11c36a801b04ea 0x2c00180511016) (w 0xb2c1f7400f801e 0xe841ce800704f6 0x1d5c20386a10102 0x14440583cd108e)) (q (w 0x11c19086d509de 0x5e401e83cd014a 0x1cac02986d503d2 0x18fc31a85c10ada) (w 0x1b9400886fd03b6 0x11c028880b0006 0xe42003c00f0fe2 0xdc41dc8061017e)))) (q (q (q (w 0x6e1a8808e8023 0x202c00180110051 0x76003804700a2 0x7e032802f063d) (w 0x45422b801b0a8d 0xe541aa89148037 0xb2c1b2836d00d2 0x10c41d0839d0d42)) (q (w 0x7c190801b080e 0x9604984ff087e 0x55c03481dd0019 0x67435081ef0392) (w 0xa1c14982150432 0x178c101802504ea 0x17042c2859f0e56 0x18fc31a863d100e))) (q (q (w 0x7427586d50a1a 0x19cc02780110dfa 0x3c3f880070562 0x1b94028880b008e) (w 0x17d2003c00b0006 0xdc41dc80bb0042 0x201c00d80dc801b 0xe82007c28d008e)) (q (w 0x60e58001105a 0x202c112800f0ce5 0x4350400f80a2 0x178c00784070862) (w 0x18f42c2859f0e56 0x13c0ed863f0c6a 0x11c427780230fe2 0x19cc190821109fe))))) (q (q (q (q (w 0x3437e86e5044a 0x1c005828d003e 0x11c028880b0006 0x607580070386) (w 0x138444088250759 0x10e428085470a92 0x60c12d40038526 0xea003c45d0a3e)) (q (w 0x8405a80b70776 0x241b883bd0eda 0x109c024400b89f6 0x1672006c51300aa) (w 0x17e415485bd03b2 0x154231800a801f 0x56c147800e8023 0x694027826d00da))) (q (q (w 0x4c386868d0daa 0x124c007c2270012 0x1a8200dc4fb0a1e 0x6c00ec6d50122) (w 0x3a00dc3fd044e 0x7e00483c50372 0x6c00f82270039 0x1bc00886f107fa)) (q (w 0x39c370401b8ce6 0x89c368815b08ee 0x19bc00487050dda 0xc4c008801b00de) (w 0xfec37840118e0e 0x2c00a401b8e2a 0x1c5a00ac7171072 0x15428982c104b6)))) (q (q (q (w 0x1c1c00880150036 0x9ec3b340118e26 0x254021873104a2 0x9540214015862e) (w 0x5618b8015012a 0x6e2108427010d 0x5200ec2af0285 0x46c02080d9059a)) (q (w 0x1bc389401583d2 0x8602e82f4803f 0x137c237813b030d 0x1f942988329049a) (w 0x3cc02784af08b6 0xc7c00c80050d9a 0x241e08021084e 0xbbc3a640238056))) (q (q (w 0x1a1434081170046 0x13ec28786670016 0xac010842b0d32 0x6400280090782) (w 0x1409a8078800b 0xac0108427063e 0x1a32002c3c10012 0x1c5400586f10806)) (q (w 0x44389801f000a 0x196c00a86d48017 0xfdc0dc80130e1a 0x89c33986a10146) (w 0xc8402680550de2 0xc7c1a888b30652 0x237422d87cb0856 0x2c09a837f0072))))))))) (q (q (q (q (w 0xf0400480050e2a 0x3d4008801f0e26 0xabc013801c800b 0xdac169840a8017) (w 0x185c1c2880f0892 0x16042c287590bc2 0x188407082ad0afe 0x1a82005c00b009e)) (q (w 0x3e08e8121001e 0xe1407284d102b9 0x15f41a987590c46 0x38400582f10afe) (w 0x1bc2005c04f0c42 0x56c01f4011877a 0x1c3436a801383d2 0x2402780110146))) (q (q (w 0x463728673044e 0x1c1411380130da1 0x4400f40158012 0x12c28740118e26) (w 0x66008871309f6 0x1c3402780130231 0x2a009c8e10012 0x13d4004870d001e)) (q (w 0x1c38b400b8146 0x6e400986f10016 0xc35040078012 0x128a001c009023a) (w 0x3842be872d044e 0xc004870d009e 0xbf43bf87fa8017 0xaac13c87290592)))) (q (q (q (w 0xc00580930726 0x6e42a78717006a 0xdc438a804f0012 0x28c00587b68007) (w 0x1c38a80030de2 0x1c4c00280190ce6 0x52001c6e50022 0x6c044400591c2)) (q (w 0xdc400283910302 0x1c4c0018011009e 0x3433740058032 0xe3898003000a) (w 0x1c3437880e90231 0xc38980090032 0x11dc07a86e50ce6 0x5c03740038e26))) (w 0x1b94004870d044e 0x3ac00186fd0e26 0x438940038002 0x30f56))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h44 h56 h59 h64 h92 h96 h110 h114 h120 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2514399 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1311 u28 28),Z2347,Z3721⟩,⟨Z400,(R Z1577 u32 32),Z2630,Z3945⟩,⟨(R Z720 u110 110),(R Z1844 u44 44),(R u121 Z3037 121),Z4131⟩,⟨Z1005,(R Z2138 u44 44),Z3436,Z1005⟩⟩,⟨⟨(R u65 Z70 65),(R u96 (R u92 Z1421 92) 96),Z2409,Z3774⟩,⟨Z474,(R u96 (R u92 Z1633 92) 96),(R u114 Z2677 114),(R (R Z3977 u56 56) u120 120)⟩,⟨Z790,Z1905,(R u121 Z3137 121),Z790⟩,⟨(R u21 Z1078 21),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3517,(R u21 Z1078 21)⟩⟩,⟨⟨Z150,Z1470,(R u64 Z2438 64),Z3866⟩,⟨Z546,(R u114 Z1755 114),Z2852,Z4041⟩,⟨(R (R Z906 u17 17) u50 50),(R u101 Z1985 101),Z3252,(R (R Z906 u17 17) u50 50)⟩,⟨(R u21 Z1140 21),Z2255,Z3579,(R u21 Z1140 21)⟩⟩,⟨⟨(R Z272 u5 5),Z1536,(R u114 Z2568 114),Z3919⟩,⟨(R (R Z591 u28 28) u44 44),Z1800,(R u121 Z2940 121),Z4105⟩,⟨Z956,Z2055,Z3325,Z956⟩,⟨(R u96 Z1216 96),Z2275,Z3656,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u92 Z1325 92),Z2383,Z3745⟩,⟨(R u65 Z434 65),(R u96 Z1584 96),Z2642,Z3952⟩,⟨Z724,Z1866,(R u121 Z3041 121),Z4138⟩,⟨(R Z1015 u28 28),(R Z2143 u44 44),Z3449,(R Z1015 u28 28)⟩⟩,⟨⟨(R u1 Z91 1),(R u96 (R u92 Z1431 92) 96),Z2414,Z3823⟩,⟨Z489,(R (R u96 Z1656 96) u128 128),(R u114 Z2689 114),Z4018⟩,⟨(R u96 Z806 96),(R u101 Z1932 101),Z3158,(R u96 Z806 96)⟩,⟨(R u85 Z1103 85),Z2206,Z3525,(R u85 Z1103 85)⟩⟩,⟨⟨Z158,(R u85 Z1490 85),(R Z2457 u44 44),Z3872⟩,⟨Z554,Z1765,(R u57 Z2917 57),Z4048⟩,⟨(R u114 Z925 114),(R u101 Z1995 101),(R Z3261 u128 128),(R u114 Z925 114)⟩,⟨(R u85 Z1158 85),Z2260,Z3602,(R u85 Z1158 85)⟩⟩,⟨⟨(R Z297 u69 69),(R u96 Z1540 96),(R (R u114 Z2588 114) u122 122),Z3928⟩,⟨Z645,Z1811,(R (R u121 Z2945 121) u122 122),Z4113⟩,⟨Z971,(R u57 Z2070 57),Z3335,Z971⟩,⟨(R u57 Z1239 57),(R u37 Z2287 37),Z3665,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1341,Z2389,Z3756⟩,⟨Z455,(R u96 Z1588 96),Z2646,Z3959⟩,⟨Z774,(R u37 Z1873 37),Z3105,Z4153⟩,⟨(R u21 Z1044 21),(R (R Z2166 u110 110) u122 122),Z3491,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z125 65),(R u96 (R u92 Z1438 92) 96),Z2418,Z3840⟩,⟨Z502,Z1730,(R u114 Z2797 114),Z4027⟩,⟨(R u96 Z817 96),(R u101 Z1938 101),(R (R (R Z3205 u110 110) u122 122) u128 128),(R u96 Z817 96)⟩,⟨(R u85 Z1109 85),Z2219,Z3564,(R u85 Z1109 85)⟩⟩,⟨⟨Z163,Z1507,(R (R Z2482 u110 110) u128 128),Z3895⟩,⟨Z558,Z1774,(R u57 Z2926 57),Z4056⟩,⟨(R u114 Z929 114),Z2011,(R u64 Z3270 64),(R u114 Z929 114)⟩,⟨(R u85 Z1168 85),Z2264,Z3620,(R u85 Z1168 85)⟩⟩,⟨⟨Z332,Z1545,Z2594,Z3933⟩,⟨Z660,Z1819,(R u57 Z2952 57),(R (R Z4120 u56 56) u120 120)⟩,⟨Z981,(R u121 Z2093 121),Z3351,Z981⟩,⟨(R u57 Z1251 57),(R u101 Z2322 101),Z3689,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z1366 u11 11) u28 28) u59 59),Z2399,Z3765⟩,⟨Z469,Z1596,Z2657,Z3965⟩,⟨Z781,(R u101 Z1889 101),(R u57 Z3118 57),Z4165⟩,⟨(R u85 Z1066 85),Z2170,Z3501,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1452 21),Z2427,Z3861⟩,⟨Z508,Z1751,(R (R Z2830 u53 53) u56 56),Z4034⟩,⟨(R u96 Z823 96),(R u37 Z1960 37),Z3211,(R u96 Z823 96)⟩,⟨Z1129,Z2250,Z3572,Z1129⟩⟩,⟨⟨Z179,(R Z1524 u32 32),(R Z2486 u128 128),Z3906⟩,⟨(R (R Z587 u11 11) u44 44),Z1796,(R u121 Z2935 121),Z4063⟩,⟨Z944,Z2046,Z3319,Z944⟩,⟨Z1182,Z2269,Z3644,Z1182⟩⟩,⟨⟨(R Z350 u69 69),Z1566,(R Z2616 u59 59),Z3939⟩,⟨(R Z670 u69 69),Z1834,(R u121 Z3027 121),Z4124⟩,⟨Z992,(R u121 Z2106 121),Z3399,Z992⟩,⟨Z1288,Z2340,Z3713,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1312 u28 28),Z2348,Z3722⟩,⟨Z401,(R u96 Z1580 96),Z2636,Z3949⟩,⟨(R Z721 u110 110),Z1846,(R u121 Z3038 121),Z4132⟩,⟨(R Z1011 u28 28),(R Z2139 u44 44),Z3437,(R Z1011 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 (R u92 Z1425 92) 96),Z2411,Z3784⟩,⟨Z475,(R u96 Z1635 96),Z2681,Z3978⟩,⟨Z795,(R u37 Z1906 37),(R u121 Z3138 121),Z795⟩,⟨(R u21 Z1081 21),Z2198,Z3521,(R u21 Z1081 21)⟩⟩,⟨⟨Z155,(R u85 Z1475 85),Z2439,Z3868⟩,⟨Z547,(R u114 Z1757 114),(R (R Z2855 u117 117) u120 120),Z4043⟩,⟨(R (R Z908 u17 17) u50 50),(R u101 Z1986 101),(R Z3258 u128 128),(R (R Z908 u17 17) u50 50)⟩,⟨(R u21 Z1144 21),Z2256,Z3589,(R u21 Z1144 21)⟩⟩,⟨⟨Z284,(R u96 Z1537 96),(R u114 Z2579 114),Z3922⟩,⟨(R u92 Z601 92),Z1801,(R u121 Z2941 121),Z4107⟩,⟨(R Z959 u17 17),(R Z2060 u120 120),Z3327,(R Z959 u17 17)⟩,⟨(R u96 Z1219 96),Z2276,Z3658,(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u92 Z1326 92),Z2385,Z3746⟩,⟨(R u65 Z443 65),(R u96 Z1585 96),Z2643,Z3954⟩,⟨Z734,Z1867,Z3052,Z4140⟩,⟨(R u92 Z1017 92),Z2147,Z3469,(R u92 Z1017 92)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 (R u92 Z1432 92) 96),Z2415,Z3825⟩,⟨Z492,Z1712,(R Z2698 u120 120),Z4022⟩,⟨(R u96 Z809 96),(R u101 Z1934 101),Z3168,(R u96 Z809 96)⟩,⟨(R u85 Z1106 85),Z2214,Z3543,(R u85 Z1106 85)⟩⟩,⟨⟨Z159,Z1496,Z2466,Z3875⟩,⟨Z555,Z1770,(R u57 Z2918 57),Z4049⟩,⟨Z926,(R u101 Z1996 101),(R Z3262 u128 128),Z926⟩,⟨(R u85 Z1159 85),Z2261,Z3608,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u96 Z1541 96),(R (R u114 Z2589 114) u122 122),Z3929⟩,⟨Z647,(R Z1813 u97 97),(R u57 Z2947 57),Z4114⟩,⟨Z972,(R u57 Z2074 57),Z3337,Z972⟩,⟨(R u57 Z1242 57),(R u37 Z2290 37),Z3666,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1363 u28 28) u59 59),Z2390,Z3757⟩,⟨Z459,(R u96 Z1589 96),Z2647,Z3960⟩,⟨Z775,(R u37 Z1875 37),(R u57 Z3111 57),(R (R Z4162 u56 56) u120 120)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2167 u122 122),Z3495,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z126 65),(R u96 (R u92 Z1439 92) 96),Z2420,Z3854⟩,⟨Z503,(R (R Z1735 u33 33) u50 50),(R u114 Z2798 114),(R (R Z4030 u56 56) u120 120)⟩,⟨Z818,(R u101 Z1941 101),(R (R Z3206 u122 122) u128 128),Z818⟩,⟨(R u85 Z1111 85),Z2220,Z3566,(R u85 Z1111 85)⟩⟩,⟨⟨Z172,Z1517,(R Z2483 u110 110),Z3896⟩,⟨Z559,Z1775,(R u57 Z2927 57),Z4058⟩,⟨(R Z930 u81 81),Z2016,(R u64 Z3276 64),(R Z930 u81 81)⟩,⟨(R u85 Z1170 85),Z2265,Z3632,(R u85 Z1170 85)⟩⟩,⟨⟨Z334,Z1546,Z2604,(R (R Z3936 u56 56) u120 120)⟩,⟨Z663,Z1821,(R u57 Z2953 57),Z4121⟩,⟨Z982,(R u121 Z2096 121),Z3372,Z982⟩,⟨(R u121 Z1274 121),(R Z2325 u110 110),Z3707,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u92 Z1369 92),Z2400,Z3767⟩,⟨Z471,Z1597,Z2667,Z3969⟩,⟨Z782,(R u101 Z1891 101),(R u57 Z3124 57),Z4166⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2191 u44 44) u59 59),Z3505,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z139,(R u21 Z1456 21),Z2428,Z3862⟩,⟨Z509,(R u114 Z1752 114),Z2849,Z4038⟩,⟨Z883,(R u37 Z1969 37),(R u64 Z3221 64),Z883⟩,⟨(R u21 Z1130 21),Z2251,Z3574,(R u21 Z1130 21)⟩⟩,⟨⟨Z182,(R u96 Z1527 96),(R (R Z2487 u110 110) u128 128),(R (R Z3914 u56 56) u120 120)⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z1797,(R u121 Z2936 121),Z4064⟩,⟨Z945,Z2048,Z3321,Z945⟩,⟨Z1194,Z2271,Z3649,Z1194⟩⟩,⟨⟨(R Z352 u69 69),Z1570,(R Z2618 u59 59),Z3940⟩,⟨Z671,(R Z1839 u44 44),(R u121 Z3028 121),Z4126⟩,⟨Z993,(R Z2112 u97 97),Z3408,Z993⟩,⟨Z1305,Z2341,Z3715,Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1314 u28 28),Z2353,Z3724⟩,⟨Z405,(R u96 Z1582 96),Z2639,Z3950⟩,⟨(R Z722 u110 110),Z1849,(R u121 Z3039 121),Z4134⟩,⟨(R Z1013 u28 28),(R Z2140 u44 44),Z3439,(R Z1013 u28 28)⟩⟩,⟨⟨Z87,(R u96 (R u92 Z1426 92) 96),Z2412,Z3789⟩,⟨Z478,(R u96 (R u92 Z1638 92) 96),(R u114 Z2687 114),Z3979⟩,⟨(R Z800 u32 32),(R u37 Z1907 37),(R u121 Z3143 121),(R Z800 u32 32)⟩,⟨(R u21 Z1082 21),Z2201,Z3522,(R u21 Z1082 21)⟩⟩,⟨⟨Z156,(R u85 Z1481 85),(R u64 Z2445 64),Z3870⟩,⟨Z550,(R u114 Z1758 114),(R (R Z2856 u117 117) u120 120),(R (R Z4046 u56 56) u120 120)⟩,⟨(R u114 Z922 114),(R u101 Z1987 101),(R Z3259 u128 128),(R u114 Z922 114)⟩,⟨Z1154,Z2257,Z3598,Z1154⟩⟩,⟨⟨Z288,(R u96 Z1538 96),(R u114 Z2580 114),Z3923⟩,⟨(R Z640 u5 5),Z1808,(R u121 Z2942 121),(R (R Z4110 u56 56) u120 120)⟩,⟨(R Z962 u17 17),Z2064,Z3328,(R Z962 u17 17)⟩,⟨(R u96 Z1222 96),(R u37 Z2278 37),Z3661,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u92 Z1328 92),Z2387,Z3749⟩,⟨(R u65 Z449 65),(R u96 Z1586 96),Z2644,(R (R Z3957 u56 56) u120 120)⟩,⟨Z771,Z1868,(R (R (R Z3076 u28 28) u44 44) u59 59),(R (R Z4150 u56 56) u120 120)⟩,⟨(R u92 Z1020 92),Z2158,Z3470,(R u92 Z1020 92)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 (R u92 Z1433 92) 96),Z2416,Z3830⟩,⟨Z495,Z1723,Z2753,Z4023⟩,⟨(R u96 Z811 96),(R u101 Z1935 101),(R u64 Z3174 64),(R u96 Z811 96)⟩,⟨(R u85 Z1107 85),Z2217,Z3545,(R u85 Z1107 85)⟩⟩,⟨⟨Z160,Z1500,Z2468,Z3876⟩,⟨Z556,Z1771,(R u57 Z2924 57),Z4053⟩,⟨(R u114 Z927 114),(R u101 Z1998 101),(R u64 Z3265 64),(R u114 Z927 114)⟩,⟨(R u85 Z1166 85),Z2262,Z3610,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z326 u5 5),(R u96 Z1542 96),(R (R u114 Z2591 114) u122 122),Z3930⟩,⟨Z648,(R Z1814 u97 97),(R u57 Z2949 57),Z4115⟩,⟨Z979,(R u57 Z2076 57),Z3339,Z979⟩,⟨(R u57 Z1245 57),(R u101 Z2317 101),Z3668,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1364 u11 11) u28 28) u59 59),Z2394,Z3763⟩,⟨Z462,Z1591,Z2655,Z3963⟩,⟨Z777,(R u37 Z1879 37),(R u57 Z3112 57),(R (R Z4163 u56 56) u120 120)⟩,⟨(R u85 Z1060 85),(R (R Z2168 u110 110) u122 122),Z3496,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1444 92),Z2424,Z3858⟩,⟨Z505,Z1749,(R (R Z2803 u117 117) u120 120),Z4031⟩,⟨(R u96 Z819 96),(R Z1957 u110 110),(R (R (R Z3207 u110 110) u122 122) u128 128),(R u96 Z819 96)⟩,⟨(R u85 Z1112 85),Z2221,Z3569,(R u85 Z1112 85)⟩⟩,⟨⟨Z174,Z1518,(R (R Z2484 u110 110) u128 128),Z3897⟩,⟨Z565,Z1782,(R u57 Z2928 57),(R (R Z4061 u56 56) u120 120)⟩,⟨Z936,(R Z2035 u56 56),Z3317,Z936⟩,⟨(R u85 Z1171 85),Z2266,Z3637,(R u85 Z1171 85)⟩⟩,⟨⟨Z346,Z1553,Z2610,Z3937⟩,⟨(R Z665 u69 69),Z1822,(R u57 Z2956 57),Z4122⟩,⟨(R Z983 u81 81),(R u121 Z2100 121),Z3384,(R Z983 u81 81)⟩,⟨(R u121 Z1277 121),Z2330,Z3708,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u92 Z1372 92),Z2401,Z3769⟩,⟨Z472,Z1598,(R u114 Z2675 114),Z3972⟩,⟨Z784,(R u101 Z1895 101),(R Z3129 u53 53),Z4167⟩,⟨Z1076,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3512,Z1076⟩⟩,⟨⟨Z141,(R u21 Z1461 21),Z2434,Z3863⟩,⟨Z511,Z1753,Z2850,Z4039⟩,⟨Z894,(R u37 Z1972 37),Z3227,Z894⟩,⟨(R u21 Z1131 21),Z2252,Z3577,(R u21 Z1131 21)⟩⟩,⟨⟨Z192,(R u96 Z1529 96),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3915⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z1798,(R u121 Z2937 121),Z4103⟩,⟨Z946,Z2050,Z3322,Z946⟩,⟨(R (R Z1206 u32 32) u56 56),Z2273,Z3651,(R (R Z1206 u32 32) u56 56)⟩⟩,⟨⟨Z376,Z1571,(R Z2619 u59 59),Z3943⟩,⟨Z681,(R Z1842 u44 44),(R u121 Z3029 121),(R (R Z4129 u56 56) u120 120)⟩,⟨Z999,Z2117,Z3432,Z999⟩,⟨(R Z1309 u28 28),Z2342,Z3716,(R Z1309 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u92 Z1316 92),Z2382,Z3742⟩,⟨(R Z429 u11 11),(R u96 Z1583 96),Z2641,Z3951⟩,⟨(R Z723 u110 110),Z1865,(R u121 Z3040 121),(R (R Z4137 u56 56) u120 120)⟩,⟨(R Z1014 u28 28),(R Z2141 u44 44),Z3446,(R Z1014 u28 28)⟩⟩,⟨⟨Z88,(R u96 (R u92 Z1427 92) 96),Z2413,Z3792⟩,⟨Z479,(R u96 (R u92 Z1644 92) 96),(R u114 Z2688 114),Z4017⟩,⟨(R Z801 u32 32),(R u37 Z1910 37),(R u121 Z3144 121),(R Z801 u32 32)⟩,⟨(R u21 Z1084 21),Z2205,Z3524,(R u21 Z1084 21)⟩⟩,⟨⟨Z157,(R u85 Z1484 85),(R u64 Z2451 64),Z3871⟩,⟨Z551,(R Z1760 u97 97),(R u57 Z2916 57),Z4047⟩,⟨(R u114 Z924 114),(R u101 Z1988 101),(R Z3260 u128 128),(R u114 Z924 114)⟩,⟨(R u85 Z1156 85),Z2258,Z3601,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u96 Z1539 96),(R u114 Z2586 114),Z3924⟩,⟨(R Z642 u5 5),Z1810,(R u121 Z2944 121),Z4111⟩,⟨Z969,(R u57 Z2067 57),Z3331,Z969⟩,⟨Z1235,(R u37 Z2284 37),Z3663,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1339 u122 122),Z2388,Z3752⟩,⟨(R u65 Z450 65),(R u96 Z1587 96),Z2645,Z3958⟩,⟨Z773,Z1869,(R (R Z3099 u122 122) u128 128),Z4151⟩,⟨Z1038,(R (R Z2164 u110 110) u122 122),Z3488,Z1038⟩⟩,⟨⟨(R u65 Z116 65),(R u96 (R u92 Z1437 92) 96),Z2417,Z3833⟩,⟨Z500,Z1727,(R u114 Z2796 114),Z4025⟩,⟨(R u96 Z813 96),(R u101 Z1937 101),Z3183,(R u96 Z813 96)⟩,⟨(R u85 Z1108 85),Z2218,Z3563,(R u85 Z1108 85)⟩⟩,⟨⟨Z161,Z1506,Z2479,Z3881⟩,⟨Z557,Z1773,(R u57 Z2925 57),Z4055⟩,⟨(R u114 Z928 114),(R u101 Z1999 101),(R u64 Z3267 64),(R u114 Z928 114)⟩,⟨(R u85 Z1167 85),Z2263,Z3613,(R u85 Z1167 85)⟩⟩,⟨⟨Z331,Z1543,(R (R u114 Z2592 114) u122 122),Z3931⟩,⟨Z650,Z1818,(R u57 Z2950 57),Z4117⟩,⟨Z980,(R u57 Z2080 57),Z3341,Z980⟩,⟨(R u57 Z1248 57),(R u101 Z2320 101),Z3670,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1365 u11 11) u28 28) u59 59),Z2395,Z3764⟩,⟨Z463,Z1592,Z2656,Z3964⟩,⟨Z778,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3117 57),(R (R Z4164 u56 56) u120 120)⟩,⟨(R u85 Z1062 85),(R (R Z2169 u110 110) u122 122),Z3500,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1449 21),Z2425,Z3859⟩,⟨Z506,(R u114 Z1750 114),Z2806,Z4033⟩,⟨(R u96 Z822 96),Z1958,(R (R (R Z3210 u110 110) u122 122) u128 128),(R u96 Z822 96)⟩,⟨Z1128,Z2222,Z3570,Z1128⟩⟩,⟨⟨Z176,Z1519,(R (R Z2485 u110 110) u128 128),Z3900⟩,⟨Z576,(R Z1788 u33 33),(R (R u57 Z2929 57) u59 59),Z4062⟩,⟨Z941,Z2042,Z3318,Z941⟩,⟨Z1180,Z2267,Z3641,Z1180⟩⟩,⟨⟨(R Z349 u69 69),Z1565,(R Z2615 u59 59),Z3938⟩,⟨(R Z669 u69 69),Z1828,(R u121 Z3026 121),Z4123⟩,⟨Z989,(R u121 Z2102 121),Z3385,Z989⟩,⟨(R Z1282 u81 81),Z2335,Z3710,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1393,Z2406,Z3773⟩,⟨Z473,Z1599,(R u114 Z2676 114),Z3974⟩,⟨Z788,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3132 121),Z788⟩,⟨(R u21 Z1077 21),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3515,(R u21 Z1077 21)⟩⟩,⟨⟨Z149,(R u21 Z1462 21),Z2435,Z3864⟩,⟨Z542,(R u114 Z1754 114),Z2851,Z4040⟩,⟨Z897,(R u37 Z1973 37),Z3231,Z897⟩,⟨(R u21 Z1133 21),Z2254,Z3578,(R u21 Z1133 21)⟩⟩,⟨⟨Z193,(R u96 Z1530 96),(R u121 (R u114 Z2516 114) 121),Z3918⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z1799,(R u121 Z2939 121),Z4104⟩,⟨Z954,Z2052,Z3323,Z954⟩,⟨(R u96 Z1213 96),Z2274,Z3653,(R u96 Z1213 96)⟩⟩,⟨⟨Z377,Z1572,Z2626,Z3944⟩,⟨(R Z719 u110 110),(R Z1843 u44 44),(R u121 Z3036 121),Z4130⟩,⟨Z1001,Z2135,Z3433,Z1001⟩,⟨(R Z1310 u28 28),Z2346,Z3718,(R Z1310 u28 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
