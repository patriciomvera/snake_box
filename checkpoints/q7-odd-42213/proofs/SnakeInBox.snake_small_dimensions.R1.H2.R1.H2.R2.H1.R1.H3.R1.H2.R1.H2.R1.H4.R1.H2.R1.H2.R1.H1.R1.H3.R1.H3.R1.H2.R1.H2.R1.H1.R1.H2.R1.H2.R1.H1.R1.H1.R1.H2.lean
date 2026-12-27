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
private def s2611504 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277151) (lf 57349) (lf 57349)) (lf 417827) (lf 127007486189767) (lf 8781695141208057757862)) (node (node (lf 110512261111943) (lf 10201096216) (lf 110512261111943) (lf 110512261111943)) (lf 3020201997) (lf 7449862223) (lf 679987)) (node (node (lf 46731190509573) (lf 1925283) (lf 46731190509573) (lf 46731190509573)) (lf 103915996881045) (lf 119311441748167) (lf 140204578824415)) (node (node (lf 120409073868947) (lf 117661166649416) (lf 120409073868947) (lf 120409073868947)) (lf 1564735) (lf 53332690001951) (lf 3408169))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (lf 12148056197) (lf 12101424440460528091144) (lf 15638257865)) (node (node (lf 112711552868493) (lf 98966515908636) (lf 112711552868493) (lf 112711552868493)) (lf 4228243495) (lf 5436416017) (lf 7852433461)) (node (node (lf 117110136283269) (lf 11275165736) (lf 117110136283269) (lf 117110136283269)) (lf 2039991) (lf 136904298930391) (lf 1024097)) (node (node (lf 846764701413228684) (lf 123159664394326) (lf 846764701413228684) (lf 846764701413228684)) (lf 140200551866551) (lf 140202699612375) (lf 3359031))) (node (node (node (lf 7231862348606289805445) (lf 3342715) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338427527) (lf 8560262142083443769480) (lf 1941613)) (node (node (lf 927837190414786694) (lf 100066161770526) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288670225) (lf 6107619411) (lf 136905708339416)) (node (node (lf 118209782145159) (lf 139650057355316) (lf 118209782145159) (lf 118209782145159)) (lf 12819341499) (lf 8265118743802991411352) (lf 3383707)) (node (node (lf 8191210140077751713934) (lf 138553901154406) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 680003) (lf 123709958062240) (lf 3162439))) (node (node (node (lf 1122313) (lf 116557896908816) (lf 1122313) (lf 1122313)) (lf 876589) (lf 5436448837) (lf 1144045712696983758)) (node (node (lf 10403094675) (lf 12215148598) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 102762974726246480931749908) (lf 8389615677)) (node (node (lf 14563877013) (lf 14228676692) (lf 14563877013) (lf 14563877013)) (lf 12685107357) (lf 68725718605909) (lf 3277083)) (node (lf 10805829785) (lf 13490495621) (lf 129757540286628) (lf 3375445)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195235) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1466531) (lf 127007083520135) (lf 1908841)) (node (node (lf 92919001325701) (lf 117657945423896) (lf 92919001325701) (lf 92919001325701)) (lf 11879686309) (lf 14027448463) (lf 2023635)) (node (node (lf 86321931657363) (lf 16912769148) (lf 86321931657363) (lf 86321931657363)) (lf 170428463505458) (lf 135804250415255) (lf 1148555360443678910)) (node (node (lf 981886983818403986) (lf 15772221512) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823216672815) (lf 52232641437727) (lf 3244331))) (node (node (node (lf 4630683653) (lf 3539315) (lf 4630683653) (lf 4630683653)) (lf 56628003282983) (lf 114912455614661) (lf 128108608430249)) (node (node (lf 918828892453732493) (lf 109961632350236) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040468655) (lf 123709085556937) (lf 16712130743)) (node (node (lf 7822230218758660702340) (lf 139649252048936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16711590057) (lf 136903762043033) (lf 3187075)) (node (node (lf 34636831121435) (lf 136353804124246) (lf 34636831121435) (lf 34636831121435)) (lf 140200551833759) (lf 140202699579551) (lf 3522871))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (lf 22542605918217) (lf 745551) (lf 15906480301)) (node (node (lf 82209907429028706310520840) (lf 116558836432926) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 11879686313) (lf 14295916691) (lf 8523833435)) (node (node (lf 1253401) (lf 116560447045686) (lf 1253401) (lf 1253401)) (lf 12550824091) (lf 6376104027) (lf 3522833)) (node (node (lf 53328528793629) (lf 16912449643) (lf 53328528793629) (lf 53328528793629)) (lf 1728707) (lf 1859683) (lf 3342663))) (node (node (node (lf 22541666164741) (lf 9664552976) (lf 22541666164741) (lf 22541666164741)) (lf 1433773) (lf 5167947789) (lf 909361)) (node (node (lf 14161240211) (lf 13422362659) (lf 14161240211) (lf 14161240211)) (lf 6863008549520194945170) (lf 119311307415701) (lf 114852565098911132447113276)) (node (node (lf 17044376608787) (lf 15033983072) (lf 17044376608787) (lf 17044376608787)) (lf 139100906021021) (lf 53332555767837) (lf 3178785)) (node (lf 88521223381137) (lf 14295801989) (lf 56631493189671) (lf 3490133)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (lf 29139809902597) (lf 127008023044231) (lf 66527500755017)) (node (node (lf 7379454313395251101828) (lf 15771828248) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218149) (lf 16040845519) (lf 1859795)) (node (node (lf 117110136283283) (lf 100066832859176) (lf 117110136283283) (lf 117110136283283)) (lf 12819292327) (lf 9076770979996205891734) (lf 9408965512754617893054)) (node (node (lf 51131384569883) (lf 117661971955796) (lf 51131384569883) (lf 51131384569883)) (lf 12819325087) (lf 140202833862875) (lf 3391789))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (lf 56628540203047) (lf 128107132035269) (lf 1117020816129196200)) (node (node (lf 9961593105864873598982) (lf 126454307012636) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12819226767) (lf 1008921229322191048) (lf 16577781975)) (node (node (lf 118208171548823) (lf 109963242962996) (lf 118208171548823) (lf 118208171548823)) (lf 2039961) (lf 136903762026697) (lf 3260675)) (node (node (lf 10551960982613844549646) (lf 15033262176) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 1564849) (lf 1843297) (lf 3277117))) (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (lf 10920940892388331929608) (lf 1695949) (lf 8523735143)) (node (node (lf 7674566190327676371080) (lf 136350046027806) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 8043744303020015894674) (lf 17114833147)) (node (node (lf 153933775577108) (lf 12214689846) (lf 153933775577108) (lf 153933775577108)) (lf 33539064504349) (lf 8255168603) (lf 3490067)) (node (node (lf 53328528777241) (lf 138555109113976) (lf 53328528777241) (lf 53328528777241)) (lf 46734143692805) (lf 15906660517) (lf 3490121))) (node (node (node (lf 40133852274697) (lf 139647641436176) (lf 40133852274697) (lf 40133852274697)) (lf 1433763) (lf 14027432077) (lf 13577299093589848621104)) (node (node (lf 46730922074131) (lf 14362001443) (lf 46730922074131) (lf 46730922074131)) (lf 11363716799950764785700) (lf 117112082825364) (lf 16980590780)) (node (node (lf 10404369013426501156891) (lf 1597547) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12684992669) (lf 68725718556701) (lf 3227941)) (node (lf 123705863938193) (lf 56630151028807) (lf 13208364209916567142438) (lf 3473751)))) (node (node (node (node (lf 1335443) (lf 3539303) (lf 1335443) (lf 1335443)) (lf 12148088997) (lf 1646665) (lf 8121032745)) (node (node (lf 86321394720901) (lf 86871887822876) (lf 86321394720901) (lf 86321394720901)) (lf 8707709976289488437388) (lf 1712209) (lf 8121131093)) (node (node (lf 117110136316053) (lf 116559507521576) (lf 117110136316053) (lf 117110136316053)) (lf 1499317) (lf 119311441764553) (lf 1040505)) (node (node (lf 103914654638229) (lf 15772319828) (lf 103914654638229) (lf 103914654638229)) (lf 17114325175) (lf 123710025162911) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (lf 88859811120685952352403462) (lf 8560262142083443769540) (lf 1941739)) (node (node (lf 96217938927759) (lf 139648446742556) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 1728595) (lf 206716307144808)) (node (node (lf 118209782145171) (lf 126455917625396) (lf 118209782145171) (lf 118209782145171)) (lf 8254890043) (lf 123709622395033) (lf 3416479)) (node (node (lf 8191075032088930599054) (lf 139653010145376) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 104466222547104) (lf 123710025179345) (lf 3547567))) (node (node (node (lf 11208417415) (lf 100065222246416) (lf 11208417415) (lf 11208417415)) (lf 15637749925) (lf 1794255) (lf 140203773452495)) (node (node (lf 7674638256168252833928) (lf 11275624488) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 12544308438262509879364) (lf 17114816699)) (node (node (lf 10268893333) (lf 139650191573046) (lf 10268893333) (lf 10268893333)) (lf 68723570810909) (lf 14698569883) (lf 3408153)) (node (lf 88521357631641) (lf 117111747322053) (lf 15906414757) (lf 3244363))) (node (node (node (lf 84122371432583) (lf 10939990040) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 1062963875027648652) (lf 1007699)) (node (node (lf 46731190542357) (lf 15435874339) (lf 46731190542357) (lf 46731190542357)) (lf 11363716799950764670996) (lf 188022797295698) (lf 8523604031)) (node (node (lf 102814874558611) (lf 16913031292) (lf 102814874558611) (lf 102814874558611)) (lf 139100905971885) (lf 1826911) (lf 3211559)) (node (lf 15100813457) (lf 56630687948871) (lf 127008828350631) (lf 3244381))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (lf 811043) (lf 113812943986823) (lf 9076843046387410583718)) (node (node (lf 84122371432581) (lf 13087473688) (lf 84122371432581) (lf 84122371432581)) (lf 7315234853) (lf 14027448519) (lf 13651140117477859147826)) (node (node (lf 46732801187861) (lf 16643981347) (lf 46732801187861) (lf 46732801187861)) (lf 846776247694688404) (lf 122610110881991) (lf 140204578824383)) (node (node (lf 837756402579759250) (lf 123158724870216) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576148511) (lf 69825364451415) (lf 3457321))) (node (node (node (lf 2483101701) (lf 3359091) (lf 2483101701) (lf 2483101701)) (lf 6641602578041397330052) (lf 12101532526851584983048) (lf 15638257833)) (node (node (lf 112710479093893) (lf 100066027552796) (lf 112710479093893) (lf 112710479093893)) (lf 7449468967) (lf 123709085573321) (lf 17114800375)) (node (node (lf 6641530511650192507012) (lf 15771959336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1482921) (lf 123709622509721) (lf 991329)) (node (node (lf 846763051944411276) (lf 126458199326806) (lf 846763051944411276) (lf 846763051944411276)) (lf 140200551866527) (lf 140202699612319) (lf 3408183))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (lf 127005875298439) (lf 8560262142083443753096) (lf 8389501005)) (node (node (lf 927837191354318991) (lf 10603749406) (lf 927837191354318991) (lf 927837191354318991)) (lf 11879702697) (lf 5839151123) (lf 2056315)) (node (node (lf 6715326495144419672198) (lf 12214362166) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685107379) (lf 9150562459341049888920) (lf 3178761)) (node (node (lf 1318945) (lf 139653412798566) (lf 1318945) (lf 1318945)) (lf 811075) (lf 123709957996704) (lf 3211591))) (node (node (node (lf 22541666164743) (lf 117657408552976) (lf 22541666164743) (lf 22541666164743)) (lf 483363) (lf 6241787981) (lf 1076488969238724782)) (node (node (lf 14161191059) (lf 1597475) (lf 14161191059) (lf 14161191059)) (lf 12550856883) (lf 12544308438262509764628) (lf 8389501021)) (node (node (lf 14563877001) (lf 14362001475) (lf 14563877001) (lf 14563877001)) (lf 16980091067) (lf 51133398294557) (lf 3293467)) (node (lf 123705863954585) (lf 14295867589) (lf 129757942939812) (lf 3391829)))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (lf 1859747) (lf 127008023109831) (lf 8121032807)) (node (node (lf 110511187370117) (lf 123155503644696) (lf 110511187370117) (lf 110511187370117)) (lf 15906250925) (lf 14966972615) (lf 2056419)) (node (node (lf 117108257235091) (lf 17046683683) (lf 117108257235091) (lf 117108257235091)) (lf 170427993702438) (lf 9076798002144061571270) (lf 1148555360443547838)) (node (node (lf 981886983952621714) (lf 136352864600136) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216672799) (lf 69825364418591) (lf 3260715))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (lf 30239321546759) (lf 119310502125765) (lf 16712016073)) (node (node (lf 918828892453707908) (lf 116558702215196) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 114912724066449) (lf 17114783975)) (node (node (lf 7822230220957885309060) (lf 100067638165556) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16711590041) (lf 123709622493385) (lf 3195139)) (node (node (lf 52231030448159) (lf 138552827412566) (lf 52231030448159) (lf 52231030448159)) (lf 140200551768223) (lf 140202699514015) (lf 3359035))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (lf 10920688686960707141640) (lf 745539) (lf 139104127393965)) (node (node (lf 82209907429036952849072140) (lf 117658348077086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879686289) (lf 14698602707) (lf 8523833403)) (node (node (lf 18143619751945) (lf 117659958689846) (lf 18143619751945) (lf 18143619751945)) (lf 16845856923) (lf 6241869907) (lf 3358995)) (node (node (lf 18144022437905) (lf 16913358972) (lf 18144022437905) (lf 18144022437905)) (lf 1859779) (lf 13060772241828601151522) (lf 3375433))) (node (node (node (lf 40133852209157) (lf 15771762704) (lf 40133852209157) (lf 40133852209157)) (lf 1417379) (lf 7315628109) (lf 893033)) (node (node (lf 1220629) (lf 13423108168) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 118761551708356) (lf 139105067180221)) (node (node (lf 32437673631771) (lf 15435874371) (lf 32437673631771) (lf 32437673631771)) (lf 12685058221) (lf 68725987057693) (lf 3211553)) (node (lf 10805813401) (lf 7822338331541218279556) (lf 13208364209916567371846) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (lf 10773096719422698307588) (lf 7896134315035445444742) (lf 66527500754985)) (node (node (lf 7379454317793297612932) (lf 136349643374616) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12684992653) (lf 14966972559) (lf 1728691)) (node (node (lf 86321931657349) (lf 11274838056) (lf 86321931657349) (lf 86321931657349)) (lf 12282290327) (lf 9076798002144061472918) (lf 8523849849)) (node (node (lf 51129505521685) (lf 123159530176596) (lf 51129505521685) (lf 51129505521685)) (lf 17114325179) (lf 123710025195679) (lf 3277107))) (node (node (node (lf 13221568645) (lf 3473785) (lf 13221568645) (lf 13221568645)) (lf 56628540137479) (lf 119310502109321) (lf 909419)) (node (node (lf 87420906365063) (lf 10469859356) (lf 87420906365063) (lf 87420906365063)) (lf 16040583343) (lf 941365585509941392) (lf 16577781943)) (node (node (lf 118207768879239) (lf 116560312827956) (lf 118207768879239) (lf 118207768879239)) (lf 1116992775226982552) (lf 119311307448473) (lf 3293443)) (node (node (lf 88521357615255) (lf 15772418144) (lf 88521357615255) (lf 88521357615255)) (lf 1564833) (lf 6510338141) (lf 3277119))) (node (node (node (lf 10134610055) (lf 86871082516496) (lf 10134610055) (lf 10134610055)) (lf 10920940892388331913224) (lf 1679555) (lf 7449927759)) (node (node (lf 7674638247921714299016) (lf 138549069316126) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691421747) (lf 1744981) (lf 16980599003)) (node (node (lf 153933305774088) (lf 15772074038) (lf 153933305774088) (lf 153933305774088)) (lf 68723570860085) (lf 6376087579) (lf 3522835)) (node (node (lf 53328528744465) (lf 139654620758136) (lf 53328528744465) (lf 53328528744465)) (lf 46734412128261) (lf 15906709701) (lf 3539273))) (node (node (node (lf 40134926016521) (lf 85772107743256) (lf 40134926016521) (lf 40134926016521)) (lf 1532079) (lf 15906480325) (lf 958563)) (node (node (lf 46731190509587) (lf 14362632278) (lf 46731190509587) (lf 46731190509587)) (lf 11363716799950764785684) (lf 118761551593620) (lf 16980476092)) (node (node (lf 87421711769747) (lf 16643981379) (lf 87421711769747) (lf 87421711769747)) (lf 16980091053) (lf 105180088500219139439820828) (lf 3260709)) (node (lf 15100813469) (lf 56630687899719) (lf 13208364209366475784230) (lf 3490135)))) (node (node (node (node (lf 1597587) (lf 3211631) (lf 1597587) (lf 1597587)) (lf 11342749829) (lf 44535120453701) (lf 7047028777)) (node (node (lf 112709673787525) (lf 10469269532) (lf 112709673787525) (lf 112709673787525)) (lf 1433647) (lf 5436465225) (lf 8121131061)) (node (node (lf 99516339626117) (lf 117659019165736) (lf 99516339626117) (lf 99516339626117)) (lf 16711606453) (lf 136903762043093) (lf 1040481)) (node (node (lf 6936696433977169445004) (lf 136353669906516) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12819226783) (lf 140202833862863) (lf 3473717))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 7969930299079227113608) (lf 1958123)) (node (node (lf 113810124972175) (lf 10940039198) (lf 113810124972175) (lf 113810124972175)) (lf 3288719401) (lf 5839167571) (lf 16712130793)) (node (node (lf 100615985488007) (lf 12080472116) (lf 100615985488007) (lf 100615985488007)) (lf 4228341787) (lf 136904298930329) (lf 3482023)) (node (node (lf 8191210140627843104918) (lf 15435915366) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1597507) (lf 123710025179297) (lf 3178821))) (node (node (node (lf 13355901063) (lf 9664225296) (lf 13355901063) (lf 13355901063)) (lf 15637815465) (lf 1794243) (lf 140203773452463)) (node (node (lf 1204243) (lf 12080021539) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 12544200348022960848916) (lf 9372081034554964132026)) (node (node (lf 10268893321) (lf 13422362691) (lf 10268893321) (lf 10268893321)) (lf 11658900734477227950108) (lf 16846119067) (lf 3473689)) (node (lf 88521357631633) (lf 13758963909) (lf 129757943185604) (lf 3260747))) (node (node (node (lf 92918464454791) (lf 92369177608216) (lf 92918464454791) (lf 92918464454791)) (lf 3288703013) (lf 1695823) (lf 1007667)) (node (node (lf 29138736029701) (lf 15436374118) (lf 29138736029701) (lf 29138736029701)) (lf 12148170901) (lf 188022327492678) (lf 69827243532351)) (node (node (lf 120407060603027) (lf 17046683715) (lf 120407060603027) (lf 120407060603027)) (lf 139100905971869) (lf 53332690034775) (lf 3227943)) (node (lf 1335331) (lf 56630687883271) (lf 131407143297191) (lf 3277149))))) (node (node (node (node (node (lf 548869) (lf 3342687) (lf 548869) (lf 548869)) (lf 1351843) (lf 127008023060679) (lf 9076870068535266164902)) (node (node (lf 92918464454789) (lf 109961363914776) (lf 92918464454789) (lf 92918464454789)) (lf 4094009357) (lf 14966989007) (lf 2056439)) (node (node (lf 46732801122309) (lf 16644333688) (lf 46732801122309) (lf 46732801122309)) (lf 1499191) (lf 122610110881943) (lf 140203773386943)) (node (node (lf 981871590655615122) (lf 126457259802696) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216705591) (lf 52232909938719) (lf 3522857))) (node (node (node (lf 4630585349) (lf 3391859) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 12101532530700077023240) (lf 136904835915977)) (node (node (lf 112711552966797) (lf 10469531676) (lf 112711552966797) (lf 112711552966797)) (lf 11879702695) (lf 114912858284177) (lf 16712130791)) (node (node (lf 7822122132367603810436) (lf 136350717116456) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482905) (lf 136903762043081) (lf 1729451534465302624)) (node (node (lf 846764701413179532) (lf 14362173526) (lf 846764701413179532) (lf 846764701413179532)) (lf 105015642808479) (lf 140202699579599) (lf 3473719))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (lf 6715398561535624495238) (lf 647245) (lf 16980484301)) (node (node (lf 927837191354310790) (lf 13087522846) (lf 927837191354310790) (lf 927837191354310790)) (lf 97318524493969) (lf 14430150867) (lf 8523849851)) (node (node (lf 7895918115861830975622) (lf 13087719478) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685107355) (lf 9150593986187843141784) (lf 3211535)) (node (node (lf 18144022470681) (lf 16643981419) (lf 18144022470681) (lf 18144022470681)) (lf 1614019) (lf 1013431976446263456) (lf 3227975))) (node (node (node (lf 40133852209159) (lf 123154966773776) (lf 40133852209159) (lf 40133852209159)) (lf 876603) (lf 6241755205) (lf 1144045712696787118)) (node (node (lf 10403111059) (lf 1335363) (lf 10403111059) (lf 10403111059)) (lf 12282388627) (lf 119311307530437) (lf 8389500989)) (node (node (lf 7969714099905612644488) (lf 14362894422) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399665309) (lf 53332555767885) (lf 3326235)) (node (lf 10805829777) (lf 117111747289221) (lf 1892455) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 118211393151111) (lf 7047274569)) (node (node (lf 110512261177481) (lf 126454038577176) (lf 110512261177481) (lf 110512261177481)) (lf 12684992677) (lf 16040714439) (lf 2056403)) (node (node (lf 99516339626131) (lf 17046986878) (lf 99516339626131) (lf 99516339626131)) (lf 170428463505446) (lf 8191327264458147414166) (lf 1148555359906676926)) (node (node (lf 1286173) (lf 138551887888456) (lf 1286173) (lf 1286173)) (lf 11732696719070832476190) (lf 105785658228184424664121374) (lf 3309867))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (lf 56628540153895) (lf 114912455614601) (lf 16712016041)) (node (node (lf 25840603766799) (lf 117658213859356) (lf 25840603766799) (lf 25840603766799)) (lf 11745419407) (lf 123709085556881) (lf 17114783959)) (node (node (lf 87421443301523) (lf 12080144436) (lf 87421443301523) (lf 87421443301523)) (lf 1384601) (lf 136904298930389) (lf 3227907)) (node (node (lf 52231030431771) (lf 139652339056726) (lf 52231030431771) (lf 52231030431771)) (lf 1564861) (lf 8265145767599913156766) (lf 3178813))) (node (node (node (lf 10134560903) (lf 3211649) (lf 10134560903) (lf 10134560903)) (lf 10920940892388331929636) (lf 876635) (lf 1135037413930401964)) (node (node (lf 114910844559501) (lf 123155906297886) (lf 114910844559501) (lf 114910844559501)) (lf 11879653521) (lf 14430134419) (lf 8255135803)) (node (node (lf 1261025489527668744) (lf 123157516910646) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 9224227824150620029082) (lf 8255152219) (lf 3391763)) (node (node (lf 53328528793625) (lf 17046683755) (lf 53328528793625) (lf 53328528793625)) (lf 1613893) (lf 1892579) (lf 3408201))) (node (node (node (lf 40134925950981) (lf 136349106503696) (lf 40134925950981) (lf 40134925950981)) (lf 1532077) (lf 14027432133) (lf 893009)) (node (node (lf 15944596496403) (lf 14227767331) (lf 15944596496403) (lf 15944596496403)) (lf 33538661720085) (lf 118761551708308) (lf 16980590828)) (node (node (lf 50029859676187) (lf 15436636262) (lf 50029859676187) (lf 50029859676187)) (lf 12685058205) (lf 68725718556749) (lf 3178789)) (node (lf 123705863938201) (lf 1630279) (lf 13208364209916567371814) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (lf 10773132750418740527108) (lf 8486430125394151096454) (lf 57731273269289)) (node (node (lf 7379454317793767399558) (lf 138548666662936) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 15906349229) (lf 16040714383) (lf 1126035161941164210)) (node (node (lf 117108525703317) (lf 13087604776) (lf 117108525703317) (lf 117108525703317)) (lf 105015642742935) (lf 9076798001593970114710) (lf 1040509)) (node (node (lf 51131384602653) (lf 126458065109076) (lf 51131384602653) (lf 51131384602653)) (lf 12819292335) (lf 123710025162959) (lf 3375413))) (node (node (node (lf 10000375941) (lf 3506553) (lf 10000375941) (lf 10000375941)) (lf 88858040197222780681601030) (lf 128107132035209) (lf 876643)) (node (node (lf 96216999387271) (lf 136349911810076) (lf 96216999387271) (lf 96216999387271)) (lf 16040452239) (lf 1008921229322158224) (lf 16577650871)) (node (node (lf 100615985488019) (lf 117659824472116) (lf 100615985488019) (lf 100615985488019)) (lf 4228358203) (lf 136903762026649) (lf 3326211)) (node (node (lf 105014031999119) (lf 136354475212896) (lf 105014031999119) (lf 105014031999119)) (lf 1548465) (lf 53332690051105) (lf 3326271))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 11208351879) (lf 11208351879)) (lf 11342766245) (lf 1794253) (lf 7449927727)) (node (node (lf 7674638256168252850316) (lf 139648580960286) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959857203) (lf 51132995625029) (lf 16980598971)) (node (node (lf 153933775577096) (lf 136351656640566) (lf 153933775577096) (lf 153933775577096)) (lf 33538661785629) (lf 14967070931) (lf 3178773)) (node (node (lf 10625756950164884652056) (lf 139654889193596) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 11953832472922519257092) (lf 15906709669) (lf 3162443))) (node (node (node (lf 40134926082057) (lf 86871619387416) (lf 40134926082057) (lf 40134926082057)) (lf 1532067) (lf 13758931085) (lf 958547)) (node (node (lf 46732801122323) (lf 15033172003) (lf 46732801122323) (lf 46732801122323)) (lf 11363716796102272647188) (lf 1761367) (lf 2089087)) (node (node (lf 102815008792731) (lf 16644595832) (lf 102815008792731) (lf 102815008792731)) (lf 16980091037) (lf 105181121531399715726917660) (lf 3309861)) (node (lf 10805780625) (lf 47833655336967) (lf 131407277777095) (lf 3539287)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (lf 12148121765) (lf 40136939708425) (lf 66527500509225)) (node (node (lf 95118293082253) (lf 10940022812) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 5436448841) (lf 8389566549)) (node (node (lf 117108525670533) (lf 123156577386536) (lf 117108525670533) (lf 117108525670533)) (lf 1499305) (lf 119311441764505) (lf 1024121)) (node (node (lf 720662262378037388) (lf 138552693194836) (lf 720662262378037388) (lf 720662262378037388)) (lf 17114325167) (lf 123710025097375) (lf 3506485))) (node (node (node (lf 13221666949) (lf 3277179) (lf 13221666949) (lf 13221666949)) (lf 127004935774343) (lf 8560226109437932765320) (lf 1925347)) (node (node (lf 96217938911367) (lf 92369580261406) (lf 96217938911367) (lf 96217938911367)) (lf 26941055115281) (lf 6107603027) (lf 16712130777)) (node (node (lf 118208171532423) (lf 136351522422836) (lf 118208171532423) (lf 118208171532423)) (lf 8254906427) (lf 136903761928345) (lf 3514795)) (node (node (lf 8191210140627843104910) (lf 15772467302) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 565315) (lf 123709958062288) (lf 3260741))) (node (node (node (lf 13356032135) (lf 13087408144) (lf 13356032135) (lf 13356032135)) (lf 8560081976655523119240) (lf 1053962173398220994) (lf 131407143362735)) (node (node (lf 10109185075051814354963) (lf 12080930868) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 92484965266054652776169490) (lf 12544308438262509879316) (lf 2072701)) (node (node (lf 14563877015) (lf 13423370312) (lf 14563877015) (lf 14563877015)) (lf 11658900734477227884572) (lf 1126021967331868826) (lf 3490073)) (node (lf 10805829789) (lf 14295834821) (lf 129757943185572) (lf 3293515))) (node (node (node (lf 110510650499207) (lf 98966247473176) (lf 110510650499207) (lf 110510650499207)) (lf 4094042157) (lf 6376005711) (lf 811091)) (node (node (lf 46730922074117) (lf 1925155) (lf 46730922074117) (lf 46730922074117)) (lf 12685058197) (lf 188022797295686) (lf 69826438225983)) (node (node (lf 120407194820755) (lf 17047249022) (lf 120407194820755) (lf 120407194820755)) (lf 139100905906333) (lf 53332690001999) (lf 3309863)) (node (lf 303139) (lf 98531217785703672605851654) (lf 9076870068535266394310) (lf 3342685))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (lf 1368227) (lf 118210990497927) (lf 9076870067985174806694)) (node (node (lf 110510650499205) (lf 116558433779736) (lf 110510650499205) (lf 110510650499205)) (lf 90673421238059478307602444) (lf 16040730831) (lf 2023651)) (node (node (lf 83417800140907063963435012) (lf 16912449571) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1396149973036711974) (lf 119311441649815) (lf 1148555360443678942)) (node (node (lf 981886983952629915) (lf 13422649416) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638307647519) (lf 69825364418639) (lf 3162411))) (node (node (node (lf 2483200005) (lf 3506547) (lf 2483200005) (lf 2483200005)) (lf 30239724216359) (lf 12101532530700077006856) (lf 136904835915945)) (node (node (lf 918828891648401540) (lf 13087506460) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702671) (lf 123709085573265) (lf 16712130775)) (node (node (lf 7822230220957885309074) (lf 138549740404776) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 2039989) (lf 119311441666201) (lf 3162371)) (node (node (lf 1302559) (lf 15772336214) (lf 1302559) (lf 1302559)) (lf 140200551833775) (lf 122609976598687) (lf 3506487))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (lf 1384489) (lf 745549) (lf 16980484269)) (node (node (lf 1187857) (lf 109961766567966) (lf 1187857) (lf 1187857)) (lf 11879702673) (lf 14698586323) (lf 8389615707)) (node (node (lf 7896026202252887867526) (lf 109963377180726) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12819325107) (lf 1794139) (lf 3244303)) (node (node (lf 18144022470673) (lf 16644923512) (lf 18144022470673) (lf 18144022470673)) (lf 1630403) (lf 123709555343520) (lf 3293511))) (node (node (node (lf 40134925950983) (lf 126453501706256) (lf 40134925950983) (lf 40134925950983)) (lf 10994736881380318609442) (lf 7315497029) (lf 909393)) (node (node (lf 12013756563) (lf 1597603) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 119311307530389) (lf 8389369917)) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (lf 139100906021045) (lf 68725987057749) (lf 3490079)) (node (lf 15100813471) (lf 13758931077) (lf 57731273482279) (lf 3473749)))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 1335429) (lf 1335429)) (lf 29140078370853) (lf 127007486173319) (lf 7047274537)) (node (node (lf 110512261243017) (lf 10201423896) (lf 110512261243017) (lf 110512261243017)) (lf 11611185293) (lf 13893165199) (lf 2056371)) (node (node (lf 117108525670547) (lf 98967321215016) (lf 117108525670547) (lf 117108525670547)) (lf 12282388631) (lf 9076798002144061571222) (lf 1148553160883421374)) (node (node (lf 33537319477275) (lf 139651399532616) (lf 33537319477275) (lf 33537319477275)) (lf 12819325111) (lf 123710025195735) (lf 3326251))) (node (node (node (lf 10000343173) (lf 3408249) (lf 10000343173) (lf 10000343173)) (lf 56627600613383) (lf 119311039013061) (lf 15638012073)) (node (node (lf 43432789811215) (lf 123155772080156) (lf 43432789811215) (lf 43432789811215)) (lf 16040452263) (lf 123709085524113) (lf 17114783927)) (node (node (lf 87421443301511) (lf 13087703092) (lf 87421443301511) (lf 87421443301511)) (lf 2039977) (lf 123709622493337) (lf 3252619)) (node (node (lf 10551960982613844549658) (lf 126458870415456) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 12819341473) (lf 9371950412022486253726) (lf 3244349))) (node (node (node (lf 11208302727) (lf 83572547584016) (lf 11208302727) (lf 11208302727)) (lf 10920940888539839889416) (lf 12175328519692063703106) (lf 1957999)) (node (node (lf 6493974569610265067656) (lf 126454441230366) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 797232803100295312) (lf 14698569875) (lf 114248139091603012690067514)) (node (node (lf 1261025489527668744) (lf 126456051843126) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1548349) (lf 6376087635) (lf 3473683)) (node (node (lf 18143888220177) (lf 17047576702) (lf 18143888220177) (lf 18143888220177)) (lf 46734412161093) (lf 15906709731) (lf 3457353))) (node (node (node (lf 22541666230281) (lf 138548129792016) (lf 22541666230281) (lf 22541666230281)) (lf 1925293) (lf 15906513101) (lf 663601)) (node (node (lf 29138736029715) (lf 14228414548) (lf 29138736029715) (lf 29138736029715)) (lf 11363464594523139899412) (lf 972894631594852500) (lf 139105000063164)) (node (node (lf 10404368998033204142098) (lf 1925187) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16980091061) (lf 51132995575837) (lf 3195173)) (node (lf 10805813393) (lf 47834058006599) (lf 13208337187768711561254) (lf 3408215)))) (node (node (node (node (lf 1597575) (lf 3506535) (lf 1597575) (lf 1597575)) (lf 11611218085) (lf 8486466157489704943750) (lf 8121032777)) (node (node (lf 7379454317793767399556) (lf 139648178307096) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 15906218125) (lf 8781650092566125265038) (lf 8389599349)) (node (node (lf 117108257235077) (lf 109962437656616) (lf 117108257235077) (lf 117108257235077)) (lf 9076653868811560468630) (lf 123709622509781) (lf 8523849825)) (node (node (lf 103914386186381) (lf 14227955796) (lf 103914386186381) (lf 103914386186381)) (lf 12819292319) (lf 140202833862871) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (lf 88859811084653856798556166) (lf 128107668906121) (lf 1007723)) (node (node (lf 113809185431687) (lf 138548935098396) (lf 113809185431687) (lf 113809185431687)) (lf 8781505959783715618958) (lf 1008921229187940496) (lf 2039929)) (node (node (lf 118208171532435) (lf 123157382692916) (lf 118208171532435) (lf 118208171532435)) (lf 4094124083) (lf 136904298930377) (lf 3350935)) (node (node (lf 7010483411371519295630) (lf 138553498501216) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1548449) (lf 6510338081) (lf 3350935))) (node (node (node (lf 13355835527) (lf 92368640737296) (lf 13355835527) (lf 13355835527)) (lf 11879653543) (lf 1695939) (lf 110621361574202983892762670)) (node (node (lf 7674638256168252850312) (lf 11274616867) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 51132995510293) (lf 17114816731)) (node (node (lf 1261025489527668744) (lf 138550679928886) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68723570810925) (lf 14967070875) (lf 3375385)) (node (lf 10625756950164884652048) (lf 11953868503918561476612) (lf 15637979301) (lf 3195211))) (node (node (node (lf 79791760533807327459983364) (lf 10200834072) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1053944579064430754) (lf 15906480269) (lf 958515)) (node (node (lf 29139004497941) (lf 15033720928) (lf 29139004497941) (lf 29139004497941)) (lf 93091568025196665124454420) (lf 1540282755446358086) (lf 8523833407)) (node (node (lf 120407194837147) (lf 16912449603) (lf 120407194837147) (lf 120407194837147)) (lf 103915996946589) (lf 105181121517887267174711324) (lf 3326245)) (node (lf 15100813465) (lf 56629748359175) (lf 128108608413863) (lf 3178845)))) (node (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (lf 11611185285) (lf 12101532530700077023300) (lf 16712016103)) (node (node (lf 112710479126669) (lf 92369446043676) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 6510223433) (lf 8389566517)) (node (node (lf 117110136348821) (lf 126455112319016) (lf 117110136348821) (lf 117110136348821)) (lf 1499289) (lf 123709622509769) (lf 8389599329)) (node (node (lf 846764701413228692) (lf 139652204838996) (lf 846764701413228692) (lf 846764701413228692)) (lf 17114325151) (lf 140202833862815) (lf 3522869))) (node (node (node (lf 13221798021) (lf 3309947) (lf 13221798021) (lf 13221798021)) (lf 127005875364007) (lf 8560262138234951729288) (lf 2056427)) (node (node (lf 113811198828687) (lf 98966650126366) (lf 113811198828687) (lf 113811198828687)) (lf 3288703017) (lf 5704933395) (lf 16712016089)) (node (node (lf 118209782210711) (lf 138550545711156) (lf 118209782210711) (lf 118209782210711)) (lf 94905178124558541550665754) (lf 9150593986187843240136) (lf 3547567)) (node (node (lf 8191210140627843072142) (lf 136354877866086) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 581699) (lf 1013431976446263456) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 109960827043856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 385069) (lf 1679437) (lf 140203773255855)) (node (node (lf 10134659219) (lf 12214255651) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 12544308434414017740820) (lf 8389615709)) (node (node (lf 10268876937) (lf 14227767363) (lf 10268876937) (lf 10268876937)) (lf 12685107381) (lf 53332555817045) (lf 3522841)) (node (lf 123705863954589) (lf 117111478853765) (lf 127558517031076) (lf 3342667))) (node (node (node (lf 110511187370119) (lf 100065759117336) (lf 110511187370119) (lf 110511187370119)) (lf 4094009381) (lf 6375989319) (lf 811059)) (node (node (lf 46732801155093) (lf 1335403) (lf 46732801155093) (lf 46732801155093)) (lf 12148056213) (lf 1540282755446358086) (lf 14093884496544365527102)) (node (node (lf 120409073901723) (lf 116561655005256) (lf 120409073901723) (lf 120409073901723)) (lf 9298010295745849426076) (lf 69825498701911) (lf 3375401)) (node (lf 319523) (lf 118211393167559) (lf 9076870068535266394278) (lf 3211615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13da367c6370d9d 0x182c4a749d787e6 0x276e25d84f893b3 0x2776146828f0335) (w 0x277e1c9839d04ed 0x1d5c3a087ed09f9 0x29a4f1c15513c3 0x160427e49e588ea)) (q (w 0x1a8407f82f293cf 0x169428549e985a6 0x21243f649eb8d5a 0x13f44f7c7cb13db) (w 0x27c61f986150846 0x1e9c2f7867f0615 0x1fcc39d873d102a 0x185411684fd0fe2))) (q (q (w 0x21243d0473b87e6 0xc244fac75713e7 0x27e6169815113ef 0x89c18349fb81fe) (w 0x1e2410982670712 0x1cb4394872f0eda 0x3024fec0090e4e 0x1a3438340c1856a)) (q (w 0xd140c549ff8d12 0x1d5a500c19d034a 0x55427c8a0393da 0x1a0427c4a0580e2) (w 0x282634684ec940f 0xb4c1844a0b8dda 0x283e36886ec941b 0x143a508c4bb09b9)))) (q (q (q (w 0x1a242894a138d5a 0x16541ff850d8a1a 0x285607b82f28a27 0x285e17282e30311) (w 0x286649f8a0f1281 0x286e1c8839b04ed 0x287629a853d12fd 0x28744c585331335)) (q (w 0x14f429d8982943b 0x26d429c898a943f 0x14dc4454a1f943e 0x287e50f8893110a) (w 0x1f82510c6d10de1 0x23423f6c7ed1092 0x2492511c9b503ce 0x2332512c331065a))) (q (q (w 0x2882513c1f703c2 0x1fb426f4a2986de 0x1d0441186829457 0x79c2cf85c09047) (w 0x260c2998992945b 0x14e4297897e945f 0x20c43cc4a2f945e 0x260c29389a08f33)) (q (w 0x148c29c89809463 0xe7c3854a319462 0x20843f84a338b52 0x27cc3ca4a35902a) (w 0x28e642187e2946f 0x176a51dc3dd087d 0xcb44884a3d8c5e 0x10143014a3f863e))))) (q (q (q (q (w 0x1ce43cb82f49483 0x291620285109487 0x289443d832f1125 0x1f9641887e4948f) (w 0x13aa418c5990a1d 0x1b443774a4987b2 0x293616482769497 0x6e2527c3d909e5)) (q (w 0xb4c17a41b983b2 0xbe433b82ee94a3 0x1a8c35389ac85df 0x294e196890e85f3) (w 0x4644cf4a55864a 0x200c3ee4a579282 0x2966133844f0f1a 0x138a52dc36f0de1))) (q (q (w 0x1bc226dc4db0cea 0x1cdc3c744e3869e 0x210c417478f84ce 0x13142764a5d8f2e) (w 0x29861cf81be94bf 0x9da531c37b0de1 0x11b42204a658daa 0x210c3cb4a67887e)) (q (w 0x24144ba801c94d3 0x1fa4403879c92eb 0x29b626f82f514d7 0x1b021d0c3a104ed) (w 0x201c3f44a6f8d46 0x29b63508a6c8fd3 0x2682538c5671129 0x21244084a7383ee)))) (q (q (q (w 0x29de369855c94eb 0x99a53cc68109bd 0x5ec2ae478d8f1a 0x167c530417b899e) (w 0x231400e44cf83ce 0x10044c048c59176 0x9cc1744a618816 0x81c1978327048a)) (q (w 0x1e663cc884494f7 0x1b0253ec3dd09dd 0x2a062fb8a7f8d4a 0x11b4541c46f0bb5) (w 0x2a1e1f184ea950b 0x2a263cb88430f01 0xbca545c3dd0bbd 0x14c453e4a8d8d02))) (q (q (w 0x2a4629886c0951f 0xbba549c5f70d4a 0x2a5639c820d0f2e 0x225a54bc6d10e0d) (w 0xaac3878a998e36 0x291c1238321048a 0x2a6e10386a50d6e 0x1cb254ec073109d)) (q (w 0x243c48a9f9056 0x177c148864c9543 0xde413b4aa38bb6 0x2a7c3ec436786ce) (w 0xbc21bcc44f0012 0x122c54d4a9f85a6 0x2a4c540851b0826 0x2a062fd805d078e)))))) (q (q (q (q (q (w 0x1f32549c57f09ed 0x176a54dc7e31086 0x19142ee4aa58c8a 0x2aa61698306954f) (w 0xda61b4837d04ed 0x1cd21bec9f30f95 0xb8c34a47358e6e 0x2aae40387f28e6f)) (q (w 0x1eec1ea4aad8f4e 0x113c3ea8aaf8e52 0x2ace36986949563 0x1a842b4810309b9) (w 0x11743258276956b 0x1bcc37886d30daa 0xf342ef4ab786d2 0x2aee21585de9573))) (q (q (w 0x1e9c5544abd8a82 0xe0427b87f30e7a 0x2afc194887c957f 0x222443f82450976) (w 0x140c18885790556 0x1b4436087070e12 0x174112820707da 0x2b063908894957f)) (q (w 0x2a044438a99157e 0x2a062fd85f70d4a 0x1c1a54cc39f1181 0x140c3604abf8a06) (w 0x146c3604ac38e1e 0x2b1e55684fc958b 0x95e15282570489 0xc2a564c6d904ed)))) (q (q (q (w 0xb4c27e8aad955a 0x1f42566c57f1597 0x1cfc3af47d1900e 0x2b3e07c88a08ebf) (w 0x223f2c7e51089 0x2a4a396c72f0e5a 0x1cbe25d84dd0fda 0x1372422c2ab0489)) (q (w 0xee2568c2f50d02 0x6ea152c2ab054a 0x1bc0aa4ad382ea 0x1e1639f878495ab) (w 0x9da3d4c73f0f51 0x186c2124ad78476 0x2b6e03a8ad9893e 0x294256ec1750341))) (q (q (w 0x1cfc3cf4adf81fe 0x1e7e55082668e7f 0x99a550c49f083d 0x1d421147898f12) (w 0x1f663ec844e95c3 0x9da1afc35f04ed 0x207a1b2c37706ca 0x2afc36043779042)) (q (w 0x263c4c6881f8da2 0x2adc1ba82a4957f 0x81c0e181d11172 0x5dc2ae4ab7939e) (w 0x1772571c6d70b46 0x117413b8ae58c92 0x91436b86d904aa 0x140c15583110e0e))))) (q (q (q (q (w 0x81c1e386c11586 0x1a944e589d500ba 0x102c2fc85fb0bee 0x1a541908a7a95cf) (w 0x11741f586d3001a 0xf1c2ee85df0c8a 0x1d6253dc9cf00ba 0x55c3cbc7971086)) (q (w 0x1a8407f8adf15d3 0xc9c190894112b2 0x24a403a8a7b041a 0x207c2808ab7065e) (w 0xf1c5738abf0d82 0x17e42fd85f70d4a 0x207e205840509a6 0x29ee35080ff05e9))) (q (q (w 0x1f3a55bc38b13f5 0x2afe3ad87cf9042 0xba2567c0ff159d 0xb441814ae781ce) (w 0x1d4038885695d7 0x2bbe32385dc95db 0x2a04390871b103d 0x1d043d0830a903f)) (q (w 0x1d62579c75715e3 0x1c9c0044af59472 0xe2c18647298e52 0x1ce43f184dc95ef) (w 0x1f8e4f687948e73 0x12ec56f8af989f6 0x20843c14afb8d42 0x1c9a57ec75b0f07)))) (q (q (q (w 0x255a393c009155e 0xfb457d8aaf8642 0x1a9455e86c095f7 0x134c2fc85f70b62) (w 0x13ea55ec20d103e 0x12ec57fc1511406 0x24fc55e8afa9603 0x2a0440f89ab064e)) (q (w 0x2bee55684fa957b 0x18fc5644b0385a6 0x2c1657a81509593 0x80453d4b0789ba) (w 0x1c8455e4b0983fa 0xb8e171834c957b 0x95a585c6d10e11 0xc9c4a04257840e))) (q (q (w 0xc341c08b0b161b 0x13ec3f9873d0f4e 0x2c2a39ec4bb1606 0x1cf44d6832f108a) (w 0x1cf61128207060a 0x2c2a3f9c3211295 0xc8412289590556 0x1cf639e8207065e)) (q (w 0x21161ba81dd0549 0x207c55e871b0e79 0x17ec02e86a507da 0x207e29884128e7b) (w 0x264255ec79705e9 0x1f2a587c4050a62 0xb4c03a8ad915e2 0x2c4e169830a9623))))))) (q (q (q (q (q (q (w 0x1e8438d89591282 0x1d456c87cb0e82 0x1c6c494474187da 0x2c5638d898e95b3) (w 0x1b042988ad90e82 0x2c444bf47419616 0x24cc4cf8acd161e 0x2c2c3a089191292)) (q (w 0xc9c19082450556 0x1a941f686c1065e 0x17dc02e8225040e 0x1d0639e8a810bf6) (w 0x13ea540c3e90bbd 0x146c52f4b0f8d02 0x2c5e390899c9623 0x255a39ec7410e7a))) (q (q (w 0x67a566c9ab159a 0x18406b4b1982e6 0x2c7655f81549637 0x13ca58fc3e909e1) (w 0xf742754b2187d2 0xbcc07584f09647 0x246c2bf8928964b 0x13241728694964f)) (q (w 0x16041cf88d285cb 0x255c4ea8acb0e1e 0xc844d58225159a 0x122c2058721127e) (w 0x1d042fd83ed0d4a 0x2b1440f4741864e 0x1cf43a083c70d82 0xcc42fb805d0d4a)))) (q (q (q (w 0x1d0642487ca8e7b 0x40c35085690e5d 0x33c23884b08e5f 0x21243bf481f81ae) (w 0x1b023d0c7a1159b 0x14f43604b298a52 0x2cb6262850e9657 0x2cbe1a583490d29)) (q (w 0x24da1afc36b06bd 0x26845658b31864e 0x1b042098537129a 0x2b0c38785790916) (w 0x81c11282450556 0x2b2e02e83c707da 0x170a599c4bb1605 0x28dc1794b358386))) (q (q (w 0x1a941978aca966f 0x2b2e39e85fb0bee 0x104c21586490bb5 0x2b2424586c108ba) (w 0x1c24387863f0dae 0x2b2c11f83111586 0x1741e386a5040e 0x17e62fd85f90bee)) (q (w 0x14b44d68b33133d 0x2c341f68a7f0a42 0x17e411289b912b2 0x17de19085f70e7a) (w 0x177c2fcc4730bb9 0x2b2e26284ee9587 0x55a599c2ad0189 0x2cee1288b3995fa))))) (q (q (q (q (w 0x150259ec0750c36 0x94259fc40b0802 0x5125a0c61b00ea 0x13f20a2c019002a) (w 0x17aa5a1c3f30b16 0x28425a2c4fb0cfa 0x25625a3c0f90ae2 0x12842124b498e2a)) (q (w 0x2d3638a89d09697 0x29625a7c57109b9 0x180a0b5c16b02da 0x5b6352861f0b9a) (w 0x9da5a8c09d0349 0x2a6c2134b538cb6 0x2d562ca850a9537 0x2d5e265858f0a15))) (q (q (w 0x1c2a5acc13912e9 0x2d6e35a83990b2e 0x2d764ed87ed09b9 0x2d7e03a806f10bd) (w 0xd7a5a3c69d168d 0x9da5b0c36f1396 0x1c2a5b1c36106e2 0x28d427d4b658b3e)) (q (w 0x53a5b4c5f116cf 0x251a5b5c425157e 0x12343324b6d8c56 0x2dc633e85ee96df) (w 0x13ea5b9c5cd0bfd 0x12ec1f98a110fda 0x2dd625485c68fdb 0x263a3f2c7e50dd1)))) (q (q (q (w 0x208440a4b778c56 0x20862cc85c4902b 0x20425bcc58f0b81 0x2b40b54acd959a) (w 0x5ae1cf88be815b 0x270a5bdc5d709dd 0xfb43034b7d8e2a 0x138653584e096ff)) (q (w 0x180a5c0c0b9056d 0x13ea5c1c22507da 0x27b44164b7196e2 0xd360ba834c970b) (w 0x2672596c5171659 0x9125c3c6970d32 0xaae155831500b2 0x265218ac71912b1))) (q (q (w 0x1443014b898ca2 0x2e3638a89d29717 0x2ae25c7c0bd037d 0x18c255cc20d0b92) (w 0xf342134b918c0e 0x2e5625084269727 0x225cbc46f0b8d 0x8b44df47358e6a)) (q (w 0x2e6e2cb850c9733 0x21c25cec28b0bc1 0x2cc06b4b9f8582 0xe861d383a09743) (w 0x213a509c5971425 0x2ec24b484f8582 0x19441f98b689747 0x2e9e160886e974b)))))) (q (q (q (q (q (w 0x217a5d4c2c110c1 0x1c5444b4bab8582 0x20443a08422975b 0x204638e893e8e83) (w 0x9da5d7c5790b81 0x2d3a5d8c37306c6 0xdfa5d9c6a10206 0x2d721bfc26904e6)) (q (w 0x174c3764b5d8976 0xc241c0870a976b 0x17825dbc67b0d86 0x2eee3768bb98d16) (w 0x2b2413b83a30e15 0x1c7438c89d4977b 0x1c34342870e977f 0x30624a80c08e1b))) (q (q (w 0x2cca387c03913c9 0x81c15549e580aa 0xba610482e88557 0x198236dc63f0db5) (w 0xf1c20b46618c76 0x198e31d8662882f 0x104a20ac3c70829 0xf242684413878e)) (q (w 0xfae1e283ea89a3 0x912289c51f0a25 0x18ec3324245840e 0x193631c864c8ccb) (w 0x2b12111c2050445 0xd245734ac58d4e 0x2b9e31d8b6e8693 0x8e211ac1ff0469)))) (q (q (q (w 0x7fc11b423983fe 0xb7610082dc846f 0xf521ebc3bd07ad 0xefc1fe43d5877a) (w 0x195e319865687fb 0x84a2e5c6350b95 0x7f410a421383fa 0x294634d8a50842b)) (q (w 0x2d3a56fc6a115bd 0x18345d24b338d3a 0x27f60fe89fc969f 0x22399c7330011) (w 0x1cc4004472b8e56 0x1cc63a580dc8013 0x3723a5c74d01b9 0x1d3c06e474d8ea2))) (q (q (w 0x3763a980dc8e9f 0x99a3a8c78704cd 0x1e4414342678f16 0xb763c982dc850f) (w 0x113a19fc7ab067d 0x1f5c22747538faa 0x1e2e3ed844e8f0f 0x113a3c8c7dd089d)) (q (w 0x202c2e5444f8fbe 0x1eae40785ca8f27 0x172a3eac8090b95 0x209434145cb901a) (w 0x1f6e41486828faf 0x1b3a341c8270d05 0x210436747dd907a 0x1b3e41f86ce8fbf))))) (q (q (q (q (w 0xcfa398c8490e61 0x210c3a5433f9092 0xa1e42182868e97 0x1d723ebc8430fad) (w 0x201c3b3475d900e 0x1d36403874c8ecf 0x3723a4c7b90e91 0x20e43e040dd8f72)) (q (w 0x1d4641c87508f73 0x1dba3a9c8390ea5 0x20ec395476f9076 0x1e1e41d87868e57) (w 0x1dc23e0c83b0fa9 0x20ac3bd47719056 0x1f1641587c48ef7 0x1dca3c9c82b0f25))) (q (q (w 0x20743de4773903a 0x2640e80088f7b 0x1e2a133c81d04cd 0x200c3b1478b903a) (w 0x1f1e40187c68ec7 0x1e42399c8030e65 0x1edc3da47919006 0x1dde3db87768f6b)) (q (w 0x723b2c7b70ec9 0xf2400e445788ae 0xf161e2801c8793 0x723dbc8e30039) (w 0xeec00e47d592e2 0xf1e1e3801c8777 0x721e5c3cb0039 0x116c00e445388a6)))) (q (q (q (w 0x200e48a801c88b7 0x72403c95d0039 0x25e400e480992c2 0x20364be801c9017) (w 0x72407c9650039 0x25b400e481d928a 0x209e441801c904b 0x72414c9690039)) (q (w 0x217400e482b925e 0x76453801c9073 0x117200dc01b08b9 0x4422e483b91ce) (w 0x5e00b845c8023 0xd2222ec9011075 0x7ec3db43498412 0x1f5647f87d48f6f))) (q (q (w 0xf2a1ddc8e50775 0x80c3d543cb8416 0x172e10185ca8f57 0x1e4a3e0c2030f81) (w 0x236440147938406 0x201e47588069007 0x202a404c8ef1011 0x2434406480b9212)) (q (w 0x203e479880e901b 0x209240ec8e11039 0x21e4413482591f6 0x20a647b8828904f) (w 0x20e2415c8dd1055 0x227400e483990aa 0xb5c16a879e803b 0x20ee17782f30422)))))))) (q (q (q (q (q (q (q (w 0x4400b801b12e9 0x1ea4184483d938e 0x16442cd8016907f 0x210e1c58a0c9083) (w 0x24e2424ca5d05e5 0x1cb242ac93107e6 0x13e427e84c307ea 0x16242c2879090bb)) (q (w 0x6bc05681b09107 0x2832056c1b1015e 0x13c2057c2d3166e 0x12f41bc41b1879a) (w 0x127c2134379897e 0x238e57a84da914f 0x15a407c88e782ae 0x28e453c82f291ff))) (q (q (w 0xa2c532490194d2 0x1e7a48ac6f30de2 0x1c2a114c229045e 0xb1c13b479f8da2) (w 0x8b42f6492f8596 0x25763468510928b 0x1b541a6c2df0699 0x9324b0c3b9125e)) (q (w 0x21b24b2c1ff03fa 0x25a648289c7125e 0x20ca4b6c2db0611 0x1ab43cf49718f06) (w 0x25f654c895892f3 0x25f41cb839911a9 0x2976078815092fb 0x1374532c6810611)))) (q (q (q (w 0x1d643ab8a3913e6 0x1b543784a7982a2 0x16a41cf89789533 0x2dbe23a80aa966f) (w 0xeea5d2c22d0bdd 0x10ea5e0c1110242 0x8ac1854bc38806 0x4400b880c978b)) (q (w 0x21c06c4bc7939e 0x1f45d04bc98132 0x2f2e04e80ce9743 0x1eca5e6c07502a9) (w 0x2f3e19a838d04ce 0x1dd25e8c3810771 0x25d25e9c2150e66 0x25d25d0cbc91742))) (q (q (w 0x2d625eac137027a 0xef426c4b598282 0x286c1dc4bd78782 0x2f6e206801697b3) (w 0x1e7a5eec3ed0849 0x8345754bdf8752 0xdbc1b688b695d7 0x2f8e3af883697c3)) (q (w 0x2f625f2c6b902aa 0x273c43888d503ca 0xe041834bd9921a 0x2fa603a824e97cf) (w 0x1fec07880ed0aed 0x3b63ec878b0e5a 0xc0c2bbc68f0de1 0x27325f6c36f17d7))))) (q (q (q (q (w 0x242a5f7c9c91452 0x25ea5f8c9071452 0x17f25f9c9771452 0x1d42124bf5880a) (w 0x2fe601f83c497ef 0x5525fdc23f062d 0x9241854bfd80c6 0x300657e825297ff)) (q (w 0x2d82601c7d11069 0x2fe25b0c36f1212 0x6c1e34bf9840a 0x4400b880e980b) (w 0x2e82603c9a70036 0x2d642874ba183b6 0x12f426c4c098d6a 0x2e663038b989817))) (q (q (w 0x30363ad87cf084d 0x93a607c39f0e19 0x27d457b4c11845a 0x1b543774c1382aa) (w 0x2fe600b8bf8982b 0xc3260bc7a91031 0x2f1a60cc15513ea 0x230a5e3c9cf0036)) (q (w 0x55260dc97b0b52 0x307e1288c1d95fa 0x18ec31f8707139d 0x308e2b389569843) (w 0x30161ff84071809 0x912612c111078d 0x309e30185fd055e 0x30a622080330871)))) (q (q (q (w 0x198a615c11109dd 0x25e454b8c2d8566 0x101c0a0850c985f 0x30ce26683c89863) (w 0x33a61ac09f0349 0x121c3324c378166 0x30ee5eb895e9873 0x256a61ec06104b9)) (q (w 0x30fe1df83bd083e 0xb606b802d01a9 0x2d72620c5a10a15 0x17dc2ff4c438d32) (w 0x1a8c37a85f78bfa 0x311e2468414988b 0x3940c545f58bea 0x312e25185c49893))) (q (q (w 0x1c744934c4d8b3a 0x31463578b0a989f 0x249a629c6790dd1 0x13c5c54c558e26) (w 0x315e1fc85f09717 0x1bca62cc71f124d 0x1c8c4924c5b8c8e 0x317e1f787d898bb)) (q (w 0x1052630c07f0791 0x17aa631c50f0916 0xb3a632c65307e2 0x1a1c2ef4c678552) (w 0x31ae26384f098d3 0x2472636c5d909e1 0x1cf42ff4c6f8e42 0x17342ed473d8bfa)))))) (q (q (q (q (q (w 0x1904639c61f18e3 0x31de110880298eb 0x13ca63cc4c50a21 0xfcc27e4c7b87ba) (w 0x31fe1ba8a2098fb 0x1a9430f85cd0e79 0x320e42e87d89903 0x321627e8a350bd5)) (q (w 0x13aa643ca350bdd 0x1a8c3cf4c89898a 0x32362958b229917 0x297a647c52b18f5) (w 0x1c45ca4c918a2e 0x27b453a8b449927 0x32563e58424968b 0x16f25a7c4bb169d))) (q (q (w 0x32662ca8c978946 0x153e2a4854f09b9 0x326e0ff8201060d 0x1a5264ec9f31059) (w 0x17044b34c9f8b9a 0x257c03a88fe9943 0x148428d895b12ce 0x230c28781c50a4a)) (q (w 0x5ec0be80e5114a 0x155c2ac855b077a 0x17344b54ca38d4e 0x1f9c3e784230c2a) (w 0x1d435080ff09be 0x146c4ad895f0d2a 0xef41e083bf0a4a 0x7446504ca58d4e)))) (q (q (q (w 0x137c3f5875f02a2 0x1a8407b83bd0782 0x13ac01e84ec9943 0x2294650895f194f) (w 0x143c0a181b302ee 0x244c65183bb194a 0xd24198832f1102 0x155c2ac855b05d6)) (q (w 0x18ac36041b38d4e 0x328e193892c9943 0x74447f41b38366 0x238e471815091ff) (w 0x2f5a652c1f70b81 0x24b2654c5670d3a 0xc9c655c34f13d2 0xca44894cad8de2))) (q (q (w 0x22940bb88c2995f 0x32ce07b81509963 0xdd449688a503a2 0x1d7c2ad86f106de) (w 0xefc1e084fb0fea 0x1b14385897a996b 0x1a7c18487d70702 0x155c2ad83c305a6)) (q (w 0x13ec3fa87a90fde 0x32c265bc3bf0782 0x244a658c1cd03a2 0x32e6194815500ea) (w 0x25dc65b892d1962 0x13ec3fa875f196a 0x258c1df83c112b6 0x170c24c84209963))))) (q (q (q (q (w 0x32e448981c300ea 0x155c1de83bf0652 0x1fc43e787f50ebe 0x259c1df83c109f6) (w 0x32de29684ec996b 0x32e607580ff12be 0x14b44af86a109bd 0x32e40a881c30b82)) (q (w 0x32c44b38cb5125a 0x1fd43f7875f1472 0xf041df895b09f6 0x258c2ab8559077a) (w 0x14dc0e185c09963 0x155c29b85c0996b 0x13ac21886c09973 0x257c07c8b008863))) (q (q (w 0x7cc2de8431114a 0xefc29b8cb51972 0x329a218c5570ab2 0x15a426d4cb58a62) (w 0x3841dd4cb981f2 0x14c465a84ed1977 0x298c6554cb58ab2 0x32e44bb88a50de2)) (q (w 0x28e465a895f1952 0x13ec3fa87ef0e7e 0xefc658843112ce 0x258c2ad83bd0782) (w 0xefc3048aa08863 0x2202655c7cf077a 0x6cc2188cb18662 0xefc27d44319286)))) (q (q (q (w 0xb4c6514cb58782 0x1af46534cb98612 0xe2c461817d0776 0x13ec3fa87a91972) (w 0x25ec2ac83c1077e 0xdbc49646bd8d46 0x137c4bb86a10de2 0xef41e080f91666)) (q (w 0x230c1c58cb8997b 0x28e465e88a502ee 0x32d43fa87ef0f52 0x14ec6524cb98ab6) (w 0x24b439788a4997b 0x25dc3788a5b06ea 0x2a4c3f78a391952 0x32e44408cbd12ce))) (q (q (w 0x1a8c4bd86bd12be 0xefc0d989630862 0x155c2ad89430782 0x10c653582f28367) (w 0x1af638682b5037d 0x244a397c1171975 0x27b427d4a6b865a 0x32e61e083bf1527)) (q (w 0x1f2c20f861d14d5 0x256c2e184991972 0x1704291853912c6 0x259c0fb83bd077e) (w 0x155c0d989730e46 0x32f6192892c9977 0x298c65fc71d12ed 0x137c07c88a51983))))))) (q (q (q (q (q (q (w 0x156c1de83c10fc2 0x156c6604cc38d32 0x230c0e28a789983 0x1ab43858381073e) (w 0x1a64389857112f6 0x296c4bb4cc581f2 0x156c66088a5198a 0x27b465a89630aae)) (q (w 0xc8c4894cc19986 0x25dc34b86b90c3a 0x13ec4f6882d14b6 0x14ac28b895b12c6) (w 0x33044af8bc109da 0x15642ad83c1077e 0x1844295895a9983 0x1aac075896b09da))) (q (q (w 0x1f5c3708bb705e6 0x1fd43f787a90e7e 0xf0c1e083bf09f6 0x1c4c4bd869b05a6) (w 0x79c07281429987 0x156428b85c11426 0x20b435c4a138aae 0xefc27d8cc313da)) (q (w 0x284c4b1869b0782 0x330449685570ab2 0x25ec4a18cbb1102 0x284e0d989730e26) (w 0x1cfc41186e113d1 0x3fc26f87eb0fc2 0xef41e08a1312be 0x24b434d82d30786)))) (q (q (q (w 0x250c65d88811982 0x27a2509c1b312e6 0x1fac661c73f09c6 0xef41e080ff09be) (w 0xf40914cc58d36 0x156427684eb01c2 0x332627d8962998f 0x1e544f68cc70a2e)) (q (w 0xdd445280f705e6 0x33144af86f1069e 0xf041df8a1312ee 0x24b434d82d30ab6) (w 0x250c65d88811982 0x13ca509c1b312e6 0x2a8265dc11d07be 0x33061de83bf0c2e))) (q (q (w 0x1b144bd86ad176d 0x33163918966976f 0x6ce0d989731426 0x1aac32c84010bf9) (w 0x331e05f81be9427 0x44051c0a31401 0x332e4b783bb030a 0x33360f681e30309)) (q (w 0x312a667c5990b81 0x18744894cd18b2a 0xefc03080890846 0x166c3864089877a) (w 0x6c00883ba99a7 0x335e08182f299ab 0x33661a2836d0311 0x336e0f581e10309))))) (q (q (q (q (w 0x18740448c030d71 0x336c0b2808b12b6 0x187421140898776 0x144266dc3bd077e) (w 0x17346134cdd8d62 0x256c4b586b1080a 0x244c304861d0c26 0x3386148822299bf)) (q (w 0xefc549ca931059 0x33044ad4ce38782 0x1f44297853312ce 0x15e42e14ce5906a) (w 0xefc4b1853f09ee 0xf0441689ed0d6e 0x339e1ba86f28a7f 0x14fc2918cc112cd))) (q (q (w 0x1264039885b03ea 0x106430e841f0846 0x20d43e883bd077e 0x32d44b141f599ca) (w 0x27b40fa895b0a4e 0x258a0faca6b105a 0x7d43978ce314be 0x22942b48c3a8a4f)) (q (w 0x257c0fb81eb12ce 0x25ec32c86068a7f 0x230c665838b0816 0x332407281310d62) (w 0x894116896b0b9a 0xf041df83090616 0x1cbe3588a448263 0x216e1e183bf1749)))) (q (q (q (w 0x222522c3750de1 0x17343588695099a 0x258c66f885b12d6 0x1f5c3618131196a) (w 0x24b41a4891305a6 0xf0c1e08325065a 0x29d44f688370f52 0x149c29f81f5105a)) (q (w 0x20bc51c89430366 0x22407584de8113 0x20bc51c852712be 0x244a044c3bd0782) (w 0x22435c832d0c32 0x22434d8cbc8113 0x3a463686f28113 0x257c5e082210776))) (q (q (w 0x1a5c4bb836f0d32 0xb8458f83ba8263 0x2f0409883030d26 0x1a644bb895f06de) (w 0x298c0c441318d2e 0xc0c34782df05c2 0x331a293c36f0366 0x102c613453f8b3a)) (q (w 0x216c4b1896b0d62 0x20b44f68a7509f6 0x174400d86190d72 0x25bc1df86450baa) (w 0x174648989430782 0x1bca535c621184d 0xc8c11083bb0ba2 0x6cc098836f0a4e)))))) (q (q (q (q (q (w 0x167c3864527997e 0x258c1918cde8ba3 0x27b441784fb0d72 0x257c26f87e11472) (w 0x4c429380eb1782 0x4c61de83c1077e 0x191c36883730ddd 0x165c38589df0a4f)) (q (w 0x25dc4bd86d10d5a 0x1c8c4b3871d0e32 0x229258fc96f11ca 0xb4c17980f718fe) (w 0x1c744bb84e31783 0xc2436186f712f6 0x1fbc3d4873f0fae 0x2c7c4b184fb0fea))) (q (q (w 0x22041e183c1077e 0x1a6c4a182d30112 0x1bc2044c131125a 0x16a40c38131868a) (w 0x149c63f89df12f2 0x1bde4b788e50da2 0xeea58fc7710425 0x298a61dc0e1023a)) (q (w 0x20fc3fa4cbd8da2 0x330639f82f2907f 0xf0c1e086c31045 0x33263478a62998f) (w 0x3fc66387e109bd 0xb4c1de83c10d42 0x69401c84f0998f 0x331c4af4c3b9876)))) (q (q (q (w 0x62c0ee8c3b1997 0xeec378868d0daa 0x24b4198888106ea 0x25cc0d98943064e) (w 0x129c2e243bb8112 0x337e50181509877 0x6241a2834b0de1 0xeee0d983bb0697)) (q (w 0x338e287848b0a21 0x3396353851b0a1d 0x1bca674c1c30349 0x337c27f4ceb8c8a) (w 0x220449681d101ee 0xf041df8331064e 0x14b46654cdf8afe 0x33b42768cca99db))) (q (q (w 0x337c4b383311102 0xc9c49686d112f6 0x20c629088309997 0x331c66fcb1112bd) (w 0x332c4b183311102 0xc9c49680e9114a 0x1a8466f4ccb81c2 0xf0450687a30fae)) (q (w 0x2832676c2d30786 0x13fc3fa8cef8f52 0xe2c67689630b16 0x24b466581731186) (w 0x1b0c368897b064e 0x3841e083bf0de2 0x33b631689129997 0x1a8408184e105e5))))) (q (q (q (q (w 0x2bfa270c3bd0782 0x2bfe1e083bf03a2 0x32d435089010fdd 0x2bfc4b38cb712be) (w 0x138257fc0f7077a 0x20c44b38cdf0ad2 0xb4c57f89630d4e 0xdbc4528187125a)) (q (w 0xd14198888106ea 0x3a40728ccb069e 0x6cc4a183bb01c2 0x259a0c3c08912e6) (w 0x6ce0c389770e42 0x216a1ddc5a519c9 0x1c544bd44e18c2a 0x22419889729063))) (q (q (w 0x332e30f86c095ff 0x337e0c3871512ed 0x32d2678c1f30b85 0x29bc4bd4cf39456) (w 0x33d6044897319be 0x257c65a80ff1455 0xf04290852d12c6 0x187c4b54cf7877a)) (q (w 0x1c2432785eb19f3 0x205418486c30702 0x1fbc3f887a90fae 0xf0c1e083bf0fea) (w 0xefc27d86090d46 0x2edc3eb4cfb8782 0x216c40c88130f52 0xf0c1e0862d1226)))) (q (q (q (w 0x33ec4b185970c12 0x24b416989770d3e 0x33d430f896b1286 0x25dc496869f19ee) (w 0x25ec57f8881030e 0x2244b981b319be 0x2260448973064e 0x61e285805b0a1d)) (q (w 0x33e20d9ccab0fcd 0x108c3e58a7510b6 0xefc315895b00ea 0x33b43048943077a) (w 0x159c0d98bd695ff 0x33342e041b38d3a 0x101c4ad81b312ce 0x4c0c3850d0996))) (q (q (w 0x257c29481330d4e 0x20c62cb8830976f 0x256c41881b312cd 0x25dc4af8bb70c56) (w 0x69c38a8c1a8367 0x155c2768115030a 0x14a40d984c5030e 0x4c4bb8aff1102)) (q (w 0x5a0d9c6a70112 0x4cc288840d150e 0x146c26281870aae 0x2bdc46141338d4e) (w 0x1bdc4b3897b0b32 0x205c3d487d115b6 0x244c42d822d1032 0x250c1df896b0c5a))))))))) (q (q (q (q (q (q (q (q (w 0x1a9c0c385570c12 0x146c262862b12b6 0x2240d981331102 0x2a82099c61f12de) (w 0x24b237bc3bd077e 0x22046568327198e 0x216c40c873f0662 0x25ac31686091226)) (q (w 0x6cc099895f0c3e 0x146c0c341339286 0x13820d9c6a7098a 0xcbc48947418e82) (w 0x230e3b387a69063 0x1bda543c6a70d81 0x3fc26f87e70f9e 0x14944b3895f12b6))) (q (q (w 0xef41e085210a36 0x256a37bc6a70d82 0x1bdc54385250c1a 0x2b144af46f7925a) (w 0x1bde49686f70d42 0x1b023f3c615195d 0x2bde4ad8aa18a4a 0x1d023f3c6a70fce)) (q (w 0x1494489895b00ea 0x1bdc3f386c10652 0x1a9c4a183bd077e 0x1bdc59488808def) (w 0x5b237bc1330d4e 0x186c57b47418822 0x1a9c3a0823d1226 0x121426580168e83)))) (q (q (q (w 0x110453385110a1a 0x13c02c86a70a4a 0x1f9e09e8514809f 0x299e35385210d81) (w 0x25dc55383eb0bbd 0x28e41278ca9041a 0x1f4c3e680750f0a 0x14a461f895f1102)) (q (w 0x127c360895b0a36 0x244c4ad8a6712ce 0x180c112823d009e 0x25ac20887410b9a) (w 0x2c4b781330dee 0x332a027c6a70112 0x192411141338d4a 0x108c4f784fa8def))) (q (q (w 0x220430d80750e83 0xefc194832b1226 0x1702194c3bd0782 0xcc42a041df83be) (w 0xcbc56d89128657 0x137a4f7c7f10f9e 0xef41e086a101fe 0x28e457fcca315ef)) (q (w 0xf044f784fa9653 0x14b44ad8967077e 0x28e457b895f0a62 0xcc444084fb0fde) (w 0xf041df8327125a 0x27be027813312c6 0x1b025dbc6c30fad 0x282c27986890ba6))))) (q (q (q (q (w 0x1c40aa4a0b996e 0x1c1c616870a97af 0x30b61168b029837 0xc9c197892d1226) (w 0x13c4b183c1077e 0x13e4f7896b1286 0x29224f7c0eb05e5 0x9da654c4c50a32)) (q (w 0x25bc4728a1b171e 0x1b542ad8188971f 0x13c39189729957 0x32be30e86b8995b) (w 0x3302663c2d10d29 0x32d444087f501ee 0x155c0f381bf025e 0x6240c1839b017a))) (q (q (w 0xd145d882d30d36 0x296c378892d069e 0x25cc4a1896f11ca 0x22946568967009e) (w 0x330604480131956 0xef41e080f919e5 0x337e38c897a999b 0x25cc66083751442)) (q (w 0x11bc5ed4cc1809e 0x166409e85c30a2a 0x1a3436a855b0316 0x1bcc37880130d0a) (w 0x2f6e4b781f306ea 0x6162ab85990309 0x2e3c679c3730de1 0x4f609e81e702fe)))) (q (q (q (w 0x4f4098c1310305 0x4c0c28cab0696 0x224660896317b6 0x61a044ccad12ce) (w 0xc2209ec6850d1a 0x1bca0c2c1af1186 0xb4c3eb41af972e 0x230e16982f28697)) (q (w 0x187435c8c0319b5 0x25cc0448cbe971f 0xf6c21d404f809e 0x7cc1b6819e8113) (w 0x2bdc075892d17b7 0x1fbc4528a3909be 0x257c27d8699199a 0xefc28f852b12c6))) (q (q (w 0x300e02783bd0782 0x2292656c59f0b85 0x3ac07c892d17b6 0xef41e084df15ee) (w 0x185c35c4cc192be 0x256c51c882f199b 0x27b44168ccc99b7 0x330428b896309f6)) (q (w 0x13c1e083bf19b6 0x337a601cc0312b6 0x1a6c4bb892d1452 0x256a601cc030d2e) (w 0x257c34c8539199a 0x300c440852f03ea 0x46608c8c7a83eb 0x3352601c4c909d9)))))) (q (q (q (q (q (w 0x193263dc96f002e 0x1a6435c4cc1852e 0x33562648a7c999b 0x2fce38e871917e5) (w 0x29da66dc5cd0bbd 0x1dcc3ee4a778b1e 0x1430c87190426 0x9fc37080058896)) (q (w 0x294417986b90672 0x28e439f8823105e 0x3ac26f87eb0fc2 0xb4c1e183bd0782) (w 0x112e4af892d0d36 0xef41e0843109bd 0x67c1ba8cbe8dc3 0x250c5f9844b009e))) (q (q (w 0x294400286b88897 0xd5439f8823105e 0x1f8451c835906a2 0x40c26f86e10fd6) (w 0xb4c1e183bd0782 0x7cc22540058d36 0x250c4af8005114a 0x1572002cbf3125a)) (q (w 0x32d2225c5910dae 0x22044b18bc10fc6 0x171c2de81f70b2e 0x1c32370ca21069e) (w 0x112a3f1c485090e 0x11bc3f18c7b098e 0x288414a89df0dc2 0x1c644bb897b141e)))) (q (q (q (w 0x13c4b788e50e3a 0x24b434d894303ea 0xf1a002c00517e6 0xf7421c404f830e) (w 0x1b860fb8b7483eb 0x25be275868d0dd9 0x171a5e0c46d08de 0x8b44184bf383ee)) (q (w 0x25ec4b586510be6 0xf0c1df86a30d4a 0x1453f89728be7 0x17ac307883094ff) (w 0x29fc4b583c3077e 0xc2a63dc00512e6 0xcbc4898cbf845a 0xb4c63d88190f52))) (q (q (w 0x194400289731286 0x25cc6518a7f12d6 0x1a8c4bd496b800a 0x144b986c112d6) (w 0x29fe3d4830a92d7 0x8b442d8c7b9032 0x1824193892d05a6 0x250c002897312d6)) (q (w 0x144b9896b19da 0x144b9896b19f2 0x25ae265818690b7 0x327a651c3b70de1) (w 0xca44964cdf8d4a 0x13ec3f78a3915ee 0x258c4af888112b6 0x1484296853b0a6e))))) (q (q (q (q (w 0xefc002897310b6 0x2b6c65840058782 0xefc27088170fa2 0x144b3862b12b6) (w 0xca66768cf91286 0x1b042988aff12bd 0x20544a183290be6 0x32d43f787f11472)) (q (w 0x1f2a270c3311102 0x127c30d8c3f1972 0xcbc48984e112b6 0x1f32270c00512ce) (w 0x22041df8adb1652 0x259c292895b0a52 0x1b044af8831000a 0x13844b186a7158a))) (q (q (w 0x105428543298652 0x25cc0028cc489c3 0x14cc08c40058652 0xca61ee8c888233) (w 0x176a2f9c6d116b5 0x20c634885df19c2 0x1ae242dc10b19a9 0x250e1e083bf1526)) (q (w 0x124afc5970e0d 0xa3c1114adb863e 0x2bfe07f815095ef 0x2022594ca070615) (w 0x266400b80110036 0xd361d1834c9333 0x143428784111865 0xaa43324c338d62)))) (q (q (q (w 0x29361618a4c987f 0x110c2468051082d 0x1aac2fe4c898872 0x1cde35987369963) (w 0x32d61c2838914b1 0x88a65cc52d0d81 0x12945d14cc5807e 0x31963068c649747)) (q (w 0x1cd2670c6770611 0x209a676c0f5020a 0x224400880170036 0x29de2658a769123) (w 0x33d625184a9002d 0x1ae2628c3a118a1 0x281c1844cf78d36 0x33ee4f689f319f3))) (q (q (w 0xa541a0c34104ed 0x32ca67ec6f10dda 0x132c6204cff838a 0x19242f04c418d5a) (w 0x1dc45e282129a03 0x340e3c687890e66 0x341615a84950cc5 0x27b4185804909f5)) (q (w 0x341e41b882d0f52 0x28343d38aab13b5 0x5445f186b89a13 0x343631588e89a17) (w 0x2fa2687c6510bd9 0x240a5f4c1fd03fe 0x1c8c4814d118e3a 0x345638c890a9a27))))))) (q (q (q (q (q (q (w 0x13e268bcbe302ad 0x8fc5b94d198af2 0x346e38f88f496e7 0x55a68ec7191205) (w 0x1c744834d1f80de 0x6c00887b69a43 0x165c3cf4d239082 0x20542f64d258d5a)) (q (w 0xc2a694c7a51a4f 0x7fc35c8c9d993a 0x1c645f84d2b8402 0xc9c4814bf18dba) (w 0x1a9c5504bf197e2 0x34b610e8aee9543 0x34be10081ff0615 0x13e2698c6911515))) (q (q (w 0x1aac5854d338cea 0x2fd62e68bf49a6b 0x34de32785790e19 0x145269cc47307d5) (w 0x284269dc7110d1a 0x1aac3854d3d8ace 0x240c5f88d209a7f 0x73c0ab4bf1864e)) (q (w 0xbdc1ac889a9a43 0x7f410080eb022a 0xbde5f888db0d3e 0xbdc474853314f9) (w 0x104a17bc8ed14d2 0x350e2ff8d41891a 0x25941c082b90771 0x20dc3d487851936)))) (q (q (q (w 0x240c46b861d0d72 0x236c34f8331065a 0x237a6a2c1eb17e2 0xd6444d8d45063e) (w 0x7f417b82f1069e 0x1a7c3eb84b914d2 0x8041018bf111b6 0x29f42958d1a85ef)) (q (w 0x13c26a2c4b91a37 0x346c4744d4787ba 0x35144744d498c3a 0x1ae441b878517d2) (w 0x240c17a80eb1a92 0x1a7c3eb84b90642 0x8041018bf111b6 0xc7446b81fd11da))) (q (q (w 0x351653482f710ee 0x23a45f4832f11ad 0x1a7c6958903151e 0x236c18587a50f06) (w 0x34ae10081ff17e2 0x352e19786171205 0x352e6a5861b11ad 0x2a3e6a48a8f1205)) (q (w 0x34426a4c1f30b8d 0x23a454788d7065e 0xbd40758d2b1a96 0xbdc43b8d4511be) (w 0x7f410087d70972 0x2fc446d869f0406 0x180a17bca6911da 0x86c3db823d0812))))) (q (q (q (q (w 0x132430588f91516 0x1ede30486890d22 0x1edc68d80eb05e9 0x236c34f81fd0402) (w 0xcbc48147b797e2 0x14c453747b78f6e 0x23e430c890291f3 0x1b1448587b711ae)) (q (w 0x352c47447b78c12 0x1e0c5f447b78f6e 0xc2c31587a511d2 0xcc4190887711be) (w 0x8040ff862d11ae 0x1dfa68dc7b7151f 0x237c5f48d2b95e2 0xc84474887711ae))) (q (q (w 0x346c47c8331065e 0x1b14485820103fe 0xbdc6888a690f6e 0x186467b42f791da) (w 0xc7419088d71206 0xbdc4178bf111b6 0x1b1418588de8d8b 0xbdc3d1820103fe)) (q (w 0xbde1988d1083ff 0x2b7c362ca371a5d 0x1ede5f888db03fa 0x1b02688c61b17d1) (w 0x1b7c26e4d1b8a6e 0x1e543ce88230fd2 0xbdc43b80ff1612 0x80434f81ff0976)))) (q (q (q (w 0x7fe5f888db0406 0x1c641ea87bd0fb9 0x1ae413180030c2e 0x11942a68a69105e) (w 0x3fc26e84df1612 0x80c100882303fe 0x12ec5f888db0d42 0x237c1c08c9a8007)) (q (w 0x226c0f5831f0772 0xbd415c834f0206 0x1e1439f896505e2 0x7f430c8ccd106e) (w 0x236c350820113e6 0x7ae001887717e2 0x7ac101c32d11ad 0xe481800310ee))) (q (q (w 0x1ae443b86190405 0x1e5441681eb9612 0x2fc446d86a10006 0x1a840f540039206) (w 0x1cfc4178bf111b6 0x240c00187eb1472 0x7ae27182f08007 0xa101c33110ed)) (q (w 0x98e3db88770662 0xc131832111bd 0x98e4f98d2e8007 0xd3c07586c505dd) (w 0x1aa437884ed11be 0x14b465c86850d12 0x23b45f888db03fa 0xbde0ff89070006)))))) (q (q (q (q (q (w 0x15fc27c867503d5 0x80434286a31216 0x241c5f888db03fa 0x344447446c583fe) (w 0x1b1436085310f6f 0x1e9c53487831556 0x235c69787a30f4a 0xcc419788df10ee)) (q (w 0x23d400188ed0642 0x1a34278400385ee 0x1b16521878085ef 0xe0018609151d) (w 0x12142e3489b9a26 0x290e0fb8ca512cb 0x19142c888fd1a45 0xe84628879f0922))) (q (q (w 0x1abc5108a0f052a 0x34720fdc8fd03f6 0x1acc5b943a18006 0x34bc0fd88de91fb) (w 0xd3c178879513e6 0x241c0fe82011442 0xc481869b03fe 0xe844858bf111b6)) (q (w 0xc44d88f48007 0x7ee1f6843e8007 0x7fe5f88b0911b5 0x146c26280eb09d9) (w 0x2fa4131877e8743 0x2b14304862b11d2 0xc8446f800311e2 0xc56288f084c7)))) (q (q (q (w 0x80c13188d70c5a 0xc54388f08407 0x14943db887684c7 0x1e0c00188f10a52) (w 0x98c19788d70f36 0x21dc5f48d0c84c7 0x235c3cd87830662 0x98e1318609065e)) (q (w 0x23b419881ff10ed 0x32920ffc2630406 0x8040f542038b2e 0x7fc481869b03fa) (w 0x23d20f5cbf111b6 0xc478872316b6 0x345436881ff1206 0x3472001c1ff1206))) (q (q (w 0x28dc0f541fd83fe 0x7f448586d11a5e 0x1c74483800311be 0x1a52001c1ff1206) (w 0x2cbc1a481770db6 0x7f6578879483d7 0x172a0ffcadb1101 0xf0c3c942018786)) (q (w 0x172e1e187aa84c7 0x33021e1c3c30f81 0x1314672479388ee 0xca628c83288f57) (w 0x1cf228cc53310b5 0x13141dd473d8d4a 0x1ede351870a8777 0x24023e0c51f1931))))) (q (q (q (q (w 0x1ab4617485b8d42 0x22060ee896090ef 0x25604a800b012d 0x25e25b84510969) (w 0x49e093800d0255 0x4ae30086870c09 0x21b225ac3751101 0x25d2046c925011a)) (q (w 0x68225bc9250102 0x1594227460188ea 0x1a34636455f8abe 0x181637886f317d6) (w 0x2fe2440c11f06f6 0x2a74442489b8036 0x216c41748d796be 0x212467b48db99ee))) (q (q (w 0x172c41148498d36 0x1c9e001872691bf 0x1bca474c6d314c5 0x27b459448ed88e6) (w 0x12bc2e348f193e6 0xfcc26184fa91eb 0x240e3578bde9203 0x241e0a88a0313b5)) (q (w 0x242e19a8337060d 0x34fa4b0c3f30bd5 0x11411a4a378da2 0x1e1c3ff858c846b) (w 0x2a761f984fa951f 0x145256dc1211849 0x622578c6ad0996 0x2c260df81c103b2)))) (q (q (q (w 0x1c9c227856109b1 0xc2a594c0030e6a 0xa8c32b4b5f85b6 0x1ca43aa81068caf) (w 0x9ec10a41078006 0x3fc0788bd28eab 0x93c0a9827b01fa 0x9ee001807504a2)) (q (w 0x2dce4ed8b851999 0x2d4a5c2c65b0e21 0x2d4e35586070c76 0x5c008801b1071) (w 0x25942e0486b90d6 0x1ab42cb851492cb 0x2f7e28b84ea97a7 0x2fa6251859b0b85))) (q (q (w 0x301a5f5c39f16c9 0x7dc2e08b750b22 0x28c64c089a11462 0x67c15882930681) (w 0x6e60dd81b9033a 0xd06358840516ad 0xff25f8c58509f1 0x3f439a8bf98f92)) (q (w 0x29740aa8151008e 0xf4c26f4c258006 0x1f0c3c3872b01fa 0xc344b6804907fa) (w 0x27b427d8c250356 0x16143d4875f1472 0x2dcc41b882f105a 0xc34c84bb199a)))))))) (q (q (q (q (q (q (q (w 0x12b4253801087a7 0x30be34884f0984b 0x8a241dc0031075 0xc39442298006) (w 0x2600180088e53 0xde2395c0030e55 0xc39a43798006 0x1cb6001872c8e6b)) (q (w 0x1e32399c0030e65 0xc056478d8006 0x1e3e001878e815b 0x1d423c4c0030f11) (w 0xc13347518006 0x2176001885c84cf 0x3b252cc00314b1 0xc5e740ed8006))) (q (q (w 0x31460018c82979f 0x33b2636c0031969 0xc6814c838006 0x224c28e89a88007) (w 0x146c29a88888a3b 0x44c4ba451d8a3a 0x1df411b41138212 0x18845fa45358e66)) (q (w 0x2a1e3158a8697eb 0x1dd23a1c7290e85 0x270a64dc2130e66 0x241a65ac6a30d4a) (w 0x5c4144cc181f2 0x33964d9801b0022 0x17b2676c735089d 0x29d41858d038cfe)))) (q (q (q (w 0x20dc41687a91a1b 0xe64506887e9a23 0x4e42874d138702 0x1bb268ac4cd0d6a) (w 0x71455b4d1d8d1e 0x231c454898f12fe 0x2262691c9471262 0x22aa697c1cb039e)) (q (w 0x352e07f8d4581ee 0x35360fb85230b8d 0xa5614b82950349 0x62256bc20715ad) (w 0x15ca6a7c0e90ab2 0x14326a8c7530fee 0x326a619cc33082a 0x9e17882f3004e))) (q (q (w 0xfcc1fa8c830b95 0x8f420886029aa7 0x15ec3ec4d558d62 0xf3c6764d578afa) (w 0x45c29984f29ab3 0xbc21d4d5b87be 0x2dfa1efc3df09e6 0x28e45684b7f844a)) (q (w 0x2b4641b882f0e7e 0x104a6aec2250bfd 0x1742fe4d5f80a2 0x1f141fe4d618bfe) (w 0x98c3ec47c58fb2 0x1f9e20887e69ac7 0x25c635c897104a1 0x2aa26b2c71d1395))))) (q (q (q (q (w 0x1c8c6724d67845a 0x35ae0e581569ad3 0x1bba6b6c22d0619 0x552377c6390c7e) (w 0x3fc0a94d6f8396 0x35ce3af81529ae3 0x1a9c0d984c509c1 0x35de33f89609aeb)) (q (w 0x1c226bcc71b19c9 0x28d44eb4d7b8d46 0x35f63ae8cfe946b 0xbc26bfc3f3083d) (w 0x1aac3844a899512 0x360e0f381be9b03 0x2fe26c2c06f04a1 0xfb427e4bf98e6a))) (q (q (w 0xc2a6c3c6b30c0e 0x33142ed4b0f961e 0x18e41378d898bba 0x299427d426f8c7a) (w 0x27b441b87a90c7b 0x14dc2094a65905a 0x13145ef4d8b8a42 0x36362628ca697bf)) (q (w 0x18ec31f86ad12bd 0xb5416b822892bf 0x1de3a180769b1f 0x1e223a1c3fb16e1) (w 0x1d412947718ee2 0x364632a8a5896e3 0x18e631f86390dd9 0xcbc1374d939396)))) (q (q (q (w 0x834177426f864e 0x30660e68c189b2b 0x94a5a7c22d169d 0x2d143ab4d97841a) (w 0x26f439d89889b33 0x257c4d3861f0c56 0xc2c60b85f092bf 0x15c20a498987e6)) (q (w 0x1c844af89b2934f 0x15e41d686ef1396 0x18fc4e78c210e12 0x248c13786bb0c76) (w 0x9be1908953065e 0x9be13787151b25 0x13f231dc03b0445 0xb54178463f8afe))) (q (q (w 0x236e07f88da8ddf 0x16fa491c075084d 0x8ac3964953895e 0x1ac45fa495f8f12) (w 0x271c31c8d649367 0x114587426f84de 0x12bc2a14639808e 0x5c24dec5c30b82)) (q (w 0x1de411b433b8676 0xbbc107883a938f 0xce01984f29397 0x1e224e7c11d1641) (w 0x18c0a94b0f963e 0x2fd60248250963f 0x240a610c3fd008e 0x1c9c26c4d658b3e)))))) (q (q (q (q (q (w 0x1cd41fd84fa9b27 0xf542a48c0a9b37 0x208a605c7bf089e 0x99631b826505ba) (w 0x15d216ec54d1045 0x2a5a3c5c78b0ff6 0x11242ba4d9d8d56 0x13ec0318bf49b3f)) (q (w 0x18d41324bf58e6a 0x2006400858c84cb 0x93c129829d0471 0x368625785c2853b) (w 0x342a6d1c06f04a5 0x12ec34c84dd0b6a 0x3696666882f1472 0x13ec6d3c049049d))) (q (q (w 0x33241814da980c6 0x332618c836f1146 0x8e251bc39f146d 0x1d5410a825104be) (w 0x1a143014dab853a 0x26c46d088689b5b 0x70c2da8ab1130e 0x11fc03a806900de)) (q (w 0x119427d81531a16 0x137426f854f077a 0x20dc3af84bb0d32 0x20b44f6882f1472) (w 0x36865b98579199a 0x36be0ee81f31199 0x2fd439a87551b51 0x8546d44bf58eee)))) (q (q (q (w 0x98413287730012 0x1b3c411421593da 0x36a43aa8c2084c3 0x1ec4394877307f6) (w 0x9965fa87c90f5a 0x5cc2e18cf51039 0x8840ee826f033e 0x251c4ab8cc911d2)) (q (w 0x1b3e46088a3129a 0x113c2b68be10632 0x27b45fa8579042a 0x1dce2a484bb05d6) (w 0x1f263fe87130ae9 0x1e146838aeb1b51 0x2bae41689ed106e 0xc3418586fd1a05))) (q (q (w 0x33265758bf9045a 0x1dcc3e4856d17c2 0x15242c68a750f52 0x2fd440284fb08fe) (w 0x20b44f686991286 0xbac66688370f0a 0x118c3e447738976 0x15242c687731246)) (q (w 0x3ac41a87d109ae 0x201427d847f01f2 0x3c434c894317ea 0x1e1441689ed01fa) (w 0x12ec1758ccd106e 0xc642bc86ce8ee7 0x1c4c5f08cc917c2 0x1ea41ea84470b1a))))) (q (q (q (q (w 0x1efc27d847f14ea 0x27b44a18bf5100a 0xbac41b8785105a 0x33344178a3909b2) (w 0x322367c6990976 0x1e3415e82530502 0x11342a8882305b2 0x89c05887190b1a)) (q (w 0x1de43ba81d71b56 0x1ccc13d87450ed6 0xfd40aa85cb0e56 0x1b3c03a83f30836) (w 0x1d243af877309b2 0x3e4075882f1472 0x2fd440284fb08fe 0x3f407886991286))) (q (q (w 0x20dc3c2882d13da 0x32625d82eb199a 0xdb4575894517f1 0x18cc31a88b3042a) (w 0x29d441b878505d6 0x28a44ac41d7905a 0xafc126421592ae 0xb443c68303041a)) (q (w 0x35b418583870706 0x2bac1e98733045a 0x15b45f08319042a 0x13ec3d481d7089e) (w 0x1e1434c894317ea 0x27b45f882eb106e 0x93625d8ccd105a 0x70c3ec85bf1361)))) (q (q (q (w 0x554396849908c6 0x1d41fa89230a86 0x1adc26b824d0832 0x1d7c0a484f509a6) (w 0x3ac41a87d1106e 0x250c07880fd01f2 0x27b45f884fb0d32 0x93625d8ccd105a)) (q (w 0x94210ac3190429 0x85213dc24f0eaa 0x83418142818e3a 0xafc5f0835b050e) (w 0xe0c168878d0e3a 0x35b4399830b070e 0xa041e983fb045a 0x9940eb846708d2))) (q (q (w 0x1efc27d87a907aa 0x20b44f6894317ea 0x136417588370f0a 0x12ec666882f1472) (w 0x17044d841d78d32 0x150c0aa844f0386 0x75c20c8075079e 0x162c5f8824d09b2)) (q (w 0x13d426986b70192 0x20bc51c875f0292 0x11fc07c80eb0af2 0x1a644a18bf509f6) (w 0x20b44f680fd01e2 0xbac66688370f0a 0x2dcc6d087230976 0x9420e87268193))))))) (q (q (q (q (q (q (w 0x9420e8ab083af 0x93627d815308fe 0x9320dbc175036d 0x137c23289db0a9e) (w 0x1a64132c4bb09ba 0x1d7c49089130503 0x27b44178a39106e 0xa1e0648ccd105a)) (q (w 0x24a42e686ab14d5 0x10c1fd8583123e 0x244c48b87271562 0xaf623f83ed1242) (w 0x10641adc5430b81 0x13d426986b7057a 0x15e407880fd0292 0x27b44ed84bb09f6))) (q (q (w 0x7cc18c8ccd105a 0xa1c07c889f123a 0x5cc63b42bd8192 0xf4c16888bd0606) (w 0x366c02183f51a0e 0x15245ed844f0e6a 0x244c34c82bd09b2 0x3f44178a391242)) (q (w 0x12ec27d847f01e2 0x333441689ed13b6 0x227c1b683191222 0x247414380eb01f2) (w 0x1c642c642bd8192 0x11fc489872b0ffe 0x298c62a892887a7 0x188461386850d56)))) (q (q (q (w 0x10c1fd891f0b9a 0x32f4627446787da 0x119c1e9858b1252 0x3c407e83cf122e) (w 0x27b44ed84bb09f6 0x227c18c8ccd105a 0x111c064828701f2 0x12bc05340f1857a)) (q (w 0x17042e182210a86 0x249c6738bed052a 0x3c426c856d034a 0x24740f982bd08be) (w 0x13d434c84d30d6e 0x20bc51c81490976 0x27b44ed857901d6 0x227c1b68ccd105a))) (q (q (w 0x3c6064828701f2 0x12d43868c670771 0x7741cf836d0a4e 0x22f462c82bd84de) (w 0x15e40788581164e 0xa1c07c889f13b6 0x2364666882d13da 0x1ec2064c4f50192)) (q (w 0x932078c35d04ce 0x9361de89ed1276 0x18dc31a82d71045 0x13ec0a9826503ae) (w 0x153c58f89ed049a 0x137426f8465077a 0x20dc3af86990976 0x3334416882f1472))))) (q (q (q (q (w 0x29a0ebcb730192 0x150c25184af0022 0x170414b86450da6 0xdd437885c3034a) (w 0x93613781f319ce 0x15e40758acf1022 0x5245b984d309ea 0x75c07f89370d6e)) (q (w 0x1a40a941d78192 0x240c199426781fa 0xa1c38f893e850f 0x16042bc88bf1282) (w 0x1adc0a48b730afe 0x3692143c1d70192 0x75c5b9828701fe 0xa1e0d784b283af))) (q (q (w 0x1a1448a82a5062d 0xf4e13786f10772 0x27b441b875f04c9 0x3fc4908913105a) (w 0x28e434c81d7121e 0x3260648ccd105e 0x119e1e883ef19d9 0x208a234c31f1255)) (q (w 0x28a444b44b58672 0x180a2dfc87d112a 0x15bc67646cf8486 0x208a389c1010ac6) (w 0xa7238fc6370c6a 0xf3c227476b8ef2 0xc64192887e8ee7 0x354c36488228f63)))) (q (q (q (w 0x3d425d83cf08ce 0x11a6234887c8d93 0x1da1e9c57707a5 0x9f414282530196) (w 0x83c178807783fe 0xe241c287890162 0x11142308bf91ace 0x320c3df86c907aa)) (q (w 0x3d4082872d0e8e 0x12ec169871f03fe 0xb4c10789fc8197 0x225418f8956850b) (w 0x94415186708aef 0xc7c4a842a38576 0xfbc1ea46c9911e 0x1fdc3fd87530f7a))) (q (q (w 0x358a3a3c4650aea 0x9823a9c3ef07e6 0x9861f787530f22 0x228a3e4c6af062d) (w 0xc7c4ac494586ea 0xe645854a6b912e 0xaec3c44aeb8d5e 0x15843ec42bb857e)) (q (w 0xe643e442bf8ada 0x1bbe1a986ee8f93 0x11a606487b108d1 0xb723d8c4451b3d) (w 0x137c23284670402 0x12ec169871f09ba 0x109a16ec3f30d32 0x1c9a3eccaa90492)))))) (q (q (q (q (q (w 0x2c9e26e84df08ca 0x111622287b11b25 0x15345f0c3390fbd 0x22545d88a2097eb) (w 0xee262ac26f10f2 0x8445284c5986ea 0xcf43ec4c67820a 0x15342ba87df08c6)) (q (w 0x153608187fd09ae 0x89c554829f04a1 0xf3c22786cd0006 0x83c2a684d9083a) (w 0xa7e1f782d30976 0x136413e841d04a5 0xbc419c8bf506ba 0x40c16984bb053e))) (q (q (w 0x1b1c3b984d8853f 0x354c411829f057e 0x1ebc25d82d30e3e 0x1ff4222429f87de) (w 0x28a44db44458e6a 0x24ea2a6c9b9126e 0x12d4179457597de 0x1d4c23382d704c2)) (q (w 0x2eea130c3f50976 0xfd423344b59b2a 0x12ec27d8467879e 0x369a363c58501ea) (w 0x21ca366c4fb008e 0xdc57b4773849a 0x1e7a3ecc5e10f5f 0x13ea57bc6af0732)))) (q (q (q (w 0x844130cab104c2 0x2fbe4f684bb05de 0xd3c2bb8a2114d5 0x11940ff858917de) (w 0xb5411485ec97df 0x844107867f05ae 0x193c17782f3129e 0x1c341a786af0d56)) (q (w 0x25f45358a210f3e 0x2fbc2bb857903fe 0x137426f854f14ea 0x2882114c6c90976) (w 0x29ac57b82d7928a 0x15e411481030aee 0x20b45b980c90d32 0x20bc51c88370e7e))) (q (q (w 0xd541774229999a 0x1dcc4454577841e 0x8a638c82288d93 0x8023a3c74709f5) (w 0x89c41184810be2 0xc3ee82dd089e 0x1ccc5938735050a 0xd440c8874d0012)) (q (w 0x319c53a87a9106a 0x153c683882d0e3e 0x137c23282d305e6 0x28e425d869909ba) (w 0x1cfc528820f105e 0x982142cccd106e 0xa143a3857d0afe 0x137426f854f08ca))))) (q (q (q (w 0x319c4f6882f1472 0x20b438f88370e7e 0x12ec66682d30d32 0xa161168bf884c3) (w 0x1b1c16ec4fb0616 0x3d416984bb0b12 0x208c19e87de8d8f 0x29d455485f10b96)) (q (w 0x2f84411433d85a6 0x8b412485cb05e2 0x12042228425067a 0xb4c2c6847f08fa) (w 0x8342ef433d900a 0xe3448582f1088b 0x359c31885f10caa 0x172410085e5045a))) (q (w 0x302c41184191aa6 0xcf422484470aa2 0x1ccc641810314ea 0xf3407a80090f66) (w 0x12ec169871f0d8e 0x1b2c19f433d93da 0x83c17689fd070a 0x33f85a6))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,421967748591690496340042742049644885458948),(2,1491011),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(19,51177630760659505729110241412768743430),(22,7674638256168252850309),(25,972894627433619589),(39,4990022473165680938140083596443780),(59,1814678264449886429630551740868213905272207024698354089988),(68,7969930301278451712136),(70,9150490359409638965264),(74,900812294652559497),(75,123159329702032),(81,539803820480350808250998997125),(86,389300641935232441916208542080817074249745),(87,4279923881266553200660),(96,131401304367238),(100,6198651001501764984857),(101,93411162435994257180481230265525605346514924216515786791209412988613920202758),(110,15975249690491451768851),(118,168797668150216573936684183442075429158916),(120,37480611392548597035008028),(131,163423802254450952530827460612),(137,9150292209824074612856),(140,117111478722713),(147,954862087519273109),(149,1071984270166769830),(152,9335178488075764588690),(153,16711999704),(158,1130525566757953671),(162,963859941059395735),(181,1148522920419950622),(182,136904701427878),(189,1126021967331434643),(194,28412044404934395033804826),(195,9076798002144061571207),(215,9335065929974206136480),(216,117112082432069),(217,1121518367436087431),(219,57430876234641815261855886),(220,38884421972781735581290032291088875668),(235,50779349004302458756079641),(239,1013431976445862045),(245,42208100642526010571310295726876237979),(250,8560262144832692625606),(253,8560262138234817019975),(254,169878237888550),(255,548888),(256,27112816739),(257,1148541614534877337),(265,1315075283132653572),(266,99514259046454),(273,810742502202318980),(276,3407751859117066763501077770182697),(282,10846928735012546469897),(283,10847144907794660253702),(284,10847144912193109417990),(290,819750800968704134),(294,5132063715993626837453501686284436),(299,100067437764742),(304,168800160675827558414922242089219447398420),(305,26643054691),(306,56831393532351879894265275609677766676),(307,1261054627659587589),(311,235),(317,732948758678933967724783665156),(320,56831393532353391051539793896146149396),(322,12961433468201827564956800591341862916),(323,5132006768031256964446632226848912),(330,1067448230181314708),(334,6004321182859828938078344638955526),(335,51354817150140019961987374037044117342433482820761127547255486629407122145143973822480388),(337,911213333409656503150812930056),(338,103365838430368),(341,105014636109975),(349,1783483730447704105),(350,631425892784804178123298168989),(351,119688268305299409180672066),(363,1148557005414645788),(366,31243054231885711980840314408387215969285268619268),(369,9224227824150620070042),(370,9224480046622218576019),(372,837769598330101906),(375,1387141674136010772),(379,138003005079700),(380,136905774579798),(394,139650191532086),(404,14430150857),(405,9187487474335262343368),(413,10404369016175280226331),(414,51353784981302446708140973525123388480668205951744881288630014925845285721366086427918340),(415,309071608233908304513234252764308613741843756231999492),(416,8523409192380991725769),(420,100067639189659),(421,126035018222850514941829173),(422,77078245219249011094184093),(429,614086269754220194849996669080),(431,1053946228801650850),(434,8633927506343123763357),(435,9335106447525834768546),(436,9335106447525364908189),(443,3481969),(444,262468981064678267941168398340),(446,2695479),(447,1135011022027219100),(464,136903627808789),(477,9408960992110882447510),(481,26374619235),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(489,76471568700150651062321302),(490,1459208065542299652),(491,1459212463857246212),(495,7969952820925856006277),(501,954875284611965060),(510,12027736546106405347334),(521,963883583378350214),(522,1035941177416278150),(523,1035945575865442438),(536,12581201908815595192340),(546,127558517030949),(549,1148541614736162970),(551,15053020595190753755202),(553,923326993851793540),(555,932334193106534532),(557,986377388634980484),(558,119860593524899),(563,2150158273491421285300415744196626),(564,50779349004302458756186164),(602,93096623225785011711418388),(603,74960817064825511073480744),(615,1148541610709139598),(616,981902380739747986),(621,1531274456545656852),(624,4990042282019735149658621567631494),(625,16980590653),(646,999917878962077846),(649,1013428127551529110),(652,117111478493331),(654,977398225181523992),(659,17114833069),(666,252559716987521837668862312452),(671,68009715161149554038136982),(678,1008875594085826612),(679,12544308439912179998740),(687,123314344747336099095494722),(698,69277554925620),(699,11363433064927097757716),(735,684616420914790424),(741,27381252195),(744,1148548761964232863),(761,1148557008301646007),(762,1076488417469587590),(763,75264709141079201391853694),(764,1044959372122824868),(768,7564052382712339865754),(770,1139527816331042964),(796,12618969110134265028615),(797,810742502202318997),(798,12618969110135272095799),(799,1540300898059345990),(806,138554371571884),(811,13503584176538181550119),(816,139654017630414),(817,131407076245678),(818,139654017433774),(833,15790962430028167135282),(862,77077212210581484134981782),(866,10957888426480662511636),(867,2096685879127920870291946195288394033235095733663241912324),(868,42041865953989732891010377682256101400),(870,846840451219166216171825692679),(871,74357498236005667501957255),(877,1144052860663316666),(880,1013428677173125273),(887,11363757363134139375652),(891,8744680027829260558468),(902,140203706269886),(903,108313439240333),(905,2150165700526935801809428260470790),(911,1860050424959746098),(915,22972247214609227875139588),(916,1751936540138848260),(917,1769950938648330244),(918,1787965337157812228),(919,8523368657784919367830),(920,15237379927543069704211),(921,1823994134176776196),(922,1842008532686258180),(923,9224412492627606724791),(924,15385107025613780828180),(925,3800452665382795665449),(926,9187550532977523703905),(927,3547445),(928,31435281412784490321313800),(929,108211478896886720403652615),(931,3813596226616947628436622882889160679548485636),(932,3547409),(933,15384953880132746117139),(934,15827675737901775355923),(935,15643208297164679839763),(936,1751958533056086060),(937,262473212563341868572330221634),(938,1315079681783144452),(942,3514649),(943,3547417),(945,3318043),(946,3350811),(947,3514655),(949,7951437456570546440298380358909958),(951,3219749),(952,1319612968828518444),(955,3350821),(957,3252519),(961,3481897),(962,3547433),(963,14499618272979467206722),(964,1783483730447679532),(965,2515281263158786803703400460992540),(966,1819512527466643500),(967,1842030525603495980),(968,14942340130748496445506),(969,16913375373),(971,2531609),(972,3121461),(975,1148557009710989502),(976,2548009),(980,3547447),(981,1121518367436087446),(983,98967322140813),(984,12839492374438441771036),(986,3350847),(987,1148555360644874430),(988,3187015),(990,3285317),(992,123709488226505),(994,2150187984958800258232302042628102),(995,3318087),(996,1148518522240155798),(999,3481929),(1000,3514697),(1002,80273342496875),(1003,15385134060406556999730),(1004,8707881124070914588813),(1005,15938536382617843548210),(1007,15053110685878018850874),(1009,140201759989950),(1010,103065538357668497993728060),(1011,74357461301979076927676551),(1012,3514709),(1014,35062649212482430412857364),(1017,136903559659574),(1024,120897230973367289347948574),(1025,756685010740740136),(1027,900800198816596040),(1028,954843394345042004),(1029,1134987379439861884),(1030,1143994578694602878),(1031,963850593599782998),(1032,138550545686580),(1034,3481959),(1038,819735405523927094),(1039,554659404659050867546205044872),(1040,8302007728900270194847),(1041,15237560107816880586802),(1042,1035908187637710950),(1043,684627416702812184),(1044,1008886589873487968),(1045,810728206269186100),(1048,8560239617486827618436),(1052,657604719426961424),(1053,419247152002633912475140212974033521770502),(1054,1117012568181407864),(1055,188570405363762),(1056,9408893443614701092999),(1057,1396185707164639263),(1058,1139506924200648861),(1060,4464580473187864035348),(1063,684626311486185496),(1066,8486403092793753395252),(1069,15384967400829514850324),(1070,119998505593084561551015940),(1077,981897982155816976),(1083,9408979014756333183182),(1088,139102516584605),(1089,122407650373614628820762655),(1096,981897982155882520),(1101,8634058124478226407589),(1107,12101532540045925842952),(1121,11363716799950899027988),(1122,711649014467035166),(1131,900803498021822473),(1133,36573843348953219870400537),(1135,124836643967877542341918770),(1137,3394583752916427022356),(1139,27808430103891370167140360),(1140,139102919237789),(1142,139101979844796),(1144,1860038328989442086),(1146,1013428676904353937),(1148,1148554809748136137),(1150,1071984270166646959),(1151,3579051193653321211912),(1152,1540287703248609299),(1153,1148557008100057247),(1155,3468379745756368805908),(1162,9335106446975810519202),(1169,99135754491495030840434713),(1175,1053944579265675409),(1185,544999333566275651),(1186,1139514621787815964),(1193,8302034751047320469649),(1198,9261373529272213880982),(1199,17613609726801645310645872814238875652),(1200,108202919607636519910301769),(1202,123709555335328),(1204,1116994974048518160),(1205,9076798003793396162695),(1206,170428463505427),(1207,1139540462594072772),(1208,36574286156368385428209672),(1210,1116972980930379896),(1212,1148557008100319422),(1220,272378244514514773323964366886),(1228,981901280825409620),(1235,1035941177416278159),(1241,130857387614409),(1246,614086269754220194847312248977),(1251,14462706746241732370438),(1253,51177630859696522518938014278855327750),(1255,118761551274117),(1259,12618036868861838114889),(1260,1035927977974374454),(1261,188022797295701),(1262,6383316631413488566420),(1263,1148546560659128482),(1264,154487692648518),(1265,3468379737510031597576),(1266,113260906135695),(1267,1540284404713701407),(1268,11363577188362450542617),(1269,9408812373322977894598),(1270,3383639),(1271,11363865449525263376434),(1272,31133308234815862963773448),(1273,3383607),(1274,2547993),(1275,154485544902706),(1276,2287643992258695602196),(1277,3136225745947647541273),(1279,140203706269907),(1280,65892360838755939798630540),(1281,2810137),(1282,28412966863747914834059281),(1283,188022797295667),(1284,138003206545556),(1285,9335174021313803755668),(1286,170428463505461),(1287,17114833132),(1288,12544308438262644121620),(1289,9408884439714182586569),(1290,93091568025196665124397081),(1291,981885336094474395),(1292,1062948476562669620),(1293,1053947327709200543),(1294,977365239832674376),(1295,977347096280104984),(1296,17114833084),(1297,1116981226327769118),(1298,10268639272),(1299,88520954478622),(1300,17114833077),(1301,12654988898856275050516),(1302,140202833805471),(1303,977365238222061640),(1304,77076917134721799896612936),(1305,1148555360443490463),(1306,13245226167367962869833),(1307,1148557008704356511),(1308,3416405),(1309,8560262144832222838920),(1310,1062973770363863209),(1311,10268098600),(1312,74357498236005668642955430),(1313,123709555335321),(1314,16980590749),(1315,8053391384),(1316,972894631594926281),(1317,140204713017532),(1318,1053944579265732770),(1319,972894631259349140),(1320,11363739315200122454036),(1321,98966314582056),(1322,10268082216),(1323,9371635122109512581172),(1324,262470492037476332793191841836),(1325,16980590773),(1326,1261054627055607827),(1327,118761685950612),(1328,1040445326731427912),(1329,139104999612573),(1330,1697904892972613687),(1331,136904768757975),(1332,3416373),(1334,25692699239112873404039188),(1335,140204444549336),(1336,9297843613625530097688),(1337,963858841211764822),(1338,3383655),(1339,1139534415481462938),(1340,287229897544285106193853259796),(1341,11363577184513824161817),(1342,972894631594893460),(1343,238047958810662),(1344,1044959372659425413),(1345,1044959372391325892),(1346,127558517137613),(1347,136903694934217),(1348,10957888430329154650148),(1349,1044959372659728548),(1350,11363716812595618291732),(1351,2555846082366163931527589801771038),(1352,1121531562716471497),(1353,207263780978758),(1354,1878091758349754388),(1355,1148557009711120606),(1356,16980082875),(1357,12581147876616525348872),(1358,1540287703248683081),(1359,11363716799950899028004),(1360,136904768676041),(1361,9298212983020935807172),(1362,1139538264241840324),(1363,1139538264241840292),(1365,3514711),(1366,188569935560742),(1367,138555176222774),(1368,262470492037476336092465086468),(1369,9335160511064878760114),(1370,12544222866021097578525),(1371,38386530966984125631946777),(1372,127549993164837),(1373,8560307183027519807652),(1374,10367592616121956859924),(1375,2695449),(1376,138548666441752),(1377,127558517104804),(1378,136904768676053),(1379,170980367065158),(1380,1148555905367113890),(1381,972895731307806868),(1382,2941225),(1383,810733700538114069),(1384,113945538557681798851362836),(1385,67102393593621030745907350),(1386,1261030437799796753),(1387,8634116660276118233255),(1388,139649251811368),(1389,7859209291242790887558),(1390,6936818032816711508108),(1391,11363577185613537116185),(1392,99135754459968184181399577),(1393,1148538315596882077),(1394,1044959372122628260),(1395,139654017376430),(1396,1391629878721413128),(1397,140204713033911),(1398,756683907134595081),(1399,1139538264241578148),(1400,9408839397120100843670),(1401,154485075099686),(1402,2793753),(1403,140204712902839),(1404,169880385634374),(1405,3210102802481504731174),(1406,2433305),(1407,1261054628464951321),(1408,3210116313278843133972),(1409,3210102802481504755750),(1410,187468880224276),(1411,35062243352584859074895892),(1412,4503234731298638596562915014361230),(1413,1148557009711120574),(1414,139654687866932),(1415,32038674249289998237212676),(1416,136903627808916),(1417,170427993727014),(1418,139651399295048),(1419,138552692973652),(1420,6936696435076882399379),(1421,7674638256168252850185),(1422,180871810457608),(1423,1261030437329993735),(1424,118761551200389),(1425,118761551708361),(1426,762635447248204008602091298866),(1427,56494542790847540506626119759902588932),(1428,31058303747765227422242107913627348262702691696644),(1429,1121531562716373145),(1430,9076811516241478590614),(1431,1108009767241474203),(1432,136904230830132),(1433,12544348966810663755796),(1434,123709957996577),(1435,140204712845471),(1436,1337586683192967176),(1437,257506036793998641153001553928),(1438,22064667280066536146149396),(1439,69823731201487537983512728),(1440,10920801280799883444249),(1441,12618144960200697258015),(1442,15237506058024617959494),(1443,12544348967910376710169),(1444,139650191564854),(1445,12101532526851584565256),(1446,138555109138552),(1447,38387195193903562189365289),(1448,6936754982421794029713),(1449,631419243840446821342454792354),(1450,74357239914028594649227462),(1451,9076811514592278274246),(1452,9150553435095270719608),(1453,1148555359034204343),(1454,4280068014048962846740),(1455,170427993604115),(1456,103915996954748),(1457,1053946228331790493),(1458,9408965512753745215647),(1459,197368176328774),(1460,33249297426088229769625638),(1461,257515709381291294091886362632),(1462,1121524412534292534),(1463,887303695062114436),(1464,89464347903039054343864345),(1465,544992735825420373),(1466,1013428677173125280),(1467,1144051210187161672),(1468,1013430327178879136),(1469,8597155632980245651604),(1470,139653412790374),(1471,9076870067985173766183),(1472,71938096822548198350643345),(1473,9076843046387409543207),(1474,77078245480481981489201327),(1475,138552693170293),(1476,1035944471051493460),(1477,9076843046387410083975),(1478,139654620749944),(1479,4464634523531157512200),(1480,5030646720144626139966433471561894),(1481,12101951378660031799304),(1482,12101532526851450347528),(1483,1067476821242126496),(1484,41211057931422660685249863994376003623),(1485,9408852906269715513494),(1486,1017921279804940452),(1487,1143993478645424169),(1488,5030552625516973389041000359534712),(1489,71939277553794800009076881),(1490,108202698242201285109932073),(1491,1134986279256465449),(1492,954842291477291049),(1493,900799095143538729),(1494,139648178298904),(1495,123709554950239),(1496,1139539361270186146),(1497,12544348966810663952413),(1498,139105000038597),(1499,15385715024758487793714),(1500,138004548583588),(1501,139104060211364),(1502,631423777607526361175199858847),(1503,17047715961),(1504,1139529467276435661),(1505,65289669037080275546341511),(1506,1396146124410396679),(1507,1144034165945630846),(1508,62871559003799854209179781),(1509,53199119357155448965939336),(1510,1261048030589878297),(1511,38085074311364760144543774),(1512,103365905481791),(1513,9408852905719624155286),(1514,9150553421901131186296),(1515,1261048029985841169),(1516,76773726314028768258408464),(1517,1013409432498028692),(1518,12101960385859286540296),(1519,123709488275652),(1521,3088665),(1522,4464634540571238801416),(1523,1396220891536703526),(1524,1148541613930782880),(1525,1148555360443572383),(1526,139100368961684),(1528,1540281106178916383),(1529,123709555343513),(1531,99135754491495030974652441),(1532,252563344724350999821138575364),(1533,74357461157846294518423702),(1534,1261030437799796743),(1535,11437229051169969840137),(1536,10367538570177045364744),(1537,118761551200403),(1538,579421832775745762476176982148),(1539,981902380337037398),(1540,614085362838499057492575682680),(1541,555397317357814417323872554587398131433476),(1542,10367538587771379154952),(1543,140203706269855),(1544,89464348038150891455676424),(1545,38385424085766964454301704),(1546,139104060145851),(1547,2941239),(1548,29318738769638769777909768),(1549,9408965512754081022158),(1550,163279624413192),(1551,31433842382079912250122248),(1552,6612798422729536300421297610293289),(1553,9297978721614351212598),(1554,8634089656273022886021),(1555,609136625549358428175966994566),(1556,8560262142083443769477),(1557,7969952822025031950483),(1558,31133049957879182753439785),(1559,124808865546388),(1560,8191327264457543311495),(1561,4503229787095005882048728666259588),(1562,7564011834922329342097),(1563,53198639737299335484866695),(1564,139654017458350),(1565,8302034751047723122833),(1566,8560081976655523119113),(1567,139654017433777),(1568,1148538315999994054),(1569,4464535454786058362900),(1570,9408961004756541432034),(1571,1076486768202145926),(1572,981886983952621719),(1573,8302034751047723458720),(1574,8302007724501753921695),(1575,138549740380200),(1576,56826646987983072070380302455825514500),(1577,114852565071885135562563644),(1578,1148513572692656152),(1579,108202919607636519172038694),(1580,1139515171141845149),(1581,16980082861),(1582,136350716928040),(1583,980480550969046753614878007362),(1584,63778253305456582278062212),(1585,4990042280206309504225034221305990),(1586,1612345298024783945),(1587,93091752605228492617228293),(1588,135805256892580),(1589,120410819035284),(1590,2576128490155799620174094440783916),(1591,123156577624104),(1592,129757943226564),(1593,136905037242564),(1594,136904701411437),(1596,9076770979996407218326),(1597,197366028582950),(1598,1540287703718486089),(1599,17114833053),(1600,136905171460193),(1601,15089819494550180372486),(1602,33249297426094277889024070),(1603,12654934865557425012774),(1604,591805464962424588981524570308),(1605,1148557009912316094),(1606,123709354033353),(1607,123709353959572),(1608,123709488275604),(1609,12101532526851450413073),(1610,15200585535083281694728),(1611,1013431976446255305),(1612,1013428677844263113),(1613,19948899517284195091136516),(1614,207261633232934),(1615,1126035162276708530),(1616,136905708208329),(1617,16980590753),(1618,123709958062233),(1619,118761551708293),(1620,118211795853513),(1621,1139548704904274066),(1622,1148541613997555871),(1623,1693419988130013225),(1624,9408911461862038323398),(1625,1261037034869596185),(1626,136905774579814),(1627,1121520016569286804),(1628,1121531562716569813),(1629,972894630990553221),(1631,1396172513025081385),(1632,3468379745756368838681),(1633,130875555151731544973287449),(1634,887308094182588581),(1635,1126035161941164083),(1637,136905708331224),(1638,206716307046485),(1639,1013428677843878047),(1640,8302007728900203421856),(1641,1148548761964372158),(1642,972894630990479507),(1643,93091568137790504300855325),(1644,981888634763567250),(1645,127558852575396),(1646,8523368657784919343254),(1647,1126036811544150194),(1648,170432154550327),(1649,9076770979996205965462),(1650,1008926177124515936),(1651,16980476061),(1652,846763051541692449),(1653,16980222140),(1654,262470492037476332790507159556),(1655,238048428613685),(1656,123709957996701),(1657,16980590765),(1658,8634089656273023344775),(1659,206716307046453),(1660,12618969113984703643703),(1661,1860038328989499447),(1662,9335178529859555410082),(1663,1261037034802487321),(1664,1017926228882333860),(1666,16040902799),(1667,13909236889828251287559),(1668,3468379745758382317621),(1669,4464634540571238801428),(1670,124833028351989302738477094),(1671,13208440771110232670246),(1672,13909340484717529980966),(1673,11438129848618462912536),(1674,999917878961954963),(1675,1697874653382606856),(1676,188031454339154),(1677,1121531562716569801),(1678,16980476083),(1679,10330361346455935025169),(1680,10330307299411780313096),(1681,5152256986357187695228252882272281),(1682,1148557008301646014),(1683,15680227915793647288358),(1684,11474370266987869519910),(1685,163281168121894),(1686,1139538264241643693),(1687,711654505246302225),(1688,1044952225699930276),(1689,188024340856919),(1690,1148557009174192318),(1691,140200484135007),(1692,1067469673342738564),(1693,631423777755100336306609701014),(1694,102763306875732796166021140),(1695,1148555359436914878),(1696,1076477972109123718),(1697,4990047236500344315685013342699654),(1698,7822122094977765023765),(1699,117112082866324),(1700,123709555343517),(1701,954848886466486293),(1702,123709488234649),(1703,116010960257179),(1704,2150173130585465956269840052797468),(1706,8560329705974398263431),(1707,119687567288493311217205314),(1708,17614096571487847391846150224063021060),(1709,117111478493317),(1710,9076870068535266394151),(1711,963883583378350217),(1712,9076870068535266394247),(1714,1148557008301383839),(1715,11437445230550093045801),(1716,1008926177124515961),(1717,10330316306611035054088),(1718,1396172513494884393),(1719,1261024939771830280),(1720,1261054628464893960),(1721,238045945298952),(1722,616563660990074482535658275016),(1723,108202919607636519171989555),(1724,1008926177124515967),(1725,1148555360645005502),(1726,1932073379280691225),(1727,99135754595085519656919108),(1728,1148555359906750654),(1729,8302034736750850654350),(1730,89464347790445215167488017),(1731,846822926480880854652949348439),(1732,8707908162161353261224),(1733,9187491977934352736390),(1734,118761685950597),(1735,2150190453584401461496005454520324),(1736,2251609940426824538008949281472556),(1739,10921215642752396894216),(1740,10367565622565296332870),(1742,1148557009174192350),(1745,89464347790445215033270289),(1746,299612925157468246982843899924),(1750,9261310487124506099878),(1751,88521222914078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611504,get4 s2611504 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611504 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b46b386fd0be1 0x97c05880768893 0x172c411833906ba 0x118419f82f10892) (w 0x161c0b7844f079e 0x75419e80cb0b06 0x1c7c53a89ed0d8e 0x320c08184bb05a6)) (q (w 0x1d8439487ad0ed2 0x3d439587450012 0xa7c142407783fe 0x27b425d84fb0616) (w 0x3d43968c8305a6 0x8b437d88de8163 0x2c4065c30b0612 0x1adc03b84d90f62))) (q (q (w 0x28e43a487850f52 0x20b441a87d1105e 0x320c3fe81030d32 0x1cfc6338b7304c2) (w 0x33341698d07106e 0x3240ff82290976 0x13641e782dc80ef 0x1dc2be8d570abe)) (q (w 0x98407a8c830e5a 0x1ea45b980c903fe 0x319c4f6882f1472 0x20b438f88370e7e) (w 0x33341698d070d32 0x1c2a03bc2290976 0x1da058c6af0732 0x19c21140778e3a)))) (q (q (q (w 0x8b42f8406787ea 0x5a60b4874c82df 0x13ea0eac28304a5 0xfd427d422988fe) (w 0x97e00082291562 0x1d5427d83fb1841 0x40438986cd00ce 0x1e2c3ba87c301e6)) (q (w 0x135c25d87910f0e 0x162412f8cec80cf 0x2bdc49541018b0a 0x1a2c2ed42619282) (w 0xa1603b84688507 0x40608082db02d1 0x24e442a864f02dd 0x2fac1cf86ab0e1a))) (q (q (w 0x1bec411429f8da2 0x13ec184875305bb 0x161c227873505b6 0x40445f829f1282) (w 0x14e449883d10e8e 0x21f449d825f194a 0x1ea42bc81ff126e 0x20b453a89ed106e)) (q (w 0x137c232854f106a 0x28e425d869909ba 0x225a080cccd105e 0xce6514829f864a) (w 0xb7616d82dd12d9 0x1cd41e883fd09f5 0x27b425d820105ba 0x9412742018b0e))))) (q (q (q (q (w 0xb765af87350056 0x1f0c16e822d0401 0x97c3c88787089e 0x161c4f681ff0976) (w 0x804192888e8403 0x1e143d481010672 0x11942a7882d106e 0x12ec34c84dd09be)) (q (w 0x406666882f1472 0x80649f83251129 0x3cc23341018202 0xdd429c88a11262) (w 0x3ce49d86f1194a 0x15bc12fc3751141 0x3cc26c80670de2 0x21f449d89410da2))) (q (q (w 0x19e0ff84bb126e 0x161425d84fb1452 0x20d43e8858b0b12 0x20bc51c882d13da) (w 0x15e466688370f0a 0x19c14f81010d32 0x20d43e884bb09f6 0x20bc51c882d13da)) (q (w 0x1a6466688370f0a 0x4042c585890b0a 0x9ea033c2010af2 0x3ce1158047808e) (w 0x1cac115804709f5 0x191c11140478ede 0x1ee411683fc8673 0x1ddc3dd80f305ba)))) (q (q (q (w 0x111c2268c0b07aa 0x19fc5f3870c81e7 0x8b40b785ef0c9e 0xaec0ea867085bb) (w 0xb6411386570f12 0x172c3b6882304f6 0x107439a872d0e52 0x154407983f50836)) (q (w 0x1ffc40d858d089a 0x27b40ff84bb008e 0x1aac1b78938808f 0x25020eac79f1442) (w 0xe040ea427b853e 0xa42bc804712da 0x3cc400404784f6 0xfec54e8b5f0012))) (q (q (w 0x7fc25d8047045a 0x12ec27d802913da 0x27b425d822913da 0xa613789de8013) (w 0x286a023c26f04ed 0x9bc1b440f384de 0x9de13783648453 0xd7a14fc26f1545)) (q (w 0x9bc5b1433d84de 0xd761378bb0867f 0x2ef21afc26f06cd 0x9bc008436584de) (w 0xd9e13789148023 0x5a1b4c26f125d 0x9bc00d401784de 0xf3e13788408037)))))) (q (q (q (q (q (w 0x33f220ec26f1809 0x9bc526444784de 0x11361378cf48893 0x6e2230c26f1849) (w 0x9bc44d41b984de 0x9be1378ad688cf 0x15e40ea8a2902d5 0x75c5b9806704f6)) (q (w 0x91c03b86dd050a 0x1ed4151838c82d7 0x118c40282d90042 0xc34185810708d6) (w 0x11fc3898a8f0b1a 0x8b416e8b5f0e86 0x13642a4857502d6 0x1a6425d827b0012))) (q (q (w 0x1e143d4857903fe 0x27b44178a39106e 0x20cc1bb882d14ea 0xa140808067199a) (w 0x75c5b980770dba 0x2a4c6664009848e 0x1c6400440218976 0x250451b89388013)) (q (w 0x1c8c0044067917e 0x1dc38e82008013 0x26004824703ae 0x289c44581e710e9) (w 0x1c3468281be80ef 0x41e008882a8203 0x2a3a0b5c31f1039 0x7566368a590706)))) (q (q (q (w 0x2072033c067127d 0x202a0ebc0110036 0x5c41242018036 0x21ea13dc0110036) (w 0x1c1a064c0090192 0xfb427d42858d16 0xb761698d068547 0x79c44c438d9906)) (q (w 0x322231cdaf115e 0x20bc66644698646 0x2252235c4dd1472 0x5c083447d8e3a) (w 0x3fc40841078036 0x135e234848188fa 0x28e44178cf71021 0x12ec23484d709ba))) (q (q (w 0x2462744d78d32 0x1546014870a89b3 0x135e26b832d09b1 0x3c00a871d1015) (w 0x33bc41b44d98032 0x1b2408185be8abf 0x15d607586dd09a6 0x134c49b824d159d)) (q (w 0xc8c2c1c0ff01d6 0x13d4391846b0aea 0x15e434c86b70976 0x200a235c0c909ae) (w 0x227a2bac0110036 0xc94487810318fe 0x33344178a3909ba 0xcb400486990976))))) (q (q (q (q (w 0x24a226bc46b09ae 0x2423584d7065a 0x135e1d5804688d7 0x161e49580ff10fd) (w 0x1021c6c4bb0719 0x188c66d45cb8132 0x4400b82008cab 0x195e2f482368403)) (q (w 0x1b1e44580ff126d 0x2a5c3cf865b088d 0x1b2636888790d56 0x11c35583a30201) (w 0xeac35e410186ca 0x21cc081887c8d7b 0xeac5c246cb959e 0x193c38646fb8d56))) (q (q (w 0x40635e81008dfb 0x3f40aa863901d9 0x1c4e2d9846a81db 0x297407e86390e69) (w 0x99231cc15102aa 0xc34024872d01fa 0x27b431c81ab12da 0x20b43d4875f1472)) (q (w 0x846668837105e 0x2452a40fd8d32 0x3f4547446988d2 0x159c2b682bf089e) (w 0x8423f846b0a92 0x15940768da481fb 0x8423f85490b6a 0x27b441b875f0f52)))) (q (q (q (w 0x992010cccd105a 0x3f449f8c7f159e 0x20b43af8a3913da 0x21f46668837105e) (w 0x3b6234892d0d32 0x294a07ec0b9019d 0x3b623480ed0012 0x1b4438583a7088d)) (q (w 0x24ac357871d127e 0x15e423488dd01da 0x25b419d874c81db 0xbd426f802b0e5a) (w 0x12ec16e82d3071a 0x1cfc3d488350d32 0x1d944178a39106e 0x20b44f68280857f))) (q (q (w 0x20dc3af882f1472 0x222c363896719ee 0xcee07682eb0e26 0x137a1d3c175008d) (w 0x163423288051906 0x1fe2234c549151e 0x11a43d887fd057e 0x12ec16e85490d32)) (q (w 0x247215fc82f1472 0x2419d8713065a 0x11a618e887e8677 0x1d7c51c89ed04c9) (w 0x20dc417882d1286 0x3b434c80ff19ee 0x2302064c0c908d2 0x714685446983ce))))))) (q (q (q (q (q (q (w 0x3240048a3e8acb 0x1de432b88228193 0x3d41c6872b0fbe 0xe0c23284df020a) (w 0x1e2c18584fb070e 0x1c7415f8589141a 0x16c423585490012 0xb4c25d82dd0676)) (q (w 0x20dc3d48305000a 0x20b44f6882f1472 0x3b434c80c90d72 0xd543a68c9a81eb) (w 0xbcc26f802b0322 0x28e407a810314a2 0x20dc41788350e7e 0x1ae416e82d3000a))) (q (q (w 0x12ec07680c9060a 0x32623580090d32 0x2564004831d1251 0x134c12640ed8192) (w 0x225c07c88b901d6 0x1d7c51c89ed0502 0x333441b882f105a 0x13d444b80211372)) (q (w 0x25ec23585790d6e 0x3b4064871d13aa 0x240648929065a 0x1234383402196e6) (w 0x16b2064c4170916 0x3b63cf8b0b0922 0x4400d80170039 0x41614686f281eb)))) (q (q (q (w 0x6e20c8c71d136d 0x11241dc41b982e6 0x80215fc33f02ea 0xb7643784a7095a) (w 0x75a19dc0170ae9 0xe3c02341d7802e 0x11ae18e8958871b 0x8da2a4c5691171)) (q (w 0x2d7c4b682378542 0x8638c80208aeb 0x6fa234c4691299 0x4b40dc458d8702) (w 0xe361ca838c8373 0x35620dcc1e30371 0xef4558463987a2 0x164c2ce81068caf))) (q (q (w 0x1ca613f82128e27 0x24ec00483231241 0x1c7c41647438042 0x1f923a2c2d30d72) (w 0x1d1e5d9857106b2 0x1d0c3a2831d12a1 0x1a6400480211242 0x350c30140098976)) (q (w 0x17fa313c6270043 0x3e4449474395ce 0x3e444b4745916a 0x11943c547499172) (w 0x1d4e10b8aee8e9b 0x4b6096812f12e9 0x20f2097c9ed0545 0xd32151c4a7095a))))) (q (q (q (q (w 0x137a1a6c0471592 0x21b23aac4bb160a 0x321c27d4761859a 0x1da62ce883c8ecb) (w 0x178a3b7c5a31079 0x2aac13247738c9a 0x1e9c51c875d0f0f 0xf0c4e3478b8f46)) (q (w 0x1e4632380468787 0x1fd23d6caa707d5 0xf469c47b19ae6 0x189a3d9c5df0bba) (w 0xe7c3db47b59716 0x26fa3dcc8bf0f6f 0x27cc67047bb8256 0x30340aa47c38eae))) (q (q (w 0x1f7e1f5829e8fbb 0x2da23f2c2b3088d 0x1c6c4e947fd87f6 0x200632c8d9c8fff) (w 0x20162c8859b1079 0x26323b7c5ab0edd 0x1c544db48118e2a 0x208e39089d49037)) (q (w 0x1ee62bc85810f71 0x24f2419c721126d 0x21060048323065e 0x1ea440a8d770611) (w 0x193c54e87f50fe2 0x1a8c6458a970702 0x226e03281529133 0x104a46fc78b1419)))) (q (q (q (w 0x3414388490b8cb2 0x12a441e4915837e 0x1d743f48264925b 0x9963ca879d13da) (w 0x894185492f93d2 0xfcc5a28c949287 0x1a84497497d8ca2 0xa845e7492f81fe)) (q (w 0x277e506830b138f 0x2b4a4fec16d135d 0xe9418b4a1b8746 0x28de1238a46944f) (w 0x1c844da4a3f8012 0x294e0e5886c949b 0x29562b881c5160d 0x2e3252ec34f13d1))) (q (q (w 0x79c2e04a6b8012 0x2b8c3448bea9527 0x170c254883d0dae 0x2a8e2cf81e717d2) (w 0x255215fc2bf0379 0x1cfc4f48aa7863a 0x22d45d983590fd6 0x29ac51685431546)) (q (w 0x210425d84f509a6 0x2451f814913a2 0x72c256886c94d7 0x15e42c88907107a) (w 0x2a8e2e385c112ca 0x2c1c3f581ab19dd 0x1a8425d84dd16ba 0xd5c4f44aa981fe)))))) (q (q (q (q (q (w 0xe1c1c18a690f1e 0x72c57f89fb0eb2 0x170c22784af10da 0x2ac64b985790b12) (w 0x27c569c5911079 0xb3425780d90b86 0x241c0e5886d011a 0x2a8c2a18be91562)) (q (w 0x2554554856d0ac2 0x91c27a84d3063a 0x22d2551c0ff0292 0x1a8425d8aa314aa) (w 0x2a8e4e88b8d01fe 0x7cc45a8571160d 0x29ac4688aa30386 0x244e886a10976))) (q (q (w 0x29344208a3f01fe 0x27a2535c00913a2 0x167c0ef4aa38f2e 0x2b5e1ab89c69563) (w 0x2f3a313c6a50c4d 0x2c1618582a104fe 0x33b2535c32f14d5 0x276a5b1c3fb07f2)) (q (w 0x287c2e0483f907e 0x2bea5b9c9b516d3 0x181a5c2c23307f6 0x287c5ba4bb18826) (w 0x20f25dec9b51316 0x2da25f0cc4d0b26 0x2da64da889303c6 0x287c5b48bbd17c1)))) (q (q (q (w 0x26d444981e31316 0x2da6161836683c7 0x1d362c285890e99 0x19141ed82830dd9) (w 0x15fc48189d28507 0x2bdc4e949038af2 0x29125f0c5790b16 0xd544f44be78da6)) (q (w 0x29a45478c6d06ab 0x2c1c3ac846508fe 0x2bfc3aa8b0113f6 0x151c5f388b5039e) (w 0x21b425484a3107a 0x17044de85c30a86 0x1a8425d84f509a6 0x15e407f814912e6))) (q (q (w 0x69e4da81e7034e 0x1d344de8a530ea9 0x13d4269818d03e6 0x15e44da814912e6) (w 0x29a41aa878c8e9b 0x1d644418383070e 0x71467f856f13f6 0x2344554874d116a)) (q (w 0x25cc36e86a1034e 0x9fc07841a781fe 0xa840ca833501e3 0x1cfc18589e915be) (w 0x2d7441f87f50f52 0xb4c0d3890713b6 0x1b74350831d12aa 0x210451f80ff14d6))))) (q (q (q (q (w 0x240c46843558012 0xb0c15f456f8b02 0x7741ba83b91a0a 0xe7c3cf86ab0e1a) (w 0x15a40e88b06857f 0x234415f89d28e9b 0x24142bc85810afe 0xe043b083b8857f)) (q (w 0x241c41f81c303a6 0x1d3445a8375057e 0xd5418e895505a6 0x2425d8a3f01fe) (w 0xd5653588410d42 0x288239cc7390f45 0x138c1794761869e 0x1d561e687549083))) (q (q (w 0x12ec27c8cc30fe9 0x28342da87389107 0x15e4385838113f6 0x12ec36886a31106) (w 0x1c2a2dac0ff0d42 0x13e239cc7070fca 0x1c6c50f47e5955a 0x1a9444286250d82)) (q (w 0x240e35b8331111a 0x134c2d885411995 0x28fe20c86a509ea 0x259432e86bf0bfd) (w 0x11dc0238891054a 0x69434586d30daa 0x7cc67386f1052a 0x1b2c1ba8a3f0d8e)))) (q (q (q (w 0x1a9443c82eb01d6 0x240e4818331111a 0x28fe11583f515f5 0x17f411283ed15f5) (w 0x19744484a6b8bfe 0x1b543238645008e 0x21e437886f30da6 0x1a9430f85cd14d6)) (q (w 0x2a3e25d82d3111a 0xabc3ca812f02d9 0x2a3c1a7835d05e6 0x1a9443c86a114d6) (w 0x12ec16985cd0c3e 0x120c2e1412f911a 0x4ba554c48b151f 0x1702097c3311206))) (q (q (w 0x162c50f888b00ee 0x1adc3f285790afe 0x240e11684bb05a6 0x240c25d83f31859) (w 0x1adc5238331025e 0x1a943128b2a825f 0x2ab6190887e9207 0x1a1435489450de1)) (q (w 0x2ab61988aac9657 0x15e4684412f825e 0x1b443848a970702 0x2fd6293802897df) (w 0x30161758c7f0d95 0x302e55a8c7f10e5 0x1cfc606c76105e5 0x1b0450f8c0b0fd6)))))))) (q (q (q (q (q (q (q (w 0x1a8435b84bb0c4a 0x21fc16988850d46 0xa6c3314c218642 0x83c10884910006) (w 0xbcc384879f066a 0x344c6b38b5f05ea 0x1b440ff87a90e7e 0x7fe446822d05a6)) (q (w 0x287c612c62b14dd 0x30840ff87eb1816 0x1adc25d832110fe 0x302e44286a30d42) (w 0x13da610c65b18a9 0x22340ff83f30fea 0xa43cf85791842 0xc8443f8bef0a4e))) (q (q (w 0x21e435086dd0976 0x225c6028c0b0d46 0xcc4097832f10f6 0x1c24248879e825f) (w 0xc9c43e41ff8da2 0x5ba097c12f0662 0x1e7c3278579146a 0x28d61f986d10e12)) (q (w 0x2b525f7cd41184d 0x7344834ad583a6 0x302e1b483b8980b 0x237a633c1d31a3d) (w 0xd9a46fc0ff0d42 0x70c1a783b90552 0x241c4978a6b0702 0x23dc4a682d311be)))) (q (q (q (w 0x29ae00280ff0976 0x2b7c3af824902a5 0x276c13287e50fea 0x3fc35084bb05a6) (w 0x321e3d889da98ef 0xa74129877b0575 0x326e3278670992b 0x32f607f8075190d)) (q (w 0x29ac29b8c77128e 0x29ae36080050b9a 0x8941068abb02d9 0x1e2c132830b15be) (w 0x1a8429b894d05a6 0x2aee2e6800501fe 0x1e3c0a980cb0ead 0xc2c56f820f0492))) (q (q (w 0x1e2c13283850712 0x1a8425d82d311be 0xabc61c40cb81fe 0xfb42e1816d0bfa) (w 0x54c3ab89ed09f6 0x173407f86f50976 0x251c23480750f1f 0x162c55d85410196)) (q (w 0x134c3608a6b0af2 0x187c002814909ea 0xe241e1868294d7 0x20fc3618aab008a) (w 0x220c4ed8c870fca 0xb4c07f86a10976 0xf0e3128d1a808b 0xe141c4827f161d))))) (q (q (q (q (w 0x1e3c5068adf00d6 0x24bc3c582650c3e 0x22f40f383c3122e 0x244402285790b16) (w 0x3fc3508a6b123a 0x11619080050bca 0x2534065c0cb18ed 0x11a42e04683800a)) (q (w 0x29ae29b8ca08f1f 0x1ec454e4abb8d06 0x2c3e4a380750f63 0x12ec55d80cb129e) (w 0x2aee002804501fe 0x215c36a83811815 0x1c437881c3141a 0x1ec4580834f0f16))) (q (q (w 0x29ac48b83f3125e 0x247c46c891d1222 0x1a8425d80051576 0x54a022c04501fe) (w 0x162c6434abb9802 0x18e61de86389803 0x2cc2022c3210089 0xee2605c04514d6)) (q (w 0xa942ff82a90566 0x339c36a8647008e 0x2b3c1ba86f103e6 0x187c2e6832711ba) (w 0x1542c6830c9873 0x5b4613822500b2 0x27cc4f684fb07da 0x22fc2bc875703ce)))) (q (q (q (w 0x17346008c8702a6 0x24ac49880750c3e 0x163661c83270976 0x24e44958b4f1261) (w 0x2cc42c68b4f864e 0x243a2c6c0451816 0x1142c68c0b864e 0x4bc197871b0642)) (q (w 0x11a462688c0808b 0x1e3c2c981d68b1b 0x241a2c6c8c10b1a 0x30e62c5878f838a) (w 0x2c3a2c6cb750b19 0x1406580ff0976 0x11a429b858c961f 0x2cac4a78c39161e))) (q (q (w 0x1435286830196 0x3fc38d80450d52 0x138c49740cb825e 0x4bc19780cb1222) (w 0x11435480050d0a 0x2dd438985c08197 0x30e445f81e70a6e 0x1bc41ba8acf1142)) (q (w 0x162c1c5883e88d3 0x2d3c193846889c7 0x1aa435286851662 0x32c38d8045025e) (w 0x11619780cb1816 0x2f3a065c5811809 0x24bc56f8227041e 0x1e2c132830b0612)))))) (q (q (q (q (q (w 0xc1416980050196 0x20ea234c0ff0d42 0x1d344a2458d8aee 0x1a8425d89591442) (w 0x114190846901fe 0xc844884469825e 0xcbc23489290b6a 0x2c32234c045025e)) (q (w 0xdbc56745b58da2 0x16d4378468386ea 0x241a341c6830e27 0x25042da81d10f72) (w 0x1c4c1ba836f1142 0x11a4022812f0d06 0x16d6190892a88d3 0x5b40d583ed1601))) (q (q (w 0x8b411389c3179e 0xc2c3cf820f044a 0x9943c5857915be 0x237c1c0892f18ee) (w 0x11418282d3000a 0x1a0e09780ff0d42 0x2302389c32112b1 0x1e7c5f585790f1e)) (q (w 0xc841d6894d128a 0x1c4c510883b8da2 0x11409780ff0d06 0x15e4660468388d2) (w 0x22fc450879f038a 0x23745f58a450052 0x149c19386d1126e 0x11a4022812f161a)))) (q (q (q (w 0xc9c2da46838d06 0xb4c3c5830a9603 0x2c34598c6a1161f 0x8b452288b901f2) (w 0x1aa465a897b12b2 0x4bc34186850d46 0x27a441d4683808a 0x1d645348a21069e)) (q (w 0x227c07c81c502a2 0x1a8c5f588bd148a 0x24a4605891d0da2 0xcbc02284690d06) (w 0x18c4e54045825e 0x3fc3508c8704ca 0x11a632286ec825f 0x2542341c0ff1661))) (q (q (w 0x2ffc56f483b8642 0x1d5c3ca87a302a6 0x2544169871f0fae 0x18dc19783211242) (w 0x12ec07f86a10c6a 0xc9c49d8331111e 0x1a841a54045808a 0x253429b89468697)) (q (w 0x2cc6198888c9397 0x88a5a7c1e71179 0xd745104bcf851a 0x149c0148d350cb6) (w 0x1ffc602c90517ff 0x302e0228009137e 0x5740b081b91611 0xee415389650b3a))))) (q (q (q (q (w 0x1b540798047107a 0x1bc432286470da6 0x7dc482837519ce 0x1e24131834a8373) (w 0x1cfc37885770d86 0x1fd43f783850712 0xb4c25d84f9107e 0xa9c1dc42638206)) (q (w 0x5740798047037e 0x1bc465286470daa 0x7dc13185790de6 0x23440dc88b5120a) (w 0xc7c4aa82d309c6 0x276a131c325127a 0x27cc4f683090df2 0x98c1a782f30f2a))) (q (q (w 0x23440dc88b50206 0x26d460289d309c6 0xd5449289bf1816 0xc9449e82d30d42) (w 0x24449831f12aa 0xb4c27141b9808a 0x176c19c85de84c7 0xc7c13189548673)) (q (w 0x78e38d81e311a2 0x274a131c0451126 0x26fc1318385980a 0x186c5234263808a) (w 0x224a131c1b904c6 0x8842ef4389864a 0x164301457787c2 0x98c1c4893c9613)))) (q (q (q (w 0xc8c4924263808a 0xee2605c61b0713 0x2da41dc4c7786ba 0x330638c826296d3) (w 0x149c0148c211a69 0x21e44468cc1112e 0x1b4c3784c218dba 0x332630c89169987)) (q (w 0x247a665c619113d 0x33be1968cdb8c32 0x33d630c8a211251 0x236267ec6191251) (w 0x196c69a4d038c32 0x340c683cbf506ba 0xcb467accf519fa 0x6e46108cc119de))) (q (q (w 0x186448741b984c6 0x3086196887884c7 0x2482660ccf519b5 0x244478619065a) (w 0x6e60dc8045138a 0x224c19281e31279 0x2bec1f081fa83c7 0x4040ad815d025a)) (q (w 0xb4c48281e10ede 0xc7c4aa8325127a 0x26d40fb8b7283f7 0x224c3f285790b02) (w 0x334246843a911f 0x4b402082cf0cc6 0xaa40ad815902ba 0x40438685d50ba6))))))) (q (q (q (q (q (q (w 0x7843b781fb0772 0x292c322888f11a2 0x78c4e9852717ea 0x24f44aa82d3045a) (w 0x179425d8325063e 0x24944c589051126 0x291a066c9c506aa 0x1140dc80cd0c1e)) (q (w 0x4b63058008819b 0xbca066c1b9019a 0x255411682d303fa 0x1a840818893063e) (w 0x22d41a781b9148e 0x3341b7893d06ea 0x1ffc4da40cd808a 0x6e409680cc82b7))) (q (q (w 0xc7c6168954819b 0x274a096c4bb07e6 0x18341aa41e39442 0x3340dc812d124a) (w 0x4b60228893138a 0x224c09683251279 0x1844004412d808a 0x3360dc80cd025a)) (q (w 0x7744da80cb11a1 0xaa447e40cb83e6 0xbac199890506ce 0x4b63108149048e) (w 0x22d461c871b1445 0x7ee07f81b98196 0xc443a1c7430c05 0x4b40fd83b9072a)))) (q (q (q (w 0x1acc4c586210b9a 0x52412382eb0666 0x1bd402289bf019a 0x1fac3af8c66825b) (w 0x288c0f28ab510da 0x32c45a8c3911a2 0xe12065c0ff0976 0x4b602289bf025a)) (q (w 0x7ee4e2857f034d 0x20fc0e1838116d1 0x255416981fb120e 0xc4607f8905063a) (w 0x22d21cac0cd008a 0x69e0d382bf0e9a 0x4b449283950709 0x26d2096c045137e))) (q (q (w 0x1d140f982bf8e36 0x26f443643958292 0x29a41fc14900de 0x1b5432281a506d2) (w 0x24141dc8a6319ce 0xe540a4874501d6 0x292e0098c26911f 0x1b542d7818b0802)) (q (w 0x298c1268bdb0d0a 0x223c079871b136a 0x134c075874511d2 0x1bd4123814909ea) (w 0x173469689050632 0x1004095488f8c42 0xd9c41e82a50552 0x24144748ce70c8a))))) (q (q (q (q (w 0xb1c1b344018c42 0x241c0e7886d06cf 0x20f255ac8b5120a 0x170c5b9c6d30946) (w 0x2ad42bc8a5b0506 0xee438d89b50802 0x18842e68577111e 0x18c3f08b268803)) (q (w 0x33ec33b82db00d2 0x23442c584e31802 0x6e4200838101e6 0x17342bb8d2d111e) (w 0x25cc06684bb0c42 0xc644aa898b120a 0x4b449e89bf008a 0x1144df8385008a))) (q (q (w 0x114096893d0712 0x1fd441f8d72825b 0x134c09784fb0af2 0x25cc4e284bb09ea) (w 0x180c1f6871b136a 0xa6c49e86210b9a 0xccc11f86b3159e 0xd741a789bf1316)) (q (w 0x5241b78375048e 0xdbc49e80cb120a 0x4be0668045025a 0x25cc18e892f12a9) (w 0x4bc49281b9938a 0xdbc49e8d0713a6 0x2414066812d069e 0xee2096c045137e)))) (q (q (q (w 0x191c36a838d12d2 0x321c03786f30de2 0x32c49e80ff120a 0x524123893d0666) (w 0x2dca097c045019a 0x1bcc37885c30c8a 0x4bc2bc856f136a 0x52412380cb0666)) (q (w 0x4be0668045127a 0x78a1c2c22d0d05 0x343a097c045025e 0x1f943f8867f102a) (w 0x78e11684bb13b6 0x134c075824d0e89 0x19cc694830a849b 0x1be418644018cee))) (q (q (w 0x93432884010f16 0x78c2bc857f136a 0x3340a484f5045a 0x1143078973138a) (w 0x78c18c895483c7 0x23420f1c12f008a 0x9344da8581057a 0x15e448284f50e8a)) (q (w 0x78c51489d2849b 0x1bc2097c045025e 0x1f943f785e7176e 0x1a8425d82d313b6) (w 0x1144e28355154e 0x78c0fd8aa683c7 0x24f20f1c045019a 0x24940f181fb8646)))))) (q (q (q (q (q (w 0x220a0f1c045025e 0x12ec35080ff034e 0x25540fd81a7938a 0x78c4e986d1063a) (w 0x114066812f124a 0x4be09680451316 0x78e35084bb0e99 0x9942c6822f0ff9)) (q (w 0x183c32886a10976 0x24f4482835d0536 0xdbc1ba8acf116a 0x3344e28973069e) (w 0x7ee022812d025e 0x35942bc878f11a1 0x26d40fd89d315ee 0x27141c2895503c6))) (q (q (w 0x334567812d12e6 0xdbc49e8375116a 0x6e2096c045025e 0xdbc49e80cd069e) (w 0x4b449281b9808a 0x1e7a096c045025e 0x78e355812f97ea 0x201a0fdc6190011)) (q (w 0xaf600d8011002e 0x2da21c2c1c317a1 0x1b1c4a08bf503e6 0x138e0a480ff159e) (w 0x15de56f872913d1 0x1ddc2bb8a211281 0x9423283d50f7e 0x138c6438c4309be)))) (q (q (q (w 0x1fd43f7873f1472 0x1a6425d89db0e46 0x96004860b1982 0xf5618e8a2112b1) (w 0x243058cc1004a 0xc8c5148928804b 0x28844864025804a 0x7ec38c802509c7)) (q (w 0x160e0a48582804b 0x24ea2f3c76d0aed 0x2bdc199434b8696 0x7ec0a489290d07) (w 0x4b438c80250af2 0x2c1a37cc045019a 0x19c07f85b30b6e 0x15e434c84bb0b02))) (q (q (w 0x9400486dd0c16 0x16ce066812d0e32 0x24bc56f8b051419 0x1434c82650f16) (w 0x2732394c2d3060a 0x19a0f1c9bb03c6 0x1d5432a40678e52 0x2b7c506820d0356)) (q (w 0x288434c89411386 0x78c132878b00ce 0x3342bc86990dba 0x160c3058305000a) (w 0x15e400484f50b66 0x3340968719004a 0x1c641ea86f9008a 0x1c6427186f9025a))))) (q (q (q (q (w 0x34fc66d4067825a 0x24a4368860b17ea 0x78e2bc80090646 0x19c0f1832311b1) (w 0x4b40fd80250e32 0x1e5c1774025819a 0x1d743f4828080cf 0x1e543ce89ed0e3e)) (q (w 0x1a6425d82d313d2 0x341c305893883c7 0xc1400281e31282 0xdbc1ba8acf0012) (w 0x182c6604265869e 0x256468389d88503 0x241328281063a 0x33409680250e32))) (q (q (w 0xa0618e88e084cb 0x239446c88dd03c6 0xdd41b78acf04ca 0x3340fd8025069e) (w 0xa6c2c64025825a 0x15fc2e089b4825b 0x134c20c85430af2 0x32c643814909ea)) (q (w 0x24f407f802500ea 0xc42065c0cd008a 0x249406680450372 0x32e022893d0196) (w 0x32c0dcc6170011 0x259441e40cb804a 0xe5438d89b5035e 0x150c643874511d2)))) (q (q (q (w 0x52427a84d30832 0x17020fdc07506de 0x162c2bf89b51446 0x10642a181fb0af2) (w 0x32c0a484f509a6 0xe240668025008a 0x940dc80450196 0x30143d889be8197)) (q (w 0x24f407f84bb00ea 0x69e0d3895483f7 0x69a132c60d137d 0x24f40fd8925063a) (w 0x93439d41a78da2 0x12ec60289bf0f62 0x69c03a82470292 0x2494605835483f7))) (q (q (w 0x69c18c895503f6 0x33402289c513a6 0x78a022c0cb004a 0x32e07f8305000a) (w 0x9601281b90089 0x20f2022c3db1549 0x67c0d28177014a 0x69e0058222819b)) (q (w 0x6e66c482890bb9 0xf0a0f1c3a309ad 0x1fbc36641fb8d4a 0x1b543c8424d8f02) (w 0x1bb43458d888623 0xe263518a6a86ab 0x8a437883110de5 0xc4611f8a268453))))))))) (q (q (q (q (q (q (q (q (w 0x3c10287ad0671 0xe8e1f58338872b 0x41457743c38016 0x118401641058c8e) (w 0xf5614685e0805b 0xce20b8c55302e1 0x196c47e44d7879a 0x154e50d804689c7)) (q (w 0xbc22c1c6531b21 0x2ef456945b3841e 0xc4232ac5c112ca 0x155c0c543118d66) (w 0x3a42ac84d08317 0x155e03c897481d3 0x2fc05e82b51761 0x156601c8b6e817b))) (q (q (w 0x2bc21a0c51f0681 0x145c6c646cd8b42 0x1ca634d88c28df3 0x2fc21bcc3c106f1) (w 0xef4393474d8982 0x1c9e28d8d74877b 0x2fe23aac69b195d 0x130c0b4476d877e)) (q (w 0xd3613b834c82d3 0x1f123bbc6a115a1 0x1a7c3a3478f877e 0x1e461df8b628e8f) (w 0x2f22c1c6330b05 0x3dc2b240bd855a 0x1e00385748c67 0x2ca2056c1c70159)))) (q (q (q (w 0xc8c67e41c786f2 0x71e34e81c686f3 0x33b22bac07502a5 0x222a3d6c49d00da) (w 0xcc444247b18662 0x1ff6253885e8f8b 0x20fe342868f062d 0x423b4c5930ed1)) (q (w 0x17ba441c4a90946 0x1eb421145ef982e 0xbd23d6c61b083e 0x1644226488f8422) (w 0x23962cd8c4a9187 0x2bea32ac6551369 0x31123b2c7650cfe 0x23f62e6861f0cb2))) (q (q (w 0x24be43d80f9113d 0x24ee5e3865d0bed 0x20f24ecc4a70b85 0x3e44584a27894e) (w 0x186448e4aa5911a 0x2ad630b8cc8954f 0x1702568c6191221 0x2a640234ad38b26)) (q (w 0x1a2c378435f86be 0x2bc630589849533 0x264a4f0c9e102a1 0x20f2582c99b03f6) (w 0x43c6014b27898e 0x2d8e19089489653 0x13ca5b7c39903fd 0xfa45408b738076))))) (q (q (q (q (w 0xd9e1b383b89763 0xbd2096c12d06b9 0x11a5dbcc9505aa 0x84414e4bbd847e) (w 0x1cfc3c28bb6853b 0x26408e81a4976f 0x17343108a8a97a3 0x6fc24280d697b7)) (q (w 0xf8c2f040bb8176 0x120c3034bf18c8a 0x30063228a0e97f3 0x302e2e6821b1501) (w 0x48a16ac2d505e5 0x13cc34684c9148a 0x305e1ee852b191a 0x32e258cc10f1631))) (q (q (w 0x289c06c4c2d8d4a 0x3cc36982970c96 0x24141b386f30de2 0xadc1d381bc944f) (w 0x4ca1d3c487090a 0x2c26b4c398a5a 0x1234209861b0846 0x187c0b685ff07da)) (q (w 0x135e20c86a50b9a 0x310e35286251521 0x25942e38bc11121 0x16c443a807715a6) (w 0x1244245860680ef 0x1a1434586d30b5e 0x2cd624c8b34988b 0x117400b801b0789)))) (q (q (q (w 0x278a625c3e907c6 0x1daa633c06507ea 0xe341b3476b8e56 0xdd40d282950e1e) (w 0x7cc67386f105ee 0x83c0014c8786ea 0x3cc1b3870e8007 0x233423181a5052a)) (q (w 0xa56457837511ee 0x2ffa231c61b1245 0xa387c8b9113a 0xe182800505a6) (w 0x23364578c8f1151 0x16b264ac17b0035 0x13e22d6c45108aa 0x125402f4caf8986))) (q (q (w 0x2192660c40f0c0e 0x2cc06848658582 0x2d605a80ce9993 0x33b62368487002d) (w 0x11741e483c509d5 0x11a677c0110036 0x191c34786d50622 0x3b2188c6f30de2)) (q (w 0x1abc5b74cf58d12 0x25d403f8bc296df 0x7fc3448a7d022e 0x1fe28c83dd0fc6) (w 0x25d432284c7002d 0x1fc6ad8a0f09d6 0x1fe5fa83dd0a32 0x25025e1c331112d)))))) (q (q (q (q (q (w 0x241403f4cfb8e36 0x341e26384ea80ff 0x7fa65fc2d3197d 0x1c8c03f4d1397ea) (w 0x346e39187fe80ff 0xf346838cf509d5 0x16c43f887cf083e 0x23442c084fd083f)) (q (w 0x26fc1f9849f09ea 0x3006600876e99eb 0x1c343278c7b02dd 0x2554169822d1802) (w 0xfcc5fa8cf5063e 0x289430d8905137e 0x301468d807f1316 0x1c3203fc7231a36))) (q (q (w 0x1f8c21c8c890916 0x3b43438045107a 0x2fd41ee862f1a0e 0x31ee48285b109ea) (w 0x322402287e31079 0x341c3cf870d0d0e 0xe7c1ee862f1802 0x107a63dc4f518f6)) (q (w 0x13d446889e717ea 0xfcc306849f120a 0x1bf45a2441f937e 0xe7c0a887571802) (w 0x262c30683f3083e 0x74407b89bf18f6 0x24145ff8c7f116a 0x8b44784c7b9126)))) (q (q (q (w 0x3b435789551913 0x2fd41ee87571a0e 0x13d4468858119fe 0x31fc45a89050b62) (w 0x1fc63d89251126 0x2bcc0a840ed9a36 0x262a67ac2d3045a 0x26fc68d841f01da)) (q (w 0x33d44aa8af71802 0x22d40e880f7137e 0x31ec492889318fe 0x346c6028d1b00fe) (w 0x1e5c394407f8e46 0x327467b40ed82a2 0x107e1698613045a 0x1f22600cc2111b1))) (q (q (w 0x82410388e1028a 0x27b469982f2828b 0x5443ac875714d2 0x1f2616981d101ee) (w 0x13e4503867505e5 0x1d643ab8a6913da 0x3dc63dccff1843 0x30840a84d1f9126)) (q (w 0x33da694c0f71843 0x34a4449455f8abe 0x22d446881c90b02 0x2884196834f18fe) (w 0x28346be87a68393 0x1d6454a8c689a5b 0x54431783dd0f3e 0xc744aa87c90af2))))) (q (q (q (q (w 0x74407b839f069e 0x288463f88b5146e 0x13d40e4832d0a8a 0x25520e4c07f0b62) (w 0x1e7e50e831f0e76 0x2494012834f1a3e 0x2a5607b8cf4943b 0x30144df8a1d1441)) (q (w 0x22d403f88d10b02 0x308250ec1c918fe 0x22d444980f703a2 0x1fc012879f069e) (w 0x26fc0e4892518fe 0x7840ae86bc8f3f 0x16dc4aa8a951126 0xd743cf85790ade))) (q (q (w 0x31fc45a890500fe 0x26fc50e81c9124a 0x3dc0e88cf480ff 0x301403f8a208393) (w 0x2b1c506407f8e46 0x1fc68d41e18716 0x19dc33a87e480ff 0x8b4644882d0d72)) (q (w 0x27b467c456f8c16 0x1ae441b882d0f52 0x100468886b88f3f 0x21b4038898a943b) (w 0x1c8c514893c952b 0x1a5203fcd1b00fe 0x82c22e8ac7898e 0x18ac47c4c058412)))) (q (q (q (w 0x227c3e4887a91f3 0x22c43e4888c99eb 0x22a43e4888499f3 0x1f2667a8cf90e76) (w 0x21fc45181cd1a51 0xc8419787c91182 0x2ffc510834f11f2 0x7fc2bc85ad180a)) (q (w 0x1b442d884f51916 0x16b6351833118fe 0x22740a28d2d10f1 0xe045fa84f51176) (w 0x5161988c7f0b5a 0x28d42d6c32f121d 0x3214190867d1256 0x23e449888550c1a))) (q (q (w 0x35ec3278bff1272 0x1a8c46e86d10f72 0xe7422347b9828a 0x1b440a288dd0f72) (w 0x48c278414580fe 0x6c00880170792 0x111e3228c4b08ba 0x7fc1988c7f141e)) (q (w 0xe7c64585a30d46 0x34b20a2c07f028a 0x227c52387b98716 0x25123e4c929117a) (w 0x55a45dc34f1a52 0x2c74212406780ce 0xc2c33e85ee91f3 0x2f0c03f45ef95f6))))))) (q (q (q (q (q (q (w 0x2ddc548492b828a 0x29141f98685131e 0x72411688b90bde 0x726169807f0c1e) (w 0x27cc4a1c9430c05 0x15d447c875707da 0x1d416980f703a2 0x1914369893a91f3)) (q (w 0x22e46738229148a 0x127c2e6861f11f2 0x32d4621898f0c36 0x243403f81c91386) (w 0x24a44958713028a 0x72638d814500fe 0x33ec0e4832f00fd 0x1a0444c4145828a))) (q (q (w 0x1cec30a85ef0af2 0x17ba0e4c3f3045a 0x1fa3b2c7650d02 0x22e203fc145064e) (w 0x51607580f7190e 0x163244cc01b0245 0x20dc3af873f163e 0x2266008889891f3)) (q (w 0x13c2495c68d09d5 0x342a31dc5e10c76 0x20dc3d48a0d070a 0x3dc424438599ee) (w 0x291437888b9069e 0x25161ce8cd29277 0x78251ac1cf17ad 0xfcc64241e18b16)))) (q (q (q (w 0x2dde1698848963b 0x222c4a68c4381ee 0x1eb2642c32d063a 0x2d7c07586530362) (w 0x8b45e2872902de 0x20dc39f87a905a6 0x20d43e8882d14ea 0x6c61f9869b0d72)) (q (w 0x193c4eb867d12c1 0x253457b8aeb0af2 0x26bc4d889670362 0x28841a788f717fe) (w 0x1ae44168a7513da 0x2c7c44541b18d36 0x341c0758a2f0b1a 0x6c44c183dd1a8e))) (q (q (w 0x1ae441b875f0e7e 0x22bc4d88967004a 0xa6c1a7869b18fe 0x151c47b8a2106ba) (w 0x283c3228ce5098e 0x24744dc86dd0a9a 0x1c342bc856e8363 0x8b45538a1d0c9e)) (q (w 0x24740ff86ab135e 0x2a9c0d88b6f129a 0x6c64dc88f717ea 0x26bc1a7860b1909) (w 0x1b742a68bff1442 0x26e463f88af11ee 0x1fc4da87190362 0x151e2978bf28363))))) (q (q (q (q (w 0x32942c883cf19dd 0x153650786450a5e 0x1a0a2b7c22d0ec9 0x28a42a684470b22) (w 0x1d922c6ca0f18fe 0x6c2329c22d07e6 0x1c6444b458d8b1a 0x1e603c80b48d07)) (q (w 0x42c1b480b588b6 0x15641b1835d0966 0x33cc6468ca709da 0x131c68386f1148a) (w 0x1c644868bc70da6 0x14bc0fb85c71782 0x1a6c47c8cf68f5b 0x18ea47cc29b01ee))) (q (q (w 0xdcc1b7868b0d1a 0x25024ebc6f30dda 0xd3c1ae88b911f2 0x27343788a4514b6) (w 0x2f3a47cc90d12f6 0x2fc401d86f30602 0x312c5e384f10c8a 0x23e4345868d0da6)) (q (w 0x1c644948cfd112e 0xc060d8858d0f5a 0x25122c6c52f1485 0x107c470465f8cbe) (w 0xd7446c88dd11f6 0x28845148b6f0cbe 0xc040d8859b1002 0x6f40728188928b)))) (q (q (q (w 0xc14199497b837e 0x9042078606945f 0x35cc41b440f8cba 0x22e44a080f719ee) (w 0x54a521c37506de 0x1d7c5178959028a 0x24344a08cf7106e 0x1a34646898f00ea)) (q (w 0x516494889711f2 0x270c1f9856f0429 0x484088880d081e 0x191c02381450c0a) (w 0x263c03a8a430de6 0x1a2c34686d5191a 0x33f444b88f90d0a 0x163438c8929121a))) (q (q (w 0x6c436e8301128a 0x193c5a2882c828b 0x185c1f9870d0d72 0x22141ce869b111a) (w 0x1b7462a85bf0d92 0x30f421142158dea 0x17641f98449044a 0x22c418583cd0ba6)) (q (w 0x13c4466889d0e1e 0x3ac07b87a90fa2 0x33dc4248837106a 0x2d9c2f5430185a6) (w 0x20b435c86730cea 0x2154386864f168a 0x23745ff80291272 0x31fc29386f50602)))))) (q (q (q (q (q (w 0x29d46bb43019452 0x1c3441688490c9e 0xa467b80f7129e 0x9844a388a317fe) (w 0x149c37a83010502 0x98657b8a2918fe 0x2ffa180c61715e1 0x98418086ab180a)) (q (w 0x131c2c88c8d042a 0xd8c2a68645088e 0x288463f8a29069e 0x22e210ac6d1141e) (w 0xd3c1ba884901ee 0x11ae38c846a84c3 0x2f1a2dfc7191219 0x98436986f30c8a))) (q (q (w 0x250423582d31276 0x1fc10a87ad0d06 0x1c640d881450646 0x270c6058c168d93) (w 0x182430b860b131e 0xc8c36487190e1f 0x6c403f82150f5a 0x182c6214215828a)) (q (w 0x23ec46e8281113a 0xd3c400835d18aa 0x166c63f8a290cbe 0xa062c686dd1442) (w 0x2da407b81f31171 0x28342248381070a 0x24ec13087a90daa 0x33dc23582d3106e)))) (q (q (q (w 0x1a0c2df89410d36 0xc8c10a858d0502 0x98638c81b1028a 0x98438c83790e1d) (w 0x6c410a858d0502 0xe0437e4145828a 0x8564168a65168a 0x1d3a130c52b192d)) (q (w 0x19d43958961102a 0x54c179806b0ce6 0x2d1411987570f2a 0x193c1f982d30eca) (w 0x1c340b3898b12aa 0x16442258c8d15ee 0x283c4b98447098e 0x26fc2938029069e))) (q (q (w 0x153444980f717fe 0x2884482835d0cbe 0x31fc45a8a29127a 0xde62638c8c8503) (w 0xa04306898b088e 0x26fc32f884d0a9a 0xd7463f8a290e4a 0x241403f86dd17fe)) (q (w 0x288450786f5028a 0x37c09142818362 0x112e58e898a870b 0x2c9a235c6531315) (w 0x16f2293cc8d04c2 0xf122a6c52b0952 0x156408582c700f2 0x29142768ca706ba))))) (q (q (q (q (w 0x131c68386f119e6 0x2f04259883d0da6 0x14bc0fb858d0b8e 0x6c45178079920a) (w 0x365c2ef4559828a 0xf342e4866f0efe 0x27c4225897d168a 0x194449280750af2)) (q (w 0x25f2225c98b07e6 0x262c51185c30932 0x25f459a89e28d93 0x18c422586c917c2) (w 0x1d403f85e507e6 0xa044e980791126 0x514492898b0362 0x1b545de8c448897))) (q (q (w 0x1b2637986f10c8e 0xd3c1ba8d1f1169 0x15e43b488d10d92 0x361a364c90509ea) (w 0x11c41e823f0cba 0x1bc432386d50da6 0x1d5c1a789ed0de6 0x224c4828cff1a3e)) (q (w 0x20f211fcbe10b9a 0x4743698975081e 0x29146438229021e 0x1bf635985cd120a) (w 0x12cc16782a917f1 0xd9c1dc86470626 0x1acc2e686f30622 0xc3c34a4311872e)))) (q (q (q (w 0x6fc6a780e51956 0xd741b180bd037a 0x23442e183970622 0x1bf445a823f1446) (w 0x26fc2e686b30d92 0x24f42ac89550896 0x1e4482807f09ea 0x2f60a281b10502)) (q (w 0x26fc235844b12a9 0x191c41e8047081e 0x1b54369812112ea 0x4443798a990d0a) (w 0x2f41b78a5b0c0a 0x2f60a28925120a 0x2f432283e313ad 0xeb43308b80817b))) (q (q (w 0xb3451384a706ba 0x25f4030807110da 0x23443b485c30932 0x26240f082251446) (w 0x24142f2865107e6 0x36b2090c2d313a6 0xdd45228229054a 0x78445a83ed03e6)) (q (w 0x8fe2e689050f72 0x2e44ba807b019d 0x1b4c263855d02fa 0xada0bec83d0966) (w 0x5f60be80bf090e 0xdd41da823b0156 0x3cc2e18b6906ba 0x8fc51188d10ed2)))))))) (q (q (q (q (q (q (w 0x17343118c0b0ea6 0x274c4828121137e 0x24f403c88931316 0x9642ed41218646) (w 0xf8c3768bbb0d16 0xc744aa81210c8a 0xa040d8807f017a 0xf7c09140bd828a)) (q (w 0x20f4242848b0b1a 0x291452d86450a4e 0x341c34684c90dda 0x14ac6478c8d07ba) (w 0x2f60a281b1017a 0x2ac3b4817d0b85 0x19141f185da8243 0xdd41da823b0242))) (q (q (w 0x23440798b6906ba 0x4144aa823f1446 0x1734605831d127a 0x224c49289bf0646) (w 0x262c03c861b0c1a 0x48a03cc609120a 0x296c5d8883d0b1a 0x1a4426484c7148a)) (q (w 0x323c64682830d1a 0x2f430480790a56 0x6c40a2828113a6 0x2af42ba407980fe) (w 0x8b426b89ae817b 0x27cc3e7830b044a 0x247427a87570eb6 0x27f2090c93705a6)))) (q (q (q (w 0x162c0f0873b07da 0xa9434684f1052a 0x339c52282291372 0x70c4578c7f06ea) (w 0x15d40aa80eb01ee 0x247403a88f70242 0xc844a64121926e 0x260c3d88121028b)) (q (w 0x1e4193807f00f2 0x27ba03fc079065e 0x48637884ed069e 0xbfc0bec32f0445) (w 0x176c53e803b0c8e 0x2a44343868918d2 0x1fc29883dd0c56 0x1a1465c407f80f2))) (q (q (w 0x8fe2968a0a8363 0x2442140c33100f1 0x2ba14ac90f0f92 0x1944116838b0802) (w 0x21fc4468077112e 0xd3c2968a6f0642 0x1de65c86850de2 0xc3e65a873b131d)) (q (w 0x10043d18a690241 0xb4c11686510616 0x22c43dc88ce8243 0x1a24342830f0242) (w 0x23040e288ba8243 0xc8403b81211656 0x17042bc8a4514de 0x32e434286f1076e))))) (q (q (q (q (w 0x1cec49c40778a5a 0xa5403b85b51262 0x259400d85790b26 0xedc32281230b82) (w 0x1bc43768a451762 0x32e453786850d0e 0x8fc07581330d6e 0x341a03bc52d0642)) (q (w 0x24aa090c6d3176a 0xa5637986f10ba6 0x171c4b28bc11131 0x48414a8375076e) (w 0x1de11f852d00ee 0x486625844712dd 0x5c187c45d0791 0x2ca44e7868d08d2))) (q (q (w 0x486625812109d6 0x1e403f828100ed 0x1bc414a81b080ef 0xcbc03b41b18a5a) (w 0x1fc11f81b105fa 0x183c4c2407780f2 0x183448f423f8c36 0xcbc140c23f122e)) (q (w 0x1dc3048c2d0623 0x29aa03bc07900fe 0x1fc03b8c8d0d12 0xcac537407780f2) (w 0x1fe2cd880080f3 0x2a72189cd190e15 0x2ffc4ca432b8d02 0x9448c88ef0392)))) (q (q (q (w 0x103e30a86528393 0x264c3918b631335 0x2654329802500ee 0x186c4cf80790c3e) (w 0x2464391899b0e36 0x1dc4bf899309ea 0x1c6c4cf4447804a 0x18b427a80790897)) (q (w 0x1dc4c987231336 0x1cea03cc447004a 0x18741168a1d1a6e 0x23bc5ff44479232) (w 0x1bb4322899888d7 0x135e5b78af70b22 0x11ac4ca84471292 0x1c644cf86d117ea))) (q (q (w 0x266c03c897f11de 0x2d8a223c077004a 0x1dc223897f0392 0x103c4bf41c9804a) (w 0x1dc293c0251232 0xce422883ea8ab3 0x309c157800b0cca 0x187c352816d0bfa)) (q (w 0x15c0df455d8b9a 0x26646c5859300b6 0x162c2ce8a8e8b17 0x1e40828d890c8a) (w 0x111c09985cd0c3e 0x3ca2c5c02500ee 0x23240f3858b020a 0x24cc2ae83ed03c2)))))) (q (q (q (q (q (w 0x265430f85cd064e 0x111c47783050ab2 0x940e4899f00f2 0x1dc0128b6300ee) (w 0x15e427e4079888e 0x726416821513da 0x7240f0c31d1291 0xfcc191893319ee)) (q (w 0x185c4cf846b132a 0x1e4012897f0e32 0xcbc4cd421580ee 0x9403c8215088f) (w 0x1c8c4c9407980ee 0x1e9433e8d26842b 0xb4c116830b0fca 0xc8432785791292))) (q (q (w 0xc9c5858c8b1266 0x183c4cf86a317ea 0x266c48c88ef0e36 0x267a2acc02500ee) (w 0x15644ca871b17fe 0x944c988ef042a 0x3514424421580ee 0x111a2acc34f06ea)) (q (w 0x1dc01289930e46 0x28a44994215842a 0x267c2358995083e 0x1dc01289190e32) (w 0x1e8c53488408abb 0xb4c20080f70616 0x29144998b891156 0x8b43078887133e)))) (q (q (q (w 0xcc45378685064e 0x18ac5358537132a 0x1e42ae899b160a 0x9410a89190b62) (w 0x1b4426b407980ee 0xc844cd8719133e 0x9403c894909af 0x288203cc21500ee)) (q (w 0x265430582d30ab2 0x221c191893308d6 0x1e438c899f065a 0x1e40f0802500ee) (w 0x1e42238077004a 0x34da03bc02500ee 0x7440a840798702 0xefc1e084f683c3))) (q (q (w 0x97e1b7825e842b 0xefe1ee853309d5 0xf061ee892b0de1 0x1944223c22d1439) (w 0x6540c982ee88d7 0x23c31784428327 0x250a047c3dd0a66 0xfcc0e4419587da)) (q (w 0x3ec07787348393 0x15663e3877c89ef 0xf222aec62f1515 0x18444c7458b8022) (w 0xfcc57045b59386 0xf561ea863a8c0b 0x88a31dc1171061 0xf345dd4661806e))))) (q (q (w 0x1bf62638ae28d93 0x342a09dc13b062d 0x7140aa470f81ee 0x1cee1608da28e4b) (w 0x104a171c38f05c5 0xe3e2fe85ff00ba 0x31aa09dc2430275 0xaa412e4243879a)) (w 0x17ec24686628e9f 0x1a3441f8515055e 0x17ee357870b0e1a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51509734915701146394773334972493348868),(2,1491011),(3,11438305440069153259539),(4,66527433515093),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,609136625549358436973267959942),(18,16979255381),(19,51177630760659505729110241412768743430),(20,140200551743650),(22,68010120926460533521105029),(25,972894627433619589),(34,1139538264241840329),(35,102266259734690),(39,4990022473165680938140083596443780),(51,18135842811238431282331656),(59,2072663),(60,140195182403647),(63,1148557008704381135),(68,7969930301278451712136),(70,9150490359409638965264),(71,959381083329470617),(74,900812294652559497),(75,123159329702032),(81,539803820480350808250998997125),(86,47522051017484428944849675546907615249),(87,4279923881266553200660),(88,140204511576247),(90,36391186522030295863961056291794813060),(93,512564606734553706001419346056),(94,287224153965996265096020697108),(96,131401304367238),(100,77078245480481431196590214),(101,36573216159650315363590169),(102,5030547669827696657812613565153400),(110,15975249690491451768851),(116,117661972979867),(118,36572219900358496392257556),(120,37480611392548597034950684),(121,105014904504479),(122,981897982155915292),(126,53199193144132843315757192),(128,77077212129509544016732310),(130,139103792021677),(131,981897982156111924),(137,9150292209824074612856),(140,117111478722713),(144,76472601843936063990956184),(147,954862087519273109),(149,1071984270166769830),(150,28136727820167883911414437484299584897203130499078),(151,1148557009710989474),(152,9335178488075764588690),(153,16711999704),(157,74357461157846294518292615),(158,1130525566757953671),(162,136904230830134),(173,139654621560952),(180,129660504112334830194294803),(181,689131016330182710),(182,136904701427878),(183,108202919607636518030991401),(184,10404391531424638009371),(189,1126021967331434643),(190,1121495274805829764),(194,28412044404934395033804826),(195,9076798002144061571207),(197,1004404982089474194),(200,138553498476640),(201,11363613213309903577117),(202,767597181855171776096435101746),(211,810742502202318983),(215,9335065929974206136480),(216,1139547610023633084),(217,1121518367436087431),(219,57430876234641815261855886),(220,8707908162161353302184),(227,462804790350056340991316879557594156417028),(228,113950666806587383521812535),(234,144295676237479092629783422816950273032236),(235,981897982156128310),(239,1013431976445862045),(240,1261061223924047892),(241,1148522919883980959),(245,42208100642526010571310295726876237979),(250,8560262144832692625606),(253,136904701649097),(254,169878237888550),(255,1148557009710866622),(256,1135026966690889852),(257,1148541614534877337),(265,1315075283132653572),(266,188022797295683),(273,810742502202318980),(276,139099899183261),(282,10846928735012546469897),(283,10847144917140509089798),(284,10847144912193109417990),(287,126457259827241),(289,120410818641989),(290,819750800968704134),(294,125732122554547016065908743),(299,100067437764742),(303,139100904914972),(304,1013431976244928713),(305,810740300024455220),(306,1117019159479001161),(307,1261054627659587589),(311,1040433780048076967),(315,851279847053607069),(317,1035947774888738918),(320,126457260343401),(321,139103791849673),(322,1148553160883462366),(323,5132006768031256964446632226848912),(330,1139538813326631100),(334,49187399129987718660791845226631184389),(335,1135034664614461636),(337,9150598490336890331256),(338,103365838430368),(341,105014636109975),(349,1783483730447704105),(350,981897982156275784),(351,136354475270264),(362,11363716799951167463444),(363,1148557005414645788),(366,9298172442926566572048),(369,1126003273486491802),(370,9224480046622218576019),(372,837769598330101906),(375,1387141674136010772),(379,138003005079700),(380,136905774579798),(384,126457259958377),(391,65894242622850078675615876),(392,136904634335337),(393,103372566542563545832939602),(394,139650191532086),(404,14430150857),(405,1540287703248609331),(412,76473118397796776538341508),(413,981897982156013608),(414,103915996954786),(415,103915527094429),(416,1040455223679312073),(420,100067639189659),(421,1032496398927377300605765304375),(422,77075699505508196780597405),(426,9335115478364522381480),(429,614086269754220194849996669080),(430,139100905914530),(431,1139510223205400738),(434,77078097798411661318832287),(435,9334908288591199469713),(436,102266460979345),(443,3481969),(444,123709756711113),(446,2695479),(447,1135011022027219100),(450,6641530511650326749316),(452,140204444491977),(454,105015642783906),(455,609138438975003871660595593416),(458,626467785914823261992053440675),(464,136903627808789),(465,5132024102214232180264296217116804),(467,284510456374389121731173684360022534103182),(477,9408960992110882447510),(478,2804229396311381688324),(479,117112082866329),(480,1139529467276370108),(481,5132024102214232180264296217116807),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(487,1148541615004549255),(489,76471568700150651062321302),(490,584376010710766555387598897320),(491,1459212463857246212),(495,7969952820925856006277),(501,954875284611965060),(510,12027736546106405347334),(512,4317033566388563140646),(519,463918595274367017),(521,963883583378350214),(522,1035941177416278150),(523,1035945575865442438),(526,65894390187793823386845316),(527,544992183452082217),(536,12581201908815595192340),(546,127558517030949),(547,4464607518978239553577),(548,102266461036706),(549,139652204601428),(550,1013429776953188487),(551,15053020595190753755202),(553,923326993851793540),(555,932334193106534532),(557,986377388634980484),(558,119860593524899),(560,1013429776952729733),(561,12101424440460393652249),(563,981897982156251301),(564,16980590797),(565,4686017987458655248425),(574,138548666638360),(576,9297969744653545283605),(602,93096623225785011711418388),(603,74960817064825511073480744),(615,1148541610709139598),(616,981902380739747986),(619,1139534415011438676),(620,16912769145),(621,1531274456545656852),(624,4990042282019735149658621567631494),(625,1148545463831945391),(635,15089733919008555704326),(646,999917878962077846),(649,1013428127551529110),(652,117111478493331),(654,977398225181523992),(659,76472380410924839513808951),(666,252559716987521837668862312452),(671,68009715161149554038136982),(675,123709354016921),(676,9371648620262064889941),(678,1013431976244912329),(679,12544308439912179998740),(680,9408965512753543741602),(681,5172564146903238229817440710402198),(683,74959046177398833338679416),(684,2679079),(686,1017930627264356516),(687,544992733677674549),(690,36574286156359038773960724),(695,3837386685926659776553),(698,1261048030589820948),(699,762659318920820336917485920260),(705,33551491928950896100589612),(707,6715425574331791884309),(709,65894242622850079749456006),(710,123709354008729),(726,136901277679656),(729,93091568025196665124528169),(730,9371981927318366920809),(735,17046986873),(741,59243416400319521383055493),(744,1148548761964232863),(755,960734560909759639418044620804),(759,31435871731111196889595942),(761,1148557008301646007),(762,1076488417469587590),(763,75264709141079201391853694),(764,1044959372122824868),(765,9408839394919399743638),(768,7564052382712339865754),(770,812120101642940573180854870041),(787,616563963369094323334083297414),(793,36574286156371133536116761),(796,262470492295739760873408970758),(797,574468561313719730156464185493),(798,12618969110135272095799),(799,1540300898059345990),(806,138554371571884),(809,3837386685926861103145),(810,631424381406074128967431421976),(811,32039854985043498058162180),(815,140202833731759),(816,810742502202318989),(817,131407076245678),(818,139654017433774),(833,139648178266136),(862,9408839372927153725590),(866,10957888426480662511636),(867,8264952076524132671509),(868,139104059949125),(869,810733705034899477),(870,1148538315932745878),(871,74357498236005667501957255),(877,1144052860663316666),(880,1013428677173125273),(887,11363757363134139375652),(891,8744680027829260558468),(892,123709488275589),(893,9408965504507206557855),(894,1148538315798208669),(902,140203706269886),(903,36574286156371133603225625),(905,139654687866934),(911,1860050424959746098),(914,1261024940040331272),(915,75264118773201901591314632),(916,11363739317949035880468),(917,1769950938648330244),(918,1787965337157812228),(919,8523368657784919367830),(920,15237379927543069704211),(921,1823994134176776196),(922,1842008532686258180),(923,9224412492627606724791),(924,9408979025753060130978),(925,10920940888539705581585),(926,9187550532977523703905),(927,3547445),(928,31435281412784490321313800),(929,76775866388575340004229286),(930,9150287705672744869909),(931,37783433354946641343717405),(932,9371648634557662142485),(933,15384953880132746117139),(934,188022595969055),(935,72241877799447149084442760),(936,1751958533056086060),(937,1139538264241578153),(938,1693419985244168233),(942,3514649),(943,3547417),(944,17114832957),(945,3318043),(946,3837386685926659776550),(947,3514655),(949,402911604467305548626650698080924291088388),(950,30830486416546749686530052),(951,9408956492908697215096),(952,1319612968828518444),(953,9298203960426504749220),(955,13909259409475521249300),(957,3252519),(961,3481897),(962,3547433),(963,71286747986512840012094177390226513940),(964,1783483730447679532),(965,770033767195376958761001492500),(966,1819512527466643500),(967,262474119257666047147497807878),(968,262474421489161483201370275844),(969,16913375373),(971,2531609),(972,3121461),(975,36574286156393677282852919),(976,2548009),(980,3547447),(981,1121518367436087446),(983,98967322140813),(984,136904230830104),(985,8560307180278673342613),(986,41377211416042006888446679762555158665),(987,1148555360644874399),(989,74962182511230070920511590),(990,3285317),(992,123709488226505),(993,154489235947575),(994,136902620020760),(999,3481929),(1000,3514697),(1002,80273342496875),(1003,15385134060406556999730),(1004,8707881124070914588813),(1005,15938536382617843548210),(1006,31435023117832310411698184),(1007,76170886942901916948562052),(1009,140201759989950),(1010,3468379744108645072934),(1011,74357461301979076927676551),(1012,3514709),(1014,35062649212482430412857364),(1017,136903559659574),(1022,8301976199304294498320),(1023,139654620708961),(1025,756685010740740136),(1026,9408956494009484279928),(1027,900800198816596040),(1028,954843394345042004),(1029,1134987379439861884),(1030,1143994578694602878),(1031,963850593599782998),(1032,138551887913032),(1034,3481959),(1037,138553498525792),(1038,819735405523927094),(1039,554659404659050867546205044872),(1040,8302007728900270194847),(1041,139654889193569),(1042,1035908187637710950),(1043,684627416702812184),(1044,1008886589873487968),(1045,810728206269186100),(1048,8560239617486827618436),(1049,123157382930484),(1052,657604719426961424),(1053,16710983734),(1054,1117012568181407864),(1057,1396185707164639263),(1058,1139506924200648861),(1060,4464580473187864035348),(1063,684626311486185496),(1069,15384967400829514850324),(1070,119998505593084561551015940),(1074,1008885487811043369),(1077,981897982155816976),(1083,9408979014756333183182),(1088,139102516584605),(1089,1013429776953188485),(1095,93091567993669817861308421),(1096,981897982155882520),(1101,1261048029516038151),(1107,12101532540045925842952),(1121,9408852910117603582087),(1122,711649014467035166),(1131,900803498021822473),(1133,36573843348953219870400537),(1135,262469585601321000657746305049),(1137,3394583752916427022356),(1138,9408852906269178667168),(1139,27808430103891370167140360),(1140,139102919237789),(1142,139101979844796),(1144,1860038328989442086),(1146,1013428676904353937),(1150,140204444541135),(1151,3579051193653321211912),(1152,1540287703248609299),(1153,136904701452441),(1155,3468379745756368805908),(1157,77077839584549018143350918),(1162,5172633493308243056721180897829014),(1169,99135754491495030840434713),(1174,74961702832839809687953528),(1175,6198808653876867432469),(1193,8302034751047320469649),(1198,9261373529272213880982),(1199,17613609726801645310645872814238875652),(1200,108202919607636519910301769),(1202,123709555335328),(1204,1116994974048518160),(1205,9076798003793396162695),(1206,170428463505427),(1208,36574286156368385428209672),(1210,1116972980930379896),(1212,1148557008100319422),(1213,549711270910478344857154977934),(1214,38387232159450403627933704),(1228,981901280825409620),(1235,1035941177416278159),(1241,130857387614409),(1246,614086269754220194847312248977),(1251,38085074311364760010285086),(1253,9187455929888497270838),(1260,1013431975841890449),(1261,188022797295701),(1262,6383316631413488566420),(1263,6287858970060702717544708092297246),(1264,3468379737510031597588),(1265,3468379737510031597576),(1266,113260906135695),(1267,1540284404713701407),(1268,11363577188362450542617),(1269,9408812373322977894598),(1270,3383639),(1273,3383607),(1274,2547993),(1275,154485544902706),(1276,2287643992258695602196),(1277,3136225745947647541273),(1279,140203706269907),(1280,65892360838755939798630540),(1281,2810137),(1282,28412966863747914834059281),(1283,188022797295667),(1284,138003206545556),(1286,170428463505461),(1287,17114833132),(1288,12544308438262644121620),(1289,9408884439714182586569),(1290,93091568025196665124397081),(1291,981885336094474395),(1292,1062948476562669620),(1293,77077212197062438848536726),(1294,4464607518978239553574),(1295,977347096280104984),(1296,17114833084),(1297,1116981226327769118),(1298,10268639272),(1300,17114833077),(1301,12654988898856275050516),(1302,140202833805471),(1303,1116991674909917239),(1304,77076917134721799896612936),(1305,1148555360443490463),(1306,1261048029784514577),(1307,11342381080),(1308,3416405),(1309,8560262144832222838920),(1310,1062973770363863209),(1311,26297162171439285639913479),(1312,74357498236005668642955430),(1314,16980590749),(1315,8053391384),(1316,972894631594926281),(1317,609136625549358428175966994579),(1318,136354475253880),(1319,972894631259349140),(1320,11363739315200122454036),(1321,9150233644879191466009),(1322,309520071806429697715292282900),(1323,9371635122109512581172),(1324,262470492037476332793191841836),(1325,16980590773),(1326,11364045576467592421401),(1327,118761685950612),(1328,1040445326731427912),(1329,139104999612573),(1331,136904768757975),(1332,3416373),(1333,136905708282057),(1334,25692699239112873404039188),(1335,140204444549336),(1336,9297843613625530097688),(1337,963858841211764822),(1338,3383655),(1339,1139534415481462938),(1340,287229897544285106193853259796),(1341,11363577184513824161817),(1342,972894631594893460),(1343,238047958810662),(1344,1044959372659425413),(1345,1044959372391325892),(1346,127558517137613),(1347,136903694934217),(1348,10957888430329154650148),(1349,1044959372659728548),(1350,11363716812595618291732),(1353,123709958062239),(1354,9150485859658302169097),(1355,1148557009711120606),(1356,16980402364),(1357,12581147876616525348872),(1358,1540287703248683081),(1359,11363716799950899028004),(1360,136904768676041),(1361,10367453008382134755353),(1362,8486204919017993052181),(1364,123708951290016),(1365,3514711),(1366,16710549528),(1367,138555176222774),(1368,1148541614534418589),(1369,9335160511064878760114),(1370,109962438058089),(1371,38386530966984125631946777),(1372,127549993164837),(1373,31433842382078812268691464),(1375,2695449),(1376,138548666441752),(1377,127558517104804),(1378,136904768676053),(1379,9224480046622621474994),(1380,1148555905367113890),(1381,972895731307806868),(1382,2941225),(1383,810733700538114069),(1384,819747499279196214),(1385,1013430327178428575),(1386,1261061224729354257),(1387,311998672742772290377899892766),(1388,139649251811368),(1389,7859209291242790887558),(1390,6936818032816711508108),(1391,11363577185613537116185),(1393,1148538315596882077),(1394,1044959372122628260),(1395,139654017376430),(1396,1391629878721413128),(1398,756683907134595081),(1399,1139538264241578148),(1401,154485075099686),(1402,2793753),(1403,140204712902839),(1404,169880385634374),(1405,3210102802481504731174),(1406,2433305),(1407,1261054628464951321),(1408,16710549556),(1409,3210102802481504755750),(1411,35062243352584859074895892),(1412,74357498236005667501695111),(1413,1148557009711120574),(1414,139654687866932),(1415,19275956089726526178711064333886103572),(1416,136903627808916),(1417,170427993727014),(1418,139651399295048),(1419,138552692973652),(1420,7859159740101816459411),(1421,7674638256168252850185),(1423,1261030437329993735),(1424,118761551200389),(1425,118761551708361),(1426,762635447248204008602091298866),(1428,118761551274131),(1430,9076811516241478590614),(1431,1108009767241474203),(1432,136904633532440),(1433,12544348966810663755796),(1435,140204712845471),(1436,1337586683192967176),(1437,257506036793998641153001553928),(1438,22064667280066536146149396),(1439,69823731201487537983512728),(1440,10920801280799883444249),(1441,12618144960200697258015),(1442,15237506058024617959494),(1443,12544348967910376710169),(1444,139650191564854),(1445,12101532526851584565256),(1446,138555109138552),(1447,1013402285939949598),(1448,6936754982421794029713),(1449,631419243840446821342454792354),(1450,74357239914028594649227462),(1451,9076811514592278274246),(1452,9150553435095270719608),(1453,1148555359034204343),(1454,4280068014048962846740),(1455,170427993604115),(1456,103915996954748),(1457,136903425425462),(1458,9408965512753745215647),(1461,257515709381291294091886362632),(1462,1121524412534292534),(1463,140204712779959),(1464,89464347903039054343864345),(1465,972894630655074437),(1466,1013428677173125280),(1467,4464580473187998277652),(1468,1013430327178879136),(1469,8597155632980245651604),(1470,139653412790374),(1471,9076870067985173766183),(1473,9076843046387409543207),(1474,3800421137435417001991),(1475,138552693170293),(1477,9076843046387410083975),(1478,139654620749944),(1479,4464634523531157512200),(1480,5030646720144626139966433471561894),(1481,12101951378660031799304),(1482,12101532526851450347528),(1483,1067476821242126496),(1484,41211057931422660685249863994376003623),(1485,9408852906269715513494),(1486,1017921279804940452),(1487,1143993478645424169),(1488,5030552625516973389041000359534712),(1489,71939277553794800009076881),(1490,108202698242201285109932073),(1491,1134986279256465449),(1492,954842291477291049),(1493,900799095143538729),(1494,139648178298904),(1495,123709554950239),(1497,12544348966810663952413),(1499,4828269244114511792894535569867665433109266438),(1500,138004548583588),(1501,139104060211364),(1502,8523233532201361793186),(1503,17047715961),(1504,1139529467276435661),(1505,139654687866904),(1506,1396146124410396679),(1507,1144034165945630846),(1508,62871559003799854209179781),(1509,53199119357155448965939336),(1510,1261048030589878297),(1511,851279296895164548),(1512,7859159740101682143365),(1513,9408852905719624155286),(1514,9150553421901131186296),(1515,1261048029985841169),(1516,76773726314028768258408464),(1517,127007888842916),(1518,12101960385859286540296),(1519,123709488275652),(1521,3088665),(1522,4464634540571238801416),(1523,16980336797),(1524,1148541613930782880),(1525,1148555360443572383),(1526,139100368961684),(1527,40878608940755437874414784485063458950),(1529,123709555343513),(1530,140204712648866),(1531,99135754491495030974652441),(1533,74357461157846294518423702),(1534,1261030437799796743),(1535,140204712976546),(1536,10939072536),(1537,118761551200403),(1539,981902380337037398),(1540,614085362838499057492575682680),(1541,1044962121438535813),(1542,93096697089278519280025620),(1543,140203706269855),(1544,89464348038150891455676424),(1545,38385424085766964454301704),(1546,139104060145851),(1548,29318738769638769777909768),(1549,9408965512754081022158),(1550,163279624413192),(1551,31433842382079912250122248),(1552,28412966764657727915630612),(1553,9297978721614351212598),(1554,140204444418249),(1555,609136625549358428175966994566),(1556,8560262142083443769477),(1557,7969952822025031950483),(1559,124808865546388),(1560,8191327264457543311495),(1561,4503229787095005882048728666259588),(1562,7564011834922329342097),(1563,53198639737299335484866695),(1564,136904701649109),(1565,8302034751047723122833),(1567,139654017433777),(1568,1148538315999994054),(1571,1076486768202145926),(1572,981886983952621719),(1573,119861063303365),(1574,8302007724501753921695),(1575,138549740380200),(1576,56826646987983072070380302455825514500),(1577,114852565071885135562563644),(1579,108202919607636519172038694),(1580,1139515171141845149),(1581,16980082861),(1582,136350716928040),(1583,980480550969046753614878007362),(1584,63778253305456582278062212),(1585,4990042280206309504225034221305990),(1586,1612345298024783945),(1587,3468379739159299039239),(1589,120410819035284),(1590,2576128490155799620174094440783916),(1591,123156577624104),(1592,129757943226564),(1593,136905037242564),(1594,136904701411437),(1595,9334908281994935025824),(1596,9076770979996407218326),(1597,232759023736076106535358636052),(1598,1540287703718486089),(1599,17114833053),(1600,136905171460193),(1601,15089819494550180372486),(1604,15237474527328594223145),(1605,1148557009912316094),(1606,123709354033353),(1607,123709353959572),(1608,123709488275604),(1609,12101532526851450413073),(1610,9224371949235441213587),(1612,1013428677844263113),(1613,13577880057941779415088),(1614,207261633232934),(1615,1126035162276708530),(1616,136905708208329),(1617,16980590753),(1618,123709958062233),(1619,118761551708293),(1620,118211795853513),(1622,1148541613997555871),(1623,188022797295635),(1624,9408911461862038323398),(1625,1261037034869596185),(1626,136905774579814),(1627,1121520016569286804),(1628,1121531562716569813),(1629,972894630990553221),(1630,28412966877258715125587993),(1631,1396172513025105961),(1632,609136323133350497794323972231),(1633,16980336828),(1634,887308094182588581),(1635,1126035161941164083),(1636,62870046294216368882516103),(1637,756690507426242588),(1638,206716307046485),(1639,1013428677843878047),(1640,8302007728900203421856),(1641,1148548761964372158),(1642,972894630990479507),(1643,93091568137790504300855325),(1644,981888634763567250),(1645,1035920281392980070),(1646,8523368657784919343254),(1647,1126036811544150194),(1648,170432154550327),(1649,9076770979996205965462),(1650,1008926177124515936),(1651,16980476061),(1652,846763051541692449),(1653,16980222140),(1654,1076480171736342663),(1656,123709957996701),(1657,16980590765),(1659,206716307046453),(1661,139650057117748),(1663,1261037034802487321),(1664,1017926228882333860),(1665,92369916469353),(1666,16040902799),(1667,120411020501188),(1668,3468379745758382317621),(1669,4464634540571238801428),(1670,124833028351989302738477094),(1671,13208440771110232670246),(1673,1148557009710866594),(1674,999917878961954963),(1675,1697874653382606856),(1677,17047683169),(1678,16980476083),(1680,10330307299411780313096),(1681,5152256986357187695228252882272281),(1682,1148557008301646014),(1685,163281168121894),(1687,711654505246302225),(1688,1044952225699930276),(1693,631423777755100336306609701014),(1694,102763306875732796166021140),(1698,7822122094977765023765),(1699,117112082866324),(1700,123709555343517),(1701,954848886466486293),(1702,123709488234649),(1704,2150173130585465956269840052797468),(1706,8560329705974398263431),(1710,9076870068535266394151),(1711,963883583378350217),(1712,9076870068535266394247),(1715,11437445230550093045801),(1716,1008926177124515961),(1717,10330316306611035054088),(1718,1396172513494884393),(1719,1261024939771830280),(1720,1261054628464893960),(1724,1008926177124515967),(1725,1148555360645005502),(1727,99135754595085519656919108),(1728,1148555359906750654),(1729,8302034736750850654350),(1730,89464347790445215167488017),(1732,8707908162161353261224),(1733,9187491977934352736390),(1735,2150190453584401461496005454520324),(1739,10921215642752396894216),(1740,10367565622565296332870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611504 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da62cb851f0a15 0x1c744d885f31391 0x1a343b447ad8e46 0x27323dcc6b516b6) (w 0x1eb64a889a50f5a 0x1f1e20286290c05 0x27123e4c52114dd 0x142a3d6c83b0f5a)) (q (w 0x2712400c4c50a2e 0x345c35c483b8e32 0x20ee190883a907f 0x1702420c61f0bf9) (w 0x6ac0a8484d83e6 0x226662584ea90ab 0x1eb64a8883b0f59 0x257a41dca8d09b9))) (q (q (w 0x18ec27548bb844e 0x22ec185463b89e6 0x233616980ef01f6 0x17fc2fe805d0489) (w 0xbcc3cc86e891f3 0xd6434f81030ae2 0x1d743f487868dd3 0x40c2188bb28f0f)) (q (w 0x9d40c144318d3a 0x24ae1db8cc28f33 0x1c6446a493b8b82 0x251603b89909287) (w 0x246a4afc61712fd 0x1d7c4a5831d0aea 0x33dc424883705a6 0x1bc44c0834f0c2e)))) (q (q (q (w 0x222449a852b01ee 0x24ec3698991115a 0x1b4c52d807717ce 0x262634d870e92df) (w 0x257e4af8a5b1266 0x267a4e7c6ad17d5 0x23244e789d78e32 0x221c455895f038a)) (q (w 0x2f9c4b7851f0a2e 0x25124afc93b0da6 0x24ec4af852f0a46 0xc5c1568d8292bf) (w 0x82c34a4317874a 0xc7448743a58412 0x22840e2883f00ea 0x1e624b7c931117e))) (q (q (w 0x1b4c09847998032 0xe345fd804693df 0x27f6037883e93e3 0x145420a8cf313e1) (w 0x4c072818101ce 0x79c0f9879913de 0x1b4c35a8a7708b2 0x163c49d851f0996)) (q (w 0x27be1b986f28f33 0x60407389f10829 0xf4a073c4590026 0xe340738183068a) (w 0x1b4c35a850719e6 0x163c53b893b0a3e 0x145409c813081cf 0x1ad453b86d301ce))))) (q (q (q (q (w 0x31da073c58f0996 0x6fc25980b906d2 0x11640bf8397027e 0x2914073413188aa) (w 0x147c53b86d30262 0xe942c785c31276 0x1e6426586b50da6 0x24cc012893481cf)) (q (w 0x6062c880b08263 0x25fa0c1c2c11679 0x18ca1a2c86100e2 0xd3c09646338d36) (w 0x20dc031873f0de2 0x258c47986b9107e 0x296c49a869b01ee 0x232c2c989bc80c7))) (q (q (w 0x18c0e781c510c6 0x26a430c888909a6 0x714031412d8da6 0x4b44af85931196) (w 0xc8444489a90c32 0x1b4c18287ad063e 0x22b4073831d1236 0x291403b892b01ce)) (q (w 0x122c1ef40638da6 0x4b61ff850a81cf 0x145c37c812309d9 0x259422e4799898a) (w 0x1e641ba81f311da 0x23cc477851717be 0xedc37947998032 0x1982505c6451257)))) (q (q (q (w 0x11e43798bbb06e6 0x198625483db0c8a 0x1be460485950241 0x289e4d484c50a2e) (w 0x16544008d15009d 0x131428b86f90242 0x1c644d6404f8d6a 0xc845138a4396de)) (q (w 0xf52513c063009e 0x1bb4379868b0d1a 0x289c6258c070c8a 0xc643cc84d7009e) (w 0x13e18e807700c6 0xf5630b8071107d 0x24d226bc3211351 0x289e01280ff0632))) (q (q (w 0x1ae2532cbff1345 0x246c3ae88350c32 0x2a3601289350d42 0x2a3e1da8c1506d1) (w 0x26a418c8a8d02a1 0xc744448a270642 0x1dda546c04f004a 0x64e41b873f0326)) (q (w 0xee41a786c910b5 0x20bc0c9820d151e 0x70c35088f30d72 0x186401281cf10c6) (w 0x232c1cb83211352 0x246c67388ad038a 0x24d44448a27063a 0x2a3402780250632)))))) (q (q (q (q (q (w 0x19145218c068327 0x13c01280630326 0x1dde3228c068327 0x13c012819309ad) (w 0x165428f812c8327 0xfb43278b90825b 0xf345fb86710bbe 0x262c1128b950942)) (q (w 0x20f416087c104a2 0x1bcc54c86410c8a 0xbcc53d834f041a 0x3fc53486a100de) (w 0x135e1bb87cf0f06 0x262c30384a11935 0x173441e87c10816 0x2eec4df86410c8a))) (q (q (w 0x83c10882251b1e 0xb0439d8251041a 0x135c34084df079a 0x1bc4b9878306ee) (w 0x135e07f8a390d42 0x18c26b875b02a5 0xc6449e80ff00de 0xc740c986b50642)) (q (w 0x13c18280250f5a 0x135c3ac815289af 0x13c18c893d01fe 0x135e190886d00de) (w 0xdcc4f8863106a9 0x19143798d1d06c6 0x165428f8505107a 0x1ad418e85c30b8e)))) (q (q (q (w 0xc6403182a303f2 0x64c190890509ae 0x135e190831d124a 0x147c1418c991079) (w 0x1824492861b1316 0x345461483c88a0b 0x128c1ff812d1862 0x4b62ca86b50a3e)) (q (w 0x14121ffc61b1315 0xc7444984d700c6 0x312226bc1930642 0x4a41e9819f027e) (w 0x117400d8011071a 0xc640c984d300c6 0x191c32281f3009e 0xdd437886d519ce))) (q (q (w 0x67c01a80a693e3 0x145409f8c490342 0x16542e184a70906 0x191c34686d513e2) (w 0x339c0f986f10c8a 0x64c35a806306ea 0x214467f8852806b 0x20dc3af8d0b1a5e)) (q (w 0x4fc34188518d72 0x1bc434689f18a2a 0x81c5de4a278d6a 0x27c2521c5cd0c0e) (w 0xf3410680411062 0x20bc39f885b05de 0x290c31886b9106e 0xd3c1b183730152))))) (q (q (q (q (w 0x121c2418095144e 0x1ad42e18ab5094e 0x135c34c83210be6 0xd436584d3024e) (w 0x1144027831d0632 0x245a054c1930b2a 0x20fc4f8caed11ae 0x7e4513cab50d06)) (q (w 0x64c2f980a90386 0xd436584d70d32 0x2a6027831d0632 0xbbc42d820d0d91) (w 0x20bc379873f069e 0x22443aa8645106e 0x12d2364c87b110a 0x236c41b83cd0e7e))) (q (q (w 0xdcc1aa86090d72 0xd5634c86f3069e 0x3d443581cf144d 0x1a6436483550c8a) (w 0x331c42443738d96 0xf2c1b3834f0dd6 0x441c68ab50792 0x191c22e80170036)) (q (w 0x7e436483550c8a 0x1ad403180a906e6 0x1b2c26b81930be6 0x13c18e8319006a) (w 0x285c18b835c8153 0xe5c09f81bb07a6 0x18744b7859903ce 0x21f446e890f1262)))) (q (q (q (w 0x18c01a86cb0152 0x135c34c81930d6a 0xd6027831d0632 0x21aa054c719131d) (w 0x19843e0833b13fa 0xc7403183190d96 0x13c01a86990326 0x7cc0fc81c309ae)) (q (w 0xd5628f8cd0862f 0x20e21b9c06f1add 0x1d7c462837311ea 0x1ae428588370b32) (w 0x6c008841d0792 0xd5419d845d002e 0xc74031831716ea 0xd428f86990d6a))) (q (q (w 0x13e26b804f0326 0x4b430c82830675 0xc7403186091a06 0xd60c9803509ae) (w 0x135c01a804f0d05 0x266201ac1930be6 0xd2027cc07004a 0x1a443034035863e)) (q (w 0x142a031c6b10a16 0x5c20a412d8d22 0xc544aa41938906 0x94c34d8a88862f) (w 0x2eec198820d1336 0xb4c1a78ba90c36 0x6bc237846d00e6 0x246443089331292))))))) (q (q (q (q (q (q (w 0x353401a897f1332 0x148c2e0858f12ca 0x11b45dd439783ee 0x40c10680f508de) (w 0xb4c350872905e2 0x1cfc143834f06ea 0x2ad44b28cf7106e 0x163c1988504850f)) (q (w 0xf4e0fb85230b82 0x1e6c5dd87831b2d 0x22d4160810305e6 0x11b4039834f06ea) (w 0x21b44c581af08de 0xa1c1e98925107a 0x25946a6833105a6 0x7dc29185c10b1e))) (q (q (w 0xd418b83970d42 0x148c2e085970662 0x1c6449e428783ee 0x17042cb82871282) (w 0x12b4198852303ee 0x163c4b28d4d020e 0xc5e0fb85230b82 0xa8c2568719178d)) (q (w 0x163c2cb8317050e 0x7dc6a685c112ca 0xa1e26983310a46 0x6c22e83c517bd) (w 0x12b42308999002e 0xe5c5e084b2862f 0x17044b2858f062e 0x148c0fb82871a9a)))) (q (q (q (w 0xe5e2ca8c3a850f 0x24ea143c325050d 0xcb414343d38b1e 0x2dd438c883c850f) (w 0xa1c1aa852307a6 0x2dd45e3833103ee 0xa1c1aa852307a6 0x1ab43b4446183ee)) (q (w 0xf2420e8461096b 0x4400b801b08ba 0xd5429183d316ea 0x1c3a143c1f7050e) (w 0x21ac41281cf0c16 0x142c07a84af0d62 0x16640f381df1042 0x147c1e98843118a))) (q (q (w 0xd440e8287104e 0x11ac191833a81eb 0x16640a141df8c16 0x1ac4397850b08c3) (w 0x77c415446b8a3e 0x209428f83d301ea 0xa1c01a881d08d6 0x20b430586b881eb)) (q (w 0x266434c80f513e6 0x209428f83d309d6 0x3d601a828708d6 0x1a9c28584610a21) (w 0x203422b80f5107a 0x10741438035078a 0x5a07ac51f07a6 0xf4c07a81df9932))))) (q (q (q (q (w 0x79c0a140f58a3e 0x5422e83550a26 0x3d40ef83c8883b 0xf4c1438035083a) (w 0x13404440f58a3e 0x226203851f0952 0x77e376868512b9 0x101c044841d8c8a)) (q (w 0x9fc05640898a3e 0x29a43b38a7b13d2 0xb4c42187a30f4e 0x8141c58bed1056) (w 0x20244628839003a 0x209c40e87d5101a 0x15e4092808908a6 0x16f40f381f903e6))) (q (q (w 0x117c6548b750952 0xa1c01a800501ea 0x6c008801d8a3e 0x2b600581428113) (w 0x1c5c4e8401d803a 0x18346bf40f580ee 0x19642058cb0880f 0x8cc1fd876488c3)) (q (w 0x11ae0fc80d687f7 0x135e35285cd1081 0xb3a282c3311279 0x16ca330c26d04e6) (w 0x47c64845b386ae 0x1b2629081328d6b 0x1bae4a580251291 0x26722c9c59312bd)))) (q (q (q (w 0x187c2ef470f80ee 0x1c3e390870e8e5f 0x1d9e2b884bb160d 0x1da62d285a1020d) (w 0xe923eac0771269 0x148c2e24827898a 0x81c00a80209073 0x1b4441340218416)) (q (w 0x2a2c47548278d5a 0x82c10286090c22 0x123c24a8d3a8c23 0x17c2420c1bf0d5a) (w 0x21e242dc23307ee 0x184c35c486b8662 0x23d603b890891b7 0x184435c822d1939))) (q (q (w 0xcc419689751006 0x21e400a800f0032 0x243098c008c23 0x2024169861092bb) (w 0x1a6c00a8019001e 0x64007886b12ea 0x1c8c47b4611802a 0x203c26c8879050e)) (q (w 0x21ac4ba861112ba 0x184600a8019001e 0x1052404c71d12e9 0x18440b5495d8906) (w 0x21e400a800f0032 0x184619288dc82d7 0x24320b5c87902d6 0x165c41c496f8e2a)))))) (q (q (q (q (q (w 0x82c1028ac29073 0x285e2ee864d13fb 0x2b12513c72312e9 0xc845134a7b8c3e) (w 0x289e00a800f0032 0x13f2544c07709b1 0x289c40e4a8d87de 0x289e00a800f0032)) (q (w 0x285a47ac72111e9 0x9ae105820504d6 0x1c8c482832711b9 0x1d645348c0c942f) (w 0x3fc0e68a8f82a2 0x2cdc47788c50d42 0x1c844868909104e 0x1c8c482886b0e36))) (q (q (w 0x6400788f5101e 0x289c50b82d3002a 0x50c2fa8c0e918b 0x1eac28d81490a16) (w 0x131400a801910d6 0x116436d486b8d5a 0x9d43538727074a 0x18ac13548f5898a)) (q (w 0x94550880e942f 0x3c00c8a8b11de 0x18ac1058205002a 0x165c5964a17942e) (w 0x23d42c786da944f 0x1a9c26283a504ea 0xc842cb886a84eb 0xf4c3cc43a5958a)))) (q (q (q (w 0x203c19383a504ea 0x52419788030ca6 0x209440e860d02d6 0x134c29681330642) (w 0x285c40388c511ee 0x9d600c8015001e 0x50c20a841d08b9 0x5ac0a485990b2a)) (q (w 0x540078019104a 0x328c2e043a587a6 0x11760f38820883b 0x143c285814312ba) (w 0x143c346841c8a1f 0x203c35f86bb074a 0xc9c012832f072a 0x231447b820b006a))) (q (q (w 0x285c412816b0292 0x23bc00c8015001e 0x29fc3f5439584ea 0x22721d2c2d3045a) (w 0x12e41d28b33109a 0x242450b81490a1e 0xe54135862d1006 0xc8440e85210d4e)) (q (w 0x23dc193882b01fe 0x5ac13a88ef118a 0x540078019104a 0x5ac2cb896e82d7) (w 0xe5448488c511ee 0x194c190881c82d7 0x18b4401816b11e6 0x2094306839504d6))))) (q (q (q (q (w 0x540078a17100e 0x102c6c5416b8032 0x187c0b681330042 0x5450b816b0d4a) (w 0x8646288f7040e 0xc0c09288270b7d 0x8141048b610c22 0x203c36e82eb04e2)) (q (w 0x3c010897500ee 0x25d426c80150032 0x5400c800f0042 0x3c0108808824b) (w 0x16fa0b5c0150032 0x5ac484837b1442 0x3c0108975024a 0x1f1a092c0150032))) (q (q (w 0x23ec47588d90d62 0x81c30586170c32 0x3c01089750416 0x104a0b5c0150032) (w 0x2a244ba42059552 0x6400780150042 0x20741c0855e840f 0x23dc26c85f31a4a)) (q (w 0x20ac0108975118a 0x81c407816b024a 0x16fc00a8019001e 0x64007802112ea) (w 0x1484285400f802a 0x1c644ba40158d4e 0x17f415786648043 0x1d46b841258c06)))) (q (q (q (w 0x1444198814282d7 0xf1c00a85210b32 0xc84353800f0792 0x116c22984571af2) (w 0x35a2010c021001e 0x115c010880d0b2e 0x81e007845b08a6 0x50c61386bf0a21)) (q (w 0x1c2c6bd85a90cc6 0xc8417482730726 0x1a543568327065e 0x115c1e483c70796) (w 0x8440686ad001e 0x1c8440542098292 0x8440682090da2 0x82e2cb80148413))) (q (q (w 0x339410483311121 0x115c1e483c70416 0x2034007845308b6 0x81c4ba42098042) (w 0x2bdc0a142078412 0x33944058523166e 0x142c28a87230e3a 0x1ab41048975040e)) (q (w 0xf1c22d8021101a 0x3c1e4845308ae 0x81e30f8c268043 0x2092104c09d0335) (w 0xf2c30d8653040e 0xcbc40186a3078e 0x1c7441e8321103a 0x1dc4058715101a)))))))) (q (q (q (q (q (q (q (w 0x116c22b8021180e 0xaf2103c00f08a6 0x1c84672820714d6 0x203438e883d0d46) (w 0x301c03b880b0e2a 0x116c22984570042 0x18ac14f4021801e 0x9ae29884ea840f)) (q (w 0x2582138c2891739 0x9c41dc42758ca2 0xabe29784f28513 0x61a15ec595030d) (w 0x1a744e843958b1e 0x1b5c56343a5804a 0x114e03b89d08797 0x10f222dca83053d))) (q (q (w 0xa4423782230062 0x8221ec29f0bb6 0x113400d84d98022 0x171c2c8850f8952) (w 0x144629b85c112ca 0x27a228ac07d1991 0x25622dfc4bb15f2 0x1aa417c8cb50ca6)) (q (w 0x10c61ac84308be7 0x1b02308cc1d04a5 0x2c344e945d78bae 0xbe42078cb48ca7) (w 0x103c30f89c28d77 0x32e45bd84c5135a 0x1e6649486bb0a5a 0x2754127869f0d89)))) (q (q (q (w 0xa344e186f3045a 0xec111861f0baa 0x32e43cc860901d6 0xbac10682d30d76) (w 0x93e389892900ea 0x18ac1ee88311919 0x93c4c78c8f0076 0x13aa127c89705d6)) (q (w 0x2f22ebc4c50bae 0xa3c67440bd85a6 0xf3466287dd051a 0x3ac07b84f31172) (w 0x1dc4ea869f017a 0xbac10685d7135a 0x186c2f9849f00ea 0x24a44e9824f1372))) (q (q (w 0x175e4e98713112e 0x20c201fc03f16e5 0xfc591862b07ba 0xfc2eb898e807f) (w 0x33a2ebc9d305d6 0x7bc2f9c0d90912 0x2a7c3cb81548d77 0x275439089b88d8b)) (q (w 0x146c4d68077049e 0x17ba127c9d30bae 0x93a2ebc22d07e6 0x552127c9d30662) (w 0x1c4e032823315e6 0x194c127832f13a5 0x1dc4d6424f933e 0x1e6610d880c8ca7))))) (q (q (q (q (w 0x18742e68d551251 0x16d64c786090b6a 0x13142ca858f1131 0x16d43cc89288f8f) (w 0x267a2dac98f0c3a 0x346c4dc47998652 0x17643798bbe8fbb 0x1c8c4dc851709d6)) (q (w 0x120c61945d9898a 0x48c1c280130a1a 0x1f1c2e085bd0332 0x1adc3ee890d0a2e) (w 0x267c17f803b0bb2 0x33da0ccc799049e 0x17665288a69105e 0x295c2da831f12b2))) (q (q (w 0x267c07581990216 0x6663cc824f041a 0x16d64dc8723049d 0x6660cc8a5f133d) (w 0x16d23ccc0751821 0x6664cf81990a2e 0x2d522dacb09184d 0xbba3e3c6b10816)) (q (w 0x2efa3eec0f706b2 0x66412789ad00ee 0x93e2648c2a8333 0x1e3a401c3531175) (w 0x18745b8478f88fe 0xf4c4b28120900f 0x13b437c838503e6 0x17343974809898a)))) (q (q (q (w 0xabe08a82ae8e5f 0x202e264811109d9 0x19ee33d86810e8d 0x17de2e68cb50bed) (w 0x7d23a3c9dd0445 0x2e0c27e41f58c56 0x13ca406c9ed11e2 0x1adc282480f87c6)) (q (w 0x29241ee82068a0b 0x28a40ec6890d0e 0xad406240a388aa 0xa1614286069043) (w 0x7fc412c5a11131 0x146c49f86a31916 0x24fc46e8bf5098a 0x28620ffc93f0faa))) (q (q (w 0x2fd464548278dea 0x237432287691057 0x209c49f81ff0262 0x7fe5fa8d248263) (w 0x1da61d984870b89 0x33ea413c525150d 0x209c498482f8262 0x48a418c93f0faa)) (q (w 0x174c673486b8016 0x304c45f4891958a 0x22760e1887d03ce 0x338a462c7d5127d) (w 0xf4c26281211012 0x22fc0e28c129013 0x17040d7859904be 0x8b444e83d3020e)))))) (q (q (q (q (q (w 0x20c448780751602 0x1a9c360862d10fa 0x14144628521127e 0x4c44a0882f126e) (w 0x2c04116889d12ca 0x20c448780751282 0x1484360862d10fa 0x24dc28288c50d4e)) (q (w 0x24d2083c131105e 0x41c49c80770d92 0x41e49f882f126e 0x1702098c1331271) (w 0x20be386825f8766 0x103c09848318b2e 0x227638a81068263 0x1a3409e85f50415))) (q (q (w 0x17d62cb85210417 0x17d460d87690e15 0x14843538a6b14de 0x148441881330b2e) (w 0x1da644e89408beb 0x2d72418c721020d 0x24f244ec57f0d3a 0xcfc1dc48bf9062)) (q (w 0x23d65358930918b 0x1e4c14887b30349 0xfac23685c2921b 0x24342ee8c73043e) (w 0x41c36e80290e0a 0x187c3518a6b03e6 0xcfc099852d0b9a 0x2cba382c8dd0cb6)))) (q (q (q (w 0x11c0d0890d81d2 0xee40dc87930516 0x17dc32d833f0e0a 0x4cc30f85cd0a5a) (w 0x29ac498840f1272 0x1bd408386dd11ba 0x243c58089350d46 0x1c160f9893d065e)) (q (w 0x24da4b7c1cb13c5 0x22ea382c8bf0e0a 0x1f8c2e242d985b2 0x20ce2fa88329177) (w 0x1c1649e81070e0a 0x20ce49e8833020d 0x1a045fe822b15e5 0x20c641889368d03))) (q (q (w 0x1fac3af85750b59 0x24f40838acf168e 0x20cc49a87051142 0x21f22d6c9311266) (w 0x141649e85ad0a0a 0x21f436581d10ecd 0x141429b853d126e 0x24f408389330d3a)) (q (w 0x20cc49a87051142 0x141429688308a0b 0x4c449a4505927a 0x243c58085051066) (w 0x3612098c93d065e 0x4c447a45058582 0x22fc49b893d0d46 0x14f60bb81bc8263))))) (q (q (q (q (w 0x4c649e81310ed1 0x135c2ff805d0409 0x1a94535861f0b9a 0x81607481ea80bb) (w 0x135e2ba8af51421 0x16b6620896b0829 0x1cb2382c4951041 0x18e23b3c06b00ca)) (q (w 0x27aa1fbc3f707e2 0x1da6243848313fe 0x1a9c28d84c50a15 0xf7434882069043) (w 0x1c9a103c53114fa 0x344a418c4590b1e 0x1ab439c48338d5a 0x21de2cb88768e73))) (q (q (w 0x2aa43ec08b18c1 0x188c6aa40ab8526 0x230c65242938b9a 0x104466e48a18b8e) (w 0x13240878d46917f 0xce08b80329187 0x6cc3d580df078d 0x4c43540df9042)) (q (w 0x1eae0e98bd68367 0x2b72435c0b301a9 0xb1e1638369067e 0x2c4247ac6d71835) (w 0x131428d8ca701be 0xac615880c4921f 0x199228ec51d09d9 0x188c3a949318566)))) (q (q (q (w 0x11d41f547538b9a 0x3940ce40398072 0x2e6c26681429267 0x50e35685970a16) (w 0x6da28ac4ab0a29 0x6de0ed83690722 0x54a1c8c7d908f1 0x3dc45647d993e2)) (q (w 0x24d649a896b9112 0x26e1f2809b08f1 0x137c26e84650779 0x1acc20486ce877b) (w 0x177c54083c487cb 0x1b3c11080208d9f 0x27762658ab28d9f 0x4ea4f8c6d916a5))) (q (q (w 0x874680413b8d66 0x19641e580169423 0x43408d80208797 0x221c01288888237) (w 0x2464012891a942f 0x294639181909433 0x26aa526ca4d13a1 0x312c2ed4a578e3a)) (q (w 0x29be25d843094bf 0xffe55a83ff1249 0x29fe4cd80251351 0x312c52f86f70e5d) (w 0x31ca37bc61f0b9a 0x115a541c47708ea 0x8da543c10b022e 0xe5a1fec3fd0ab2))))))) (q (q (q (q (q (q (w 0xa9c4bd455983f2 0x3482330c661059e 0x192c4f7497b81ee 0x17de30f85f68c97) (w 0x289a4f7c00f0051 0x8dc1854a278d5a 0x5d40de42378612 0xe9634c83a482eb)) (q (w 0x302a544c60b19b5 0x17942fb4a918c46 0x24ee2c8893a8bef 0x20e2524c52b1491) (w 0x1b5c0c0483983ee 0xe5626583948303 0x1da20fac53103e9 0x16ac42047698b4a))) (q (q (w 0xc5e25383168b57 0x16ca420c6b31485 0x14c401f45b38d3e 0x28e00680a2807f) (w 0x9d2302c6150c09 0x1a2c4f842758c1a 0xff602483fc93e3 0x1952080c00f0201)) (q (w 0x14c440e4655943e 0x1e6630a8798903b 0x2172163c1ef058d 0x18344be4215842a) (w 0x20fe34c883e90bb 0x175a4bec6991a15 0x5243ec45d78c2a 0xe9e24483a68c2b)))) (q (q (q (w 0x3123ecc5171011 0x34606c80d1054e 0x178a404c619124d 0x6743c985c70852) (w 0x182401280e50e8e 0x2454484090042 0x59421685c68853 0x102401081090852)) (q (w 0x332c54481f70a72 0xc7c56882d30862 0x98c01288090976 0x2efa084c32d0012) (w 0x4c61382638d56 0x9454485cd0c12 0x22845df44298012 0x14e408484290042))) (q (q (w 0xcb4012831f03ee 0x110c254829e8213 0x1734084808b07c2 0x1824012832d1512) (w 0x22e19285390012 0x18dc31a834b12a1 0xa8419a87708213 0xc24015830b0426)) (q (w 0xb4c56f878b04fe 0x1c7449f89570196 0x29a451c810909be 0x12ec35b83a5004a) (w 0x11fc1fe40cb800a 0x283418584fb13b6 0x24fc4ab860b05a6 0x1e8c25d80250012))))) (q (q (q (q (w 0x2252109c71d0fde 0x22c012871d0196 0x24fa065c323048e 0x32a1a5c89501fe) (w 0xc8c04580250902 0xc74109408b863a 0x106412383230116 0x9438e88088117)) (q (w 0x10c2045c08b0012 0x185c4c640cb8cf6 0x24012871d0427 0x1a7c17940098116) (w 0xdec0d2408b85a6 0x1a7c1ac8a1486f7 0xcdc19a8308874b 0x17343108a40866f))) (q (q (w 0x27c28a43fd8d62 0x10b62968ab08853 0x61a240c09d0341 0x75228ac6ad0b2e) (w 0xc2c27c847f0542 0x27cc4f684fb141a 0x8b43c741d585a6 0x13ec27c856d0ac2)) (q (w 0x27b426e8bc50616 0x1d643ab8a3913e6 0x3fc169869d0976 0xfb40b689848c6b) (w 0xc2c27d8225045a 0xb4c25d89f313da 0x9243c58b5e8c6f 0x1e543f08adf077a)))) (q (q (q (w 0x2c7c0a980690c6e 0x256c4c380ff0c6a 0x944c6869d0976 0x13ec3c784f880d3) (w 0x18de256827a877b 0x7c42e38b79062d 0x945bc89a2862f 0x129c31b467b83e2)) (q (w 0x7c433d85c70c6f 0x1d1e38c89c28cf7 0x26fc228877190ee 0x944d1867b0a42) (w 0x9ec2ca85c28f1f 0x268c0f886370f1e 0x11643b84637804a 0x19ec29089bf0c6e))) (q (q (w 0xc5a31bc0251346 0xc5e31b89950a2e 0xc5c31bc0771345 0x16f40c98014862f) (w 0x5613d85950f82 0x5233dc375035d 0x1bcc34686450a42 0x14841e983750de2)) (q (w 0x12a420a40158c6e 0x11442de813d0a16 0x33aa3b8c68d0d0a 0x7cc4b2478f86ea) (w 0x18dc1e9878f04f6 0x265435a89388f1f 0x26fc31b86990d36 0x2cdc3a346b5802a)))))) (q (q (q (q (q (w 0x1d1e31b8015137e 0x233c0e5861717c9 0x22344c280710e8e 0x1e3c31b851f0a46) (w 0x219c00a89bf0d6a 0x30bc2ef4015862e 0x1ad603b8926862f 0x2e9c4e0822d1681)) (q (w 0x249a3a3c5210266 0x1a9c535478f865e 0x2286535898c9013 0x27023e1c7c314f1) (w 0x2afc0a949398266 0x2a724adc0711926 0x13ea50ac4bb1456 0x2b2250fc9ed032a))) (q (q (w 0x1e841864a2b8cb6 0x131444c47a19682 0x26742ac88311483 0x1e0c3ae816b0e8e) (w 0xb4c18587a50f4e 0x26ac2908327127e 0xcc444a8419081e 0x1d1e3c7822d0bca)) (q (w 0x20c63a388091319 0x2282521c327020d 0xb4c52148a18e8e 0x2a863c7822d0616) (w 0x10044ce834b0f15 0x2724328860f103a 0x1d1c4c6822d12ee 0x1a8c4ea88311356)))) (q (q (q (w 0x22541938aa11142 0x2702200c78f0662 0x24e20fdc40103f6 0x173450f47478802) (w 0x5ac3c587570c3e 0x272416980ff0d42 0x20c625d86a512ee 0x14b44d5899d1486)) (q (w 0x7ec4c687470a42 0x22543c784011382 0x280c0b541fb8662 0x2aba200c4bb153a) (w 0x1aa453541fb83f6 0x1d1e39189b68d53 0x22860fd800913a1 0x1edc3a3c9d10e8e))) (q (q (w 0x19241ed8c728f6f 0x242456486d70402 0x1e5456f493991fa 0xc9c4ab893f101a) (w 0x2254397820d0642 0x168c100890307b6 0x23f435187b70af2 0x196c4c689390b9a)) (q (w 0x1d1c45089b71902 0x1a841168b0e8f6f 0x24e619887469207 0x1144501c00b0fbd) (w 0x2a762e68125184e 0x1cfc0a9824915bd 0x276c3f287f50ebe 0x24e444a834b1543))))) (q (q (q (q (w 0x22844db84bb0afe 0x15fe49f82d3124e 0xb4c25d80ff1541 0x2a8419888949543) (w 0x66a553c747124e 0x80414f81770072 0x113c45b845f03b2 0xd3c0758c830206)) (q (w 0x25dc4e482f105ea 0x287a0bbc6a109a6 0x66e25d879513e6 0x2c0ecc413184d) (w 0x1cbc2ee847307d6 0x22540cd8177041a 0x1edc20c8831147e 0x13d447e861f0b9a))) (q (q (w 0xc1449384bb09a6 0x15f43a386a505a6 0x26dc2c088d30af6 0x15fc4ea8aa71142) (w 0x240a0bbc93f1382 0x5dc49c88950696 0x24fc49389771392 0x1d1a0bbc747064e)) (q (w 0x5de0bb89570642 0x5de0bb832f0e8d 0x1ae20cdc71b13a9 0x27b441a84f90cea) (w 0x168c23882008af7 0x2ec06781bf01ae 0x12fc31c40bb873e 0x80626d84dd097a)))) (q (q (q (w 0x18f2098c71d0261 0x41a2bec9f313da 0x11bc2f141078262 0x9ac01f8d308aff) (w 0x3a41a48694807f 0x168e30e8bf681d3 0x18f63ea8131127d 0x1cde0238ac90e6d)) (q (w 0x176c2f0821b0c61 0x41c391893c8e8f 0x1ac21347b7926e 0x1c40e58be4884f) (w 0x20c622c88f48fab 0x18f42cb88dd0e71 0x24fc4a086d10f6e 0x41c49e87190262))) (q (q (w 0x4c624789a6820f 0x16346038bc114ad 0x2394027448f8b8e 0x1ede5ba863d9276) (w 0x2594237893b180d 0x2286507852b0b8e 0x299430587611091 0x28a408382d301fe)) (q (w 0x23cc31e85391112 0x22844c880351296 0x1d864798bfe8c7b 0x72c1dc82cd10c5) (w 0x2124685891b069e 0x1d844d1860b083e 0x167c16980ff1196 0x170c0148889020e))))))))) (q (q (q (q (q (q (q (q (w 0x12a43258a311452 0x264434c863d08a2 0x252c47984191142 0x2dda20fc9a1006a) (w 0x288449a8107069e 0xd44a58c7f1452 0xd3c08187288c7b 0x41c63f8a21115a)) (q (w 0x333441b873f1452 0x260430b80351296 0x26ac38c89ad083e 0x40e39189a10e3a) (w 0x2644297893b091d 0x185c4d0863d0206 0x1c644d6841f1302 0x40e391871d1356))) (q (q (w 0x41a20fc5911949 0xbdc522433d867a 0x18f651089ac891f 0x24d407647298e32) (w 0x70c1a7836f020e 0x40c539888903e6 0x1c8c4d080351296 0xc8c08340ed8e52)) (q (w 0xc8e0768a568207 0x41a394c59112bd 0x166c603436f86de 0x1bd45df47618b22) (w 0x20d467086b891bb 0x23963ab875d13e6 0xaf61ca82bd002d 0xee247ac51716f1)))) (q (q (q (w 0x1c2a1b5c36b0596 0x3f249ac6ab0dae 0x5d207ec33f058e 0x5d61b482cb01e6) (w 0x41a165c0771301 0xb6c16c43198632 0x26ac0bb899c85b3 0x24e61938106926f)) (q (w 0x20c249ecbaf1541 0x43c010493f8b42 0x21544e34941823a 0x227418584f90e3e) (w 0xb4c0458a0d06ae 0x1d7c3d484bb0ace 0x1f844f687eb0e7e 0x227635080ff1a7a))) (q (q (w 0x24624afc5790dfd 0x247448d8911113a 0x2bfc38f8634934f 0x1d5c169869f0976) (w 0x7cc44f471f95fe 0x246c25d89a70862 0x269e48882d31232 0x271e0a482eb145d)) (q (w 0x1b4400785970e71 0x28be1a9808a943f 0xc2419b82a101e1 0xc940834a318616) (w 0x28fe1d9870a864b 0x3f6043809901f9 0x4e60a081390041 0x295e0838acf1a89))))) (q (q (q (q (w 0x299645680091155 0x293a309c61312f9 0x1dc076497d8a56 0x293e03b89a081db) (w 0x5f2553c0131b15 0x1cbc14882ff0076 0x104a0bec4e918e6 0x176c613848d0856)) (q (w 0x9a4148801311f2 0x1a9401d82230252 0x4a2274c61f0b9a 0x1ecc01e842b1496) (w 0x1a9419784e90e5e 0x5f40b0861f0b9a 0x180201ec4f5064e 0xf341f588e70386))) (q (q (w 0x2f3c03a82910bb6 0x38419789110446 0xec2b381270252 0x251c3d9894d05fe) (w 0xf44a585250a42 0x58443f817d1292 0xee30f85cd01d6 0x1cbc2ee83e30c99)) (q (w 0xf6111861f0b9a 0x38620885b5117d 0x4cc28d80771295 0x5f617489dc824f) (w 0x2cfc57381d704e6 0xe8c006800b184e 0x36220ebc6eb0b9a 0x1144322866504d2)))) (q (q (q (w 0x2ffa0ebc5cd03ae 0xcbc19381d711c2 0x173439e85b10d4a 0x49c37585290c3e) (w 0x149437541278266 0x148437541d78a62 0x75c093894d0a5a 0x8846c441278266)) (q (w 0xa7c32683eb0bba 0x9a4120841308a2 0x173447c85ff0bfa 0x28e41268bb683af) (w 0xf3410684df0fd6 0x90625d85db0bba 0xd842ad865b0db5 0x6740d280e9067e))) (q (q (w 0x1e4c06588a303e6 0x41c2c382410c82 0x23842e685e5064e 0x252c25d869d12a2) (w 0x14ec43f80751292 0x75c4e589110c36 0x253429685370a42 0x4cc01d86a50c3e)) (q (w 0xee197812712ae 0x49c065c72112ad 0x9a01dc3210076 0x3622013c2f301de) (w 0x206c4dc41278c9a 0x93629083d28483 0x26da17fc3e70021 0x164449a43eb83f6)))))) (q (q (q (q (q (w 0x2f4458c80208ab7 0x180625685c68b0f 0x1b6e45580251159 0x263446981cd1799) (w 0x1cf638d88228dd7 0x263240dc2770349 0x22740bb42cb8596 0x1db245fc897004a)) (q (w 0x13ec23f819505b6 0x27b44068b1f04ce 0x137c3f587e10ebe 0xc1400285e50f16) (w 0x940bb869d0976 0x11fe1e6872e832b 0x15840ea476d841a 0x135c3ab820f0ada))) (q (q (w 0xc14002816b017a 0x940bb869d0976 0x254c43841d581fe 0x14dc0a981c300de) (w 0x7544c786350e3e 0x22fc55089b90af2 0x5dc4e6889701fe 0xc9c08389ad004a)) (q (w 0xcc401d832f1252 0x18d65018bee89af 0x1f4c3af8ce902ad 0x2c61383ed0846) (w 0xf3401c84730fbe 0x22e439785dd0f66 0x2b7c1d2834f041a 0x1a9407f807513d2)))) (q (q (q (w 0xb4c4c784d3060a 0x173436e803b048e 0x14a4099471f8c3e 0x1c7a45fc4d7112e) (w 0x1c7e4c788bf0c36 0x21c4338c4a10ce1 0x88c01880d3173e 0x1904239846f0e5e)) (q (w 0xad40938d891506 0x2b9c30d82690552 0x1c7c3cd8377153a 0x173430f85f70c9e) (w 0xec18286a50dba 0x91c175898f09a6 0x5f6006817c88e7 0x362432283a3178e))) (q (q (w 0x173413482730cba 0x309c22883c28c83 0xf0e2e68ae70cca 0x1a9430f85f70c82) (w 0x135c269803b060a 0xbac123847313aa 0x11cc197892888e7 0x149465044739272)) (q (w 0x11ce35284d708e6 0x267a26bc58f1895 0x1cf2320c4731872 0x190632089b900ee) (w 0x26b42398a7b133d 0x146c27544738c82 0x2a346284641898a 0xc2c56b82f28e3f))))) (q (q (q (q (w 0xb4c3d3879d141a 0xfd427e48bf8d3e 0x4ac676844087eb 0x3a40e0412b887e) (w 0x238603b88888883 0x16844ee83471915 0x1b541738cde868f 0x11c3a785fe85cf)) (q (w 0x1adc51b474f84de 0x14a4290888a91cf 0x196c10245298266 0x6740d28a01067e) (w 0x1154541887303e6 0xb4c09487df0862 0x2fbc08380130016 0x173430f81d7064e))) (q (q (w 0x14ec29b88890976 0x1b7401d83050d4a 0x4cc00788e709a6 0x221a0cec7b10a52) (w 0x187c3d883311972 0x676352819d040b 0x81426986c9142d 0x6741f583311116)) (q (w 0xb64186419d8d4a 0x81618280050612 0x334a16cc66511f1 0x120c14245298cb2) (w 0xd5c40142858cb2 0x14ee1788305000a 0x1bde1e584550ded 0xf0a3d8c26d05d2)))) (q (q (q (w 0xc1435288fd0cba 0x6721e1c61f0076 0x2b02401c4730e36 0xcc443c880317fe) (w 0xa2c0dc419d833a 0xa2e2fc872e8373 0x17e605c83ab0379 0x17e41a682770411)) (q (w 0x30a20b9c10d02e6 0x99c10242099106 0x199415a80d4840b 0x11342c54277987e) (w 0x10fa226c4a90946 0xc3a21fc4091716 0x16409540118022 0x5c26c412b809a))) (q (q (w 0x7c4300401b8036 0x2de41cb801a861f 0x75a1cbc1f1061e 0x143226cc5cd0c6a) (w 0xa2a096c12d0b6a 0x42145c61f0b9a 0x14944c64011802e 0x146c4c04017926e)) (q (w 0x14944c8458b8a62 0x26322c5c58b12fe 0x2ffa00bc0170a62 0x180623985f9801e) (w 0x1b7416585371341 0x1c6c30042cb80ee 0x148429289830c03 0x5f60be83a28c6b))))))) (q (q (q (q (q (q (w 0xb2e31a86010595 0x283c09786450ec1 0x2a9c17443a391e6 0x1bc466f81250686) (w 0x124402786d30aaa 0xec18285bb00ba 0x15041d1861f0b9a 0xbac03b82cb0832)) (q (w 0x1a940ce81491272 0x27cc42188ca8aab 0x15c3ca89310382 0x362c4f4805b1ac2) (w 0x3a43788125069e 0xec182804f0da6 0x11cc4c8861f0b9a 0xb2c20c85410746))) (q (q (w 0x52449c82eb00ee 0x13e2aa86a5033a 0x15e2468d5d1625 0x15c0b682251625) (w 0xd3c4f4879513e6 0x173401d86a50de2 0x24e403b89910c3e 0x79c4654057833a)) (q (w 0x197402e81c3156e 0x13c02b86d5008e 0x4144c888f30076 0xe8c239861f0b9a) (w 0x1dc16584190a82 0x1a940ce81491272 0x19141978d88809f 0x187c2e68105009e)))) (q (q (q (w 0x912027c93905d6 0x19740b68255034e 0xbac01d8305091a 0x2a440ec40579272) (w 0xf2a02dc5cd0016 0x283c51086450686 0x41435280470cca 0x327a02ec61f0b9a)) (q (w 0x297a0d3c4c70da6 0x9cc17481a70eee 0x954313801300ba 0x41402b805b0446) (w 0x23cc01d83050d4a 0x173449c82eb00ee 0x320416584190c3e 0x1dc027852d1342))) (q (q (w 0x1f3c231891a80af 0x2c4c1e287a5047a 0x5b4023822505ce 0x23cc01d848d0cba) (w 0x2684165849f1902 0x67449c80770a5a 0x173430f8aef1502 0x15c39784e5079a)) (q (w 0xd8c378405d809e 0x1a940ec801305d2 0x24e4175803b060a 0x41630f85cd0832) (w 0x9cc1a18a210cc9 0x9bc3da874e8383 0x1b4c0d381050382 0xa2c577805d180e))))) (q (q (q (q (w 0x14b44d08c8100ae 0x23cc2e6861f009e 0xb2c20c80770d4a 0x15e234801a809f) (w 0xb6202ec17d0035 0x19146c48269141e 0xc14352832f00ba 0x106449c82eb0076)) (q (w 0x1734027851b0596 0xd1c00d405d8c3e 0x362447c86450cca 0xbac01d83050d4a) (w 0x9b430f85cd1272 0x13c02e832f04e6 0x17f419783c280bb 0x6740a48521167e))) (q (q (w 0x106430f85cd0d4a 0x24e4175851b0596 0x54a027c04f00ba 0x4ca02ec7a70eba) (w 0x27d40b5404f809e 0x333a0bec30b020b 0x41442141a783ce 0x24642df891a820b)) (q (w 0x137423283bc8383 0x2f142a789b114da 0xb4c550889d0976 0x27b44f980ff0d3e) (w 0x2b7c3ce87e90f2a 0x9be39089a084ab 0x4cc00b85250a6e 0x2462165c419009e)))) (q (q (q (w 0x4cc29882d9865e 0x2274197891c85cf 0x14dc0ce803b05ce 0x10640278133002e) (w 0xd0e16582e79272 0x1cbc2e683cd0329 0x95444e820d1362 0x24e435285e501fe)) (q (w 0x14dc312819d0076 0x10640278133002e 0x23220cac2cb0686 0x70c0e680d7036e) (w 0x1d7456a815110c2 0x89402a830b0f4e 0x10cc0b68c270b6a 0xc14352842f0856))) (q (q (w 0x91c312893905a6 0x23bc01d819d0686 0x173445585371326 0x6de0998531032a) (w 0x20343ae85b702a1 0x83417a87950f3a 0xb4c35281b70e5e 0x13c00b869f0c4a)) (q (w 0x67416589390832 0x173429b89930076 0x6de0998531032a 0x11cc0ed865b0aa5) (w 0x13f431f88c90af2 0x22ac47782cb13ce 0x65429b89931902 0xc2a1a3c1330a62)))))) (q (q (q (q (q (w 0xb4c3d4873f0a76 0x2b2422043a38d3e 0x11cc060865b03c6 0x18fc1a388c90af2) (w 0x309c1f689e709fa 0x88c006800b028e 0xbac0a483050d4a 0x23bc12385250c4a)) (q (w 0x173429b89931902 0x3ec10683a30fea 0x6544cb81b701de 0x5c1a182cb0a62) (w 0x67420c804f0266 0x68a0f1c03b1272 0xf6c23386d701d2 0xa342398c7311fa))) (q (q (w 0x1ebc0f187170522 0x149417583050d4a 0x91c20c804f002e 0x1734455803b0686) (w 0x14c40ca85371326 0x24e40db80eb0266 0x1e4c0dc80d281d3 0x1d7456a8861024e)) (q (w 0x89402a830b0f4e 0x10ac219816d184e 0x1cbc14585dd085e 0x6544c985cd01d2) (w 0xc143528343048e 0xec49c82d305d6 0x14c429b8625033a 0x952069c04f0266)))) (q (q (q (w 0xc2c0a989930492 0x14dc2f282e703c2 0x1e544f980f70a62 0x34c1d2879d0eba) (w 0x13c099801705a6 0x67401d89390832 0x1d740a840d38596 0xb4c1d2879d01d3)) (q (w 0x24e407b803b024f 0x6720cac19d03a2 0x1d43c740e981d2 0x13c069898d033a) (w 0x68c23f88fe8347 0x3a43ce8adf041a 0xec0e88195133a 0x24e40ce80f7009e))) (q (q (w 0x68e2908cce81d3 0x19e41e68c750dd1 0x6de2b8843109b6 0x1e743ae80f702a5) (w 0x3a41f581e1874a 0xec49c82d3009e 0x3dc0db41e3833a 0xb4c1d2879d0fd2)) (q (w 0x6de0ce803b1272 0x6dc4bf807505b1 0x3a41f580d303c6 0x2682074c19d009e) (w 0x3a4099852d0a36 0x13c0ca89aa836f 0x3a60748a7b036e 0x656262851b194d))))) (q (q (q (q (w 0x140c49881eb0375 0x2a7459f85010a0e 0x6e41dc41b78b9a 0x16a41cf8365067e) (w 0x77419781b70cb6 0x52401d83050d4a 0x34c49c82eb033a 0x187c2e6804f1212)) (q (w 0x2b7c3b68462836f 0xcbc53487cf124e 0x7340a887590eb6 0xec24f81b711a6) (w 0x3fc069898d0b62 0x24e40ce804f133a 0x22dc6408a7b0266 0x6de0748721009e))) (q (q (w 0x6ee06986c91305 0x1f3c56f876d0845 0xec3ac875b14d2 0x5aa0f1c19d1272) (w 0xcbc48e879d0eba 0x7ae49c819d0376 0xfb40b5861b03c5 0xa2c3ef800b184e)) (q (w 0x1d40f58adf041a 0xec18286a5123a 0x6ec26980d3009e 0x187c2e68939033a) (w 0x20a20ddc6c9065e 0x65419780e11652 0x264c457851b098a 0x1a942e6861f0d92)))) (q (q (q (w 0x6dc0dd803b060a 0x2f3c0d240e181d2 0x2a0c5f784e90016 0xc1426c81d70516) (w 0xbac0ce81490076 0x7cc069804f1272 0x30e407480e1115a 0xcbc099861f0b9a)) (q (w 0x1c844d540e98d4a 0x3a44d0804f0267 0x123437b40e181c2 0xba4134816d0e86) (w 0x13c005803d04da 0x2fbc009893905d6 0x38427a80d30c3e 0xec18286a50b9a))) (q (q (w 0x5443cb808a81d3 0x1cc40d6817082db 0x84400182150986 0x1e344668763017a) (w 0x27b418280050f12 0x27cc1858227141a 0x164400d417185a6 0xc3c2e08965032b)) (q (w 0x1a461c897e835b 0x24e44c1832f122e 0x384069819d0076 0x2f44d341b78e42) (w 0x1c0467885c314ae 0x31cc1748ced19be 0x88c14884d104da 0xa2c009800b041a)))))))) (q (q (q (q (q (q (w 0x23f426c81d908aa 0x1a942e6861f0bee 0x67401d82eb060a 0x38427a80d3009e) (w 0x1c5423989390d3e 0x5b205ecc39036e 0xcbc05e41bb838a 0xf400987b0817b)) (q (w 0x17dc47e805b03b2 0x7544c985cd0c3e 0x2f44d8832f123a 0x1c8438a8473036e) (w 0x24e417583050d4a 0x34c027819d0076 0x2ea02dc0e109ea 0x1bac5d3873d03ca))) (q (q (w 0x6e43c1875d1682 0xc2c01e87a50f4e 0x16402a800b1716 0x91c0748bef044a) (w 0xb4c17583050d4a 0x26340ce803b1272 0x38427a893701a6 0xfac640861f0b9a)) (q (w 0x16c3c7804f00b6 0x16cc0b8403b809e 0xf616983a50d3e 0x142d988cd0115) (w 0x2ba027c2d3060a 0x82c38640558702 0x165c29086a30e16 0x110c264844c80b7)))) (q (q (q (w 0x2ee1ee8379191a 0xfaa05ec6a716ad 0x163c19d40d38e2a 0x147c2e385c10952) (w 0x1ab441840e186aa 0x5c61b6810681d3 0xf443ce87510bcd 0x2bec50a87870462)) (q (w 0x1a7407f835306ae 0x28640e084bb02ee 0xb4c49089131232 0x249a0cec91b07e6) (w 0x171c5e081b78e2a 0x16742cf833b1252 0x6742968ad30b82 0x291c1938911020e))) (q (q (w 0x247c35b84f50642 0x246a0dcc1e70076 0x68e0f381b90346 0x31345698b750675) (w 0x79c0d189170a6e 0x6e606483de8347 0x7cc19381230366 0x131407185af03ee)) (q (w 0x2dd44be86890d1a 0xcec2548a490a9a 0x38e29681a30076 0x16f4251848b03e9) (w 0x20c20e0c4a30a5a 0x75e01d86a30b22 0x38e0e0837901c5 0x6da0e0c7150d69))))) (q (q (q (q (w 0x1a9c19383310fb2 0x6de49481c11236 0x49a0e0cd130241 0x7660e2812781ee) (w 0x78e0e584b91409 0x165c42b88991236 0x21340d689650af2 0x249c0ec889f03e6)) (q (w 0x291c19381070382 0x6dc35181d70662 0x14b448880e3122e 0x22f435b88d90642) (w 0x97c02d40e38346 0x148402dc5970f92 0xc9c4888107033a 0x247c35b8321148e))) (q (q (w 0x29ac48b80e30076 0x72c0a8419d8d46 0x1dc20dbc55910ae 0xcec37886c312be) (w 0x212c4f4834f036e 0x1e9c3d48a690eba 0x290c50680ff0f46 0x1484126887b0716)) (q (w 0xd450c82871222 0x24640d188bd124e 0x674494865101c6 0x24a438a803b123e) (w 0x1dc48d40e3833a 0x68e0718c6e833b 0x6de39987750aed 0x1d645348a5d1441)))) (q (q (q (w 0x2cdc45e81cd15fe 0x38c48e83211222 0xcc443d8327020e 0x19020e0c1a3124e) (w 0x20cc48c81d99896 0xec46c893f0382 0x70635381a3124e 0x79633e8c650401)) (q (w 0x38c48e81c115b1 0x38e0d18927033a 0x16944f5848d152d 0x209409741a38d5a) (w 0x246c35684c50346 0x2b2a097c8d900ee 0x38c62e41c187d2 0x67659b819c83d7))) (q (q (w 0x1ae03580fb02a5 0x24944948c7f189d 0x67462741f581c6 0x1c7435a419d917a) (w 0x1594492420b9236 0x9560fa889f01c6 0x2ad443d892f033a 0x165c2e080e10a46)) (q (w 0x249400486991236 0x24a40f5891d01c6 0x145c10540e183ea 0x7ac48e80e3124a) (w 0x313a0cec0e11232 0x24640ce812f825e 0x24a4071892501c2 0x10143dc812c81c3)))))) (q (q (q (q (q (w 0x18241ff8a890a3e 0x246c2cb86ad04aa 0x24940048699125e 0x2d3c0fa892901c6) (w 0x247407081f710f6 0x4bc492412d83d6 0x4b448c892901c6 0x1ad434b87d4825f)) (q (w 0x14ac48d8917156a 0x4b448c812f0a2e 0x2d3c0fc887b10ae 0x38c49280e103ee) (w 0x18ea070c1eb123a 0x41a096c53307ba 0x1c64070412f823e 0x41a070c0e3124a))) (q (q (w 0x16842d640e38636 0xb84083419d88b2 0x47e08f881a83d7 0x20e20facceb0035) (w 0xc0c083420b8ed2 0x48e175812284ab 0x41a094c2eb0251 0x444083410d821a)) (q (w 0x97e17e81068223 0x41a145c2fb020d 0x864083428d85be 0x87610e81068433) (w 0xcca110c221020d 0xbac11142cb85d6 0xb6653181068447 0xdfa16fc2eb0691)))) (q (q (q (w 0x28a408342e185d6 0xba65f6810685cf 0x41a08cc119020d 0x296c08342fb99b2) (w 0xc0e474810685fb 0x41a18dc881020d 0xbac691432795b6 0xcee17586c68667)) (q (w 0x41a1a1c2eb0d95 0xbac19c4347869a 0xd261af81068673 0xe12090c2eb0241) (w 0x202c083434d85d6 0xd96175843c86bf 0x41a1b6c2eb179d 0xbac1a5424f849e))) (q (q (w 0xdfe36781068697 0x4221c2ca11020d 0xbac1c8410985d6 0x46e08d81068723) (w 0x41a0d9c2eb0365 0xbac01f437b86f6 0xdae1b58106807f 0x4b20b9c173020d)) (q (w 0x47c083412d85d6 0x266c01d8994820f 0x6d60da82b0823f 0x1092158c2d319ad) (w 0xbba175c25116fe 0x1c44bd42ef841e 0xe8e38a89ac80e3 0x1d2a1dec67d0bd9))))) (q (q (q (w 0xaec396814d031e 0x260403a8b4110b6 0x19f42e485df0c56 0x84430786510bda) (w 0xb4c4b189a5041a 0xcbc48d87f3045a 0x24e41a8803b1346 0x1e9440a87830f46)) (q (w 0x343a0a6c7a70eba 0x53417a86730c1e 0xb4c01d89a3045a 0xcbc48d89390fe6) (w 0x8b458987a5102a 0x1fcc31e803b1346 0x536197891b1272 0x21320c7c3bd09b9))) (q (q (w 0x1bfc4d082bb8af2 0x177c19a86bf0e36 0xbcc17a820d01e2 0x205442585ed0ce6) (w 0xb4c4d287a50f52 0x2a640c686dd045a 0x8a414d86f10d86 0x24e4328860f11e6)) (w 0x268c3f9832f1236 0xdd451089ad0076 0x1e3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,51509734915701146394773334972493348868),(2,1491011),(3,11438305440069153259539),(4,123703179010133),(7,163),(8,981900731069595794),(10,1139537164662710374),(11,1135044009858662472),(13,14631420108),(14,42208120872938807694949402476264218770),(16,9798992004),(18,16979255381),(19,51177630760659505729110241412768800774),(20,140200551743650),(22,68010120926460533521105029),(25,972894627769163909),(26,16980385975),(28,116561655931021),(29,2040039),(30,562197647966791730944219014152751562432537),(31,75264192519638102060630069),(34,1139538264241840329),(35,102266259734690),(39,51513832128340463358948483600830767129),(42,7047178686702863949844),(43,139104999915726),(45,9408960997608641978568),(46,170975736004616),(49,71939609662750368669941926),(51,18135842811238431282331656),(52,5050815193622252935072953691086873),(53,1261048031395127301),(56,10330505473189151449105),(59,2072663),(60,140195182403647),(63,1148557008704381135),(68,628950012817080541043446350025),(69,11363757332347545362452),(70,9150490359409638965264),(71,959381083329470617),(74,900812294652559497),(75,123159329702032),(77,8707822583874506072197),(81,7563885733033251340421),(84,139651399491656),(85,918838238302544004),(86,6715326495144419672197),(87,4279923881266553200660),(88,140204511576247),(90,36391186522030295863961056291794813060),(93,70125999545376292421779592),(94,9187491979034535583942),(96,131401304367238),(100,77078245480481431196590214),(101,138550679707702),(102,5030547669827696657812613565153400),(104,515045321926098099812703469702),(105,138555176247392),(110,15975249690491451768851),(111,75263823593770421912248452),(112,1376296),(113,16711606324),(115,67405584396336502748553349),(116,1148544363716632791),(118,16980295801),(120,6308592034273614829149018600947732),(121,105014904504479),(122,1116962534630105175),(126,497709023515165404981938495621),(128,9408839371277886283926),(129,1384500),(130,314462462345625762575249825817),(131,64381720091087765578547252),(132,15385404271435524489269),(134,86321663205428),(136,117107988783156),(137,9150292209824074612856),(140,117111478493236),(141,86321663098932),(143,116556286443604),(144,76472601843936063990726709),(145,5756068780064155664437),(146,76775866388575340004491462),(147,4611933745546099138585),(148,7822104116319625445429),(149,574474001738252496559116836999),(150,8560248627434055999541),(151,117108525670452),(152,126457260597391),(153,138552827191382),(156,118209782145156),(157,8523251546600273862791),(158,1130525566757953671),(161,5172571587238781630184716607094918),(162,136904230830134),(166,419269917932812773841739701806391554678804),(173,139654621560952),(180,129660504112334830194294803),(181,10330559527381406916633),(182,37781145719973125566963732),(183,108202919607636518030991401),(184,12684861492),(185,5172564143276018035603335202086964),(186,549698878387692532640177594510),(187,138546787311701),(189,1126021967331434643),(190,210471871604103180094133288985),(192,140202833830071),(193,22064409012135406325628945),(194,28412044404934395033804826),(195,9076798002144061571207),(197,1004404982089474194),(199,59489849117875565292023822768329244692),(200,138553498476640),(201,8486484173537817460935),(202,1148541615004565708),(204,139649050722388),(205,139654889177185),(206,77078097834465200302645448),(209,9408979007059281985743),(211,123709555400863),(214,9408852906266024190097),(215,9335065929974206136480),(216,1139547610023633084),(217,702645114753835061),(218,927846536733384838),(219,51177002005960281370007534318399832068),(220,347129557624267791559942967803121201365125),(221,309503145738019844095079555092),(224,972895731307413637),(227,462804790350056340991316879557594156417028),(228,113950666806587383521812535),(234,2150173128771892709854917366718489),(235,140204444491995),(236,1121516168412831950),(239,9335115469570778382486),(240,4611924736697375596552),(241,63774305364410848197681169),(242,487340843973626727049307558276380521299974),(245,12013690932),(250,139102852333756),(253,138555177050236),(254,169878237888550),(255,1148557008301645986),(256,6896306499370610955911931900362758),(257,1148541614534877337),(258,6288240255593688089911211581579289),(259,9298280526568509481108),(260,70125999554385140944257157),(261,9408852906269715587225),(265,1135017065582633065),(266,14648255077280830267396),(268,11342749748),(270,11611185204),(272,11074052148),(273,774711505958502453),(276,139099899183261),(282,10846928735012546469897),(283,93702598165046504173404166),(284,10847144912193109417990),(287,126457259827241),(288,139654889996384),(289,120410818641989),(290,819750800968704134),(294,1139547610023682263),(295,972894630654926900),(298,846774597487591476),(299,100067437764742),(303,12684795956),(304,1013431976244928713),(305,138555042881657),(306,1117019159479001161),(307,1261054627659587589),(309,1121513419298119876),(311,123159664631894),(312,124257968726189),(314,13208440770560141221961),(315,76775608026058168688844940),(317,1035947774888738918),(320,126457260343401),(321,139103791849673),(322,77078097838970448727629990),(323,139103322169497),(324,8338811131309904470176),(325,12013707316),(326,12550823988),(329,127008022798471),(330,1139538813326631100),(334,49187399129987718660791845226631184389),(335,1135034664614461636),(337,9150598490336890331256),(338,103365838430368),(341,105014636109975),(343,1013427027301343385),(344,93091568137790504435097629),(349,123709554925663),(350,74357239914028594649202823),(351,136354475270264),(355,6530877072654526980236),(357,1116992774421545013),(362,11363716799951167463444),(363,1148557005414645788),(364,139104999415860),(366,9298172442926566572048),(367,100067571884085),(368,1135011021691519029),(369,1126003273486491802),(370,9224480046622218576019),(371,17114832948),(372,139099227979828),(373,3657725147760045242221036917539506038908461064),(375,11363464594522804396052),(379,138003005079700),(380,136905774579798),(381,981888633018662964),(382,16980590644),(383,119860593467525),(384,126457259958377),(385,139102919041076),(391,1013428677172764817),(392,136904634335337),(393,103372566542563545832939602),(394,139650191532086),(395,1044952224692994196),(396,1499188),(397,139102516387892),(401,14362288214),(402,1253428),(403,7859209280796557885492),(404,14430150857),(405,1540287703248609331),(409,5152256986357187596147955931193369),(411,170428396429367),(412,76473118397796775732740149),(413,8264825944947502260245),(414,103915527094324),(415,103915527094429),(416,1040455223679312073),(417,702645110458195989),(418,7822320286348798533641),(419,77075441242078467832651828),(420,1139506374780403764),(421,9297843628468399939605),(422,5756068781163868618805),(426,1013428127551529120),(429,614086269754220194849996669080),(430,139100905914530),(431,118761551192116),(434,5111741692610174654446929762885685),(435,9334908288591199469713),(436,102266460979345),(437,855779047694802996),(438,851272699623800885),(439,16980090932),(441,1261030437732687889),(443,3481969),(444,123709756711113),(445,9334773163559008436276),(446,2695479),(447,70126036425325599721046068),(450,1017926228882333748),(452,140204444491977),(454,105015642783906),(455,609138438975003871660595593416),(456,71334962222445873614618677),(458,9076811514592278274183),(459,1013428677843853457),(464,136903627808789),(465,139652339048534),(466,11363757328498918924313),(467,34730280319139297086324912641604313245),(477,9408960992110882447510),(479,117112082866329),(480,1139529467276370108),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(487,1148541615004549255),(489,1139534415481471191),(490,36574286016747999812812817),(491,1459212463857246212),(498,8560329705973458854023),(501,138555176222816),(506,1540282755446284295),(507,262474421489152474352848510994),(509,468430991934283783),(510,127008023060646),(511,136352864993385),(512,31133049971391630768676889),(515,12101528030949210136644),(519,463918595274367017),(521,963883583378350214),(522,1035941177416278150),(523,1035945575865442438),(526,1139548159779520728),(527,1148541614736212121),(531,99135754491495030840303621),(532,61964864567030738534408327),(534,9408960997608440193181),(536,4612068869479248314397),(543,609136625549358438072846942343),(546,127558517030949),(547,4464607518978239553577),(548,102266461036706),(549,139652204601428),(550,68010121084113462272213138),(551,15053020595190753755202),(553,136347764326487),(555,932334193106534532),(557,1135034664614502596),(558,1013428677844271263),(560,9408884439714182652111),(564,16980590797),(565,8301971678658546483336),(574,138548666638360),(576,6936754982421794078865),(583,1139527816867717268),(602,9408852905719624179910),(603,74960817064825511073480744),(615,1148541610709139598),(619,8302039254097997709509),(621,1531274456545656852),(624,4990042282019735149658621567631494),(625,1148545463831945391),(635,15089733919008555704326),(642,10920940888539839799313),(646,999917878962077846),(647,1013429776953229513),(648,1148554809278275744),(649,1013428127551529110),(650,9408852906269715611783),(652,117111478493331),(654,7859258812693931016216),(659,76472380410924839513808951),(660,1148544913673674942),(666,252559716987521837668862312452),(670,67103463518288104782012558),(671,68009715161149554038136982),(675,123709354016921),(676,9371648620262064889941),(678,1013431976244912329),(680,9408965512753543741602),(683,74959046177398833338679416),(684,1013428677844263057),(685,1148544913673773246),(686,1017930627264356516),(687,544992733677674549),(695,3837386685926659776553),(698,1261048030589820948),(701,15792272980268913770583),(702,1860034479557951543),(703,1044950026273980580),(705,33551491928950896100589612),(707,64382236590914080435478662),(709,1121515609998917704),(710,123709354008729),(713,9335065931620386021460),(721,99136381680793537099407385),(725,77076954032733892203765910),(729,11363757328498919055401),(735,26297272838395678129823769),(741,59243416400319521383055493),(744,1148548761964232863),(747,3800421132487614677033),(748,4464580470439084851220),(759,31435871731111196889595942),(761,7637744768020833730696),(762,140204444491991),(764,17114833127),(765,9408839394919399743638),(770,99135717629532080812924953),(776,31433842382078812738494472),(777,36573806455450227165044756),(778,10331077493571463618580),(793,4464580469338096771097),(795,139103657705574),(796,262470492295739760873408970758),(798,1139528366086406230),(800,136903627808964),(805,16980222125),(806,138554371571884),(809,139654957023358),(810,77078171306135087345106968),(811,32039854985043498058162180),(815,140202833731759),(816,36890498918795727779632172291293675664),(817,131407076245678),(824,111225234174688039434321937),(829,9335065929974205907101),(832,3062407236757427003399),(833,139648178266136),(852,136904298799287),(861,7637744766371566289032),(862,9408839372927153725590),(866,287220225030883001895875715080),(870,1148538315932745878),(877,1139528367697264668),(880,1013428677173125273),(887,11363757363134139375652),(892,123709488275589),(893,9408965504507206557855),(894,1148538315798208669),(898,131402243891334),(902,140203706269886),(903,116554742816852),(905,31132533327436932286980103),(911,6936846556150277352340245801615364),(914,1261024940040331272),(915,75264118773201901591314632),(916,9408979012007352016980),(917,1769950938648330244),(918,1787965337157812228),(921,1823994134176776196),(922,1842008532686258180),(923,631419243840500862888850063522),(924,9408979025751449460898),(925,10920940888539705581585),(926,17047715937),(927,3547445),(928,31435281412784490321313800),(930,9150287705672744869909),(931,74962108715261972272676997),(932,9371648634557662142485),(934,188022595969055),(936,1751958533056086060),(937,139103724478633),(938,1693419985244168233),(942,3514649),(943,3547417),(946,3837386685926659776550),(947,14647043593583743614985),(949,402911604467305548626650698080924291088388),(951,9408956492908697215096),(952,75868581696523863552876749),(953,9298203960426504749220),(957,3252519),(961,3481897),(962,3547433),(963,1062187616466726703637194809364),(964,1783483730447679532),(965,770033767195376958761001492500),(966,1819512527466643500),(968,262474421489161483201370275844),(969,16913375373),(972,89464311009554755215458329),(975,36574286156393677282852919),(976,22065183851956492959006745),(980,3547447),(981,1261061226876837905),(982,7181353014),(985,8560307180278673342613),(987,631425892895642293844636672160),(988,9408852905719020175543),(989,74962182511230070920511590),(990,3285317),(992,123709488226505),(993,695750110508460596910564253716),(994,136902620020760),(995,8523409190731657134287),(999,3481929),(1000,3514697),(1002,36574286156382128652361745),(1003,15385134060406556999730),(1005,15938536382617843548210),(1006,11363757328497979400217),(1009,140201759989950),(1010,3468379744108645072934),(1011,74357461301979076927676551),(1012,3514709),(1014,35062649212482430412857364),(1017,136903559659574),(1022,8301976199304294498320),(1023,139654620708961),(1024,9076811516241478590662),(1026,9408956494009484279928),(1027,89464975092337560468619289),(1028,136904298913993),(1031,118761551667348),(1032,138551887913032),(1034,3481959),(1038,1135044011872657609),(1039,554659404659050867546205044872),(1040,1121518367436087494),(1041,139654889193569),(1043,16711868617),(1045,1148557009912316066),(1047,1148548761964495064),(1049,1148557007630491810),(1053,841892318282227916377462054932),(1054,1117012568181407864),(1055,36573843348933426312019976),(1056,8781690619463804051628),(1057,1396185707164639263),(1058,1139506924200648861),(1060,4464580473187864035348),(1062,123709958062237),(1063,684626311486185496),(1064,3205006998195015106296657167458324),(1066,10330604557878645956628),(1070,4685936913317970386952),(1074,1008885487811043369),(1077,62870636594538024132509831),(1083,9408979014756534509774),(1086,7785431311701242953865),(1095,93091567993669817861308421),(1096,9335174015816044159133),(1100,981903480318476494),(1101,1261048029516038151),(1102,37782510923167361879416857),(1104,631425892895633286094887583830),(1107,12101532540045925842952),(1117,77077323035183657610887328),(1119,1059714759403766806360669536276),(1121,117111478526099),(1122,7010555477212431384733),(1131,900803498021822473),(1133,1693419988130258985),(1134,16912474233),(1135,262469585601321000657746305049),(1136,139102583455768),(1137,3394583752916427022356),(1138,1265578022724419639),(1142,139101979844796),(1144,1860038328989442086),(1146,1013430327111753888),(1152,1540287703248609299),(1153,17614360247766570382570033666983141396),(1155,3468379745756368805908),(1157,77077839584549018143350918),(1158,9076816015442857910427),(1159,1121518367436087458),(1162,5172633493308243056721180897829014),(1169,99135754491495030840434713),(1173,16980476065),(1174,74961702832839809687953528),(1177,5903665251751614898316),(1178,1148544913472446654),(1179,138552828133500),(1180,2039860),(1181,1148557008301678808),(1182,4564076999278840030557088864608281),(1183,1148553160346525911),(1184,117108525670534),(1185,139648580919326),(1186,139102583947348),(1197,3837251567489458012177),(1198,1035942826683719814),(1200,108202919607636519910301769),(1202,123709555335328),(1204,1116994974048518160),(1205,7895909108658213396501),(1206,170428463505427),(1207,28412966809681629091602440),(1208,36574286156368385428209672),(1210,1116972980930379896),(1212,1148557008100319422),(1214,1013427027905683604),(1220,4464580469338163879961),(1228,981901280825409620),(1241,130857387614409),(1246,614086269754220194847312248977),(1251,1116985070256037913),(1255,1148555359034204319),(1259,139652204798036),(1260,1013431975841890449),(1261,188022797295701),(1262,9335160511064878801074),(1263,6287858970060702717544708092297246),(1264,3468379737510031597588),(1265,3468379737510031597576),(1266,113260906135695),(1268,11363577188362450542617),(1269,9408812373322977894598),(1270,3383639),(1271,17114325164),(1272,77078282306397989200248994),(1273,3383607),(1275,154485544902706),(1276,2287643992258695602196),(1277,3136225745947647541273),(1278,15570935971),(1279,140203706269907),(1280,65892360838755939798630540),(1282,28412966863747914834059281),(1283,188022797295667),(1284,138003206545556),(1285,16980222113),(1286,170428463505461),(1287,17114833132),(1289,9408884439714182586569),(1291,1139528367697231896),(1293,77077212197062438848536726),(1294,4464607518978239553574),(1295,140204712927447),(1296,17114833084),(1297,1116981226327769118),(1298,10268639272),(1299,1148541614467752086),(1301,9408970012505484394658),(1302,140202833805471),(1303,11363757331797789548564),(1304,767560304968328317385492963356),(1305,1148555360443490463),(1306,1261048029784514577),(1308,3416405),(1309,8560262144832222838920),(1310,1062973770363863209),(1311,1148555360443547809),(1312,981903480452718798),(1313,16711122996),(1314,16980590749),(1315,8053391384),(1316,1013427028241260745),(1318,138555109933176),(1319,139103255052384),(1320,16913268857),(1321,9150233644879191466009),(1322,309520071806429697715292282900),(1324,262470492037476332793191841836),(1327,8707908162163903733966),(1328,1040445326731427912),(1330,8301998720048258031644),(1331,136904768757975),(1332,3416373),(1333,136905708282057),(1335,4612077878327770497053),(1336,9297843613625530097688),(1337,963858841211764822),(1338,3383655),(1339,1139534415481462938),(1340,287229897544285106193853259796),(1342,972894631594893460),(1343,1139547059529613432),(1346,127558517137613),(1347,7859245309593845407878),(1349,1044959372659728548),(1351,631425888873517908864658513940),(1353,123709958062239),(1354,9150485859658302169097),(1356,16980402364),(1357,12581147876616525348872),(1359,11363716799950899028004),(1360,28412966877248819520938009),(1361,10367453008382134755353),(1362,8486204919017993052181),(1365,3514711),(1366,16710549528),(1371,38386530966984125631946777),(1372,127549993164837),(1373,31433842382078812268691464),(1376,138548666441752),(1380,1148555905367113890),(1381,972895731307806868),(1382,2941225),(1391,11363577185613537116185),(1393,1148538315596882077),(1394,1044959372122628260),(1396,1391629878721413128),(1406,2433305),(1409,3210102802481504755750),(1411,35062243352584859074895892),(1413,1148557009711120574),(1416,136903627808916),(1417,170427993727014),(1418,139651399295048),(1419,138552692973652),(1421,7674638256168252850185),(1423,1261030437329993735),(1424,118761551200389),(1426,762635447248204008602091298866),(1431,1108009767241474203),(1432,136904633532440),(1433,12544348966810663755796),(1435,140204712845471),(1436,1337586683192967176),(1437,257506036793998641153001553928),(1438,22064667280066536146149396),(1440,10920801280799883444249),(1441,12618144960200697258015),(1442,15237506058024617959494),(1443,12544348967910376710169),(1444,139650191564854),(1445,12101532526851584565256),(1446,138555109138552),(1448,6936754982421794029713),(1449,631419243840446821342454792354),(1451,9076811514592278274246),(1452,9150553435095270719608),(1453,1148555359034204343),(1454,4280068014048962846740),(1457,136903425425462),(1458,9408965512753745215647),(1461,257515709381291294091886362632),(1462,1121524412534292534),(1464,89464347903039054343864345),(1466,1013428677173125280),(1468,1013430327178879136),(1470,139653412790374),(1471,9076870067985173766183),(1474,3800421137435417001991),(1475,138552693170293),(1477,9076843046387410083975),(1478,139654620749944),(1479,4464634523531157512200),(1481,12101951378660031799304),(1483,1067476821242126496),(1484,41211057931422660685249863994376003623),(1485,9408852906269715513494),(1488,5030552625516973389041000359534712),(1489,71939277553794800009076881),(1490,108202698242201285109932073),(1491,1134986279256465449),(1492,954842291477291049),(1493,900799095143538729),(1494,139648178298904),(1500,138004548583588),(1501,139104060211364),(1503,17047715961),(1504,1139529467276435661),(1505,139654687866904),(1507,1144034165945630846),(1508,62871559003799854209179781),(1509,53199119357155448965939336),(1510,1261048030589878297),(1512,7859159740101682143365),(1513,9408852905719624155286),(1514,9150553421901131186296),(1516,76773726314028768258408464),(1517,127007888842916),(1518,12101960385859286540296),(1519,123709488275652),(1521,3088665),(1522,4464634540571238801416),(1523,16980336797),(1524,1148541613930782880),(1525,1148555360443572383),(1529,123709555343513),(1530,140204712648866),(1531,99135754491495030974652441),(1535,140204712976546),(1537,118761551200403),(1545,38385424085766964454301704),(1548,29318738769638769777909768),(1549,9408965512754081022158),(1551,31433842382079912250122248),(1552,28412966764657727915630612),(1553,9297978721614351212598),(1554,140204444418249),(1559,124808865546388),(1560,8191327264457543311495),(1562,7564011834922329342097),(1563,53198639737299335484866695),(1568,1148538315999994054),(1571,1076486768202145926),(1573,119861063303365),(1576,56826646987983072070380302455825514500),(1577,114852565071885135562563644),(1579,108202919607636519172038694),(1580,1139515171141845149),(1581,16980082861),(1583,980480550969046753614878007362),(1585,4990042280206309504225034221305990),(1586,1612345298024783945),(1587,3468379739159299039239),(1589,120410819035284),(1590,2576128490155799620174094440783916),(1592,129757943226564),(1595,9334908281994935025824),(1596,9076770979996407218326),(1597,232759023736076106535358636052),(1598,1540287703718486089),(1599,17114833053),(1604,15237474527328594223145),(1606,123709354033353),(1607,123709353959572),(1609,12101532526851450413073),(1610,9224371949235441213587),(1613,13577880057941779415088),(1615,1126035162276708530),(1616,136905708208329),(1617,16980590753),(1618,123709958062233),(1619,118761551708293),(1622,1148541613997555871),(1623,188022797295635),(1625,1261037034869596185),(1627,1121520016569286804),(1629,972894630990553221),(1630,28412966877258715125587993),(1631,1396172513025105961),(1632,609136323133350497794323972231),(1636,62870046294216368882516103),(1638,206716307046485),(1642,972894630990479507),(1648,170432154550327),(1650,1008926177124515936),(1651,16980476061),(1653,16980222140),(1656,123709957996701),(1657,16980590765),(1659,206716307046453),(1663,1261037034802487321),(1666,16040902799),(1667,120411020501188),(1668,3468379745758382317621),(1669,4464634540571238801428),(1670,124833028351989302738477094),(1674,999917878961954963),(1677,17047683169),(1680,10330307299411780313096),(1685,163281168121894),(1687,711654505246302225),(1699,117112082866324),(1700,123709555343517),(1701,954848886466486293),(1704,2150173130585465956269840052797468),(1711,963883583378350217),(1715,11437445230550093045801),(1717,10330316306611035054088),(1718,1396172513494884393),(1719,1261024939771830280),(1728,1148555359906750654),(1735,2150190453584401461496005454520324),(1740,10367565622565296332870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611504 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac07f848f1321 0x8b449c8b1301e2 0x268c197891b0fe6 0xdf445340f18076) (w 0x162c14080751626 0x32dc27689a10a62 0x25ac4c88a450d1a 0x24e40a480eb01fe)) (q (w 0xcbc48d87f3045a 0xcd61e6803b1346 0x6c403a88a71341 0x19f426f89910b16) (w 0x183c32885ed0ce6 0x1bc42e986850d82 0x246c01d89a30de6 0x1f3c3d18a39079a))) (q (q (w 0x8b431e87a5102a 0xcbc48d87f3066a 0x2c2a1a8c03b1346 0x193c32889ad05f2) (w 0xeb417986730bda 0x20543078351069e 0x8b43d187a514d2 0x1fcc49c82d3066a)) (q (w 0xec4d1832f1236 0x8b449c82d30616 0xec4d1832f1236 0x2c4c49c43358fe6) (w 0xcbc48d87f3045a 0x17b21a8c03b1346 0xbcc32786730c1e 0x2fd44b5834f1616)))) (q (q (q (w 0x29a440a80f10c7a 0xbe41a887a30f4a 0xb4c0a488f3135a 0x246c3f9822d1272) (w 0xcd401d89a3065e 0xbcc1a7814c86a3 0x183c32885ed0ce6 0x205407888ad12d6)) (q (w 0x5243d187a514d2 0x1fcc116893905a6 0xec4d1832f1236 0xb4c1858351066a) (w 0x246c3f9822d1272 0x3c601d89a3065e 0x5364c08a6b04dd 0x27cc01d8cbf1345))) (q (q (w 0x1fcc197891b0f2a 0x17418543359272 0x26ac296826e80bb 0x6b41d1426f81e2) (w 0x218c0f787211342 0xe944568b410582 0x9bc07889ab066a 0xb4c18587a50f06)) (q (w 0x246c3f9822d1272 0x9be01d89a3065e 0x260431583dd007d 0xfe197893904de) (w 0x8b4137c2d302f9 0x268c01f8991029a 0x26ac197891b0076 0xfe3f9893901e2))))) (q (q (q (q (w 0xbe20a6c0fb111d 0x3c44d5803f0e2a 0x166c1cc88ba807f 0x6bc4b2801a81e3) (w 0xcd61c4889285f3 0x323c00781ff14fd 0x17121a8c38913a2 0x11343468689147e)) (q (w 0x20141bc800f19aa 0x1b74103852b14fa 0x1a52103c97d06a2 0x143a146c6d9051a) (w 0xd0407443518946 0x3a62cb85c506a2 0x147c5bc892d0b8d 0x145c520437d86aa))) (q (q (w 0x10e4204837e8747 0xef612785cd0c42 0xc9c1bf869114f9 0x93c21c844300a2) (w 0x18c1558710849f 0x143450986590c52 0x1ac428586910d1a 0x3ac0a94063880a)) (q (w 0x45e08b8b208557 0x10e40d9802f078d 0x2ec64784c9089a 0xdfe1bc8c8d07ba) (w 0x721e1c67f1749 0x1fc3e38513099a 0x5da00ec51f050e 0x299445a407f804a)))) (q (q (q (w 0x3d607a89d282ef 0x2f2a1e5c3f10401 0x9b6136886d12d2 0x20ea1efc3710349) (w 0x10263508a691472 0x1fa44238c5309b9 0x2222211c79d0e7e 0x26a4215c03f0662)) (q (w 0x178414b80408867 0x2efc5a64439843e 0x134c32685e10332 0x26a20ccc6910872) (w 0x664076843980ee 0x1a2434684c50192 0x10ec2018a87078e 0x110c315862108a2))) (q (q (w 0xf7428c887d0a66 0x2fcc4db40c9801e 0x66629987230e3a 0x14cc39086e11369) (w 0xc7c0458954878f 0x6641e389d0887b 0x4408c83910c8a 0x23c221862b0192)) (q (w 0x131c348853307ba 0x23e28c800f10fa 0x1134096862b1499 0x3c28c84c7011e) (w 0x85c237864c8193 0x1a441ee855d147a 0x2942064c0c9011e 0x1464263800f089a)))))) (q (q (q (q (q (w 0x10ca047c0c9011e 0x131407680c980ee 0x23e1df8119011e 0x1c3208cc72113a1) (w 0x131c008412d8052 0x8b43dd40118992 0x7440934199844a 0xefe0148708824f)) (q (w 0xd4429581c30b8d 0x346a1e3c9b506f2 0x10a400d801115c6 0x23440e9886d0386) (w 0xf1c0e888b5039a 0x161a220c08f1126 0x1ffa07ec02101fa 0x12945d081750ede))) (q (q (w 0x3f405984290882 0x74c43681c3001e 0x74445a81cd11a2 0x230c0478893078e) (w 0x224c1e381d1116a 0x1c8422940b3811e 0x26d4295896481fb 0x5d619489a901fa)) (q (w 0x5c21e3c0fd1351 0x25d40d2808106da 0x2a2c2ed803108ee 0x351c61784370022) (w 0x5d446183dd09e6 0x1141b28a8a8883 0x171c4da404587ba 0xe4432289d10e42)))) (q (q (q (w 0xf740228435086e 0x4744ba808100a2 0x116220812f1186 0x341c21b8339053d) (w 0x4bc1ee80450036 0x110408e89750102 0x26d2022c1751186 0x1a44646805181fa)) (q (w 0x11619489a9008a 0x26d4040c329078d 0x2cea022c04503e6 0xc644aa4175845a) (w 0x21b416081750673 0x93c03e89bf0c12 0x48c25b8021077a 0xf7400780eb005e))) (q (q (w 0x184059808f1126 0xde41a8852b008a 0xf742798081136a 0x11604089b50a56) (w 0xf7402284c909d5 0x11604089b50a56 0x26a2059c8050b89 0xf0c185405180a2)) (q (w 0x1fd43f887a9102a 0x1534116857909fe 0x444df831912aa 0xfb41938403124a) (w 0xef425c86090c5e 0x323464780bb0876 0x26d4295837906a2 0x3c19489a90102))))) (q (q (q (q (w 0x6ca05dc04507ba 0x5d622884171a92 0x5d4008848b0b79 0x2ec0478c8d191e) (w 0x110c310843b0652 0x26d41bc83510a56 0x1c84022c3dd008a 0x204022417593a2)) (q (w 0x9246c782f4808b 0xd9610e82548103 0x7621c8c5a51895 0xd442de41a38346) (w 0xef611082e883b3 0x148405e83950829 0x1dc40c940bd8d4e 0x64e346850b0b7a))) (q (q (w 0x2f601d84590179 0x147c2cb893b03b1 0x7143d48a308787 0x17646858849106e) (w 0x2f1a20bc2d319ee 0x147c1e9835516ea 0x1a643058d0a886b 0x10dc41389d2886f)) (q (w 0x267c0f987490386 0xa0a21dc1490652 0x6c34c8d0b0c12 0x270c01d801d13a6) (w 0x70c0f987490876 0xf0c22e899f086a 0xca428f83d306a2 0x194c00ec149060a)))) (q (q (q (w 0x13240dc83c88507 0x25f452481b30d12 0x24ec32f883d1782 0x31fc1738bff06ba) (w 0x29fc4828a210a56 0x6e60a483890da2 0x6e21c4c0250645 0x7600e828301da)) (q (w 0x221c29c81f70f6d 0x222453988a08373 0x16c41c481b900ee 0x1952141c3350373) (w 0x6e414181f70662 0x6e620c85b10786 0x26b4012808f133d 0x740dc8897050e))) (q (q (w 0x941c48432803b 0x6e404789448373 0x2024449408f91c2 0x23c143801d0e32) (w 0x147c1e98088811f 0x3600680ac8113 0x1bd432287c10111 0x24ac1aa40ad803a)) (q (w 0x24ac5ba4283815a 0x147c05682830112 0x3b400ec01d0dea 0x23c03b803e8113) (w 0x7600e808914fe 0x74295836f0781 0x14ac1bc81208113 0x29140738122815b))))))) (q (q (q (q (q (q (w 0x1a34264844d04c2 0x32341bc8c8f015a 0x742958089001e 0x66200ec08f0292) (w 0xb0c07083ff19ee 0x20d41858225056e 0x1d5c3ae838113e6 0x226023815113f2)) (q (w 0x6c432386d5001e 0xedc37986f1052a 0x7424984910916 0x23e4b281c305a6) (w 0x6c432386d50111 0x7437986f1052a 0x70c1db800f05a6 0x2b61a6850c8113))) (q (q (w 0x122424384830111 0x3ac4b2808f0b7a 0x13b43468ca28113 0x10e2044c9650112) (w 0x3b4044852d0a2e 0x26a2044c0890a2e 0x2b2047c98b18fa 0x21342de84ed0906)) (q (w 0x165437c84c50a2e 0x163404480771112 0x2b619680e08113 0x20ca073c28701d9) (w 0x2240738a1710f2 0x942073c0e70d06 0x2234116884f1a56 0x1a9c36086090076)))) (q (q (q (w 0x74290855911ae 0xb4c50b8893148e 0x322091c0e70112 0x39e0738123050e) (w 0x29fc215832f0a4d 0x2d02091c089003a 0x8b41698ba91a56 0x14842ca8a928333)) (q (w 0xb4c0be81988363 0x5f611685210ab2 0x9443bf89f31625 0x235c116817d1756) (w 0xcbc2ac828101c2 0x524044801d0a42 0x1f6a0bec5e501ce 0x135437885e90d86))) (q (q (w 0x8042128c93069e 0x29a451c87cf13d2 0xb4c3ac875b0ebe 0x8cc30680ff0d42) (w 0x21b454a81530942 0x3fc4e2898b08f6 0x39c00e80891336 0x6662d88a2313b2)) (q (w 0x70c0e589d910d9 0x158c6364233956e 0xc1c649827f08ca 0x1f3c4f48adf0402) (w 0x1d6c5348a3913e6 0x1c438987590eae 0xb4c1828005039e 0x98630680ff0d42))))) (q (q (q (q (w 0xa94161839b056d 0x98445a83750452 0x6642e18489090e 0x2714482898b08f6) (w 0x16c451189d910da 0xb2c4cd823311a2 0x22418280e70292 0x241441989d3003a)) (q (w 0x48e091859502fa 0x38408281b1119d 0x2614419832f1386 0x7401d89a311f6) (w 0x39a082c02501ce 0x95c63b417d938e 0x17f430180f30cba 0x5f414986230ea6))) (q (q (w 0x274c11988d11446 0x20cc2e686b10816 0x29fc48289bf0b2a 0xc14091811f020a) (w 0x41607380890b62 0x14fc0de81370311 0x31641b1835d017e 0x2fe2ca84590772)) (q (w 0xdd408fca2113ad 0x105a091c089020a 0x1b740918d4b0c2e 0x265c08280e70d36) (w 0x79c4ec41238112 0xd140a9417d8b3a 0x11241d3419982fa 0x9cc1cd88450596)))) (q (q (q (w 0x339c11485c30c8e 0x1d7c0cc8d4b0363 0x167430b8cf7106e 0x23bc09188c903ce) (w 0x524044801d060a 0x48e08280e70d6e 0x1b540798449017d 0x1bcc37882cb0c8e)) (q (w 0xc1430b8849069e 0xe2435b814905a6 0x39c09180ff020a 0xe2400788331286) (w 0x214a0ccc1050246 0x70c0fc81e707aa 0x3fc082869b0332 0x4120ccc0e70246))) (q (q (w 0x70c4ec42338c2e 0x105c3ea8d0b10d2 0x3fc2ca81990466 0x39c36e81230712) (w 0x22a2091c1050d36 0x1adc0a483050362 0x79c1c4859511d6 0x1a6c4c38417118e)) (q (w 0x2244bf80ff020a 0x7409186dd01ce 0x73c0be885e8333 0x1a6c4c38417118e) (w 0x25fc36e80e701fe 0x48c00e81050112 0x4140cc89890332 0x95c05f417d81ce)))))) (q (q (q (q (q (w 0xa4c3a9860301e6 0xffc3588a610b9a 0x23ac35b81e70602 0x1ff42e140bf8c12) (w 0xccc55b81f30396 0x20cc4c780bf118e 0x941c4859502fa 0x414091897f11d6)) (q (w 0x74182808901ce 0x1c640ff898e8113 0x74012898111d6 0x39e3048a66817f) (w 0x260407380bf1315 0x226205fc01d004a 0x2604262851707a6 0x2fc4bf40e780ee))) (q (q (w 0x2fe044801d01ce 0xedc2e385030b85 0x19145ff86f3024a 0x1ac42e6800f150a) (w 0x29dc16f89dc81cf 0x145c1e98120820b 0x48e30b80be8243 0x5f641e803b04f5)) (q (w 0x173408280e71079 0xc1430689bf0d62 0x22405f81230c12 0x39e01d8310817f) (w 0x39a05fc01d017e 0x48c05f8439003a 0x22d45518070817f 0xa44bc4071869e)))) (q (q (q (w 0xd0c44340e78b2e 0x210c4cf41239a96 0x26642c987291192 0x3b404481208333) (w 0x32604481210192 0x4864cd8ab713a5 0x1b4c39c81c31446 0x282c00d858f017a)) (q (w 0x3c044801d0b62 0x1bc4369801a817b 0x339c1ba86450363 0x287c09081c5116a) (w 0x486064808911a2 0x2c006841503bd 0x171c2368bbb06da 0xcbc00d81af0c8a))) (q (q (w 0x48401d8521049a 0x2f4044801d060a 0x14840d3400d8192 0x8942e7825c8243) (w 0xc2c10d8085020a 0x6fc4f98bd50a12 0x27a405c82cb0f2a 0x1bb41a7835d01e6)) (q (w 0xb4c18286f119e6 0xda436985c11336 0x4842e1801d0966 0x5fc2cc80c9017a) (w 0x34044801b14ee 0x1c43794105801e 0x12b4237886d19ce 0x262c4cd85c3020a))))) (q (q (q (q (w 0x2f400685990242 0xac2006c0c9003a 0x359c43987a314d2 0x6bc1c5834f06ea) (w 0x6c43a88971416 0x1a8443b888d148e 0xec290824d0242 0x2240068893110e)) (q (w 0xac4439400d8192 0x33ac038c34f06ea 0x1ae441b873f110e 0x6c434d80bf0192) (w 0x1cfc044888700e2 0x1a6c06486b9106e 0x2240d84071817e 0x1cfc03889e9069e))) (q (q (w 0x2fc34d86b9106e 0x27a41a78ceb001a 0x1ae441b873f00e2 0x1c600680bf0d36) (w 0x66432580e713ad 0x1ae441b87a900e2 0x2fc044800d0d36 0x26a2006c0c9001e)) (q (w 0x285c0128389007e 0x344a280c9001a 0x14bc4cd400d8192 0x1bc4369833105f2) (w 0x3b414381b903ee 0x2512012c00d050e 0x1c600682870372 0xda4276810b0169)))) (q (q (q (w 0x12cc055801b0022 0x14bc2e381171782 0xd8c1ba835d00e2 0x3c00681f7004a) (w 0xc94006c01d0112 0x1c608180e0804b 0xdbc49c811f1335 0xdbc62d4089801a)) (q (w 0x191400d40ab801a 0xd9c330859d016b 0x3c05580f30772 0x1b4c1b786f30636) (w 0x340f3810305fa 0x2f600681028157 0x7141c588e502a9 0x22b4465861d00ea))) (q (q (w 0x26044448433135a 0xdbc5108025003a 0x1dc055800d0636 0x2ae04480bd01c2) (w 0x23b41af82bd0789 0x2ac5ef86f90a2e 0xbf4342868d001e 0x226006836f0112)) (q (w 0x1a142ca87c70325 0xdbc0fa40ab8d1a 0xbf4055800d017f 0x2ae1e9800d003a) (w 0x7141c587c31469 0x262c4e9886d0e8a 0x39e44988b511a2 0x2f94076c2e70d05)))))))) (q (q (q (q (q (q (q (w 0x2d02081c8d70d32 0x54116815315fa 0x170c24384830c0e 0xa9400d85950582) (w 0x8a454c86450d0a 0xdbc67382d90606 0x944498075120a 0x7400689391316)) (q (w 0x2e6200ac0bd01c2 0x170c59e84870906 0xd242ca82c1054a 0x1b4c32386450036) (w 0xbf43798a990d0a 0x241405e80e106de 0x22d40e7801d1316 0x24e40128893002a))) (q (q (w 0x3449c886d001a 0xa5c1de80a6802b 0x1d141bd8ce708ee 0x22449c801501d6) (w 0x18e200ac00d004a 0x158c4f9896d0456 0x1d5c1c58c1308f6 0x191400d80e712b6)) (q (w 0x1bcc0ab89d30da6 0x22d43a282e705fa 0x70c0f981e71446 0x2241b785b1002a) (w 0x944498075138a 0x2f4070801d1316 0x56006893910da 0x540fc859513b1)))) (q (q (q (w 0x3449c80bd07fe 0x1b4c05a4015803a 0xdbc00a82fd0de6 0x7e40814015801a) (w 0xbf436980be81cf 0x70c07340bf801a 0x340448025003a 0x39e00a80bd01c2)) (q (w 0x17f43cc81a51549 0x121c24180ed014e 0x175407385c3094e 0xba410682910442) (w 0x2a64379802501d6 0x3417e868506de 0x22466688370f0a 0x5405e80e10c3a))) (q (q (w 0x29e05f859508a2 0x170c253861501d9 0x3400e802501ce 0x22466688370ebe) (w 0x5405e80e10c3a 0x2a405380bf0b2a 0x3400e801505ce 0xe2449c8a7e802b)) (q (w 0x5404484d3001a 0x561f9816e801b 0x21ca00ec3831419 0x308c4a440258ad2) (w 0x17fc48586028113 0x2a620284b4814f 0x2f603a8b390f31 0x252a05fc21901c1))))) (q (q (q (q (w 0x30a073c00d006a 0x17c6608607056a 0x182463889be80bf 0x30e1258253045a) (w 0x382076c71500fd 0x18b40704103865e 0x42e2348ce4820b 0x26fa08bc5230415)) (q (w 0x218208fc60d0c2e 0x26431886d0012 0x4862d085a50035 0x6d20b7c1e71959) (w 0x1dc215417f80a6 0x69e5a3807e8333 0x1c9a07ec72301f9 0x76c21441b18076))) (q (q (w 0x6e6356893e836b 0x2dd20efc69f0ddd 0x1ab40ce41f58a56 0x18e2d28062833b) (w 0x80a074c51f01d1 0x1b4439c41ff8a46 0x82e35082b08407 0x161a10cc4850509)) (q (w 0x7c40d6422b83b6 0x6600c8172835b 0x10f2053c6ab014d 0x84400141738662) (w 0x846295837e8007 0x21420c9c6850325 0x1a7426e42338d36 0x382125c4bb00fe)))) (q (q (q (w 0xb0c07042578592 0x98616680e084bb 0x38213dc62301c1 0x18a4070427f8c5e) (w 0xa0e18e80e08503 0x382142c2c501c1 0x214070425b84b6 0x1ee03d80e0810b)) (q (w 0x38212cc25901c1 0x8f4070423b8476 0x85e10b80e0847b 0x912070c21b01c1) (w 0x91c111421b848e 0x25612380948447 0x18c2122c247059d 0x91c0484293848e))) (q (q (w 0x24e12380928123 0x177a123c2470595 0xa441114295817e 0x1c2a148c5df0bb6) (w 0xfb42bc838513e2 0x13e4625801b044a 0x14a42ad830b09f6 0x19d42e689b70d56)) (q (w 0x1ae43918bbf0cee 0x27cc4f688350702 0x3c3ab875d11ca 0xa5e20789c10c32) (w 0xcf44378c35116d 0x234c32d83730e4a 0x6c17b8b651b02 0xe04294855b1896)))))) (q (q (q (q (q (w 0x2efc67089b70d56 0x1e9c41a86b90e46 0x103c4e08619001e 0x5540e1815301d6) (w 0x2752152c075052e 0x13e446e85790aa2 0xe1427882f70972 0xa5c0a980eb001e)) (q (w 0x17341528aab00ea 0xd92152c40f1382 0xcf438389ef0d1e 0x197c32c859b0a52) (w 0x3c152801b177e 0x3ac635840f1382 0x98c03a829702a6 0xbda131c40f1382))) (q (q (w 0xa96075814b1726 0xac63ab875d0af5 0x1241f9806b0a69 0x54c01182f48093) (w 0x25dc013402381f6 0x1a6c0a486b7048e 0xc1467b88370e7e 0xf7413f8772804f)) (q (w 0x1243c8898d08be 0x25dc13c820f0a6a 0x83449b89ab1392 0x281c01180270093) (w 0x130441b873f0d36 0x27b427e8caf09f2 0x26ac1588cf7105a 0xfcc6a3898c804f)))) (q (q (q (w 0xbb40138239041f 0x13e425c84fd126e 0x32bc4bb872b0ef2 0x20b44f68a070046) (w 0x33dc41b873f0d36 0x9e07589ab0562 0x83e49b820f1355 0xf740f78c35053d)) (q (w 0x1bc4c6886f0c42 0x9f41298b710b9a 0x14d411c83370f12 0xd3c45b820f1382) (w 0xbd417880eb01ee 0x1e143d489371392 0x1cb427c84b909fa 0x32bc4bb872b0ef2))) (q (q (w 0x20b44f68a070046 0x33dc41b873f0d36 0x8d2107c9ab0562 0x54c42483370492) (w 0x83c02480270f1a 0x130427e87a91392 0x1cac3bc873309f2 0x281c0118caf12ee)) (q (w 0x1cfc34d882d13da 0x26ac1588cf7106e 0x12601d8b30804f 0x1dc107c71d1319) (w 0x14ac1f18bdf1302 0xfb458142358c2e 0x4ec092853512aa 0xacc32d80430536))))) (q (q (q (q (w 0xe3c0108a01067e 0x12e426481f3034a 0x13c445a86890d26 0x3ac07b80fb01de) (w 0x2f7c4d489fd08a2 0x1794297889312e6 0x3842ed86450f26 0xf8c2e685df017e)) (q (w 0x262c22a861b0c12 0x8e6296852b046a 0x2a54124c26101b1 0x5440a981c300c2) (w 0xb4c17a879d0eba 0xa0c4aa823902a3 0x1e4c542852f1126 0x177c05f869f041a))) (q (q (w 0x2744295898b0c36 0x18242e685db0c8a 0x99411a852d07c6 0x14b429582351316) (w 0x274c32783be817f 0x8d6482827512c2 0xb4c11cc28312a9 0x1cfc34f80eb05ea)) (q (w 0x1bb44e882351032 0x172434586871352 0x21b454a8b4a84cb 0x30bc10b826484fb) (w 0x11542288a5f0bc6 0xf8c5ef89bf017e 0x14b423b852b1316 0xd640e7806684ff)))) (q (q (q (w 0x28445a886d152a 0x3ac4e88265014a 0x2fc3458c2f0dda 0xf8c5ef852f1126) (w 0x14b423b852b1316 0x99412c85e084cb 0x14b423b83e3137e 0x12845b5425984fe)) (q (w 0x22d44368a95039e 0x262c44980a50142 0x9f44c5426581d6 0x23440b789d284fb) (w 0x15e4047427f8e2a 0x2aac13e81f90b86 0x99411a88170fa2 0x2ee434385c9185e))) (q (q (w 0x11c412c820d0bc2 0x14bc44980bf08ee 0x2f7c4d489bf07e6 0x14b4295898b07c6) (w 0x9660b78b8c846b 0x714132c16d0471 0x22d41ac825911a2 0x132427880eb021e)) (q (w 0x1ec322802113a2 0x12b406c8479010a 0x224c1f181f904c2 0x4b214dc52d0a5e) (w 0x2d144e985790c9e 0xfcc4828b4309fa 0x9644e8412d93da 0x26fa14fc46f0c8a))))))) (q (q (q (q (q (q (w 0x193c5a242b190ba 0x3cc15889d30ba2 0xfcc482812d11a2 0x274a079c4a1137e) (w 0x1a1c2e48c1b04ea 0x11e42f08bb90b72 0x29d40798649042e 0xfcc228827d0f96)) (q (w 0x2a54436898b137e 0x11e411a807081e7 0x11c4079423587c6 0x2fc22a82350546) (w 0x2f7c4d4852f1126 0x3ce296852b07c6 0x23440b782b113a5 0x9f425087cb025a))) (q (q (w 0x26fc1f9886d152a 0x44427842359316 0x21403d80210992 0x7e4130829b01b2) (w 0x19143c98649046a 0x2fc29580f308de 0x224c1f18bdf1352 0xce2079c52d0a5e)) (q (w 0x26fc295898b081e 0x96406841118a5a 0xd44e88093046b 0x7e44c5840f12aa) (w 0xa6e163886a84eb 0x2344096875702a5 0x3ac13a81b30536 0x26a44828291185e)))) (q (q (q (w 0x224c4c5807517be 0xbc18b427583f2 0x9d400582350062 0xd44e881f90222) (w 0x262c297840f12aa 0x2f7c4d489bf0a56 0xa7c468402f8a5a 0xbc13e87cb025a)) (q (w 0x11bc3c986490526 0xd41f980bf08a2 0x224c079840f12aa 0x26fc295898b0a5e) (w 0x14b41f18bdf1352 0x1e14106873a805f 0x9f414987d30bc6 0x3cc1f980bf10da))) (q (q (w 0x14ac4c5852f1126 0xf8c5ef89a9137e 0x178a018c02f0a5a 0x4b6296852b0526) (w 0x28409682230221 0xc4256809b08f2 0x2f7c4d480f3005e 0x278a017c52d07c6)) (q (w 0x4bc0d240318af2 0xad415686068137 0x36406a86891abe 0x97c19e83b509e2) (w 0x36402580d48143 0x12e41468b528097 0x23c427c83ed044a 0x27b448285790062))))) (q (q (q (q (w 0x35635581550eae 0x3543868a2b0e15 0x1c544e986ab0052 0xe144aa800d13a2) (w 0x2f7c4d489050632 0x1d401785cd07c6 0x14bc449852b1316 0xc1412340d58a5a)) (q (w 0x2c4515870c81e7 0x30842f085790c92 0x1f7407b8359041a 0x4461cc85cd07c6) (w 0x196c19f8289008d 0x1734058870d0db2 0x534628412d8732 0x13e450383ef0982))) (q (q (w 0x7cc09685790062 0x29a44f68111116a 0x117c0aa87590eae 0x1d44b98905138a) (w 0x274407989550d3e 0xbc4d4889300ee 0x14bc295898b01aa 0x2e3429683e317be)) (q (w 0x2f7c4d4807713a2 0x1b1206ac52d07c6 0x69414d834f152a 0x13241e481f31402) (w 0x3ac07b84f1116a 0xa0c34f895502a2 0x1e4c10680e113a2 0x2a1414a85df0c8a)))) (q (q (q (w 0x114406a827b14be 0x224c1f189050a56 0x173422a852d0a5e 0xf5c3a040d5805e) (w 0x1cd430187bf07da 0x13241e48043047a 0x3bc27886890972 0x134c075814b01f6)) (q (w 0x25cc4d4890502a2 0x274411c869f1316 0x19143c9820d01c2 0x297c54282950bbe) (w 0xf8c22f845104f6 0x682070c5cd08aa 0x12c4b48b2f06c2 0x71445a810f0042))) (q (q (w 0x224c273825911a2 0x31c0e1852d0a5e 0x28040e288b481e7 0x1a4c1e4813b11a2) (w 0x241417b84f105ca 0x9fa088c6b30386 0x3cc0a5c86d0396 0x11e4324838d0222)) (q (w 0x35422a85cd120a 0x14bc449807713a2 0x14b41f18bdf1352 0x88a079c02f0d66) (w 0x3cc23b85e1051e 0xbc06a80e10b9a 0x14b405f852f1126 0x3ce1f18bdf0a56)))))) (q (q (q (q (q (w 0x44623b80370bc1 0x73c020811d1169 0x106449886d012a 0xd840b782771081) (w 0x114408e8bd10146 0x173408884790c92 0x71413f409587c6 0x5bc2ea8124829b)) (q (w 0x47404a80a30082 0x44423c814d116a 0x1144079800b0826 0x35407081c30b9a) (w 0x1dc4e8852b017e 0x2f7c4d4852f1126 0xbc359852d07c6 0x22d40968b8c8083))) (q (q (w 0x16e4151886d039e 0x70c22a89050082 0x224c03b89d101aa 0xf8c5ef89a90a5e) (w 0xf2020c52d005e 0x1e043bf8a6903be 0x1784160820d0186 0x1154151846f10da)) (q (w 0x88a04ac075138a 0x178423c828f006e 0x132412c8a00806f 0x30e3c989d109e2) (w 0x1d5c5348a2f0079 0x30c07585750eb2 0x78445a8095006e 0x2744020895505a6)))) (q (q (q (w 0x17344d489c500ee 0x38403a81c308aa 0x2f7c05f802f01aa 0x224c295898b07c6) (w 0x22d201bc52d0a5e 0x224c0978041829a 0x22d40e7886c812b 0x1a4c12a81710142)) (q (w 0x70c449890509e2 0x21b466488d08143 0x2fe0e181cf038a 0x2fc45a81710349) (w 0x8842ea80211716 0x13c405086890992 0x19143c989d1012a 0x224c06a81c308a2))) (q (q (w 0xdc2e6852b0a5e 0xf8c5ef852d005e 0x35404f814a812b 0x11e4296852f1126) (w 0x35402083e3012a 0x106296852f1126 0x256296800d12a9 0x73c45a81710135)) (q (w 0x104151847110da 0xdc18c809513a2 0x115444980d50386 0x26aa01bc52d0a5e) (w 0xf8c4c6895704c6 0x10403b80e68083 0x4036829c8083 0x26d2000c77b042a))))) (q (q (q (q (w 0xeec44c406d8662 0x256262803b033a 0x26e26285a51131 0x2192050c11d01bd) (w 0x24c11687a101ae 0x40c1c083b30762 0xfa409c894d0e1a 0x4c44c1888b135e)) (q (w 0x61c4ae81b1091a 0xec41086a3098a 0x23dc04d80a11596 0x26d404a803b033a) (w 0x25626281a28127 0xd3204dcc6318f1 0x1a4414840a1994e 0x26e262809a817f))) (q (q (w 0x11a036c6b700d9 0x293c0c840c384ba 0x1b603689b509ea 0x30da06ac35305a9) (w 0x24043b340e180f6 0xf7405f826a81cf 0x23dc5ff40bf8c56 0x1c744db87191372)) (q (w 0x293c47b883281e7 0x1c744db87191372 0x1b4407981b90216 0x1c644db89b9149e) (w 0x283a079c7230e3a 0x20cc10185a1016a 0x1dc50f8322816b 0xd418a410b81e6)))) (q (q (q (w 0x42e08580f3001a 0x1ab42cb851509c1 0x4760e18d0a8223 0xb4c424834f0772) (w 0x267444a89570696 0x1c438e869b0216 0x2efc381866304ba 0x170a092c3010216)) (q (w 0xe42368299075e 0x95c32482170bc2 0x83a01cc0f313de 0x1c7449b412d8216) (w 0x494386414b8216 0x6e400d81ff0072 0x165c3568c1b0d16 0x42c5df80f30296))) (q (q (w 0x111c4ab40398506 0x193c38e810b1382 0x255c1a580bc824b 0x1c744e0899d112a) (w 0x83410e85c30386 0x165c54286490bba 0x3cc0858bbf0296 0x165c092870d13de)) (q (w 0x3cc0858bbf0296 0x22541a58612817b 0x70c38e89c1133a 0x2f418c8a850b86) (w 0x1a2c01c86b70526 0x6c2cb86ad1836 0x2efc0a581ff0372 0x4b418080f30216))))))))) (q (q (q (q (q (q (q (q (w 0x33c40fc82328073 0x165c1a5816f0b86 0x1c4085889501e6 0x121c38e810b133a) (w 0x2efc079814b022e 0x157c4ab40bd8216 0x1c341c080710e3a 0x42c5df8597017a)) (q (w 0xe4180814b01e6 0x19a450e40bd8506 0x1a6403a822d12e2 0x27044ce889512ae) (w 0x52c0858bbf022e 0x5aa0a6c71d01e6 0x267444a88db17c6 0xc6438e869b1382))) (q (q (w 0xe408b80bd029a 0x2efc0a5812d0602 0x11a01cc0f30216 0xee436c865b04ae) (w 0x283205ec70b0e1a 0x47405e81178702 0x3c1a589e9069e 0x1cfc3d486ad0b2e)) (q (w 0x225410986b9106e 0xe4056899d0d32 0x3cc0858bbf0296 0x1c74085895700e2) (w 0x11c10b8ae4829b 0x1c3436c801b0cb6 0x1734007870b126a 0x536141814c82a3)))) (q (q (q (w 0x91a0c3c10b08f9 0x52c0ff814d0d6e 0x646079810b177e 0x9520d1c1f906d5) (w 0x2e9c403820d0556 0x196c023833d0346 0x1c2c386868f0db2 0x1d40798bbf001e)) (q (w 0x9e410241a38216 0x1e140d1838113de 0x1ae441b87a90ebe 0x27244ce89570d32) (w 0x2efc0a586ad0b2e 0x64438e80f30216 0xe40ff81870c32 0x3cc0858bbf0296))) (q (q (w 0x2ee20a6c14d025a 0x646324821f07ce 0x6c09c865b0e6e 0x14a4386868b0d1a) (w 0xe6405881810bf6 0x52c2cb8039029a 0x42c5df800f01e6 0x5361d9870c8073)) (q (w 0x2004088848d105d 0x165c35684c50a2e 0xe40858bbf01e6 0x27040e489568347) (w 0x68c1918cf70e3a 0xc04096810b177e 0x32fc4ab41a380e2 0x49441741b19382))))) (q (q (q (q (w 0x2efc07985970a2e 0x68c18080390216 0x27042078956824b 0x494191871d0393) (w 0x496096810b0346 0x2004386848d0221 0x68e2cb84c50a2e 0x17ac40385c90889)) (q (w 0x168c1e686670cde 0x42c4e083f30c0a 0x20b453a88370f0a 0x1d5438e88350fa2) (w 0x61c35b82930646 0xe640d18283063e 0x3cc0858bbf0d5e 0x4b401c8301024a))) (q (q (w 0xb72092c1250632 0x4740e785c511ea 0x84c45b80f71312 0xe42cb8517109a) (w 0x42c5df81ff030e 0x47638e869b01e6 0x45c4ab41a380e2 0xd3c59241178216)) (q (w 0x170c05e868d08da 0x9a0e7c6ab0e16 0xa8441689ed07ea 0x20dc3d48b13141a) (w 0x32cc45b402799ee 0x15e40e781c303e6 0x6c0568187004e 0x1cfc08b85290ab6)))) (q (q (q (w 0xb4c41b87a90ebe 0x3cc109895719ee 0xe40858bbf001e 0x4b40d18323024a) (w 0x9e038871d0d36 0xe1c039800304a5 0x32bc5d3886f003a 0x15e425688d30f3e)) (q (w 0x14bc6528547145a 0x255c4e4869b177e 0x6c12380f30216 0x2efc08b85290ab6) (w 0x1e143d480f30216 0x1d5441689ed106e 0x47438e83230d6e 0x18640928039025a))) (q (q (w 0xc9c27640ad804e 0x131428b88010a2a 0x45e355800f0b2e 0x10208ec4990549) (w 0x2efc01c8125022e 0x61c07980270216 0x6a020c0ad064a 0x41a0d1c5290ab6)) (q (w 0x1c9443788b7013a 0xe7c1ce88d306e6 0x70c02081a313de 0x3c4ab829702aa) (w 0x4b4192818700ea 0x2b408b8323004e 0x42c5df8039024a 0x474385402781e6)))))) (q (q (q (q (q (w 0x9a020c1c30b86 0x329c09c40278e3a 0x2b62628517144e 0x3cc5f2804102a5) (w 0x317c27e40418732 0x167c469874d0002 0x3cc4e480410af2 0x2e3c22f83050216)) (q (w 0x1e143af80750d36 0x1f4441689ed106e 0x186438e8755106a 0x61c35585e50506) (w 0x2b4191812d063e 0x9c09283990346 0x3cc0858bbf0072 0x2312000c0270632))) (q (q (w 0x54442402783e6 0x1645e94015911a 0x3c400d40398c0e 0x14ac2e040418302) (w 0x1642cd819480b3 0x3a40a5805983ea 0x42c5df800101e6 0x18241c0815081e3)) (q (w 0x10dc68589fb1382 0x352c4ce828312ae 0x1c742cb86ad0f82 0x4085814b030e) (w 0x7dc0f981c30d36 0x842083c0f301e2 0x234c45b86330c12 0x3c08581870e3a)))) (q (q (q (w 0x3c40fb81e703e6 0x41c08bc0f30002 0x476037883e820f 0x18646a5899d10de) (w 0x70c08581870e3a 0x3c40fc81f703e6 0x2efc08b80f3020e 0x4ac28640f18216)) (q (w 0x18241a084050286 0xa0c21b8d0b1382 0x7cc0f388b701f2 0x147c074899d0386) (w 0x52c0c3871d0b2e 0x3c4192800101e6 0x472083c10b170e 0x7e445b886f01f2))) (q (q (w 0x3a44ce81c303e6 0x52c0c3871d0c32 0x42c07883250002 0x42c5df80f3020e) (w 0x41e078807081f3 0x8341168bdb1381 0x1bc3088957183e 0x18644378ba70632)) (q (w 0xc9408581870e3a 0x41c00080f901e2 0x16407981f90386 0x2efc00080f901e6) (w 0x1b44d040018216 0xea409f85fa80db 0x311c28540f18b52 0x1c2c386868d027a))))) (q (q (q (q (w 0x2dc00d40f38d5a 0x12e02580d7013e 0x2de25684a70035 0x4c45e940d78096) (w 0x165c48a81bf0d1a 0x16a407940f98d5a 0x95c06140f3873e 0x30e38583b90db2)) (q (w 0x15a083c3e10b95 0x3c36888330372 0x42e0dc81d880af 0x17cc14c846f0961) (w 0x1c1208bc09d01b2 0x27942ff86030822 0x1b6036888a823b 0x824266812b0791))) (q (q (w 0xd0420280a91736 0x5ec09440a98a3e 0x6c0d280850dae 0x33e256809d019e) (w 0x1cb2054c2810151 0xada003c77b000e 0x8ec1d580b9050a 0xda401640b98cb6)) (q (w 0x7a461a402d83f2 0x1b342088020824b 0x6c36b801b192a 0x88404381068253) (w 0x10fc32d821a820f 0x26cc1fe86210b9a 0x102095c6ad07b6 0x16ca020c1f3061e)))) (q (q (q (w 0x214010412d85a6 0x13440f407b80f6 0xb7c64f404d80a6 0x21600780b480a7) (w 0x221a098c549133d 0x27c1244025804a 0x1b442348120827b 0x36c010413f9056)) (q (w 0x50e007813e81b7 0x4fe007813f133d 0x52e446860d1109 0xd340d983290135) (w 0x45608a851c8137 0x146c5888ca70135 0x26e353803b098a 0x243c320859509ad))) (q (q (w 0x35c04c802082f7 0x26603d81f10be6 0x26406c809f0035 0x1ee03d81f10546) (w 0x145c51380a109d9 0x2662b8899b098a 0x28632088910135 0x169c0df8507092d)) (q (w 0x6c15382a9012e 0xe6c32283b906ce 0x2f9c11481dd0de6 0x260a04bc00f06ea) (w 0x2534116882704de 0xec4d789930642 0x1c6c06bc1031116 0x1c6c06941878142))))))) (q (q (q (q (q (q (w 0x159c4ca4187830e 0x29c444341959382 0x6fe1ab82ee8367 0xd9c5ec83811831) (w 0xdd443881ef06d2 0x74c0c141cf801e 0x270a0c1c075039e 0x9cc4ac8183045a)) (q (w 0x263c114832104d2 0xec41381430262 0xb5c4ac4131801e 0x4fc07f81308307) (w 0x92098c1030142 0x4c444b8c7f0136 0x19042d08390804b 0x4844114131921e))) (q (q (w 0x3c320890f07c6 0x263403a805c8243 0xb4c58b80ff0ace 0x2244138195045a) (w 0x40c01d81210642 0x6cc09888968113 0x3c0c380250112 0x26c6128092804b)) (q (w 0x944dc80d70a36 0x22615f8025830e 0x274a015c02b07ad 0x9404480b5816a) (w 0x7bc2404089801e 0x1ac43f340d786e2 0x940448a4c8243 0xd4c1c38a58804b)))) (q (q (q (w 0x113c27b816d13f2 0x13dc1ab816c8113 0x2552044c44f0112 0x2d34098c00d006a) (w 0xe8a0c3c025027f 0x274a0cac58f0b2a 0xf442134187830e 0x274404c88b48367)) (q (w 0x1d1a04cc0250262 0x1f8c25982ff08de 0x6e44e7839f0d16 0x2dac1f88088839f) (w 0x74e16981cb0e26 0xe7c0e78bd501f1 0x3e60dc82a301d2 0x23444368a9503a5))) (q (q (w 0x6e408f80f90546 0x27444b989c5137e 0x3a44c584990262 0x12cc236857e81f3) (w 0xdc410b811d019e 0x544014839f04ae 0x3e42e6827b08c2 0x3fc0f980e90b2e)) (q (w 0xa0c4aa88931336 0x15b4067c00f0d5a 0x170428b899b0ac2 0x165c04c81f319e2) (w 0x9409889d1030e 0x1e0c3e782ea823b 0x1a2c54284b2823f 0x25541cc80b10fc6))))) (q (q (q (q (w 0xa4c0dc80f90546 0x91a07cc0e90b2e 0x60412340f181e2 0x165c678886d0546) (w 0xddc64d811e82a3 0x72c0ab86e30eb6 0x3c446881510582 0x15842b680f90b9a)) (q (w 0x1d430d899b01fe 0x170424c898b0a2e 0x2640f98cf101d2 0x4740c386ad0b2e) (w 0x9409889d11126 0x64a07cc1030133 0x4762de841d06a2 0x1a2c2f0820d00cd))) (q (q (w 0x6bc376846d069e 0x282c03a86450b8e 0x6c01a800d128e 0xec290811d0b2a) (w 0x10645b64067849a 0x352c45181c500ce 0x1a9c360887f0136 0x93408e85991182)) (q (w 0xd4006803b0a42 0x19c0f9867a80cf 0x93408e85950036 0x267a033c5210076) (w 0x1c5445c411d8e2a 0x26c2fa811d0ae2 0x26407c806703f6 0x1c5446a409b804a)))) (q (q (q (w 0x21c40e9895882a3 0x1c544e189cd131e 0x158411f80ff02a2 0x4741908bad000a) (w 0x11b422f88d70c82 0x166400d849906a2 0xe5c4b285c716f2 0x7ec04d81f3109a)) (q (w 0x17d4290803b00ce 0x9601280f90132 0x2d204cc00f02f5 0x3c4e8809b8e36) (w 0x131408a40b5936a 0x159c2b5899b116a 0x52427a89b5016a 0x7fc5c640b5804a))) (q (q (w 0x2d407cc28713a2 0x4c50040b5804a 0xcc405a40138122 0x3c04d4025804a) (w 0x26e4da8119136a 0x2d625f84bd07ed 0x4561a983570f11 0x171a0a8c6ad1465)) (q (w 0x7e428b88f50546 0x3dc574808a82f7 0x34bc11c818786b2 0x274c4368a95145a) (w 0x224c28b871502f6 0x22d404d813113a2 0x31943be82368327 0x226c0d982010e66)))))) (q (q (q (q (q (w 0x204c3f4866b0cda 0x12fc3d187590f9a 0x10243ce84230cfa 0x2714169820b0862) (w 0xd6407b869f12e6 0x64c4cd828312aa 0x27444498025116a 0x64e4c5809b0262)) (q (w 0x6be4368a951ad5 0x3140dc800b0251 0x1aec15184ad02fe 0x2e03080d904da) (w 0x27da062c5171099 0x10241a780c30702 0x3c07f82d30eb2 0x12f40678cf08253))) (q (q (w 0x108c3f4864309ba 0x1a7c012808b0f3a 0x25542cb813113a2 0x266c07f809b0506) (w 0x27400540cf9126 0x29e40d781530396 0xe741cf825711a2 0xd3c06183810052)) (q (w 0x266c07f8129019e 0x165c1418955018a 0x7cc38a89d30d5a 0x1a7c44980250326) (w 0x3c04d813113a2 0x61c05689548017 0x3c442688b51a5e 0x5ec4e9886d0b2e)))) (q (q (q (w 0x4c44e885170e2a 0x224c4c580750136 0x1b9416086708053 0xb4204837710da) (w 0x5ac38287590eb6 0x1b640a08b590c9e 0x6045ad85fb0e1a 0x165c07882470732)) (q (w 0x266c07f871513a6 0x262c005861b0052 0x4c44e88893004a 0x42a005c00f0136) (w 0x1c544e985970152 0x2c28f813113a2 0x11a014c00f0136 0x3c564402d801e))) (q (q (w 0x2a6007833e808f 0x115a056c00f06d1 0x3c19340c3801e 0x33e0078346818b) (w 0x93a06fc00f01bd 0x3c05e410b801e 0x3e0078026817b 0x942013c06f1ad5)) (q (w 0x1e0c17981bf1b1e 0x183c3ac875b14d2 0x844df801f004e 0x1ee46188d15080a) (w 0xb04037818712aa 0x7e445a886d06b2 0x3a446881c303e6 0x1c544e9859701e2))))) (q (q (q (q (w 0x147c4cd80ff0052 0x25cc4e2800b0652 0x4c44e8869f1126 0x7cc1be400b8136) (w 0x1c8402b89d0803f 0x2c07c815b136a 0x26d40ad81190bf2 0x40c005c00b01f2)) (q (w 0x25e29080968053 0x2fda04dca9b09b5 0x28e43e784dd016a 0x1d404d87590eb6) (w 0x2d63d48cbe8137 0x1f4c3f583cb17ed 0xc844a68b1f016a 0xec4d789b10136))) (q (q (w 0x2d02078c6a101fe 0x106c11785f1159a 0x3e624d84db0402 0x3e43f580b50289) (w 0x26c411f80f10cde 0x1a844c1888b01fe 0x26bc328851b1326 0x3c601d85210e36)) (q (w 0x235445c80970e79 0x26c0ab81cd03a2 0x3fc03a849f0d42 0x26e44e6898f133e) (w 0x8fc07888971386 0x146c01d80250052 0x2a3a04bc00b0a42 0x146c58b40f185a6)))) (q (q (q (w 0x46639089c081f3 0x1af438685ab0cc5 0x172094c5a9073e 0x3fc02ec2d3045a) (w 0x1eb404d816a8283 0x1d427a849f0282 0x1a8407f803b0232 0xec11f8ac101f2)) (q (w 0x734078409b8286 0x2cdc19088c7128e 0x2632078c0ff0d42 0x25fc07880f98e42) (w 0x26e28d809b110a 0x26bc190805d1299 0x56e19d81198076 0x222c4c1899300ea))) (q (q (w 0x148404b80290136 0xa600580250a36 0x2c35381050d81 0x1d402e40978052) (w 0x1c6c19089c312b2 0xec050844b01fe 0x1744ab409b8286 0xec39089c10642)) (q (w 0x32fc460405d80ea 0x1d7c5e681cd119e 0x1f4c09c81370f52 0x27ac1dd840d0186) (w 0x13bc1e68c4b1246 0x67402e80eb0382 0xec11f84c50e7a 0x26c39e405d893e)))))))) (q (q (q (q (q (w 0x233c0a088c08143 0x30e03a81cd1192 0x1d5c39089f30361 0x30e03a80c302ae) (w 0x3cc06180ff162d 0x26c01d80a10642 0x225a02ec09b00ba 0x17401d871b00ae)) (q (w 0x2c04b805d1582 0x3c44bf40578052 0x1c6c4c7819d012a 0x2214014800b0076) (w 0x15e02b80f900ae 0x37a02ec3a10231 0x17427686f9032a 0x15c0148075098a))) (q (q (w 0x222a02ec0970016 0x2c02b805d0132 0x1fac40c818e80bb 0x51435080b5045a) (w 0x26e44c986510676 0x25601d823f135e 0x17404a80670015 0x2c0128057012e)) (q (w 0x267c0a08958804b 0xec1908b7d0e2a 0x15c01283eb00ea 0x9602e800b012e) (w 0xc8443f80ab01a5 0xa401288971116 0x2042012c00b00ae 0x263c19089470156)))) (q (q (q (w 0x15c01480251306 0x56c4c940258016 0x22bc07b811880bb 0x9444580750126) (w 0x2c02b8029012e 0x2c445807500ba 0x16c4c1809700ae 0x2c0148057004a)) (q (w 0x94198800a804b 0x26a2005c00b104e 0x26d2012c00b01ea 0x274c0128029827e) (w 0x21b454a8d20804b 0x27440228a7e80af 0x20f202dc00b008b 0x26a202ec899006e))) (q (q (w 0x24e005806788a6 0x2a204ac0370b8d 0x2f404bc70d0cb6 0x17204cc6ab03e6) (w 0x2a546b7409b8d1a 0x6943ae809d10da 0x23441b887a701d6 0xe7c4f78a0d015e)) (q (w 0xb4c4ef40a18702 0x2aac011871e8157 0x1e8c3d38a690eba 0x4ec4a082f6816b) (w 0x2fac0b7868f08da 0x2f61cc81a30d56 0xe042e1855b016d 0x5b40578a950386))))) (q (q (w 0xb4c34f80f703c2 0x34e01b81a28187 0x22d40f9884d0142 0x6ea061c69f0186) (w 0x19421040df81ee 0x2a7c09680070056 0x1d7c39f87cf00d6 0x1d443de87f50fe2)) (q (w 0x1fdc3fd87f909fa 0x35442b983ef0936 0xc2c506801d0542 0x37c169869f016a) (w 0xf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121),(1,6287809437951800097018229366759442),(2,1491011),(3,51427341023889321711750488941684686301388436341564277267552788505),(4,9150598488138068394000),(5,14429388853),(6,16980385847),(7,1013414381575585949),(8,117112150016204),(9,296759457900529736129366005570771702808617),(10,59487618260805784150692458093424746520),(11,1135044009858662472),(12,631416521322206814367086944308),(13,14631420108),(14,1396148323769294879),(15,9150598488687086116984),(16,9798992004),(17,93097618809454420990042117),(18,139654620708917),(19,10330361345906179211281),(20,136347965653088),(22,12483674284),(23,8486515703133859586168),(24,8227639708527095914504),(25,972894627769163909),(26,16980385975),(27,1013429227465842808),(28,42374132427735974264598646201544917127),(29,2040039),(30,562197647966791730944219014152751562432537),(31,136903559659545),(32,9408852906267567693969),(34,1117010368821952632),(35,140204578291884),(36,16710942744),(37,539804727765020336780639010951),(38,554659404659050867546607722631),(39,51513832128340463358948483600830767129),(40,136354475982968),(41,75566940564445563377115189),(42,7047178686702863949844),(43,693321382779975274755147374612),(44,1148541614333436064),(45,1117003216828956725),(46,74961702832842008979685496),(47,40878446666613352337753491002952319111),(49,9408879927867479810249),(51,136353804157048),(52,5050815193622252935072953691086873),(53,1261048031395127301),(54,123159664394264),(56,426024),(59,2072663),(60,140195182403647),(61,5030594720616243816319274286252072),(63,8322211925),(64,3434472669206327475006964134113043764199104516),(66,17114833111),(68,1393940869587135592970714540116970626217091078),(69,11363757332347545362452),(70,9150490359409638965264),(71,103372308125991633848950878),(72,7379346223155702169641),(73,136347764326453),(74,8301994214252896059512),(75,9408879931164336824477),(76,77077544409626638401380392),(77,75869245779308317872078968),(80,2843682606155214252547021376501979237017100313),(81,7563885733033251340421),(83,631419546256495281921452195974),(84,12685000861),(85,767560909431238124700281700382),(86,12483698833),(87,4279923881266553200660),(88,140204511576247),(89,631424381738367772259096199288),(91,123709689569425),(92,9408879905323732836392),(93,1117009819066105908),(94,77077544409621690129309853),(95,9187437925937764016169),(96,131401304367238),(97,23295447951824179131691723367874739191344638894105),(98,959376132037197876),(100,9335065928321380835381),(101,138550679707702),(102,5030547669827696657812613565153400),(103,9408623198495705374772),(104,515045321926098099812703469702),(105,77077544409623891166085240),(106,11363757363134139375636),(107,95118293155985),(109,8993669139),(110,15975249690491451768851),(111,37781145719973125499887641),(112,53198639737299335484858408),(113,16711606324),(115,983027758150590121552694681609),(116,1148541614467653792),(118,8523538517),(124,138551887667272),(126,16643792983),(128,9408839371277886283926),(129,2039848),(131,7416298264146329247796),(132,15385404271435524489269),(133,70125667490469417988948020),(134,86321663205428),(136,631418941572179510276503748808),(137,9150292209824074612856),(138,14610384314609596538926),(139,37222440829417028666069541997725753480),(141,86321663098932),(142,139652204830804),(143,578520902354251256326222122609544324784136),(144,8523395679382683246727),(145,954848893110493205),(146,7564011833272793464977),(147,4612122897831369613337),(148,9408875423714405245078),(149,631419243471588511509235810345),(151,117108525670452),(152,139104865755256),(153,138552827191382),(158,62871706505693199774842920),(162,136904230830134),(165,1035937875659399192),(166,140203706269857),(168,140204511518879),(180,129660504112334830194294803),(181,10330559527381406916633),(183,140202833739935),(184,12684861492),(185,93092933377028929721114644),(186,1135043459835043960),(187,9150598488138068492316),(190,981897982155620454),(192,140202833830071),(193,1139510769739022364),(194,28412044404934395033804826),(195,37780961243513644143288328),(197,1004404982089474194),(200,138002468020357),(204,16980582614),(205,139654889177185),(209,1148544913673650366),(211,1531271707766267929),(214,1148541614534402193),(218,7564070381167729320071),(219,51177002005960281370007534318399832068),(223,11363757328498583478292),(227,462804790350056340991316879557594156417028),(228,76170812957718852141654057),(234,2150173128771892709854917366718489),(235,140204444491995),(241,63774305364410848197681169),(242,487340843973626727049307558276380521299974),(245,12013690932),(254,169878237888550),(259,9408852904619508138104),(268,9408947490107824922790),(270,11611185204),(272,11074052148),(277,7859159739551926329478),(287,126457259827241),(288,139654889996384),(289,120410818641989),(290,797232803100098601),(291,1116992773346992169),(293,1531274456680013844),(298,846774597487591476),(301,15637815336),(302,11879702568),(304,11879456808),(306,5030347102985424046648136118247444),(307,1261054627659587589),(309,1121513419298119876),(312,124257968726189),(318,812163626551371781150496833561),(320,128108608430120),(321,1499176),(325,12013707316),(328,8560307171478016008233),(329,1117020816129196073),(337,9150598490336890331256),(341,153941627314184),(343,1013427027301343385),(349,123709554925663),(351,136354475270264),(368,1135011021691519029),(369,1126003273486491802),(371,17114832948),(381,981888633018662964),(393,103372566542563545832939602),(396,1499188),(402,1253428),(405,1540287703248609331),(412,136347495350324),(413,8264825944947502260245),(424,123709689569481),(429,614086269754220194849996669080),(437,855779047694802996),(441,1261030437732687889),(450,1017926228882333748),(458,9076811514592278274183),(466,11363757328498918924313),(483,136353804124257),(487,1148541615004549255),(495,779210707002622092),(498,8560329705973458854023),(501,138555176222816),(509,468430991934283783),(512,31133049971391630768676889),(515,12101528030949210136644),(519,463918595274367017),(521,963883583378350214),(527,1148541614736212121),(533,16711860310),(534,9408960997608440193181),(536,4612068869479248314397),(537,14362280022),(557,1135034664614502596),(565,8301971678658546483336),(615,1148541610709139598),(625,1148545463831945391),(642,10920940888539839799313),(648,1148554809278275744),(650,9408852906269715611783),(660,1148544913673674942),(666,252559716987521837668862312452),(670,67103463518288104782012558),(675,123709354016921),(678,1013431976244912329),(683,74959046177398833338679416),(685,1148544913673773246),(695,3837386685926659776553),(698,1261048030589820948),(702,1860034479557951543),(705,33551491928950896100589612),(735,26297272838395678129823769),(744,1148548761964232863),(747,3800421132487614677033),(759,31435871731111196889595942),(795,139103657705574),(811,32039854985043498058162180),(817,131407076245678),(832,3062407236757427003399),(852,136904298799287),(862,9408839372927153725590),(877,1139528367697264668),(880,1013428677173125273),(893,9408965504507206557855),(894,1148538315798208669),(902,140203706269886),(903,116554742816852),(914,1261024940040331272),(926,17047715937),(927,3547445),(930,9150287705672744869909),(934,188022595969055),(942,3514649),(943,3547417),(946,3837386685926659776550),(949,402911604467305548626650698080924291088388),(961,3481897),(962,3547433),(963,1062187616466726703637194809364),(965,770033767195376958761001492500),(972,89464311009554755215458329),(976,22065183851956492959006745),(980,3547447),(981,1261061226876837905),(985,8560307180278673342613),(994,136902620020760),(995,8523409190731657134287),(999,3481929),(1003,15385134060406556999730),(1009,140201759989950),(1010,3468379744108645072934),(1012,3514709),(1014,35062649212482430412857364),(1017,136903559659574),(1024,9076811516241478590662),(1026,9408956494009484279928),(1031,118761551667348),(1034,3481959),(1038,1135044011872657609),(1054,1117012568181407864),(1062,123709958062237),(1066,10330604557878645956628),(1100,981903480318476494),(1102,37782510923167361879416857),(1119,1059714759403766806360669536276),(1131,900803498021822473),(1135,262469585601321000657746305049),(1137,3394583752916427022356),(1153,17614360247766570382570033666983141396),(1155,3468379745756368805908),(1158,9076816015442857910427),(1169,99135754491495030840434713),(1177,5903665251751614898316),(1179,138552828133500),(1180,2039860),(1182,4564076999278840030557088864608281),(1198,1035942826683719814),(1202,123709555335328),(1204,1116994974048518160),(1207,28412966809681629091602440),(1210,1116972980930379896),(1246,614086269754220194847312248977),(1261,188022797295701),(1264,3468379737510031597588),(1270,3383639),(1271,17114325164),(1273,3383607),(1276,2287643992258695602196),(1277,3136225745947647541273),(1279,140203706269907),(1280,65892360838755939798630540),(1282,28412966863747914834059281),(1284,138003206545556),(1286,170428463505461),(1293,77077212197062438848536726),(1297,1116981226327769118),(1298,10268639272),(1302,140202833805471),(1308,3416405),(1309,8560262144832222838920),(1313,16711122996),(1315,8053391384),(1321,9150233644879191466009),(1322,309520071806429697715292282900),(1324,262470492037476332793191841836),(1332,3416373),(1335,4612077878327770497053),(1338,3383655),(1340,287229897544285106193853259796),(1343,1139547059529613432),(1354,9150485859658302169097),(1360,28412966877248819520938009),(1365,3514711),(1366,16710549528),(1372,127549993164837),(1373,31433842382078812268691464),(1376,138548666441752),(1406,2433305),(1411,35062243352584859074895892),(1418,139651399295048),(1421,7674638256168252850185),(1433,12544348966810663755796),(1442,15237506058024617959494),(1444,139650191564854),(1448,6936754982421794029713),(1451,9076811514592278274246),(1454,4280068014048962846740),(1457,136903425425462),(1471,9076870067985173766183),(1474,3800421137435417001991),(1483,1067476821242126496),(1489,71939277553794800009076881),(1490,108202698242201285109932073),(1493,900799095143538729),(1505,139654687866904),(1508,62871559003799854209179781),(1514,9150553421901131186296),(1518,12101960385859286540296),(1524,1148541613930782880),(1525,1148555360443572383),(1529,123709555343513),(1537,118761551200403),(1551,31433842382079912250122248),(1552,28412966764657727915630612),(1554,140204444418249),(1562,7564011834922329342097),(1568,1148538315999994054),(1573,119861063303365),(1579,108202919607636519172038694),(1587,3468379739159299039239),(1597,232759023736076106535358636052),(1599,17114833053),(1604,15237474527328594223145),(1615,1126035162276708530),(1616,136905708208329),(1618,123709958062233),(1625,1261037034869596185),(1629,972894630990553221),(1630,28412966877258715125587993),(1631,1396172513025105961),(1636,62870046294216368882516103),(1656,123709957996701),(1663,1261037034802487321),(1666,16040902799),(1668,3468379745758382317621),(1670,124833028351989302738477094),(1677,17047683169),(1718,1396172513494884393),(1719,1261024939771830280),(1740,10367565622565296332870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2611504 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x181c12d865b001d 0x14d40218413014e 0x22c1c380ef009e 0x1724506801d00d6) (w 0x1ea43af873f044a 0x1fd43f787e50fae 0x1c3a680a10a96 0x117c06f88b503e6)) (q (w 0x167c2cd880511a2 0x255416980c30af2 0x262c4d489c512e6 0x26fc355869f0016) (w 0x2c2003c4d3136a 0x14a40c085790136 0x3f44da89bf0732 0x28b200ec00b1352))) (q (q (w 0x31ec468402b806e 0x2c4d480f70056 0x21b401b80408057 0x2c4d48c210396) (w 0x10e01b880e8083 0x319c0aa8afd0ed5 0x3ac021404f80ea 0x22d405e88d10082)) (q (w 0x68c00e802b8056 0x26fc44980070732 0x26d437386df004a 0x1e00589a901fa) (w 0x15e40e58cbd04c9 0x7cc0d685c110da 0x15c451688b511a2 0x1c4cd854301fe)))) (q (q (q (w 0x26a407e86e7136a 0x24c449800b1316 0x11d441e4007804a 0x1c440548659034a) (w 0x1aac2798a090df6 0x1060ee86fd073e 0x286c32c804d0455 0x45c023802d0e22)) (q (w 0x83413080b900c2 0x1aac17a857502a6 0x1360ee839f05a6 0x21b402680eb0081) (w 0x1e9c534875d0f56 0x160446880ab0f46 0x1bd44e289b50a8a 0x2554012869f1316))) (q (q (w 0xd3c00589a91126 0x24c1ac88b506ae 0x131c02940418af2 0x21b405b80d70dae) (w 0x27bc4fc88d10396 0x1aac04c8381073e 0xf2026ccf112aa 0x15d43ac875714d2)) (q (w 0x2c4d489c5009a 0x1d746b7403d92aa 0x2743d3886d152a 0xe7c4f78a0d11a2) (w 0x69423881a30702 0x7cc678803d01d6 0x262c01285790082 0xd4c1a7889312aa))))) (q (q (q (q (w 0x1060498359116a 0xc426083ef0111 0x2a540e58a0518ce 0x262c4e2897310da) (w 0x234400589a912aa 0xc6402845f0b3e 0x43c123826100f5 0x16444028031186a)) (q (w 0x1360f980251126 0x234404e8a530309 0x68c1c0839f13de 0x67c0d2816708e2) (w 0x13401e8cf101d6 0x6ac45f403d83e6 0x237c3c38b5d160e 0x1364cd80ff0976))) (q (q (w 0xbb461a8a53009d 0x13e07580fb01de 0x224c2bc80410185 0x26d44df8093004a) (w 0x255400589a901fa 0x7e415180948083 0x30c2c888050062 0xc64498955004a)) (q (w 0xd641a9803d1169 0x940208031069e 0x26d44df80931316 0x224c4aa82d301fa) (w 0x2554026800b1352 0x1bd44d489c512e6 0x1a7c449800b004a 0x26fa018c0070126)))) (q (q (q (w 0xae44980250056 0xdc6258b970bc1 0x1d455d820d0b9a 0x234415c804f1316) (w 0x22d40f980bd0772 0x74015834f06b2 0x262c4b982830c36 0x14a40c083051126)) (q (w 0x944df83990346 0x2c4d480fd136a 0x1d7c0b58282803b 0x266c07f824b0fd6) (w 0x26a40038031003a 0x24c449800b1316 0x3840cb82e0800f 0x3940a383b904fa))) (q (q (w 0x133c0de825d0f96 0x193c6828663168a 0xe7c0b785d10fc6 0x24c36e88d11446) (w 0x103c30683f30bca 0x1c4c5889312aa 0x944da800b1352 0xee413084b2803b)) (q (w 0x3f400e402b8fc6 0xa8a018c00b1352 0x9f420380eb0486 0x2d143ca87cb0116) (w 0x28424c870d0c9e 0x37c45a81f30b86 0x262c30683f30d3e 0x109201bc00b1352)))))) (q (q (q (q (q (w 0x1e9c3e58aab01ce 0xac1c08a0d0afa 0x7cc2e1845f093a 0xd5c08a88b514b2) (w 0xdc1a7835906a6 0x15e401885850b12 0x24c01289c512e6 0xfcc3b28231081e)) (q (w 0x1c4c5860d1126 0x26a407e89b512aa 0x167c00e402b8016 0x3f44da802511a2) (w 0x201200ec00b1352 0x3ac00e80370086 0x7bc1dc834f0116 0x9f41c088b504c2))) (q (q (w 0x1cfc3e78a0d074a 0x23c3fa87f10f52 0x9407e89b50056 0xfcc20782d30126) (w 0x1834449800b1352 0x764aa80071316 0x3fc2df86e70fd9 0x224c4aa801d1336)) (q (w 0x26a41f980930d3e 0x764c580070016 0x622015c00b00a1 0x288c26781bd026a) (w 0x1b640c085b111a2 0xc635783990e16 0x7e405b80ad1635 0x2d143ab8057029e)))) (q (q (q (w 0x22d407b8031038a 0x262c00589a907e6 0x1abc38586d90302 0xc61cc870d0c9e) (w 0xa8c3f1802f0965 0xc40f9884d0b86 0x1794449870d1a0a 0x6041cc898b0c1a)) (q (w 0x7401280070056 0x2dc01785c68063 0x1fc43e7827d03f2 0xc42bc8805011e) (w 0x1794449802b0302 0x183400589a907e6 0x9400e898b000e 0x266c20082828057))) (q (q (w 0x262c003801d0056 0x1e449800b1352 0x274444e81751335 0x7600589a912aa) (w 0x22d40d1835900a9 0x14ac426854d01d6 0x274434f8007040e 0x9400589a900ee)) (q (w 0x27ec0e588d08057 0x21b40d18381073e 0x1c67889bd0952 0x10c445a81f3004a) (w 0x12ec169807713a2 0x2c4d4802b1336 0xa04221402b9126 0x21b40c3806100de))))) (q (q (q (q (w 0x70c0f981f9116a 0xbe02c852b07b2 0x72c436808d0279 0x10c448388b50386) (w 0x266c07f84bb1542 0x20144688351005e 0xac2bc859f0b22 0x2554169801d136a)) (q (w 0x274400380251126 0x2c4d489bf00ee 0x1dc0ba8006803b 0xf1a015c00b1352) (w 0x192423c402f8016 0x21c0684031814a 0xb8c0bc809f12ea 0xc4023802d048a))) (q (q (w 0xf6c1f2800f0152 0x14a42e6862109c6 0xd440b783990346 0x22d40f982830302) (w 0x1dc4e88571001f 0x26d400e8025137e 0xac4cd8007005e 0xa42016c00b1352)) (q (w 0x3a018c0470322 0xc45f588d119fe 0x173431084e307b6 0x13743f5875f0506) (w 0x266c07f84bb005a 0xbc4da81a30056 0x274434f801d0732 0x26a44df80770d56)))) (q (q (q (w 0x1c01288930016 0x341429e8350801f 0x7cc2cf85d102de 0x16240d58088803b) (w 0x1cfc01181b6805b 0x6a43fa80dd0ebe 0x2344016890713b6 0x237c4818381003a)) (q (w 0x1a7c2f289c512e6 0x2e1444e89b501fe 0xb4c53788b50976 0x15b42b0800b1352) (w 0x3c02d802b1336 0x764498025000e 0x1d7c45f88551419 0x2d743f587e90f52))) (q (q (w 0x266c07f84bb09ba 0x16c34f801d0056 0x9437a8893138a 0x7600589a9000e) (w 0x2042c18c570cad 0x54c06a81bf09be 0x1cfc51c881504ce 0x1fd43f787f10ebe)) (q (w 0x183c678857913b6 0x22d40c0828306a2 0x15c42b68561136a 0x266c07f84bb0ace) (w 0x25cc022869f0056 0x1c20c8893138a 0x255400589a9001e 0x5ba011c025003a))))))) (q (q (q (q (q (q (w 0x11aa016c18106a2 0x1c3436c8d0512d2 0x21b42bc80610162 0x23441b98b5d02a6) (w 0x6041a88283005a 0x1fac3af802f136a 0x1a8407f84bb09ba 0xe64011802b1336)) (q (w 0x3c2f2801d12aa 0x224c00589a9000e 0xcac1794007804a 0x1d643ab8a6913da) (w 0x8b42f7400f82a6 0xeb45a8401d85a6 0x89c001402393de 0x1cc160825304a2))) (q (q (w 0x20c2ab40038c36 0xb651280068057 0x17042e3846d1009 0xa601780288063) (w 0x21b40d184ad0a8d 0x5a465f8003137e 0x1e6c3ce89f30f06 0x5cc1c083830f2a)) (q (w 0xb4c01bc9c5015e 0x14bc51688d10d3e 0x2c4d48955000e 0xb409889d106b2) (w 0x24201ec02f136a 0x14bc01680c70066 0xce01789b5000e 0xaa020c52f1949)))) (q (q (q (w 0x102015c52f1806 0x21b40198043079e 0xf407581650056 0x14bc01281f71316) (w 0xae003802f136a 0xc645a8031055d 0x14bc01281f70056 0xae003802f136a)) (q (w 0x8943e78bdd00bd 0x12ec4ed87e50fe2 0xcc2bc8ca48067 0x186c06380730942) (w 0x175c4df86ab0226 0x6b4436403d945a 0x26fc2e6803d008b 0xf60af81610bae))) (q (q (w 0x174405484950199 0xe7c26786bd0202 0x1e94506404d8b3e 0x14a432c8381023e) (w 0xeb404b404f8d56 0x33c42598471034a 0xc01980da80a3 0xe0c3fa87a90f0a)) (q (w 0x201468489db0146 0x128402780510af2 0x186c06380730582 0x175c4df85cd0d56) (w 0x7b401e804d11a2 0x9453788b5000e 0x262c01789b505a6 0x266c03f89c512aa))))) (q (q (q (q (w 0xb400589a90056 0x4941da80d88007 0x156c0d182a3013e 0x26fc001886d0046) (w 0x1c0f6803d0bae 0x9403f8a6f116a 0x255401789b505a6 0x26a44c5802b1336)) (q (w 0x4a001c02d0016 0x2fcc40284710146 0x12840278051083e 0x7b430d80c70582) (w 0x26d416985d7137e 0x262c00589a9005e 0x1c0b18061005a 0x17340018163008a))) (q (q (w 0xf402685d7137e 0x29bc45a81ed004a 0x2554169802d1316 0x26a4015899b00fe) (w 0x1c01789b50016 0x2c01b89a88007 0x1a7c169802d000e 0x26d409889d106b2)) (q (w 0x20140204013805e 0x234400980eb0086 0x26d4003852f145a 0x14bc018898b005e) (w 0xbc4da800703ee 0xc0ac80068027 0xc60ae8a2c8057 0x201423889331401)))) (q (q (q (w 0x574028841f0b8e 0xac027803103ee 0x21b403982c10942 0x175c4df85cd0c36) (w 0xb4c0168a6f116a 0x4c4cd800b1352 0x274c09889d112aa 0x26d4001898b0052)) (q (w 0x6b2015c007005e 0x29bc45a802b02ba 0xa44e980131336 0x2c4d4813113a2) (w 0xb4c01789b5000e 0x1a001c00312aa 0x3292001c003063e 0x1b8440240138a72))) (q (q (w 0x26d401285390026 0xe0018007005e 0x1e001800b0331 0x4e003873d0481) (w 0x4ca012cd991965 0x49c4e040298016 0x1e44fc402b911a 0x2b0407b802513c2)) (q (w 0xec015860d07e6 0x2b02012c0030662 0x4c01281d10662 0x32c00180070052) (w 0xc840014013800e 0x22da009c013004b 0x3e400380130e42 0x103c0814007800e)))))) (q (q (q (q (q (w 0x26840a2803b135e 0x1c001800b1306 0xc005842a800f 0xec00586368027) (w 0xc01d89c10006 0x4c03b819a8053 0x1dc00b8ca08057 0xac00186a30832)) (q (w 0x2f0a015c013000e 0x1c84015402d8e2a 0x27cc65f81028057 0xec4d78757005f) (w 0xfb43158a3a8063 0x40c298860f0ade 0xec4d7807f1326 0xe9401787948067))) (q (q (w 0xc40a980610066 0xec4d780f705a6 0x6641f5402f828a 0xbc45740318016) (w 0x1c015806d1342 0xc2003c0030016 0xc003802b8b62 0x32fc2ba8984805f)) (q (w 0x1e543ce89f30eba 0x1d400740318116 0x3dc0188947129e 0x1a7c001803b0026) (w 0xc017810306b2 0xa007c0030642 0x282438340318056 0x193c33e84ff0af2)))) (q (q (q (w 0x22c00a8ba501d6 0x1e9c53488151556 0x1a8c65f87a30f4a 0x14b452387151786) (w 0xfcc01d814b06b2 0x2c2198331110a 0x221a00ac0030092 0x21fc169801514de)) (q (w 0x2c21980030662 0xc84003800f0062 0x40c001400f8006 0x14dc40e8ca0802b) (w 0x22a019c6dd0063 0xde169822d03fa 0x253c4ca82d314dd 0x3b46128958807b))) (q (q (w 0x3dc01e80371292 0xcc01d83590a6e 0x1c546128bc28067 0x5400980330a6e) (w 0x1c00780250006 0xd4451400f805e 0x22a2012c6db0192 0x228c081840f0062)) (q (w 0xbe01d88b10642 0x40c48183211145 0x9401788ab0246 0x2c456833110e6) (w 0x2294001803b1162 0x1e003800f1166 0x60a007c70f1325 0x96207894d0e36))))) (q (q (q (q (w 0xc840128b151305 0x722012c18d18fe 0x1c012898d0642 0xec00a800b0856) (w 0x2fa012c0290006 0x14c400380299976 0x3c00a80250006 0x2c001842b00fe)) (q (w 0x96252801a801f 0x3e001802b001d 0x1c54007402b8e42 0x2c01589a0805f) (w 0x260c20781448063 0xa2019c03b135e 0x2c4d080330a62 0xc00380150056))) (q (q (w 0xd6015806c8067 0xcc001852d1099 0x2c01f4037800e 0x78c433403d8006) (w 0x10b40d68899119e 0x259401789c303ae 0x1c01d898503e6 0x14b401e80370af2)) (q (w 0x942017c0030066 0x263c0d688d71756 0x103c3d287830e2a 0xf4017822d197e) (w 0xcc003852d001e 0xc01d8015047e 0xc844a7402f8292 0x216201ec03b006f)))) (q (q (q (w 0x10b40d688c112de 0x2134190857912b2 0x1d41f987150a5a 0xc844a3403d807a) (w 0x1c00587f3007a 0xc00a8033001e 0xaec27f402f805e 0x20545558ba50cfa)) (q (w 0xfcc65f87a50f4e 0x1f1455680490a5a 0xbc219803b047e 0xcc001800b002a) (w 0xa400a402f800e 0xcc001852d005e 0x240c0a24029800e 0x26c44c9833b0206))) (q (q (w 0xc401589af12ce 0xa4001803b0292 0x2d8a015c00b006a 0xbe01d8995081e) (w 0xbc4bf85110239 0x2c4c881f3002a 0xa400780070006 0x75401b40298056)) (q (w 0xec2d889bb130a 0xa42008014805f 0xc403489468063 0xa400a8013005e) (w 0xc19080030056 0xcc400e887e805f 0x1f14190804907e6 0x2c11f802f0866)))))))) (q (q (q (q (q (q (w 0x2e00a80030076 0xec4a781f31279 0x4243d1401d8a6e 0x3fc25d8903197e) (w 0x14445a4402f800a 0x1aa400e802f03e6 0x54014800f000e 0x4c01580030016)) (q (w 0x7cc288802c8027 0x1c001800b0026 0x1742001c02b001e 0x40014007873e) (w 0x2e25580248007 0x2f24010807d0095 0xc192400f8016 0x30d401181a28027))) (q (q (w 0x452189d0802b 0x4c415f401d8006 0x274a011c001003a 0x740008023010a) (w 0x19a00ec0031272 0x40c011c01d0002 0x116c348826a804b 0x5c1ee862b0216)) (q (w 0x5e0018023131a 0x10ac00b80e30391 0x94011803b003a 0x7401181990006) (w 0x760008892802f 0x8e2be8b7f0619 0x7e409781710029 0x4c00e40158006)))) (q (q (q (w 0x7600180708027 0x2ca012c721002d 0x2574228848d029a 0x165c28a81111002) (w 0x179438a89d30d5a 0x145c26280bb002e 0x44d48025136a 0x3145ab40298006)) (q (w 0x1f1c02e84ed072a 0x145c01489bf0d62 0x26a42628025136a 0x5a014c0030002) (w 0x8943d0402b8e2a 0x12cc10c83810582 0x5467881a310da 0xac4e986ab100a))) (q (q (w 0x4bc01289b50086 0x4c014840f137e 0x405d898b003a 0xe7c06940158006) (w 0x7144da88d1145a 0x4464f402583a2 0x8c16886590e06 0x17340d183810612)) (q (w 0xc4a008c9f30d56 0x1744f7868d0972 0x114422a83e3070a 0x1c844f689b50022) (w 0x1aac01281550eae 0x5445a802b13a6 0xa420789bf0b9a 0x405d898b00ea))))) (q (q (q (q (w 0xc0098017003a 0x4600180010672 0x4200ac0031271 0x3432008c0031272) (w 0x31040be401793e6 0x26fc031812b080a 0x346c17389d08047 0x24e400080030e42)) (q (w 0xc08340258006 0xae03f842a8053 0xb603e80870041 0x100c5d182a9019d) (w 0x6d4664801b013a 0xc0ed8019005a 0x46c01480208037 0x76c00c800f0036))) (q (q (w 0x266a005c00b0006 0xc18c400f8002 0x6e00182548033 0xa2a010c00303d5) (w 0xc10e40298006 0xc60018220805f 0xe12019c00305f5 0xc1b540358006)) (q (w 0xee001810c806f 0x46a01ec00302e1 0x44da40038006 0x26a4207898a807f) (w 0x10e3d9801a8083 0x9400080151369 0x1a740f28b32808b 0xfac4e840498ae2)))) (q (q (q (w 0x94000800d0097 0x99c0e34045808a 0x13e00a89be809b 0x29fa022c7150089) (w 0x9a015c9370056 0x1d14436850515fa 0x524074801f03f2 0x28b4468401f93a6)) (q (w 0x8c116860f003e 0x44e9898b0a3e 0xfc00e8013001e 0x7e0088025008a) (w 0x19641ef809d00a1 0x1a3c385870713de 0x8e01e81f30036 0x1c34385865b008d))) (q (q (w 0x2ae42f6402793de 0x1f3c40a89230f32 0x1e94334866f0f06 0x8b430d8d6d0f42) (w 0x25a40e58c1e808f 0x1c2c1dc86d90572 0x26fc11680470702 0x1d430d84190526)) (q (w 0x1c0c2658694808f 0xd41dc817d0052 0x126449183cd04e2 0xf40f9865919e2) (w 0x165c01385cd0bca 0x27fc01c40298d5a 0x10443ad87cf0052 0xbc01180030556)))))) (q (q (q (q (q (w 0xf402385cd004e 0x1d430d841903e6 0xe46885970d5a 0x68c2e68035004d) (w 0x1241c083cd009e 0x15c43408a7911c6 0x29d40258b330d3a 0x1d643ab800d1472)) (q (w 0x22d43a281c50e4a 0x52400788d10006 0x4c00e801f00ea 0x274c2cb86ad138a) (w 0x94022803f0002 0x2f5426740038022 0x48401b81910182 0x10a006c0270346))) (q (q (w 0x4dc0de80310066 0xa4c0948d0517aa 0x1a3c345839f0022 0x1a3400681510dae) (w 0x544003839f03ce 0x274c35685970006 0x7400f84190002 0xe0128045007e)) (q (w 0xee41548be90cc5 0xf44df80410e1a 0xb6c026400d83e6 0x1f9422f87570fc2) (w 0x33c421785c0803f 0xbc2e686210bbe 0xd6c0f986ab004e 0x8e008814903e6)))) (q (q (q (w 0x5240bb874514a9 0x26a425d802b0d3a 0xec486818a8053 0x2404f81a50342) (w 0x276c3fa875f06e6 0x8e0118579100a 0x12bc04e802d01b1 0x6c00489690042)) (q (w 0x1e2c3c180eb0a0a 0x27bc6b6802f0f4a 0x271400283810726 0xf4015869d13a6) (w 0x26a4468802903e6 0x104307822d001e 0x44012803f0002 0xc009801d008a))) (q (q (w 0x2014644801e8037 0xfe400d800d0af2 0x183c207856f07f6 0xac00289bf045a) (w 0xa425d89d3138a 0x3c009801d11a2 0x9401f80011352 0x1600180450022)) (q (w 0x142e686ab0045 0x2344014803d03e6 0x44d489d3003a 0x4c0018025007e) (w 0x160088045001e 0x240bb853d0015 0x1dfc3f08505034e 0x79c3278d05002e))))) (q (q (w 0x183c0208007073e 0x7400789bf045a 0x142cf80131352 0xfc001800113a6) (w 0x1e0088025008a 0x68c2a183db0069 0x1aac516839f004e 0x142cf80070b9a)) (q (w 0xfc001800113a6 0x9400880130292 0x2552001c015008a 0x640018001002a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h44 h56 h59 h64 h92 h96 h110 h114 h120 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have good : Claims4 f s2611504 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3754,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R u1 Z847 1) 21),Z1797,Z2643⟩,⟨⟨Z177,Z3926,Z177,Z177⟩,(R u21 Z1082 21),(R u37 Z1972 37),(R u57 Z2928 57)⟩,⟨⟨Z477,Z4008,Z477,Z477⟩,Z1331,Z2198,Z3251⟩,⟨⟨Z663,Z4104,Z663,Z663⟩,Z1553,Z2389,Z3509⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u114 Z929 114),(R Z1840 u44 44),(R u114 Z2676 114)⟩,⟨⟨Z289,Z3944,Z289,Z289⟩,(R u21 Z1140 21),(R u56 Z2030 56),(R u57 Z2956 57)⟩,⟨⟨Z505,Z4028,Z505,Z505⟩,(R u96 (R u92 Z1427 92) 96),Z2255,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨(R Z721 u110 110),Z4124,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1592,Z2420,Z3572⟩⟩,⟨⟨⟨Z87,Z3872,Z87,Z87⟩,Z981,Z1869,Z2753⟩,⟨⟨(R Z349 u69 69),Z3965,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u56 Z1201 56),(R u57 Z2076 57),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z558,Z4049,Z558,Z558⟩,(R u85 Z1475 85),Z2271,Z3341⟩,⟨⟨Z776,Z4152,Z776,Z776⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2484 u110 110) u128 128),Z3642⟩⟩,⟨⟨⟨Z141,Z3907,Z141,Z141⟩,(R u21 Z1048 21),(R u37 Z1906 37),(R Z2853 u120 120)⟩,⟨⟨(R u65 Z437 65),Z3986,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1271 121),Z2142,(R u64 Z3162 64)⟩,⟨⟨(R u92 Z607 92),Z4082,(R u92 Z607 92),(R u92 Z607 92)⟩,(R u96 Z1529 96),Z2335,Z3446⟩,⟨(R u96 Z809 96),(R u114 Z1754 114),(R (R u114 Z2592 114) u122 122),Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3767,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z873 65) 85),Z1801,Z2647⟩,⟨⟨Z181,Z3930,Z181,Z181⟩,(R u85 Z1103 85),(R u101 Z1988 101),(R u121 Z2937 121)⟩,⟨⟨Z486,Z4014,Z486,Z486⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),Z2206,(R Z3259 u128 128)⟩,⟨⟨(R Z669 u69 69),Z4109,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1571,Z2400,Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3841,(R u1 Z44 1),(R u1 Z44 1)⟩,Z943,Z1845,Z2683⟩,⟨⟨(R Z297 u69 69),Z3949,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1159 85),Z2048,(R u121 Z3029 121)⟩,⟨⟨Z509,Z4033,Z509,Z509⟩,(R u92 Z1435 92),Z2259,Z3318⟩,⟨⟨Z727,Z4130,Z727,Z727⟩,Z1598,Z2427,Z3579⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,Z992,(R u37 Z1879 37),(R u114 Z2798 114)⟩,⟨⟨Z376,Z3970,Z376,Z376⟩,(R u96 Z1219 96),(R u121 Z2100 121),(R u57 Z3117 57)⟩,⟨⟨Z565,Z4054,Z565,Z565⟩,(R u85 Z1490 85),(R u37 Z2278 37),Z3399⟩,⟨⟨Z781,Z4158,Z781,Z781⟩,(R u101 (R u65 Z1703 65) 101),Z2488,Z3651⟩⟩,⟨⟨⟨Z155,Z3912,Z155,Z155⟩,(R u85 Z1060 85),(R u37 Z1912 37),(R u64 (R u56 Z2868 56) 64)⟩,⟨⟨(R u65 Z450 65),Z3993,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1282,Z2158,Z3183⟩,⟨⟨Z619,Z4086,Z619,Z619⟩,Z1536,Z2342,Z3469⟩,⟨Z814,(R u114 Z1758 114),Z2610,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,Z1811,Z2655⟩,⟨⟨Z190,Z3935,Z190,Z190⟩,(R u85 Z1109 85),(R u101 Z1998 101),(R u121 Z2942 121)⟩,⟨⟨Z495,Z4018,Z495,Z495⟩,(R u92 Z1372 92),Z2220,Z3263⟩,⟨⟨Z681,Z4114,Z681,Z681⟩,(R u96 Z1582 96),Z2411,Z3528⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,Z954,Z1856,(R Z2698 u120 120)⟩,⟨⟨(R Z326 u5 5),Z3954,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1169 85),(R Z2058 u120 120),(R u121 Z3039 121)⟩,⟨⟨Z545,Z4038,Z545,Z545⟩,(R u96 (R u92 Z1439 92) 96),Z2263,Z3323⟩,⟨⟨(R Z749 u11 11),Z4135,(R Z749 u11 11),(R Z749 u11 11)⟩,(R u96 (R u92 Z1637 92) 96),Z2435,Z3602⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3896,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1014 u28 28),(R u101 Z1889 101),(R u56 Z2811 56)⟩,⟨⟨Z401,Z3978,Z401,Z401⟩,Z1235,Z2112,(R u121 Z3132 121)⟩,⟨⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z4059,(R (R (R Z588 u11 11) u28 28) u44 44),(R (R (R Z588 u11 11) u28 28) u44 44)⟩,Z1506,(R u37 Z2290 37),Z3408⟩,⟨⟨Z790,Z4165,Z790,Z790⟩,Z1727,(R u114 Z2574 114),Z3658⟩⟩,⟨⟨⟨Z159,Z3917,Z159,Z159⟩,(R u85 Z1065 85),(R u101 Z1935 101),(R u56 Z2882 56)⟩,⟨⟨Z463,Z3997,Z463,Z463⟩,(R Z1310 u28 28),(R (R Z2168 u110 110) u122 122),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨(R Z642 u5 5),Z4093,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u96 Z1540 96),Z2348,Z3491⟩,⟨Z818,Z1771,(R Z2619 u59 59),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3792,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u114 Z924 114),Z1818,(R u56 Z2665 56)⟩,⟨⟨Z284,Z3940,Z284,Z284⟩,Z1128,Z2011,(R u57 Z2949 57)⟩,⟨⟨Z501,Z4023,Z501,Z501⟩,(R u96 (R u92 Z1421 92) 96),Z2251,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨Z709,Z4119,Z709,Z709⟩,(R u96 Z1586 96),Z2415,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,Z962,Z1865,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z334,Z3960,Z334,Z334⟩,Z1182,Z2064,(R (R (R Z3076 u28 28) u44 44) u59 59)⟩,⟨⟨Z554,Z4043,Z554,Z554⟩,(R u21 Z1456 21),Z2267,Z3331⟩,⟨⟨Z772,Z4140,Z772,Z772⟩,(R (R u96 Z1656 96) u128 128),Z2466,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3902,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1030 92),(R u101 Z1895 101),Z2849⟩,⟨⟨Z405,Z3982,Z405,Z405⟩,(R u57 Z1248 57),(R Z2138 u44 44),(R u121 Z3144 121)⟩,⟨⟨(R u92 Z594 92),Z4064,(R u92 Z594 92),(R u92 Z594 92)⟩,Z1519,(R u101 Z2320 101),Z3433⟩,⟨Z804,Z1749,(R u114 Z2586 114),Z3665⟩⟩,⟨⟨⟨Z172,Z3921,Z172,Z172⟩,Z1076,(R Z1957 u110 110),(R u57 Z2924 57)⟩,⟨⟨Z472,Z4003,Z472,Z472⟩,(R Z1314 u28 28),(R (R (R Z2193 u11 11) u44 44) u59 59),(R u64 Z3221 64)⟩,⟨⟨Z650,Z4100,Z650,Z650⟩,Z1544,Z2382,Z3500⟩,⟨(R u96 Z823 96),Z1782,Z2636,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 (R u1 Z849 1) 21),Z1798,Z2644⟩,⟨⟨Z178,Z3927,Z178,Z178⟩,(R u21 Z1083 21),(R u101 Z1985 101),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z478,Z4011,Z478,Z478⟩,(R Z1339 u122 122),Z2201,Z3252⟩,⟨⟨(R Z665 u69 69),Z4105,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1565,Z2394,Z3512⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,(R u1 Z38 1),(R u1 Z38 1)⟩,Z930,(R Z1842 u44 44),(R u114 Z2677 114)⟩,⟨⟨Z291,Z3945,Z291,Z291⟩,(R u21 Z1142 21),Z2042,(R u121 Z3026 121)⟩,⟨⟨Z506,Z4029,Z506,Z506⟩,(R u96 (R u92 Z1431 92) 96),Z2256,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨(R Z722 u110 110),Z4126,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1595,Z2424,Z3574⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,Z982,Z1870,(R u56 Z2767 56)⟩,⟨⟨(R Z350 u69 69),Z3967,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u96 Z1213 96),(R u57 Z2080 57),Z3105⟩,⟨⟨Z559,Z4051,Z559,Z559⟩,(R u85 Z1478 85),Z2273,Z3351⟩,⟨⟨Z777,Z4153,Z777,Z777⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2485 u110 110) u128 128),Z3644⟩⟩,⟨⟨⟨Z149,Z3908,Z149,Z149⟩,(R u21 Z1053 21),(R u37 Z1907 37),(R Z2855 u120 120)⟩,⟨⟨(R u65 Z441 65),Z3990,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1274 121),(R Z2143 u44 44),(R u64 Z3172 64)⟩,⟨⟨(R u92 Z611 92),Z4083,(R u92 Z611 92),(R u92 Z611 92)⟩,(R u96 Z1530 96),Z2336,Z3447⟩,⟨Z810,(R u114 Z1755 114),(R (R u114 Z2593 114) u122 122),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z875 65) 85),Z1808,(R u56 Z2652 56)⟩,⟨⟨Z182,Z3931,Z182,Z182⟩,(R u85 Z1106 85),(R u101 Z1995 101),(R u121 Z2939 121)⟩,⟨⟨Z489,Z4015,Z489,Z489⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),Z2217,(R Z3260 u128 128)⟩,⟨⟨(R Z670 u69 69),Z4111,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1572,Z2401,Z3522⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,Z944,Z1846,(R u114 Z2687 114)⟩,⟨⟨(R Z298 u69 69),Z3950,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1166 85),Z2050,(R u121 Z3036 121)⟩,⟨⟨Z511,Z4034,Z511,Z511⟩,(R u92 Z1436 92),Z2260,Z3319⟩,⟨⟨Z734,Z4131,Z734,Z734⟩,Z1599,Z2428,Z3589⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1010 u28 28),(R u37 Z1882 37),Z2799⟩,⟨⟨Z377,Z3971,Z377,Z377⟩,(R u96 Z1222 96),(R u121 Z2102 121),(R u57 Z3118 57)⟩,⟨⟨Z576,Z4055,Z576,Z576⟩,(R u85 Z1493 85),(R u37 Z2281 37),Z3401⟩,⟨⟨Z782,Z4159,Z782,Z782⟩,(R u101 (R u65 Z1704 65) 101),(R Z2511 u50 50),Z3652⟩⟩,⟨⟨⟨Z156,Z3913,Z156,Z156⟩,(R u85 Z1061 85),(R u37 Z1913 37),(R u64 (R u56 Z2870 56) 64)⟩,⟨⟨Z459,Z3994,Z459,Z459⟩,Z1288,(R (R Z2164 u110 110) u122 122),Z3193⟩,⟨⟨Z621,Z4089,Z621,Z621⟩,(R u96 Z1537 96),Z2345,Z3470⟩,⟨(R u96 Z815 96),Z1760,(R Z2615 u59 59),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z906 u50 50),Z1813,Z2656⟩,⟨⟨Z191,Z3937,Z191,Z191⟩,(R u85 Z1110 85),(R u101 Z1999 101),(R u121 Z2944 121)⟩,⟨⟨Z496,Z4020,Z496,Z496⟩,(R u92 Z1375 92),Z2221,(R u64 Z3265 64)⟩,⟨⟨Z684,Z4115,Z684,Z684⟩,(R u96 Z1583 96),Z2412,Z3559⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R u65 Z65 65),(R u65 Z65 65)⟩,Z956,Z1859,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z331,Z3955,Z331,Z331⟩,(R u85 Z1170 85),(R Z2060 u120 120),(R u121 Z3040 121)⟩,⟨⟨Z547,Z4039,Z547,Z547⟩,(R u92 Z1444 92),Z2264,Z3325⟩,⟨⟨Z751,Z4136,Z751,Z751⟩,(R u96 (R u92 Z1638 92) 96),(R u64 Z2438 64),Z3610⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3897,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1015 u28 28),(R u101 Z1890 101),(R u56 Z2812 56)⟩,⟨⟨Z402,Z3979,Z402,Z402⟩,(R u57 Z1239 57),Z2117,(R u121 Z3137 121)⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z4060,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,Z1507,(R u37 Z2291 37),Z3410⟩,⟨⟨Z795,Z4166,Z795,Z795⟩,Z1730,(R u114 Z2579 114),Z3660⟩⟩,⟨⟨⟨Z160,Z3918,Z160,Z160⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R u57 Z2916 57)⟩,⟨⟨Z466,Z3998,Z466,Z466⟩,(R Z1311 u28 28),(R (R Z2169 u110 110) u122 122),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z645,Z4097,Z645,Z645⟩,(R u96 Z1541 96),Z2351,Z3493⟩,⟨(R u96 Z819 96),Z1773,(R Z2620 u59 59),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3820,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u114 Z925 114),Z1819,(R u56 Z2666 56)⟩,⟨⟨Z286,Z3941,Z286,Z286⟩,Z1129,(R u56 Z2017 56),(R u57 Z2950 57)⟩,⟨⟨Z502,Z4024,Z502,Z502⟩,(R u92 Z1424 92),Z2252,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z718,Z4121,Z718,Z718⟩,(R u96 Z1587 96),Z2416,Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,Z969,Z1866,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z335,Z3962,Z335,Z335⟩,(R u56 Z1189 56),(R u57 Z2067 57),(R u92 Z3087 92)⟩,⟨⟨Z555,Z4044,Z555,Z555⟩,(R u21 Z1461 21),Z2268,Z3335⟩,⟨⟨Z773,Z4148,Z773,Z773⟩,Z1659,Z2468,Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3904,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1033 92),(R u101 Z1898 101),Z2850⟩,⟨⟨Z406,Z3983,Z406,Z406⟩,(R u57 Z1251 57),(R Z2139 u44 44),Z3155⟩,⟨⟨(R u92 Z599 92),Z4079,(R u92 Z599 92),(R u92 Z599 92)⟩,(R Z1523 u32 32),(R u101 Z2322 101),Z3436⟩,⟨Z805,(R u114 Z1750 114),(R (R u114 Z2588 114) u122 122),Z3666⟩⟩,⟨⟨⟨Z173,Z3922,Z173,Z173⟩,(R u21 Z1077 21),Z1958,(R u57 Z2925 57)⟩,⟨⟨Z473,Z4004,Z473,Z473⟩,(R u92 Z1317 92),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3227⟩,⟨⟨Z651,Z4101,Z651,Z651⟩,Z1545,Z2383,Z3501⟩,⟨Z830,Z1785,Z2639,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3757,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 (R u65 Z862 65) 85),Z1799,Z2645⟩,⟨⟨Z179,Z3928,Z179,Z179⟩,(R u21 Z1084 21),(R u101 Z1986 101),(R u121 Z2935 121)⟩,⟨⟨Z479,Z4012,Z479,Z479⟩,Z1341,Z2203,Z3257⟩,⟨⟨(R Z666 u69 69),Z4107,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1566,Z2395,Z3515⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,(R u1 Z39 1),(R u1 Z39 1)⟩,Z936,(R Z1843 u44 44),Z2681⟩,⟨⟨Z293,Z3947,Z293,Z293⟩,(R u85 Z1156 85),Z2044,(R u121 Z3027 121)⟩,⟨⟨Z507,Z4031,Z507,Z507⟩,(R u96 (R u92 Z1432 92) 96),Z2257,(R u64 (R Z3287 u32 32) 64)⟩,⟨⟨(R Z723 u110 110),Z4127,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1596,Z2425,Z3577⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,Z983,(R u37 Z1873 37),(R u114 Z2796 114)⟩,⟨⟨(R Z352 u69 69),Z3968,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1214,(R u121 Z2093 121),(R u57 Z3106 57)⟩,⟨⟨Z560,Z4052,Z560,Z560⟩,(R u85 Z1481 85),Z2274,Z3384⟩,⟨⟨Z778,Z4156,Z778,Z778⟩,(R u101 (R u65 Z1692 65) 101),(R Z2486 u128 128),Z3645⟩⟩,⟨⟨⟨Z150,Z3909,Z150,Z150⟩,(R u21 Z1057 21),(R u37 Z1910 37),(R Z2856 u120 120)⟩,⟨⟨(R u65 Z443 65),Z3991,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1277 121),Z2145,(R u64 Z3173 64)⟩,⟨⟨Z613,Z4084,Z613,Z613⟩,Z1532,Z2340,Z3449⟩,⟨(R u96 Z811 96),Z1756,Z2594,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,Z1809,(R u56 Z2653 56)⟩,⟨⟨Z186,Z3933,Z186,Z186⟩,(R u85 Z1107 85),(R u101 Z1996 101),(R u121 Z2940 121)⟩,⟨⟨Z491,Z4016,Z491,Z491⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2218,(R Z3261 u128 128)⟩,⟨⟨Z671,Z4112,Z671,Z671⟩,(R Z1577 u32 32),Z2406,Z3524⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,Z945,Z1851,(R u114 Z2688 114)⟩,⟨⟨Z308,Z3951,Z308,Z308⟩,(R u85 Z1167 85),Z2052,(R u121 Z3037 121)⟩,⟨⟨Z539,Z4036,Z539,Z539⟩,(R u96 (R u92 Z1437 92) 96),Z2261,Z3321⟩,⟨⟨Z740,Z4132,Z740,Z740⟩,(R u96 (R u92 Z1633 92) 96),Z2430,Z3598⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3888,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1011 u28 28),(R u37 Z1885 37),(R Z2803 u120 120)⟩,⟨⟨Z395,Z3972,Z395,Z395⟩,(R u96 Z1225 96),(R u121 Z2106 121),(R u57 Z3124 57)⟩,⟨⟨(R (R Z586 u11 11) u28 28),Z4056,(R (R Z586 u11 11) u28 28),(R (R Z586 u11 11) u28 28)⟩,Z1496,(R u37 Z2284 37),Z3403⟩,⟨⟨Z784,Z4160,Z784,Z784⟩,Z1712,(R u121 (R u114 Z2516 114) 121),Z3653⟩⟩,⟨⟨⟨Z157,Z3915,Z157,Z157⟩,(R u85 Z1062 85),(R u101 Z1932 101),(R u64 (R u56 Z2873 56) 64)⟩,⟨⟨Z460,Z3995,Z460,Z460⟩,Z1305,(R (R Z2166 u110 110) u122 122),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z622,Z4090,Z622,Z622⟩,(R u96 Z1538 96),Z2346,Z3488⟩,⟨Z816,Z1765,(R Z2616 u59 59),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z908 u50 50),Z1814,Z2657⟩,⟨⟨Z192,Z3938,Z192,Z192⟩,(R u85 Z1111 85),(R u101 Z2000 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z498,Z4021,Z498,Z498⟩,Z1384,Z2222,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨Z687,Z4117,Z687,Z687⟩,(R u96 Z1584 96),Z2413,Z3563⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R u65 Z66 65),(R u65 Z66 65)⟩,Z957,Z1863,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z332,Z3958,Z332,Z332⟩,(R u85 Z1171 85),(R Z2062 u120 120),(R u121 Z3041 121)⟩,⟨⟨Z550,Z4040,Z550,Z550⟩,(R u21 Z1449 21),Z2265,Z3327⟩,⟨⟨Z767,Z4138,Z767,Z767⟩,(R u96 (R u92 Z1643 92) 96),Z2439,Z3612⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3899,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u92 Z1017 92),(R u101 Z1891 101),(R u56 Z2813 56)⟩,⟨⟨Z403,Z3980,Z403,Z403⟩,(R u57 Z1242 57),Z2122,(R u121 Z3138 121)⟩,⟨⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z4062,(R (R (R Z590 u11 11) u28 28) u44 44),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,Z1517,(R u101 Z2313 101),Z3412⟩,⟨⟨(R Z800 u32 32),Z4167,(R Z800 u32 32),(R Z800 u32 32)⟩,(R Z1735 u50 50),(R u114 Z2580 114),Z3661⟩⟩,⟨⟨⟨Z161,Z3919,Z161,Z161⟩,(R u85 Z1069 85),(R u101 Z1938 101),(R u57 Z2917 57)⟩,⟨⟨Z469,Z3999,Z469,Z469⟩,(R Z1312 u28 28),Z2170,Z3211⟩,⟨⟨Z647,Z4098,Z647,Z647⟩,(R u96 Z1542 96),Z2353,Z3495⟩,⟨(R u96 Z820 96),Z1774,Z2626,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u114 Z927 114),Z1822,Z2667⟩,⟨⟨Z287,Z3942,Z287,Z287⟩,(R u21 Z1130 21),(R u56 Z2023 56),(R u57 Z2952 57)⟩,⟨⟨Z503,Z4025,Z503,Z503⟩,(R u96 (R u92 Z1425 92) 96),Z2253,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨(R Z719 u110 110),Z4122,(R Z719 u110 110),(R Z719 u110 110)⟩,(R u96 Z1588 96),Z2417,Z3569⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3870,(R u65 Z70 65),(R u65 Z70 65)⟩,Z972,Z1867,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z343,Z3963,Z343,Z343⟩,Z1194,(R u57 Z2070 57),(R u92 Z3088 92)⟩,⟨⟨Z556,Z4047,Z556,Z556⟩,(R u21 Z1462 21),Z2269,Z3337⟩,⟨⟨Z774,Z4149,Z774,Z774⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2482 u110 110) u128 128),Z3637⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3905,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1038,(R u101 (R Z1904 u69 69) 101),Z2851⟩,⟨⟨(R Z429 u11 11),Z3984,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1256,(R Z2140 u44 44),Z3158⟩,⟨⟨(R u92 Z601 92),Z4080,(R u92 Z601 92),(R u92 Z601 92)⟩,(R Z1524 u32 32),(R Z2325 u110 110),Z3437⟩,⟨(R u96 Z806 96),(R u114 Z1752 114),(R (R u114 Z2589 114) u122 122),Z3668⟩⟩,⟨⟨⟨Z174,Z3923,Z174,Z174⟩,(R u21 Z1078 21),(R u37 Z1960 37),(R u57 Z2926 57)⟩,⟨⟨Z474,Z4006,Z474,Z474⟩,(R u92 Z1326 92),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3231⟩,⟨⟨Z657,Z4102,Z657,Z657⟩,Z1546,Z2387,Z3505⟩,⟨(R u21 (R u1 Z836 1) 21),Z1788,Z2641,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 (R u65 Z868 65) 85),Z1800,Z2646⟩,⟨⟨Z180,Z3929,Z180,Z180⟩,Z1102,(R u101 Z1987 101),(R u121 Z2936 121)⟩,⟨⟨Z480,Z4013,Z480,Z480⟩,(R (R Z1363 u28 28) u59 59),Z2205,(R Z3258 u128 128)⟩,⟨⟨(R Z668 u69 69),Z4108,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1570,Z2399,Z3517⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3840,(R u1 Z43 1),(R u1 Z43 1)⟩,Z941,(R Z1844 u44 44),Z2682⟩,⟨⟨(R Z296 u69 69),Z3948,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1158 85),Z2046,(R u121 Z3028 121)⟩,⟨⟨Z508,Z4032,Z508,Z508⟩,(R u96 (R u92 Z1433 92) 96),Z2258,Z3317⟩,⟨⟨Z724,Z4128,Z724,Z724⟩,Z1597,Z2426,Z3578⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,Z989,(R u37 Z1875 37),(R u114 Z2797 114)⟩,⟨⟨Z353,Z3969,Z353,Z353⟩,(R u96 Z1216 96),(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨⟨Z562,Z4053,Z562,Z562⟩,(R u85 Z1484 85),Z2276,Z3385⟩,⟨⟨Z779,Z4157,Z779,Z779⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2487 u110 110) u128 128),Z3649⟩⟩,⟨⟨⟨Z151,Z3911,Z151,Z151⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u64 (R u56 Z2867 56) 64)⟩,⟨⟨(R u65 Z449 65),Z3992,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1280 121),Z2147,(R u64 Z3174 64)⟩,⟨⟨Z618,Z4085,Z618,Z618⟩,Z1533,Z2341,Z3465⟩,⟨(R u96 Z813 96),(R u114 Z1757 114),Z2598,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R u65 Z22 65),(R u65 Z22 65)⟩,Z894,Z1810,(R u56 Z2654 56)⟩,⟨⟨Z187,Z3934,Z187,Z187⟩,(R u85 Z1108 85),(R u101 Z1997 101),(R u121 Z2941 121)⟩,⟨⟨Z492,Z4017,Z492,Z492⟩,(R u92 Z1370 92),Z2219,(R Z3262 u128 128)⟩,⟨⟨Z674,Z4113,Z674,Z674⟩,(R u96 Z1580 96),Z2409,Z3525⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R u65 Z63 65),(R u65 Z63 65)⟩,Z946,Z1855,(R u114 Z2689 114)⟩,⟨⟨Z309,Z3952,Z309,Z309⟩,(R u85 Z1168 85),Z2055,(R u121 Z3038 121)⟩,⟨⟨Z543,Z4037,Z543,Z543⟩,(R u96 (R u92 Z1438 92) 96),Z2262,Z3322⟩,⟨⟨(R Z747 u11 11),Z4134,(R Z747 u11 11),(R Z747 u11 11)⟩,(R u96 Z1635 96),Z2434,Z3601⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3895,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1013 u28 28),(R u37 (R Z1888 u5 5) 37),Z2806⟩,⟨⟨Z400,Z3974,Z400,Z400⟩,(R Z1231 u120 120),(R u121 Z2109 121),Z3129⟩,⟨⟨(R (R Z587 u11 11) u44 44),Z4058,(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,Z1500,(R u37 Z2287 37),Z3407⟩,⟨⟨Z788,Z4161,Z788,Z788⟩,Z1723,(R u114 Z2568 114),Z3656⟩⟩,⟨⟨⟨Z158,Z3916,Z158,Z158⟩,(R u85 Z1064 85),(R u101 Z1934 101),(R u64 (R u56 Z2879 56) 64)⟩,⟨⟨Z462,Z3996,Z462,Z462⟩,(R Z1309 u28 28),(R Z2167 u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z640 u5 5),Z4092,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u96 Z1539 96),Z2347,Z3489⟩,⟨(R u96 Z817 96),Z1770,(R Z2618 u59 59),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3791,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u114 Z922 114),Z1817,(R u56 Z2664 56)⟩,⟨⟨Z193,Z3939,Z193,Z193⟩,(R u85 Z1112 85),Z2009,(R u57 Z2947 57)⟩,⟨⟨Z500,Z4022,Z500,Z500⟩,Z1393,Z2250,(R u64 Z3267 64)⟩,⟨⟨Z705,Z4118,Z705,Z705⟩,(R u96 Z1585 96),Z2414,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,Z959,Z1864,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z333,Z3959,Z333,Z333⟩,Z1180,(R Z2063 u120 120),Z3052⟩,⟨⟨Z551,Z4041,Z551,Z551⟩,(R u21 Z1452 21),Z2266,Z3328⟩,⟨⟨Z771,Z4139,Z771,Z771⟩,(R u96 (R u92 Z1644 92) 96),(R u64 Z2445 64),Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3900,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1020 92),(R u101 Z1894 101),Z2832⟩,⟨⟨Z404,Z3981,Z404,Z404⟩,(R u57 Z1245 57),Z2135,(R u121 Z3143 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4063,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1518,(R u101 Z2317 101),Z3432⟩,⟨(R Z801 u32 32),(R Z1737 u50 50),(R u114 Z2583 114),Z3663⟩⟩,⟨⟨⟨Z163,Z3920,Z163,Z163⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1941 101),(R u57 Z2918 57)⟩,⟨⟨Z471,Z4000,Z471,Z471⟩,Z1313,(R (R Z2191 u44 44) u59 59),(R u64 Z3215 64)⟩,⟨⟨Z648,Z4099,Z648,Z648⟩,Z1543,Z2354,Z3496⟩,⟨(R u96 Z822 96),Z1775,Z2630,Z3742⟩⟩⟩,⟨⟨⟨⟨Z35,Z3829,Z35,Z35⟩,(R u114 Z928 114),(R Z1839 u44 44),(R u114 Z2675 114)⟩,⟨⟨Z288,Z3943,Z288,Z288⟩,(R u21 Z1131 21),(R u56 Z2028 56),(R u57 Z2953 57)⟩,⟨⟨Z504,Z4027,Z504,Z504⟩,(R u96 (R u92 Z1426 92) 96),Z2254,(R u64 Z3276 64)⟩,⟨⟨(R Z720 u110 110),Z4123,(R Z720 u110 110),(R Z720 u110 110)⟩,(R u96 Z1589 96),Z2418,Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3871,(R u65 Z71 65),(R u65 Z71 65)⟩,Z980,Z1868,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z346,Z3964,Z346,Z346⟩,(R u56 Z1195 56),(R u57 Z2074 57),(R u92 Z3098 92)⟩,⟨⟨Z557,Z4048,Z557,Z557⟩,Z1470,Z2270,Z3339⟩,⟨⟨Z775,Z4151,Z775,Z775⟩,(R u37 (R u1 Z1672 1) 37),(R Z2483 u110 110),Z3641⟩⟩,⟨⟨⟨Z139,Z3906,Z139,Z139⟩,(R u21 Z1044 21),Z1905,Z2852⟩,⟨⟨(R u65 Z434 65),Z3985,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1268 121),(R Z2141 u44 44),(R u64 Z3161 64)⟩,⟨⟨(R u92 Z605 92),Z4081,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u96 Z1527 96),Z2330,Z3439⟩,⟨Z807,Z1753,(R (R u114 Z2591 114) u122 122),Z3670⟩⟩,⟨⟨⟨Z176,Z3924,Z176,Z176⟩,(R u21 Z1081 21),(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨⟨Z475,Z4007,Z475,Z475⟩,(R u92 Z1328 92),(R (R Z2196 u11 11) u59 59),(R Z3237 u59 59)⟩,⟨⟨Z660,Z4103,Z660,Z660⟩,Z1551,Z2388,Z3508⟩,⟨(R u21 (R u1 Z842 1) 21),Z1796,Z2642,Z3752⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
