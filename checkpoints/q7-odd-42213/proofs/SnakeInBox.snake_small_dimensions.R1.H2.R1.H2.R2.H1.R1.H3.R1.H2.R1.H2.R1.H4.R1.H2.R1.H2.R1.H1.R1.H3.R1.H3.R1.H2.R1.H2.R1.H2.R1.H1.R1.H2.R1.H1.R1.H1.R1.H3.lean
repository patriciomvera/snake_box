import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2612836 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11879702673) (lf 16980353181) (lf 139648446742556)) (node (lf 96217938911367) (lf 35738356211743) (lf 16712016103) (lf 14228676692)) (node (lf 1253401) (lf 1646665) (lf 16712130743) (lf 1253401)) (node (lf 12148121765) (lf 14698586323) (lf 3506497) (lf 12148121765))) (node (node (lf 11074183301) (lf 1387141674136010772) (lf 17114587295) (lf 1597475)) (node (lf 15944596496403) (lf 140200551833775) (lf 2056427) (lf 14227955796)) (node (lf 120407194837147) (lf 1695949) (lf 17114816731) (lf 120407194837147)) (node (lf 1384489) (lf 188022797295638) (lf 3539287) (lf 1384489))) (node (node (lf 40134926016521) (lf 1107986125593821334) (lf 15235326117) (lf 139649252048936)) (node (lf 117108525670533) (lf 1728707) (lf 16040714415) (lf 16644923512)) (node (lf 990895282651873428) (lf 13758931085) (lf 1148555360443678910) (lf 990895282651873428)) (node (lf 1532077) (lf 14564384921) (lf 116557896908816) (lf 1532077))) (node (node (lf 86321394720901) (lf 139101174472891) (lf 131407143297191) (lf 117659958689846)) (node (lf 87421443301511) (lf 1630279) (lf 2056419) (lf 87421443301511)) (node (lf 35736342749209) (lf 16040714383) (lf 3473689) (lf 35736342749209)) (node (lf 16040468655) (lf 14832853147) (lf 136349643374616) (lf 16040468655)))) (node (node (node (lf 1204359) (lf 106114751766673) (lf 1826911) (lf 13087522846)) (node (lf 114910844559501) (lf 106115691405495) (lf 1908937) (lf 16643981379)) (node (lf 1261025489527668744) (lf 12101532530700077006856) (lf 16577781975) (lf 1261025489527668744)) (node (lf 56628540153895) (lf 8043744303020015894674) (lf 3342661) (lf 56628540153895))) (node (node (lf 10134560903) (lf 99517749035156) (lf 140202699579599) (lf 15435874339)) (node (lf 46732801155093) (lf 1581121) (lf 16980484301) (lf 139652204838996)) (node (lf 120409073901723) (lf 1695939) (lf 2072701) (lf 120409073901723)) (node (lf 10920940892388331929608) (lf 9076798002144061571270) (lf 3457383) (lf 10920940892388331929608))) (node (node (lf 92919001325703) (lf 12685107355) (lf 15906414757) (lf 109963242962996)) (node (lf 7822122132367603810436) (lf 46734143692805) (lf 9372022478413690945710) (lf 17047576702)) (node (lf 86441664369572614550798358) (lf 1695823) (lf 9408965512754617893054) (lf 86441664369572614550798358)) (node (lf 11879686309) (lf 14564368585) (lf 86871619387416) (lf 11879686309))) (node (node (lf 112710479126669) (lf 106115557138589) (lf 9076843046387410583718) (lf 139650191573046)) (node (lf 118207768879239) (lf 118211393167559) (lf 1859763) (lf 118207768879239)) (node (lf 35736342732817) (lf 14027448521) (lf 3490079) (lf 35736342732817)) (node (lf 12819226767) (lf 9224371956933029675162) (lf 10469269532) (lf 12819226767)))) (node (node (node (lf 4630585349) (lf 11879653521) (lf 14967070935) (lf 126454441230366)) (node (lf 936845489248256136) (lf 106115691372703) (lf 15638012073) (lf 116561655005256)) (node (lf 84122707067016) (lf 119311039013061) (lf 136905708339416) (lf 84122707067016)) (node (lf 100616656707719) (lf 990910679573217476) (lf 3244363) (lf 100616656707719))) (node (node (lf 11208351879) (lf 170428463505446) (lf 14967087321) (lf 17046683683)) (node (lf 117108525670547) (lf 106115624304816) (lf 16980484269) (lf 136353804124246)) (node (lf 1286173) (lf 1679437) (lf 139105000063164) (lf 1286173)) (node (lf 128104984289417) (lf 9076798002144061472918) (lf 3187075) (lf 128104984289417))) (node (node (lf 92919001325701) (lf 12550824091) (lf 129757540286628) (lf 12080472116)) (node (lf 30238650343447) (lf 14295834821) (lf 1071986469257216176) (lf 30238650343447)) (node (lf 122608365592727) (lf 14027448519) (lf 8389599297) (lf 122608365592727)) (node (lf 11611185293) (lf 136903762026649) (lf 100065759117336) (lf 11611185293))) (node (node (lf 774704907479523460) (lf 139101174472861) (lf 66527500755017) (lf 117660629778496)) (node (lf 118209782145171) (lf 118210990497927) (lf 991317) (lf 118209782145171)) (node (lf 1351717) (lf 14027432137) (lf 3309867) (lf 1351717)) (node (lf 1450033) (lf 16980353243) (lf 105563585773596) (lf 1450033)))) (node (node (node (lf 13221568645) (lf 12148170899) (lf 17114587351) (lf 11274616867)) (node (lf 14161207443) (lf 105015911309471) (lf 136904835670185) (lf 138551887888456)) (node (lf 32437673631771) (lf 8560262138234951729288) (lf 16712007896) (lf 32437673631771)) (node (lf 127005338427527) (lf 990910679573102740) (lf 3391829) (lf 127005338427527))) (node (node (lf 13356032135) (lf 1396149973036613654) (lf 14899970256) (lf 116559507521576)) (node (lf 99516071190661) (lf 12953551024) (lf 16040911055) (lf 136354877866086)) (node (lf 86322065875085) (lf 15906513101) (lf 2089087) (lf 86322065875085)) (node (lf 1044931881915957384) (lf 136903762043093) (lf 85771570872336) (lf 1044931881915957384))) (node (node (lf 110511187435657) (lf 68723839311925) (lf 1612349146718330918) (lf 139650057355316)) (node (lf 47832447049751) (lf 117111747289221) (lf 2056439) (lf 47832447049751)) (node (lf 999903581552427150) (lf 16040714439) (lf 3547567) (lf 999903581552427150)) (node (lf 15906218125) (lf 136903761928345) (lf 116558433779736) (lf 15906218125))) (node (node (lf 113809185431687) (lf 7084401006900703232156) (lf 1908967) (lf 136352327729216)) (node (lf 118209782145159) (lf 7896134315035445444742) (lf 696373) (lf 118209782145159)) (node (lf 99517145063557) (lf 1712329) (lf 3473719) (lf 99517145063557)) (node (lf 106114751783081) (lf 16980353237) (lf 117658213859356) (lf 106114751783081))))) (node (node (node (node (lf 1106053) (lf 106114751766697) (lf 139103053717661) (lf 10603487262)) (node (lf 113810124955783) (lf 69823350956087) (lf 15638257865) (lf 14362894422)) (node (lf 1261025489527685140) (lf 12101532530700077023300) (lf 17114783975) (lf 1261025489527685140)) (node (lf 12148056197) (lf 14295916691) (lf 3522881) (lf 12148056197))) (node (node (lf 13221666949) (lf 103915996881045) (lf 140202699612375) (lf 13422362659)) (node (lf 15944596496389) (lf 140200551833759) (lf 2072813) (lf 15772319828)) (node (lf 120409073885339) (lf 1679555) (lf 17114816699) (lf 120409073885339)) (node (lf 10920688686960707141640) (lf 188022327394326) (lf 3318163) (lf 10920688686960707141640))) (node (node (lf 40134926082057) (lf 1107989974220062870) (lf 15906709701) (lf 100067638165556)) (node (lf 117110136348821) (lf 1859779) (lf 140203773452495) (lf 16912449643)) (node (lf 990895282651873420) (lf 15906611405) (lf 1148555360443547838) (lf 990895282651873420)) (node (lf 1925293) (lf 136903762043081) (lf 136349106503696) (lf 1925293))) (node (node (lf 95117487743109) (lf 103916399665309) (lf 9076870068535266394310) (lf 12214689846)) (node (lf 100615985504407) (lf 47834058006599) (lf 2056403) (lf 100615985504407)) (node (lf 35736342749201) (lf 8781650092566125265038) (lf 3490073) (lf 35736342749201)) (node (lf 12819226791) (lf 14967070875) (lf 138548666662936) (lf 12819226791)))) (node (node (node (lf 1597575) (lf 12953460909) (lf 69825364451415) (lf 109961766567966)) (node (lf 792713258540826760) (lf 106115691405471) (lf 1908905) (lf 16644595832)) (node (lf 84122774184073) (lf 114912455614661) (lf 16577781943) (lf 84122774184073)) (node (lf 100617059377319) (lf 1744981) (lf 3457353) (lf 100617059377319))) (node (node (lf 11208302727) (lf 846776247694688404) (lf 140202699579551) (lf 1925155)) (node (lf 99516071190675) (lf 4362575921) (lf 16980484269) (lf 126458199326806)) (node (lf 981886983952629915) (lf 1794255) (lf 139105067180253) (lf 981886983952629915)) (node (lf 10920940892388331913224) (lf 8191327264458147414166) (lf 3539303) (lf 10920940892388331913224))) (node (node (lf 110511187370119) (lf 16845873339) (lf 129757943185604) (lf 116560312827956)) (node (lf 7822230220957683957892) (lf 11953868503918561476612) (lf 16040960209) (lf 138555109113976)) (node (lf 87421577519247) (lf 5436465223) (lf 8523849849) (lf 87421577519247)) (node (lf 12685025453) (lf 16711885013) (lf 10200834072) (lf 12685025453))) (node (node (lf 112711552868493) (lf 139101174472885) (lf 9076870068535266164902) (lf 13087801408)) (node (lf 118209782161559) (lf 127007486189767) (lf 1728691) (lf 118209782161559)) (node (lf 35736342700049) (lf 14027448521) (lf 3375401) (lf 35736342700049)) (node (lf 16040583343) (lf 1810525) (lf 92369446043676) (lf 16040583343)))) (node (node (node (lf 9463472261) (lf 12953460881) (lf 17114587355) (lf 136350046027806)) (node (lf 10134659219) (lf 140200686117047) (lf 16712016073) (lf 117661166649416)) (node (lf 118757524684948) (lf 8560262142083443769540) (lf 16712122600) (lf 118757524684948)) (node (lf 127004935774343) (lf 990910679573217428) (lf 3293515) (lf 127004935774343))) (node (node (lf 13355835527) (lf 170428463505430) (lf 14967054545) (lf 98967321215016)) (node (lf 117110136283283) (lf 12953567420) (lf 15906480301) (lf 138552827412566)) (node (lf 33537051025429) (lf 5436448837) (lf 139104999932092) (lf 33537051025429)) (node (lf 792726454291169416) (lf 9076798001593970114710) (lf 3416479) (lf 792726454291169416))) (node (node (lf 110511187370117) (lf 16845856923) (lf 129757942939812) (lf 15772057652)) (node (lf 47830836387863) (lf 117111478853765) (lf 130857723101360) (lf 47830836387863)) (node (lf 999886538786652302) (lf 14966989007) (lf 3326211) (lf 999886538786652302)) (node (lf 15906218149) (lf 16711885001) (lf 105563317338136) (lf 15906218149))) (node (node (lf 918828891648401540) (lf 103915996946589) (lf 66527500754985) (lf 126456722931776)) (node (lf 100615985488007) (lf 127007083520135) (lf 991285) (lf 100615985488007)) (node (lf 99517413531813) (lf 14027432137) (lf 3506485) (lf 99517413531813)) (node (lf 35737416622121) (lf 14832853149) (lf 13087506460) (lf 35737416622121)))) (node (node (node (lf 10000375941) (lf 12550856883) (lf 14967038111) (lf 12080021539)) (node (lf 14161240211) (lf 140200551866551) (lf 1941739) (lf 139651399532616)) (node (lf 50029859676187) (lf 8560262142083443769480) (lf 17114833147) (lf 50029859676187)) (node (lf 127005875298439) (lf 1761367) (lf 3359063) (lf 127005875298439))) (node (node (lf 1122313) (lf 855784546461073558) (lf 14899937488) (lf 117659019165736)) (node (lf 117108257235077) (lf 565315) (lf 16040911023) (lf 138553901154406)) (node (lf 103914386137229) (lf 14027432077) (lf 8523735103) (lf 103914386137229)) (node (lf 1044931881915941000) (lf 119311441764505) (lf 86871082516496) (lf 1044931881915941000))) (node (node (lf 7379454313395251101828) (lf 68723839311901) (lf 1612345848116068390) (lf 105565330604086)) (node (lf 87421443301523) (lf 13758931077) (lf 2023651) (lf 87421443301523)) (node (lf 18144022470681) (lf 13893165199) (lf 3383707) (lf 18144022470681)) (node (lf 8707709976289488437388) (lf 9150562459341049888920) (lf 117657945423896) (lf 8707709976289488437388))) (node (node (lf 96217938927759) (lf 9298023808194401632412) (lf 16712016103) (lf 138551351017536)) (node (lf 6715326495144419672198) (lf 8486430125394151096454) (lf 17114800375) (lf 6715326495144419672198)) (node (lf 12148088997) (lf 14027399313) (lf 3506487) (lf 12148088997)) (node (lf 11879702697) (lf 14832803997) (lf 126454307012636) (lf 11879702697))))) (node (node (node (node (lf 1204357) (lf 97318390276241) (lf 139103053652125) (lf 98966650126366)) (node (lf 927837191354310790) (lf 69823350956063) (lf 15638257833) (lf 15436636262)) (node (lf 1261021641035644936) (lf 12101532526851584983048) (lf 17114783959) (lf 1261021641035644936)) (node (lf 810742502202318980) (lf 14698602707) (lf 3547567) (lf 810742502202318980))) (node (node (lf 13221798021) (lf 103366241173668) (lf 122610245099679) (lf 14227767331)) (node (lf 29139004497941) (lf 140200551768223) (lf 1941709) (lf 136353669906516)) (node (lf 102815008776339) (lf 1794253) (lf 16846119099) (lf 102815008776339)) (node (lf 10920940892388331929636) (lf 1540282755446259734) (lf 3514795) (lf 10920940892388331929636))) (node (node (lf 84122371432583) (lf 9076653868811560468630) (lf 15906709669) (lf 105565196386356)) (node (lf 117110136283269) (lf 1613893) (lf 140203773452463) (lf 16913358972)) (node (lf 990895282651824268) (lf 15906480269) (lf 1148555359906676926) (lf 990895282651824268)) (node (lf 1532079) (lf 119311441666201) (lf 138548129792016) (lf 1532079))) (node (node (lf 112709673787525) (lf 139100906021045) (lf 9076870068535266394278) (lf 136351656640566)) (node (lf 118208171548823) (lf 56630687899719) (lf 2056371) (lf 118208171548823)) (node (lf 18143888220177) (lf 1712209) (lf 3522841) (lf 18143888220177)) (node (lf 11745419407) (lf 14698569883) (lf 139648178307096) (lf 11745419407)))) (node (node (node (lf 1597587) (lf 11879686289) (lf 69825364418639) (lf 116558836432926)) (node (lf 936828446616682632) (lf 140200686117051) (lf 16712016073) (lf 16913031292)) (node (lf 119307280507029) (lf 110514274869385) (lf 16577650871) (lf 119307280507029)) (node (lf 96218610196615) (lf 1531274456545656852) (lf 3539273) (lf 96218610196615))) (node (node (lf 13355786375) (lf 103366241058964) (lf 140202699514015) (lf 16643981347)) (node (lf 117108257235091) (lf 11806208975238779502624) (lf 15906480301) (lf 14362173526)) (node (lf 981886983818403986) (lf 1794243) (lf 139104127525053) (lf 981886983818403986)) (node (lf 97318121808009) (lf 9076798002144061571222) (lf 3482023) (lf 97318121808009))) (node (node (lf 110512261111943) (lf 12819325083) (lf 129757943185572) (lf 117659824472116)) (node (lf 1237015) (lf 117111747322053) (lf 130857723298000) (lf 139654620758136)) (node (lf 105014032031895) (lf 6376005711) (lf 8523849793) (lf 105014032031895)) (node (lf 15906250925) (lf 14564368537) (lf 92369177608216) (lf 15906250925))) (node (node (lf 112710479093893) (lf 106115557073053) (lf 9076870067985174806694) (lf 109964048269376)) (node (lf 100615985488019) (lf 113812943986823) (lf 1126035161941164210) (lf 100615985488019)) (node (lf 303139) (lf 1712335) (lf 3457321) (lf 303139)) (node (lf 16040452239) (lf 68725718605853) (lf 98966515908636) (lf 16040452239)))) (node (node (node (lf 10000343173) (lf 12282405043) (lf 14967070879) (lf 138549069316126)) (node (lf 14161191059) (lf 106115691307167) (lf 16712016041) (lf 126457259802696)) (node (lf 118757524684936) (lf 7969930299079227113608) (lf 16712122584) (lf 118757524684936)) (node (lf 100617059360903) (lf 972894631594852500) (lf 3342667) (lf 100617059360903))) (node (node (lf 11208417415) (lf 170427993604118) (lf 122060556402896) (lf 105564391079976)) (node (lf 99516339658901) (lf 106115624304816) (lf 1957999) (lf 139652339056726)) (node (lf 85837127663781805736280084) (lf 14027432133) (lf 1139548160517701820) (lf 85837127663781805736280084)) (node (lf 1044931881915957412) (lf 14564384981) (lf 3383707) (lf 1044931881915957412))) (node (node (lf 110512261111941) (lf 9224227824150620029082) (lf 1892455) (lf 136351522422836)) (node (lf 47830433718279) (lf 13490495621) (lf 130857454665904) (lf 47830433718279)) (node (lf 999903581552459926) (lf 16040730831) (lf 3350935) (lf 999903581552459926)) (node (lf 12684992653) (lf 14564270233) (lf 13087473688) (lf 12684992653))) (node (node (lf 918828892453707908) (lf 139100905971885) (lf 57731273269289) (lf 12885778496)) (node (lf 118208171532423) (lf 127008023109831) (lf 1024085) (lf 118208171532423)) (node (lf 95119098552453) (lf 1712333) (lf 3359031) (lf 95119098552453)) (node (lf 35737416605737) (lf 139103053766869) (lf 109961632350236) (lf 35737416605737)))) (node (node (node (lf 11074117765) (lf 12282388627) (lf 17114587343) (lf 12214255651)) (node (lf 7748434236364146507923) (lf 140200551866527) (lf 1958123) (lf 117661971955796)) (node (lf 87421711769747) (lf 8560262142083443753096) (lf 16980599003) (lf 87421711769747)) (node (lf 819750800968704134) (lf 52232641372183) (lf 3473751) (lf 819750800968704134))) (node (node (lf 22541666230281) (lf 1107989974220161190) (lf 14765719760) (lf 136350717116456)) (node (lf 117110136316053) (lf 1614019) (lf 17114718415) (lf 139653412798566)) (node (lf 846763051944411276) (lf 14832738501) (lf 8523604031) (lf 846763051944411276)) (node (lf 10994736881380318609442) (lf 14564384969) (lf 9663963152) (lf 10994736881380318609442))) (node (node (lf 7379454317793297612932) (lf 106115557187765) (lf 131407277777095) (lf 13087719478)) (node (lf 100615582834835) (lf 14295801989) (lf 2023635) (lf 100615582834835)) (node (lf 35736342749213) (lf 16040845519) (lf 3375385) (lf 35736342749213)) (node (lf 11879702695) (lf 14967087323) (lf 126454038577176) (lf 11879702695))) (node (node (lf 113810124972175) (lf 9298010295745849426076) (lf 15638257865) (lf 139650862661696)) (node (lf 7895918115861830975622) (lf 8486466154191170060422) (lf 16712130791) (lf 7895918115861830975622)) (node (lf 11342749829) (lf 1712273) (lf 3522871) (lf 11342749829)) (node (lf 106114751783057) (lf 16980353229) (lf 136349911810076) (lf 106114751783057))))) (node (node (node (node (lf 1597573) (lf 11879686313) (lf 9298154428528259072156) (lf 100066161770526)) (node (lf 1187857) (lf 69823216672799) (lf 2040041) (lf 1597547)) (node (lf 1261025489527685128) (lf 12101532530700077023240) (lf 17114783927) (lf 1261025489527685128)) (node (lf 1368103) (lf 14430134419) (lf 3227973) (lf 1368103))) (node (node (lf 1105927) (lf 103366241173652) (lf 140202699612319) (lf 14362001443)) (node (lf 46731190542357) (lf 9371810785588751483038) (lf 1941677) (lf 138552693194836)) (node (lf 120407194820755) (lf 1925325) (lf 9372081034554964132026) (lf 120407194820755)) (node (lf 10920940888539839889416) (lf 119311441649815) (lf 3359079) (lf 10920940888539839889416))) (node (node (lf 92918464454791) (lf 12819341499) (lf 15637979301) (lf 13087703092)) (node (lf 6641530511650192507012) (lf 46734412161093) (lf 140203773255855) (lf 17046683755)) (node (lf 1302559) (lf 8707854109071898083468) (lf 1148553160883421374) (lf 1302559)) (node (lf 128655344124076) (lf 136903762043033) (lf 85772107743256) (lf 128655344124076))) (node (node (lf 95118293082253) (lf 106115557138605) (lf 8781695141208057757862) (lf 138550679928886)) (node (lf 100615582834823) (lf 47833655336967) (lf 1859795) (lf 100615582834823)) (node (lf 35736342732825) (lf 1513254010252525584) (lf 3391773) (lf 35736342732825)) (node (lf 16040452263) (lf 16846119067) (lf 86871887822876) (lf 16040452263)))) (node (node (node (lf 106662426886276) (lf 12953460905) (lf 69825364418591) (lf 117658348077086)) (node (lf 936845489248256140) (lf 106115691372719) (lf 16712016041) (lf 17047249022)) (node (lf 119307280507017) (lf 128106595147913) (lf 2039929) (lf 119307280507017)) (node (lf 127005338443943) (lf 119311307415701) (lf 3162443) (lf 127005338443943))) (node (node (lf 10134610055) (lf 1499191) (lf 9371950412022486253726) (lf 16912449571)) (node (lf 99516339626131) (lf 106115624304816) (lf 16980484301) (lf 15772336214)) (node (lf 981886983952621714) (lf 1053962173398220994) (lf 139105000063196) (lf 981886983952621714)) (node (lf 128104447385737) (lf 9076770979996205891734) (lf 3252619) (lf 128104447385737))) (node (node (lf 84122371432581) (lf 16845889723) (lf 127558517031076) (lf 126455917625396)) (node (lf 47830433718291) (lf 13758963909) (lf 130857723297968) (lf 139654889193596)) (node (lf 105014031999119) (lf 7449747535) (lf 8523817025) (lf 105014031999119)) (node (lf 12684992677) (lf 119311307448473) (lf 98966247473176) (lf 12684992677))) (node (node (lf 112711552966797) (lf 139101174472877) (lf 1908841) (lf 116561118134336)) (node (lf 118208171532435) (lf 127008023060679) (lf 1024121) (lf 118208171532435)) (node (lf 319523) (lf 14027448465) (lf 3522857) (lf 319523)) (node (lf 8781505959783715618958) (lf 14832853205) (lf 100066027552796) (lf 8781505959783715618958)))) (node (node (node (lf 11074084997) (lf 12550840499) (lf 14967038159) (lf 139648580960286)) (node (lf 10403111059) (lf 140200686117039) (lf 15638012073) (lf 136352864600136)) (node (lf 118757524668552) (lf 8560226109437932765320) (lf 136905708339416) (lf 118757524668552)) (node (lf 127005875364007) (lf 990909030104334484) (lf 3178833) (lf 127005875364007))) (node (node (lf 13355901063) (lf 1396149973036613654) (lf 14899970264) (lf 13087604776)) (node (lf 117108525703317) (lf 12953567408) (lf 17114718439) (lf 15435915366)) (node (lf 85837127663781805736230924) (lf 14832771277) (lf 139104060407996) (lf 85837127663781805736230924)) (node (lf 1044928033423917192) (lf 119311441764553) (lf 83572547584016) (lf 1044928033423917192))) (node (node (lf 92919001391241) (lf 1548349) (lf 1612349146718330950) (lf 138550545711156)) (node (lf 47832447000599) (lf 14295867589) (lf 129757943038128) (lf 47832447000599)) (node (lf 999903581552459918) (lf 14966972615) (lf 3482023) (lf 999903581552459918)) (node (lf 15906349229) (lf 16711884953) (lf 109961363914776) (lf 15906349229))) (node (node (lf 87420906365063) (lf 139100905971869) (lf 66527500509225) (lf 15772155968)) (node (lf 118209782210711) (lf 127008023044231) (lf 1024053) (lf 118209782210711)) (node (lf 11611218085) (lf 14027432081) (lf 3408183) (lf 11611218085)) (node (lf 35737416572945) (lf 14832804045) (lf 116558702215196) (lf 35737416572945)))) (node (node (node (lf 13221601413) (lf 1482805) (lf 14966972575) (lf 12885426211)) (node (lf 1220629) (lf 105015642808479) (lf 1925347) (lf 126458065109076)) (node (lf 102815008792731) (lf 12175328519692063703106) (lf 16980598971) (lf 102815008792731)) (node (lf 1035923583082487942) (lf 188022797295686) (lf 3490135) (lf 1035923583082487942))) (node (node (lf 40133852274697) (lf 1107989974220161174) (lf 1892579) (lf 138549740404776)) (node (lf 99516339626117) (lf 1630403) (lf 17114718383) (lf 16643981419)) (node (lf 990878240020267148) (lf 15906480325) (lf 1148555360443678942) (lf 990878240020267148)) (node (lf 1433773) (lf 16711885015) (lf 13087408144) (lf 1433773))) (node (node (lf 1155085) (lf 106115557187741) (lf 128108608413863) (lf 116560447045686)) (node (lf 118207768879251) (lf 7822338331541218279556) (lf 2023603) (lf 118207768879251)) (node (lf 18144022437905) (lf 14966972559) (lf 3408153) (lf 18144022437905)) (node (lf 12819243183) (lf 16846135515) (lf 15771828248) (lf 12819243183))) (node (node (lf 113811198713999) (lf 1564735) (lf 15638257833) (lf 13423370312)) (node (lf 7896026205551422750854) (lf 8486466157489704943750) (lf 16712130775) (lf 7896026205551422750854)) (node (lf 99517413499013) (lf 14430150867) (lf 3375425) (lf 99517413499013)) (node (lf 12953460911) (lf 14832738461) (lf 138548935098396) (lf 12953460911))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8ee11d84df0485 0x2fc0bf82730459 0x1b4610a823e8487 0x1b4e05f81790459) (w 0xa5e1468297038d 0x15742ad859b0749 0xea236ac1070ab7 0x166a36bc5050852)) (q (w 0x16a422d459b8b6a 0xe942abc59d0aae 0x1b6617284750312 0x157436dc5b50ae9) (w 0x40c36fc2330dbb 0x40a371c0a90dc3 0x138c29f46e581ae 0x128c29746e789ba))) (q (q (w 0x4ba375c51d0dd3 0x1bb609f81450492 0xcba377c59b0ab9 0xe4a378c41f082a) (w 0x8ca379c52f09c6 0x146c29746f581b2 0x474057813c8def 0x1bee06c83a28df3)) (q (w 0xeae1d584dd0761 0xe521d8c41705d2 0x195a37ec0c505a6 0x128c35346ff8946) (w 0x1c0e13585308e03 0x71a382c4d90a5d 0x1a5a145c28b052a 0x175a383c3d707aa)))) (q (q (q (w 0x1c2638385e107a6 0x14ca2b3c5b30acd 0x2f41c9470b8a36 0x1c3e249869a8e1b) (w 0x1c4628a851909f6 0x19f4389c4a30ded 0x1c4c31f47158cf6 0x126428c47178c82)) (q (w 0x141c151823e8933 0x16662d985988e33 0xeb22d9c4910895 0xb341c8471b8836) (w 0x1c7628d8530859b 0x15fa38fc2f10755 0x124c28c47218db6 0x17b405e85f68927))) (q (q (w 0x1c8e10181c68bdb 0x1aa2392c4fb0a25 0xae2393c6a3052e 0xde421e4729841e) (w 0x13ec27f86b48e57 0x195405e86a48e5b 0x1cc625185368e5f 0xc7c2b885a30b25)) (q (w 0x13fc28a41bd837a 0x164e28085148ae3 0x2cc2d1c219044d 0x1cd610782b08e67) (w 0x14ca39bc1730459 0xdfc1c9473984d6 0x1cf6283823e8e77 0x192a39fc2770a65))))) (q (q (q (q (w 0x17b62f680b5016e 0x3a3a0c1c9038d 0x12a429b468b8d16 0x89a202c4050e87) (w 0x62c11d474584ee 0x1d2614d81c68e8f 0xeaa3a5c4110e3d 0x16d42d3474d8836)) (q (w 0x1d3e25184cc8b4f 0x1d4626e84eb0481 0x9023a9c4a3099d 0x13ec28a47558a0e) (w 0x1cfe200873e8eaf 0x3a3acc20f056d 0x8543a246098c12 0x1d6e13882b88e8b))) (q (q (w 0x8c23aec2d10729 0xb44227475f8506 0x1d8e29284ec8ec3 0x71a3b2c51b0a7d) (w 0x8a23b3c26504ea 0x1a40464769842a 0x1db60c082248ed7 0x2722a9c5550aa5)) (q (w 0x73c0e345558432 0x1b4411482270532 0x86c276476f842a 0x167e2d2859e8ee3) (w 0x2bc2d147738af6 0x1dd636885ce8b47 0x117e22f84fd0a25 0xcba3bbc4a50895)))) (q (q (q (w 0x13542678351095a 0x7342664779857e 0x148c0e3477b89aa 0x1dfe3b982348efb) (w 0x15923c0c35109a9 0x9b414545658ab2 0x5523c1c2b9056e 0xe143b14155823e)) (q (w 0x1e1610a82248ec7 0x15f22b7c5590add 0x6043c245598ab2 0x16462c8831e8afb) (w 0x71a3c3c25d038d 0x1132131c27304c6 0x29c2fa47898946 0x1e2e01082268beb))) (q (q (w 0x1b8a3c6c1cf044d 0x162a371c0d1050e 0x12c4226458b8b5a 0xa1c06882368f1f) (w 0x15b62d6856c8f23 0x1bbc1d147938ac2 0x1e5e3bf83a28f2b 0x8da3bec4a10ef9)) (q (w 0x146c2a047998502 0x1e7606986068f37 0x23a3cfc2dd089d 0xb741cc47a1841a) (w 0x1e96168831c8f47 0x2723d3c2d10721 0x1ea6058811d823a 0x15d62ba85b50ad5)))))) (q (q (q (q (q (w 0x946129825109d9 0x8e611c87730745 0x9ea129c2670f0d 0x60c11445b5839e) (w 0x1eae1e985188f0f 0x2123d6c0d90471 0x10c0d447af83ca 0x1ece1e984928f63)) (q (w 0x14043dac4870a25 0xacc0fe82528f6f 0x29c2f747b9856e 0x14c422282248f77) (w 0x146428a84d909be 0xae410482968f7b 0xefc2b847bf8566 0x13940e482248ae3))) (q (q (w 0xada0e6c1cd0a62 0x46c0de47c183fe 0xf2c28a41198232 0x13f424085128237) (w 0x1400180fc837b 0x1f1626281c68f87 0x1e123e3c4170751 0xea23c5c2150f16)) (q (w 0x1a2a3e4c3850822 0x72411647cb81e2 0x10642a147cd8572 0x94a3e7c50d0526) (w 0x71a3e8c26b0d8a 0x150a12fc25f04da 0xfcc097426d8842 0xae23e9c13d028a)))) (q (q (q (w 0xe412047d58416 0xf4c28a47d7806e 0x1f6e21f84648fb3 0x1d4411f81e3033d) (w 0xf8409647dd89d6 0x1f8601581148fbf 0x2e408b80170451 0x1f9628085168fc7)) (q (w 0xf5c3f3c4870a31 0x1fae0ff82528fd3 0x10f23eac2670fa9 0x18123f6c3fd06e2) (w 0x181632386530de2 0xacc15c820b0515 0x16a62d685a88de3 0x10ea2d6c36d0875))) (q (q (w 0xe523f7c36d082e 0x103c30a47f1888e 0x14623f9c6b30d9e 0x5408947f588f6) (w 0x91c2da47f7822a 0xada2dac229044e 0x82c0e347f983ba 0xacc15c8289051e)) (q (w 0xde424484d48ff7 0x47e08f82548ffb 0x1ffe28382930479 0x8b2400c2090121) (w 0x1b42401c015002e 0x1a52402c50b0126 0x1a9a34ac47708e6 0x2026277880789e2))))) (q (q (q (q (w 0x1d02405c4a30a61 0x85c15c874183be 0x1f32406c227045a 0x2f41ca47cd84ce) (w 0x20462748224901f 0x203a409c4e90451 0x154c000481586fe 0x154e20883aa8003)) (q (w 0x7fc15b81eb09a5 0x206620c83aa902f 0x10fc23c850908d1 0x207601582409037) (w 0xae415b828f04a5 0x8e61728238903f 0xa9a410c07b02b1 0xa843a442a7848e))) (q (q (w 0x208e0e2827a8e93 0x8f2412c54d0d99 0xa842a0882783ce 0x902414c5070a36) (w 0x20ae10a86d103c6 0x20b626c851f038e 0xa9a417c50b0da1 0x134a153c6d11056)) (q (w 0x152c33d4831894a 0x1e363c682289067 0x1e1a41ac24b09d9 0x16142c148378172) (w 0x8ec0f281588b07 0x77411d4585853e 0x20ee3a486d09073 0x89c415876f054d)))) (q (q (q (w 0x141c41d42a7842a 0xa4c28386d08edf 0x85441487669077 0x20fe3be8540907b) (w 0x21061bc84830635 0x210e01580310115 0x322422c28b056d 0x8f2423c0090006)) (q (w 0xf5c2c94849806a 0x21361fc83929097 0x9840e3828f0f81 0x7843be484f84de) (w 0x9bc13081c690a3 0x21562a5865690a7 0x9f60df81c504f9 0xe5242bc43f08c5))) (q (q (w 0xb941cf48598032 0xa46148823a90b7 0x1df2420c2f31081 0x21762a38543097e) (w 0x1bcc27584490451 0xf341fc870d0732 0x38c38c485f817a 0x1fac3fd4861842a)) (q (w 0x138422847eb903e 0x150a431c52f103f 0x21963be81c7053a 0x2034272849b0a61) (w 0x203613582b3044e 0x15162a284d90a8d 0x151e10a821901fd 0x149a3d7c0310f5d))))))) (q (q (q (q (q (q (w 0x127426445278942 0xbfe15f82fe8993 0xbe217dc2bf05f5 0xb041c442f9857e) (w 0xb7e15e82de8713 0xbf21d8c3bd0761 0x140436842fd857e 0x21a6280851290cf)) (q (w 0xb2a40ac3bb1029 0x3643cc42bb8576 0x73613a81cc8597 0x1f720e1c1c30ef1) (w 0x163c18f477989ba 0xc7e2ca831e8b1f 0x15a22b1c5a50ac5 0x16c42c745698b4a))) (q (q (w 0x161e2d785868b1f 0x3a194c329001d 0xaf400742c18582 0x1656310800e857b) (w 0x3a2d2c687001d 0xb0c00742bf857e 0xc8e191800e8587 0x3a196c32d001d)) (q (w 0x19fc00745af8c6e 0x1886340800e8b63 0x3a31bc66b001d 0x1a3c007466b8d1a) (w 0x1a06341800e8cff 0x3a32ec65d001d 0x175400746838d0a 0x191e323800e8bab)))) (q (q (q (w 0x3a2dfc5bf001d 0x34197400f8be6 0x1e003832e801b 0x2102005c00b065d) (w 0x12243d2432f8096 0x1a2a342c3790be7 0x1b04003800b001a 0xde416a831c8d0f)) (q (w 0x37415e468d8912 0x374345468f81ce 0xa0437a479981ce 0x1e9628584688deb) (w 0x13323eec5590465 0x2a420c4a506ea 0x89a435c413083a 0x1394291878d04f6))) (q (q (w 0x5ec10c822890db 0x1cf63a4873c90df 0x5e610a81790451 0x21c62a8854f0d9d) (w 0x1c34439c3830579 0x72c42848758732 0x214615985430a8a 0x22a43bc8430481)) (q (w 0x89243cc1df03d2 0xee428a487b8042 0x146c2a143b989fe 0x8240fe81c690fb) (w 0x21fe05786208413 0x47a440c4e3075d 0x5b40d2411f842e 0x141443e41a582de))))) (q (q (q (q (w 0x221628f85329107 0x18da443c34100e9 0x18de003800b001a 0x1b24003800b0cfd) (w 0x222e06882329113 0x1a2a38fc0f50e3d 0x1f2a446c0ef01ea 0x12ac38e47cb81f2)) (q (w 0x163e2c78596911f 0x21f22cbc215044d 0x12dc3b248918546 0x12740f387669127) (w 0xac4133885c912b 0x3c433548978526 0x9a42ff489981f2 0x10ac30a489b84d6))) (q (q (w 0x12dc26a442b8d9e 0x8ac2728532913b 0x9415e489f84d6 0x228e02181089143) (w 0x19aa452c50d0da1 0x1e4c0d548a7818a 0x3dc12248a98212 0x18de33b86369157)) (q (w 0x1d92456c0d10469 0x9d444748af897a 0x22ce00682be9163 0x22d625d819708c9) (w 0x141c1498851112d 0x1c005868090a3 0x1d72357c6af001a 0xa5c42e48978166)))) (q (q (q (w 0x15842c58308916f 0x7fc14b883e8613 0x30c2cb483f8416 0x6240d348b984d2) (w 0x22f610982b49177 0x34408386dd0f21 0x23062028686917f 0x2192461c51f0a61)) (q (w 0x22c4441876503d6 0x1d9c2558530918b 0x2c45048c7838e 0x232e2ac85aa9193) (w 0x1b7608386dd046d 0x1b26364800d1111 0x15223c9c793020d 0x7fc0e3488986b2))) (q (q (w 0x139411448cd8416 0x30c062800e919f 0xba417888b291a3 0x234e100808e9167) (w 0x234246ac0b3057d 0x79c0ce48d18166 0xc4a46bc46908c6 0xe5218dc31b0032)) (q (w 0x21ec11348d98166 0xf7e1ef852690f7 0x236e17880f90755 0x16aa46ec3870581) (w 0x1ec04748df8aca 0xa942a048e18402 0x98c11348e3897e 0x34430748e58186)))))) (q (q (q (q (q (w 0xd3c1a5845691cf 0x244009808e8697 0x118c22f8464869f 0xbea474c4fb08bf) (w 0x149a475c45d06b2 0xf1c28a4527849e 0x4c03a43c789fe 0x10ea009c08f0122)) (q (w 0x23be20f88ed86d2 0x45a478c35705fd 0xa5a479c0530172 0x141c3cd47cd8f9a) (w 0x32c004805a91eb 0x23de3fb8113022a 0x1462427c84f0ff5 0x12dc41f48f987ae))) (q (q (w 0xb417d483f8a06 0x23ee1d683af082e 0xdd4005800700b5 0xf5c3ab48fd86fa) (w 0x24060ca823a91ff 0xe40f38461033d 0x241602781169207 0xeba240c4810a2d)) (q (w 0xb023a8c0eb0ea2 0x128c38e49078096 0x1f5414b82b29213 0x44c01481169217) (w 0x243e409844e921b 0x8b2488c4db089d 0x60422649138302 0x11241cb4915894e)))) (q (q (q (w 0x89c27284eb0a6a 0x10fc2264535845a 0x209e0f58826922f 0xe6248cc0c50f0d) (w 0x2124433491b85a2 0x67a424c2150a02 0x10fc22f491d806a 0x1ed222fc4fd08f6)) (q (w 0xe4248fc4a30e0a 0xf0c28b492186fe 0x209c3be43c3891a 0x145e3a485450a86) (w 0x1e9a491c0bf0f0d 0xf2448d47a78792 0x1cee1da873a924b 0x67a493c3cb0fcd))) (q (q (w 0xfe429b492983ba 0x24b61bc84d69257 0x15f2497c47b10d1 0xde421d493184e6) (w 0x24d60b782309267 0x13b249bc0d70745 0x8c1c94939887e 0x864450493b8722)) (q (w 0x168249ec22d044e 0x12fc2a247dd8fba 0x1c361e6870c927f 0x118a4a0c37d0871) (w 0x12dc29f494385d6 0x1b437649458a06 0x251e20e854480db 0x74c0c24949897a))))) (q (q (q (q (w 0x253613885369297 0xbd446b494f8946 0x2546210854491af 0x254e25e842d0a89) (w 0x12c428d826f0a61 0x255e28d873e92ab 0x10ea4acc3750879 0x123c28c495b86de)) (q (w 0xeb41ab83ae92bb 0x257e1eb8112875f 0x1c6a3a1c3fd0e85 0xe5238dc4ff077e) (w 0x1ed24b0c393067a 0x162c182496389f6 0x259e143888a92cb 0x24da4b4c3f70731))) (q (q (w 0xdc1d6496b8b3e 0x13fc289496d8752 0x117e25b845e92df 0xc724b8c03f020d) (w 0x10044a7497386d6 0x1364271896c929f 0x1c7e20d871e92eb 0x25de1b882cf0629)) (q (w 0x1cc24bcc2690281 0x9ac394497b84d6 0x25fe1bf870c92fb 0x27248dc0bd1235) (w 0x37c0558219070e 0xec43a5800a813b 0x26061c183928e97 0x7ec0da81e3056d)))) (q (q (q (w 0x230e25188c29307 0x1a324c2c1df09a5 0x25dc3a5498780a6 0xbc602580e905e2) (w 0xfa23a5c3830eb9 0xc4a4bbc4130a42 0xb44189498985d6 0xe44271852e9317)) (q (w 0xf0a19ac3350672 0x9dc39843c389fe 0xdac244898a931b 0x1304267498b85d2) (w 0x264625e84cc931f 0x246a4c9c2fb0751 0xb44490491b879e 0x26561c283ac9243))) (q (q (w 0x112a4cbc3f70721 0x252e273844f1296 0x452056c0ad0e95 0x9124ccc0e70096) (w 0xfe41c8499b8a1a 0x267e1fc86f6933b 0x1d424d0c0bd0451 0x1d46286802b005a)) (q (w 0x268e0bd80ab0451 0x912457c41d115d 0x18824d2c5070546 0x1a8c0058007001a) (w 0x47e14e811e934f 0x26a605580b90c41 0xeac1d682f711b9 0x1a409f48dd8a12)))))))) (q (q (q (q (q (q (q (w 0x85c11249ab87fe 0x7e439149ad82f6 0xd6401682fe8e47 0x118a17fc313063a) (w 0x142c3b849af8a06 0x26c601281848ee3 0x1c005800d0ba9 0x2cc2aa45df8bbe)) (q (w 0x93409649b38706 0xda41b8800a825b 0x23d63a488f4849b 0x26d636d80d70465) (w 0x14bc0eb8247038d 0x540d949b78a66 0x4b40a949b98042 0x54e2598450825b))) (q (q (w 0x172a166c3f70599 0xb941eb857b12d6 0x13f431886290ebe 0x1862259c16f09f6) (w 0x123c289496b891e 0x188a4dec5011377 0xb9422d49bf891a 0x111c40749c182de)) (q (w 0x154431649c39342 0x18ac3f549c58f6e 0x27164e2861f138f 0x146c315883d1015) (w 0x27242a786309393 0x271431787b70c5a 0x16524e2c9c70c3e 0x1f6a2cac0ab0172)))) (q (q (q (w 0xdf404847db832e 0x13bc251862e938f 0x1d463a881149393 0x77c0e3824f1015) (w 0x9ac15c82b3039a 0x15d43af49cb8c56 0x20640fb86310346 0x11401686190b7a)) (q (w 0x5b40b7803b0092 0x12a438e41a381d2 0x20661e3862c8b7b 0x187c0d180e90229) (w 0x68e4e2861d1396 0x272431283f90de5 0x106443e46f389e2 0x24d4318827f0a0a))) (q (q (w 0x1bca4e5c16f0ebe 0x11620d1c1a30b2a 0x20622cac5790b52 0x27044df41a38346) (w 0x1d7c30f46f388de 0x16ac2ac87bd04d6 0x13f431886290de6 0x5bc28a87570a32)) (q (w 0x271430e81a30c4e 0x217c27886248347 0x18b20d1c1a30c5a 0xf3431283d709e2) (w 0x35c31341a38346 0x5bc4e587bd846a 0x141420c88c49033 0x1b9406886270c06))))) (q (q (q (q (w 0x17a40b380a70206 0x153c318851b0e7e 0x20642bd85630c56 0x271430e81a30b96) (w 0x18c44e486f68bd3 0x17a431283f90a9e 0x180e251892a8bd3 0x187c13584f10c4a)) (q (w 0x9fc11c45e98bd2 0xf4c06b82b30c46 0x13f428c86270c52 0x5bc135851309fe) (w 0x68c2e589c50c3a 0x188a27fc5e90c5a 0x144c31383d30966 0x202a259c5710a32))) (q (q (w 0x12cc30f462b89b2 0x187423784b389fe 0x13fe2f4862d138a 0x18b44e284b30c39) (w 0x123431644b38bd2 0x8d2246c4b30bd2 0x15c43de46f781ae 0x10c0d3856b0db6)) (q (w 0x5b40b7848d0c46 0x68c2e589c50c3a 0x25ac27f85e90c5a 0x5b62f4862d0966) (w 0x144c26d817b0f11 0x6043c741a3891e 0xdfc1db875c891b 0x12dc281879a8967)))) (q (q (q (w 0x17a619f82de89ff 0x18923dec54d0c61 0x18bc28c83cb09ea 0x7c415b481982da) (w 0x15bc49a81a504fe 0x270430c85ab0ab2 0x18a440c846f092a 0x18743d981bd0c46)) (q (w 0x6962b88627138a 0xf5c3ab875f0c61 0x187c4e2861d02de 0x1bdc2e545ab834a) (w 0x271430e816f0b56 0x18a20b7c5710c4e 0x1ef22d5c47b0de6 0x15e42d485ab0e4a))) (q (q (w 0x18bc0d2861f02de 0x5be2b8862702da 0x18bc0b784ef0c59 0xe0c44b416d82da) (w 0x69612e89ac82df 0xbc22bcc1650211 0xa5c3e042f1878a 0xf1648587d504a6)) (q (w 0x14622d5c5010235 0x13ec08d45cb8796 0x5d60ba81ba8c33 0x186a30ec17d0375) (w 0x1caa30fc16d09f2 0x172c312462387aa 0x138c1cb45cb8c3e 0x172e24385ca8c3f)))))) (q (q (q (q (q (w 0x186c2e584f30c59 0xd4c21e416d82da 0x142c3ed4353886e 0x186e02881168b97) (w 0x133c26b83550991 0x189601282de899f 0x189e254837509ad 0x1012314c37d0875)) (q (w 0xff44ac440584e2 0x18be1de871e8c5b 0x2482318c0bd1351 0xf3c05646f3876e) (w 0x1a161e48684815b 0xcd2197c3d5065d 0xf544c34335866e 0x1c7e1db898a8def))) (q (q (w 0x21b21fac3f50dd5 0x2f443a47258a36 0x1ef61b688fc8e57 0x11aa28bc5070a2d) (w 0x268a233c46709b6 0xde43de446b8432 0x18f4026868a8f7b 0x2066200898c8fb7)) (q (w 0x30c13b84030a69 0x14d600688c88807 0x270a19fc33f0a6d 0xf4428a84dd09be) (w 0x21b636d823490bf 0x24da43ac0b310dd 0x10c17281050dde 0xdec21e489781ae)))) (q (q (q (w 0x1dfe06b877e918b 0x1dfc1d084091265 0x62444b866d07a6 0x18d440c85f1014e) (w 0x21a432d80d70346 0x174c493866f090e 0x68c0de86728347 0x68c4b786708347)) (q (w 0xcf431241a3890e 0x128c48f844b089a 0x136c1e883d90be3 0x121c0d185130a32) (w 0xb9406783a28347 0x10e41bc83da819f 0x141c44843db886e 0x40c37783a08c6b))) (q (q (w 0x1dfe06b81048ddf 0x224625582750a6d 0x225e07480df0cfd 0x232600480030195) (w 0x235247ec2e50745 0x2e448248d5818a 0x37c0558112920b 0x24861e681169217)) (q (w 0x140c236849d0f89 0x1f161da899c88db 0x24d6014802d0755 0x1f2628482ef0f91) (w 0x8de14380d9046d 0x25ae1bb836f000d 0x41a4c3c4e7072d 0x4624c5c0d302c2))))) (q (q (q (q (w 0x5b4000411982da 0x7c41b284d68003 0xd9624787e482db 0x1d9223fc47f08c9) (w 0x13f435e47e589f6 0xdcc26644fd89f6 0x418f498d8952 0x268e20e85de863f)) (q (w 0xe1c28680f10759 0x26a625184d6875b 0x14ba19fc33d067d 0xf0421e49bf89ca) (w 0x237417d83aa9383 0x58406986ee9387 0x64c17b8468938b 0x1d242a449c98a12))) (q (q (w 0x272e163831e8a93 0x273627084e904a9 0xc9c22586250899 0x1192193c49f0936) (w 0x13ac40749cf88f2 0x2f44868227127a 0x1a8e27886a2901f 0x274608a8093022d)) (q (w 0x6a611885750351 0x1b024e9c1890461 0x62436e49d5890e 0xc441e5832693af) (w 0x121c26685190896 0xc4624f849b093a 0x13cc36287030ca5 0x127624d84a109de)))) (q (q (q (w 0x1b0224fc15f020d 0x412188c311093a 0x247411f449d8aca 0x140c2a04653847a) (w 0x247606b886c8e07 0x112a4ecc02305bd 0x1f824d8c44d1362 0x128429747e1806a)) (q (w 0xdfc3e2449b8936 0xfe41bf893a8943 0x126c1fc86a28f8b 0xc4433b85510d8a) (w 0xf2c1e983268623 0x1b0428c83110d82 0xa8c13643278622 0x34c36a426d8a0e))) (q (q (w 0xc444ea449b82c2 0x10c0d54311864e 0x19de01982fa864f 0xd9a351c0210309) (w 0x3b43d443678b1e 0x25322c7c383043a 0x3043d146c18802 0xc3c18684528183)) (q (w 0x47610e811c861b 0x67a10ec4210c69 0xa8c0ac803103ca 0x255c35e4635934a) (w 0x18d2362c5fb0d76 0x10844a046358842 0x1ea624489a88f47 0x185249dc26b0571))))))) (q (q (q (q (q (q (w 0x19d2148c6670522 0x146c300494d8aa2 0x255e39886e904ee 0x1dba4d2c54f0c01) (w 0xde4189476f8622 0x19aa4eac4831353 0x2d43a249db8096 0xb24171831e93bb)) (q (w 0xc7e188882c85c7 0x71a416c19b08d1 0xc4411f8289051e 0x60418f880a847f) (w 0x8543aa49df8f0a 0x18543d185c493c3 0x20ce2a7883293c7 0xc4a4f2c54b0d85))) (q (q (w 0xf541bc89e78912 0x27ae258845093d3 0x11e425b843f135d 0x23d618888f4935f) (w 0x179a3a4c3110e91 0xab24f6c6150802 0xb9c17141338266 0xf5449942e3858e)) (q (w 0x27be2a286ce85cf 0x273a4f8c4b70e05 0x273e281843f096e 0x27ce28382930a85) (w 0x112a4fac4e10895 0x273c35d49f788f2 0x27da4fcc1870312 0xc4414b49f7887e)))) (q (q (q (w 0x71e18881c6852f 0x1e0a145c3110515 0xc4413147838622 0x94e188825284c7) (w 0x1bc212fc31104bd 0xc443f546f18622 0x1d0618887408fd7 0x21123fdc3110ff5)) (q (w 0xc4442948458622 0x1d9e188876690a7 0xa9a432c31110c9 0xc4441e42a78622) (w 0x1ee618887b8907b 0x1a39ec3110e79 0xc443df40078622 0x82618882088f7f))) (q (q (w 0x32005c3110015 0xc44435400d8622 0x231e18888c690d7 0x239245bc311116d) (w 0xc443e648e58622 0x1ef618887bc8f9b 0xf12466c3111199 0xc4441f43c58622)) (q (w 0x213e188884e907f 0x145a459c3111165 0xc4417845178622 0x26de18889b685e3) (w 0x932391c3110e45 0xc444b5424d8622 0x14d6188853492d7 0x19aa188c3110a91))))) (q (q (q (q (w 0x1c32340db81b6 0x27ee079823a8a93 0x1c4fec00d0cd5 0x9361b88369049a) (w 0x27fe1b883690d91 0x1c006800b0d05 0x280e28388649403 0xae4502c267052d)) (q (w 0xa5c1594a07856e 0x281c0fc820304a6 0x340058548940f 0x141c3a4885c8a93) (w 0x1c00685ae90bb 0x238e47188648b5f 0x1d9c49fc2a5127d 0x238c26f82271413))) (q (q (w 0x562505c51b1162 0x20e0708083025a 0x27f2096c491121d 0x1d9a487c0070016) (w 0x5ac2dc49fd897e 0x122c2518452941b 0x28460c681b6941f 0x1cda509c17b0f09)) (q (w 0x1cde150874904c6 0x22a3aac1910ea9 0x81c0e34a1580f6 0xa640e34a1783f6) (w 0x7843b34299853e 0xdcc4c6853109ae 0x12fc269498d8952 0xcdc1328767142e)))) (q (q (q (w 0x146c254852f0a62 0x1eee3dd85d09433 0x4b250dc4211415 0x2fc2ea412d82f6) (w 0x1d5250ec5c7015e 0x2c2d74755842a 0xa2614481c68b5f 0x6ea4fdc19113f5)) (q (w 0x5ec0d284910e46 0xae4101828a834b 0x1c8c4224a1f8566 0x1c8e50f826f04c2) (w 0x6e2144c28f0511 0xf544cc4a1f8916 0xb2616489ca9333 0x10e23a3c29f0e8d))) (q (q (w 0x5540e349cb86da 0x128c4fa41558532 0xad24fac6e90916 0x6bc08b4a21919a) (w 0x288e0718112835f 0x289607980ed0d15 0x289e2fe80a70bc1 0x179224cc3d30931)) (q (w 0x1dba514c601014e 0x29c2e44a2b8f32 0x8fc1534a2d8bce 0x32211fc2150f1a) (w 0x326049800301ce 0x28be11387670b69 0x11920bbc1770f1d 0x1df408f4a318976)))))) (q (q (q (q (q (w 0x1dec3be411f838e 0x28d62ab89369467 0x230251bc37d0879 0x1a1a460c51d083e) (w 0x23041ed4a39883e 0xf6e36582770e7e 0x134a460c3390871 0x14b40fd8a3b8982)) (q (w 0x109c3434a3d8ece 0x2906015868a947f 0x290e251848b0899 0x71a522c4b1038d) (w 0xcf416f4a478f1e 0x26b44088a469493 0x6dc0dd81dd0ece 0x71c3ed8a10948f))) (q (q (w 0x1e3c10c8023057a 0x8b44088225089e 0x12440bd81a1135a 0x144024866a8f1f) (w 0x2d4131822c8fb7 0x28460bd8a46935b 0x17a224ec49d0b41 0x17a6227844d0046)) (q (w 0x291e26d84df0452 0x8b410b8173038d 0x21bc15e4a4b844e 0x5f4524412d825a) (w 0x1ed426d8a430896 0x123c29486ff123e 0xf6e20083da90df 0x8ca526c4670d71)))) (q (q (q (w 0xc240834a4f8db6 0x28f61b68a3c8613 0x123c0bd8a470a25 0xb0a529c49914a3) (w 0x284452180510092 0x1460bd846b0916 0xb7c27083fd0dd1 0x28445078a430032)) (q (w 0x1b2c1c5817b0916 0x285c496446b89e2 0x125c3c784a304ca 0x13d427886cb08d6) (w 0x12fc0fd87fc88d7 0x104c20e868683f7 0x7ec3b3880a8f1f 0x10b451f41fb8a36))) (q (q (w 0x11ac1c58a52885b 0x11ac27a865688d7 0xe2c24c886e8ffb 0x11ac3fe84f10caa) (w 0xfc41fe854888d7 0x36e07080da8933 0xafa070c40d0591 0x61c11a42c98fae)) (q (w 0x3b4079866a881b 0x21be2a686ca8ffb 0x11aa496c37505bd 0xb944b24a0f89f2) (w 0x284625384d292cb 0x24ca51fc29f0489 0x1dcc37a43d387a6 0x1f741d046fb8df6))))) (q (q (q (q (w 0xfc41fe86869267 0x23bc1f8868694a7 0x1a5c38487ed086e 0x1a5c38487ec94ab) (w 0x23bc20a868694af 0x1314152879a91df 0x1384521479b8a06 0x295c4774a598dd2)) (q (w 0x23be34b870914aa 0x71a52ac40f1389 0xf642494a319462 0x124e4aa829687b3) (w 0x146c2a0835d10f9 0x18ae31587b492ab 0x9ac24386ff1361 0x7341454a5784de))) (q (q (w 0x18aa52dc93b0566 0x14a43da84db14ae 0x1912315c4f9141e 0x68e27c862b0346) (w 0x23f2315c49d0741 0x1bba24ec043093a 0x1bbe069840f02b6 0x23f620782871265)) (q (w 0xa943b3888f10c9 0x12e4233486590fa 0x295e25c84d49267 0x23f252ec3dd0d0d) (w 0x23f6332861301b2 0xb5616a8183089d 0x112c0c1833f05bd 0x11bc21f84a3089a)))) (q (q (q (w 0xdac26b4a5f8602 0x147446682cf0a6a 0x233229ac44d0896 0x138429a4a619186) (w 0x14d6251880b1186 0x23f2531c8ef0c25 0x1b323fdc7fb0de2 0x1fee0d187fb1212)) (q (w 0x23f646188cd1275 0x9ac49dc4f90ca9 0x1fee27881a30ff6 0x184a532c20900e5) (w 0x122429a4a6781a6 0x16562ca82348a6b 0x23343d4c3790f51 0x297c35c4a6984c2))) (q (q (w 0x29841584a5f88ea 0x68c278867894d7 0xbac49941a38ff6 0x24ce1b58a568ff7) (w 0x295e25b84b90d91 0x13324a1c4b91285 0x29742a14a6d8982 0x12a447a8749097a)) (q (w 0x146c38e85330956 0x73c2264a5d8a0e 0x136426d880b1362 0x1ed4537c4870946) (w 0x22d40e3493b9276 0x29ce270851f14e3 0xe8c1cf80d501c1 0xcfc31240d585c6))))))))) (q (q (q (q (q (q (q (q (w 0x202c270844b089a 0x245a070c4870946 0x38c08a42e388f2 0x189628f8a44873f) (w 0x14da3b9c7730741 0x9e2312c5330c4a 0x65c51f4279848e 0x28fe0e78450922f)) (q (w 0x23124dac9b50ab9 0x1c242fe85c30802 0x1a5c0b0815d02c6 0x245e2858916918b) (w 0xe22097c3e3025d 0x1dc412a809b07ca 0x7c443409b8436 0x1dc61de87c887cb))) (q (q (w 0x1f123e4c215106d 0x120c3fd47c5876a 0x20de28588b48ff7 0xc42443c4831285) (w 0x98c08f43118a0e 0x20e0048082823f 0x14622f8c4870be1 0xf2c26e83910886)) (q (w 0x46c26c83f90a5e 0x20e19580828887 0x1d9a377c0a70ddd 0x10c3bf48b58f36) (w 0x20f444787489287 0x85428088290ca6 0x1ed426d85f09053 0x231a41ec3010be3)))) (q (q (q (w 0x1084432429d853a 0x1eb614087ac90cb 0x290a447c1e1038d 0x422521c4db02f6) (w 0x175a522c16b007e 0x1ecc2f84a758f66 0x24ea53cc38b14ef 0x105451c4a7b941e)) (q (w 0xa6404d81c69473 0x245c246876714e6 0x26e10a843f0a16 0xf6a48bc6b908f2) (w 0x59c30985fd0a52 0x12321edc5e102c2 0x230c40581c709c2 0x122426681e10ece))) (q (q (w 0x29ec1bc87a90946 0x29fe451863c94fb 0x245a540c5e107b6 0xe6c1d0885b019a) (w 0x35418249178716 0x10c1728475019e 0x11e4512809a819f 0x33c35c82e30306)) (q (w 0x166c2c589170816 0x29542ae85610c26 0xe2c1cd863d1502 0x29ec0d186890d7e) (w 0x29f434b86650d9a 0x26e53c85e10946 0x284c52c8a3d14a5 0x1d0441c40cf82f6))))) (q (q (q (q (w 0x11441b684c109a6 0xff41f882df0d0e 0x20ac18f84db0dd2 0x277c3b3826504ea) (w 0x33c04d87c90f32 0x29ec1c58a7d0946 0x55204dca790cca 0x1b92067c2991042)) (q (w 0x17841ed80d70dbe 0xa0c53d838b0736 0x29e436681a30136 0x133425d876681ab) (w 0x60c16f8375067e 0x11e421f82e30896 0x232c22d41558946 0x11d40c48231067f))) (q (q (w 0x55431e86b905ca 0x29ec1c580d500a2 0x1b340d1809b0506 0x26e53c8a7d0d2e) (w 0x23d2028c0510bc1 0x3564588a5d13fa 0x202c22682231415 0x10b447184db0946)) (q (w 0x146c244898d1162 0x298a205c61307b7 0x102a22dc0d901ae 0xe842d085590dea) (w 0x35433281a308b6 0x29e434b8a7b0136 0xf6e1ed86968817 0xfac1c682c513d1)))) (q (q (q (w 0x1b942f08709086a 0x15ec17085990ac6 0x231416587ad0aee 0x6241bc83db0c26) (w 0x102c20489450d72 0x199428d81a30d2e 0x29e453d809b01aa 0x297c45a86b88597)) (q (w 0xa7427f43db88ea 0x216a14ec51b0f36 0x1ae417281890aae 0x19941c583db053a) (w 0x29e453d809b01aa 0x1b640aa86b8853b 0xe2c14e861301b2 0x29ec04d80d50cca))) (q (q (w 0x202a14ec30114f2 0x6243d686131412 0x10244a286b905ca 0x146c0d182cb053a) (w 0x29ec04d80d50cca 0x7ec34b429d94f2 0xa7431e8a7b0136 0x290c47141fb94f2)) (q (w 0x2864458851b085a 0x184c4e280508597 0xa7431e81a30596 0x14653c8a7b0136) (w 0x251435c82e50df5 0xb2c30980510812 0x199414e863d03f6 0x29ec0d18a7901aa)))))) (q (q (q (q (q (w 0x672028c09b0a36 0x120c3fd893303ba 0x2441af8a528137 0x170c02c8629146e) (w 0x1661bc81f103ee 0x28aa04dc32f0135 0x35610a87c90f1a 0x23a20fdc92f1051)) (q (w 0xa7621f847b0986 0x17aa165c5f50bad 0x8da197c5cd014e 0xd7e20780d90ee6) (w 0xf6e40c87b70f75 0x8e2205c36f0871 0x5542fd42398312 0x35c3d982cb0472))) (q (q (w 0x68c141838b014e 0x10b441e8a74885b 0xf6c40c8a29065e 0xf6e49d80510716) (w 0xe2c1ed83d90be1 0x13b4006838887b3 0x1c2c2de821707e2 0x12342628767038e)) (q (w 0x10fc23d829d11d2 0x177214ec4fb0a36 0x8e414e86c5014e 0x2194516828101b2) (w 0xe6c19787bb0596 0x14e40d1838b0a52 0x13ec3ec851b0e7e 0x24ec1ec81fb11fe)))) (q (q (q (w 0x28e42d640a780a2 0x28e20fdc3fd14a6 0x7ec21e843706ea 0x15fc099814883f7) (w 0x5742bd86db0ad2 0x26c52986228267 0x4cc11b81890d72 0x103c34b863d00b2)) (q (w 0x16614380d9045e 0x195204dca390871 0x178451380a91032 0x161206cc0a700a2) (w 0xc7c3b386e90862 0x1f243cc878d044e 0xcfc3af4133842a 0x1b3409986650312))) (q (q (w 0x1ae423a82e51436 0xe2c49d815503f6 0xc0431e8051013e 0x40405388ef0346) (w 0x77c2a2413381b2 0x10741b684bd09a6 0x1c4c38e8a530ece 0x1d9c4ef41498946)) (q (w 0x1994266879903c2 0x12243d486f706f2 0x128c34b870700b2 0x52436688190bfa) (w 0x294c1b684d280b3 0xc7c15686e903e2 0x1e34113879904ae 0x7ee25182150f92))))) (q (q (q (q (w 0x7ec332818906bd 0x160c2d48457096a 0xb9442d85a10b3a 0xc040aa86b908ea) (w 0x1b34207828500b2 0x20642fe815d0292 0x18f4028809f0716 0x29c099861301b2)) (q (w 0x14650781a31276 0xc2c496405989e2 0xb8c0e789b0814f 0x28743a240d9887e) (w 0x22140e341338b8e 0x3430441498ece 0x68e20989a282ab 0x40a0fdc2990489))) (q (q (w 0x36439842378ab6 0xe6206cc4790946 0xb743cf82398042 0x52c4b5808c853b) (w 0x1f40ac414b8242 0xff44d3407d883e 0x11f43b042cb87e2 0xb5c228430b887e)) (q (w 0x77c0e3431f895e 0x52e030814a865f 0xb5c005800d0579 0x5ac4b8433f85ba) (w 0xf6e06b879c87b3 0xcfa216c0770119 0xaf44ce445b86a6 0x2c003800d0582)))) (q (q (q (w 0x10f41a983f506ea 0x14621fac3cd07f2 0x124c4aa44ff90be 0x121624287528927) (w 0x71a2abc8cd056d 0x72c269455b8976 0x147419f45698956 0x11a22bbc6e913ea)) (q (w 0xf4427f440d881a 0x15fe1ae84d289ff 0xe5a2c1c36d1396 0x28ea2c2c4510d46) (w 0x9861308853119a 0x161419f859d86da 0x9bc27084e30a3a 0x128c1fc892b0a5e))) (q (q (w 0x173620989448b53 0x262a2ebca7f0d2d 0x17d634b85eb8086 0x1c4c2fdc4f30cb1) (w 0x13cc32246a387f2 0x274a322c6a30a9e 0x58c33282ad0e42 0x184c2e1823d050a)) (q (w 0x7c40ee820103be 0x13041b684d30136 0x16140e3833f05ae 0x26e33c863d04ae) (w 0x72c18f85830d0d 0x1b3435c809b039e 0x138c28f851d0c8a 0x3644df84d909c2))))))) (q (q (q (q (q (q (w 0x128c38986e90e62 0x8a204dc5a907f2 0xdb426084cd088e 0x3662718397067e) (w 0x158435e82c512c9 0x88c08482e310c6 0x11dc02180d9013e 0x179434d814902ce)) (q (w 0x14a44ab87150e2e 0x128c4df87131122 0x1c34398826b0a3a 0xfe437484e30f4e) (w 0x18dc1c783528403 0x364111831f10c6 0x2244100854f0292 0x147427084a3137e))) (q (q (w 0x26c374873104d6 0x11bc4b2420187f2 0x11342b086b9058a 0x88c2eb82e310c6) (w 0x59c02180d9013e 0x17f42f086970292 0x1e9c100863d0cf2 0x138c28e826b0e1a)) (q (w 0x1ba439889bf09c2 0x100c1fc88910946 0x214c312409b8136 0x285c4c781c681b3) (w 0x128c270851f02ee 0x5944b841778916 0x1ba40bb85768403 0x28d204dc09b07f2)))) (q (q (q (w 0x31a0bbc18905ca 0x110c04d431f8126 0xe3e1ba89a68137 0x119c2cd82e1126d) (w 0x1b7408381870aba 0x22440a4457781ae 0x126e207849a8293 0x1f9443e84bf136d)) (q (w 0x14bc25489a70826 0x146c27d88af0596 0x5de23a81768b07 0x23f22d4c5f10d49) (w 0x13cc32585d784d6 0x197a2f8c09b00b2 0x17c43524625909e 0x9e22f8c0590136))) (q (q (w 0x15a412381df118e 0x107425e854509a6 0x1c7420082cb06da 0x1aa4380851b0e26) (w 0x1a942f8866f0a9e 0x15a602c809b0a52 0x247c070859d0595 0x15a404d80590946)) (q (w 0x10c24d860c8b3b 0x14441eb85d902ae 0xb9453782790492 0xd7434f8767038e) (w 0x72c25c81e106c2 0x1aa41b684d7099a 0x3842c184010596 0x1a442518487123e))))) (q (q (q (q (w 0x167433785690c72 0x2642070c09b00b2 0x1c4c24582cb06da 0x19bc2a786a90e02) (w 0x26c02c85290b3a 0x26c02c85a901c2 0x9260ff885281c3 0x38413cca690a69)) (q (w 0x126e3bd874886bb 0x122426684bd0595 0x1aa4380871306f2 0x1a92288c5290a9e) (w 0xd7433785110f66 0x26e070809b00b2 0x38604781d50025 0xc1c18180110575))) (q (q (w 0xb841ce840c8023 0xd7600382c08607 0xe7635e84710d35 0x252a206ca3f0b09) (w 0xb418945118176 0x3142ea4529863a 0x160e0ad81068ad3 0xef41d4458581a6)) (q (w 0x70c0e3459d8832 0x1484291883708c6 0x12dc41f870309c2 0x1ab428684790526) (w 0x70e35b86c70cc6 0x10642a888930d85 0x1ab428681c30cea 0x70e35b86c70cc6)))) (q (q (q (w 0x1afa22fc45f0d8d 0x70e35b845f0386 0x14c40e7830d0d19 0x150c36187490956) (w 0xea43e786750aa2 0xeb4286896d0b4a 0x125c0ba430d8832 0x145c481820300aa)) (q (w 0x253414987ff0a8a 0xc34272851b0d86 0x14344b685a50752 0x19d20bac419075a) (w 0x13cc328855110a2 0xbec1ac87650d86 0x14341d4896d02ea 0x1a820bac41908aa))) (q (q (w 0x5d41bf820389e2 0xed410141758cc6 0x1ab436381c302ea 0x1afc4b186c682eb) (w 0xed41d4417582ea 0x213c33a41c386fe 0x15c435f89e50a9e 0xc3625c88568407)) (q (w 0x198c356820302e9 0xe64288839082eb 0x1a9c34286988407 0x118c01c819c88bf) (w 0x974466449788ca 0x14463ea86f1108a 0x1442d2c4f50d95 0x16a60f187f880a3)))))) (q (q (q (q (q (w 0x1a722f8c3f10dd5 0x5842dd46458136 0x9bc29b465182d6 0x104c4f944ab8956) (w 0x19d617483a88cc7 0x19d2346c35909a5 0xb0233ac417077a 0x19d446d83ad0636)) (q (w 0x14341de836905d2 0x105c47642e9882e 0xf424f431b877a 0xaf445989d4807b) (w 0x2c00680071402 0x1644d34369877a 0x16c08b43ad8d5e 0x14143b2449f8196))) (q (q (w 0x127c3f780068d43 0xf0447b80e901be 0x127e1f8840107fa 0x1a8e1a8800b05f5) (w 0x1ab652984f30931 0x10441a9838f1381 0x1a1a1c7c3c1086e 0x27041e384f306ea)) (q (w 0xf0421b841106a6 0x1b0e1ba85488d6f 0x10dc1a984110d6e 0x127e1e0849f1382) (w 0xd4c4e0854906ee 0x1adc1e084370822 0xdbc35646b78716 0x105c2798a528d5b)))) (q (q (q (w 0x1b161e383c10876 0xe2c1e386ad093d 0x105c24c46ad8d6e 0x1adc356843b0d8a) (w 0x256c24f44998782 0xf041fc82cb082e 0xfd41c7449f8932 0xe3e2eb8499093e)) (q (w 0x42c17d85530019 0x287c24288c90196 0x16a44be83c107ea 0x7e415b81eb0eb6) (w 0x138423f410b871e 0x7e415b81eb0b52 0xe1c38288fb0a5e 0xce406580df13a2))) (q (q (w 0x42c1fe89c1066a 0x7e43ad83c112fa 0x13cc32340cb871e 0x44c48680df0d16) (w 0x25f41e383c10196 0x26e430d40cb871e 0xf040fc85a90196 0x214c39440cb871e)) (q (w 0xf043f7838f0196 0x42e282859c8197 0x2c45982bd13d1 0x1fb418d8007001a) (w 0x32e1e085f10196 0x192a18dc41b01f5 0x22021c3c4f109e6 0xfd6297838f89b2))))) (q (q (q (q (w 0xa2a1d3c3a705f9 0xe44e7426f84de 0xcfc4cb4039935e 0x60c409879e88ff) (w 0x1266061873a890b 0x127e15f82c10751 0x154e33080590cbd 0xac207ec09301f9)) (q (w 0x94c525459d8392 0x191e04d864c8c37 0x1972257c4af08a1 0xfec1cc465d8f6e) (w 0x10441f784368d5b 0x12661fd84988d6f 0x1b161e080e50e99 0x1b1e15987410571))) (q (q (w 0x1ab236cc3b50721 0x107c04146ad879a 0x1b7620b896c8107 0x1b2a375c41112d9) (w 0x6440d946fb8136 0x26c27785e28367 0x1c0e05d83948e03 0x85441d80350ffd)) (q (w 0x1c160738754806b 0x1c1e06e80e70d01 0x1eaa385c0b50221 0x1aa2387c3010e1e) (w 0x196238ac65909fe 0x1e4c0d5471782f6 0xc3617a830c8e3b 0x6fc0e481d3099d)))) (q (q (q (w 0x1af427e8480899f 0x12040bb87108903 0x1ad2240c6410d9a 0x164c33447118772) (w 0xf2c2f287110902 0x1aa436687150e2e 0x1cb40bb84fc8903 0x5dc23d86bc89fb)) (q (w 0x144c3f8837f0d6a 0x11ee32084fd0796 0x24ac388c4f70d9d 0x840c28445039e) (w 0x87c27e851308f6 0x16ac33441cf8c82 0x1c3c34d41cf839e 0x73e36685e5039e))) (q (q (w 0x252a012c0250471 0x121c267423985a2 0x11ee2438776888b 0x111211cc2390eb9) (w 0x87c0c283d10fea 0x10962128994888b 0xf441fc80250889 0x73e36681cf0e22)) (q (w 0x19fa1e8c3cb12b9 0x1b32077c0ef01ea 0x1aa424081cf07a2 0x5f60be867e81eb) (w 0x24c286802901f5 0xec433a831501de 0xfbc45986c913fe 0x3be1db837f059a)))))))) (q (q (q (q (q (q (q (w 0x11dc21f89c90c81 0x3ee34d846f073a 0x104419f89970d91 0x19020e7c37f082e) (w 0x1a6c23b80fb02fa 0x1b2444b83b081f7 0xdfc16680ef07de 0xb443798021076e)) (q (w 0x185a077c6a90966 0x5f60ad82b30516 0xa2c334888b0c2d 0x1b6c158827f0512) (w 0x424454855d03e2 0x180c438417d82fa 0x3ec021817d0cfa 0x2cc11186410c02))) (q (q (w 0x1aa40bd81810186 0x3bc34d809f02e2 0x3d42f285fb01ea 0xfbc1fb86a281f7) (w 0x23740bec4370876 0xeec44b81cf0756 0x3bc354802101f6 0x3ee27786ce81df)) (q (w 0x3d41bf80ef109a 0x10c45d40ef8d52 0x1aa41da80ee839f 0x142417a87c681df) (w 0xc561fb8958859b 0x3bc35a809b01f5 0x25c09e40ef81ea 0xe0c46c40f58126)))) (q (q (q (w 0xe0c1e488d881f7 0x21c433e439d85a2 0xede0e883e48757 0x6d215dc3330575) (w 0xbbc4ea4333841e 0xb4e169870285df 0x270a05bc0b70d59 0x6443944458836)) (q (w 0x2dc48681170726 0x24c259401987f6 0x120616b89688727 0x1b619283ff00d9) (w 0x31a042c1ed0109 0xdb436141ed8006 0xf2c235864a899f 0x190a27ec4870a32))) (q (q (w 0x1dcc3c845ab90d2 0x11ea2fdc0d7081e 0x17ec1e98605059e 0x136c2d587e90b9e) (w 0x5dc32481890fb2 0x173c31984870b56 0x15c4326864f0fd2 0x191c42a43d389fa)) (q (w 0x13340ff84c888f7 0x13f62ba8790899b 0x135a2bac9630ca9 0x7fc12f44cd899a) (w 0xf4a2d5c7830de2 0x19542ba8659037a 0x7fc4298a6087a7 0x11fe23f85488aeb))))) (q (q (q (q (w 0x27da186c5090619 0x17ee19f85cf894a 0x181607b850d0765 0xbe2042c3610109) (w 0x1b5a1b0c9af0072 0x13ec3ec46338dce 0xd541a8863289f7 0x18ce25389f686ab)) (q (w 0x382249c5050925 0x241a321c1fd00f6 0x10a4350464780a6 0x11e41864649897a) (w 0x133e2678434861b 0x2162326c505116d 0x143c1e940bb8176 0xc841bf847e87a7))) (q (q (w 0x240f6447f864a 0x104420b854883db 0x195c1fc84ce8a93 0x17c432b44cf8a96) (w 0x11fc2a4854b099e 0xc1223fc3d30caa 0x11fa15dc3070576 0xb2c3894305876a)) (q (w 0x1aa404d869d0c92 0x11fe2a8854f0d4e 0x7e00f834105bd 0xd0607380dd0c41) (w 0x72e12381cb065d 0xcbe2ed80a50bf1 0xd5e17c83571111 0x19616c8065068d)))) (q (q (q (w 0xb6628582f31059 0x65c2e581eb0489 0x91c11344cf8a16 0x2644174247842a) (w 0x165a04ac095048e 0x13b4125824f100a 0x85421f850b012a 0x65c48a81c6812b)) (q (w 0x902123c095087e 0x142c12382150126 0x11340eb822a8127 0x24c51881d78302) (w 0x10fc2858095048e 0x17a43c34093842a 0x20d204ac18305aa 0xcac11581c70712))) (q (q (w 0x113417c85e9094e 0x91e001818305aa 0x29cc2998a490895 0xdc26787670946) (w 0x142c16c819b0f4a 0x92e21f848d042a 0x92c25182bd0895 0x24c10a843f012a)) (q (w 0xe262a586a88497 0xafa226c54b0cfd 0x118c2e5819b048e 0x85421f850b08ca) (w 0xaf2123c4b70126 0x113c01185e905b2 0x85421f818103ae 0x1f5c3d240238126)))))) (q (q (q (q (q (w 0x85421f850b0336 0x12362a5868a83af 0x19fc267c66b10d2 0x91c125809303ae) (w 0x25610a843f012a 0xe0419f87770015 0xdc122824f09da 0x71c10a846105f2)) (q (w 0x25421f8837122a 0x19aa0ebc4b90a16 0x66c0c180ef091a 0x113c3cf82bc848f) (w 0x128c43482468497 0x66c12584b70716 0x10fc04981d708d2 0x2284225850b012a))) (q (q (w 0x75c234819b0496 0x142c04a8093087e 0xafc0c1824a83af 0x10fc23284630336) (w 0x66e28580950126 0x112c26583c90625 0xb6416a82d1057e 0x10fc04a819b03ae)) (q (w 0x133c52b40958126 0xc8c1968a7308c6 0x92c0c18181057e 0x2541bf84ed0126) (w 0x66e285843f042a 0x75e28582f71059 0xaf416d84b9000d 0x295c25184ce848f)))) (q (q (q (w 0x113c22581830646 0x8c0e38763048e 0x142c2348463032e 0x75c0cd8093042a) (w 0x29c20cbc43f012a 0x113c16d80070ec6 0x142c01182bf0306 0x75c0cd8093042a)) (q (w 0x2540cb82f5087e 0x1c16d84ae8047 0x11e401140938306 0x60413a822a8047) (w 0x65e291846c812b 0x15f20a9c18102a5 0x179a0cdc28904a6 0x1cf415341d782c2))) (q (q (w 0x176a123c2150f1a 0x18ea125c5d900b2 0x27aa127c63900b2 0xcfc22542a78302) (w 0x1a9402c86b085b3 0xfbc1fb85ae85b7 0x1186059856885ef 0x296a234c2d10c65)) (q (w 0x2942bc448d84d6 0xe7e1eb839e895f 0x132e1f783f70d0d 0xb2a267c4f100a1) (w 0xdc1d342cb87f2 0xe9e0758706806f 0x2502230c0bd08c1 0x31424245338802))))) (q (q (q (q (w 0x15262908662890b 0xbba1c2c3850dd5 0x10a41aa42ef877a 0xef628688aa86ab) (w 0x1b20cdc28f0335 0x39c3a8406d800a 0x65e27081968853 0x1aea0e7c475039d)) (q (w 0x173a2b4c69908e2 0x77424b4579859e 0x173224bc4d108ca 0xf7431144d18a42) (w 0x5ec19943dd85ce 0x1df40ee84648667 0x19b2232c50309c2 0xdd421c457d8aa2))) (q (q (w 0x1a6423b863e8b2f 0x173613f87dc8b97 0xc343b882cf06d1 0x208a177c45505de) (w 0x9dc0a24369837e 0x2402e45cf8802 0x13c43374005800a 0x202a311c6790bd3)) (q (w 0x193e2518633903e 0x198e282841912d9 0x125a058c0b11301 0x118c0c1817b014e) (w 0x27dc171843f0a12 0x13d434c40a788f2 0x167411242e380b2 0x1314272819704a6)))) (q (q (q (w 0x65e2a2854308ba 0x1fdc08a802d0889 0x111607286c50782 0x1aaa22ec37d11a5) (w 0xdc417d44638136 0xc8421a89750752 0x18fa17dc4e309b2 0xf3440343718136)) (q (w 0xd561aa843a892f 0xf4431f8a0f0d4d 0x1ecc34c43d18c7e 0x5dc2b886b2898b) (w 0x13141e887e90bc6 0xf440de86ba87a3 0xf443db866687a3 0x13c425986a687a3))) (q (q (w 0x4841f983e88967 0x243a582fc8243 0x195c24482d485fb 0x17fc17680a50cd6) (w 0xfbc1fd84e7121e 0x249424082fd0eba 0x13c435383c9013e 0x1e9a052c3d10d96)) (q (w 0x1a9a17ec38107de 0xf4436584f10d0a 0x9fc29e89ee898b 0x1b6c2cd83a50466) (w 0x1dfc17f88f10aba 0x131401d830f005a 0xb4405282fd049a 0x1a9c1e480d708aa))))))) (q (q (q (q (q (q (w 0x1acc1e886cb09e2 0x9344f340a585c2 0xf2405282d105fa 0xf4436584f10d4e) (w 0x13cc0bd8656814b 0x195c2458332849b 0x21d440342ff89e6 0x13c4365430f8fb6)) (q (w 0x14c4ed433387a2 0xe963dc85c480a7 0x109e29084270a85 0x6e415c85a904bd) (w 0x1a9c18789208373 0x97e1e886cb0666 0x7ba187c4970225 0x11e40cc84670066))) (q (q (w 0x66627f86ca8067 0x7be19986a7061e 0xcfc1b7807f011d 0x3ec0fe83e507de) (w 0x1f8c335805b0e56 0x7bc1cd81470a8e 0x99c3e8890d04be 0x45c19986a7101e)) (q (w 0x2ec27587e2828f 0x51c30a80db0177 0x7bc19986a7022e 0x243433540db892e) (w 0x51e1e7816f11e6 0x1a9c0a380db0331 0x13fc35340db8666 0x107419f41998666)))) (q (q (q (w 0x3ec438862907de 0x2434335805b0e56 0x1b2c19986a7022e 0x1a9a0ccc25f0332) (w 0x843ae41ef8666 0xbcc487866b0702 0x14c18e831906d6 0xb4418583cf015a)) (q (w 0xde42e540218af2 0x14941c0893880a7 0x221c0e3890f0436 0x11a421f850b106e) (w 0x262448741fd8af2 0x15e402982fd0792 0x11bc19986a705a2 0x18fc23986bb0b96))) (q (q (w 0x7f60fe81ee80a7 0x86e436856b034d 0xdac0c383170076 0xbf4487425f8ff6) (w 0x178c06b825f05e7 0xb44010857902e2 0x1acc19986a70616 0x18fc0fe866705de)) (q (w 0x15e4179402180a6 0x8417583330d4e 0x3a406f866a8043 0xe041f7870c81bf) (w 0x94168819883fb 0x6406d89a10cf6 0x13ac1e680bd0732 0x664bf86b30e1a))))) (q (q (q (q (w 0x1acc06d81990cf5 0x45c0a380bb01be 0xfec1e680bd0226 0x54a00cc1ef0032) (w 0x1d84353402585ae 0x194a06dc4f1049a 0x1e544c540df904e 0x19c3d0414781a6)) (q (w 0x7e00f81da82a7 0x23a008c5870021 0x15430e408f80d2 0x666278864a80ab) (w 0xe1c32b86ff133d 0x19641e9865509de 0x76c182819883b7 0x76c23d83d30caa))) (q (q (w 0x19da0ccc3d30caa 0x149412a41db86b6 0x24419d8074849b 0x99c0e581e910f2) (w 0x10742d6407584a6 0x15140e584d284bf 0x1abc20e84bd06da 0x128c40583f107fa)) (q (w 0x662175c51b0dd2 0x104c21b42ef878a 0xc16129819885e7 0xbae17584ef0d65) (w 0x1acc27985d70331 0x1ad42a7854b0ce2 0x25ec0cc42eb85d6 0x9ae1358198861f)))) (q (q (q (w 0x94c30d8733114d 0xbfe04d82fe862f 0x1aec0c9818f062d 0xbfc0c3879705ca) (w 0x26c00c85e301ae 0x4b405982c2831f 0x1a6424880db00aa 0x26c0fc818d031e)) (q (w 0x69434c405585fe 0x15418b802b031e 0xc5a02ac2ff0136 0x154333818b0322) (w 0xaca02ac09b05fe 0xa4206dc2530336 0x4b633386150ffa 0x117a06dc0db0ccd))) (q (q (w 0x15942c2803b0086 0x4b420783a10b42 0x8ec36780cd1232 0x17fc10a838b0ffe) (w 0x642f186671172 0x18fc333828f0ff2 0x2cc45340db81b6 0x85448c8898825b)) (q (w 0x66c452418f8d66 0x199c06d86b3031e 0x1a6436f894281b7 0xed435980d70792) (w 0x63e04f80190bc6 0x1dc1bd88010515 0xec34c85c50c2a 0x1dfc4a1816502b6)))))) (q (q (q (q (q (w 0x9fc06b86df0dca 0x1a6431786148327 0x414081804302b6 0xa2c129876c8207) (w 0x56c370419b852a 0x66c30a80d1034b 0x17fc00c85e304fe 0x1d20cdc09f0186)) (q (w 0x171401d8879003a 0x9fc36f803d020e 0x56c06887d104d2 0x185400c85e31136) (w 0x89c114878d0516 0x40a01ec0db0c7e 0x66c01e40758dbe 0x94005403d81b6))) (q (q (w 0xebc30a828b084a 0x63c03a80cd01a2 0x9fc00c85e3013e 0xa2c1298912804b) (w 0x12cc34c4103852a 0x56c36f81070086 0x40c30a418f81a2 0x178c012818f0337)) (q (w 0x17fa012c27f0032 0x1fca012c0250932 0x17fa0fcc1030f9a 0x7e404f80c30326) (w 0x8cc2bd859f0742 0x178c01286b301ae 0x66a012c27f0032 0x9fc00c85e31116)))) (q (q (q (w 0xbac0fc83a08327 0x185444d80d1031e 0x167c0c18103045a 0x4b433581930af6) (w 0x13a42758219004a 0x18fc13f803d09be 0x9606d80190bc6 0x60c11687c10fa1)) (q (w 0xf609682190cd6 0x11f401041039232 0x1b3c21585448043 0x8c422c84b50a76) (w 0x1acc36d85a7115a 0x6240e781770ad6 0x22b4215864c831f 0x1b6c29c80190bc6))) (q (q (w 0xf7c4fc81a70ad6 0x9743c685091272 0x10c1148171044e 0x64e00c85e30d32) (w 0x642f181650749 0x14f436f419b9136 0xe84170846d0d9e 0x41c2ae859b126e)) (q (w 0x35c10d81870336 0x1aec21f81930d66 0xe7434c8043031e 0x178c081866b0706) (w 0x5c412e878d0032 0x9401e82270452 0x4b431f80db00a6 0x1c740b683088207))))) (q (q (q (q (w 0x18541048a1482db 0x64e0b2815b0b8a 0x49c28488d7067d 0x3444d986b30c2a) (w 0x64c0b680cd01ae 0x11041db818f0d76 0x141628449088e 0xe0c1ce83970d32)) (q (w 0x178c11789190cd6 0x9a412e889b0032 0x89c3e8822902e2 0x36c0298025007a) (w 0x16081812d0c7e 0xe5c1c189190581 0x14021869905a2 0x9401e80190bc6))) (q (q (w 0x16081812d0c7e 0xf61c286dd0015 0x56c45f803b0d09 0x642f1862f0c2a) (w 0x198c36784990bfe 0x1aec0c483b506fe 0x1d2081c63f0a12 0x4b60c485950a76)) (q (w 0x1854040841b02b1 0x27c09680cd01a2 0x5c411282290fa2 0x1aec0818699031e) (w 0x178c31f84df0a12 0x9402980db0032 0x198c36784990bfe 0x14e1da837f000a)))) (q (q (q (w 0x27c068828700e9 0xf420d89610c2a 0x17fc367805312da 0x18fc1da84990cc6) (w 0x1406d80190bc6 0x8435d405386fe 0x14c00c85e3014a 0x144430a402181b6)) (q (w 0x140c0cb830280eb 0xe8436781870812 0x166c1438235126e 0x16142ae86df0db6) (w 0x5dc35d843f00ea 0x18fc01086990086 0x14c35980d7004a 0x8600c85e301b6))) (q (q (w 0xabc16b81d114c9 0x8b41fd8397028a 0x30c113821709d6 0xc010889b0bfe) (w 0x2452002c025000a 0x1ada010c43f08f2 0x13741234025876a 0x1d62fd863680a7)) (q (w 0x662011c0230331 0x43c05d40818e4a 0x15c41718692814b 0x1ecc3f383cb0d22) (w 0x40e20a812081b7 0x1762090c2ed0625 0x13c41c4412d89e2 0xde4478843a82db)))))))))) (q (q (q (q (q (q (w 0x64e27886a8831f 0x1b220cbc4f10bed 0x1fac0cc419b8a96 0xac014823a83f3) (w 0x8ce27786988437 0x66211ac8b90331 0x1540024253918e 0x178a002c6b303de)) (q (w 0x20fc49440558032 0xa3e3ff82b10e6a 0x185a148c7e90bb1 0x1642fc42958a9a) (w 0xfcc00342af8bee 0x98c0a242e387fe 0x17dc05f887e85db 0x864059822a85ff))) (q (q (w 0xc2626189468607 0xc5e3df8a050f71 0xa9603d82a502ad 0x93219dc0d711cd) (w 0x2c1ae424d84a2 0xd6e2a683d084a3 0x28321aec3fb0161 0x9a40cc437b82ce)) (q (w 0xc5e18b819884d3 0xefc12784f50665 0x93e49386390fce 0x662072c0e50225) (w 0x107417b438590f6 0xdc21c3c43b087a 0x18f41da863b09de 0xbcc2d74371849e)))) (q (q (q (w 0xc541c3836d05ee 0x18e2179c64106e2 0x93c31e82f789e2 0x92415942f385e6) (w 0xd3c02e4249856e 0xb44101434f8122 0x30c0cc4203879e 0x1fbc31685ae86e3)) (q (w 0xbcc2a5863f0be2 0xbda1c3c24f0c7a 0x93c31e8387076a 0xbce2a582f285ef) (w 0x18fc04d82f70c75 0x93e127863d05e6 0xbce25f89850a81 0x66205ac0b50331))) (q (q (w 0x8640cc42f790ce 0x55c0e5808a8433 0xe1e3c5819882af 0x109a061c0c305d9) (w 0x9cc0cc42ed8546 0x5fe0bf819884e7 0x6620b9c1730331 0x8a40cc4225844a)) (q (w 0x90e12181988453 0x6621c4c6d10331 0x9740cc4227844e 0x99e133819884bb) (w 0x66205ec0bd0331 0x8b40cc422b8456 0xe7637c8198845b 0x31a1d0c6d30331))))) (q (q (q (q (w 0x2fc0cc40c7843e 0x2be0578198817f 0x662055c0ab0331 0x2e40cc40b38166) (w 0x31606281988173 0x66210ac2150331 0x9940cc4217842e 0x5ee0bd819884cb)) (q (w 0x6620c0c1810331 0x87c0c241838306 0x88e1118198830b 0x66213bc2770331) (w 0x1e140cc427584ea 0x98e1318198874b 0x6621d7c7690331 0x200c0cc43b78faa))) (q (q (w 0xf4e4308198878b 0x6621efc8150331 0x1e340cc41cd839a 0x10962da819887cb) (w 0x662215c7670331 0x20ac0cc44378ede 0x11063c381988877 0x662223c7b90331)) (q (w 0x87c13e44499022 0x1156406819884fb 0x66222cc5470331 0x1bf40cc416f82de) (w 0x119e44f819888bf 0x662234c8950331 0x23440cc446d91ca 0x11ee3e6819888e7)))) (q (q (q (w 0x66223ec8490331 0x24c40cc44979236 0x12ce4bc81988933 0x662261c93d0331) (w 0x2740cc44c58e72 0x13fe4918198813b 0x662284c6310331 0x15540cc450b9342)) (q (w 0x14ee10f894a8a4b 0x6622a0c97f0331 0x242c0cc45479032 0x15e648281988aab) (w 0x662201c4030331 0x23540cc458590ea 0x16563e481988b0f 0x6622cec9dd0331))) (q (q (w 0x8fc0cc459f93c2 0x16a64178198847f 0x6622d6ca1d0331 0x28bc0cc411f823e) (w 0x168e2d181988b5f 0x6622daca130331 0x25f40cc45cb940e 0x186e39b81988baf)) (q (w 0x66230ec9ad0331 0x29440cc462d948e 0x35606a81988c5f 0x662318c21f14dd) (w 0x4cc0cc42d585aa 0x103610f840c8267 0x6620a4c1490331 0x14440cc4485890a)))))) (q (q (q (w 0xc7e10f831e8a23 0x66231cc70b0331 0x3ec0cc463d8e0a 0xd601a819881f7) (w 0x662246c48d0331 0x24c0cc4247848e 0x18fe48a81988127 0x66204ac0950331)) (q (w 0x87c0f6446188c2 0x190648c819883db 0x662153c2a70331 0x29c0cc41fd83fa) (w 0x173e2e78198814f 0x66200cc0190331 0x5e40cc464b919e 0x2ee05d819882f3))) (q (q (w 0x66202ac0550331 0x14c0cc4005800a 0xc0e181819880a7 0x662052c0a50331) (w 0x87c11c42ff85fe 0x8601081988473 0x662101c21f0405 0xbac35840c38186)) (w 0x1a940de869e8333 0x14602886b0843f 0x257c03f095d 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008532686258180),(2,9298122889581065871412),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,983023526947101451548082380870),(9,62871669684270893469147278),(12,138548733771828),(15,584371778990724007074964283556),(16,15503564852),(17,15503646772),(18,14698602709),(25,8781690615065086386311),(26,1148524020133584948),(27,1035947224730230935),(28,17114652807),(30,9076770979996205940871),(40,136353804124245),(41,7785390790849267400756),(42,138546787024920),(44,16979255381),(50,71334740884036637108084869),(54,923324795566850181),(58,8523377663884393971776),(62,932349587141869713),(64,9408969986661927780404),(65,932332544510337159),(66,131402243891334),(71,7674768869354344947854),(73,9335070434673411792948),(74,1139508573870653492),(77,2072663),(78,968358592548855860),(82,7859002109165579575348),(83,71939794170722952454520884),(85,84122639949876),(86,117111478493331),(87,86321663205428),(88,990910679572783251),(89,117107988783156),(90,86321931657268),(91,117111142981785),(92,84122639835188),(93,7969952790684990742580),(94,117108257234996),(95,86321663090740),(96,990910679572783237),(97,8117526754820881481780),(98,117107988668468),(99,5756068780064155664437),(100,7822243731756700311687),(101,139102650900633),(103,67102135271649454511538321),(106,77078171409736024206540852),(108,139102986444974),(109,2039880),(111,74357756485899307592335528),(112,62871669742819887648219278),(114,972895727683575956),(119,139649050722388),(122,846763051743076492),(125,972894630654926900),(126,7895918115861831000198),(129,1126020317460029597),(133,1148536116573970630),(140,2150128559605231334346751075393563),(141,16712122581),(142,63475357754257671850197139),(143,9408623198495705374772),(144,70125667467950870096281735),(150,116558434082840),(151,1004404982089474194),(153,76471310283577087125323800),(163,3210048756535586398216),(164,139102986289204),(165,48060594305461619596001413),(169,936843840786145422),(170,65894058146376852752597022),(171,549702505054443882790092112008),(182,139652204830841),(183,972894630990471220),(185,95119098552372),(186,7181353014),(187,3800421132487614603289),(188,824251650474549300),(189,11342749748),(190,8486502191785221619911),(191,95118829854772),(192,11611185204),(193,11074052148),(194,774711505958502453),(199,8486475169087140454534),(201,139652204839033),(203,116558702518300),(204,16644751446),(205,9371927887426607882361),(209,1148540514217426968),(210,18740379485502393303613460),(212,31434358953969869062979592),(215,8597155608787969843348),(217,6752301057431852613767),(220,8560158541697680384136),(222,2040039),(225,1108007568553976006),(227,12483674284),(229,12819341489),(230,139100100599860),(231,89464311009554755215458329),(235,5829873724570430832665),(237,126457260597391),(246,702645114753835061),(247,16913170556),(252,12953509940),(253,74355690216365974753632406),(254,120410818682932),(256,10330505459994743455761),(257,70125815064418157159718965),(260,106115355779217),(266,12282388532),(267,12550823988),(268,12013690932),(269,104465886683271),(270,140204712583327),(271,116556286443604),(273,103914923008052),(274,103366039732276),(275,103366039601204),(276,97867541938228),(277,846774597487591476),(278,103365100077108),(281,138551887863880),(282,959372835784204340),(283,28412966809682178847457300),(284,574469468081893928822908158005),(285,104465886920854),(287,9372053975568166846516),(289,95118292983860),(291,9076662876008936013876),(292,16980123838),(293,1139528367697231896),(294,609134811717835086471494066354),(295,1376296),(296,981900731069595794),(297,1139548157161881652),(302,106115557187636),(303,17114529999),(304,9335115465172194959549),(305,103915527053364),(306,139100906020916),(307,106115557072948),(308,106115556941876),(309,139101174472756),(310,140204511256735),(311,1139516821416157343),(313,103915459944500),(314,139100905906228),(315,139100905775156),(316,16980189377),(318,1135011021691519029),(324,106115691372716),(325,106115691282591),(327,77076142299432357350228102),(328,136903425425432),(330,1144001175159840798),(331,140200686117036),(332,105015642783903),(334,8560307184677793996933),(338,9408839372927086575761),(339,1139534963693428788),(343,1139528367697264668),(349,812186592599899355134134648836),(350,108311694327940),(351,109411205955716),(352,116008275722372),(353,124804368744580),(356,9076694401208206639236),(357,139103053660244),(358,1040450275608510671),(361,7969952822025367265413),(362,1044959371853865012),(364,8707908162163903733966),(365,1139547059529613432),(367,954875284611965060),(369,121509860581509),(371,14899814553),(372,1044953324943122615),(373,14362288214),(374,1148553159608033439),(375,17114341428),(376,118210990121095),(377,9408965512754483560623),(379,1121500773102043188),(380,963883583378350214),(381,75868581683011965159137485),(382,14698586313),(383,7822090597270244720668),(385,959370085729984564),(386,106115557081140),(388,140203236384958),(389,127007888842916),(390,15503909071),(391,139102986444852),(392,9408965508355497320620),(394,14497259725),(395,140200685740084),(397,67405547363205976796840070),(399,5756068781163868618805),(401,112709740839044),(403,89464347903039054343864345),(404,113809252466820),(406,120406322233476),(407,7895909108658213396501),(409,16912449621),(410,1139529467276435661),(413,963857185367072791),(415,119861063303365),(416,7822243730107432730708),(421,1612345848116158543),(423,515043509127709528072547057798),(425,14765719759),(426,1148539965267435727),(427,631424986976031819071848169606),(429,138555176247361),(430,118761551274131),(431,572004985123160095),(432,1148544912935469256),(434,136903694672041),(435,32039854998555396720312336),(436,1135012671898640540),(440,117108525670452),(445,702640711069343769),(450,103366039478324),(451,103366375022644),(452,1107989974219931700),(455,1130522268155822230),(457,968391031363133587),(462,6936691930377072246836),(463,1121496923200757896),(464,846769649215381556),(466,103366375276596),(467,824242854582845526),(469,1144052856703139961),(470,9335034403677772824780),(471,100616321007668),(472,118211393167510),(475,12953428020),(476,16711868629),(478,7932955736241568268447),(481,16711868617),(482,103363288014900),(483,16711868569),(488,16913473660),(489,1148518520964980788),(492,10330505479785952755729),(493,819741999438700567),(494,14698487961),(495,968391031027605556),(498,97868145918004),(506,76473265944738765915865238),(513,139102516387892),(514,139101979811997),(517,122060556329105),(518,4787208281858330549579497157754933),(530,76169411045731338307141684),(531,1148553159608090783),(532,972895729294188679),(533,139100905914420),(534,7674561686727914750087),(539,1148518521837371444),(541,1107986125392363572),(544,97866468073524),(545,16980582613),(546,968387183005393049),(547,106115623952436),(548,124807187562548),(550,9371603588666186768505),(554,139101174136884),(556,7896012694752540540980),(557,990911779286196421),(558,96216999379084),(559,7969952822025367101492),(560,959348643239198744),(561,139103657705574),(562,77078282337941882249027756),(563,9335043399328933773364),(564,1139542110049198132),(565,11342094388),(566,959364588843016244),(569,959348643239198748),(573,1148524020670562356),(574,1121500773101920308),(575,116556353404993),(576,118761551667348),(578,127557644099636),(582,139101174226996),(585,1148557007630491841),(587,990909029500002356),(588,100616925061172),(589,9408911461860494532791),(590,31133049917330841174982676),(591,74357129233564148096352388),(592,139102651064516),(597,139102986444973),(599,10330505473189151449105),(601,8117436673482283974708),(609,887312490618208308),(610,1139548159443738676),(612,1144045712428351662),(613,1117014217918627960),(614,76775497453693314849685697),(615,16643711061),(616,17114652891),(637,17114800329),(638,10957937967175269867545),(639,97867072053300),(644,689132665597231156),(645,959364588171894836),(648,12953313332),(651,1148539963052540076),(658,7748326147773932134452),(659,1144052860663316671),(660,8560262142083443753095),(665,139103120367761),(666,139101711376572),(669,8560239617486022017077),(672,990910129816936500),(674,140203706269886),(675,16979828788),(676,140202430963895),(681,1139528367697477686),(682,972895727280873524),(683,12953567418),(684,3547447),(685,131407143190700),(689,3514649),(690,3547417),(691,3416349),(692,9298194951023394496617),(694,3481897),(695,3547433),(696,2040023),(698,16980123825),(699,4827787959666002072814074915397640),(700,972861641883426868),(702,900825486979965000),(703,1062972121566273712),(705,10330316308810393894920),(706,117109330960436),(707,959376132037197876),(709,3481929),(711,959367336615452819),(712,14610298737421724516418),(713,16711876791),(714,100615582687284),(715,14899970253),(716,3416405),(717,3383639),(718,1139511321576022068),(719,1148518521434718260),(721,103364630306868),(722,138555109081173),(723,3383655),(724,1040435979809374260),(725,12953313437),(726,5608481308422950846488),(727,58035486799474759088373812),(728,900800198816596040),(729,1062973770363863209),(730,103366375317556),(734,140204712763580),(735,657604719426961424),(741,140200685936692),(742,188579062407190),(743,1139497027320774708),(746,684627416702812184),(747,139101174308916),(751,981897982155882520),(756,116561118437440),(757,84628017435291377369079833),(758,689132662241525788),(760,2072795),(761,972894631460675720),(762,5679688767732671858479633814249497),(765,1040451374985887949),(769,16980287676),(770,8191322758108935544991),(772,711649014467035166),(780,17114800341),(781,77076068480920418014887988),(782,783716505653289012),(783,1130524467044843668),(784,954843394345042004),(785,136353670496320),(786,1139527266909978678),(787,139103791849648),(788,14899937425),(789,3468379712770348843016),(790,9113736524087724113972),(791,1121512868870955060),(792,1139547611499659317),(793,1139540461251690660),(794,77077507326963115900526742),(795,981897982156210240),(796,707149264204136500),(798,9408663729242681434164),(799,127558516842548),(800,117109934825524),(801,515044718680813029445344657553),(802,139102583947348),(803,950370032562618505),(804,140204712845519),(805,137999716352052),(807,139101375791268),(808,711647910324084761),(809,74357424264358147099312296),(814,1121476580557750326),(817,1148536666665402503),(821,1134987379439861884),(832,963850593599782998),(833,1035908187637710950),(834,14295834760),(835,1117012568181407864),(837,1116972980930379896),(838,1062963875161890992),(839,887309742174822532),(842,1035937873579024425),(849,8486484173537817460935),(864,139104060186781),(867,106115490070693),(874,28412966809682178847457288),(876,990910129817403588),(877,3383607),(879,154485544902678),(881,38386530966984125631946777),(884,16980590812),(886,66498963570875804693971084),(887,4685864854621132136473),(888,12953551007),(889,120960709206217),(890,1396163717603188767),(891,13490135173),(893,136347764326487),(896,83571004596248),(900,119305065267224),(905,17114833116),(908,1148518522240098454),(909,1121514518809403542),(911,118211795869897),(913,139101174309023),(915,7822288786995836600404),(918,136905774579798),(919,9150274193224595308596),(920,16980345020),(928,105015844151461),(929,16980222140),(931,824254950418931862),(932,140200551833772),(935,139104194724048),(939,17114800344),(940,12953567401),(942,972894631594893460),(949,7674768858908179153032),(954,74355948493290008633311256),(956,8486452634044358377606),(957,130857454665901),(958,140204578291884),(960,1071984268556165296),(964,139103792021668),(967,1148554259388268664),(970,154487222747158),(975,1044959372659425413),(976,936843839980814476),(977,140202497794193),(980,16980189360),(983,113260906135695),(984,89464347903039054343880729),(985,2040009),(986,2040054),(987,2039991),(990,119860794556553),(993,963857191877664901),(994,139102651064453),(997,9150553435095270719608),(1001,56826376422338053885018252),(1004,16712122569),(1007,995397782700515474),(1008,118758464233607),(1012,2039961),(1015,14497276111),(1028,16913170553),(1029,16980590780),(1035,129756332302511),(1037,127008023036070),(1038,9076622340863510519943),(1039,138004548583588),(1042,1144050653183541313),(1048,130855844028592),(1049,138551351042169),(1055,140203236270257),(1056,15973810381),(1057,792725353370058887),(1059,954848893111279751),(1061,16711606425),(1062,1139529467276443796),(1063,16980123831),(1069,1540287703718486089),(1070,140202632208556),(1076,16712007863),(1077,140202699489415),(1079,1135043454063018049),(1080,139654889152577),(1083,609121814252488070783233523847),(1089,1148557008100319422),(1091,1108012517094449353),(1094,9150553421901131186296),(1095,131404123218092),(1102,1148545463832150192),(1104,108312969494662),(1105,10330505466592283009044),(1118,106115624304785),(1120,130307027861709),(1121,16980082875),(1126,12953534641),(1135,2941209),(1136,936844940431990924),(1141,1076488417469587590),(1148,16712007833),(1152,855784546259615879),(1156,17114833084),(1158,118757524668551),(1159,1135026966690889852),(1160,135805256892580),(1166,1860034478551121945),(1167,16980582620),(1168,117108257226888),(1171,2040021),(1172,1035925232349929606),(1178,999917878961578119),(1183,140202632143007),(1184,14899970193),(1186,140204511650014),(1188,17114456254),(1191,16980123805),(1192,140203706007711),(1193,140201625632927),(1199,136899466543252),(1200,972894631594926228),(1201,2089209),(1203,1396185707164459033),(1207,16712007895),(1209,8560262141533687939208),(1211,1148538865957093530),(1217,1044941228167471268),(1219,1022438075987951764),(1225,4990042282019735149658621567631494),(1228,110513200767111),(1229,7932955736241568268438),(1234,1144000075379777564),(1236,1044953874296258756),(1237,923324245609709713),(1239,17114652870),(1242,1265559328208117785),(1245,16712122537),(1246,16711606441),(1251,96766755192968),(1254,1022421581635739802),(1255,17114652838),(1259,255034388472318876668064350216),(1260,954875284611965077),(1265,9408974505652569489424),(1270,995382387389218844),(1272,140204511649982),(1277,855784545857036423),(1281,9408839377326139867295),(1287,1384533),(1288,130855843791021),(1296,106115624304826),(1297,972878135497531540),(1298,9150409306713055330424),(1299,9150287705672744869909),(1305,9408970011955795984558),(1308,1117015316825890936),(1312,9150337241971252297848),(1314,10330505479785952739345),(1318,74962182511230070920511590),(1319,227053312335894),(1321,1139547059999326328),(1331,9150296695277598482455),(1333,139101174481084),(1334,1062977069368598703),(1339,16980582612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612836,get4 s2612836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ad2326c1710c9d 0xf2c34e46559212 0x18c427b86b28caf 0x1aca318c1a10f6a) (w 0x18c431d84f70e46 0xcec14381a48cb3 0x17e419786590c1e 0x6e20d2c72d0202)) (q (w 0x195a0dcc1050076 0x15ec2b181b90152 0x183c19d851912ce 0x18ec2d58495041e) (w 0x2a63968631034a 0x1c0aa41a58f6a 0x16430741558016 0x79404841b98c1a))) (q (q (w 0x4aa197c26303ba 0x190c182412b87c2 0x1256451869687c3 0xfbc00683930761) (w 0x66a1c9c6f307ee 0x1c48782bf0216 0xf0c38f84cb0016 0xfe41f783f70726)) (q (w 0x1a92085c37f0de6 0x1544353419b8fd2 0x108c29f43938136 0x8aa1d8c5050a42) (w 0x193c19e84e513b2 0x9ac398880b0a6a 0xfe42f8845a867b 0xcca1e1c3b50942)))) (q (q (q (w 0xfbc31b433380b2 0x137c114442387ee 0xd5620c835488b7 0xd3a0cbc1970bf9) (w 0x101c1a9434f86fa 0x10f2195c3210656 0x112a1a9c7ef14a6 0xb3e16784a50912)) (q (w 0x926124826f0de1 0x1ac2137c45b0a29 0x258c35844078fd2 0x14d617584068a2b) (w 0x14522bdc219044d 0x26c358451585d6 0x191c1e785f28b57 0x122410145f3815a))) (q (q (w 0xcdc1b582508407 0x17cc05683810bf3 0xd4412842038406 0x12442d983190672) (w 0xe0427383cf05a2 0x80c2f980ad0c8e 0x80c2fc84968407 0x80e05683810be6)) (q (w 0xc74189804b057d 0x80c169848906f2 0x12e16880ad079e 0x2b624482d11351) (w 0x340d6835909a9 0x5c0e980c7030a 0x1374488844b0eba 0x122402582d109b6))))) (q (q (q (q (w 0x1a141fb82fd06f2 0x5c00682be835b 0x80e21f830b110e 0x63a169c8330755) (w 0xbf41fb81ad0406 0x2b608580ad0d0a 0x7b411c804d0d09 0x122402580ad0006)) (q (w 0xe0c14e80c6815b 0x2b41c8839909ce 0x12e244804b05a2 0xb3c02689730015) (w 0x139c1c0853b0582 0xb441c880c10162 0x482026c04b0912 0x132056c00b06d6))) (q (q (w 0x26a2025c04b07f6 0x12c07d8489057e 0xdcc294404d85a2 0x139c22f40ad815a) (w 0x2b402640b185aa 0x122402580b105a2 0xf6c19d86608097 0x12e17e804a809b)) (q (w 0x2b61c1838104a1 0x8a2025c3c90095 0x62452640b18166 0x29b421540b3830e) (w 0x31e0c184668183 0xea421a82fb0d45 0x153419940fb89c6 0x12c40c086328243)))) (q (q (q (w 0x15d415a826b0516 0x164175418f84d6 0x80e02c8407035b 0x184a114c1770d21) (w 0x98415c42398492 0x9261b684a30aea 0x87c0cd81770495 0x10320cdc0590d22)) (q (w 0x1384271851d067e 0x66c25187310dd2 0x66e12780590596 0x1ac420381a50bb5) (w 0x66e12482790336 0x101c2ed80a91375 0x2a604d819b0d62 0x101429984110d0d))) (q (q (w 0x56c0af85fd0b86 0x178435282490dc6 0x220a0afc0a90196 0x8e20cdc419052e) (w 0x12ac0cd86cd02be 0x57e054824914a6 0x189c26988eb07e9 0x7b418f83350952)) (q (w 0x213413881ff0d0e 0xed430180d90be2 0x294c0af87c506fe 0x2a4065824904f2) (w 0x2a627980a90ae2 0x3661fe88c10a6d 0x80c22a80bd0c89 0x11520afc0a90196)))))) (q (q (q (q (q (w 0x93c0218105013e 0x66e2eb85d90d22 0x66c36f827f14d5 0x9e4054826b02be) (w 0x63c0c182de8337 0x183420d80d9067a 0x1764322819b01a2 0x57c054826b04f2)) (q (w 0x2a41fc830e81b3 0xb3407d40d981b2 0x3ee27184d9082e 0xafc24f831b071d) (w 0x12a401e8007001a 0x14dc26c84e301f6 0x9ac13c822f098a 0xf62f880a902be))) (q (q (w 0x15c43f784f114a5 0x80201ec03d01b2 0x1b342e182870dbe 0x17842fe86130d2e) (w 0x63e05485d681f7 0xc3a0cdc0a90a8d 0x223407d41a58152 0xecc22880cd0306)) (q (w 0x136427084e30a56 0x19340e740fb9016 0xb1407d82f50d72 0x10c4529838d0926) (w 0x16642b681a507d6 0x594084855f0ac2 0xf4135819b0bfa 0x93c34b85e10086)))) (q (q (q (w 0x3640c785710b86 0xf613c80a902be 0xd140ec80c700e5 0x289c2e784010d82) (w 0x3642b8803d013e 0x71a01ec0a902be 0x4e190801300fe 0x4c0c0801f054d)) (q (w 0x14c4270851f0412 0x1b7c082401384d6 0x9fc145861301a2 0x289c00984b10566) (w 0x105c1b784390802 0x10c06c838b04d6 0x93c34b815f0bc2 0x2a42b8818f007a))) (q (q (w 0x294c398401384f2 0x2a42b8826b0026 0x275a009c0d909e2 0x195412782870086) (w 0x9e4349826b0c5e 0x8bc02681bd0d56 0x92c4a782af02b6 0xb6c24681b902be)) (q (w 0xe2c02c80a9035a 0x1a2a009c01301b2 0x1d1c13185a3070a 0x5e200fc9fb042a) (w 0x7e00f8a25017e 0x854283861b0479 0x16441b38010807b 0x174c2a785e48023))))) (q (q (q (q (w 0x2a63db85e080b3 0x197a063c5b5049d 0xfe453b40d989e2 0x5ec12740fb923e) (w 0x56e07d8198820b 0x9a412e812b0139 0xf7c2a084c3057a 0x27605e83bb01ca)) (q (w 0x3961dd80bd1219 0xf7c07282dd0139 0x6ec127409d8a6a 0x4ae2a5801881cb) (w 0x63e20c847b0a85 0x1aa40ccc54b0d49 0x192c22d818f09ea 0xf0408b8019002e))) (q (q (w 0x14d405c857108aa 0xbbc226418f813a 0xf042aa80190d16 0x14d40c785710196) (w 0x10f41a18816831f 0xae20cdc3050f7a 0x206c26641a583fe 0x1b6c11841ad88de)) (q (w 0x6240d5856b0373 0x206c11286b902e2 0x7c41a18217035a 0xedc15c843d038e) (w 0x1b3414387bd034a 0x1f842b886650c26 0x66c127802d0076 0x104420c84170016)))) (q (q (q (w 0x10a402489350836 0xb61e080e9022a 0x45449a841902d9 0x32c1e0801901d2) (w 0x14d404e818f005a 0xee055857a805b 0x10ea024c5790b85 0x85c12a409d81d6)) (q (w 0x3a627282268197 0xe6c0b680510d49 0x1b1c10b822681d7 0xcac217418f845a) (w 0xe6c07f816f05de 0xf54134826b005a 0x44c28883dd05ce 0x5be1ea890d031e))) (q (q (w 0x3be077850b0e4d 0x258419f836f01c1 0x3ba070c1fd072a 0x9ac00c82670332) (w 0x146278805081df 0x111c0f480e101de 0x26418283170412 0xb41cd80ff08b2)) (q (w 0x1fa40c7825d04d2 0xada070c113121a 0x384314821302a2 0x133c01640e18226) (w 0x66418b819281df 0x3841e680ef0d4a 0x1fa40c7826b0032 0x66417786a881c3))))))) (q (q (q (q (q (q (w 0x1fa40c7826b0032 0x2ec486805a81df 0x3ba02dc921079a 0xb41cd87e900a2) (w 0x1460b780e100b6 0x23e41eb81af04dd 0x2ee4c1830480b7 0xe6c07f858501d5)) (q (w 0xa2c1358019005a 0x5ec05d81b1056e 0x99c48681170226 0x2ee0c7805100b6) (w 0xb405d83cd01d5 0x16c0c7826b0032 0x14602885cb00a2 0x14202dc2910d49))) (q (q (w 0x57c095405183f2 0x2f427881f90cbe 0xbbc0c940bb80a2 0x2ee02880bd0176) (w 0x1cba070c4f50665 0x14401687e9099e 0x123c127402d8176 0x2ee0db824e80a3)) (q (w 0x1e02075c759049d 0x26bc25b8361107e 0x62c13140ef88f2 0x178207fc215047a) (w 0x283c06f412b8aa2 0xa8c283821512a2 0xe141b4865282bf 0x1864095416f842a)))) (q (q (q (w 0x87402a815f0bb2 0x23e1bb808e8257 0x9020afc5070ee9 0x8540af82a1033e) (w 0x72443b415f8a0e 0x1d241398067074a 0x210a0bdc507042a 0x2a0c7c067041a)) (q (w 0x48c4a4837d0ed6 0x63c3be81c70196 0xac018819504c6 0x8540af817b048a) (w 0xc42091c5c70a0e 0x21ac0df81e107ce 0xddc061813f0dda 0xdc41fd80090112))) (q (q (w 0x1a443589408113 0xfec4e38089011a 0x11f424c87488113 0x2242ec84f10bc2) (w 0x48c2e3802f0052 0x17240ae81630b6e 0x3d43e940c38256 0x3d60e0827300ce)) (q (w 0x89c28b8433065d 0x141c10a8757047a 0xdf4046413f8e92 0x10742638362811b) (w 0x98c2ef803706de 0xd740a089770792 0x178427885d907f6 0x175404b8099027e))))) (q (q (q (q (w 0xde046806900c2 0x1d5a046c3c906b9 0x23409685e10e12 0x1762ea805d0602) (w 0x5c115845d04c5 0x85401b805d00c2 0x1fc2ef403781ea 0xc4402ec5210efa)) (q (w 0x1b63e1806d0832 0x26ac02e81a30621 0x21403685d5012e 0x30c2d680f5006e) (w 0x16dc0ae85c70246 0xde09585c902c6 0x71c2ea80970195 0x62c07a83a101d2))) (q (q (w 0x186c01e838901fe 0xf62e385070b5a 0x1d2410281730365 0xf40c88047047a) (w 0x5740b185b7006e 0x141c10a812b0b92 0xf623585f6806f 0xf40ae846b0c19)) (q (w 0x6fc0b9850b0c3a 0x1654304403d842a 0x8443d789c6808f 0x5e202bc0570652) (w 0x37402b805d8172 0xf43a48437047a 0x18f41e98507042a 0x58c304403d806e)))) (q (q (q (w 0x141c12340578b7e 0x17402b80dd0156 0x15e31e83d30552 0x1760b4815d0b75) (w 0xf601b803d00ad 0x15e30684f10c25 0x67c3f083cd07ae 0xf4c283843b0b3e)) (q (w 0x39c06e804680db 0xf4c0ae804780da 0x11a036c03d006e 0x124345404787a6) (w 0x1a3c05b83408093 0x1fe06e80e7001e 0x1fc2bc80a50b81 0x12427885ed022e))) (q (q (w 0x21606e80e70b26 0x354278859500fd 0x58c042810d07ae 0xdc01e806d008e) (w 0x2f41eb8196808f 0xac3f08111016a 0x11c21d859f033e 0x141c01b803d00da)) (q (w 0x179c1518388806f 0xdc0b381610a0e 0x10740478154807b 0x7940f385450826) (w 0x18d40cf89290542 0x19442838241042a 0x58410a803d0c6a 0x1e43d04047806e)))))) (q (q (q (q (q (w 0xfcc1ff800b06de 0x4bc4a0406d80ce 0x9cc033806d0286 0x85431a87490536) (w 0x13c430640098012 0x1e6309808900db 0x91417b802b0062 0x18d432880470012)) (q (w 0xdc0b08507042a 0x2bc3044009807a 0x10dc30d81910486 0x241c487190482) (w 0x5842838215007a 0x5cc1d24009806e 0x3fc11e818b023e 0xf61518507042a))) (q (q (w 0x141c10a80df12a1 0x102a01ec03d0546 0x26ac4bb8155083a 0x182407e80970132) (w 0x11f403c40478f86 0x1e6023802f0052 0x19c04587410749 0xa43a4829b04e6)) (q (w 0x11e0238079005e 0x27b41fd84f50c19 0x10644a04047808e 0x1e44a482e280f3) (w 0x182405f80f50e92 0x194402380f101f2 0x5840b38009007a 0x280a01ec0370202)))) (q (q (q (w 0x5fc1d740478842 0x7143ef82a480f3 0x11cc27a82fe810b 0x1084042804700f2) (w 0x1e8c007821d0bfe 0xdec2f380f301da 0x5840b38009007a 0x5742e44009806e)) (q (w 0x75c2e3403782ce 0x5743044037806e 0xf605c80ab001e 0x15a004c0230011) (w 0xf341eb819702ba 0x5a402785ba808f 0x16e202bc5e70c12 0x5740b1800f009e))) (q (q (w 0x243408b80dd00ae 0x1740cb400f8226 0x45412080450a02 0x2f401e80c90fc2) (w 0x3e10a8047001e 0xf62e184f10b81 0x16bc05e819702d2 0xac14f82410a02)) (q (w 0x38c10a80450436 0x21ba022c00f0552 0x11e27886cd05b6 0x11c34e83930e5d) (w 0x114088839f017a 0x240418999088a 0x1a2a022c00f01c6 0x2e4055850909e2))))) (q (q (q (q (w 0x11e0718111073e 0xcb442584f10d0d 0x142402bc3230652 0x9ea02ec0b90156) (w 0x1494092803b07ca 0xaa4278868b05b6 0x13c1eb83c1079a 0x1a741c9805a8077)) (q (w 0x65c0b4803d0076 0x14c1e683d70782 0x114023805d1446 0x40410a800f01c6) (w 0x13bc00c400f8552 0xa6201dc00f0b3a 0x11610a821b07ca 0x5c14c845b0711))) (q (q (w 0xec022868b0486 0x257c31c8053023a 0x3c05a82a901c6 0xf340b68824802f) (w 0x2d4004895f0226 0xee007859d0032 0x39c2ca805700fd 0x58c024404581ba)) (q (w 0x13c403f40478c26 0xf40b1806c8093 0x11c024804f014a 0x39c06e810f1096) (w 0x5c00781310076 0x4c40228110802f 0x3e00780b5002e 0x175200bc501047d)))) (q (q (q (w 0x2402c403b8882 0x1160b0800f0552 0x114004854f0c2d 0x22840798900808b) (w 0x163c1cb845b053e 0x8541fd837108da 0x153c0c9404789ba 0x11e0048045008e)) (q (w 0x10b2024c4990531 0xe7431080f3103a 0x854121827300ce 0xf140a5813c809f) (w 0x1104310405380c2 0xe2407980ed05fe 0x4c410a804f0532 0x143c01e837d09e2))) (q (q (w 0x1640b58047008a 0xf61548009001e 0x2401e840310e1 0x11602482f6807b) (w 0x11e03d806108b9 0x11c51287b3069d 0x1ec079818b03ba 0x140427f8a24808f)) (q (w 0x85414f8047047a 0x13e05f8052808f 0x13b41d685270ca5 0xb0c0de8501137a) (w 0xcb416083230652 0x11b4131804f144a 0x3b407980f7042a 0x12743054047808e)))))))) (q (q (q (q (q (q (q (w 0x1844280824f0fb2 0x854113809f037a 0x182407c860f0b6a 0xf40b086130b46) (w 0x176a027c263019a 0x89c2d680f90242 0x4c402785e500b6 0x11c131821508da)) (q (w 0x14e0078009007a 0x15e30981610bc1 0xa423e8741138d 0x13c30481c5005e) (w 0x5841c383a50b46 0xf4004804700ae 0x2414a404f801e 0x584027827707a2))) (q (q (w 0xf4004804700ae 0x4cc1ad404f801e 0x77c048405b8262 0xa423e805306fa) (w 0x15c02d8003005e 0xf4023804f0bca 0xea001c009001e 0x172407980ed0b5a)) (q (w 0x3c10a85b702c6 0x16fa014c0030262 0x194407980ed09fe 0x854001802902d6) (w 0x194402285c28007 0xa6001803d02d6 0xbdc0b180490b91 0x3c01485e10b6e)))) (q (q (q (w 0x2a2014c003007a 0x10b2017c03d001e 0x33c10d8a3900d2 0xdf403b81530532) (w 0x238403486868077 0x136426e819f0206 0x16a411d807d003e 0x7e01d837d0712)) (q (w 0x98c12185a30d15 0xec00f829f0532 0xbc0b087b70c26 0xe01e80030052) (w 0x7e2fe81670bc1 0xc00481671349 0x3c00482a900b2 0x5c08d88468053))) (q (q (w 0x24014801f0a02 0x3c001803701e6 0xefc1b28778802f 0xbe0de80f70e36) (w 0x90421d89bd033d 0xee0de8501042a 0x1184221842502dd 0xf628081bd042a)) (q (w 0x53c031801502ad 0xa642d78151029a 0xf4125816f06d2 0x3b42ea8385137a) (w 0x5a42db802f0076 0xdc15482150b8e 0x7c28081bd002e 0x5600780030052))))) (q (q (q (q (w 0x854120843b033d 0xd6c22182ae805f 0xefc1b2802e8077 0x59c300803b01ee) (w 0x7c0de8501002a 0xc01b80170052 0x1d3a001c00f0012 0x19aa004c3790912)) (q (w 0xaf4250400f8136 0x3e00786810cd6 0x17ea00ac50705d9 0x12ec01940178642) (w 0xbe13483e08053 0x93a019c52d0181 0x5cc1274037840e 0xf6107824e8077))) (q (q (w 0x93a022c48b049d 0x62c12740478422 0x13e0c6824e8093 0x93a029c191049d) (w 0x6840ce4057836a 0x16e0d0819e80b3 0x188202ec1a10309 0x121c345800f09e2)) (q (w 0xb0c15e84a30896 0x186277800f8cd6 0x113a031c4870d16 0x25bc3454067820a) (w 0x3a031c06300c2 0x15c4345400f89ee 0x1660f1805880db 0x1a2a033c04500cd)))) (q (q (q (w 0x1a2a03bc06107ae 0x121c03b80610a32 0x197203bc0610d16 0x16c403b85d502ee) (w 0x19c0de86830f66 0x1a2c00782c3057a 0x19c036868080cf 0x13cc002406180c2)) (q (w 0x5416940059066 0x129416b8452802b 0x1b61bf86d880cf 0x1a5426b803d0af9) (w 0x1a641ba8017094a 0x1b419286930136 0x11bc1e483f705ae 0x1e601e84d680ef))) (q (q (w 0x118c2b485510ce6 0xc941ba8017094a 0xf241fb82d700da 0x1dc23b847108de) (w 0x1ee192801680ef 0x29142e1804709ad 0x96411085730ac6 0x27c1ba85e10cf2)) (q (w 0x14bc365807900fb 0x41416c84e1130e 0xdd403384a502e2 0x1a5c03d86b908ea) (w 0xc94190846f00ee 0xf241e683f705ae 0x11426b40778796 0x1e61ba84a5007a)))))) (q (q (q (q (q (w 0x7402e823500e1 0x4e44e68a20803b 0x261c00d80710276 0x6e144801d08a2) (w 0x12d425788df08ad 0x75426985fd074a 0x6c105806f03a2 0x1dc2e18375068e)) (q (w 0x1e40bb866505ca 0xf2434b83cd0bc2 0xb5c03686b10d72 0x6e25283cb07ee) (w 0x7b4122827d00b5 0x84c0fc831f056a 0x114426d84e9130e 0x111a00ec84f079a))) (q (q (w 0x1ac144801d00ba 0xddc032834700d2 0x5dc33284a50036 0xb5c03686b100f2) (w 0x1a5c1e685e107ee 0x6e1e586b90792 0xc1c1f6834b0021 0x169c2c5825b026e)) (q (w 0x15742b086cb0ace 0x88c08487430abe 0x1a2435f8331013e 0x4200ec04305ca) (w 0x216c18383ed069a 0x159c2cd858b026e 0x4242af855d0ac2 0x61c0fd401185ca)))) (q (q (q (w 0x41c0d38613019a 0x16342b2856f0bea 0x28400085890576 0x9c12d80110146) (w 0x13741c182c10d96 0x7430f83970a5e 0xcc40b8805d042a 0x1a2435f80770716)) (q (w 0x10c00d867905ca 0xf342f081770cca 0x1ac435c83c90d2e 0xf2c1fb82d700da) (w 0x1b2c12d80108003 0x207c4c3852f013e 0x7c2fe800108a2 0xd1c02f806900d6))) (q (q (w 0x1dc1c5833100ca 0x1ac435c86890d7e 0x19e41fb82d700da 0xf2434b80430036) (w 0x21c1e583cd0bc2 0x1b52000c4a506ee 0x46204842114ce 0x1b2c2a686cd0872)) (q (w 0x170c0b583750136 0xf342f080430002 0x1b435886b905ca 0xf2434b83f705ae) (w 0x61e5801b0cf2 0x414297807d0d95 0x114c270898702e2 0xc84252804505b2))))) (q (q (q (q (w 0xfdc16b83cd064a 0x6c1e583c90d2e 0x178a000c07b0002 0x144289401b8136) (w 0x9e08283ae803b 0x14611e81cb00ad 0xeca02ec3510d19 0xd4147405f8afe)) (q (w 0xbca01ac293042a 0x16f4297842b066e 0xa5a032c51b0952 0xec07240698076) (w 0xae027802b038e 0x13e15880690459 0x17a034c4e10f11 0x34031405d80ba))) (q (q (w 0xff41f880070016 0x18e324871300bf 0x153c0c9809b05d6 0x19bc009862480d7) (w 0x1e22035c06b09e2 0x11408280330892 0xbac1e1806a8067 0xdc26b406b8136)) (q (w 0x11fa01bc045094e 0x13cc00c406d89e2 0x264a00cc06b0aa2 0x1be28284190cc6) (w 0x182036c06d0bd1 0x1ba038c6f705e2 0xdfc1da810b06aa 0x1be036806b05a6)))) (q (q (q (w 0x1ac03bc4ef0cf5 0xf644f140198032 0x16842ac85650dea 0xb9416980d70746) (w 0x154435d806f05d6 0x254c19f407980d6 0x54151826d103e 0x171200ac06b05a6)) (q (w 0x10c01f803706fa 0x129c00a8615028e 0x1b4169885d0302 0x1aec03782eb05ca) (w 0x56279806b0aa2 0x243c1d185cd1291 0x35c03c83ef07ee 0xbac172806d05a6))) (q (q (w 0x1ac2a886bb00de 0xdc00a8666806f 0x9a00ac55100d6 0x8dc021809f09e6) (w 0x18540b080d3028e 0x199c00a84090842 0x1a6400d82e5006e 0x1ac16985510d76)) (q (w 0x1dc03782eb0032 0x56036804b00d6 0x11e41868841121d 0xd440f18a328033) (w 0x26bc4e7801905f2 0x251426884790072 0x1ac16984b70a8a 0xd8200cc551002a))))))) (q (q (q (q (q (q (w 0x6400dc419083a 0x6603582d3002a 0x154400c804b03dd 0x11e4420401980d6) (w 0x108c2cb8636804f 0xb4c00a806d09a2 0x119201bc01900d6 0xfe25b889d0ef6)) (q (w 0x251401b836d08f2 0x6c035801505a6 0x6e03582d3002a 0x14fc20e80750c45) (w 0x6c1bc8483007e 0x134425b85030032 0x1ac28782d3002a 0x34005800e802b))) (q (q (w 0x3ac00a400f800e 0x6e03588088033 0x14141da817d0385 0x15a01bc01b0832) (w 0x31403080450056 0x99c01d804f0606 0x13cc00c8297051a 0x6600d8015007a)) (q (w 0xae03584ef0ccd 0xee03581770465 0x1c0401d84ef0d75 0xb400c806b0056) (w 0xdc175801509e6 0x2c00380608033 0x12b42694007801a 0x1394112400b86ea)))) (q (q (q (w 0x36269894503a6 0xae4f885230aad 0x1344007836d1421 0xac14b820b096e) (w 0x32007c0150032 0x3c1b6841d04ce 0xa5c105800b000e 0x6426884b70056)) (q (w 0x12fc418400b802a 0xd412e8305119a 0x2524003837509e6 0x5400585490526) (w 0x9418a80068017 0x1b3a006c3b50fde 0x16005806b000a 0x1ac002800d1011))) (q (q (w 0x12c00d400589de 0x2ac1234005800a 0x109c003400b81ba 0xec4003400f9292) (w 0x16a00ac64900ca 0x16200cc03103ca 0x10aa00dc9cf0072 0x14144848015097e)) (q (w 0x13440138006802b 0x3442c14025896e 0x15c400686a4804f 0x213c332402b89f2) (w 0x644cd40318026 0x660ed860509d6 0x56201ac4f70d95 0x1ac200cc0f70032))))) (q (q (q (q (w 0x424040378df6 0xd401585aa8077 0x600083148057 0x1a9201ac0e10d49) (w 0x3ec1e8404f89ea 0x3ec359402b8056 0x16e27d86a880b3 0xaa030c0690dd1)) (q (w 0x258c35e402b89ee 0x12f424d4065837a 0x110c1e840699292 0xae002802a80d7) (w 0x1ad2036c15b0d65 0x5c003406f8a2a 0x6620d8018802f 0xdb418480690035))) (q (q (w 0xef2034c36108f2 0x78426440758532 0xfc4a2407785d2 0x96012836d083a) (w 0xf0c00283b90d95 0x4140228060807f 0x1401b40618056 0x9944614037807e)) (q (w 0x1ac01b403f8056 0x176a035c54d006f 0x142f040798a6a 0x1f6002867880f7) (w 0x105400b407f80d6 0xb403d4017883e 0x1a1a03fc02b00fe 0xf340fe803b04be)))) (q (q (q (w 0x20e01586cd017a 0x21601581830f3d 0x1ec03f80050105 0x20e10c80b080ff) (w 0x36002800d0d61 0x15a041c02b0105 0xf424280e51482 0xac0828083008a)) (q (w 0x18fc0e3403d8cf2 0x1a1c26d89770252 0x3c49f84cb015a 0x1b34309878f1292) (w 0xac13f82830502 0x1e3c2658940810f 0x153426a86cd097a 0xf642e1804706fa))) (q (q (w 0x1a5c01b8a4f0aba 0x1fc025800d01ae 0x1140828067010e 0x1401e802b000a) (w 0x1a403586cc807b 0x340bb86b90736 0x12c34b803d00fe 0x12e40034047800a)) (q (w 0xdf44a084d507c6 0x12cc0a280730426 0x214023867904d2 0x1ae421f802108f2) (w 0xf403f800d02ee 0xec1fd804b0d2e 0x1e0158371000a 0x1a2c0e388cd0051)))))) (q (q (q (q (q (w 0x1a1c1f481270252 0x10fc23c80850996 0x1364010828b002e 0x22f200bc02b09ba) (w 0xa62e1837d005e 0x9e14389b5004d 0x1b5448e82e10165 0xbe06b85770a7a)) (q (w 0x1a1c00b82170499 0x12e418281c7015a 0x84145843f0976 0xbc2ae40178056) (w 0x35c02181650402 0x5c01481770d72 0x8401386130516 0x17f423c854d0cf2))) (q (q (w 0x340bb86b9000e 0xf402586970086 0xac002803700fe 0xd5a000c0050002) (w 0x26bc00d85870102 0x1b3407785030072 0x1ae41cd822f0002 0xf403f800d02ee)) (q (w 0x1c002804b0d2e 0x72c10d40018056 0x11402980570176 0x31c04186410d16) (w 0x43328215020a 0x17aa003c02b000a 0x5e17280d30f2a 0xa8c40f82d7001d)))) (q (q (q (w 0x129c00b861304da 0x141c008885d0302 0x1c021806b0d9a 0x1a5c00682e500fe) (w 0xc01186b90096 0xac00280010cca 0x19e401581f8800f 0x40028665000e)) (q (w 0x543584001924e 0x435283330d96 0xccc02c40078056 0x3e0008290801b) (w 0x3c008c0050d49 0xdb4019400f8002 0x56015806100be 0x8aa00bc02b044d))) (q (q (w 0xac055401b8056 0xa60158218804f 0x9d2017c02b0429 0xac0e640338056) (w 0xe6015842a806f 0x11a201dc02b04a5 0xac2a3403d8056 0x12e0158594808f)) (q (w 0x522029c02b0c59 0xac04940578056 0x186015809480b3 0x29a011c02b0045) (w 0xac02a40678056 0x86015802080ab 0x1442035c02b04d1 0xac08240738056))))) (q (q (q (q (w 0xb6015802c80ff 0x272001c02b0005 0xac06340818056 0x2e015800a8107) (w 0xccc02a801500f1 0x1840e3402b801e 0xfc0f08029004e 0x9e3d4800900e2)) (q (w 0xf041e3837d06a5 0x7dc02081a88053 0x1a5c23a80290b86 0x6241418027000a) (w 0x3c199806d078e 0xf1c03e802b00aa 0x3c199802d00da 0x92c2b8807a804f))) (q (q (w 0x9e02a8001004e 0xf1c03180050d99 0x1792014c33300da 0x4014824b00c6) (w 0x13d4013800f00aa 0x6240dc4027801e 0x842ad80668053 0x1435c40218002)) (q (w 0x56c01f85710042 0x153402a83330946 0x11e401286cd001e 0x143f480270d72) (w 0xb400287e90cf2 0x17740de807a801f 0x1b2a007c027001e 0x562b88015000a)))) (q (q (q (w 0x4013c005009d 0x223a015c0150ae2 0xfc00487a9006e 0x1254014855c805b) (w 0x11c513801f005a 0x400286a50d96 0x7e14181010ae2 0x1b2c251803f0041)) (q (w 0x15c400f80050d72 0x1400386cc803f 0xac0138571003e 0x1e00780010ae2) (w 0x40f780fb05b5 0x4029801c803f 0x1a7200ec04500fe 0x153400f40218452))) (q (q (w 0x13a013c007000a 0xa600f80010f66 0x4014801d009d 0x40274029803e) (w 0x13d402d402b803e 0xae00f80010056 0x1b340bb80690d71 0x82016c6b10d2e)) (q (w 0x87a010c00109ea 0xa4015802109ea 0x1c002801f004e 0x184a003c00f0002) (w 0x4c2d2401f80e6 0x1435280070cf2 0x72010c5710002 0x13d4006401d8f66))))))))) (q (q (q (q (q (w 0x9e000866f0c46 0x36c358835f003d 0x1a5a00fc0050602 0x183a015c6b102ee) (w 0x5c403981cf09fa 0x144c06d805302ee 0x62400f802b090e 0x1400080270052)) (q (w 0x7e00780070042 0x9e33981bd0c45 0x9c00984f503dd 0x14000801f043e) (w 0x36c01a4007800e 0x3c002802902ee 0x4010800700de 0x1ae401286cc8027))) (q (q (w 0x7e180848901b6 0x7c01480650059 0x8400280070026 0x143324007801e) (w 0x5a007c0070ae2 0x18ac2f7809f00d6 0x181c026840f0dde 0x144c039804309be)) (q (w 0x17442a6865b01b6 0x199424387e9003a 0x154c33080d90cce 0x1c000865f001e) (w 0x144b18664801f 0x1e003800f0cd2 0x360f7800d05b5 0xe426d804900a1)))) (q (q (q (w 0x435380450f12 0x1c041807f005e 0x36002800c801f 0x3e000800f002a) (w 0x11400288690d49 0x3a009c0070002 0x42007c01309ea 0xe3c01d40138002)) (q (w 0x2c1e080810592 0xe6c017804b074e 0x2e01f80070a1a 0x1c009850d0f69) (w 0x1b2c03186cc802b 0xa6400c4017800a 0x1ea424480768033 0x2600380230012))) (q (q (w 0x17c271836d00b9 0x1c28687311016 0x1f2c122401d8946 0xf40f584c100b2) (w 0x1cc402b84e10a3a 0x1c286802f0dd2 0xd241638118803f 0xfac02f838d026a)) (q (w 0xdf426982ab003e 0x7cc0fa81f70b86 0x8bc1cd817503e2 0x1a5c2fe84a30d12) (w 0x12542af85990ace 0x2c2f08047144e 0x14e400480150552 0x7e00780070006))))) (q (q (q (w 0x6c010c9d9103d 0x95c0b887431016 0xa1400f82ad064e 0x11d4251802f0002) (w 0x15b401186b90d2e 0x12542b185810ac2 0x2c2f08047144e 0x14e400480150552)) (q (w 0x6e00780070006 0x7c400e80330031 0x1c07b800f0046 0xec3a180208033) (w 0x1d40df803300c2 0x1ec4193818702e2 0x15b400d86130032 0x1a5c24a84750ac2))) (q (q (w 0x24513803f0bc2 0x1b2c02384a30016 0x429c80050d72 0xc1548023005e) (w 0x5c0078015000e 0xe2b8801509ea 0x400884f50019 0x600387b70006)) (q (w 0x433c80310b49 0x1c3db8013000a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h28 h44 h58 h59 h64 h80 h81 h92 h112 h114 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1218 120),(R u112 Z2371 112),Z3960⟩,⟨Z343,Z1559,(R u120 Z2678 120),Z4082⟩,⟨Z565,Z1818,(R u121 Z3029 121),Z565⟩,⟨(R u114 Z927 114),(R u121 Z2096 121),Z3618,(R u114 Z927 114)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1309 u25 25) u28 28),(R u112 Z2418 112),Z3990⟩,⟨Z460,Z1597,(R u101 (R u85 Z2746 85) 101),Z4118⟩,⟨Z648,(R u101 Z1889 101),(R u121 Z3143 121),Z648⟩,⟨Z989,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3724,Z989⟩⟩,⟨⟨Z160,(R Z1391 u92 92),(R u114 Z2577 114),Z4033⟩,⟨Z503,(R u101 (R u65 Z1703 65) 101),(R u120 Z2842 120),Z4157⟩,⟨(R Z720 u80 80),(R u101 Z1938 101),(R Z3259 u128 128),(R Z720 u80 80)⟩,⟨(R u85 Z1062 85),(R u112 Z2256 112),Z3907,(R u85 Z1062 85)⟩⟩,⟨⟨Z284,Z1530,Z2639,Z4055⟩,⟨Z543,Z1765,(R u121 Z2939 121),Z543⟩,⟨Z783,(R u101 Z2000 101),Z3436,Z783⟩,⟨(R u85 Z1159 85),(R u101 Z2311 101),Z3937,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1222,Z2382,Z3968⟩,⟨Z395,Z1580,(R u120 (R u114 Z2685 114) 120),Z4097⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1844 u44 44),(R u121 Z3039 121),(R (R Z591 u28 28) u44 44)⟩,⟨Z945,Z2112,Z3641,Z945⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1338 u92 92) u122 122),Z2425,Z4003⟩,⟨Z475,Z1606,(R u120 Z2793 120),Z4123⟩,⟨Z660,(R u101 Z1894 101),Z3158,Z660⟩,⟨(R Z1014 u28 28),Z2217,Z3789,(R Z1014 u28 28)⟩⟩,⟨⟨Z175,(R u85 Z1481 85),(R u114 Z2586 114),Z4038⟩,⟨Z507,Z1727,Z2858,Z4161⟩,⟨Z747,Z1958,Z3263,Z747⟩,⟨(R u85 Z1103 85),(R u112 Z2260 112),Z3919,(R u85 Z1103 85)⟩⟩,⟨⟨Z288,Z1538,Z2644,Z4064⟩,⟨Z547,Z1796,(R u121 Z2943 121),Z547⟩,⟨Z791,(R u112 Z2042 112),Z3465,Z791⟩,⟨(R u85 Z1169 85),Z2325,Z3941,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z1227 120),(R u112 Z2409 112),Z3974⟩,⟨(R Z404 u80 80),Z1585,(R u114 Z2689 114),Z4103⟩,⟨(R (R Z612 u80 80) u92 92),Z1855,(R (R Z3099 u122 122) u128 128),(R (R Z612 u80 80) u92 92)⟩,⟨Z970,(R Z2164 u122 122),Z3665,Z970⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1363 u25 25) u28 28) u59 59),(R u112 Z2462 112),Z4015⟩,⟨Z492,(R (R Z1654 u92 92) u128 128),(R u114 Z2797 114),Z4130⟩,⟨Z671,Z1905,(R (R Z3206 u122 122) u128 128),Z671⟩,⟨Z1034,Z2221,Z3866,Z1034⟩⟩,⟨⟨Z181,(R u85 Z1490 85),(R (R u114 Z2592 114) u122 122),Z4044⟩,⟨Z518,(R u114 Z1752 114),(R u120 Z2908 120),Z518⟩,⟨Z769,(R u101 Z1985 101),(R u64 Z3277 64),Z769⟩,⟨(R u85 Z1108 85),Z2265,Z3924,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z294 u69 69),Z1542,Z2655,Z4069⟩,⟨Z554,Z1800,(R u58 (R u57 Z2949 57) 58),Z554⟩,⟨Z883,(R u112 Z2048 112),Z3524,Z883⟩,⟨Z1182,(R u112 Z2358 112),Z3946,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1271 121),(R u112 Z2414 112),Z3981⟩,⟨(R u65 Z447 65),Z1591,Z2693,Z4112⟩,⟨Z621,Z1868,(R (R (R Z3104 u92 92) u122 122) u128 128),Z621⟩,⟨Z981,(R Z2169 u122 122),Z3708,Z981⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1367 u25 25) u59 59),(R (R u112 (R Z2485 u80 80) 112) u128 128),Z4023⟩,⟨Z499,(R (R (R Z1658 u80 80) u92 92) u128 128),(R u120 Z2838 120),Z4151⟩,⟨Z702,(R u101 Z1934 101),Z3211,Z702⟩,⟨(R Z1040 u92 92),Z2252,Z3896,(R Z1040 u92 92)⟩⟩,⟨⟨Z185,Z1513,(R (R Z2616 u49 49) u59 59),Z4049⟩,⟨Z531,Z1756,(R u121 Z2935 121),Z531⟩,⟨(R Z775 u80 80),(R u101 Z1996 101),Z3339,(R Z775 u80 80)⟩,⟨(R u85 Z1112 85),Z2269,Z3929,(R u85 Z1112 85)⟩⟩,⟨⟨Z333,Z1547,(R u120 (R u114 Z2674 114) 120),Z4076⟩,⟨Z558,Z1813,(R u58 (R u57 Z2956 57) 58),Z558⟩,⟨Z923,(R u120 (R u112 Z2054 112) 120),Z3577,Z923⟩,⟨Z1213,(R u112 Z2367 112),Z3951,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1219,Z2374,Z3961⟩,⟨Z344,Z1560,(R u120 Z2679 120),Z4084⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1839 u44 44),(R u121 Z3036 121),(R (R Z588 u28 28) u44 44)⟩,⟨(R u114 Z929 114),(R u121 Z2100 121),Z3619,(R u114 Z929 114)⟩⟩,⟨⟨(R u65 Z70 65),Z1331,Z2420,Z3993⟩,⟨Z470,Z1598,(R u120 (R u114 Z2790 114) 120),Z4119⟩,⟨Z654,(R u101 Z1890 101),(R u121 Z3144 121),Z654⟩,⟨(R Z1010 u28 28),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3756,(R Z1010 u28 28)⟩⟩,⟨⟨Z161,(R Z1392 u92 92),(R u114 Z2579 114),Z4034⟩,⟨Z504,(R u101 (R u65 Z1704 65) 101),Z2849,Z4158⟩,⟨(R Z721 u80 80),(R u101 Z1939 101),(R Z3260 u128 128),(R Z721 u80 80)⟩,⟨(R u85 Z1064 85),Z2257,Z3915,(R u85 Z1064 85)⟩⟩,⟨⟨Z285,Z1532,Z2641,Z4059⟩,⟨Z544,Z1770,(R u121 Z2940 121),Z544⟩,⟨Z785,Z2009,Z3437,Z785⟩,⟨(R u85 Z1166 85),(R u101 Z2317 101),Z3938,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z1223 120),Z2394,Z3969⟩,⟨(R Z400 u80 80),Z1582,(R u120 (R u114 Z2686 114) 120),Z4098⟩,⟨Z593,Z1845,(R u121 Z3040 121),Z593⟩,⟨Z967,Z2117,Z3656,Z967⟩⟩,⟨⟨(R u65 Z117 65),(R Z1339 u122 122),Z2427,Z4006⟩,⟨Z488,(R u64 Z1621 64),(R u120 Z2794 120),Z4126⟩,⟨(R Z668 u69 69),(R u101 Z1895 101),Z3192,(R Z668 u69 69)⟩,⟨(R Z1015 u28 28),Z2218,Z3792,(R Z1015 u28 28)⟩⟩,⟨⟨Z176,(R u85 Z1482 85),(R (R u114 Z2588 114) u122 122),Z4039⟩,⟨Z510,(R Z1737 u50 50),(R u120 Z2888 120),Z4165⟩,⟨Z761,(R u37 Z1959 37),(R u64 Z3265 64),Z761⟩,⟨(R u85 Z1104 85),(R u112 Z2261 112),Z3920,(R u85 Z1104 85)⟩⟩,⟨⟨Z289,Z1539,Z2645,Z4066⟩,⟨Z548,Z1797,(R u121 Z2944 121),Z548⟩,⟨Z794,(R u120 Z2043 120),Z3508,Z794⟩,⟨(R u85 Z1170 85),Z2329,Z3943,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z1228 120),(R u112 Z2411 112),Z3978⟩,⟨(R u65 Z434 65),Z1586,(R u120 Z2690 120),Z4104⟩,⟨(R (R Z614 u80 80) u92 92),Z1865,(R (R (R Z3100 u92 92) u122 122) u128 128),(R (R Z614 u80 80) u92 92)⟩,⟨Z972,(R Z2166 u122 122),Z3668,Z972⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1364 u25 25) u28 28) u59 59),(R u112 Z2466 112),Z4017⟩,⟨Z495,(R (R (R Z1655 u80 80) u92 92) u128 128),(R u114 Z2798 114),Z4131⟩,⟨Z677,(R u37 Z1906 37),(R (R Z3207 u122 122) u128 128),Z677⟩,⟨(R Z1036 u92 92),Z2222,Z3875,(R Z1036 u92 92)⟩⟩,⟨⟨Z182,(R u85 Z1493 85),(R (R u114 Z2593 114) u122 122),Z4045⟩,⟨Z519,Z1753,(R (R u120 Z2909 120) u128 128),Z519⟩,⟨(R Z772 u80 80),(R u101 Z1986 101),Z3327,(R Z772 u80 80)⟩,⟨(R u85 Z1109 85),(R u112 Z2266 112),Z3925,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1543,Z2656,Z4072⟩,⟨Z555,Z1801,(R u58 (R u57 Z2950 57) 58),Z555⟩,⟨Z920,(R u120 Z2049 120),Z3569,Z920⟩,⟨Z1187,(R u112 Z2359 112),Z3948,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u121 Z1274 121),(R u112 Z2415 112),Z3983⟩,⟨(R u65 Z450 65),Z1592,(R u101 (R u85 Z2736 85) 101),Z4113⟩,⟨Z622,Z1869,(R u121 Z3132 121),Z622⟩,⟨Z982,Z2170,Z3716,Z982⟩⟩,⟨⟨Z141,(R Z1388 u92 92),(R (R u112 (R Z2486 u80 80) 112) u128 128),Z4024⟩,⟨Z500,(R u37 (R u1 Z1666 1) 37),(R u120 Z2839 120),Z4152⟩,⟨Z714,(R u101 Z1935 101),(R u64 Z3220 64),Z714⟩,⟨(R Z1041 u92 92),Z2253,Z3897,(R Z1041 u92 92)⟩⟩,⟨⟨Z190,Z1516,(R (R Z2618 u49 49) u59 59),Z4050⟩,⟨Z539,(R u114 Z1757 114),(R u121 Z2936 121),Z539⟩,⟨Z778,(R u101 Z1997 101),Z3341,Z778⟩,⟨Z1128,Z2273,Z3930,Z1128⟩⟩,⟨⟨Z334,Z1550,(R u114 Z2675 114),Z4077⟩,⟨Z559,Z1814,(R u121 Z3026 121),Z559⟩,⟨(R u114 Z924 114),(R u112 Z2055 112),Z3578,(R u114 Z924 114)⟩,⟨(R u120 Z1215 120),(R u112 Z2368 112),Z3954,(R u120 Z1215 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1220,Z2375,Z3964⟩,⟨(R Z352 u69 69),Z1563,(R u120 Z2680 120),Z4090⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1842 u44 44),(R u121 Z3037 121),(R (R Z589 u28 28) u44 44)⟩,⟨(R Z930 u81 81),(R u121 Z2102 121),Z3620,(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1336 u92 92) u122 122),Z2421,Z3995⟩,⟨Z471,Z1599,(R u120 (R u114 Z2791 114) 120),Z4121⟩,⟨Z656,(R u101 Z1891 101),(R u121 Z3150 121),Z656⟩,⟨(R Z1011 u28 28),(R (R Z2195 u44 44) u59 59),Z3763,(R Z1011 u28 28)⟩⟩,⟨⟨Z172,Z1393,(R u114 Z2580 114),Z4035⟩,⟨Z505,Z1712,Z2850,Z4159⟩,⟨(R Z723 u80 80),(R u101 Z1941 101),(R Z3261 u128 128),(R Z723 u80 80)⟩,⟨(R u85 Z1066 85),Z2258,Z3916,(R u85 Z1066 85)⟩⟩,⟨⟨Z286,Z1533,Z2642,Z4062⟩,⟨Z545,Z1773,(R u121 Z2941 121),Z545⟩,⟨Z788,Z2011,Z3439,Z788⟩,⟨(R u85 Z1167 85),(R u101 Z2320 101),Z3939,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z1224 120),Z2399,Z3970⟩,⟨(R Z401 u80 80),Z1583,(R u114 Z2687 114),Z4100⟩,⟨Z595,Z1848,(R u121 Z3041 121),Z595⟩,⟨Z968,(R (R Z2139 u41 41) u44 44),Z3660,Z968⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1340 u92 92) u122 122),Z2428,Z4011⟩,⟨Z489,(R Z1627 u28 28),(R u120 Z2795 120),Z4127⟩,⟨(R Z669 u69 69),(R u101 Z1898 101),Z3204,(R Z669 u69 69)⟩,⟨Z1027,Z2219,Z3830,Z1027⟩⟩,⟨⟨Z177,(R u85 Z1487 85),(R (R u114 Z2589 114) u122 122),Z4040⟩,⟨Z512,Z1749,(R (R u120 Z2906 120) u128 128),Z4166⟩,⟨Z762,(R u37 Z1960 37),(R u64 Z3268 64),Z762⟩,⟨(R u85 Z1106 85),(R u112 Z2262 112),Z3922,(R u85 Z1106 85)⟩⟩,⟨⟨Z291,Z1540,Z2646,Z4067⟩,⟨Z550,Z1798,(R (R u121 Z2945 121) u122 122),Z550⟩,⟨(R u21 (R u1 Z836 1) 21),(R u120 (R u112 Z2045 112) 120),Z3512,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1171 85),Z2339,Z3944,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1265 121),(R u112 Z2412 112),Z3979⟩,⟨(R u65 Z441 65),Z1587,(R u120 Z2691 120),Z4107⟩,⟨(R (R Z616 u80 80) u92 92),Z1866,(R (R (R Z3101 u92 92) u122 122) u128 128),(R (R Z616 u80 80) u92 92)⟩,⟨Z979,(R Z2167 u122 122),Z3670,Z979⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R u112 Z2482 112) u128 128),Z4019⟩,⟨Z497,(R (R Z1656 u80 80) u128 128),Z2806,Z4132⟩,⟨Z694,(R u101 Z1932 101),(R Z3209 u122 122),Z694⟩,⟨(R Z1037 u92 92),(R u112 Z2250 112),Z3881,(R Z1037 u92 92)⟩⟩,⟨⟨Z183,Z1496,Z2594,Z4047⟩,⟨Z521,(R u114 Z1754 114),(R (R u120 Z2910 120) u128 128),Z521⟩,⟨(R Z773 u80 80),(R u101 Z1987 101),Z3328,(R Z773 u80 80)⟩,⟨(R u85 Z1110 85),(R u112 Z2267 112),Z3927,(R u85 Z1110 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1544,Z2657,Z4073⟩,⟨Z556,Z1808,(R u58 (R u57 Z2952 57) 58),Z556⟩,⟨Z921,(R u120 (R u112 Z2051 112) 120),Z3572,Z921⟩,⟨Z1193,Z2361,Z3949,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z1277 121),(R u112 Z2416 112),Z3985⟩,⟨Z455,Z1595,(R u101 (R u85 Z2742 85) 101),Z4114⟩,⟨Z645,Z1870,(R u121 Z3137 121),Z645⟩,⟨(R Z983 u81 81),Z2188,Z3721,(R Z983 u81 81)⟩⟩,⟨⟨Z158,(R Z1389 u92 92),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4031⟩,⟨Z501,(R u101 (R u65 Z1692 65) 101),(R u120 Z2840 120),Z4153⟩,⟨(R Z718 u80 80),(R u101 Z1936 101),(R u64 Z3221 64),(R Z718 u80 80)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u112 Z2254 112),Z3898,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z191,Z1527,Z2626,Z4052⟩,⟨Z541,(R u114 Z1758 114),(R u121 Z2937 121),Z541⟩,⟨Z780,(R u101 Z1998 101),Z3432,Z780⟩,⟨(R u85 Z1156 85),(R u101 Z2304 101),Z3933,(R u85 Z1156 85)⟩⟩,⟨⟨Z335,Z1551,(R u114 Z2676 114),Z4078⟩,⟨Z560,Z1815,(R u121 Z3027 121),Z560⟩,⟨(R u114 Z925 114),(R u120 (R u112 Z2057 112) 120),Z3579,(R u114 Z925 114)⟩,⟨Z1216,(R u112 Z2369 112),Z3958,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z1221 120),Z2380,Z3965⟩,⟨Z353,Z1572,(R u120 (R u114 Z2684 114) 120),Z4093⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1843 u44 44),(R u121 Z3038 121),(R (R Z590 u28 28) u44 44)⟩,⟨Z936,(R u121 Z2106 121),Z3635,Z936⟩⟩,⟨⟨Z88,(R (R Z1337 u92 92) u122 122),Z2424,Z3997⟩,⟨Z472,Z1603,(R u120 (R u114 Z2792 114) 120),Z4122⟩,⟨Z657,(R u101 Z1892 101),Z3155,Z657⟩,⟨(R Z1013 u28 28),Z2205,Z3784,(R Z1013 u28 28)⟩⟩,⟨⟨Z173,(R u85 Z1475 85),(R u114 Z2583 114),Z4037⟩,⟨Z506,Z1723,Z2852,Z4160⟩,⟨Z724,Z1957,(R Z3262 u128 128),Z724⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2259,Z3918,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z287,Z1537,Z2643,Z4063⟩,⟨Z546,Z1774,(R u121 Z2942 121),Z546⟩,⟨Z789,(R (R Z2035 u48 48) u56 56),Z3452,Z789⟩,⟨(R u85 Z1168 85),(R u101 Z2322 101),Z3940,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u120 Z1226 120),Z2401,Z3971⟩,⟨(R Z403 u80 80),Z1584,(R u114 Z2688 114),Z4102⟩,⟨Z600,Z1854,Z3052,Z600⟩,⟨Z969,Z2158,Z3661,Z969⟩⟩,⟨⟨(R u65 Z125 65),Z1341,Z2434,Z4013⟩,⟨Z491,(R (R Z1653 u80 80) u92 92),(R u114 Z2796 114),Z4128⟩,⟨(R Z670 u69 69),(R u101 (R Z1904 u69 69) 101),(R (R Z3205 u122 122) u128 128),(R Z670 u69 69)⟩,⟨Z1031,Z2220,Z3854,Z1031⟩⟩,⟨⟨Z178,(R u85 Z1488 85),(R (R u114 Z2591 114) u122 122),Z4043⟩,⟨Z516,(R u114 Z1750 114),(R (R u120 Z2907 120) u128 128),Z4167⟩,⟨Z767,(R u37 Z1961 37),(R u64 Z3271 64),Z767⟩,⟨(R u85 Z1107 85),Z2264,Z3923,(R u85 Z1107 85)⟩⟩,⟨⟨Z293,Z1541,Z2647,Z4068⟩,⟨Z551,Z1799,(R u58 (R u57 Z2947 57) 58),Z551⟩,⟨(R u21 (R u1 Z842 1) 21),(R u112 Z2046 112),Z3515,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1180,(R u112 Z2356 112),Z3945,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1268 121),(R u112 Z2413 112),Z3980⟩,⟨(R u65 Z443 65),Z1588,(R u120 Z2692 120),Z4111⟩,⟨(R (R Z617 u80 80) u92 92),Z1867,(R (R Z3102 u92 92) u122 122),(R (R Z617 u80 80) u92 92)⟩,⟨Z980,(R Z2168 u122 122),Z3689,Z980⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1366 u28 28) u59 59),(R (R u112 (R Z2484 u80 80) 112) u128 128),Z4021⟩,⟨Z498,(R (R (R Z1657 u80 80) u92 92) u128 128),(R u120 Z2837 120),Z4148⟩,⟨Z697,(R u101 Z1933 101),(R (R Z3210 u122 122) u128 128),Z697⟩,⟨(R Z1039 u92 92),Z2251,Z3895,(R Z1039 u92 92)⟩⟩,⟨⟨Z184,Z1500,(R (R Z2615 u49 49) u59 59),Z4048⟩,⟨Z522,(R u114 Z1755 114),(R (R u120 Z2911 120) u128 128),Z522⟩,⟨(R Z774 u80 80),(R u101 Z1995 101),Z3335,(R Z774 u80 80)⟩,⟨(R u85 Z1111 85),(R u112 Z2268 112),Z3928,(R u85 Z1111 85)⟩⟩,⟨⟨Z331,Z1545,Z2667,Z4074⟩,⟨Z557,Z1811,(R u58 (R u57 Z2953 57) 58),Z557⟩,⟨(R u114 Z922 114),(R u112 Z2052 112),Z3574,(R u114 Z922 114)⟩,⟨Z1199,(R u112 Z2366 112),Z3950,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1288,(R u112 Z2417 112),Z3987⟩,⟨Z459,Z1596,(R u101 (R u85 Z2745 85) 101),Z4117⟩,⟨Z647,(R u37 (R Z1888 u5 5) 37),(R u121 Z3138 121),Z647⟩,⟨(R Z985 u81 81),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3722,(R Z985 u81 81)⟩⟩,⟨⟨Z159,(R Z1390 u92 92),(R u121 (R u114 Z2516 114) 121),Z4032⟩,⟨Z502,(R u101 (R u65 Z1698 65) 101),(R u120 Z2841 120),Z4156⟩,⟨(R Z719 u80 80),(R u101 Z1937 101),(R Z3258 u128 128),(R Z719 u80 80)⟩,⟨(R u85 Z1060 85),(R u112 Z2255 112),Z3905,(R u85 Z1060 85)⟩⟩,⟨⟨Z247,Z1529,Z2630,Z4054⟩,⟨Z542,Z1760,(R u121 Z2938 121),Z542⟩,⟨Z782,(R u101 Z1999 101),Z3433,Z782⟩,⟨(R u85 Z1157 85),(R u101 Z2310 101),Z3935,(R u85 Z1157 85)⟩⟩,⟨⟨Z336,Z1553,(R u114 Z2677 114),Z4080⟩,⟨Z564,Z1817,(R u121 Z3028 121),Z564⟩,⟨Z926,(R u121 Z2093 121),Z3614,Z926⟩,⟨(R u120 Z1217 120),(R u112 Z2370 112),Z3959,(R u120 Z1217 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
