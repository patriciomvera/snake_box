import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211631) (lf 155653) (lf 155653)) (lf 55528357437477) (lf 96114251522628260181950494) (lf 13503516619794991923246)) (node (node (lf 84122371432581) (lf 139648178307096) (lf 84122371432581) (lf 84122371432581)) (lf 1925295) (lf 97926681079912863791333380) (lf 2089087)) (node (node (lf 86321931657349) (lf 98967321215016) (lf 86321931657349) (lf 86321931657349)) (lf 132503030800529) (lf 1712209) (lf 3195163)) (node (node (lf 121506840682645) (lf 17046683715) (lf 121506840682645) (lf 121506840682645)) (lf 136901614280873) (lf 1603340847750594628) (lf 3522881))) (node (node (node (lf 1409359877) (lf 3473785) (lf 1409359877) (lf 1409359877)) (lf 30239724216359) (lf 140200551768223) (lf 16175177905)) (node (node (lf 96217938927759) (lf 136349911810076) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 44535120453641) (lf 141304359002305)) (node (node (lf 3691175943) (lf 12080144436) (lf 3691175943) (lf 3691175943)) (lf 12550856883) (lf 186923151294484) (lf 3309863)) (node (node (lf 122608365609119) (lf 139653278580836) (lf 122608365609119) (lf 122608365609119)) (lf 94905178124558541550665754) (lf 16577781927) (lf 3162443))) (node (node (node (lf 1543577607) (lf 85771570872336) (lf 1543577607) (lf 1543577607)) (lf 6715398561535624495238) (lf 106115691421873) (lf 17114800375)) (node (node (lf 7674638256168252850312) (lf 136350046027806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449468943) (lf 12175328519692063703106) (lf 3293443)) (node (node (lf 1261025489527685140) (lf 126456051843126) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 828761849185206420) (lf 14967070931) (lf 3211569)) (node (node (lf 18143888220177) (lf 2064624) (lf 18143888220177) (lf 18143888220177)) (lf 106115557187741) (lf 16711983273) (lf 3408215))) (node (node (node (lf 22541666164743) (lf 86871619387416) (lf 22541666164743) (lf 22541666164743)) (lf 12416589993) (lf 565315) (lf 8523833435)) (node (node (lf 1677893651) (lf 15301640227) (lf 1677893651) (lf 1677893651)) (lf 26941055115281) (lf 14832771277) (lf 3326223)) (node (node (lf 1269787) (lf 16913006656) (lf 1269787) (lf 1269787)) (lf 9076653869361651826838) (lf 122610177917086) (lf 3178813)) (node (lf 88521223381137) (lf 1564735) (lf 1958123) (lf 3342691)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342703) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078338053) (lf 106115691372719) (lf 140203907735759)) (node (node (lf 92919001391241) (lf 92369446043676) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 1630279) (lf 210015244730430)) (node (node (lf 702645114753925252) (lf 13087604776) (lf 702645114753925252) (lf 702645114753925252)) (lf 8855234388183685070992) (lf 12396576851988690042896) (lf 3359007)) (node (node (lf 6936696433977169445004) (lf 13422649416) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136902151184537) (lf 15906676963) (lf 3260741))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (lf 56627600613383) (lf 9371806279240076607646) (lf 1007715)) (node (node (lf 927828394321764486) (lf 10940039198) (lf 927828394321764486) (lf 927828394321764486)) (lf 12684992653) (lf 1477224663142154248) (lf 141304224751857)) (node (node (lf 87421443301511) (lf 126455917625396) (lf 87421443301511) (lf 87421443301511)) (lf 33538661834789) (lf 22951804950) (lf 3424553)) (node (node (lf 8191075032088930599054) (lf 136354877866086) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 16845889723) (lf 15504023753) (lf 3293515))) (node (node (node (lf 4764917767) (lf 98965710602256) (lf 4764917767) (lf 4764917767)) (lf 26940786663461) (lf 106115557171377) (lf 17114783927)) (node (node (lf 1812111379) (lf 11275624488) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 1925325) (lf 3416479)) (node (node (lf 84122774184073) (lf 136351656640566) (lf 84122774184073) (lf 84122774184073)) (lf 30239992635415) (lf 6241869853) (lf 3375413)) (node (node (lf 4362346525) (lf 17047715966) (lf 4362346525) (lf 4362346525)) (lf 139100906021021) (lf 16174882985) (lf 3539287))) (node (node (node (lf 40133852209157) (lf 98966247473176) (lf 40133852209157) (lf 40133852209157)) (lf 368675) (lf 1630403) (lf 17114833147)) (node (node (lf 29139004497941) (lf 876579) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783081) (lf 15906480269) (lf 3211543)) (node (node (lf 10404368998033204142098) (lf 15301640259) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974297) (lf 23623073872) (lf 3309885)) (node (lf 864779649745649808) (lf 35738356211743) (lf 1639370194860933196) (lf 3506533)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (lf 88255274414894044026257412) (lf 140200686117039) (lf 140203773255855)) (node (node (lf 9887797121271134789636) (lf 10469531676) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4094009381) (lf 56629748359175) (lf 9445881521099734106334)) (node (node (lf 2080579607) (lf 11275165736) (lf 2080579607) (lf 2080579607)) (lf 3959857203) (lf 132505178579145) (lf 3178789)) (node (node (lf 1302559) (lf 16913072200) (lf 1302559) (lf 1302559)) (lf 9150449853405433495704) (lf 1892455) (lf 3227975))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (lf 88859811084653856798556166) (lf 35738356162593) (lf 2056439)) (node (node (lf 44533509398543) (lf 105563719991326) (lf 44533509398543) (lf 44533509398543)) (lf 3288719399) (lf 14564335817) (lf 1157564759124410608)) (node (node (lf 100615985488007) (lf 136351522422836) (lf 100615985488007) (lf 100615985488007)) (lf 1387141674136125476) (lf 16644776136) (lf 3162411)) (node (node (lf 18144022470681) (lf 1966315) (lf 18144022470681) (lf 18144022470681)) (lf 35738222026805) (lf 16175128745) (lf 3293521))) (node (node (node (lf 10134610055) (lf 125353990062096) (lf 10134610055) (lf 10134610055)) (lf 1333088032240467976) (lf 141300197695665) (lf 3080313)) (node (node (lf 10134659219) (lf 12215148598) (lf 10134659219) (lf 10134659219)) (lf 12819226767) (lf 1925339) (lf 3547567)) (node (node (lf 119307817394325) (lf 13087801408) (lf 119307817394325) (lf 119307817394325)) (lf 1396146124410372118) (lf 6241755165) (lf 3522869)) (node (lf 4362346513) (lf 106115557073053) (lf 1117024664419893416) (lf 3375457))) (node (node (node (lf 40134926016521) (lf 109961363914776) (lf 40134926016521) (lf 40134926016521)) (lf 483363) (lf 5167980613) (lf 17114816699)) (node (node (lf 29139004465157) (lf 1966115) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607919) (lf 5436465167) (lf 3326231)) (node (node (lf 102815008792731) (lf 1925187) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184567) (lf 193520221159456) (lf 3244351)) (node (lf 417827) (lf 69823350956063) (lf 139104396091565) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (lf 125906229502117) (lf 140200551866527) (lf 132507192107185)) (node (node (lf 918828891648401540) (lf 126454307012636) (lf 918828891648401540) (lf 918828891648401540)) (lf 7315365933) (lf 1035941177349128326) (lf 9445881518900173848766)) (node (node (lf 2080563219) (lf 16912810024) (lf 2080563219) (lf 2080563219)) (lf 92484965266054652776169490) (lf 941365585509941392) (lf 3162407)) (node (node (lf 10551816850933027127310) (lf 15772450916) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 4228341811) (lf 1612349146651181094) (lf 3408201))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (lf 100616656707719) (lf 1441187619047702560) (lf 2056419)) (node (node (lf 6493974569610265067656) (lf 126454441230366) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228243495) (lf 647245) (lf 3195139)) (node (node (lf 18143619768341) (lf 12214362166) (lf 18143619768341) (lf 18143619768341)) (lf 1387141674136010772) (lf 8255152219) (lf 3309867)) (node (node (lf 2214846489) (lf 2064619) (lf 2214846489) (lf 2214846489)) (lf 11658630518499585654812) (lf 16712081637) (lf 3473749))) (node (node (node (lf 13356032135) (lf 16107307024) (lf 13356032135) (lf 13356032135)) (lf 97318121824393) (lf 9445602264933595545760) (lf 17249018073)) (node (node (lf 14161207443) (lf 1597475) (lf 14161207443) (lf 14161207443)) (lf 35737416622121) (lf 7315529805) (lf 3293449)) (node (node (lf 7969822190145161576596) (lf 12885778496) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 7010591510958326464662) (lf 121510666272924) (lf 3473719)) (node (lf 106113677910173) (lf 139100905971885) (lf 909419) (lf 3514795))) (node (node (node (lf 84122371432583) (lf 15771828248) (lf 84122371432583) (lf 84122371432583)) (lf 1417379) (lf 4899512325) (lf 1153060609606910140)) (node (node (lf 83417800140907063963435012) (lf 2064419) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751766673) (lf 16040845519) (lf 3473689)) (node (node (lf 51129237069845) (lf 16643981379) (lf 51129237069845) (lf 51129237069845)) (lf 106115288703145) (lf 15504023779) (lf 3375425)) (node (lf 1466531) (lf 69823216672799) (lf 1957999) (lf 3195245))))) (node (node (node (node (node (lf 286725) (lf 3244399) (lf 286725) (lf 286725)) (lf 29139809902597) (lf 106115691405495) (lf 13503584176538449985582)) (node (node (lf 110510650499205) (lf 86871887822876) (lf 110510650499205) (lf 110510650499205)) (lf 1532067) (lf 125907571875973) (lf 69827243663423)) (node (node (lf 99516339658901) (lf 100066832859176) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607889) (lf 5436465225) (lf 3244315)) (node (node (lf 121508719763613) (lf 17047249022) (lf 121508719763613) (lf 121508719763613)) (lf 136901614280857) (lf 1603340847750594596) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (lf 56628003282983) (lf 7084410014100092207262) (lf 141303419347121)) (node (node (lf 113810124972175) (lf 16912711708) (lf 113810124972175) (lf 113810124972175)) (lf 12684992677) (lf 44535120437257) (lf 141304358969585)) (node (node (lf 84022336846697872777953286) (lf 13087703092) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282388627) (lf 22817767444) (lf 3326247)) (node (node (lf 122606218076311) (lf 15435915366) (lf 122606218076311) (lf 122606218076311)) (lf 12819341499) (lf 9076870067985174806694) (lf 3195211))) (node (node (node (lf 4764803079) (lf 9663963152) (lf 4764803079) (lf 4764803079)) (lf 8486322024707362447522) (lf 141300197744829) (lf 16712130791)) (node (node (lf 7674638256168252833928) (lf 16912728094) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702695) (lf 1695949) (lf 3318163)) (node (node (lf 1261021641035644936) (lf 12214689846) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 846776247694688404) (lf 9224371956933029675162) (lf 3244337)) (node (node (lf 35736342732825) (lf 17047617662) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472891) (lf 15369576617) (lf 3424599))) (node (node (node (lf 40133852209159) (lf 10200834072) (lf 40133852209159) (lf 40133852209159)) (lf 11879653513) (lf 581699) (lf 8523833403)) (node (node (lf 29139004465171) (lf 15302156388) (lf 29139004465171) (lf 29139004465171)) (lf 35737416605713) (lf 15906513101) (lf 3522833)) (node (node (lf 32437673631771) (lf 139650862661696) (lf 32437673631771) (lf 32437673631771)) (lf 9076653868811560468630) (lf 139652943790238) (lf 3195197)) (node (lf 106113677893785) (lf 35738356244535) (lf 1925347) (lf 3375461)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (lf 55528894341157) (lf 106115691372703) (lf 140203907735727)) (node (node (lf 110511187435657) (lf 98966515908636) (lf 110511187435657) (lf 110511187435657)) (lf 3288703013) (lf 5302198343) (lf 210015244632126)) (node (node (lf 1237015) (lf 109962437656616) (lf 1237015) (lf 1237015)) (lf 8855301943827497320592) (lf 132505178595529) (lf 3440927)) (node (node (lf 8117288054694580748428) (lf 15772221512) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136901614182553) (lf 15906676901) (lf 3293509))) (node (node (node (lf 4630683653) (lf 3277179) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 1581121) (lf 1007667)) (node (node (lf 927837190414786694) (lf 92369580261406) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906349229) (lf 1477224663142137864) (lf 141304224751809)) (node (node (lf 100615985504407) (lf 12080472116) (lf 100615985504407) (lf 100615985504407)) (lf 33538661834773) (lf 2801686) (lf 3457321)) (node (node (lf 8191210140627843104918) (lf 16913317990) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12550824091) (lf 15504023721) (lf 3342667))) (node (node (node (lf 4765048839) (lf 100065222246416) (lf 4765048839) (lf 4765048839)) (lf 22542605918217) (lf 106115557105825) (lf 16577781943)) (node (node (lf 1812127763) (lf 12080021539) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 1695939) (lf 3449251)) (node (node (lf 119307280507029) (lf 16912924726) (lf 119307280507029) (lf 119307280507029)) (lf 34638307581975) (lf 6241869853) (lf 3391797)) (node (lf 35736342700049) (lf 106115557138605) (lf 16711753897) (lf 3359067))) (node (node (node (lf 40134925950981) (lf 100065759117336) (lf 40134925950981) (lf 40134925950981)) (lf 483373) (lf 1728707) (lf 16980599003)) (node (node (lf 1946361877) (lf 1925155) (lf 1946361877) (lf 1946361877)) (lf 97318524493969) (lf 1695823) (lf 3227927)) (node (node (lf 10404369013426501156891) (lf 15302418532) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136901614297269) (lf 193520221159456) (lf 3326269)) (node (lf 1335331) (lf 69823350956087) (lf 1639370194860736556) (lf 3539301)))) (node (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 140200686117023) (lf 9372026984762366017710)) (node (node (lf 86321394720901) (lf 13087506460) (lf 86321394720901) (lf 86321394720901)) (lf 3020201997) (lf 6912860231) (lf 9445881521099734106302)) (node (node (lf 30238247673863) (lf 15771959336) (lf 30238247673863) (lf 30238247673863)) (lf 3557187603) (lf 114912724066449) (lf 3227941)) (node (node (lf 34636831121431) (lf 139651399532616) (lf 34636831121431) (lf 34636831121431)) (lf 4228358203) (lf 56631493189671) (lf 3293511))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (lf 88859811120685952352403462) (lf 35738221944865) (lf 2023651)) (node (node (lf 26940249612297) (lf 13087522846) (lf 26940249612297) (lf 26940249612297)) (lf 4228259887) (lf 14027399305) (lf 1157564758855909568)) (node (node (lf 711652314142883974) (lf 16912908340) (lf 711652314142883974) (lf 711652314142883974)) (lf 1387141674136125460) (lf 14564262040) (lf 3195179)) (node (node (lf 35736342749213) (lf 16643981419) (lf 35736342749213) (lf 35736342749213)) (lf 35738221977645) (lf 16711999689) (lf 3342673))) (node (node (node (lf 11208351879) (lf 126453501706256) (lf 11208351879) (lf 11208351879)) (lf 1333091880732508168) (lf 141300197630113) (lf 3080313)) (node (node (lf 10403094675) (lf 12885426211) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 1053962173398220994) (lf 3383707)) (node (node (lf 119307280490633) (lf 109964048269376) (lf 119307280490633) (lf 119307280490633)) (lf 1396149973036613654) (lf 6241755165) (lf 3359031)) (node (lf 87045020344130017658339344) (lf 139101174472877) (lf 1117024664285675688) (lf 3408225))) (node (node (node (lf 40134926082057) (lf 125354526933016) (lf 40134926082057) (lf 40134926082057)) (lf 876603) (lf 55530505183301) (lf 141304224768189)) (node (node (lf 1946329093) (lf 1966243) (lf 1946329093) (lf 1946329093)) (lf 132503030849681) (lf 7449731143) (lf 3375385)) (node (node (lf 120407194837147) (lf 1925315) (lf 120407194837147) (lf 120407194837147)) (lf 101717107875993) (lf 1859683) (lf 3277119)) (node (lf 811043) (lf 69823216705591) (lf 139104127590605) (lf 3506535)))) (node (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (lf 6641602578041397330052) (lf 105015642808479) (lf 16175194289)) (node (node (lf 25840603766799) (lf 10469859356) (lf 25840603766799) (lf 25840603766799)) (lf 90673421238059478307602444) (lf 1646665) (lf 9408965512754617893054)) (node (node (lf 3691175955) (lf 139649252048936) (lf 3691175955) (lf 3691175955)) (lf 12282405043) (lf 119860928987282) (lf 3211559)) (node (node (lf 10551816850933027094542) (lf 16107995236) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 4228341787) (lf 1612345298024710182) (lf 3424585))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (lf 127005875314855) (lf 11806208975238779502624) (lf 2056371)) (node (node (lf 7674566190327676371080) (lf 10604077086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3154436111) (lf 745549) (lf 3227907)) (node (node (lf 13745439023113) (lf 13087719478) (lf 13745439023113) (lf 13745439023113)) (lf 103915996881045) (lf 6241869851) (lf 3326251)) (node (node (lf 35736342749201) (lf 17046683755) (lf 35736342749201) (lf 35736342749201)) (lf 11658617006051033448476) (lf 16175112393) (lf 3490133))) (node (node (node (lf 7305658333200028598407) (lf 136349106503696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653543) (lf 9445602264933595480224) (lf 16711884985)) (node (node (lf 12013756563) (lf 1597603) (lf 12013756563) (lf 12013756563)) (lf 26941189333009) (lf 6241755205) (lf 3326217)) (node (node (lf 7969822186296669536392) (lf 15772155968) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9076653869361651925158) (lf 140202699612319) (lf 3506487)) (node (lf 88521357598865) (lf 139100905971869) (lf 876643) (lf 3539297))) (node (node (node (lf 110510650499207) (lf 16107372568) (lf 110510650499207) (lf 110510650499207)) (lf 1532077) (lf 55530236715013) (lf 1153060609606779068)) (node (node (lf 86321931657363) (lf 2064547) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607917) (lf 14966972559) (lf 3490073)) (node (node (lf 51131384569883) (lf 16644595832) (lf 51131384569883) (lf 51131384569883)) (lf 106115288703129) (lf 8634112179769926238370) (lf 3408193)) (node (lf 1859747) (lf 69823216607263) (lf 69826438291535) (lf 3244397))))) (node (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (lf 55528894308389) (lf 106115691405471) (lf 140203907735783)) (node (node (lf 92919001325701) (lf 10469269532) (lf 92919001325701) (lf 92919001325701)) (lf 1925307) (lf 918844288368394372) (lf 210015244730478)) (node (node (lf 99516071190661) (lf 105564391079976) (lf 99516071190661) (lf 99516071190661)) (lf 7084346957107568115856) (lf 5436448841) (lf 3277083)) (node (node (lf 121508719730837) (lf 125357748158536) (lf 121508719730837) (lf 121508719730837)) (lf 106115288604825) (lf 1603336999258325028) (lf 3178821))) (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (lf 30239321546759) (lf 9371810785588751548590) (lf 17248952497)) (node (node (lf 113810124955783) (lf 139648446742556) (lf 113810124955783) (lf 113810124955783)) (lf 11611185293) (lf 1477224663142154308) (lf 141304358969537)) (node (node (lf 87421443301523) (lf 109963242962996) (lf 87421443301523) (lf 87421443301523)) (lf 6863008549520194945170) (lf 22817570836) (lf 3375401)) (node (node (lf 122608365592731) (lf 15772467302) (lf 122608365592731) (lf 122608365592731)) (lf 16845873339) (lf 16175128805) (lf 3244363))) (node (node (node (lf 1543626759) (lf 10939924496) (lf 1543626759) (lf 1543626759)) (lf 8486285992611741450374) (lf 106115691389105) (lf 16712130743)) (node (node (lf 1204243) (lf 139648580960286) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 1679555) (lf 3326211)) (node (node (lf 1261025489527685128) (lf 15772074038) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 846777897163456660) (lf 1810525) (lf 3277107)) (node (node (lf 2214830105) (lf 16913465464) (lf 2214830105) (lf 2214830105)) (lf 103916399665309) (lf 16712081609) (lf 3473751))) (node (node (node (lf 40134925950983) (lf 10939990040) (lf 40134925950983) (lf 40134925950983)) (lf 6789194545579406164104) (lf 811075) (lf 8255135803)) (node (node (lf 1946329107) (lf 15435874339) (lf 1946329107) (lf 1946329107)) (lf 35737416572945) (lf 14832738501) (lf 3490067)) (node (node (lf 50029859676187) (lf 13422362691) (lf 50029859676187) (lf 50029859676187)) (lf 106115288719541) (lf 139652943691934) (lf 3244349)) (node (lf 106113677893777) (lf 69823350956091) (lf 2056427) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (lf 55528894275589) (lf 140200686117047) (lf 140203773452495)) (node (node (lf 110512261177481) (lf 100066027552796) (lf 110512261177481) (lf 110512261177481)) (lf 4094042157) (lf 6912811079) (lf 1720444884832075838)) (node (node (lf 30238247673875) (lf 125355600674856) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 114912858284177) (lf 3522847)) (node (node (lf 8117414157133615939732) (lf 16107765832) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9150449853405433594024) (lf 15369543845) (lf 3342661))) (node (node (node (lf 4630814725) (lf 3309947) (lf 4630814725) (lf 4630814725)) (lf 56628540137479) (lf 35738356260913) (lf 811059)) (node (node (lf 1187857) (lf 98966650126366) (lf 1187857) (lf 1187857)) (lf 15906218125) (lf 13490512009) (lf 141304224686273)) (node (node (lf 100615582834823) (lf 15772057652) (lf 100615582834823) (lf 100615582834823)) (lf 29140480991253) (lf 22951804950) (lf 3506473)) (node (node (lf 8191210140627843072142) (lf 139653412798566) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9224227824150620029082) (lf 16712081639) (lf 3178833))) (node (node (node (lf 10134560903) (lf 13087408144) (lf 10134560903) (lf 10134560903)) (lf 26940786663433) (lf 141300197728433) (lf 2039929)) (node (node (lf 3422740499) (lf 12080930868) (lf 3422740499) (lf 3422740499)) (lf 11745419407) (lf 1794255) (lf 3482023)) (node (node (lf 119307817394327) (lf 139650191573046) (lf 119307817394327) (lf 119307817394327)) (lf 1396149973036711974) (lf 761933) (lf 3473717)) (node (lf 2214797329) (lf 106115557138589) (lf 1117024664420122824) (lf 3391835))) (node (node (node (lf 22541666230281) (lf 105563317338136) (lf 22541666230281) (lf 22541666230281)) (lf 385059) (lf 1859779) (lf 16980598971)) (node (node (lf 1677893637) (lf 1335403) (lf 1677893637) (lf 1677893637)) (lf 132503030849705) (lf 5436465223) (lf 3277079)) (node (node (lf 10404369013426366930962) (lf 15435874371) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115288719529) (lf 23623073824) (lf 3162431)) (node (lf 303139) (lf 35738356146207) (lf 139104396091621) (lf 3359079)))) (node (node (node (node (lf 1335431) (lf 3539315) (lf 1335431) (lf 1335431)) (lf 99517145063557) (lf 105015911309471) (lf 8855513644349823500462)) (node (node (lf 95118293082253) (lf 109961632350236) (lf 95118293082253) (lf 95118293082253)) (lf 7315234853) (lf 6912794631) (lf 9445881521099733975230)) (node (node (lf 1677910023) (lf 16107503656) (lf 1677910023) (lf 1677910023)) (lf 3959873587) (lf 132505178546321) (lf 3309861)) (node (node (lf 34636696870935) (lf 126459138850916) (lf 34636696870935) (lf 34636696870935)) (lf 4094124083) (lf 61029808136231) (lf 3342663))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (lf 100617059377319) (lf 11806208975238779502624) (lf 2023635)) (node (node (lf 44533509398537) (lf 109961766567966) (lf 44533509398537) (lf 44533509398537)) (lf 3288719375) (lf 14564270217) (lf 3162371)) (node (node (lf 819742003734659206) (lf 139650057355316) (lf 819742003734659206) (lf 819742003734659206)) (lf 1387137825643986964) (lf 16644776088) (lf 3244331)) (node (node (lf 2214846493) (lf 16644923512) (lf 2214846493) (lf 2214846493)) (lf 35738221977629) (lf 16711999657) (lf 3375445))) (node (node (node (lf 11208417415) (lf 9664552976) (lf 11208417415) (lf 11208417415)) (lf 1333091880732491784) (lf 7121298999747529801888) (lf 3080313)) (node (node (lf 14161191059) (lf 12886237248) (lf 14161191059) (lf 14161191059)) (lf 16040452239) (lf 5436448837) (lf 3178761)) (node (node (lf 6789122479188201341064) (lf 125357211287616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437260579116744491030) (lf 139103053766813) (lf 3408183)) (node (lf 88521357631641) (lf 139101174472861) (lf 1925227) (lf 3440993))) (node (node (node (lf 79791760533807327459983364) (lf 126454038577176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994736881380318609442) (lf 42336097181701) (lf 139104127525053)) (node (node (lf 3557007381) (lf 16643981347) (lf 3557007381) (lf 3557007381)) (lf 106114751766697) (lf 5302181903) (lf 3408153)) (node (node (lf 981886983818403986) (lf 1966147) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614297257) (lf 6913040483) (lf 3326271)) (node (lf 1351843) (lf 69823216705567) (lf 139104127590573) (lf 3539303)))) (node (node (node (node (lf 873787397950718084) (lf 3424633) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412490009117514285188) (lf 140200551833775) (lf 17248952557)) (node (node (lf 9961593105863934074886) (lf 15771861020) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879686309) (lf 44535120453701) (lf 141304359002361)) (node (node (lf 2080563207) (lf 100067638165556) (lf 2080563207) (lf 2080563207)) (lf 12550840499) (lf 6241689621) (lf 3227943)) (node (node (lf 88521357615255) (lf 136354743648356) (lf 88521357615255) (lf 88521357615255)) (lf 8254906427) (lf 1612349146650951718) (lf 3457353))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (lf 127005875364007) (lf 1441187619047604256) (lf 1728691)) (node (node (lf 7674638247921714299016) (lf 15771877406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449468967) (lf 745551) (lf 3252619)) (node (node (lf 18143619768329) (lf 109963377180726) (lf 18143619768329) (lf 18143619768329)) (lf 846777897163571364) (lf 1558312547454246938) (lf 3522861)) (node (node (lf 2214846481) (lf 17047576702) (lf 2214846481) (lf 2214846481)) (lf 11658630518499183001628) (lf 16175112361) (lf 3539285))) (node (node (node (lf 1122313) (lf 16912613392) (lf 1122313) (lf 1122313)) (lf 11879653541) (lf 9445602264933327044768) (lf 1153058410315055288)) (node (node (lf 7748434236364146507923) (lf 13422362659) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622097) (lf 7315497029) (lf 3244301)) (node (node (lf 7969822190145161576584) (lf 16107700288) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9076653869361651925142) (lf 140202699514015) (lf 3522871)) (node (lf 106113677910169) (lf 139100905906333) (lf 1007723) (lf 3162467))) (node (node (node (lf 92919001325703) (lf 136349643374616) (lf 92919001325703) (lf 92919001325703)) (lf 1925293) (lf 6778626117) (lf 1139548160517701820)) (node (node (lf 99516071190675) (lf 17046683683) (lf 99516071190675) (lf 99516071190675)) (lf 106114751733905) (lf 16040714383) (lf 3522841)) (node (node (lf 103914386186381) (lf 2064451) (lf 103914386186381) (lf 103914386186381)) (lf 136902151184565) (lf 1876069) (lf 3440961)) (node (lf 1351717) (lf 96111964126363120197550110) (lf 69826438291503) (lf 3309933))))) (node (node (node (node (node (lf 286739) (lf 3309935) (lf 286739) (lf 286739)) (lf 55528088969221) (lf 140200686117051) (lf 132507192058063)) (node (node (lf 110511187370117) (lf 10940022812) (lf 110511187370117) (lf 110511187370117)) (lf 1053944579064430754) (lf 1026932878448541828) (lf 1720444884832075838)) (node (node (lf 99516339626117) (lf 11274838056) (lf 99516339626117) (lf 99516339626117)) (lf 8855301943827497320616) (lf 5436416017) (lf 3326235)) (node (node (lf 121508719730829) (lf 126457259802696) (lf 121508719730829) (lf 121508719730829)) (lf 136902151184553) (lf 1603340847750348836) (lf 3227973))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (lf 56628540153895) (lf 9371810785588751483038) (lf 9445818464107209818288)) (node (node (lf 783713206245908614) (lf 10603487262) (lf 783713206245908614) (lf 783713206245908614)) (lf 15906218149) (lf 1477220814650114056) (lf 141304358904001)) (node (node (lf 100615582834835) (lf 125356405981236) (lf 100615582834835) (lf 100615582834835)) (lf 1482805) (lf 2801734) (lf 3408169)) (node (node (lf 7010483411371519295630) (lf 16108011622) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 12819325083) (lf 16711999717) (lf 3260747))) (node (node (node (lf 2617434119) (lf 92368640737296) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 141300197744817) (lf 17114783975)) (node (node (lf 1543675923) (lf 11274616867) (lf 1543675923) (lf 1543675923)) (lf 11879702671) (lf 1794253) (lf 3350935)) (node (node (lf 1261025489527668744) (lf 16107618358) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1499191) (lf 761947) (lf 3309875)) (node (node (lf 2214830097) (lf 139654620758136) (lf 2214830097) (lf 2214830097)) (lf 139100906021045) (lf 16712081577) (lf 3490135))) (node (node (node (lf 22541666164741) (lf 92369177608216) (lf 22541666164741) (lf 22541666164741)) (lf 385069) (lf 1614019) (lf 13946306040904549089338)) (node (node (lf 3556941843) (lf 15436374118) (lf 3556941843) (lf 3556941843)) (lf 11215908654132681342992) (lf 15906611405) (lf 3178773)) (node (node (lf 10404224882845128286226) (lf 13423370312) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107974313) (lf 6241787937) (lf 3277117)) (node (lf 106113677861009) (lf 35738356211759) (lf 1941613) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (lf 88255274378863047984037892) (lf 106115691307167) (lf 140203773452463)) (node (node (lf 110512261243017) (lf 105563585773596) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 4899528711) (lf 140203773386943)) (node (node (lf 1677910035) (lf 126455112319016) (lf 1677910035) (lf 1677910035)) (lf 3691421747) (lf 132505178595473) (lf 3244321)) (node (node (lf 8117414157133615890572) (lf 136352864600136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9150418326558640242840) (lf 1062975421309026468) (lf 3211591))) (node (node (node (lf 9463472261) (lf 3342715) (lf 9463472261) (lf 9463472261)) (lf 88858040197222780681601030) (lf 35738356260897) (lf 203417839222834)) (node (node (lf 44531361898505) (lf 100066161770526) (lf 44531361898505) (lf 44531361898505)) (lf 1433647) (lf 14564270277) (lf 141303956250817)) (node (node (lf 100615985488019) (lf 16107601972) (lf 100615985488019) (lf 100615985488019)) (lf 33538661720085) (lf 136903761928345) (lf 3522857)) (node (node (lf 1318945) (lf 1966187) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 16175128777) (lf 3211601))) (node (node (node (lf 11208302727) (lf 109960827043856) (lf 11208302727) (lf 11208302727)) (lf 1333091880732508196) (lf 141300197728417) (lf 3080313)) (node (node (lf 10109040946669330530323) (lf 12214255651) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 16040452263) (lf 1925327) (lf 3514795)) (node (node (lf 88520954912905) (lf 12885450816) (lf 88520954912905) (lf 88520954912905)) (lf 1396149973036711958) (lf 761885) (lf 3506485)) (node (lf 4362346521) (lf 139101174472885) (lf 1080990369708572840) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 13087473688) (lf 40133852274697) (lf 40133852274697)) (lf 483375) (lf 1613893) (lf 17114816731)) (node (node (lf 3556974613) (lf 1925283) (lf 3556974613) (lf 3556974613)) (lf 106114751783057) (lf 7449747535) (lf 3293463)) (node (node (lf 87421711769747) (lf 15436636262) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719513) (lf 23622975520) (lf 3211583)) (node (lf 319523) (lf 69823350956079) (lf 139104396091597) (lf 3408231)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (lf 125906229469349) (lf 140200551866551) (lf 16175194349)) (node (node (lf 112710479126669) (lf 125354795368476) (lf 112710479126669) (lf 112710479126669)) (lf 4094009357) (lf 98531217785703672605851654) (lf 9445881521099197104318)) (node (node (lf 3691192343) (lf 136350717116456) (lf 3691192343) (lf 3691192343)) (lf 3691405331) (lf 1080978823360118984) (lf 3326245)) (node (node (lf 10551816850933027127318) (lf 15301697636) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 8254890043) (lf 1612349146651181126) (lf 3375433))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (lf 96218610196615) (lf 1441187619047702576) (lf 2023603)) (node (node (lf 82209907429028706310520840) (lf 125354929586206) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 7449485359) (lf 7969930299079227113608) (lf 3187075)) (node (node (lf 1253401) (lf 105565330604086) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 1794139) (lf 3260715)) (node (node (lf 35736342749209) (lf 2064491) (lf 35736342749209) (lf 35736342749209)) (lf 33538661785629) (lf 15503794345) (lf 3391829))) (node (node (node (lf 13355901063) (lf 15771762704) (lf 13355901063) (lf 13355901063)) (lf 11342766245) (lf 9445602264933595545776) (lf 3080313)) (node (node (lf 10403111059) (lf 548899) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 6241787981) (lf 3211529)) (node (node (lf 7969714099905612644488) (lf 126456722931776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642742935) (lf 139103053652125) (lf 3424567)) (node (lf 88521357631633) (lf 103915996946589) (lf 893035) (lf 3490145))) (node (node (node (lf 79791760605869319544422404) (lf 10201423896) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1433773) (lf 6778593349) (lf 1153060609606910172)) (node (node (lf 3556941829) (lf 16644333688) (lf 3556941829) (lf 3556941829)) (lf 132503030833321) (lf 7449731087) (lf 3424537)) (node (node (lf 1286173) (lf 1966275) (lf 1286173) (lf 1286173)) (lf 136901614297241) (lf 106993846205060452603936802) (lf 3350935)) (node (lf 1368227) (lf 69823216672815) (lf 8855504637150434525356) (lf 3178861)))) (node (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 140200551833759) (lf 16175177937)) (node (node (lf 87420906365063) (lf 16107405340) (lf 87420906365063) (lf 87420906365063)) (lf 12685025453) (lf 40136939708425) (lf 141304359002353)) (node (node (lf 3691241495) (lf 105565196386356) (lf 3691241495) (lf 3691241495)) (lf 12148170899) (lf 22817767492) (lf 3260711)) (node (node (lf 122606352326807) (lf 16913301604) (lf 122606352326807) (lf 122606352326807)) (lf 8254873627) (lf 16040911015) (lf 3490121))) (node (node (node (lf 1105927) (lf 83572547584016) (lf 1105927) (lf 1105927)) (lf 127005875298439) (lf 1441187618913386528) (lf 1126035161941164210)) (node (node (lf 7674638256168252850316) (lf 16107421726) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449600047) (lf 876623) (lf 3260675)) (node (node (lf 10330320810210796666888) (lf 125356540198966) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 846777897163571348) (lf 14967087323) (lf 3178801)) (node (node (lf 4362346527) (lf 16644964472) (lf 4362346527) (lf 4362346527)) (lf 106115557187765) (lf 16711983305) (lf 3359063))) (node (node (node (lf 22541129293831) (lf 85772107743256) (lf 22541129293831) (lf 22541129293831)) (lf 11342749833) (lf 9445602263833815416992) (lf 2056315)) (node (node (lf 1220629) (lf 13423108168) (lf 1220629) (lf 1220629)) (lf 35737416605737) (lf 7315628109) (lf 3293455)) (node (node (lf 7969822190145161560200) (lf 136352327729216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076626847213796245654) (lf 139652943790286) (lf 3359035)) (node (lf 106113677910161) (lf 9298023808194401632412) (lf 1941739) (lf 3309923))) (node (node (node (lf 110511187370119) (lf 16912678936) (lf 110511187370119) (lf 110511187370119)) (lf 1433763) (lf 6778560517) (lf 1153060608667254972)) (node (node (lf 99516339626131) (lf 17046986878) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607913) (lf 8781650092566125265038) (lf 3162395)) (node (node (lf 121508719730843) (lf 2064579) (lf 121508719730843) (lf 121508719730843)) (lf 101716973658265) (lf 55531981545509) (lf 3506497)) (node (lf 29140078370853) (lf 96114251527134608856825886) (lf 69826438094895) (lf 3342701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x149a333c5dd0ccd 0x124c29349cb891a 0xd6431b8360939b 0xd8640f87d486b3) (w 0xd124e7c31b06b9 0x6224e8c107042a 0xa1a4e9c2a3054a 0x1f92203c4070822)) (q (w 0x3bc19947e59062 0xdec19f49d5861e 0x20d43df49d7879a 0xd423cbc79713b3) (w 0x1fc43ad859b0c5a 0x1f143e386cd0d9e 0x1b3624682270a52 0xd324edc8350ea5))) (q (q (w 0x83c13a83f70442 0x1adc35e87110e6a 0x277600486b50d76 0x277e29589d90de5) (w 0x1d6c344862b069d 0x1f1c36586cf1072 0xc3c1a746cb8f86 0x19a433b49e1823e)) (q (w 0x279641a883293c7 0x47c4f3c6cb0a55 0xc8c190817493d3 0x1c7e402871e93d7) (w 0x27b64af838b1209 0x27be1bf837b1209 0x1016202840f050d 0x1a32207c1dd02b9)))) (q (q (q (w 0x1a8433d49f18cbe 0x20d43da49f38cd2 0x27224fbc7bf13eb 0x197431886410cf2) (w 0x27ee4fb852693f3 0x27b24fec8310ef5 0x17144e149ff8712 0x197432089931403)) (q (w 0x1a9434e89609407 0x27243558962940b 0xe1448b4a05940a 0x69a4f6c9ed13fe) (w 0x19a433d49ff8826 0x28261e789f2940f 0x20cc505c8350fa1 0x283e4fb8524941b))) (q (q (w 0x2036369880d0c5d 0x28461bf8383122d 0x27144e386a112bd 0x202c3e24a05940a) (w 0x107c1ac4a138fe2 0x192420f835c942b 0x286641887b6942f 0x16fc43e4a1b8fa6)) (q (w 0x255250ec87110e6 0x287e48289530b86 0x24da510c5c310e5 0x240a511c90506e6) (w 0x288e511836f070a 0x21ac433836d10d9 0x282c3df4a259446 0x149a513c56b1417))))) (q (q (q (q (w 0x1f643eb4a0b9416 0x27f64fe874a8faf 0x28a64b18a17126d 0x219c436838710f9) (w 0x7744ff49ed93da 0x28ae50d856a93ff 0x27bc433837910d9 0x24041c58930945b)) (q (w 0x19a433c4a119422 0x28c61f58688945f 0x1c02519c8350ef1 0x78c44147019052) (w 0x28de3748122946b 0xa1a51cc1d5034d 0x18dc19f4a3b8426 0x28fe0818154947b))) (q (q (w 0x290608181d502a9 0x24c2521c2f5050d 0x2222522c9250a5e 0x117a523c88f070a) (w 0x7540d44a4985fe 0x29363a9834c9497 0x1612527c30f0669 0x17b433f4a518c52)) (q (w 0x1b0e36186ee94a7 0x2402377c63b0cf1 0x27be4f7891f070a 0x130439c87cf0f51) (w 0x191432e4a5584ea 0x296618f833e94af 0x115a52dc4f50a4d 0x84c1a24a5d85fe)))) (q (q (q (w 0x29861e7867a94bf 0x298e0ee841308b9 0x1cea532c3af0cf5 0x206a39dc2750d8e) (w 0x194c533c74b1062 0xd72535ca4f14d3 0x8e41ac4a6d8c92 0x115a538c40b14df)) (q (w 0x29ce1e78213080e 0x161253ac32306b9 0xf6c33d4a778c5a 0x29ee336828694f3) (w 0x22aa375c8170dd5 0xdcc48e4a7d83aa 0xda44814a7f9202 0x1bc253fca7f06fe))) (q (q (w 0xa7414346f18d8e 0x2a0e418874a9503 0x25ee47b897b0039 0x2a1648883731285) (w 0x2a1e1b9838b1291 0x2a262ab85ef0cfd 0x2a2e3dd87d90e9d 0x2a3e2928a8d866a)) (q (w 0x202c3dc4a91861e 0x16142928a938fce 0x2a5e1ed833e952b 0xa1a54cc23506b1) (w 0x28cc4194417882e 0x2a6e3ec87ba9467 0x207254ec5e70cfd 0x2076328877d103e)))))) (q (q (q (q (q (w 0x286440d4a9f887a 0x2a8e32985251543 0x1f8c552c8350fd9 0x2aa63308688954f) (w 0x2aae31a863d06bd 0xd7a556c5c911e5 0x1ce413a4aaf8c92 0x2ac6320865c8e73)) (q (w 0x2ace36987bf0a55 0x2ade2b78ab58fa2 0x22ce45488b30039 0x7254bc31b152d) (w 0x260c4a6812d024e 0x78c1ea845e9573 0x21a41b5886a9577 0xddc1c1891c957b))) (q (q (w 0xfac1a64abd957a 0x1d2c4188726957f 0x56a560c24f0e97 0x4040af4ac381be) (w 0x1ca440f877c958b 0x1b3c3e38526958f 0xd34565c75b1593 0x207c3e14acd87d6)) (q (w 0x149c568c839159f 0x2b36566862b1462 0x2b4e0df83f10879 0x1e6e3ea881f0f35) (w 0x2b562b787d58952 0x1d5a56bc6690d21 0x1a241a68839103e 0x2b6640b86ba8eaf)))) (q (q (q (w 0xa1a56dc0090e6a 0x1efc2934add87b2 0xf1c56e4adf8da6 0x1e92570c33f15bb) (w 0x2b66260800915b2 0xcc251dca3b0681 0x205c3d24ae3861e 0x2b9e18d834095cb)) (q (w 0x2ba63db88310f31 0xa1a575c30f0699 0x16121e4c3c907ba 0xe9c2124aed840a) (w 0x1b120d4c1ad0352 0x1edc28f43a78d8e 0xa8c14346c58d92 0x273c1a0833f082a))) (q (q (w 0x1f5c2b446c78636 0x2bc63ec87c695df 0x3fc52c4af38eb6 0x2bd607f8a9694b3) (w 0xf8457bc65f0d11 0x2bee102824e95f3 0x2a5a57ec321050d 0xfac5754aff820e)) (q (w 0x153c07a85229603 0x2c1620184589607 0x1f1c367875b15d5 0x282c2b646cf8a4e) (w 0x255423b8952960f 0x2c2e50d856c9613 0x27f619989fd0871 0xd42586c671050d))))) (q (q (q (q (w 0x1e7a587c52915e6 0x1b4437e479f8fb2 0x11741e884048dfb 0x147a588c1d908be) (w 0x3ac4454b1388ee 0x2c5e0ec8458962b 0x1aee35e86bb0011 0x148a35ec6d31499)) (q (w 0x1edc29146d393f6 0xb2c161845a93f7 0x2c660b881aa949b 0x249a58dc06d0289) (w 0x202258ec92508ee 0x11dc49e4b1f8e76 0x2bf41ae4b21927e 0xcf2591c1f7047a))) (q (q (w 0xd843944b258636 0x1ca61d4863e86c3 0x1cba593c31b1259 0x1b443ae472f8da2) (w 0x2ca60778a4e8ebb 0x2612368c6d10ea1 0x9d23a8c47f08f2 0x8645924adb95b6)) (q (w 0x2cb61b58ae69657 0xd3239ac73504e9 0x1e942604b2f8c5a 0xefe1df82868f4b) (w 0xf161eb83c5050d 0x28ea598c95b111e 0xe962f2863b074a 0x28ee4cf869d1341)))) (q (q (q (w 0x1a8e34e86a31381 0x1a8c4e486a91385 0x156c0b985428d47 0x1f9439345438cde) (w 0x2cce01c833e8cdf 0xcd259ac2a3067d 0x202c3ce4b3781de 0x2c560778b148f3b)) (q (w 0x149206dc0db0649 0x18ac518432595d2 0x2ce6186834295d3 0x30a59dc36b1649) (w 0xdac4e745178a2e 0x2cfe3158688967b 0x147a5a0ca190de9 0x1ad40044b438a9a))) (q (q (w 0x1b244fd46b58d6e 0x1b262a786d28d6f 0x27ee451854f0a45 0x1be4395c80b0e55) (w 0x2d1624485268df3 0x1a4a5a3c54f0ad9 0x1b4459b4b49881a 0x2c362f28b0c9697)) (q (w 0x2d362918b410281 0x2d3e0f681f1166d 0x73c5a8cb0b0a45 0x207c37b4b5381de) (w 0xfa41a946f78efa 0x2d5633486928efb 0x22325abc3e106a5 0x7645264b598a9e))))))) (q (q (q (q (q (q (w 0xf9458f4a4d87aa 0x1a1434482bf0c02 0x90418d8ae0963f 0x8141284ae183ee) (w 0x1bfe41386fe96b7 0x15ba06ec16f01b9 0x3d43644b5d835e 0x2d7e2a788a28d93)) (q (w 0x2d863ec87e90b0d 0x149a5b1c7c10a4d 0x20405d4b658f8a 0x2d9e0d78b068177) (w 0x1d4c5b4c8350e49 0x27a61fc89e88ea7 0x148a5b5c1730319 0x24c05d4b6d81be))) (q (q (w 0x2dbe16680aa8177 0x14bc1c5808f02bd 0xd54579852c96e3 0xefe1e583be95e7) (w 0x93a151c2a307bd 0x20d43f14b738e5e 0x2dc60ea8b7096eb 0xd725bbc3f10d11)) (q (w 0x160a5bcc3770256 0x2bca5bdc3350c5a 0x94a5bec3f9023e 0x18a43464b7f80e6) (w 0x540994b818b2e 0x3ac4464b838032 0x19e42c5833c970b 0x19743188637170f)))) (q (q (q (w 0x18ec14e833c9713 0x29525c5c2a10cf2 0x109a0b1c16302ca 0xa1a5c6c27704f6) (w 0x4ca5c7c4030812 0xa1a5c8c00d0016 0x2ccc59d4b938c1e 0x11dc2924b338636)) (q (w 0x14ac4fb8522972b 0xf3c4dc83be972f 0xf041e88286877f 0x2e6658485248783) (w 0x2582514ca291161 0x284c2964b9b95ba 0x42c0888a28973b 0xc7410e833c9453))) (q (q (w 0x20c43f74b9f84f6 0x15c02c835e9743 0x34401c897a80b3 0x2e8e18d833f164a) (w 0x2e962fd85fd14a9 0x9125d3c797094d 0x18f4555835d0596 0x148c4fb852c8c7b)) (q (w 0x1fcc2cd4ba9891a 0x1f1e3e3862d0fb2 0x117422f84090781 0xa1c1e08b049757) (w 0x2c165d582fb05e2 0x1f1e29687c715e5 0x2bce4c585c51361 0x19e25d6ca930b01))))) (q (q (q (q (w 0x27d44194baf8bce 0x117c17d84049067 0x202c3f849f588b2 0x1ede5d087b68fe3) (w 0x2e8624d8b1d0a49 0x9123f6cb690fd9 0xd740fb82c3025a 0x21c5624b6986b6)) (q (w 0x1eee5b087ba9763 0x5623f3c80b0fcd 0xa8a405c15d0062 0xa8e1a0833f0746) (w 0x10125b0c1030689 0x2ece22c845f05f2 0x19ec5dac63b067d 0x147c292854501be))) (q (q (w 0x18ec5d78586976f 0x2ebe1a2833f03fa 0x100c20482fb050d 0x20625dcc45908be) (w 0x193c2948bbb93b2 0x193c5dd852a977b 0x2efe20182869777 0x12da5e0c1710759)) (q (w 0x2b442954bc388de 0x1924206835a95a3 0x2a865508522978b 0x17b433c4bc78c9e) (w 0x2f2e33c89b89793 0x1efa5e6c48d1319 0x14b42c28b7596ea 0x2f3e2ba848d08ee)))) (q (q (q (w 0xc74540c2c51501 0x2f4622f833f068a 0x12aa1d3c3a70011 0x42c5dd4bd380e2) (w 0x251c08f88be97ab 0x2f6604f80c097af 0x105a5edc3a3084d 0x5e40cb4417883a)) (q (w 0x1ed438585250a3e 0x1efc3e18835103e 0xd6a385c4770a56 0x107434987bf859e) (w 0xd7a3e1c6490cd2 0xb2e18d89cf0596 0xa1a519ca330d15 0x18c43368bdd8596))) (q (q (w 0x2f862ba859897bf 0x2f6a5f1c64b139d 0xd025edc9cf0596 0x206c3274b35966a) (w 0x34005813497cb 0xc9619284a6826b 0x21625e1cbc3131d 0x1e0c3c04be785ca)) (q (w 0x2fa616183588f03 0x166a5f5c417139d 0x2fbe2468bed8aea 0x2f6a568cad116ed) (w 0xc6c19f82cb0d8e 0x2fae3248bea97b7 0x2fc62068649139d 0x2b725f9c48d094d)))))) (q (q (q (q (q (w 0x1a4a5fac31b0f86 0x14c05c4bf7961a 0x35431f40b9809e 0x2e6e4ad8b9a97f3) (w 0xa1a5fdc05506b5 0x2d525fec3d30786 0x11725ffcbfd0592 0x12a25f4c40917d2)) (q (w 0x102c1ac4c018f2e 0x1c363c1870c9807 0x147a602c12b02b1 0xfc454f47bb8f76) (w 0x1a543058b0c980f 0x2b943c34c098d32 0x285a3c3c4810982 0x252a572c31b0256))) (q (q (w 0x163a605c8c3023e 0x1a52606c6770c72 0x303e58682870832 0x2f4431d85df0cf1) (w 0x2f461e78459067e 0x1a5e34b86310d31 0x1a6645c811f1281 0x30464c88477133d)) (q (w 0x304e01b82a50439 0x304a5b7c05316dd 0x7dc1214c1383ea 0x11a623484988487) (w 0x184a24cc5e10c29 0x11b42bd46138bc2 0x146e235851a8af7 0x1212243c467090d)))) (q (q (q (w 0x7dc120446788ce 0x9160fb82448483 0x872242c5df0bed 0x7d410d421d83ea) (w 0x17de3228b3c8437 0x2fc206dc3ab01b5 0xda457243ab86ca 0x2a060fa8a808c2b)) (q (w 0x17a24ebc10313ad 0x175c2f545e98bae 0x8be0f7822e8bd7 0x8c2119c1ef0465) (w 0x7c418c423183de 0x120623084808633 0x180a24bc463092d 0x176430046038bb2))) (q (q (w 0x15de2ed85768c03 0x842107c1ed041d 0x4c4538421183da 0x2ae647f8ab894e3) (w 0x2cca572c8d51661 0x19145bc4b3186d6 0x2ee0f080ba9667 0x2e2a3bec11f0ef9)) (q (w 0x192c5914b3d87b2 0x28a608b8a289647 0x2eca5bcc283173d 0x18d431e4b8b83be) (w 0x2e7e2268bfe8c7b 0x29ca5d2c5d91749 0xb2c3634a7383ea 0x27760f689dc8d8f))))) (q (q (q (q (w 0x22360c6c10011 0x1afc00446b98d72 0x33e37280ce8013 0x9d235fc73104e9) (w 0x1cdc13a46e58e66 0xa6e39e829a84eb 0xc62398c7450631 0x1d7c1d043198e8e)) (q (w 0x1cce3d084c08743 0x130239bc7a30981 0x1ea4260473d8f4e 0x13063d584c08e8b) (w 0x14f23a3c7cb0a79 0x1f842bb453d8f9a 0x1e863ef85768ebf 0x18ba2bbc7dd0aed))) (q (q (w 0x204431747a3901e 0x1ea640a862e8f4f 0x199a317c8130c5d 0x20bc33347ab9056) (w 0x199e41686668f97 0xe82384c8350e11 0x20d43a343a1906a 0x14f6418853c8e8f)) (q (w 0x1e9a3d1c8310f45 0x1f6437d47a7903e 0x33e3ec80ce8df7 0xa6a371c7830dc5) (w 0x209c3b6429b8f06 0x1c6641387188edb 0x1cca35fc8270d7d 0x209c2bb4733904e)))) (q (q (q (w 0x1d8e41487628aef 0x1ae23c1c8290ff1 0x20a437246b99052 0x1cde41487368dcb) (w 0x1c72389c8170e25 0x205c3c8471d902e 0x1e2640287888f23 0x9d2004c8050011)) (q (w 0x201439e4275900a 0x1b663e786d88e7b 0x1e2a36fc7cf0dbd 0x1f3c3c9478b8f9e) (w 0x1ec63e787b08f27 0x1d12360c7cf0d81 0x1ddc3ba47458f9e 0x1b863bb86e08eeb))) (q (q (w 0x1c1a38bc7770e2d 0x1ddc39147078eee 0x1b6e3bb86da8e47 0x723b5c7770ed5) (w 0x132c00e477792e6 0x11ae235801c8997 0x723e6c8d90039 0x131400e446d88da)) (q (w 0x1f3e484801c898b 0x723ecc96b0039 0x254400e47dd92ce 0x1f864bf801c8fbf) (w 0x723fcc9830039 0x24ec00e480592ee 0x20464b7801c901f 0x72409c86f0039)))))))) (q (q (q (q (q (q (q (w 0x213400e48159246 0x76449801c902f 0x134a00dc01b09a5 0x44269481f91b6) (w 0x5e00b84d28023 0x1dda269c8ef103d 0x7ec2bd477791de 0x36e0fc80da8af7)) (q (w 0x11b23e6c1eb0f99 0xdb453841fb83f6 0x1d7e0f9875e88db 0x15da3d0c1f30f41) (w 0x23243e7457783e6 0x1f6647187d88f9f 0x1f7a3eec8df0fb9 0x23ec3f047df91aa))) (q (q (w 0x1fe647f87f88fc3 0x203a402c8f31009 0x239c408480f91a2 0x204e43288129023) (w 0x205a40ac8cd1029 0x221c00e4817908a 0x207e5918358803b 0x29ca413c441173d)) (q (w 0x8145bd482986f2 0x4b409387de9057 0x207640e843e905b 0xcc2417c2050b0d) (w 0x2b6a418c20514ee 0x80c41ac3130622 0x872422c3390666 0x21361a08b350066)))) (q (q (q (w 0x20c654187e51061 0x4400b801b12f5 0x49c4bd486f936a 0x47c1a74893825a) (w 0xaac33d48d987d2 0xfe44f048db890a 0x2cd41ef833e9213 0xcca338c63b0ce2)) (q (w 0xc3c491c65114ce 0x254620b8a6c9277 0x29524b3c3b51039 0x16142eb828f09ba) (w 0x1234494496b8b06 0xb4c211496f924a 0x108e3348ad70d2a 0x25ce4d084771325))) (q (q (w 0x25de18d82150681 0x25fe555823908d5 0x117246dc8db0ced 0x10465fe88270822) (w 0x116417782f9177d 0x102422e482788be 0x104620884589307 0xcf2538c2ad0185)) (q (w 0x2de418e8a738072 0x2cf4162828714ef 0x2aae5e8845f08b2 0x2c8e1a28c13031d) (w 0x2de60a38b410a41 0x2dee27382a70909 0x18dc33c867b067a 0x28642924b9f8c62))))) (q (q (q (q (w 0x19ec1508a7a9767 0x8a456d4a7b8cfe 0x19a434a4bbf8446 0x2aae1e78aaa97e3) (w 0xcfc01c82a70439 0x19fc33d863b067a 0xc7453b833e97ff 0xbe4177828694ef)) (q (w 0x305e08686ba982b 0x2f82065c0cb02d1 0xc745e04169844e 0x116c60a866d1783) (w 0x7bc0f6824e9833 0x30762a384c09837 0x212c4a288d11829 0x2aa4506856c983f))) (q (q (w 0xc5c1a74a0d8a8e 0x147a086c10d1843 0x151c2b64c238a8e 0x309e2a28a9c984b) (w 0x22ba614c57f0f45 0x2312615c94d0826 0x30ae615840b081a 0x1212616c3651649)) (q (w 0x1d9a617c67909ce 0x166a618c3bb04ea 0xfe43454c33844e 0x30de273867a986b) (w 0x1f7a61cc2010b05 0x30ee00880170036 0x30f603984770955 0x1fe261fc22506a1)))) (q (q (q (w 0x31064de8011002e 0x20e04980830185 0x2f62049c6a117e1 0x104c22d407b80f6) (w 0x1dd433183fc97b3 0x31161b284549887 0xd7202dc0b900b5 0x102c62240b986ca)) (q (w 0xfd61fa8688988b 0x7b40f9858311c1 0x44e0898c16988f 0x1dca60bc0730289) (w 0xffe1c983ff04ea 0x25ea3b9c3150f45 0x1a1a03dc08300f6 0x147a343c2b3056e))) (q (q (w 0xadc3454c4988c2 0x1a845174c4b8566 0xd0c18d8390989b 0x1e0c3a04c4f868a) (w 0xa3c26c82e70bd6 0x1ccc3fb85ea98a3 0x175c14784d918a7 0x314e2eb8c5289b3)) (q (w 0x1a9c5ec4c55851e 0xb9c35f873e97b3 0x315e01585868e7f 0x316628487330f59) (w 0x17aa62dc3f30699 0xc5462d4c5d851e 0xc6c1b2833e98b7 0x318620f8bf098bf)))))) (q (q (q (q (q (w 0x160a59cc1fd1671 0x18b42cd4c638bb6 0x7bc0f6825098cb 0x31a60ef8bd898cf) (w 0x313a635c1d917b1 0x1242cd4c6d83fa 0xadc1588be098df 0x19c076814698e3)) (q (w 0x31d63f3882098e7 0x31de2ba86550b06 0x31e61e783cd1145 0x31ba63dc3cf18bd) (w 0x1bf44124c6f808e 0x81c015858498fb 0x32062ba858098ff 0x315a641c07304a1))) (q (q (w 0xf3c5924c57840e 0xeac4e44c8586ca 0x12ec2844c87990a 0x1ab44a344bb897a) (w 0x161a644c94b126e 0x1aea645c4db09be 0x19ea646c7a501c2 0x3152647c3430c76)) (q (w 0x1cec3ff4c9189be 0x1a12649c5d718ba 0x1a2264ac5dd0bb2 0x32661f28c978cc6) (w 0x26dc4ac8a091375 0x1a7c350895c9937 0x258c35689c2993b 0x1a9c4e44c9f993a)))) (q (q (q (w 0x327e64f89c112c2 0x31ba26fc4df0b01 0x179c33b4ca18aea 0x329603984a89947) (w 0x329e2b784ef0d09 0x2e2631c5d718c5 0x17c410e40b98636 0x32ae01482509953)) (q (w 0x4400d80170fb1 0x51c37c8254995b 0xf3c47d83be995f 0x32ce1f086889963) (w 0x161a61dc95b1875 0xfb421e4cb583fa 0x32e631b8342996f 0x32ee2eb85db0b01))) (q (q (w 0x28ba65ec7f11041 0x33061ec8cbf8be2 0x281a661ca77050d 0x87c1b14cc58d3e) (w 0xb6416f8738998f 0x332e1f7843c9993 0x115a666c69f1981 0x115a667c3650812)) (q (w 0x12aa668c3650816 0x33562b78cd38f36 0x94a03dc1d700f5 0x15c2563c43d158e) (w 0x326452a47d58faa 0x330e56e8cc299af 0x10f237bc6f7028d 0x15544374a339466))))) (q (q (q (q (w 0x19b433e4cd98aae 0x2794574834e99b7 0x101c6044ae993b6 0x1fb41294c098d4e) (w 0xbc42038bf699bb 0x9425fbc6a705f6 0x15d411385850cde 0x5a4279859a99bf)) (q (w 0x160a670c2270aea 0x14444374ce3851e 0x19b433c450b8a16 0x15242a88c5899cb) (w 0xf6c10e8b248a93 0x2cc410e455195fe 0x10f2673c36b164a 0x17c433c46f78dee))) (q (q (w 0x1fd2674c28715ba 0x3ac5a847f58eba 0x1af43924ceb8a9e 0x319c33785848d7b) (w 0x3102676c1ed03e6 0x2a22620c9bd0036 0x166a677c6a907b6 0x33762ba822719ba)) (q (w 0x2a5a678c69d145d 0xbc41434cf381be 0x141c66a4cf585f6 0x179434889bc99ef) (w 0x7e40fa833c99f3 0x33e62f08cf899f7 0x422660ccc1080d 0x33d422b4cfd8302)))) (q (q (q (w 0x18ec5bd867899ff 0x340e3e9856a9a03 0x33ea669ccd30ad1 0x2012682c887079a) (w 0x341e4d8801b002e 0x15ea574c3eb15d1 0x89c563457b8bc6 0x2c941ed8108958f)) (q (w 0x29cc19f4d09965a 0x342e153867c94e7 0x33c2686c2d30931 0x29e44464c37986e) (w 0x2fa687c5450a9e 0x1a4a688c2f30142 0x339a689c60b0842 0x2cea68ac36b17ea))) (q (q (w 0x2fd468a8679054e 0x34561b5869d0cd2 0x33fa519c3f11465 0x17142994cff94ee) (w 0x29cc654833c9a2f 0x32a631886370cf2 0x147a16ec2dd196d 0xd3265bc7e91536)) (q (w 0x165a115c3e70456 0x15bc68cc4ef09da 0x347640086029a37 0x2fe060802f017d) (w 0x226268fc23506b5 0x28645f24d218aea 0x348e06c851a97cb 0x14aa692c7d71045))))))) (q (q (q (q (q (q (w 0xf3c19f4d27823e 0x2437681229a53 0x734283856e9a57 0x34be0e48b469a5b) (w 0xcfa698c10b06b1 0x4140af4d338206 0x19245aa4d35810e 0x34e628d863e9a6f)) (q (w 0x34ee33e8545178d 0x104269ec5ed0ced 0x260a208c40d0c92 0x2ee41e18bfd19ea) (w 0x350602782449a7f 0x22226a1c1031111 0x1a945584d45879a 0xd7c027815a9563))) (q (q (w 0x2ad655a856c9a8f 0x31326a4c48d160d 0x182c5fe84570c32 0x3494327461996aa) (w 0x104635084109a4b 0x34fa6a5c6a116a9 0x153c5cb4d3f8d5a 0x19726a7c10b1a9b)) (q (w 0x2acc3da4d518d56 0x35564ec89ca9aa7 0x2d426abc6a90cb9 0x1f3a6acc54f0392) (w 0x42c2954d5b863e 0x76c094815c9abb 0x37c35b4d5f80f2 0x2e7e6548b9e8d6f)))) (q (q (q (w 0x872654c5451569 0x57a01ec03d0b1a 0x12022c6c159009a 0x24626b0c6b50f0a) (w 0xf4422a4d6398f6 0x28428080c087a3 0x359e2a28b509acb 0x15ba3ddc4770f75)) (q (w 0x27dc5894d69837e 0x1f9c2c249f79396 0x2040aa4d6b8f72 0xb4c3df4d6d8202) (w 0x1efe07f87ce85a7 0xc6c3228bfb0bed 0x1714299865c97f7 0x35c65528bee9adf))) (q (q (w 0x167e167859f0931 0x189a6b9ccc10c31 0x35de2f38d758a02 0x14aa6bcc0550489) (w 0xa546294d7b822e 0x43c08a83a6852b 0x115a6bec4c10a56 0x284c2cb4d7f8542)) (q (w 0x284c2cd4d818a52 0x361623b8a949b07 0x282448c4d878aea 0x19b41538bdc9b13) (w 0x2c9433d867f0c62 0x2c942018a8097bb 0x36365d685249b17 0x1482595c3d71655))))) (q (q (q (q (w 0x15d42c14d8f88ee 0x1efe08387be9b23 0x68e0cf81a30315 0x364e0f781f10699) (w 0x29226cac1170a59 0x276c40c4a4986f2 0x2b126ccc6531b2f 0xfac3654ac5810a)) (q (w 0x153c0e48b068d97 0x36763558a609b37 0x2c0c6cfca8b0665 0x368e30586969b43) (w 0x369634b82d50359 0x369e08f81b51569 0x20626d4c8190ca5 0x118c3298dab95be))) (q (q (w 0xdfc10b83449b5b 0x191c30286909b5f 0x36ce07a83329b63 0x1a8433483d50cf5) (w 0x36de17f8aba9b6b 0x30ce23284631865 0x36e610b83790689 0x17d433483d30cf1)) (q (w 0x63c01781569b77 0x1e8c5b1402f8202 0x36f63348d1296c7 0xcfa6dfc6d10fd5) (w 0x1d241994dc18706 0xdf419f4dc3901a 0x76c04481549b8b 0x36fe6df83309b8f)))) (q (q (q (w 0x37261c481e302b1 0x25f26e5cadf0fc5 0x343434a4dcd8d52 0x2afa686c6410d22) (w 0x89c5664dcf8eba 0x1fcc57889ca959b 0x374e08b81449ba3 0x1e8a6eacdad12f1)) (q (w 0x85c1a04dd7861e 0x376e3348d3c9bb3 0x33926eec66d19e9 0x367c2924ce58bda) (w 0x16b4619896c9b3f 0xc3c1f5834e9867 0x37861d789d49bbf 0x25d26f1c08f1099))) (q (q (w 0x37446194de58b8a 0x171c2d6890712da 0x37944b289751272 0x25b65a081429273) (w 0x2d0633483db1791 0x3752619c69f1b79 0x87c12949399272 0x4b403f815c9b7b)) (q (w 0x351e0968d469bab 0x2ef26f2c5b912e9 0x74440e4bbd8216 0x37a61b78d3e9bcf) (w 0x19a42f6869f0ced 0x36b46f289789bd7 0x37b634e865c9bcb 0x37be2c085451945)))))) (q (q (q (q (q (w 0x197c6f8c32d0f45 0x7f459686771242 0x151406f897d0bce 0x312429285810b0a) (w 0x373449c846508c2 0x1ed43f185270f82 0x25e42318adf08c6 0x37944b489751b5a)) (q (w 0x31d663a86529b5b 0xd7a65eccbd0c9d 0x3f41a04dcd8476 0x23c0ae4de5842e) (w 0x378e6f1815a9be7 0x8ca6fac39d086d 0xa9410d4df78e3a 0x192420f8362854b))) (q (q (w 0x37ee1b3833e9bf3 0x2b9e1b3821715cd 0x27b26fec3cd1121 0x2f026ffc937022e) (w 0x31c56d4bc18832 0xd34115835107c6 0x290e1748a429c03 0x121a701c64b06b5)) (q (w 0x6d458544878076 0x129a702c54f1606 0x381e5f7848d0496 0x8ba704c3db111d) (w 0x382e2cb859b057a 0x336a706c13d0add 0xe9a66dc2870792 0x204a707c0e701ee)))) (q (q (q (w 0x21e400880170036 0x34de20b8d369c23 0x117a1d1c3a3050d 0x341a709c3450302) (w 0x2a2683c9b10022 0xdbc1ac80510256 0xc4132405196de 0x20d419940318072)) (q (w 0x141c0de856e8153 0x5640458530906b 0xb46954b6f82aa 0xccc19c830f0626) (w 0xf5433c4d2b8a3a 0x30fc1074e158c72 0x1cd436087130242 0x13f424c47138e72))) (q (q (w 0x12c29642d585aa 0x20643ae89d906a2 0x125a27ec121104a 0xc7c3e64c3f89da) (w 0x57c69a884d00fe 0x14aa69ac52f0706 0x38663ad8e1795e2 0x17144784e1b86a2)) (q (w 0x387e2dc88f09c3b 0x229c06f81db02a9 0xd4446c85250216 0x1fa4421875d1536) (w 0x161402e80710fd6 0x387c470847719da 0x7cc0f681f103de 0x278408f8e1899db))))) (q (q (q (q (w 0x151c3a286669c43 0x7c470b862e9c47 0x7ac5ed4e1783e6 0x662712c64511d6) (w 0x301c1f8816d0162 0x78433387051086 0x135c44287450e7a 0x15b45a38c2509da)) (q (w 0x27643eb85271ad2 0x2064411870d0f46 0x7c432988251036 0x235c13881f3000e) (w 0x31f432a4c0791d2 0x2e745f74c7d8282 0x33cc4424e27891a 0x1bf40e78d2f0282))) (q (q (w 0x14ac4ec87d10f92 0x38a62a28b9699e7 0x234c63d8d9d01be 0x385c32f88f919e6) (w 0x20e43444cf386d6 0xa9c33e865f0f4e 0x2bfc57a83db1a12 0x33ac2a2888511f2)) (q (w 0x37c46981cf16a2 0x1054363840b050e 0x17dc16588a707c2 0x7c4679810b0222) (w 0x19140f988eb03d6 0x3892363c13706d6 0x51c0a280df0216 0x3443e647a786d6)))) (q (q (q (w 0x8d456e8b31067e 0x7ac2fb8bfb06b6 0xdac322831b11d6 0x85c2f38c4699d7) (w 0x7ac56e833d0cfa 0x2c421d4cf391d6 0x5ee04e816d02f6 0x106c453819b032e)) (q (w 0x1c14370870d19e6 0x14ac39e84c10f92 0x1a2c554865f09de 0x9b400380050d12) (w 0xc6c47488d704e2 0x1de467583e106d6 0x15142b784d70fc6 0x33ce55987d10ada))) (q (q (w 0x130438286e102f5 0x135c278853b0e7a 0x1c002856f0ada 0x23a446b827104da) (w 0x1c343eb819b032e 0x6fc41e883b0f02 0x237471388e4800f 0x17042e585b511c2)) (q (w 0x33ca0bdc10b03de 0x34d446e4007800e 0x2f442181e90a0e 0x1404596884d006e) (w 0x49c3e68ab7020a 0x6cc3638863025a 0x5ec70f8551110a 0x234c08588a711fa))))))))) (q (q (q (q (q (q (q (q (w 0x106c16882c5083a 0xc6c13b84090596 0x29da01bc36b0c8a 0x10ac0db8427000e) (w 0x4b4431810b07c2 0x3443e68131114e 0x2cc41b5831b067e 0x7ac475803715ba)) (q (w 0x6045ff40078d02 0x362c22f810902f6 0x4b400388d30d56 0xc6c19f80d10f9a) (w 0xdc56e8b3106d6 0x3452003c1eb11d6 0x2b7419e84170426 0xc6c0f588eb006e))) (q (q (w 0xea45fc417b86d6 0xa1c3e6857b0367 0x7ac10982390476 0x9c6322831b11d6) (w 0x3f41d4c6c710c5 0xcfc0bd88fd0f9a 0x23ac01b8add1662 0x15461b5831b03d6)) (q (w 0x117c5ee815119f9 0x23ac0f586ab1aa2 0xc6c19f8b310c8a 0x356444246c786d6) (w 0x4c36388d301be 0x9c4661829d0aa2 0x191447e800706be 0x2b7419f8b31067a)))) (q (q (q (w 0xc6c0f588eb006e 0xea2003c17b06d6 0x5ec47e80070206 0x23ac01b8add067e) (w 0x387c1b5831b03d6 0xde28080bc800f 0xea20bdc6a911e1 0x387c68a88fd0a5e)) (q (w 0x1c67588eb03d6 0xdac322817b0cba 0x319c37c87a684e3 0x387c68a88c700e6) (w 0x1c67588eb03d6 0x389a1d4c27111ba 0xea22a8c10b03de 0x154446e43a98386))) (q (q (w 0x2b8411e88e504e2 0xc6c1ad8bfb0bee 0x33ac4758e1f11c2 0x9c61b58645000e) (w 0xf3c44283a911a5 0x1f344318b3115fe 0x197413880d10296 0x1c2fb8bfb02f6)) (q (w 0xc2003c36b0c8a 0x2e742cd4031853e 0xea62048d1e84e3 0x154603682e50ded) (w 0x7cc0f7848d0b35 0x1e00388f88d8f 0x161237bc5bb11e1 0x7cc0f686f988ee))))) (q (q (q (q (w 0x7b40f78c828e7b 0x231c2de88f08f4f 0x1cbc37b88dd0f4e 0x1f9439e46f7904a) (w 0x23743e6c64f1036 0x23d42de85c911c2 0x2392421c8f1000e 0x169446bc8dd0d8e)) (q (w 0x23c440c8aa50b76 0x23a600388f50c9e 0x1d42f587830dad 0x311c2c2873d09ba) (w 0xb94474878391c2 0xc0f78c1b04a2 0x9a40f981ed000a 0x20943978843118e))) (q (q (w 0x23d4327881b0fca 0x153c5e348e9800e 0x31ec4eb80df110a 0x23e418d88e911a6) (w 0x23a600388f510c6 0x23943d88d1b0a11 0x23c42f585af0ffa 0x9a40f981cf0ade)) (q (w 0x208c3eb8819154a 0x94403687a711ba 0x7bc32b88250e5e 0x31445ae47a783da) (w 0x9b447581eb1a7e 0xd9447888d311f2 0x1b426e87a711a6 0x306c12885850b06)))) (q (q (q (w 0x1cbc3f287d711c2 0x209440d88230dee 0x210c46388e90cae 0x23d40f981ed03de) (w 0xc3c14007800e 0x9a40f981ed000a 0xd9c082897684d3 0x1e0e280856e8def)) (q (w 0x2eea3d3c1cd0add 0x35c09948438222 0x179c2c148e98472 0x2e763c8880295c3) (w 0x2f762a781b516a1 0x180428487b1100d 0x15b426b8685194e 0x51a3d8c1cf0ade))) (q (q (w 0x365c1a84bf980da 0x171c4784c478caa 0x1fce56487f298a3 0x9440398e1d11b9) (w 0x45c1a887590e56 0x231c0f681f103de 0x2b2600388cf18a2 0x23c42d685c511ad)) (q (w 0x237246bc7590fe2 0x1162641ce1d19da 0x234c1e78cc383ba 0x47c1f088a71906) (w 0x7bc46b83511b26 0x233c62888c703e2 0x2b244318383000e 0x218c08b8c4691af)))))) (q (q (q (q (q (w 0x1c46788d711ea 0x2d52564c1f103de 0x1d2302c6050c8e 0xb944048c478db6) (w 0x124c1288c1b0c06 0x314636385990b36 0x2a94478860511ca 0x194c41288190e5e)) (q (w 0x364c55f83e111fa 0xdec46388d31b32 0x7bc564813706fe 0x7b4002800303e2) (w 0x235c47a826d03e6 0x3142564c007119e 0x7b4002800303de 0x2094397826d03e6))) (q (q (w 0x2372001c819154a 0x206455286c70b92 0x45c00188c7000b 0x233c412875d06a2) (w 0xe0f881ef000e 0x115c5e482ff19fd 0x2b2447581eb079e 0x234c001865283e7)) (q (w 0x235c47a83e103e6 0x364a001c8fd0cd2 0xc136c6531b2e 0x1c46788d711ea) (w 0x9b61f0826c8007 0x23f400188e50c0a 0x1c46788d711ea 0x7c40f78abe8007)))) (q (q (q (w 0x7cc6ee845698a3 0xf3c56488eb03d6 0x23d400388cf04da 0x366462841eb91ae) (w 0x233c00181eb11a6 0x23c446b88f5000e 0xc34f88f08007 0x7ce35688f083d7)) (q (w 0x15a20bdc17b0005 0x234a136c67d0a8a 0x20943ae8c5103e6 0x23f40bd88f50c9e) (w 0xc00388cf03d6 0x1e1bf8dc68007 0x51a0bdc6470d29 0x12742b441c18382))) (q (q (w 0xe00188f883d7 0x306a363ccbd0d8d 0x2a9c39e48d785ae 0x237447088e517de) (w 0x7bc2e285b90b5a 0x232c5348b4e8e7b 0x299c19a48eb8006 0xab42424a678ca6)) (q (w 0x16ac4704a6989d2 0x1b1e36387cd11ca 0x23c3e6cd5d02a9 0x14c2363c6c711ba) (w 0x23760ac8155011e 0x942363c6c711e9 0x7b40f788e180ba 0x194c412872f0f9a))))) (q (q (q (q (w 0x1b1e47a86c7118e 0x319c60d82e504d1 0x218c0ab85310b76 0x1cbc478881b0fca) (w 0x234c6ae88e1104a 0x209439781ef06de 0x218c36381ed0ca6 0x9a64ec88f511d6)) (q (w 0x15ba3e6c8d708b5 0x7cc3e648d783a6 0x233c1c68d9307c2 0x1cbc47c88c704d2) (w 0x20943688331075e 0x232c36381ed0ca6 0x23d447588630006 0x7ce0f889db13b2))) (q (q (w 0x1a7c302800511c9 0x2c041f088fd11e2 0xe1446788d31b26 0x1b1c32981f306e6) (w 0x27644ed88f903de 0x232c47a88eb10c6 0x301c45340058006 0x6bc0f181d511a6)) (q (w 0x7b40f88a6683df 0x1406f80031196 0x218c581888503de 0x23d400188cb11d6) (w 0x12043c487668007 0xc6d440058772 0xe47a8be511ea 0x7b63a78a9b1605)))) (q (q (q (w 0x23c20f7ca931625 0x330a001c0030e7a 0x182c5fe41f1870a 0x9a633087a283e7) (w 0xd62363c1cf0ad9 0x2a2c291473d9aba 0x218e1c48d508f9b 0x309a442c1e708bd)) (q (w 0x17456148a7875e 0x232e1d78330918f 0x2c12467c3d51511 0x11943d048d386de) (w 0x1d7e232875e8f43 0x121a2bbc4650aed 0xdac5fd448789ca 0x23ae3508dba91cb))) (q (q (w 0x37b2302c69f0c09 0x1ab446748f18c82 0x23d61b38976919f 0x2d0247cc30318d1) (w 0xdfc6f248fd8d3e 0x19c6334867092ef 0xb72533c669186d 0x1a8441442dd8376)) (q (w 0x28ce0df8a329053 0x1542553c6a71981 0xf3470941cb8396 0x2b0e3538d728aa3) (w 0x306230cc6a10c31 0x13342b24ac983b2 0xc7c4bb45638ac6 0x25de34e8a668acb))))))) (q (q (q (q (q (q (w 0x29aa533c3d51591 0x84c6424ac9840a 0x2c0098cfc9683 0x383c60e851e969f) (w 0x129c282850300ca 0x13025f2c003094a 0x2bb25fdc5470a9a 0x306663a8c078aea)) (q (w 0x20ba60dcdf10a49 0x1f944188b13114e 0x229e32a881b1432 0x29a633f8a69031d) (w 0xe4c0638c6f15b5 0x93c19a83310566 0x1cbc3688aeb06a2 0xc113830f0eba))) (q (q (w 0x93c146833095b7 0xc3c39786d115b6 0x1af41274adb844e 0x5a41138c71057e) (w 0x31bc06386c08d7b 0xcd42c283510056 0x1c9454187e513b6 0xd1c49c830f0e4e)) (q (w 0xc11382050aea 0x2b6c0108334983b 0xd1c49c830f0da2 0x160c26e8c5c95b7) (w 0x93c56d87eb0b0a 0x1afc3fb8c1d04a2 0x1af42ba82270e72 0x5a42ec8205061e)))) (q (q (q (w 0x19943d446bd8006 0x199426e8c528ccb 0x16142c1828f0d7a 0xd1c49c8adb0fd6) (w 0x93c0b485d919c2 0x19962ba822704a2 0xcd23d4c8030c05 0x11dc6694adb841a)) (q (w 0x30de0018d60983b 0xebc2918a8b0671 0x314633b86790a8a 0x29e2633c117172d) (w 0x2e62634c66b0aaa 0x1fa46478a9b01be 0x15d466f858103fa 0x2554584867f0bce))) (q (q (w 0x17144ab895300e6 0x241443689370b5a 0x294c1c0838306d6 0x171c5ff4c758d52) (w 0xf6c3548a5318ea 0x24dc1138bee98eb 0x1482641c955120a 0x2cec06f81fd1ad6)) (q (w 0x1b143f78c83152e 0x25544a98b090aea 0x16b42dc85c512ae 0x1b32290c3db0b8e) (w 0x255c4a986c5822e 0x21b449b85ad0b8a 0xe041c1836b120a 0x148663a85450a42))))) (q (q (q (q (w 0x16123dbc7b717dd 0x1e743f38c759c0e 0x2c4c3da87b9154a 0x32f62a28c838aea) (w 0x223c584854f1905 0x255c2e389050a42 0x254c2dc89550b5a 0xdac52b45218b8a)) (q (w 0x14947078bfa9983 0x35da661c0031626 0x954254858305ae 0x3386395879d0fce) (w 0x502630c64918c1 0x2cbc2cc49df93be 0x165a597c2b70566 0x33ae2ba8597891a))) (q (q (w 0x5ea676c1170285 0x32b20bdc6690d42 0x192431f4cad9332 0x18544614cf38cd2) (w 0x24cc43f894b1392 0x33fe1bf8d3299fb 0x149c087849315b1 0x14b256cc0030a56)) (q (w 0xc5c1a84d09891a 0x1b9c07c4d338236 0x237207cc0030d6a 0x122c29346e786fe) (w 0x357614582109a6b 0x9926b0c1171775 0x17845c94237846e 0x26325c9c6470b46)))) (q (q (q (w 0x6c40b4d6b8a0e 0x35ce42b80170022 0x3e26bbc69d15ad 0x362e08b811b0242) (w 0x364e205836d06b1 0x206c36887e51055 0x365e0778655104a 0xe8a6ccc31b1bf5)) (q (w 0x62c0c682d10552 0xd4a154c1ab1496 0x125a1d1c3f9023e 0x135c2b64a4b8f2a) (w 0xc58f4d9d8ade 0x58e0018162963f 0x21125d2c0031749 0xc5df48458006))) (q (q (w 0x25ae001896a977f 0x2235ac0030d69 0xc35c40098006 0xe9e00183a68d73) (w 0x1b0235dc0030d75 0xc39c46c18006 0x1cee001873a8e73 0x1afa39ac0030e69)) (q (w 0xc37246bf8006 0x9d600182748dcb 0x295266bc00319ad 0xc6644a558006) (w 0x1cfe001873e9993 0x3232618c0031861 0xc6494c8d8006 0xffe00183fe9927)))))) (q (q (q (q (q (w 0x35f2089c0030225 0xc7004d7d8006 0x34ae0018d2a9b53 0x383a054c0030151) (w 0xc3894dbb8006 0x1c4e2818a548007 0x25ea6eec5c11335 0x6fc4fe4de581f6)) (q (w 0x8c24fec3f1167e 0xe9a6f6c6c10e42 0x38c0cb8199008a 0x662071c0f102f2) (w 0x36ec0b68197008a 0x130438380e301ce 0x15b42b78d9d09de 0x1f5c3bc87090bb2))) (q (q (w 0x1a2c0df8dad0efe 0xfc434486631552 0x27f41f881bf0872 0x31c0648196808b) (w 0x180435d88028193 0x272c29384f3091e 0x3c61718a5481c7 0x5e62b78d9d18b2)) (q (w 0x26fa171c09d0331 0x1e0421c48038b7a 0x6fc1f88045107a 0x160c26e85ea93fb) (w 0x37c61028575180e 0x18c431d823506bd 0xa1a66dc67d19b6 0x18ec336835f046a)))) (q (q (q (w 0x17b43594dfb8c62 0x38066fd8cdb0cf6 0x572703c6b50da9 0x216c707c1e10112) (w 0x148a709c8a110fa 0x385e50c87a31c46 0x1eaa70ec54716a1 0x1eae4f2880d0d16)) (q (w 0x25ec70fc07d02b9 0x26b2711cac51126 0x277a712c6410c86 0x38b60758e2b822e) (w 0x13b4717c3a70981 0xac23e80c70092 0x147c293852b0ad2 0x286456787d70a46))) (q (q (w 0x38c641b88391076 0x38ce2ab85551c21 0x10fc71ac3e31991 0x122c2524e378872) (w 0x13e47084e398a06 0x139c6048d4b0a7e 0x2a9c1e78c4d1412 0x3026666887910ca)) (q (w 0x7f440d86b70685 0x190443e8c770caa 0x181443a8c090c6e 0x15144328879154e) (w 0xf3c62685e71412 0x19a43508bc910e6 0x2eea35bc87b079e 0x27844304c09823e))))) (q (q (q (q (w 0xf84206841310d6 0x151433e887e989b 0xc3c10283349c77 0x21b41b889ed10d6) (w 0x7cc6a54e3d90fa 0x38fe31d867683e7 0x390615682ab031d 0xaae15582a108b5)) (q (w 0x1d7a721c32f0b0d 0x3916246848f1b76 0x277a51bc6b9146d 0x2c92723c1b70222) (w 0x31c07c4e4986ce 0xade15b86009c97 0xd644a8823515f9 0x1a6e20b869a95fb))) (q (q (w 0x38ba6d9c3b51b65 0xec0af4e4d88e2 0x373201ac467006a 0x19146ab4dcd8c96) (w 0x177c2f28bca9aaf 0x110622084471c9f 0x111e1878117069d 0x168a728cd511371)) (q (w 0x2640c44e538476 0x5643bb808b01ae 0x22745d8858d02be 0x37c07780f510f2) (w 0x26e206bc4c904fa 0x19e272ac5450cfe 0x21e272bc5df0bca 0x37c077810b02b2)))) (q (q (q (w 0x395272ccbc71776 0xc0c4d84e558bbe 0x37c5274e5b90ae 0x2bac085824b02aa) (w 0x397602e830f069e 0x168a72fc20504a9 0x178c2f0823f00b2 0x3986081887880b3)) (q (w 0x1e463d28791092d 0x2dce32a8b731049 0x1f1a731c63714e5 0x4b43bb4e65823e) (w 0x89c5754e67824e 0x39ae0778bc69cd3 0x39b65bf85bf1315 0x7f42c7846f17e5))) (q (q (w 0x208c397879f04aa 0x178c2ef8655104a 0xb5c2dd898b00e2 0x133c1818d731226) (w 0x16e44da84c909a2 0x39be35689b897e7 0x24b2738c4491c9d 0x2a8c06f80d7068a)) (q (w 0x164432685d1095e 0xd443c4e7388de 0x39b42df80358cb2 0x7f42c78e73136a) (w 0x178c2ef84c9049e 0x1cc01a4e6d9226 0x244c264898b0ba2 0x26d406b8aa2806b)))))))) (q (q (q (q (q (q (q (w 0x24b401a85bf095e 0x11bc13e803d185a 0x244c11389450b22 0x39ce35089b8806b) (w 0x194440c89d90e79 0x89c4a285bf136a 0x399a73ac21f1226 0x196443c815f0072)) (q (w 0x39d44c585d100e6 0x177c02e80350b1e 0x25141ac85910bc6 0xd610f8913044e) (w 0x174473ac6ab1371 0x1bf40a14e778b22 0x384432888251cf3 0x120c4da8e6701ae))) (q (q (w 0x24b473b85bf095e 0x9540fe858f185a 0x25141ac810b006a 0xb5c736821f044e) (w 0x177c26884cf0992 0x26645f984410bc6 0x114c228844d1226 0x195c73a89b4806b)) (q (w 0xd601a872b1042 0x395c1ea85590ced 0x134426485e51372 0x1a4a01ac0350bbe) (w 0xcf206bc6a50c82 0x814496837b1962 0xa0416b8b7303fa 0x25141138d6110f2)))) (q (q (q (w 0x244c34986370c92 0x178422080d7136a 0x35e73980350bca 0xce2229c22704a5) (w 0x11447384483840a 0xfcc14c86bc895f 0x2a0c1878e690662 0x160c3928aa513b6)) (q (w 0x15d410287270fca 0x1af63558e568d4b 0x20861ad8d7906b9 0x14bc4c58dd117dd) (w 0x11dc6414bf38cba 0x26e46588e56985b 0x39c673a8e6d8502 0x1aec39a86630ee5))) (q (q (w 0x2f842cd85fd092a 0x8043ae8aa51a66 0x209440d8819040e 0x1754113865516e6) (w 0x26e23b9c57512e2 0x32c47314e73990a 0x2da473bce73043a 0xb5c3b989450636)) (q (w 0x1644220828104fa 0x26f448980350afa 0x1dce73889b501ae 0xc6c05c8d7906b5) (w 0xa0413e8e7716d3 0xd42be85910882 0x39de6b089449af3 0x13243b98e111af2))))) (q (q (q (q (w 0x39c44da84d1099e 0x93c10f873c8ee7 0x209440c872f13b2 0x81422082d70caa) (w 0x1dcc4968913006a 0x39c61ea85589af3 0x39d44dc86bd1c7e 0x35e44da86451042)) (q (w 0x177c26884c90502 0x93a6bcc5910882 0x25141138e3f8d4a 0x1dcc49682051af2) (w 0x26f4489803505ae 0x2f2a01ac4af01ae 0x3a444e40d78892 0x352c4dc44499246))) (q (q (w 0x32c43508e568ee7 0x26c25e5c2811372 0xd601a8d7985fe 0x269432184af1ca1) (w 0x2c9c7014e51806a 0x94c12a821f040a 0x22740748338964f 0x24b41d783d5040a)) (q (w 0x2a0c4dc8e6d0d7a 0x110416b8b270e4e 0x132426885a7195a 0x16d44898073099e) (w 0x196c4c58035134a 0xcc2074ce510cb2 0x81418782550e96 0x39b435e892d075e)))) (q (q (q (w 0x196407489451372 0x32b448980731ca2 0x132416b85a70b6a 0xd44d284d1099e) (w 0xd44d285b31316 0x196e323869281d3 0x244c03782fd10ad 0xa037cca50952)) (q (w 0xe9c525474b87e6 0x262c2838e5a9497 0x3a473b89b4964f 0x132426784d11c22) (w 0x7f4739892c9ca3 0x1cf272dc24f15f6 0xb5c72d821f01ae 0x2764412872f0bbe))) (q (q (w 0x1794220864f1032 0x244c65680e9136a 0x133c26485b70b52 0x35e01a89a509a2) (w 0x168c489821f16fd 0x1bc42b848905fa 0x35c4c58b271a5a 0x1cbc32585e305ae)) (q (w 0x208c3eb879f104a 0x178401a89a50c9e 0x134470880e9136a 0x1be72884c9099e) (w 0x168c1ac84891779 0x110422885e30bc2 0x384407489b500de 0x192c26484cf09a2)))))) (q (q (q (q (q (w 0x24b206bc035134a 0x16a46568afb164a 0x93c5bf81fd1316 0x35c10f825b1226) (w 0x1cbc228844d05ae 0xd44d28657104a 0x384407489b500de 0x35e26484cf09a2)) (q (w 0x26e42ef85e51a75 0x24b41a280df0e7b 0x134465681fd040a 0x36525bfc4cf0992) (w 0x87473185a30912 0x24b439e80df068a 0x2dfc5b9821f1652 0x178c2f082d70b52))) (q (q (w 0x20943688451089a 0x269432b881913b2 0x384407489b5006a 0x251426484cf09a2) (w 0x1bc13e891301ae 0x163c01d84668e7b 0x178c2ef84c9068a 0x24b40778cec96ff)) (q (w 0x1bf4228844d16fe 0x35c4a286250ba6 0x262c039825503fa 0x195c412872f0e7a) (w 0x384407489b500de 0xb5c26484cf09a2 0x34b44c5406f9226 0x1bc17e85b71ae6)))) (q (q (q (w 0x26d432b88230fae 0x133c2688e1101d2 0x1be01a89a50992 0x19da06bc4890a51) (w 0x26e4074c5df0bca 0x11dc28f84518a8a 0x3a22e9c98b1cea 0x26e435586bd1ce2)) (q (w 0x13442648653136a 0x32b40388e5e81d3 0x13242d785a51316 0x1ae235ec4d1099e) (w 0x1cf603a86d701ce 0x7fc10183f70e95 0x93c57d834d1a66 0xc0c35e8d728e97))) (q (q (w 0x134426784c905ae 0x227235ec035134a 0x24ec4dc83d501ea 0x2dfe2208459075e) (w 0x1d744b885d50e95 0x1d2e18788250e5e 0x17943588b2704d9 0x3a441187d70bbe)) (q (w 0x2dfc24d844d0d02 0x244c35e830903ce 0x1bc140827d0e5e 0x12bc0748825136a) (w 0x92c52780210e7a 0x2b4368813712e2 0x9f4184874b044a 0x209439786bd0502))))) (q (q (q (q (w 0x244c16b806f01d2 0x1ac608d852a84db 0x1cf6074881913b2 0x27743d086630f45) (w 0x7fc101873d0d82 0x8941368255040a 0x25c42ea82d70e96 0xc3c3ae881b006a)) (q (w 0x3a4412872f1226 0x16cc2e98cac84db 0x134426784c90b4e 0x206c50c8035134a) (w 0x191c3b945d381d2 0x17842e9826d137a 0x9b601a89a50882 0xd642d1810b01ad))) (q (q (w 0x12bc13689450c96 0x269422085e30bc2 0x3a440c89d9006a 0x9b6080815481af) (w 0x12be3bb8e6714e9 0x163c01d8bd502a9 0x81402e81e71332 0x93c129830903fa)) (q (w 0xa0413e89b50d7a 0x87c48985e30bbe 0xb5c07488250e5e 0x16841b7823f095e) (w 0x1bc01a89a501ae 0x1dcc4de46bd8882 0x1af44a285e10e96 0x35c10f85a10ba6)))) (q (q (q (w 0x269422082d71226 0x352a06bc0e9006a 0x35e406b45a18c8e 0x41463d89b881af) (w 0x269432580b91cce 0x24b40378441006a 0x4143bb444181ae 0x3f40ba45d381fa)) (q (w 0x276469341758206 0x12246d580e88d7b 0x151433e89b88e7b 0x32c419f80df0a46) (w 0x177c14085e50c6e 0x156433e474b86f6 0x134426485e51372 0x24b408187738bbe))) (q (q (w 0xa04658806f01ae 0xd1253ac0d7125a 0x7f453a81550896 0x1540278913049e) (w 0x168c10f825b0482 0xdec3978a190e96 0x110449688251036 0xa042f080d701d2)) (q (w 0x269403782d70bc6 0xc1a01ac73d006a 0xa0413e85af0b6e 0xebc1a1406f806a) (w 0x6fc45e40d7886e 0x1a7c4dc40e9887a 0x11061d78e4e8483 0x94c10f8b450b45))))))) (q (q (q (q (q (q (w 0xb5c2f185e100e6 0x192c037898b1226 0x20644ec88250e5e 0xc1c2d689b50caa) (w 0x112e140803504fa 0x11dc29280df0681 0x814496831b06d2 0x168c10f824f03fa)) (q (w 0x27642258879168a 0x206c40c872f1432 0x17843258655104a 0x262c48982d70bc6) (w 0x26d42d2899900de 0xd413e83070b5a 0x154c3d2444b8502 0x175435d80f90a96))) (q (q (w 0xfac4de473d92e2 0xc5c10f834f1726 0x23bc13e8d330236 0x26e23a5c5e3050a) (w 0x122c3a5873d114e 0x1d7429385250a3e 0x276440d8a19104a 0x19423b86551032)) (q (w 0x262c312807300d6 0x112c4a2895b00de 0x16944cc85ad136a 0xa0401a827d060e) (w 0x37c06b473d9226 0x18dc4de852507d6 0x8142d18b93125a 0x94c12a821f03fa)))) (q (q (q (w 0xa1447785e10e7a 0x1e044ad82d70bc6 0x206c50c88250e5e 0x26d422589450caa) (w 0x262c23b89130b5a 0xc1c2d2899900de 0x2d14140803504fa 0x26d432a881913b2)) (q (w 0xd413e83070b5a 0x2cfc1a6406f8502 0x209440c875d13ca 0x112e730889c81af) (w 0x1be03785b11361 0x178c2f0864b1ca5 0xc0618089b08e7b 0x73c4ad474b90ae))) (q (q (w 0x256c16b843f006a 0xd2c6d448a7806a 0x82c106852b0242 0x175421b83310666) (w 0x269418782d712e2 0x23be01a895b00de 0x147c01580e70d75 0x19f42a284fd178e)) (q (w 0xecc1d887351372 0x17542f288ef075e 0x1b443c089710bbe 0x20644ec881b1432) (w 0x1bc4d2830f0456 0x20943ae803512b6 0x29d62a38aa091df 0xb5c21e81d10e95))))) (q (q (q (q (w 0x256c32988250f02 0x10bc2b7474b806a 0xa4414c85829543 0x2d160958426964f) (w 0x38fa5bfc6a91371 0x69a5dec227040a 0x11dc603417d82fa 0x34b6101825499db)) (q (w 0x34ee32b8d551031 0xb5c1f0841f01d1 0x1d2074c03512b6 0x73c0908d4b9c0e) (w 0x14b26b9c43d06a6 0x20726bcc4950242 0x352c39a81cf0522 0xf8c1f38d790d76))) (q (q (w 0x25c42ea8d331ae6 0x1bc4d280ad05ae 0x35ce011803512b6 0x276403789cb1349) (w 0x381e20f85609b57 0x1a4434984d1099e 0x38fe2f085e50c82 0x8145f983831259)) (q (w 0x36ac1138725049e 0x269416b8e3f128a 0xc1c2dc899900de 0xa0401a827d048e) (w 0x36ac3bc4bf38c82 0xebc67889b89c7f 0x177c0e78e3f086a 0xf8401a895b05ae)))) (q (q (q (w 0x38fc5f988789c7f 0x17842f286410d26 0x38fe0e7843c97e7 0x26945f98d3b1369) (w 0x35cc5b94bf380de 0x35ce4a2822708a6 0x9f418282d70c92 0x1cbc3ae87810502)) (q (w 0x194440c89d9104a 0xd4123806f134a 0x1a4c0748d729c9f 0x1d7439789d91c9e) (w 0x194441288190f02 0xc145f98af3136a 0x17842f2827d048e 0x269401a82d70502))) (q (q (w 0x1d2c48940e980de 0x112a182c3e101d2 0xebc40e88a70392 0x23bc496833d0682) (w 0x1e0431b8649128a 0x194418288250d26 0x17842f285c31332 0x244c130825d05ae)) (q (w 0x97601a895b01d2 0x262c32b8dab1031 0x171c4d8425d84ba 0x244c12e89b504c3) (w 0x18944d840e981d2 0x37543bb40e981d2 0xd3212ec0fd020a 0x2dd4676430598ca)))))) (q (q (q (q (q (w 0x8146708b648897 0xdac43c892d00e6 0x189448985e106ee 0x12342dc89990aea) (w 0xd413e830715e6 0x1d2e03789a50502 0xc6c496844b0a4d 0x1234566894506be)) (q (w 0x1bc4d280e9137a 0x305a225c03512b6 0x22f40958879039e 0x1f243c086fd15a6) (w 0xb5c225810b0a52 0x26f42468acd128a 0x256c03789a501d2 0x19142dc8999006a))) (q (q (w 0x2bcc2468acd128a 0x244c140827d060e 0x1bc4d280e9137a 0x25143a5803512b6) (w 0x26944ad848d159a 0x244c07489bd00de 0x986130803515e6 0x26d2225c6370679)) (q (w 0x1d2e130852997aa 0x26e433c817f0ced 0x157c0e481ab113a 0xf841f881af117a) (w 0x1d2c2208437087e 0x134426785e50c4a 0x20943c082d70bbe 0x256c13089b50ca2)))) (q (q (q (w 0x3a607489bd006a 0x3a41858301060d 0x3a601a828104fa 0x5fe11383eb01ad) (w 0x9864c585bb1331 0x96602782590489 0xc1a180c25b01d1 0xa0413e825b0b76)) (q (w 0x163a185c0e9006a 0x93c00581fd08ce 0xa0412d8913048a 0xb5c2f185df0992) (w 0x209439780e9043e 0xc2e185806f0c9e 0x244a220c97118a5 0x87c16b8afb04b6))) (q (q (w 0x1954412872f01d2 0x28fa233c30b1332 0x72443c889d06d2 0xd44ad81af039e) (w 0xa0403780e904b2 0x19465fd856c8c4b 0x10f415f83930e76 0x1541008625103a)) (q (w 0x244c1228243049e 0xa04233892d0602 0x1e0416b89710baa 0x208c3eb88250e5e) (w 0x2a945f68be109e6 0xd44ad86551032 0x1bc4d2830b1332 0x1ed202ac0e9043e))))) (q (q (q (q (w 0x19bc57d430b9aaa 0x16e4579899919da 0x87c03789a505ae 0x244c02a89b501d2) (w 0xc04140827d060e 0xc6c69c4035806a 0x13442f28035125a 0x191412280130bc6)) (q (w 0x3a414083010486 0xd602a89b500de 0x15657d87ed17c1 0x1be67c8e070d25) (w 0x45c074c6cb0a55 0x9f623f8ad88487 0x15a2180c1fd0671 0x189c2808a0b08a2))) (q (q (w 0x123401a85df0bc2 0x26c42d689a515e6 0x2b1a183c9b116fe 0x1e7c61e443d87d6) (w 0x26644c586551046 0x16c42d285af1226 0x140418389b508a3 0x177c2f086a70c4e)) (q (w 0xf542244467806a 0x112618389b5075e 0x117c33f81e50ab1 0xd42ef84d10992) (w 0x19be0778b948c4b 0x19fc2a280ef1b1d 0x286433744498892 0x39b449686551036)))) (q (q (q (w 0x1b2e18389b51316 0x17842f286491691 0x16f436589988e97 0x374a365c6a70b92) (w 0x145442b806d039a 0x1fb44e5898a8fdb 0x209440c86fd13b2 0x178401a86270caa)) (q (w 0x244c18389b50bbe 0x1a9c3a589450d96 0x21e2233c467134a 0x140418389b508a2) (w 0x177c4d885e10c4e 0x1fb44894451806a 0x177c22446cb8b92 0x39b4496830f1372))) (q (q (w 0x206c50c85bd1332 0x209437e86cb1316 0x189c18389b50c9e 0x112601a85df0bc2) (w 0x1d041f9810d0d71 0x2cbc173802d0e7e 0x94425584910516 0x89c0398ca504a6)) (q (w 0x146405684491226 0x133c26486cb1316 0x189c28089710baa 0x1cbc37e875d134a) (w 0x1e7c40c8aa5104a 0x178401a864f1046 0x256c23389bd0bbe 0x43618389b51362)))))))))) (q (q (q (w 0x140428a87a710ad 0xd42ef85e10c4e 0x22740e2856e8893 0x208c3eb862507aa) (w 0x26e418389b50c9e 0x14644a2850106da 0x193c41187d70892 0x189c2678307136a)) (q (w 0x132401a85df0bc2 0x244c2468ca488cf 0x434224898b08ce 0x193c411879f0fae) (w 0x14044ad8307136a 0x177c4d885e10c4e 0x21e422889a5006a 0x31404f8776821b))) (q (w 0x11462fd86848893 0x26c44ad8e6f0219 0x119e23b8bb2821b 0x952248cbbf0b35) (w 0x264c20105be 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3456759802112509794809503356645026060241616900),(2,16616891588725547927190913084222046212),(3,54710129053215347442876561),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(23,544758906216522944908151144581),(24,57128534157826009028796549),(26,1925297),(27,6493907013966452818001),(30,108313439436965),(34,14093884465204928356383),(40,62266801009150399167463567),(42,33249260523574189116170278),(44,74357608916447019008409735),(45,4016352904779426658705620790739079),(55,42540468498610616471185014480627490942),(61,5030552625516973389041000359534712),(65,62871559003799854209179781),(73,9408979023552426025150),(84,51177427936563469212387987540404125700),(92,9076667383459068944534),(93,7674552683927042113669),(95,7674638256168252850309),(100,10551816850933027086355),(101,10404368998033204142103),(103,15827531609519291531283),(107,1697926882668240934),(109,100067639189659),(110,63475173286816934754680979),(113,103367253083034217726754820),(116,69823350890518),(120,17614096554156082120668583234478915601),(124,163423802254450952530827460612),(134,15771828288),(137,14647012062339038109700),(154,100066162565253),(177,2150128559605231334346751075393563),(180,13208364209366676987945),(186,8043618185184260858005),(188,479135186721235511429626296232534945939488),(189,9408979015306088816830),(190,470474342577095557939710771341),(191,13909417045358889328681),(209,67405731727066671241920652),(212,5152281742740121736583994464714894),(217,74357276694911356073320595),(224,10330307299411780313096),(229,2398355975300804935697),(245,1585317651268821061),(246,20737073181),(247,196269604307017),(248,77378373754336013704224921),(249,5172640920948884651417298712109218),(253,124804368744580),(263,10773348923201055662084),(264,10773348927599370608644),(269,810742502202318980),(270,1026915284316102788),(277,11437445232199360462895),(279,10846928735012546469894),(280,10847144907794660253702),(281,10847144912193109417990),(283,55617081744409742328004743),(288,141304358904043),(289,69823350890521),(290,1035923583082487942),(300,1035925232752582793),(302,4766901107710425495618849967644821),(304,132506922549320),(308,1878070870179274802),(310,55616491367525793297137797),(312,463924642386853910),(314,1806001728584532012),(318,56826647010269317434192541028481966086),(330,4021795574921199894565),(333,130870204740245898366582796),(337,623979815286658158755778363540),(338,810740302977540228),(340,318541185977412686956187226029941211709588),(341,9445800424966601416864),(347,1648378493358686257),(357,9076626847213997645974),(361,9076874545743393079471),(362,131957436235919),(366,1441187618040832017),(369,47525377293041114583293504812870664198),(384,1387199398966370324),(386,108210298300744259745538086),(387,2040043),(389,22884966473),(396,14905230450026009223186),(402,328801260268584968),(428,855785096552431766),(432,2892073),(464,124826092160020613624643610),(465,1396185707164516383),(466,621503028255454755554388623508),(467,1842008532686258180),(468,74356059178275094828277929),(469,1148524020133961878),(479,869298644079460514),(480,8633945525139679756445),(482,8633927506343123763357),(484,9335106447525364908189),(488,58337681387912967379746973),(506,1720444884831658015),(511,311992928795602618697247981598),(514,8633945526239057166495),(515,9408893426020367302818),(519,65289115531152180200521864),(520,631425893227580087885358186656),(523,9408893424920318804130),(529,5192928284428498061084938158391454),(542,314467902216666120478404116488),(544,8670460656486131007532),(547,1396149973036736537),(548,8670685866708431831059),(549,1112492474403037348),(552,1720444884832018511),(553,10920936392637465042952),(563,229254952984596),(564,126457663250566),(565,950348591616016516),(566,869295344739147911),(576,11953940561512800755716),(577,11363649245956354154516),(578,1080994217999302828),(579,125359158239381),(584,487301963791058876397327476192998517260292),(587,12027736546106405347334),(588,1080995317645164718),(599,609137530730900965671031586948),(605,1513259508011958288),(608,15053020595190753755202),(610,923326993851793540),(612,10920927390935567114248),(613,932334193106534532),(617,119860593524899),(620,4021795576570601553969),(623,13134536697925876686916),(638,207261633232903),(645,9150670547930928717944),(651,4868288397835182769117675557847176),(653,14631461010),(656,9335174030108285902912),(660,16644923543),(670,1878068120997552154),(673,9408830389920510238877),(676,262471398842530518705656537104),(680,633892100386920383311192031389),(689,17047478430),(690,1031423831812808851),(699,213861857525859),(701,15436906723),(710,7969822190145161560199),(715,1612349146651181129),(719,131957436039335),(720,9408979019154983493822),(745,1058445428503257222),(756,200118431940684),(757,200118431744044),(763,1121500773102297238),(768,1648378493358686254),(769,1648386740299874350),(770,1148557009375518910),(777,1144046262788341934),(778,1148518522441425049),(780,5172640920948884651417298712068258),(791,235303676428338),(798,569516195697485668369336287366),(808,15054128489495179837472),(813,9445881521099197178046),(818,7261835529744121302002566739337252),(819,1819523526945357882),(823,1531279403542552601),(824,77078282130749907755303060),(835,1720444884831576111),(843,1153061708313116862),(844,1035927980457377815),(845,5172633493308538258687149508755618),(849,17249017982),(850,89767428043307229095829545),(856,22951682067),(858,1751936540138848260),(859,9408978994412616089624),(860,1769950938648330244),(861,1787965337157812228),(862,27716411423),(863,1751958533056086060),(864,1823994134176776196),(865,3318039),(866,463910897484898329),(867,193520221036569),(868,4698054685),(870,463910897484898326),(871,315286062467817510),(872,3547445),(873,6174588948),(876,3318025),(877,3350793),(879,3318031),(880,3350799),(881,3547409),(882,1769972931565568044),(883,74960079298657999914188948),(885,3252503),(887,1153060608666992819),(888,3350807),(891,824258248953766021),(892,1603336999258365988),(893,3514649),(894,3547417),(895,3186971),(896,3219739),(899,3350811),(900,3383583),(901,30528070449144919419494422),(902,3547423),(905,2150158271677700514482395692777516),(907,3350821),(908,3186983),(910,3252519),(911,3285287),(913,3350823),(916,9076816013242425368754),(917,3481897),(919,3547433),(920,14757656497436332810258),(921,14352044320389790793794),(922,1783483730447679532),(923,14499618272979467206722),(924,1819512527466643500),(925,1842030525603495980),(926,1058472919314129065),(930,14942340130748496445506),(931,1860053722488070170),(936,125357747904517),(937,2548009),(939,4686022467965317169190),(942,3547447),(943,224307217989731),(945,3219773),(949,3350845),(950,3187007),(953,15772123292),(954,3350847),(955,129202415255684),(958,1396151622304055327),(960,3547457),(961,23624032288),(963,2150183033198643116711202311913476),(964,3285317),(965,3318085),(968,2150187984958800258232302042628102),(969,3318087),(971,2810185),(973,2892105),(974,3481929),(975,3514697),(976,222108194734179),(977,229256362475570),(978,14610298737421724516418),(980,1783494729120989230),(981,1022659369090410668445915365426),(984,63477776521383864298590938522179543056),(987,1535784104560762918),(989,486444291267829796),(991,6678478045741919027240),(993,77380661434325732129390767),(995,3800344565246635327510),(997,1837537925454839866),(998,20737392660),(999,756685010740740136),(1002,3394561237669619433480),(1003,3514721),(1004,1026900988382969956),(1006,900800198816596040),(1007,864771401797632064),(1008,138548264091780),(1010,3416421),(1011,3481957),(1016,3481959),(1017,2940998),(1018,2941239),(1020,1143994578694602878),(1025,136354811158648),(1026,131951194325124),(1029,7969822190145161576581),(1030,227057339220018),(1031,819735405523927094),(1032,1035908187637710950),(1033,684627416702812184),(1034,810728206269186100),(1035,657604719426961424),(1038,544971293066657824),(1039,70730683699002957085638806),(1040,609136019573626447386241253544),(1043,5192876272810820787439669213397137),(1044,631425893227580086235621040293),(1045,107605761626495690282967060),(1046,7084373967159050666048),(1047,13134568224770857803817),(1048,15385039458423552778281),(1049,3137877),(1050,193518945689617),(1057,8120426521),(1058,51177427936563469212387987541813526534),(1062,68915560935102388437680265),(1073,9335174032858675683481),(1079,1117012568181407864),(1090,77378373745326615895941265),(1097,9150409303414520447096),(1113,711649014467035166),(1123,7969822186296668495881),(1125,1387212592636117028),(1127,1139543210634780829),(1129,5192893616363044896739059303686297),(1131,871596833267687265493795930128),(1132,1396151622304153631),(1133,77380587633869427754893516),(1134,74960189979122442171498644),(1136,1333140808999944228),(1138,1121500773102297223),(1140,55314591999054208163840151),(1141,1148557008569901229),(1144,1148557009912266936),(1146,824258248953725061),(1148,9408924951217557463185),(1150,9408979020804116619421),(1156,1396185707164639263),(1169,544968543817842708),(1180,1491011),(1181,544968543952085012),(1192,631420148985217471730276384918),(1203,4464404828953770197021),(1205,59152694578462176571797440854736879652),(1206,1535741218305245192),(1207,1035937877538168884),(1209,1144039663100477509),(1211,1148557009912176828),(1213,1116972980930379896),(1215,522466313918402277334697787524),(1217,77378373727311667630825632),(1253,22952075337),(1254,22952075343),(1255,9076653869361651949718),(1256,6936804533563372576901),(1257,6383316631413488566420),(1258,1387141674270367769),(1259,869294245831483545),(1260,3383639),(1261,3383607),(1262,28318010464902690997973752619012672195767316824068),(1263,17593863946260),(1264,1396149973036736543),(1265,1153061709319864540),(1266,3383679),(1267,69823149563926),(1268,8523276319),(1269,981885336094474395),(1270,833231906056503320),(1271,833250047998459944),(1272,1720513054888542270),(1273,1148557007965921468),(1274,5192893616363044919269152202686623),(1275,56631627579465),(1276,77380439996853246471110782),(1277,186933889433620),(1278,571992890830921759),(1279,77076142159802075190575246),(1280,139654688481406),(1281,9445854480806110543944),(1282,141295700869184),(1283,1153061709319733436),(1284,1148557007965921461),(1286,69825095778336),(1287,23018897428),(1288,833250051756556328),(1289,2941271),(1290,9408668240539762811030),(1291,9408668240540568117398),(1292,3416405),(1293,2892117),(1294,684613120769458200),(1295,864746108868886568),(1296,905316444035383320),(1297,833250047998476328),(1298,833201119059836952),(1299,188572418834464),(1300,58035228545031332700561431),(1301,187472907206688),(1302,833265441161150488),(1303,1153061709319864508),(1304,1720444884831707191),(1305,572017630178050079),(1306,7121168378863580069916),(1307,163424406791147737239764647940),(1308,57429843203460139597349006),(1309,1157562008733728868),(1310,1112492474403037332),(1312,55617266139786287577743496),(1313,8633945523490613698722),(1314,8006697660043565269044),(1315,6825997952931338715164),(1316,77380144655277889508679840),(1317,252563344724350999821138575364),(1318,77380587377128510772732061),(1319,1387138925356941332),(1320,1603349094087557156),(1321,9445872508951536042172),(1322,262470492037476332793191841836),(1323,1153058408301527223),(1324,846777897163399315),(1325,22951878671),(1326,77380144655278989490192553),(1327,6936804533563641110676),(1328,9445872513898734166197),(1329,77380661164109754017243289),(1330,1153060609606778941),(1331,42540427894161307872471447707313217681),(1332,5192923328738667914020240177209492),(1333,544965795038658580),(1334,9408695262688423854230),(1335,7010591510957722353799),(1336,71636529450430094686429320),(1337,846777897163571333),(1338,25300787220),(1339,8412562077158187901096),(1340,9445872513898734067869),(1341,633901773306272447823716139170),(1342,6198831174628346757150),(1343,833250047327371304),(1344,1053947328648847525),(1345,3416373),(1346,833250050884157480),(1347,833258850064728118),(1348,9445872508949925167261),(1349,2793781),(1350,1535756613347213332),(1351,306273915075067924),(1352,306275014788022292),(1353,2924885),(1354,454917442997878804),(1355,9334881264245931221140),(1356,7010591510958125162646),(1357,3514709),(1358,1153060607593250925),(1359,544971293200875552),(1360,1585311053662117949),(1361,8120729620),(1362,3383655),(1363,631425893486019157450353451170),(1364,210015244476478),(1365,42540427894171886084087061399695802528),(1366,13490266275),(1367,9408668240540568174742),(1368,1148554808674230456),(1369,3383318),(1370,6174277654),(1371,5368971286),(1372,9371635123209427206198),(1373,77380587377133459179020441),(1374,1121498015665127448),(1375,11437553318590417354790),(1376,1391638675888324644),(1377,5172640920948884651417298309390498),(1378,65288783422205409042309253),(1380,4464566959640202780692),(1381,2547782),(1382,4685936903971114770473),(1383,3449175),(1384,572024227247677462),(1385,1441221704109391903),(1386,360328107061936136),(1387,9445881522749001547998),(1388,6936846558870360396928064763772932),(1389,11363649242107861958661),(1390,9335106447525834768546),(1391,3383366),(1392,1603411766250586148),(1393,1387141674270367780),(1394,7084401004151520624668),(1395,1031424932129874068),(1396,1860056469454905366),(1397,1396149973036736550),(1398,13134536697924198768681),(1399,28790456400),(1400,3514711),(1402,9334881264245931221139),(1403,210023566270526),(1404,210023566794879),(1405,10920927384338698674214),(1406,5172593862300327173842513933123734),(1407,9334881264245931221125),(1408,11437553318590417379366),(1409,22817447965),(1410,5192893616363044901254203937390749),(1411,6174588960),(1412,1026930679088717888),(1413,22884876320),(1414,1148555905367113890),(1415,315282213841453078),(1416,633896029395834128106291191965),(1417,186923755470921),(1418,98966515687445),(1419,77378373754336014710857885),(1420,67102393593621030745907350),(1421,10330361346455935041553),(1422,1026930678283411508),(1423,945824577910286286125187735596),(1424,1026930678417629238),(1425,4624934140076169162931527503552660),(1426,846777897297813668),(1427,1603336999258267693),(1428,1387138925356941337),(1429,8449437548707872874653),(1430,1121496924677243028),(1432,1121499673590669445),(1433,9187334333253817720985),(1434,828761849185280148),(1435,1387137825643986969),(1436,846776245680496677),(1437,1121499673590669476),(1438,9445872477612233072813),(1439,210015244238899),(1440,9334921796642577686697),(1441,22817644612),(1442,628931575443808688153872769175),(1443,23622582301),(1445,1950087779065298969),(1446,414348759582031892),(1447,995384038536683655),(1448,6174277652),(1449,50581897388057),(1450,9445881522749001547966),(1451,1396220891536605206),(1452,100066027872310),(1453,10920927384338228887560),(1454,23623639120),(1455,16912711773),(1456,6936804533563037032601),(1457,67076786536498),(1459,10805280838),(1460,4990042273254063587134293620932776),(1461,66499000599473590939918484),(1462,22818234460),(1463,74960189938586197033123985),(1464,75263048623324056102576276),(1465,544961945942671396),(1467,1720444884831707167),(1468,3394507171931082620936),(1469,1080994217999442085),(1470,4685788276936067563551),(1472,115465624213971494951764030),(1473,89620802109591),(1474,819740897712480277),(1475,633901773896608790579537944754),(1476,633901773859715317825550090421),(1477,633896029395852146902847185041),(1478,1144019871287582878),(1479,8633945526239795445922),(1480,86871620378757),(1481,631419243840446821342454792354),(1482,186923755315220),(1483,6174195732),(1484,12544812900801583775764),(1485,7084401004151521427520),(1486,3006791),(1487,633901773785923822537653264552),(1488,12544812889798481444884),(1489,614075085788296581294037450872),(1490,314470321470415540720478142508),(1491,1544774809060671496),(1492,463921344053166100),(1493,5192876272810673208979631618916509),(1494,1535786853340037188),(1495,7221171720671603680784827072421956),(1496,65289410679057909577621637),(1497,27984953364),(1498,1130506872912519316),(1499,102768140539723291307712580),(1500,5192893616363044919269153611989152),(1501,991254),(1502,38387195256937462955900969),(1503,2150190453584585897409895756611588),(1504,77078245219249011094184093),(1505,614083549154545128489636921413),(1506,9408708773487305965734),(1507,8120926228),(1508,9445872513900143747260),(1509,140203504705717),(1510,131954817949767),(1511,463926291855605782),(1512,633901771793477300343650123924),(1513,12101424440460393652241),(1514,1237113),(1515,131953610440727),(1516,77077913200374231879385247),(1517,42207978918347550889745713414492307604),(1518,2080612372),(1519,5132071146352543551689834926194838),(1520,1612349146651205670),(1521,8523251547150365401238),(1522,56498842713674276153869891402828423189),(1523,1080943079768596521),(1524,77378373727311667563593878),(1525,631420148985217473379543826582),(1526,1612345298226036774),(1527,1612345298226061350),(1528,9445881522749001416894),(1530,5192928284428055190603983178080418),(1531,631423777865852868787929751714),(1532,10330361346455935025169),(1533,1837526928325197890),(1534,9335106449725394895010),(1535,633901773084911518939671339176),(1536,1544778657552711688),(1537,7121271975399778410646),(1538,65288783485255803959713940),(1539,13134545706772720951337),(1540,8120623135),(1541,138550680207383),(1542,77380587570812985120686244),(1543,5192928282312435154891671529078943),(1544,138553767559237),(1545,125355601207437),(1546,8633945523490613641361),(1548,4464575992129231691817),(1549,126043061030288249131016229),(1550,454914145268604936),(1551,7121280982050014674960),(1552,1396149973036482579),(1553,22817759300),(1554,23623065632),(1555,1153060605445120093),(1556,15385134052158273372197),(1557,869299739899117598),(1558,463926293130977321),(1559,633901773896658352168154661036),(1560,32038784983802034472189980),(1561,9408979023553700946079),(1562,1720444884026318879),(1563,247610980104290664207699984388),(1564,13134568224772871004201),(1565,981897982156210240),(1567,12027736547755672788998),(1568,1144034165945630846),(1569,1012673340068401136490722476062),(1570,58337607596435821894566047),(1571,123615321494837635043082244),(1572,22817767491),(1573,210015244132399),(1574,93701159728911094554992664),(1575,614076294861681134167680811156),(1576,77380587633867216986079252),(1577,4021795574921199894572),(1578,4021795574921199894577),(1579,13134568224769045602309),(1580,262470492148165809933201719312),(1581,1396185707433091110),(1582,200118431744049),(1583,869298094457921684),(1584,9445881522747390484639),(1585,195720251220004),(1587,50581226070036),(1588,1153060607526084765),(1589,77077913200374231879377053),(1590,614076294861681134166875471909),(1591,1612345298024325127),(1592,1612345298225864751),(1593,1261030437799796741),(1594,7261984150550986895125063964065833),(1595,544994935452770340),(1596,106115557138460),(1597,1139516820879220884),(1598,544953148775776276),(1599,13134536697922386567173),(1600,1603340847884836932),(1601,3800484193328966434857),(1602,1139516820879220900),(1603,7121267470700505120894),(1604,141299458506806),(1605,1603336998922854436),(1606,2150158270771006118223683948429316),(1607,77380587498732848476881044),(1608,4021809092317285990449),(1609,4021732513529488326700),(1610,25636626539),(1611,210015244238907),(1612,210015244263483),(1613,990891432280416320),(1614,141304359002176),(1615,17248010304),(1616,1612345298225651719),(1617,1153060609606778989),(1619,14094897809210108141600),(1620,14831321110),(1621,10920657160112907026437),(1622,1026940575633997924),(1623,14508622630536774728974344),(1624,106115557138606),(1625,210019539738746),(1626,1603372184301772868),(1627,23958618180),(1628,1112492474201571476),(1629,195720251220036),(1630,8153924806871477682217),(1631,9445881522748665594029),(1632,1153058408301519029),(1633,6896281739058151410905390025973766),(1634,1148557009375428796),(1635,9076653868811560337447),(1636,14905446628855839596585),(1637,11806488200064138600480),(1638,1148557009375109293),(1639,77378373745326066475860143),(1640,77378373745326066475860127),(1641,414375151082700808),(1642,360328106927718408),(1643,63473212927219888730776961222961381420),(1644,9335169515514481582200),(1645,2821365533052878665656442548337357565497417878),(1646,31133566412661804285370376),(1647,31133566403654604560826376),(1649,13134536697922923634724),(1650,9445872508951535780027),(1651,75264044833085625088704680),(1652,5192923331761462141452026243301538),(1653,1612349146651205705),(1654,13134545706773056495657),(1655,9335174030109158318237),(1656,1148557009912430780),(1657,9408979012556504359090),(1658,8892384591956164354210),(1659,328800158341013512),(1661,103366442524835),(1662,9297726496392966553624),(1663,6936791021115223023769),(1664,633901773527669423647929819301),(1665,228704593248288),(1666,869295895300300828),(1667,131956026753228),(1668,188023401160726),(1669,9335178522162772680869),(1670,633902378359608698477062373582),(1671,77380587633837538762530870),(1672,72845455265533977341075596),(1673,77380661420849022000029855),(1674,5172640921855320734684142732902562),(1675,136905372672152),(1676,1612345298024800335),(1677,13209454080476299517984),(1678,1765480330611507246),(1679,74355948497810652570968233),(1680,1035913682980986908),(1681,14631461015),(1682,2891897),(1683,22951682079),(1684,9334921797192333541524),(1685,51177164272668075623400114352306708486),(1686,10920711208807335788549),(1687,23622852637),(1688,855785096552431639),(1689,170427993604115),(1690,22951878729),(1691,633902378470239620021729198242),(1692,9224480046622554079378),(1693,8121016393),(1694,9445872513900143747292),(1695,626470506292979722898237571232),(1696,1035923583082487945),(1697,6678478043542895001628),(1698,7121294492298536878108),(1699,609131788111892360949530787975),(1700,56631023444000),(1701,178283313818643190094904737796),(1702,1946337300),(1703,10133676052),(1704,9335174032858675683512),(1705,2793494),(1706,27716804681),(1707,9335174030109896540343),(1708,4362313748),(1709,6678527591384127406120),(1710,10773348927599706152964),(1711,7969822189595405721735),(1712,8120623129),(1713,7121267470700773539880),(1714,53199193144132843315724369),(1715,14831321108),(1716,193519415730207),(1717,131954817769489),(1718,55616491367525793297211525),(1719,9445854497302610641048),(1720,1860043277731438630),(1722,9445818464107209556049),(1723,9408979025203304448222),(1724,188023401013255),(1725,22951682073),(1726,846783026726185151528656117764),(1727,77379997081326399813779629),(1728,495452590436827158),(1729,1544791303614152742),(1730,454917443333423124),(1731,463926291855605780),(1732,9408830375624912994344),(1733,19949305399692064763060228),(1734,486444291670442004),(1736,1603340847884836900),(1737,7121267464103569645718),(1738,188021186420761),(1739,4464598510126361813017),(1740,846777347407683732),(1741,4698152989),(1742,23622950944),(1743,306277763567206420),(1744,270245118056046612),(1745,9445881516150320775343),(1746,633902377326325282232486584470),(1747,50581226119197),(1748,3456759802610970310560007358970267057571020804),(1750,67),(1751,8449455562006065258644),(1752,9445881521099398504670),(1753,1387144422915194909),(1754,1148557007965921437),(1755,633901773564405265466150592665),(1756,8449478083853298245780),(1757,1842008535035191302),(1758,1333157302144147464),(1759,1607818055877279780),(1760,9187325324955051303060),(1761,4501446939737518915604),(1762,9187347846801680384148),(1763,55616823417926319323906193),(1764,75263602133731558665928852),(1765,2924614),(1766,8523224525002509721750),(1767,15975452360722967052326),(1768,24092926025),(1771,1878068121399910453),(1772,8449437547608159887508),(1773,9445881522748665929948),(1774,136905305170020),(1775,11437553318590417379350),(1776,1387212592770359321),(1777,4624924240484863793642370216673428),(1778,74959193782878819228614776),(1779,544971293066657809),(1780,626470506292979722347072454809),(1781,1148557009375502556),(1782,252559716987521837668862312452),(1783,881490688558824548731148017732),(1784,110025384130638026612506665),(1785,65289410679062857581273238),(1786,11806470185666434523184),(1787,14647174191377277050886),(1788,9408663734191356371094),(1789,5132071146352543551684886922543254),(1790,869298644078583836),(1791,58035265456530580094386199),(1792,1557204809251721253484922091319762145322164560846535237782),(1793,8523251547150365376678),(1794,3557023773),(1796,9334917296341484306460),(1797,886453927976544622506294968326),(1798,1585311050977435657),(1799,65288783422203759506407569),(1800,981897982155882520),(1801,5030572427419408926793447288012816),(1802,9445872506202622533789),(1803,69288565126371709874699922422316285972),(1804,2547734),(1805,30239925518358),(1806,6107168788),(1807,65288783422205408773849223),(1808,34088551882783),(1809,41210449325424029869817061098728341624),(1810,136905774579814),(1811,463926291855622166),(1812,14831239188),(1813,30238717452308),(1814,30238717485081),(1815,262470492037476332790507159556),(1816,14130683397553529765954),(1817,9335047910074916995096),(1818,122105418783589787157012521),(1819,1000352269719158943043713048608),(1820,180325209153604),(1821,9224434989731129565208),(1822,6247440241682858900109815296753684),(1823,1441187619047604249),(1824,8744747577974843482260),(1825,107598382897322867665838101),(1826,30226798274494133749325845),(1827,35736208482324),(1828,846777347407683748),(1829,163423802254450953630540414980),(1830,2150158270770895451292580360273924),(1834,140753260478557),(1835,140754468823228),(1836,71032361724549607027605557),(1838,51513832274433711924300565641272041481),(1841,1112492474403037317),(1842,3800344565246635327519),(1844,11437445230550093045801),(1845,66526627930137),(1846,140753260519605),(1847,141303419330753),(1852,1950072384023330824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1840608449074d 0xd44b8805d00ce 0x2efc66482528183 0x31fc4b885d50d82) (w 0x51c2648ca1018e 0x1612224c575028a 0x2fb228ac20708fe 0x30228cc229092a)) (q (w 0x22743d981d70106 0x1b442b85490a12 0x15bc6ce88bd0892 0x175436388431932) (w 0x209439786fd12e2 0x346c4f2881b0fca 0x2a942dd89990aea 0x195c41187d71032))) (q (q (w 0x262c01a85af134a 0x73c18389b51362 0x43434f89bd1226 0x1e0c43c89b11372) (w 0x73c32b88230fae 0x21e418389b5021a 0x12ac26d85708107 0x34ec04140c18a0a)) (q (w 0x332a224c307136a 0x19843a28cd71992 0x32642b78503163e 0x26942d289990992) (w 0x26f44b885d50892 0x279439787810d3e 0x1f5c06088251032 0x1cc32b88230f3e)))) (q (q (q (w 0xc1c4da80831226 0x26e443c810d039e 0x151433b40839362 0x195c41187d70ae2) (w 0x20c3138501039e 0xd42ef85e10bca 0x26d443c810d1362 0x262a041c9b9060e)) (q (w 0xa42c240c18b92 0x328406386bb08f6 0x15d44b88145028e 0x11cc26f85708893) (w 0x44c0a044738a0a 0x18c2508c8d1c16 0x1e94390844900d2 0x11cc2b78c250e8a))) (q (q (w 0x25c42ea85751a36 0x1f9441286fd039e 0x1f5c40c8aa51036 0xc1c4da86571046) (w 0x1a62de899880c7 0x18c089c5b11349 0x26c412380c100d2 0x18e43c810d0106)) (q (w 0x2f1a034c2b904a5 0xe9a041cbbb0272 0x1cf2086c10f022a 0x273a0a0c9a50912) (w 0x1794037444986ce 0x192426884cf0bc2 0x177c2c7406f937a 0xe6c0b544738bc6))))) (q (q (q (q (w 0xfbc1f2873882d7 0x48401186ba8737 0xd4c699824f04a6 0x200430082b7057a) (w 0x25c42ea87a50e6e 0x2aa23dc72f0eba 0xa04003815500fa 0x5d4031837f099e)) (q (w 0x18c26881a90356 0x1e1408285084a 0x11cc1da84831331 0x40401c803b113a) (w 0x168a01dc06301be 0x13cc26041758c96 0x120e183852888e7 0xf8420989e11179))) (q (q (w 0x34bc520889c8943 0x378a25ac063096a 0xda42dd84b504ba 0x976031812b0636) (w 0x346c55482d902f1 0x17541f88ad3037e 0x2a94412878112e2 0x126c40c89e51932)) (q (w 0x26942dd89990aea 0x195c41187d70b5e 0x12d64d88307136a 0x9740ea8d2f1139) (w 0x208c3eb84b5117a 0x244c18389b50cae 0x55225ac0631362 0x1642d285d3109a)))) (q (q (q (w 0x4ac4e589a50c96 0xc6c031836913b2 0xb646ce871280b3 0x6fc6b48aa905be) (w 0x25c42ea83f115a6 0x141c42b45299932 0x1640d781db0ade 0x12d44c58529117a)) (q (w 0x2794412878100c6 0x195c41187d71032 0x26c418389b5137a 0x5bc3bb40599226) (w 0x227442b801f013e 0x74435c81a90356 0x367440081af0392 0x149c279847b0c02))) (q (q (w 0x35c3458aa90442 0x42c090811b117a 0x5fc5748d2707d6 0x10ac02c8945084a) (w 0x157c4b882850502 0x276441284d1099e 0x208c3eb881913ca 0xc1c4da89bd0cae)) (q (w 0x1ab473640599226 0x26c402c895b1372 0x272c12e898a80b3 0x208c3eb881913b2) (w 0x37344d289b10cae 0x120c031837f0636 0x6a618389b500b2 0x312c68d89cb02f1)))))) (q (q (q (q (q (w 0x2b4c0df8aa90c52 0x25c42ea83f116ee 0x2a944ec88250f02 0x279464c88230fae) (w 0xc1c4da86571032 0x215c28380c084bb 0x6a40d781db0ade 0x26944d8825d117a)) (q (w 0x1f5c18d84831b9a 0x26d44de86571046 0x18c02c837f060e 0x2a7c07888568183) (w 0x6bc0ed84f31b3a 0x2aa400382bd0a4e 0x42c45e80d70d16 0x25145748d2707d6))) (q (q (w 0x17542158c990182 0x133c2af806312e2 0x20644f289d909a2 0x26f432b88230fae) (w 0x1e02c8307136a 0x78c060c1030dcd 0x2eec0858cb10ee6 0xa0402c800712b6)) (q (w 0x1e18389b500c6 0x954189802b1a95 0x10bc21883310672 0x18c09b897103a2) (w 0xecc6128c5280b3 0xb7c64940f192e2 0x16468d80f1103a 0x2094368872f07de)))) (q (q (q (w 0x15d424d89e51932 0x137440c8aa50a32 0x266460c820518ee 0x1f5c2d789a50b76) (w 0x26d44d886571046 0xecc2204059860e 0x2cfc55489cd0662 0x306463b84dd00b2)) (q (w 0x16ec4d28999040a 0x276441286d10b5e 0x26d432b881913ca 0x55a02cc9b1060e) (w 0x1ddc01d80810a62 0x227442b816f013e 0x18c18381c903a2 0x295201dc913125a))) (q (q (w 0x25c42ea83b3184a 0x19844e58b1e813f 0x27c40e82df14aa 0xec2b78d9d0a06) (w 0xf841f781ad0356 0x133c2af89710baa 0x276441286d109a2 0x279464c88230fae)) (q (w 0xc1c4da86571032 0x24b448980591316 0x161201dc9bd000e 0x26645ad8205093e) (w 0x192c2d185a5043e 0x272c3148489134a 0x178c2f086890a4e 0x206c3f288250e5e))))) (q (q (q (q (w 0x195c40c89e513b2 0x262c01d8307136a 0x1c49689bd00b2 0x18c09589b11226) (w 0xb6427781788077 0x35a4294868b1552 0x17541f88ad3037e 0x259a04fcc9912e2)) (q (w 0x76c44e885705ca 0xc1c4da81af03aa 0x11d425540f180c6 0x262c23d80e30a0a) (w 0x3974293805909e6 0x46c110868b1552 0x5fc5748b0107d6 0x3c401d8945071a))) (q (q (w 0x25c4489809f117a 0x1b443ae878100c6 0x20644f289d9104a 0x195c41187d70f3e) (w 0x24b418389b5137a 0x50201dc42b000e 0x17244c585271396 0x16640c89d91362)) (q (w 0x1ae41d982090661 0x1654118871b0dca 0x4843458527057a 0x2ba458083eb0236) (w 0x27644b885d5061e 0x251204fc9e51932 0xec123809f00b2 0x206441286d10eba)))) (q (q (q (w 0xc1c4da89bd0cae 0x27aa01dc007125a 0x192c1ae84af1ada 0xd640288053048a) (w 0x102c09581ad0356 0x1344267828106de 0xa028c06303ba 0xa410281ff01ce)) (q (w 0x25c42ea893b0662 0x195c41286d10eba 0x1661878307136a 0x16204fc6b10005) (w 0x26c202cc3f707e6 0x1641d7845b1cde 0x24b44de803507c2 0x256c03181dd000e))) (q (q (w 0x16bc4d840598076 0x266464585688283 0x38c2d285050406 0x5044c589b108f6) (w 0x149c4d2811b09e6 0x2aa4734834f0442 0xc3c02c8aeb0d16 0x157c4b88051128a)) (q (w 0x20943ae84d1099e 0x27944ec881b0fca 0x195c41187d71032 0x26d4003892d137a) (w 0x244c01d895b060e 0x22740da856e80a3 0x1ab43138abb0a02 0x25141b789b91362))))))) (q (q (q (q (q (q (w 0x178402888bd1212 0x1d7403180350bbe 0x195c41187d7104a 0x24b418389b5137a) (w 0x1e01d895b000e 0x44a01dc5c91361 0xec4c589b11396 0xee32b881913b2)) (q (w 0x1e0038307136a 0x1a0403782411361 0x2141364051800e 0x22740e4857080b3) (w 0x19dc28083db0a8a 0x26c434f86271cae 0xd42ef85e10bca 0x208c3eb892d000e))) (q (q (w 0x26e418389b50cae 0x1af440c406f92b6 0x24b45e5806e8227 0xf9c04f406f800e) (w 0x80c10281ff07c6 0x25c42ea8331086e 0x1b443ae8781061e 0x195440c89d9104a)) (q (w 0x26d40378051128a 0x48435d409f860e 0x5fe6998ab30283 0x5fc57583e30e69) (w 0x80c0ff82d90492 0x25c42ea8331013e 0x1b443ae8819061e 0x1444a28655104a)))) (q (q (q (w 0x27e18389b500de 0x396431384b10a61 0xebc4dc869f1caa 0x256c1c680f1013e) (w 0xc9c01a85df0bc2 0x19544898113117a 0x251418389b500de 0x27e4d8800700a2)) (q (w 0xcc44e5820504c1 0x2f6432d83af134a 0x179425081dd0d4e 0xc3c03180350bc2) (w 0x276441286d10eba 0x244c08988bd1032 0xc1c4da806f0caa 0x26c40038051128a))) (q (q (w 0xd61248aea800f 0x26d401d8007013d 0xafc2cc4007860e 0xc34663403b8572) (w 0x1b443978331049e 0x2bac124833080a3 0x1be28084b680c7 0x2f9428e84a30ad1)) (q (w 0x37619180dc813f 0x1ce2078c30f1c35 0x12472541138402 0x27645dd852702ff) (w 0x6a66d686551032 0x6b6010820704a9 0x8260db811118f9 0x14b2120c02d04a9))))) (q (q (q (q (w 0x97608683a7092a 0x12043c5839b0d15 0xe641ca843684c3 0x137c28f426d8632) (w 0x1cc4406428188fa 0x180a139c5dd04e6 0x9245f08bed09e6 0x1ffc4048c5d18ee)) (q (w 0x326439c428598e2 0x31dc1248be10bb2 0x1b043ff828518ba 0x146416c82df04ba) (w 0xc1e29c880c84bb 0x2f8412782011749 0x974087852a872b 0x20644f28aa513b2))) (q (q (w 0x11fc29184db08c2 0x195440d8a190a4a 0x241398ad884bb 0x15d43d8442593b2) (w 0x99c59384010c52 0x38fc40e83930776 0x30fc2934401839e 0x100412e84418ade)) (q (w 0x27944ec87e50f02 0x82441187d71032 0x1b4291854f08ee 0x1e5441286fd028e) (w 0x1da435c876f021a 0x454230810f0d82 0x149423f81cf18fa 0x97632a881b1432)))) (q (q (q (w 0x27342204401864e 0x45408687950982 0x24440e7854718fa 0x136c23b847f0802) (w 0x2864291852508c2 0x1f5c40c89d91036 0x1812200c6551046 0x176c1394441883e)) (q (w 0x11d61ed8c6c84e7 0x15b427685470f49 0x11ee2b785271b3a 0x120e35d800904e6) (w 0x12860e789d9022a 0x1f5c40c89d90a56 0x25f2257c6551046 0x1194448858508ea))) (q (q (w 0x4dc32684af08c2 0x206c3f2842b064e 0x3b407580df0caa 0x10066b0840101c2) (w 0x102c1ac82d71b79 0x230c1b28c79188a 0x195223ac94b12c2 0xf3c70444af94ea)) (q (w 0x161459c880c8963 0x1f9440c851d0a72 0x223a25ac0df1036 0x133e452888d0756) (w 0x1f5c25884b50ad9 0x11d225ac6551046 0x258446188a303b2 0x3ac09c813b096a)))))) (q (q (q (q (q (w 0x14541408425095e 0x206420083270aea 0x1f9450c88250e5e 0x43c08586551036) (w 0x11d65dd8111022a 0x12be4b18cc512b9 0x26b44a6864b0171 0x12c42578c2b13e6)) (q (w 0x4f46258068896b 0x1a2c2b7866307fa 0x42c25a80698d0a 0x102c05c413d8a8a) (w 0x153c09e44b58c96 0x2094397840109a3 0x44441187d713ca 0x13b435c876f0a46))) (q (q (w 0x11dc23f8a4b09e6 0x45440d8a190a4a 0x149c23a8bbb021e 0x137632a881913b2) (w 0x252c4b084b51185 0x100426e84b59356 0x11d45dd81110216 0x954158823289bb)) (q (w 0x13cc09e44df84a2 0x20943978bfb09da 0x149c41187d713ca 0x44432a881913b2) (w 0x30fc2b5413d9776 0x2864200813d1626 0x149c41187d71036 0x1e5409c80eb13b2)))) (q (q (q (w 0x24139876f021a 0x3b435c83271032 0x45423a84dd021e 0x11d425a86551776) (w 0x10045dd810b0222 0x321401c8108827b 0x4345fd403998f6 0x12e025825088eb)) (q (w 0x3ac0fe8dfd0689 0xd94292858501be 0x24e42308465129e 0x4f2232c7e51432) (w 0x195440d84651ac2 0x11fc23a413d8802 0x241c232c5230a4a 0x351462f44dd9222))) (q (q (w 0x124c26e80df01d6 0x102c05c864b121e 0x149c08581111156 0x286420089051776) (w 0x195440c89d91036 0x5ea05cc13d1206 0x35ec05c413d8826 0x2e632a881913b2)) (q (w 0x2fec3428c430d15 0x16546fc896302f7 0xb4128821f0446 0x12342498c37004a) (w 0x42c4f288250e5e 0x149c2318115021e 0x149426d881913b2 0x195440d8a190a46))))) (q (q (q (q (w 0x22c408b893712b2 0xc62200cbbb0222 0x137c406821104d6 0x35f438d87150a72) (w 0x1b043af80730916 0x45c0868c370d72 0x149c2318115021e 0x254a18cc4db13b2)) (q (w 0x255c18c84790b52 0x100226ec95912aa 0x137408b89370636 0x206c50c85230a4a) (w 0x2064412872f1776 0x1a12200c3270caa 0x13be33e84dd8cbe 0x22344a388fd1299))) (q (q (w 0x73c6394519927e 0x118c2468c370a53 0x2413983188a93 0x118c08a810f022e) (w 0x14a418cc9d90a4e 0x276429383270a92 0x100426d8115021e 0x1cbc37e85230a4a)) (q (w 0x206440d8a19104a 0x15aa200cbbb0caa 0x147c61b852989aa 0x94c13382328a93) (w 0x84626f8d5d0422 0x100407681390905 0x208c3eb80b9064e 0x2eec08a810f022e)))) (q (q (q (w 0x20644ec852708c6 0x10ac0bd44018caa 0x2314622894c82f7 0x120c64a817a8907) (w 0xb5c1e785451412 0x9540d782230b2a 0x940168c7304a2 0x1bf42468493186e)) (q (w 0x45c4f288250e5e 0x2eec0888115021e 0x20644ec852708c6 0x2864291852509b6) (w 0x13420bdc6551036 0x1dc424b8c3f09e6 0x137c390871d0f26 0xc6423c8025005a))) (q (q (w 0x2094397832702f6 0x45c41187d713ca 0x149c5dd8111022a 0x1494215881913b2) (w 0x195440d8a190a46 0xc642468c3682f7 0x149c2318115021e 0x300a18cc4db13b2)) (q (w 0x87c4a588c306ca 0xc64012802d04a2 0xc9c291852502f6 0x206c50c88250e5e) (w 0x2eec08881170216 0x19420bdc6551032 0x2413988230fae 0x1b0438a82110926)))))))) (q (q (q (q (q (q (q (w 0x1cbc23186b90e36 0x27642938327104a 0x4ec08686551032 0x10040bd80ed0272) (w 0x45c087811508c6 0x276405c8bbb0a4e 0x20320bdc6551032 0x1c5410842738cce)) (q (w 0x100635c86c10e36 0x89c2298d5d04a1 0x120e3608a4b0e2a 0x13464a58a091299) (w 0x157e1288d5d04a5 0x15c649f8c7b133d 0x30da2d1c8f9135d 0x51a2e9c025093e))) (q (q (w 0x4542e985d5839e 0x2e45dd8527021e 0x276441286fd120e 0x148c29284db1032) (w 0x5ec32a881b1432 0x178601281468bbf 0x14c1438171034d 0xd6459587bf0586)) (q (w 0xd9462f840b188a 0x45c08889031156 0x1c1e688c90216 0x178e08888ab03b2) (w 0x14ac2f1854f1111 0x243429185df120a 0x276440d8a190172 0x2e60bd86551032)))) (q (q (q (w 0x45409c86bb08f5 0x20644ec8911120e 0x3b432a88230fae 0x14ac0bd80b901c2) (w 0x2e632a881913b2 0xd7c32586491359 0xee413a876682f7 0x44408b806884eb)) (q (w 0x24d4302892e80d3 0x13cc48f840b00d2 0x97423b8929187e 0x2b643ca8bfb0ede) (w 0x1cbc08686b90632 0x208c3eb89e5104a 0x149c2318115021e 0x2474495881913b2))) (q (q (w 0x2eec08888ad022e 0x24cc2a685470a4a 0x195440d8a190a46 0x976356892e80d3) (w 0xb5c20583d508b6 0x6bc0e78255123e 0x1a40338c73005a 0x14942a789331116)) (q (w 0x209439786fd0a46 0x247432a881b1432 0x2eec08888ad022e 0xc66276856e80d3) (w 0x24ac09c810d0982 0x149c231806901da 0x20644ec88230fae 0x2d0a2efcbbb0caa))))) (q (q (q (q (w 0x286461285df08fa 0x2eec03481391036 0x177e32a88230fae 0x12342498bfb0a91) (w 0x1c6c38a85df0422 0x4ec08686b90d82 0x24ac03480ed0272 0x206c50c88250e5e)) (q (w 0x43c08b88230fae 0x149c2318bbb022a 0x1a632a881913b2 0x2b642768e0d09bd) (w 0x1ae42eb8bfb0e36 0x11fc6cb8205021a 0x208c3eb88250e5e 0x2eec08a810f022e))) (q (q (w 0x20644ec852708c6 0x148c2a685470a4a 0x195440d8a1901de 0xf542d189ba8a93) (w 0x226c45d8c9510aa 0x20644f28959136e 0x30dc24584c08b47 0x118c08a810f021a)) (q (w 0xa3415882748bbf 0xce412882550622 0x168c2ef802d166e 0x174c0a381cf039a) (w 0x14942a3854d0a92 0x1a458180ef0a46 0x43c08a811108c6 0x1cbc37e8bbb0a4e)))) (q (q (q (w 0x206c50c88250da2 0x2e432a881913b2 0xecc105833880d3 0x1a2c29c84728a93) (w 0x1b04239c39b0d12 0x178e2178b3e8b47 0xee22f2c1cf08f5 0x198c1fe892304ce)) (q (w 0x1896342868b0c56 0x189448d86051229 0x13cc2f289050816 0x2fec3b78769121e) (w 0x1ae436086bb15b2 0x1f5c4f2847f021a 0x151c29284db1046 0x20644ec85271606))) (q (q (w 0x206c50c85231232 0x240c08a810f0caa 0x2eec08888ab022e 0x241c488890101de) (w 0xff22f2c0690172 0x13cc15f84c10eea 0x27cc48d8685167e 0x24143158311075e)) (q (w 0xb40e78b370672 0x17942e985df028e 0x45c08781150222 0x151c5dd85271232) (w 0x148c292854509b6 0x2404483891101de 0x28644ec89e500d2 0x206c40c86fd0da2)))))) (q (q (q (q (q (w 0x1a605c8655104a 0x93a05cc4c90735 0x332411982bf8402 0x11ce64c872108e6) (w 0x1b041d3828504d9 0x2a942ba880d019a 0xae41dd843684db 0x93c119826f04ce)) (q (w 0x15fc26f807505ca 0x20343b187230db6 0x125c066878f0f2a 0x1246d6826d1496) (w 0x31dc1248be084db 0x2faa1ddcc550c06 0xda418d817b03ee 0x1f820bdc88d000e))) (q (q (w 0xf34591449780fe 0x8422efc37b0206 0x1ccc3d287110e3a 0x40c1b48a968bcb) (w 0x20341a4855e8c4b 0x1c4439182108ca3 0x1792358c5770ebe 0x334358880d0a72)) (q (w 0x14e432845e58802 0x2aba328c75f0e2a 0xb412846b186d2 0x174c2468227186e) (w 0x11e42458e2e8d7b 0x1c6438b82108d97 0x84624087850f1a 0x1b2c1d386c10ca1)))) (q (q (q (w 0x46c35e85d308f2 0x168a328c4db0092 0x187435945a3874e 0xf6c2a28e3b14f2) (w 0x1b9643f854f10be 0x1e4466485950729 0x197c34284f30e8a 0x19343408c990dca)) (q (w 0x1c4643685471b5a 0x1c444408cc510f5 0x21a443f885f07b6 0x2a94412872f00d2) (w 0x149c024854513ca 0x2eec32a881913b2 0x189449b47118a9e 0x1a2a389c961111e))) (q (q (w 0x13b4279856f0862 0x1cf664c82d914aa 0x1cfe249822314a9 0x1a2c1f78df70e69) (w 0x94c39f879109e6 0x1c4c64c84c90e7a 0x1ce410082508e83 0x1a2c1fb83f30696)) (q (w 0xe9c3608bfb09e6 0x209439787410236 0x12441187d713ca 0x195440c89d90a4e) (w 0x1d062a785471776 0x1d239ec2df0e79 0x1cfc36d8b271bce 0x15d4249839517f6))))) (q (q (q (q (w 0x1f94412872f1b5a 0x195440c8aa51036 0x1b64239474b8a8e 0x7441f780750db6) (w 0x13b4279856f0d16 0x326439e874b0f22 0x2794412872f0e26 0x149c02488230fae)) (q (w 0x2eec32a881913b2 0x36b43a0854f0a8e 0x1cd41008b7288e7 0x2cc1fb83f30696) (w 0x13b4279856f0d16 0x352c1d386bb17f6 0x36b43a084730236 0x12441187d713ca))) (q (q (w 0x195440c89d90a4e 0x16bc49740b39776 0x94c39f84739252 0x276429384db0992) (w 0x11ca36cc9e51932 0x326439e86d90e96 0x36b4059891f163a 0x1f5c4f288250e5e)) (q (w 0x149c02484db1046 0x2eec32a881913b2 0x11dc23f857d0a8e 0x1e4440383ba8167) (w 0x25321ddc2d90e8a 0x5ea239c8a50c4a 0x11cc34f8ccd14f2 0x251c30a88be82f7)))) (q (q (q (w 0x1b64334817a8db3 0x13b46b48cfd08e6 0x36b41dd8741939a 0x199c1cb8df48e97) (w 0x9b66d6874504da 0x42c389874b0e82 0x199e0248aa513b2 0x12be4b084b1095d)) (q (w 0xd3431482490b05 0x10c421983150742 0xe5c40642499992 0x15fc39c84370e83) (w 0x954110834b0692 0x13242f5824904a6 0x11ec0e88d4b0493 0x1ffc38180cb095e))) (q (q (w 0x46c1d386bb0d82 0x1e046d686671a4e 0x1f94412872f0eba 0x151441187d71036) (w 0x2764293804909b6 0x151c5dd86551032 0x2cc23b847f0a9e 0x27342d78928895f)) (q (w 0x24ba1ddc3bb125e 0x24a46b488ad0882 0x247413689cd09da 0x9b649a893313b2) (w 0x32c0e880750491 0x1ffc381847b0dae 0xe9c35d86b90d82 0xeec1368d270236))))))) (q (q (q (q (q (q (w 0x2cc257891f163a 0x15f423f84770e22 0x1d743c080691b5a 0x206c3f288250e5e) (w 0x136c41187d7154a 0x20644ec85270092 0x153c2a38bbb0caa 0x1bc400081228167)) (q (w 0x13cc124cbfb0f0e 0x1b9432f86851462 0x151c02484db1b5a 0x1792136c68110da) (w 0x11e4245849f0ca2 0x12426d89d91396 0x1cf4569826c8777 0x19342a384db1b5a))) (q (q (w 0x23f443d444190da 0x21fc42f84411102 0x27943c0886910e6 0xeec2a788230fae) (w 0x209439789d90a4e 0x36b45dd86551032 0x9441a5868a8883 0x30dc3c8802d09e6)) (q (w 0x12408d86bd0ba6 0x136c6d68248895f 0x311c3c642498a8e 0x902108c4810422) (w 0x15bc0e88211004a 0x2b4c12489cd09da 0x208c3eb87810e7a 0x151c1dd84af0092)))) (q (q (q (w 0x27944ec852709b6 0x1954412872f1032 0x247a120cdad1776 0x279425782410e26) (w 0xeec2a7854709b6 0x209439789d90a4e 0x36b45dd86551032 0x23f44ae42418882)) (q (w 0x25544b0888f12c6 0xb9428445e5923e 0x940168d6904aa 0x1ccc3c382490f5a) (w 0x19462a384db1b5a 0x11cc30a86251105 0x13b46b48cfd0a32 0x199e2a780490ca2))) (q (q (w 0x26844c985a91359 0x376c53c88968daf 0x269a388c6690d3e 0x1cce4cd898d0b52) (w 0x267c4c885a91355 0x1b5e36b87330e22 0x36b4333811b0d7a 0x153c02484db0a8a)) (q (w 0x27342d489288ccf 0x435e4733924e 0x1ccc3c387910ca2 0x9042f28667124a) (w 0x36b405983bb0882 0x1f5c412872f00d2 0x149c02484db1046 0x2eec32a881913b2))))) (q (q (q (q (w 0x21ea059c54f0a8e 0xd945ff82418d5a 0x30e439c44418afa 0xfcc1fb86290bce) (w 0x13cc345868509de 0x46c1d386c117f6 0x21fc63c844110d6 0x1242a28dad10d2)) (q (w 0x8044b544418a9e 0x16542fe8ba5072a 0x88c1fe43958aea 0x198c1ca8be10d16) (w 0x15d40668119101a 0x2fec3c88775074e 0x151c02489e5154a 0x22345f188988447))) (q (q (w 0x1a2c0d783e10bbe 0x273427684f30ade 0x149c4f2810b0446 0x10ac2a7854513b2) (w 0xafa1cac37b0afa 0xd2c22a873505ae 0x6bc1f083f307ee 0x13b4279856f0d16)) (q (w 0x46c1d386bb17f6 0x279463c837b072a 0x153c4ec85270092 0x207c15084ee857f) (w 0x24a434583e108aa 0x88c1b789cd09e6 0x149c4f2810b123a 0x78c215854513b2)))) (q (q (q (w 0x24cc2a7888b07aa 0xb845b94223800e 0xfdc1a587350402 0x15bc34581d307e6) (w 0x2fec38784ed09e6 0x349c08d83a70d76 0x36b422082bf0446 0x1f94412872f00d2)) (q (w 0x208c3eb89e51036 0x20644ec85270092 0x10ac2a78bbb0caa 0x21fc35b88808447) (w 0x78c2ef42bf90d2 0xd72220c8a3072b 0x22922efc36f081a 0xe561ca88a31412))) (q (q (w 0x24d42f2cdb51115 0xafc1ca86679266 0x15f423f84770446 0x153c26d854500d2) (w 0x102c40f42238166 0x4644e6886110ea 0x42c6d68c370f0e 0x2e3c1ac4395800e)) (q (w 0xe540128251043e 0xd946428b2b03fa 0x21cc43f885f10d6 0x1c085886510d2) (w 0xa841578308872b 0x116422a83fd0d5a 0x6bc1f0839d09de 0x15bc3458685015a)))))) (q (q (q (q (q (w 0x13cc3b68211096a 0x4643c289cd09da 0x42c61b84810f0e 0x149c257842b0092) (w 0x78c44642119b5a 0x1e42184c45506b2 0xf8434584f30b2a 0x94416b821f0612)) (q (w 0x844012802d04aa 0xe540858c7906f6 0x149c0248dad095e 0x102c2fa881e8423) (w 0x13cc456892909de 0x30dc3c38119139a 0x249c29380490216 0x97455d4309800e))) (q (q (w 0x94016825505ae 0x24741ea836f0612 0xe5410889331116 0x1244f28dad095e) (w 0x275a108c9d90a4e 0x10ac26784d10636 0x6bc64f845e84bb 0x13b412a82d70ade)) (q (w 0x174c61b8791005a 0xdec12e811b0d7a 0x1cbc0858dad18f2 0x151441187d7104a) (w 0x2764293804909b6 0x151c5dd86551032 0xafc333842b0a9e 0x2cc11183bb0422)))) (q (q (q (w 0x1cbc5dd80691b5a 0x149c41187d7104a 0x151432a881913b2 0x2ce2a7854709b6) (w 0x7f463185d304a1 0x3344a183430692 0x189408183db061a 0x24ac4db889b101a)) (q (w 0x2cc2ee85db10ee 0x149c26d80490a9e 0x1f944ec85230a4a 0x206c40c872f1432) (w 0x36b432a8bbb104a 0x1c4c43640b380d2 0x88e1d38bfa8423 0x9764e483ab1295))) (q (q (w 0x1162184c00717bd 0xd721cac67b15f2 0xeee318865f1966 0x100c20481f7050d) (w 0x12be003835d06be 0x19fc64785e71969 0x152c2a98e2e89a3 0x84655455381e6)) (q (w 0x8401482548ccf 0x1c4e18d86b08d6f 0x2032399c94b1392 0x2e4a39ec5dd0bb6) (w 0x39044aa81710af2 0x179c0ea8c57031a 0x89c33e88b112ae 0x223c33484b11a4e))))) (q (q (q (q (w 0x23544b189610422 0x149c24480df10da 0x11cc4404579843e 0x21ec34f8a788e97) (w 0x5ea3b1c66910be 0x1b643788711050a 0x1d8c334810b0246 0x1c4c28c417b8e96)) (q (w 0x35a427684d918ae 0x36b43a5876302f6 0x5ee02480c70216 0x42c0bd873310fd) (w 0x13663b1888082f7 0x2aa216dc2db0e69 0x11c42af86cb0696 0x2794412872f08ee))) (q (q (w 0x149c02486c10e2a 0x2eec32a881913b2 0x7fc1d983388a33 0x9542168b3e8abf) (w 0x9401683350672 0x14942af84db0b46 0x7fc14683388b47 0xfd633183f48db3)) (q (w 0x1c4636c8c4b0e69 0x1a2427986610981 0x2c9c2e947138d16 0xcd419c82550c5a) (w 0x1c4c1fd873503fe 0x2aa21fdc3f50e22 0x30dc4ee86cb07e6 0x46c527820503fe)))) (q (q (q (w 0x2094368875d061e 0x2764293804913ca 0x149426d8bbb1032 0x195440d8a190a46) (w 0x20c414c83b88e23 0x203238ac7e50b0e 0x11c43658e450cc2 0x1002399c0e708ee)) (q (w 0x1462200c02b08ee 0x20644ec8527093e 0xa642f545198caa 0x81441583390ec7) (w 0x293c10187108ecf 0x1b4439783fa8e23 0x136c4f287e5104a 0x206c50c85230a4a))) (q (q (w 0x149c02483a70d76 0x2eec32a881913b2 0x149c0248dad146e 0x2eec32a881913b2) (w 0x1da6205845887f7 0x24fc4718de91335 0x123426f476d800e 0xfcc64b476f893e)) (q (w 0xc3c0ff89dc8ee3 0xcd418983fa8ee7 0x2094368820508fe 0x195440d8a190a4a) (w 0x1dce10287728eef 0x137c39f854b0771 0x1cd435f871d0ec2 0x95418882b10db2))))))))) (q (q (q (q (q (q (q (q (w 0x9419a833904a2 0x2094368872f0406 0x20644ec85270092 0x148c29284db1776) (w 0x1afe32a881b1432 0x195441286d10e21 0x3cc0da8a368e23 0x1e0e0638dad168e)) (q (w 0x21aa108c211123d 0x137a3c7c86918f6 0x1bb439b871f139a 0x1c7426f46e98dd2) (w 0x1bb612887350e7e 0x1a2c38fc1930add 0x27344e5859518b2 0x1c4c276871e8e7f))) (q (q (w 0x1c6c39187370e3f 0x1bb4170873f09be 0x1534374812307ea 0x94428f8c231896) (w 0x8401580290d6e 0x1cbc6d687830352 0x1f5c40d8a19104a 0x1244f28c951046)) (q (w 0x193c40c89d90a4e 0x1422374cbbb018e 0x146439fc4ed09aa 0x1ecc28f8569038e) (w 0x392c1d3854f168e 0x1f5c40d8a191b5a 0x1244f28c951046 0x193c40c89d90a4e)))) (q (q (q (w 0x14663748bbb018e 0x13cc3a28807056d 0xd2c113854d0d16 0x1adc128851f1846) (w 0x1464010802b0052 0x1a46d680b30dd2 0x2864412872f1776 0x32544ec85271036)) (q (w 0xade327881913ca 0x14664e689cb0f0d 0x1ade33183930d11 0x94c1cd82bd0d15) (w 0x1dac24f8c4b0772 0x2fec3c8874514aa 0x1adc2a68547192a 0x122c13080048dd3))) (q (q (w 0x146435b86e909e6 0x7fc1fd83130666 0x1b443978dad0406 0x27642938049104a) (w 0x151c2928b031776 0x286429187770a9a 0x20644f28c951036 0x1afc1fd40058c9e)) (q (w 0x1419a83130b46 0x1b443978dad0a46 0x325440d8a19104a 0x2764293804913ca) (w 0x165dd864f1032 0x32542a6871f17f5 0x64c26a871284c3 0x147c2b6856907f7))))) (q (q (q (q (w 0x39c6dd8a3704c2 0x28646d6800501ee 0x325441187d71036 0x2764293804913ca) (w 0x165dd864f1032 0xd2c1dc828d049d 0x13cc30045a387d6 0x39a4575868b0442)) (q (w 0x1dc43b983310b46 0x36ec35d88090eca 0xc3c08d871101ee 0x36b415b8b03000a) (w 0x1b44397875d00d2 0x325440d8a19104a 0x2764293804913ca 0x165dd864f1032))) (q (q (w 0x1cd466483ed086d 0x14e440683110652 0x30dc24686cb0f42 0x81451b86bb0d82) (w 0x12426d8dad0406 0x1dbc6a58254856f 0x1cd438d8cc905ba 0x28dc35d86b90d82)) (q (w 0x48a1f6c0491b5a 0x1b0c25e853b05c6 0x10b421986ed0dbe 0x9541588cc905ca) (w 0xc441f6802504a2 0x157c15b83350672 0xade02484db1b5a 0x122c24687450f41)))) (q (q (q (w 0xb8c3a2827285c7 0x19241b142738916 0x22341ea893685cb 0x34dc20688d487db) (w 0x10b6003864916aa 0x1c20688d5082d 0xb6a361c2e50d7f 0x352c12842db85c2)) (q (w 0x1aec39a82db0562 0x352c26f46df9b5a 0x123424f84008dd3 0x2034195881c8803) (w 0x93c6a585930376 0x6620ddcdad04aa 0x66215cc2b90576 0xae412782b50566))) (q (q (w 0x93a15ac70d0e5e 0xae66d68bbf0dbe 0x123426087230465 0x1e8418342bb8916) (w 0x149410284db0d96 0xc3c39e8a4f0a46 0x88439a4307891a 0x136c61b4593849e)) (q (w 0x1f2a36fc5230a4a 0x1162388c539072e 0x19d42c7471f87aa 0x3dc1018a4e8ceb) (w 0x2b2418386de8ecb 0x164a183c7650d82 0xcc41d983b11992 0x180c0b44593861e)))))) (q (q (q (q (q (w 0x180e1d388091496 0x1dbe1a6839d1019 0x180e5258c710c05 0x1cd23b8cc9b1255) (w 0x2a9430147778402 0xec439e82728c07 0x15a42a38d2b0652 0x127423882551ad2)) (q (w 0x149c0248dad093e 0x37ac4d7478793b2 0x1e4e4dd8997136e 0x15143d3cdbb17f6) (w 0x36b43c3851f0a4a 0x286441286d10e5e 0x12441187d71036 0x2764293848b1776))) (q (q (w 0x9ca3c3c6551032 0x1b2c15d831304de 0x191c2ef42bb88e2 0x25644d18943061a) (w 0xaec43b89bb0e7a 0x1cf436542bb9b5a 0x36b415d830f0236 0xaee23880490216)) (q (w 0x94c15d85470ad1 0x2094397849f093a 0x2eec29388230fae 0x195440c89d91396) (w 0x36d44db42bb8f0e 0x127e4dd889b12b2 0x14942a28dbb17f6 0x36b43c382bb0a3e)))) (q (q (q (w 0x12440d8a191606 0x2764293848b1776 0x34aa15dc6551032 0x12746b4856f0866) (w 0x14923c3c0491b5a 0x36b42a287870f4e 0x147a3c3c48b0092 0x1e1e3c387a783d6)) (q (w 0xc4c13987410665 0x250a3d6c2e30d96 0xc3418786470bbe 0x26ec39e89591346) (w 0x1eb429247b190ee 0x151c2a68bfb1b76 0x1ec43d387ad8916 0x42c6d682bb0f0e))) (q (q (w 0x208c3eb88250da2 0x149c024881b1432 0x20644ec89cb1776 0x15dc3d542bb8caa) (w 0x1e143c483b1085e 0x13cc24083330ade 0x418989cd09da 0x1cbc3c082b70ca2)) (q (w 0x1f5c41286d10e1a 0x276429380491046 0x151c5dd86551032 0xc1a15bc51d0a9a) (w 0xada183c0490236 0x2eec6d683070f26 0x206c50c88250da2 0x195440c89d90a4e))))) (q (q (q (q (w 0xade28e85450576 0xc1e61b85d31a59 0x1cf440685190f41 0x7fc3b583b9072e) (w 0xccc19a878d0f16 0x276400083130902 0x250c20682e48003 0xac437689bb12b2)) (q (w 0x9441868311043e 0x80c3b286d9066a 0x461b85d3060e 0x42c6d6851d056e) (w 0x2c0c41286d10e5e 0x149c024881b1432 0x2eec32a881913b2 0x62a685470576))) (q (q (w 0x94c197834b086d 0x74451b8d4b0b26 0x1cbc3c0847b037e 0x208c3eb88250da2) (w 0x31c07b86c10d76 0x276429380491b5a 0xade5dd86551032 0xc3c19681bb146d)) (q (w 0x177425f873d1496 0x20943978dad056e 0x20644ec85270092 0x3dc5dd80c70caa) (w 0xcc401a8a368377 0xc441d881bf0862 0x1b0435d8cc908f6 0x1246d680c701ee)))) (q (q (q (w 0x2eec0dd87930a4e 0x276441286d10eba 0xaec41187d71032 0x286400085250a8a) (w 0x8ca01ac6551036 0xcb40b6824f056a 0x6620ddc72f0622 0x20343e5839f073a)) (q (w 0x1eaa0ddc70d0376 0x954119832d04de 0x64c0de8d4b04a6 0x243978a370376) (w 0x1ae438d86bb0e06 0x235a0c9cdad018e 0x2bac048824b016e 0x1c441ce826b0662))) (q (q (w 0xc3c08f880d0f96 0x13cc27a87a10326 0x1b443ae89cd09da 0x1c3c36e86c10dc6) (w 0x149c02480c70d76 0x1ba2048cdad13b2 0x1aec188832d05b6 0x64e6d686b90e36)) (q (w 0x9bc0cc81bd05cd 0x1f2c1cf839d04d6 0x1d0c51b8193101a 0x31c36087a10d76) (w 0xe7403141939b5a 0xc3c40687cb0e22 0x13d404887a10326 0xd424f8bfb139a))))))) (q (q (q (q (q (q (w 0x31c07b8dbb0d82 0x151c2a680010a4a 0x1cbc3ae8dad0a8a 0x1f5c41286d10e1a) (w 0x206c50c8b031046 0x20644ec85270092 0x615d8bbb0caa 0xd64aa876d10e5)) (q (w 0x3dc61b84d50ad1 0x4291851f018e 0x286441187d71b5a 0x276429380491036) (w 0xaec5dd86551032 0x24ba000c069000a 0x24d449389331bd6 0x20341cb8e3680c7))) (q (q (w 0x9cc17187450ace 0x1b5c39e848b0956 0x18c0bd8349044e 0x9541288527043e) (w 0x2764552879f0fae 0xa43c0872f0fca 0x206c40c88230042 0x194c5dd81a9104a)) (q (w 0x151400280691b5a 0x14742a7854d0a8e 0x228a048c0010166 0xdec22f8bb703c6) (w 0x18c2bc8c79057e 0x206c3f28a19193e 0xb5c128881913b2 0x2094397802904aa)))) (q (q (q (w 0x1a40d480210caa 0x24400080b30a3a 0x246002854f0a8a 0x28dc61b81b50a51) (w 0xac0638dad0802 0x71c6a5417b8092 0x12e426a84830ad6 0x5ec0f58dad186e)) (q (w 0x149c01580490352 0x28644ec87d70a3e 0x206441180c70e5e 0x19545dd88251036) (w 0x24400080b300d2 0x246267888a8003 0x147c293802b02fd 0x206c40c8a1913b2))) (q (q (w 0x5ee6d6864f1776 0x25320bfcbc9128d 0x1e0a0c9c93518f6 0x27643eb85270092) (w 0x193c5dd88191046 0x6ee3ff8766836b 0x153423f8313074e 0x36b42918525066a)) (q (w 0x6fc51b41eb840a 0x1cbc2c9847b04d7 0x208c3eb88250da2 0x149c02486c10d76) (w 0x2eec32a881913b2 0x1d8c418426f9b5a 0x1ffc2a6851d105e 0x1240f58dad1b76))))) (q (q (q (q (w 0x20644ec85271776 0x1f9441286d11432 0x137a139c6551036 0x142142c255050a) (w 0x258c49b86490d7e 0x1b0c1f6867880a3 0x78c46942b58cd2 0x23fc452894d1386)) (q (w 0x252a15bc0071102 0xc3415b86c3056a 0xa6410f833100a2 0x37c457d85e70512) (w 0x15ac61f80b518ee 0x28dc1428d4b037a 0x814368872f0216 0x1ae438d87ff0f2a))) (q (q (w 0x14664f8dad0092 0x257458485af12ad 0x2ac0058098816b 0xa1c0b88a390312) (w 0x233c17d82f111ce 0x22e444c841318d6 0x341a142c0070b5e 0x227c53485550aae)) (q (w 0xade2098604856b 0x21d215dc987116a 0xa1615d82850b5e 0x233c620855516d5) (w 0xad414288a5118a 0x30442d789aa850b 0x2b405a82851382 0x13ac2b581af03a6)))) (q (q (q (w 0xcc45258c3f075e 0x144187811f0cca 0x42c2be8005193e 0x2c0c41187d7154a) (w 0x1c3c6dd879501be 0x39c1378dad0d76 0x2eec02481eb01ee 0x1b4440c89d90a4e)) (q (w 0x1f9463188250e5e 0x147c23e8b13040a 0x206c50c806904e6 0x15ba028c0010caa) (w 0x32c1d083bd0866 0x1dac119811f0696 0x1fdc3ff86ff0e32 0x315462e8c9309da))) (q (q (w 0x15d414782b10092 0x315c128862d0c52 0x8401481ad0a2a 0x151c2a6854f0352) (w 0x2cc00080691b5a 0x20943978bbb00a2 0x208c3eb881b0fca 0x195440c89d90a4e)) (q (w 0x24bc15b88ac816b 0x180c22940cb9252 0x71c2768c3f1a96 0x1e540da856d0ad2) (w 0x147c23f81a9074e 0x1a46d680b51626 0x2cc0638001000a 0x2864412872f00a2)))))) (q (q (q (q (q (w 0x12441187d71036 0x195440c89d90a4e 0x64c4e440019776 0x1460da817a800b) (w 0x294c1d783011819 0x123c36540b38bda 0x10c02540b588e2 0x11c02082508097)) (q (w 0x1fea020c04b0a5a 0x103404940478d76 0x24fc4aa804b8c92 0x64e194880c8127) (w 0x6a60fc81f706b5 0x6b60ff83b70671 0x1a52067c11b019d 0x129a0dac649081a))) (q (q (w 0x1672032c48f00ca 0xdbc5e241eb844e 0x9be09687e08467 0x247448f86690369) (w 0x3942a941b5926a 0x247c35081b484e7 0x46c6104285926a 0x32e065891e851f)) (q (w 0xa1a15bc007080d 0x1c2024287800e 0xb8e00388288577 0xf22172c0071621) (w 0x1c1e242e7800e 0xc0600383c085f7 0x27d2183c0071755 0x1c5404329800e)))) (q (q (q (w 0xe5e0038416865f 0x2e2a1cec0071771 0x1c5fe439f800e 0xede0038adc8743) (w 0x2f6a1dec007181d 0x1c5fa43c1800e 0xf260038bea878b 0x42200c00712a1)) (q (w 0x1c5554011800e 0x101e0038826880b 0x29ea20bc00714cd 0x1c60a4431800e) (w 0x5e00380168867 0x2fda00dc0070035 0x1c6744453800e 0x127e0038ac28907))) (q (q (w 0x33d225fc0070c31 0x1c68a44cf800e 0x13d60038aa689bf 0x104228cc0071a7d) (w 0x1c5824411800e 0x154e0038d368a53 0xaa22b3c0071485 0x1c66d42a9800e)) (q (w 0x15e6003869a8aef 0x2bf20f9c00703e5 0x1c6fd4593800e 0x1e0038e008ba7) (w 0x352c1268c5b05b5 0x1dba126cdad0d76 0x4f449442db862a 0x4f6456891f126a))))) (q (q (q (q (w 0x28da301c3150e81 0x21aa30ccdad018e 0xefc1a2836506f6 0x7f416b824e8ca3) (w 0x1a6e00888148ca7 0x203a35fc3e70e71 0xb4c2bc42338466 0x4f609e893285a7)) (q (w 0x24ca2bcccfb0809 0x9cc2924285850a 0x13a472084848d87 0xf6c0c78cc50cfa) (w 0x6c40746d78cd2 0x1b0408946d98022 0x40c0ea86d68227 0x612380008daf))) (q (q (w 0x1b76000806910cd 0x227a328c2150ca1 0x12da374c95d03b2 0x39ac436408d811a) (w 0x39ac44046ed923e 0xc3c27e46ff926a 0x116238ccdbb09fb 0x5c34d4741856e)) (q (w 0xbd415b469b8036 0x22aa3a1c45908be 0x7d41a0476393c2 0x7dc119476583f2) (w 0x640fc800f002a 0x22bc1f68b168467 0x159a3b5c88d1856 0xd1419f82e3063a)))) (q (q (q (w 0x2972171c3cf19f6 0x159c22e44f589ea 0xf4c1e182b70edb 0x13d23b7c6a10e86) (w 0x13d61e78cfb0d42 0x28d23c1c0df178d 0x104c0f8478583ba 0x5400e88b307aa)) (q (w 0x1e143b78019001e 0x1fe23c3c3850d42 0xd1418f8129042a 0x1e0c3c4c33f0dce) (w 0x246c1c2864d079e 0x159a3c1c1dd0002 0x1e2e22f84590806 0xf0c1d085671305))) (q (q (w 0x344c1de47938f16 0xedc2108da28f43 0x1eae21082868f4f 0x108a3d8c3c51b31) (w 0xef23dfc637063a 0x84c27384851866 0x28bc33d86370f7e 0x19a46d7833f068a)) (q (w 0x67447447b18f62 0xa1c19083ad06b6 0x14b20cec6490b26 0x4340a283a70086) (w 0x1b72296c1cf01c2 0x27423dfc36906ce 0x4bc11a87e105f6 0x285c0d4835b0262)))))))) (q (q (q (q (w 0x4be18d8649083e 0x2fc23e5c60b076d 0x10846d247ed8842 0x200621086968ff7) (w 0xb4e334864905a5 0x207643d80ef125d 0x2c5442f80f510d1 0x249c0778872903f)) (q (w 0x20a65818896904f 0x215e0ea81db1081 0x21e600c800f1165 0x1b5a296c0ed0a59) (w 0x2414458888f1b5e 0x222236bca090962 0x331445f489194fa 0x1b5a44ec3db03aa))) (q (q (w 0x1b5e504888f0206 0x1e9e34f87a71989 0x4be461812f1145 0x1d9459a82d3076d) (w 0xd6a169c31b1b32 0x12141cb84c50472 0x19f467d8213042e 0x2bd457f8cc51c92)) (q (w 0x19a4324831b07b6 0x229e04387ce898b 0x347a457cd891209 0xf5c57288bd872e) (w 0x234e46a86490636 0x36641eb88bd05f5 0x7dc5c1835e87af 0xe5c17d8a5e917b)))) (q (q (q (w 0x8e435848d7883a 0x23a62d5896e8d63 0xa1a477c12d14dd 0x33a17bc2ed05ee) (w 0xb435d828f02d6 0xc3c38c83350a4a 0x1b443ae882309fa 0x1c1c40d8a19104a)) (q (w 0x1e140ea88b0819f 0xccc1d88e1682d7 0x11fc2ba86bb0626 0x255a147ca190a4a) (w 0x1dbc4a549138b56 0x2412491c8d1126e 0x24b648c89030096 0xa2e149828b016d))) (w 0x149c2171c91 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991273),(1,3456759802112509794809503356645026060241616900),(2,9371815265544851341364),(3,190088477691853697432508322324625754178658718478213270),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(23,544758906216522944908151144581),(24,57128534157826009028796549),(26,76472970526553827111780376),(27,6493907013966452818001),(28,76471679358095995268432018),(29,1612345298024652847),(30,108313439436965),(32,1540393803033378823),(34,14093884465204928356383),(35,1643850149081956356),(37,1148557008100139191),(40,4464526426693733384213),(42,33249260523574189116170278),(44,55616823422432118175875205),(45,4016352904779426658705620790739079),(49,990890882524545076),(50,1477220814515675143),(52,11275280409),(55,7969898772232433369169),(61,5030552625516973389041000359534712),(65,66526627766297),(70,65289669010057028514947217),(72,47153641555681391724101660),(73,77078356079876674463203382),(79,479174071467395030832585308140985584361481),(84,51177427936563469212387987540404125700),(89,6247616059698279057990599152410644),(90,32039854962522750940889106),(92,8194826378765837733804833243471880),(93,7674552683927042113669),(95,7674638256168252850309),(96,74960079298658000182648982),(100,10551816850933027086355),(101,77078355863637919235735582),(103,8296488566229305005212578649194524),(107,1697926882668240934),(109,100067639189659),(110,63475357754257671850197139),(113,103367253083034217726754820),(116,69823350890518),(120,30240126844950),(124,163423802254450952530827460612),(134,1842008533156159492),(137,17614319630945720442027993338986151940),(151,631425589151405739210627596316),(154,100066162565253),(158,67102024383988087071866910),(160,14647012062338903851012),(177,2150128559605231334346751075393563),(180,13208364209366676987945),(181,5940558740992907526172),(186,8781690634857772146854),(188,479135186721235511429626296232534945939488),(189,4464526425592611143701),(190,470474342577095557939710771341),(191,77380587633863377756274742),(201,15237560097918792671269),(206,2843685326752553837523755183384177779181625496),(209,67405731727066671241920652),(212,1107989974287311011),(214,11363433064927097757716),(217,74357276694911356073320595),(218,633901772863370411977147334708),(221,1010266677818465261066681393172),(224,10330307299411780313096),(229,2398355975300804935697),(245,13208364209364596613161),(246,20737073181),(247,196269604307017),(248,77378373754336013704224921),(249,631425893670518123384773517474),(253,124804368744580),(260,544971291120312340),(263,10773348923201055662084),(264,7083837984370923372568),(269,810742502202318980),(270,1026915284316102788),(273,32039965665502439132938244),(277,11437445232199360462895),(279,10846928735012546469894),(280,10847144907794660253702),(281,1148524018791555126),(283,55617081744409742328004743),(288,1157564205408387096),(289,69823350890521),(290,1035923583082487942),(292,144296340810882453505826646845673085001734),(294,3456788386828373837507289138230258900228161540),(300,1035925232752582793),(302,9298028307393566195766),(304,8276169010870053581456393493536791),(308,1878070870179274802),(309,1338799982367833505421650808586244),(310,2341838779615017976624580860956223820751415352211282264087),(311,9297983256004196974724),(312,463924642386853910),(313,32039965665502439871258630),(314,32038895677780574146494492),(318,56826647010269317434192541028481966086),(320,1603468391099416653),(322,8191165085933495566388),(323,102266259734690),(325,82209907415528902746030088),(327,312072712520559650177821854663031448751822148651352070),(329,1031427681043259561),(330,4021795574921199894565),(333,130870204740245898366582796),(337,623979815286658158755778363540),(338,810740302977540228),(340,36890539414285154468593473806165786772),(341,9445800424966601416864),(346,5192923328738667850969845393948700),(347,1148524020670759074),(348,3300654586221377625692393813007578311145078788),(349,869299742987010207),(351,869278299422359576),(357,9076626847213997645974),(361,631425892784817697169792639124),(362,131957436235919),(365,15238406774648604123174),(366,1441187618040832017),(369,77078355922229802220986516),(370,77378373727307818400473245),(371,1139514621251829917),(379,1085469776657326242),(381,851279847053607069),(384,869298643609600157),(386,108210298300744259745538086),(387,633883637574137181230851162269),(388,626473526762809314453939830934),(389,22884966473),(396,193519348670496),(402,328801260268584968),(404,633898145016036472503902929055),(407,105015844151461),(428,855785096552431766),(432,2892073),(458,7748514370367727743964420370595967),(459,1148522920622260386),(461,14905541226988472623148),(462,633898145016036472505312231584),(463,77378373745326614956466321),(464,1139516821281816738),(465,1396185707164516383),(466,621503028255454755554388623508),(467,1842008532686258180),(468,74356059178275094828277929),(469,1148524020133961878),(475,1139514621721690274),(477,115461676867485037076070527),(478,633902378211913112409670434975),(479,869298644079460514),(480,5152341163862081262357426180636820),(482,633902378470018916152197423266),(484,77075810226509984157679766),(488,58337681387912967379746973),(491,42374132294023941251523539854007967892),(502,9334903781686459678748),(506,210015244214303),(509,555404296027898789540616756214721566466071),(511,311992928795602618697247981598),(512,77075810226508334890238102),(514,5192923325110599020957758645354656),(515,633883637721715641268445642897),(519,65289115531152180200521864),(520,77078355922229802355146912),(523,5192923314532387405344066262769809),(529,5192928284428498061084938158391454),(530,4605244096116613658790456066933944332945768452),(534,77380661434355418943291456),(536,77380587498732848208527522),(537,869296994543485073),(542,314467902216666120478404116488),(544,623990696688986379089479933980),(547,1396149973036736537),(548,9076653868811761819798),(549,1112492474403037348),(552,1720444884832018511),(553,77078097884015240020369570),(562,841831266974871994550360137748),(563,229254952984596),(564,126457663250566),(565,950348591616016516),(566,869295344739147911),(569,76776124413265903276703772),(570,32039965665502439602839556),(573,14611406761470401724448),(576,11953940561512800755716),(577,633901773896662832675353378978),(578,1080994217999302828),(579,125359158239381),(584,487301963791058876397327476192998517260292),(587,9298064320797154025604),(588,1080995317645164718),(591,631425893670518123384370798754),(592,68628534854004499549369763816892678148),(599,74356059178275094828253334),(600,1139514621720789020),(602,76169005032672344358174750),(605,1513259508011958288),(607,631425893670518123384773476514),(608,15053020595190753755202),(610,631425892711030720874954432669),(612,10920927390935567114248),(613,932334193106534532),(615,1085473625552068770),(616,7221171720672784290419942993207364),(617,119860593524899),(620,76472675473252831396593688),(622,210023566270574),(623,631425893781140035533712720034),(631,115461750888668854173556846),(634,77078356138407532338520233),(638,207261633257479),(645,9150670547930928717944),(650,1603336999258103813),(651,4868288397835182769117675557847176),(652,76473450290564718738555040),(653,14631461010),(656,9335174030108285902912),(660,633898145016018457555637633181),(662,123625283889586434356748309),(670,1878068120997552154),(673,9408830389920510238877),(676,11363649248705133256724),(680,633892100386920383311192031389),(681,77380661434355418943291554),(687,11363487112520941248532),(689,17047478430),(690,1031423831812808851),(691,869296994543542434),(696,8412584591855373287478),(699,344404972012461013918664546596960299360406),(700,5192923325110599038973807294742688),(701,15436906723),(710,7969822190145161560199),(713,631406850801201707510618407062),(715,1612349146651181129),(719,131957436039335),(720,9408979019154983493822),(721,430166095799932278251973865567090727157783),(745,626473526762809309505936179350),(746,1261043631469527048),(751,77078097667812220329992342),(752,10330487447245501399045),(753,14093884465204995448865),(754,77078356043831939894247452),(756,200118431940684),(757,200118431744044),(763,1121500773102297238),(768,1648378493358686254),(769,1860040526267899959),(770,1148557009375518910),(777,1144046262788341934),(778,1148518522441425049),(780,16321605477540953281576964),(786,1139511323186667673),(791,235303676428338),(798,569516195697485668369336287366),(808,3914953240393502581879128329732120),(809,1333162807554023462),(813,9445881521099197178046),(818,7261835529744121302002566739337252),(819,1333088032240345093),(823,1531279403542552601),(824,77078282130749907755303060),(826,76473007717346079250292900),(835,1720444884831576111),(843,1153061708313116862),(844,1035927980457377815),(845,981897982156111924),(849,17249017982),(850,89767428043307229095829545),(856,631404735070314397818827227271),(858,1751936540138848260),(859,210015244230715),(860,1769950938648330244),(861,1787965337157812228),(862,402911438273266020244616838021278964269062),(863,122105418783589787358388268),(864,1823994134176776196),(865,841831266679724090473270452230),(866,463910897484898329),(867,193520221036569),(868,4698054685),(869,2150158270166432550494117516427270),(870,463910897484898326),(871,315286062467817510),(872,3547445),(873,6174588948),(875,5172640913088652849770865545691164),(876,8043708269823003770934),(877,3350793),(878,11275534457),(879,841829452516177347846678298628),(880,3350799),(881,3547409),(882,628949106971148945176570601496),(883,74960079298657999914188948),(884,1080952431925788700),(885,3252503),(886,7084360455808399147072),(887,1153060608666992819),(888,3350807),(891,824258248953766021),(892,1603336999258365988),(893,3514649),(894,3547417),(895,9371756720948719329372),(896,3219739),(899,3350811),(900,3383583),(901,30528070449144919419494422),(902,3547423),(904,1837537925454864445),(905,1010274529158593919472804315198),(906,69292418771807935838989653927132430364),(907,3350821),(908,15091134545641507037205),(910,3252519),(911,77380587377136758250799261),(913,3350823),(916,9076816013242425368754),(917,3481897),(919,3547433),(920,14757656497436332810258),(921,562167573797939605874769175981462533611526),(922,1783483730447679532),(923,14499618272979467206722),(924,1819512527466643500),(925,1842030525603495980),(926,27716837426),(927,12396576848689819590672),(928,633902376256405123706685505696),(929,633902376256405123706484179104),(930,14942340130748496445506),(931,1860053722488070170),(933,76776124413251055037677592),(936,125357747904517),(937,2548009),(939,4686022467965317169190),(942,3547447),(943,224307217989731),(945,93697949837745357125492776),(946,101167217795220),(947,901327954361351796875558461460),(948,77378373745326616365760671),(949,42540427792647504272580475207966507036),(950,633883637795511625312764182688),(951,77078355922229801415622816),(952,990861194435231796),(953,3456788386828252150479121295447848218536230916),(954,3350847),(955,119687567306487366009823269),(958,1396151622304055327),(960,3547457),(961,5152358495324751924018703168905308),(962,869283249036443676),(963,77078355922221554003591196),(964,345768094673091433401948736535037119463550),(965,633883637721715641268915421344),(967,76471679218466258032164888),(968,2150187984958800258232302042628102),(969,633901771793477301443631530144),(971,2810185),(973,2892105),(974,3481929),(975,3514697),(976,5192928283521803781958850932129951),(977,229256362475570),(978,14610298737421724516418),(979,631425893485965129097560735903),(980,1783494729120989230),(981,9408699767386824523935),(982,4605566718693419838840272135452166558056882182),(984,2854842515467517656405081120740561957241954452),(987,1535784104560762918),(989,486444291267829796),(991,101717107974265),(993,77380661434325732129390767),(995,3800344565246635327510),(997,77078356138432821441503394),(998,20737392660),(999,756685010740740136),(1002,3394561237669619433480),(1003,3514721),(1004,1026900988382969956),(1006,900800198816596040),(1007,864771401797632064),(1008,138548264091780),(1010,3416421),(1011,3481957),(1014,77380661434359819607072927),(1016,3481959),(1017,2940998),(1018,2941239),(1020,1143994578694602878),(1021,77380661294709194334920854),(1024,9445881514501053210783),(1025,136354811158648),(1026,131951194325124),(1029,7969822190145161576581),(1030,227057339220018),(1031,819735405523927094),(1032,1035908187637710950),(1033,684627416702812184),(1034,810728206269186100),(1035,657604719426961424),(1038,131953476173845),(1039,98966516727829),(1040,609136019573626447386241253544),(1043,1026919681288339477),(1044,1531349228101337141),(1045,107605761626495690282967060),(1046,7084373967159050666048),(1047,13134568224770857803817),(1048,15385039458423552778281),(1049,3137877),(1050,193518945689617),(1057,8120426521),(1058,51177427936563469212387987541813526534),(1062,68915560935102388437680265),(1067,725166961448943632),(1073,9335174032858675683481),(1079,1117012568181407864),(1084,89620801962014),(1090,77378373745326615895941265),(1096,6198831172421740118044),(1097,9150409303414520447096),(1102,631425892711017197979833671710),(1107,60754721230774898969853992),(1111,9408830369026969960488),(1113,711649014467035166),(1118,74355727132375418643136664),(1123,7969822186296668495881),(1125,1387212592636117028),(1127,1139543210634780829),(1129,42373037056285046759429840202107453468),(1131,5172487397643522999219932435292308),(1132,1396151622304153631),(1133,77380587633869427754893516),(1134,74960189979122442171498644),(1136,1333140808999944228),(1138,1121500773102297223),(1140,8449509604651837218868),(1141,1148557008569901229),(1143,7010591510957722378375),(1144,1148557009912266936),(1146,824258248953725061),(1148,9408924951217557463185),(1150,9408979020804116619421),(1156,1396185707164639263),(1161,1031429879126343744),(1169,77075810221999786654433334),(1174,9408839369072419717160),(1180,1491011),(1181,544968543952085012),(1205,59152694578462176571797440854736879652),(1206,1535741218305245192),(1207,1035937877538168884),(1209,1144039663100477509),(1211,1148557009912176828),(1213,1116972980930379896),(1215,522466313918402277334697787524),(1253,22952075337),(1254,22952075343),(1256,6936804533563372576901),(1257,6383316631413488566420),(1258,1387141674270367769),(1259,869294245831483545),(1260,3383639),(1261,3383607),(1263,17593863946260),(1264,1396149973036736543),(1265,1153061709319864540),(1266,3383679),(1267,69823149563926),(1268,8523276319),(1270,833231906056503320),(1271,833250047998459944),(1272,1720513054888542270),(1273,1148557007965921468),(1275,56631627579465),(1276,77380439996853246471110782),(1277,186933889433620),(1278,571992890830921759),(1279,77076142159802075190575246),(1280,139654688481406),(1281,9445854480806110543944),(1282,141295700869184),(1283,1153061709319733436),(1284,1148557007965921461),(1286,69825095778336),(1287,23018897428),(1288,833250051756556328),(1289,2941271),(1290,9408668240539762811030),(1292,3416405),(1293,2892117),(1294,684613120769458200),(1295,864746108868886568),(1296,905316444035383320),(1297,833250047998476328),(1298,833201119059836952),(1299,188572418834464),(1300,58035228545031332700561431),(1301,187472907206688),(1302,833265441161150488),(1303,1153061709319864508),(1304,1720444884831707191),(1305,572017630178050079),(1307,163424406791147737239764647940),(1308,57429843203460139597349006),(1309,1157562008733728868),(1310,1112492474403037332),(1314,8006697660043565269044),(1315,6825997952931338715164),(1316,77380144655277889508679840),(1317,252563344724350999821138575364),(1318,77380587377128510772732061),(1319,1387138925356941332),(1320,1603349094087557156),(1321,9445872508951536042172),(1323,1153058408301527223),(1324,846777897163399315),(1325,22951878671),(1328,9445872513898734166197),(1329,77380661164109754017243289),(1330,1153060609606778941),(1332,5192923328738667914020240177209492),(1333,544965795038658580),(1334,9408695262688423854230),(1336,71636529450430094686429320),(1337,846777897163571333),(1339,8412562077158187901096),(1340,9445872513898734067869),(1343,833250047327371304),(1345,3416373),(1346,833250050884157480),(1347,833258850064728118),(1348,9445872508949925167261),(1349,2793781),(1350,1535756613347213332),(1351,306273915075067924),(1352,306275014788022292),(1353,2924885),(1354,454917442997878804),(1355,9334881264245931221140),(1356,7010591510958125162646),(1357,3514709),(1358,1153060607593250925),(1360,1585311053662117949),(1361,8120729620),(1362,3383655),(1364,210015244476478),(1366,13490266275),(1367,9408668240540568174742),(1368,1148554808674230456),(1369,3383318),(1370,6174277654),(1371,5368971286),(1372,9371635123209427206198),(1373,77380587377133459179020441),(1374,1121498015665127448),(1375,11437553318590417354790),(1376,1391638675888324644),(1378,65288783422205409042309253),(1381,2547782),(1382,4685936903971114770473),(1383,3449175),(1384,572024227247677462),(1385,1441221704109391903),(1386,360328107061936136),(1387,9445881522749001547998),(1388,6936846558870360396928064763772932),(1389,11363649242107861958661),(1391,3383366),(1392,1603411766250586148),(1393,1387141674270367780),(1395,1031424932129874068),(1397,1396149973036736550),(1398,13134536697924198768681),(1399,28790456400),(1400,3514711),(1403,210023566270526),(1405,10920927384338698674214),(1407,9334881264245931221125),(1408,11437553318590417379366),(1409,22817447965),(1411,6174588960),(1412,1026930679088717888),(1413,22884876320),(1414,1148555905367113890),(1415,315282213841453078),(1417,186923755470921),(1418,98966515687445),(1420,67102393593621030745907350),(1421,10330361346455935041553),(1422,1026930678283411508),(1423,945824577910286286125187735596),(1424,1026930678417629238),(1426,846777897297813668),(1427,1603336999258267693),(1428,1387138925356941337),(1430,1121496924677243028),(1432,1121499673590669445),(1433,9187334333253817720985),(1434,828761849185280148),(1435,1387137825643986969),(1437,1121499673590669476),(1438,9445872477612233072813),(1439,210015244238899),(1440,9334921796642577686697),(1442,628931575443808688153872769175),(1443,23622582301),(1445,1950087779065298969),(1446,414348759582031892),(1447,995384038536683655),(1448,6174277652),(1449,50581897388057),(1450,9445881522749001547966),(1451,1396220891536605206),(1452,100066027872310),(1453,10920927384338228887560),(1454,23623639120),(1455,16912711773),(1456,6936804533563037032601),(1457,67076786536498),(1459,10805280838),(1460,4990042273254063587134293620932776),(1462,22818234460),(1463,74960189938586197033123985),(1464,75263048623324056102576276),(1467,1720444884831707167),(1468,3394507171931082620936),(1469,1080994217999442085),(1470,4685788276936067563551),(1472,115465624213971494951764030),(1473,89620802109591),(1474,819740897712480277),(1475,633901773896608790579537944754),(1476,633901773859715317825550090421),(1478,1144019871287582878),(1480,86871620378757),(1482,186923755315220),(1483,6174195732),(1484,12544812900801583775764),(1485,7084401004151521427520),(1486,3006791),(1487,633901773785923822537653264552),(1488,12544812889798481444884),(1489,614075085788296581294037450872),(1490,314470321470415540720478142508),(1491,1544774809060671496),(1492,463921344053166100),(1494,1535786853340037188),(1495,7221171720671603680784827072421956),(1496,65289410679057909577621637),(1497,27984953364),(1498,1130506872912519316),(1499,102768140539723291307712580),(1501,991254),(1502,38387195256937462955900969),(1503,2150190453584585897409895756611588),(1504,77078245219249011094184093),(1505,614083549154545128489636921413),(1506,9408708773487305965734),(1507,8120926228),(1508,9445872513900143747260),(1510,131954817949767),(1511,463926291855605782),(1512,633901771793477300343650123924),(1513,12101424440460393652241),(1514,1237113),(1515,131953610440727),(1516,77077913200374231879385247),(1518,2080612372),(1520,1612349146651205670),(1522,56498842713674276153869891402828423189),(1523,1080943079768596521),(1524,77378373727311667563593878),(1527,1612345298226061350),(1528,9445881522749001416894),(1532,10330361346455935025169),(1533,1837526928325197890),(1535,633901773084911518939671339176),(1536,1544778657552711688),(1538,65288783485255803959713940),(1539,13134545706772720951337),(1540,8120623135),(1541,138550680207383),(1542,77380587570812985120686244),(1544,138553767559237),(1545,125355601207437),(1549,126043061030288249131016229),(1550,454914145268604936),(1551,7121280982050014674960),(1553,22817759300),(1554,23623065632),(1555,1153060605445120093),(1556,15385134052158273372197),(1557,869299739899117598),(1558,463926293130977321),(1559,633901773896658352168154661036),(1560,32038784983802034472189980),(1561,9408979023553700946079),(1562,1720444884026318879),(1563,247610980104290664207699984388),(1565,981897982156210240),(1567,12027736547755672788998),(1568,1144034165945630846),(1572,22817767491),(1574,93701159728911094554992664),(1575,614076294861681134167680811156),(1576,77380587633867216986079252),(1577,4021795574921199894572),(1580,262470492148165809933201719312),(1582,200118431744049),(1584,9445881522747390484639),(1587,50581226070036),(1588,1153060607526084765),(1591,1612345298024325127),(1593,1261030437799796741),(1594,7261984150550986895125063964065833),(1595,544994935452770340),(1596,106115557138460),(1597,1139516820879220884),(1600,1603340847884836932),(1601,3800484193328966434857),(1602,1139516820879220900),(1603,7121267470700505120894),(1604,141299458506806),(1607,77380587498732848476881044),(1608,4021809092317285990449),(1610,25636626539),(1612,210015244263483),(1614,141304359002176),(1615,17248010304),(1617,1153060609606778989),(1619,14094897809210108141600),(1620,14831321110),(1622,1026940575633997924),(1623,14508622630536774728974344),(1625,210019539738746),(1627,23958618180),(1628,1112492474201571476),(1629,195720251220036),(1630,8153924806871477682217),(1631,9445881522748665594029),(1632,1153058408301519029),(1633,6896281739058151410905390025973766),(1634,1148557009375428796),(1635,9076653868811560337447),(1636,14905446628855839596585),(1638,1148557009375109293),(1639,77378373745326066475860143),(1640,77378373745326066475860127),(1641,414375151082700808),(1642,360328106927718408),(1643,63473212927219888730776961222961381420),(1644,9335169515514481582200),(1646,31133566412661804285370376),(1647,31133566403654604560826376),(1649,13134536697922923634724),(1650,9445872508951535780027),(1651,75264044833085625088704680),(1653,1612349146651205705),(1654,13134545706773056495657),(1655,9335174030109158318237),(1656,1148557009912430780),(1657,9408979012556504359090),(1659,328800158341013512),(1661,103366442524835),(1662,9297726496392966553624),(1663,6936791021115223023769),(1664,633901773527669423647929819301),(1665,228704593248288),(1666,869295895300300828),(1667,131956026753228),(1668,188023401160726),(1669,9335178522162772680869),(1670,633902378359608698477062373582),(1671,77380587633837538762530870),(1672,72845455265533977341075596),(1673,77380661420849022000029855),(1675,136905372672152),(1676,1612345298024800335),(1677,13209454080476299517984),(1678,1765480330611507246),(1679,74355948497810652570968233),(1680,1035913682980986908),(1681,14631461015),(1682,2891897),(1683,22951682079),(1684,9334921797192333541524),(1685,51177164272668075623400114352306708486),(1687,23622852637),(1688,855785096552431639),(1689,170427993604115),(1690,22951878729),(1692,9224480046622554079378),(1694,9445872513900143747292),(1696,1035923583082487945),(1697,6678478043542895001628),(1699,609131788111892360949530787975),(1700,56631023444000),(1702,1946337300),(1703,10133676052),(1704,9335174032858675683512),(1705,2793494),(1706,27716804681),(1707,9335174030109896540343),(1708,4362313748),(1709,6678527591384127406120),(1711,7969822189595405721735),(1712,8120623129),(1713,7121267470700773539880),(1714,53199193144132843315724369),(1715,14831321108),(1716,193519415730207),(1717,131954817769489),(1719,9445854497302610641048),(1720,1860043277731438630),(1722,9445818464107209556049),(1723,9408979025203304448222),(1724,188023401013255),(1726,846783026726185151528656117764),(1727,77379997081326399813779629),(1728,495452590436827158),(1729,1544791303614152742),(1730,454917443333423124),(1731,463926291855605780),(1733,19949305399692064763060228),(1734,486444291670442004),(1736,1603340847884836900),(1737,7121267464103569645718),(1738,188021186420761),(1740,846777347407683732),(1741,4698152989),(1742,23622950944),(1743,306277763567206420),(1744,270245118056046612),(1747,50581226119197),(1748,3456759802610970310560007358970267057571020804),(1750,67),(1751,8449455562006065258644),(1752,9445881521099398504670),(1753,1387144422915194909),(1754,1148557007965921437),(1755,633901773564405265466150592665),(1756,8449478083853298245780),(1757,1842008535035191302),(1759,1607818055877279780),(1760,9187325324955051303060),(1761,4501446939737518915604),(1762,9187347846801680384148),(1763,55616823417926319323906193),(1764,75263602133731558665928852),(1765,2924614),(1766,8523224525002509721750),(1767,15975452360722967052326),(1768,24092926025),(1771,1878068121399910453),(1772,8449437547608159887508),(1773,9445881522748665929948),(1774,136905305170020),(1775,11437553318590417379350),(1776,1387212592770359321),(1777,4624924240484863793642370216673428),(1778,74959193782878819228614776),(1782,252559716987521837668862312452),(1783,881490688558824548731148017732),(1785,65289410679062857581273238),(1788,9408663734191356371094),(1791,58035265456530580094386199),(1793,8523251547150365376678),(1794,3557023773),(1799,65288783422203759506407569),(1800,981897982155882520),(1801,5030572427419408926793447288012816),(1802,9445872506202622533789),(1804,2547734),(1805,30239925518358),(1806,6107168788),(1807,65288783422205408773849223),(1808,34088551882783),(1809,41210449325424029869817061098728341624),(1810,136905774579814),(1811,463926291855622166),(1812,14831239188),(1813,30238717452308),(1814,30238717485081),(1815,262470492037476332790507159556),(1816,14130683397553529765954),(1817,9335047910074916995096),(1818,122105418783589787157012521),(1820,180325209153604),(1822,6247440241682858900109815296753684),(1823,1441187619047604249),(1825,107598382897322867665838101),(1827,35736208482324),(1828,846777347407683748),(1829,163423802254450953630540414980),(1830,2150158270770895451292580360273924),(1841,1112492474403037317),(1842,3800344565246635327519),(1844,11437445230550093045801),(1845,66526627930137),(1852,1950072384023330824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1451e8213095d 0x106c20a8286928b 0x25462d589ac882b 0x24da4adc12f1295) (w 0x2e5a4b3c2e31b32 0xafc43649718216 0x1efc1bc8936857f 0x24741b686ec9307)) (q (w 0x15b24c5c6dd1306 0x2e5a4ccc1af1a4a 0x33ec06f876f1452 0x256a4b3c4b112ce) (w 0xc6c4b3895b9086 0xeac51449679246 0x259c0758b970216 0x24ca4b3c9230636))) (q (q (w 0x259c46686ed0ede 0x266436e898b057e 0x124041826a92cf 0x3124293856d0056) (w 0x28644ec87d70a3e 0x206c40c8823018e 0x259c3278bbb178e 0x24dc262888e8107)) (q (w 0x151436e895b1412 0x1794499426b8a9e 0x153c2a2826b123e 0x247a135c083057e) (w 0x17964c1891d06da 0x217a135c6dd04d6 0x14924adc86b098a 0x14b6296810d0bc2)))) (q (q (q (w 0x21ac43f87bf12b5 0x2fea2f0c6dd10d2 0x256e296856f09da 0x149c23185e1039e) (w 0x1bf450c89d90fae 0x209440d88191046 0x153c135864f1776 0xf42041c0830a8a)) (q (w 0xbd40ce426b85ea 0x676206845705d2 0xf4c40f89710b25 0x19a4350819d07aa) (w 0x21ac432887f081a 0x289443f88650ede 0x1b7400086ed1cd6 0xf540ce45e1864e))) (q (q (w 0x217c33484110d42 0x21ac432886d10fe 0x1e5461f856e833b 0x51c012810d15b2) (w 0x149c08a86cb035e 0xf4445146ed821e 0xc843b785930ace 0x19246158a6d0352)) (q (w 0x255c0168ad887a3 0x2854186823b166e 0x248c1e888b11452 0x4546d685250dda) (w 0x27643eb810b0222 0x2eec37e86d11432 0x209440d88191046 0x1b740ce80ef0caa))))) (q (q (q (q (w 0x17842a6854f0a8e 0x36d44a5419d8106 0x1ba1e8c36d111a 0x1be0a3856f00ba) (w 0x16dc23f8ad912ad 0xf44376c953143e 0x36b42928527016a 0x4540878a1913b2)) (q (w 0x2eec077881b1032 0x15340ce8a250caa 0x17842a285470a9e 0x67604186dd0002) (w 0x18621e8c0f70c31 0x2f1c2b680f7037e 0x149c02488230fae 0x2eec32b881913b2))) (q (q (w 0x1e441478a208bc3 0x36ec551849d10e2 0x15bc23d84ed17f6 0x15342a385271b5a) (w 0x259e2e4887a9247 0x21c24c1c4770f59 0x262e551898312ce 0x178449181bf07a2)) (q (w 0x20943688dad0dba 0x206c50c88230fae 0x20644ec85270092 0x20c0ce8bbb0cae) (w 0x73c4ad8e6a8bc3 0x27643eb85270bc2 0x206441186fd1432 0x2eec6d688251036)))) (q (q (q (w 0x20e041819d0cae 0xf5422d82ff10f5 0x76436e887f0d42 0x21b4581885f10c2) (w 0x1d7450c811f189a 0x1954412881b1776 0x6766b0886d057e 0x148c2b681c902f5)) (q (w 0x153c26c887e82f7 0x2864434817b0a8a 0x358441187d71036 0x1366041819d0caa) (w 0x127441f808d10e1 0x15a423781d10a02 0x193429a851f0ada 0x16dc438408d8912))) (q (q (w 0x2fec4e6848b10ea 0x27641a389390e32 0x1364046898b1032 0x28644ec87d70a4e) (w 0x206441181210da2 0x19545dd88251036 0xd1c49c8d61033a 0xeaa041c6dd0106)) (q (w 0x240c4828bbb0216 0x115a046c0011202 0x192420682ff03e6 0x1460288bc6833b) (w 0x4dc10881e30121 0x7ce12e89328123 0x7ca12ec13700a1 0x2eec08580910ede)))))) (q (q (q (q (q (w 0x9742a782110466 0x4dc0008a25011a 0x228c0ce889e811b 0x17244a94091911a) (w 0x229c298419d893a 0x78c0aa8159009e 0x148c58180df1112 0x206c1ac83231432)) (q (w 0x1954324840d0bbe 0x28943268903120a 0x23720f9c1370002 0x1f5c2b68211835e) (w 0x193c5e3882301be 0x13e42b0425d8c9a 0x164a26ccbf116aa 0x155461d4593872e))) (q (q (w 0x42c12e81f28bbf 0x4dc0008a251776 0x22240f1841083e7 0x232448189051232) (w 0x9aa2f0c137144a 0x228c206859303c6 0x242135c2331296 0x9ac350876f03c6)) (q (w 0x28941198bbb0216 0x24600085e1026e 0x2574119c5f113c5 0x2eec0858593193a) (w 0x2444b0893711aa 0x7cc2a2854f0bc2 0x4dc0008a25011a 0x13ec16380aa811b)))) (q (q (q (w 0x1a9c4ff81ab14c6 0x71c444891502de 0x1fc04388470f9e 0x774209815516de) (w 0x13ec00b80aa8123 0x133c0b889ff0356 0xf54467845b05e2 0x2b448c8c9f122a)) (q (w 0x27bc5818a4703a6 0x1e9448585370122 0x15a427684d5093a 0x276429388c90ada) (w 0x241445581dd0826 0xac35d870f01be 0x4dc6d685230a3e 0x36d444440918c9a))) (q (q (w 0x2442a2854f1232 0x46c0908a190fae 0x2064411810b023e 0x241432a8bbb1036) (w 0x246041808d0002 0x2ae5dd810b04b9 0x1c4440640ad870a 0x1b7c0d5c3a70afe)) (q (w 0x24ec29281f3805a 0x23c0aa80df149e 0x1b4440c8dad0936 0x193c40d8a19104a) (w 0x260c661425d861e 0x2644135c7ad0916 0x228c060893304ba 0x27643c387850a4e))))) (q (q (q (q (w 0x46c09086d11432 0x206c40c810b023e 0x19343278bbb104a 0x2b42a783851b5a) (w 0x2b6041808d0122 0x149c2b4819d12b9 0x28644ec87d70a3e 0x193c40d88191046)) (q (w 0x223c0b580c0833b 0xbdc305862684bb 0x19e427083c7076e 0xb1e33485ef0cee) (w 0x242154c1730551 0x1b5a0cec0ad033a 0x29aa17bc0011812 0xc3c49d852503e6))) (q (q (w 0x195440d8a191032 0x13ee2e4895c83e7 0x149c13589530122 0x1b4440d8a1913b2) (w 0x195427e8819104a 0x153c4b082f7123e 0x36b40ce808d0a8a 0x6aa046c0ad0106)) (q (w 0x149419a833315b6 0x12743d985088123 0x7446dd84d509da 0x2f1c2b4851f02f6) (w 0x206c50c8dad0ada 0x149c02488230fae 0x2eec327881913b2 0x40c46b8448815b)))) (q (q (q (w 0x252c45189330c92 0x5ee53f891911f6 0x240c44486251201 0x29e434f8946833b) (w 0x24920d5c669098a 0x212441a892f0b92 0xbde0ea81e1115a 0x249a119c69f0465)) (q (w 0x11ec35d85f508fe 0x22b40df81190cfa 0x149440a8239142a 0x237406f810101f6) (w 0x23342c983dd05ee 0x36b432681ab123a 0x19a429380490216 0xbde1098e488357))) (q (q (w 0x222c44383c907b2 0x5ec0ce81ab111a 0x3020bdc10b14fe 0x228c49981ab83aa) (w 0xf6608589191816 0x240453c869f1229 0x302224c6691112 0x1e92262c64d113a)) (q (w 0x16dc35d8929139a 0x170c49345e188fe 0x16c449445e18bc2 0x3e401485850aea) (w 0x2c7232bcdad0a3a 0x376c32b85250b92 0x1f9449780630d3e 0x131408d85270092))))))) (q (q (q (q (q (q (w 0x19341a383d90892 0x27642a7817b023e 0x440d8a191032 0x1f5c09b80ad0a8a) (w 0x2eec085864f1046 0x72031c083011a 0x1574008801b002e 0x1a7c16387a70ab6)) (q (w 0x222c441889f110e 0x47c1ec844900c6 0x4326817b068e 0x208c3eb881b1432) (w 0x2eec327881913b2 0x234056854f0a8a 0x2702031c083026e 0x448c89910b92))) (q (q (w 0x1b4440d8a1904d6 0x149c5dd8049104a 0x18c327881913b2 0x4dc6d6808d015a) (w 0xc84663417b8106 0x182c487828717c2 0xe5c2a986050bf2 0x1a7c6ed8233121a)) (q (w 0x240c48a86491192 0x193c40c8aa50216 0x4dc05685451776 0x74423d43d98002) (w 0x3dc5b786bb108e 0x7cc1c6889101be 0xf641a3811f0236 0x42c21580010c9a)))) (q (q (q (w 0xc9c2a788230fae 0x1b4440d8a1904d6 0x149c5dd8049104a 0x18c327881913b2) (w 0x4dc6d6808d015a 0x11ea1ecc17b0106 0x3dc1e886bb037e 0x149c0248dad018e)) (q (w 0x24f42e489468893 0x170c147899a898b 0x15bc23d84ed0f22 0x23bc40246578a4e) (w 0x22fc08080fb083e 0x195c0d781bf11ba 0x193455685930466 0x1e4232bc3731b5a))) (q (q (w 0x15bc23d84ed051e 0x376c427898503a2 0x14c44c68e0f0d3e 0x112426283730cae) (w 0x42c09b8dad0c9a 0xb9a224c5270092 0x25c061818f05d6 0x156c15440c38a26)) (q (w 0x23cc42c80c31a0e 0x1724047810b17ae 0x2240ab40c3868e 0x7440618531109e) (w 0x2fec23d84eb035e 0x37c07b8dbb0d76 0x1934224811b03e6 0x151441187d70216))))) (q (q (q (q (w 0x2864135854d0a8e 0x12441286d11036 0x20644ec85271776 0x23405680630c9e) (w 0x5ec04181371b5a 0x172444f40c387b2 0x153c061817b912a 0x1b4440d8a1904d6)) (q (w 0x149c5dd8049104a 0x18c327881913b2 0x4dc6d6808d015a 0x21aa031c3d90106) (w 0x2abc4684083970a 0x204a046c1f903ee 0x30e42f80ff020e 0x2144288565102d))) (q (q (w 0x252a042c07d0112 0x8e43f041f384de 0x122c05a86c284df 0xb436f42a98a96) (w 0x149429183350122 0xecc105833085d7 0xf6602682648417 0xa1a224c0170db1)) (q (w 0x95c64344c58806 0x42c08888c51b26 0x246c6b0894d1776 0x96c22a42578002) (w 0x30ac12dcd9303b2 0xf540858111118a 0x153c4e488a51776 0x25341b682570dfe)))) (q (q (q (w 0x18c48d88811ac2 0x95e03189630002 0x24d43a5854f00a1 0x11562a788a480a3) (w 0x23140ee87830182 0x42c4e48051023e 0x95c09b864d1776 0x24d44b180011236)) (q (w 0x3814462405180c6 0x258c0f181dd114a 0x159623f8e2e8a27 0x170c4d689a1139a) (w 0x57408c85310b6e 0x124236807d118a 0x3ec29285270ff2 0x229450c89d90202))) (q (q (w 0x153c2a6881b1032 0x26045e3864f0a8e 0x42c28988dd01be 0x246c1c280511776) (w 0x95c03189630002 0x2443d646578c9a 0x276429182eb0a4e 0x206c40c86d11432)) (q (w 0x195427e811b104a 0x37c32b894d061e 0x2eec085851311ba 0x95c1c289810c9a) (w 0x18c4b180011236 0x2fa41d0405180a2 0x14b45fd40918f16 0x2b6212bc1cf0ada)))))) (q (q (q (q (q (w 0x2a5c45242eb804a 0x15da289c0df01d6 0x7f41098c770bce 0xf6c149833d1342) (w 0xc6c6e689ad11fe 0x152c17581468a5b 0x136c29688a50386 0x144c29285230a8a)) (q (w 0xc6c6e689ad1392 0x448d89350f7e 0x18c6b0894d1302 0x1bf45dd81150216) (w 0x276440d8a19104a 0xbae02886551032 0x73c4c1806f1325 0x12244c0864d0a6a))) (q (q (w 0x149423789d90a4e 0x25ca037c88101de 0x144e24d848d12a2 0x1f5c175806f1cd5) (w 0x45437e86d11432 0x209440d88191046 0x18c44086551776 0xc6c6e6406f80a2)) (q (w 0x5540ea88a485d7 0x264c04780ad0a9e 0x1bc09b80011236 0x2eec08f88c50216) (w 0x2b2296c06300a2 0x152e028806f026e 0x22941ed81d50f11 0x14b4245854b04e6)))) (q (q (q (w 0x47c4ec88c50a4e 0x19545dd88190242 0x1bc1bf89810c9a 0x272406f80011236) (w 0x153c2a5427380c6 0x4dc4e482730e96 0x2292139c06300de 0xdfc296854f0206)) (q (w 0x18c000891b00de 0x195440d8a190a46 0x1494293851304e6 0x206c40c8a1913b2) (w 0x4031891b0caa 0x11cc4e4427384e6 0x1bc139854b0a9e 0x16dc4d6427380c6))) (q (q (w 0x246c0568bfb139a 0x1246dd81370002 0x195440c89d90a4e 0x1bc0288bbb1302) (w 0x11ce0318273126a 0x4dc4c0826b0159 0x286441286d100de 0x276429380491036)) (q (w 0x24d45dd86551032 0x264c028806304e6 0x2682037c06308e6 0x124c3d2828f0b86) (w 0x149426d80491302 0x286429185471326 0x1bc41286d11036 0x149c4c985b7135a))))) (q (q (q (q (w 0x2eec32a881913b2 0x246c0288273126a 0x149428980630002 0x28644ec852700de) (w 0x246c32a881b1032 0x240a028c00100c6 0x18e00089011ac6 0x1f3c18f8d291231)) (q (w 0x7740aa808700fe 0x2eec693810b1156 0x20644ec89010dba 0x37c03180010caa) (w 0x21c03f8d5a80c7 0x40c0f1815513ae 0x153c5dd88890216 0x206c50c85230dba))) (q (q (w 0x240403180010caa 0x2d1c44440638002 0x42c0ac81af03c6 0x1b7432685311776) (w 0x432a88230fae 0x350a135c0df00df 0x1b74000806f0a9e 0x2864031826b0a46)) (q (w 0x240432a89ef1036 0x18e00086dd120a 0x1be436878f10fd 0x367408684ed0981) (w 0x4e4076856f184a 0x90422b413988c6 0xc7410985670576 0x21fc1e7833f068a)))) (q (q (q (w 0x28b40378d2710c2 0x4e4432886910da 0x2eec031800101be 0x276429388230fae) (w 0x2502135c64f1032 0x2b6425a8c7b0b6e 0x31e46dc857108fe 0x258454b888e84e7)) (q (w 0x2a5c49e428f926e 0xa3c13988951322 0x9ce085806f0222 0x170c4a0827d127d) (w 0x11ce435828f8b6e 0x15dc2ba81fd15c1 0x21d44398c851682 0xbac432887f10be))) (q (q (w 0x267a289cc790526 0x12da25ac4b504fa 0x1ab424284e304be 0x32145a08a610cfa) (w 0xeec2898111096a 0x31e4239831b0526 0x1f945dd810b00a2 0x20644f289d91036)) (q (w 0x21b212fc46f0c9e 0x412f84738dda 0x97e327881913b2 0x3fc45a846d0fb9) (w 0x264449e811115fe 0x97c4388953112a 0x118c326853504e6 0x276429380490912)))))))) (q (q (q (q (q (q (q (w 0x149426d8bbb1032 0x148c2a785470a8a 0x193c40d8a1904d6 0x21aa12fc0630bca) (w 0x11e46be886d0a26 0x2eec085825f1a6a 0x276429384630fca 0x151429284db1032)) (q (w 0x9ac291854f0a8e 0x1794327881b1432 0x102c12d425f80c6 0x247408883d5115a) (w 0x247c43489331116 0x42c03185e504be 0x9ac291854f1776 0x96e327881b1432))) (q (q (w 0x31e40ec82410729 0x21fc42f8861145a 0x3584693886910da 0x148c2a2854f04b6) (w 0x28644ec89e504d6 0x4327881b1032 0x2ed4530424180a2 0x2a4c2c1425b879e)) (q (w 0x9ae336828684bf 0x117c139c2f50575 0x20d40bd41f183e2 0x208c3c288410fae) (w 0x79c055864f0a9e 0x102426242f583c6 0x27bc17a8062896b 0x227a17ac2410002)))) (q (q (q (w 0x30445183950d5a 0x20640858c7913ca 0x193c5dd85450a9e 0xbd4028864d0156) (w 0x18c120800113de 0x42c08f825c8183 0x19340558bbb0a9e 0x2aa12ecd99126e)) (q (w 0x97425882f58a9e 0x40c17a888e84bb 0x27bc031896104ba 0x30606080010482) (w 0x27bc0f182f51115 0x237212ec91f0002 0x44f7864d17aa 0x18c12080c104ba))) (q (q (w 0x233428c892e872b 0x247408d85e08963 0x1f40ae85310962 0x276440a8525007e) (w 0x42c08080fb1432 0x151c445881b1032 0xbd43278bbb0a9a 0x44f7864d0156)) (q (w 0x90412e891f1b5a 0xe5406f893300c6 0xaf411840638182 0x30623c8e4c8157) (w 0x165415e87230461 0xfac34580d70e26 0x2b42a68919033a 0x208c3eb89e51a5e))))) (q (q (q (q (w 0x1b74000890700d2 0x20644ec85270092 0x1440318bbb0c9e 0x1c8c4048600833b) (w 0x13cc2ca82bd0462 0x41f5868b01ae 0x2764293804913ca 0x1445dd864f1032)) (q (w 0x26ac54b889881af 0x267c54b88968463 0x130423e8a208483 0xac06083a710e2) (w 0x21d42d5887284bb 0x99414f841485eb 0xa4c03e88ef0472 0x23ec4cf87e1042e))) (q (q (w 0x84c20a439586fe 0x1f641db88ef1c92 0x41407e837f11c6 0x16f447983b68963) (w 0x4141ca84b10526 0x106c54c439581fa 0xe561bf812b072a 0x8e41db82c504c9)) (q (w 0x85c149807d11de 0x230c45488b71166 0x41407e837f072a 0x2ddc5288084842f) (w 0xa466a81230a0e 0x1bc40ad81af0042 0x14c446e8e4b0a3a 0x31c69780ad17f6)))) (q (q (q (w 0x279440d87e50c9a 0x118c08588230fae 0x4dc5dd85270092 0x34d424d819d06fe) (w 0x18c327881913b2 0x8442b7408580a2 0x19340428525093a 0x208c3eb881b1432)) (q (w 0x193c40c89d90a4e 0x6741bf8bbb0216 0x35a410b888c810b 0x149423b849d1a5e) (w 0x286404280df0206 0x149c41187d71036 0x18c327881913b2 0x90449f4085833a))) (q (q (w 0x84621d83af1b5e 0x18a40cc85850162 0x2ddc1f8816d0a12 0x1cdc09187070f5e) (w 0x11ec27686eb17f6 0x14740d780290ade 0x15342a388dd1c96 0x19340638d2f015a)) (q (w 0x1f94412870d0f02 0x326441187d71036 0x124231810b13ca 0x193c40c89d90a4e) (w 0x4dc02880631776 0x2b6042819d06fe 0x2e940bc8b270875 0x85e2ba868b0bfa)))))) (q (q (q (q (q (w 0xfbc341822f17c1 0x3342ba87a3042e 0x136c3f281230492 0x5e410840cd8a8e) (w 0xfc434582170bfa 0x1bac38e8791019a 0x6bc2b7847b09da 0x136c697854711ba)) (q (w 0x19340568bc70a4a 0x286441287810002 0x1f5c552881b0fca 0x42c4f28c991046) (w 0x2764293804908c6 0x18c5dd864f1032 0x6741bf813700a2 0x34bc0bd40ad810a))) (q (q (w 0x1f5c04280ad0206 0x18c327819d1046 0x21d43df82ea810b 0x123412b80ad90d6) (w 0x286441187d70216 0x2eec41286fd1036 0x276469a852708c6 0x9a2066c64f1032)) (q (w 0x3340ce41798ebe 0xa02066c08500c6 0x5ee3f28a190aea 0x217c43f87bf152d) (w 0x37c697813910d6 0x1f5c40d8a190a4a 0x27642938bbb1046 0x214031864f1032)))) (q (q (q (w 0x1984249825c8423 0x27944218b77015a 0x118c028864f1032 0x2b43638618815b) (w 0x1f5c063802b0a3a 0x124085819d1046 0x193c40c89d90a4e 0x84404280631776)) (q (w 0x2b62508a368057 0x9423f85d504d9 0xeea0cec42b0c9a 0x21ac18d86e50f7e) (w 0x42c4f2842b0d02 0x193432788191776 0x43c0ce80ac845f 0xac5e3822f1086))) (q (q (w 0x1bf404280cd0422 0x208c3eb89e5104a 0x2764293804908c6 0x18c5dd864f1032) (w 0xae03180d700a2 0x16141f086290d11 0x8ec493802906b2 0xaa44b788e91c96)) (q (w 0x24844f287e50936 0x42c015891d1202 0x20644ec85270092 0x286429280c70a3e) (w 0x1445dd864f1036 0x2160008a7f026e 0xa2414d83af000d 0x17a45d280b1124e))))) (q (q (q (q (w 0xfc43458199042e 0x1ff40b681231092 0x1bc40f08029004e 0x222c72587450e0e) (w 0x15342a38bfb0ade 0x24a40d789cd1a5e 0x249404785b702aa 0x193409b8a7f010a)) (q (w 0x1c343c0842b0d02 0x208c3eb87e5104a 0x233400089011242 0x42c4f28c99123a) (w 0x20644ec85270092 0x2eec29280c701be 0x206c50c851f0a8a 0x18c49980510c9e))) (q (q (w 0x4e443440078056 0x206c50c8525000e 0x149c01588230fae 0x2eec327881913b2) (w 0x9e4748b1c800f 0x149c01385c9125d 0x2404327881913b2 0x1e01580070002)) (q (w 0x149c12b81cf0631 0x18c06b8006804f 0xae3438436800f 0x149a031c3a108b1) (w 0xf543b44085974e 0x7e46e688e6811f 0x2c62468084815b 0x12451b83a704c1)))) (q (q (q (w 0x149c07780e701ee 0x27644f287d70a4a 0x206c40c88231432 0x1443278dad1776) (w 0x244c5cc40cd800e 0x7dc6c988788247 0x83c19a4015802a 0x28dc38b83b30626)) (q (w 0x46b48bfb1a56 0x1b4428e8461000e 0x12441187d7104a 0x34d423b84791776) (w 0x20644ec8527093a 0x2d7428c419d8c9e 0x16ac4084211815a 0x202c0ae807d0fb2))) (q (q (w 0x4dc51b8785018a 0x2d408c810b06e6 0x67409185470a9e 0x11e423b848d0a62) (w 0x1474230864d0936 0x206c50c8137019a 0x20644ec85270092 0x1a2a091cbbb0c9e)) (q (w 0x34aa117c39b174a 0x1d1411783b3008a 0x12424984db08c2 0x18ac5508332808b) (w 0x13b427986850d16 0x32642a380450f22 0x8be26d851d08c2 0x261a120c049026e))))))) (q (q (q (q (q (q (w 0x1462124c98d0b62 0x269c12bc89903c6 0x9242db89571356 0x36da056c373015a) (w 0x26444c688950d5a 0xa245d2424992a6 0x10241fa868b050e 0x23bc45f83e10806)) (q (w 0x40407d880508da 0x172444f81e311ba 0x13ec2a38373155a 0x118432680ad0492) (w 0x42c581837309b6 0x1f5c29381230482 0x1b4450c89d913ca 0x209440d88191046))) (q (q (w 0x1c028864f1776 0xa9c14340ad819a 0x151c6be82f48247 0x11dc2938d35091a) (w 0x90626d846108f2 0x15bc345842f1a55 0x1e4427684f31ad2 0x32642a38027008a)) (q (w 0x149c02484db08c2 0xb9445a40278a56 0xbfc356836d002a 0x22544c689530222) (w 0x11608588711322 0x26ac4d384ed0421 0x11ca108c79112ae 0x14ac293804908c2)))) (q (q (q (w 0x2cfc01d83fc84bb 0xb459b862d0622 0x1dd44b3811115b2 0x16dc108849317f6) (w 0x114024810b08c2 0x14ac29385470a9e 0x28644f28027154a 0x1f5c12086d11036)) (q (w 0x1bf440c89d91046 0x2b40288655104a 0xdb400380cd09b6 0x151c26d800104ba) (w 0x286441187d7004e 0x209437e86d11036 0x27944ec80cd0482 0x2b400386551032))) (q (q (w 0x387c407402780a2 0xfb406281e3005e 0x153c29380b5111a 0x24dc29889d90a8e) (w 0x67440c810b1446 0x193424d864f1776 0x33423085450002 0x11609b80271296)) (q (w 0x251a056c049045d 0x24dc4a58c891b6e 0x1f5c29380ad1446 0x208c36889d913ca) (w 0x2eec44688251032 0x4dc022854f0c9e 0x33400380510002 0xa3c49e4045804e))))) (q (q (q (q (w 0x4542938547016a 0x20645dd89d9021e 0x9c022886b0caa 0x9e066846109b6) (w 0x1c4c31581950e8d 0x11c469a87330182 0x36ec4f280e70a3e 0x148c4ec85270092)) (q (w 0x15a40de873e808b 0xf443d980450ada 0x147c29380491b76 0x208c50c89d90fae) (w 0x2eec5e3881b1032 0x39ac6d680510c9e 0x83a013c007004e 0x1c5c19a83330522))) (q (q (w 0x11dc05a8bfb0626 0x14742a38d3508f2 0x78c28c8914808b 0x11405689051446) (w 0x1a402880cd1232 0x240c36e88c9120e 0x1f5c4f288250da2 0x20644ec85271046)) (q (w 0x286458188891776 0x9c00386551036 0xfec1e840458002 0x148c2b685691b76) (w 0x1c02880450a3e 0x206c50c890700d2 0x12441187d713ca 0x195440c89d90a4e)))) (q (q (q (w 0x9e00080271776 0x11657580ab0d15 0x11dc06083a702f1 0xfdc389406988f2) (w 0xa441d386bb0e6a 0x1e92055c6b7005a 0x2fec2a68547019e 0x24e427e8d350552)) (q (w 0x242440d8a19068e 0x149c02888250eba 0x46c32a881913b2 0x2b601380071776) (w 0xcd419984db0155 0xd1c49c830f0a4a 0xa5c14680b68157 0x2dc1458330816f))) (q (q (w 0xfcc2b7873503a6 0x1c4c2768a5b07ee 0x24e4187854d17f6 0x1dc3878527068e) (w 0x1c6435d86b50daa 0x2b405580f501ee 0x149c06b8bbb0236 0x24e427e80011ac2)) (q (w 0x286437186d1068e 0x20644f289d91036 0x1d7448488230fae 0x1c0288655104a) (w 0x15d41344077804e 0x135461f84810982 0x149c399856909da 0x3dc38c878d0f2a)))))) (q (q (q (q (q (w 0xc3c03b851f0a46 0x28641a3893909fa 0x1f5c40c89d91036 0x1c02886551046) (w 0x27943424007804e 0x17642ee864f1032 0x16644d14027800e 0x176c2ec821f0476)) (q (w 0x42c552835f00a3 0x24443278bbb1032 0x1efc03bc001000e 0x24ac4a186490636) (w 0x9e00380271376 0x268c23b85ab132d 0x24442ed85d90b2e 0x3762055c001000e))) (q (q (w 0x32ec292899701be 0x268c2db8988815b 0xd2405685990156 0x1f943d18aa5061a) (w 0x2eec40d88191432 0x176c2ec85dd0c9e 0x9c6b0887706fe 0x400389111256)) (q (w 0x1dc32489ba804f 0x20644f285d90d0a 0x1e8c1878943061a 0x176c2ee864f1036) (w 0x26ea03bc007004e 0x2eec342810b1bf2 0x256407782091176 0x1dc542836d10ee)))) (q (q (q (w 0xc34187894300a2 0x20643d18aa513ca 0x17642ee864f1036 0x400389110bb6) (w 0xba41804001804e 0x1e0f1878b060e 0x7d44668b2d11ed 0xbec20a8d1e804f)) (q (w 0xc6c322833f166a 0x2284075887c80a3 0x22b454b88c280ef 0x271c32483d68157) (w 0xa7c1cb40ad8636 0x2de324835b04ca 0x2ae445280eb1101 0x31606f83470782))) (q (q (w 0x37c066ca971389 0x1bdc44940cf8002 0xe9c1f8871281af 0x1240bd89e50c32) (w 0x2ad43e987d1160e 0x1b9c0d78d2f0a9e 0x39406b82eb1352 0x228403b80eb01e6)) (q (w 0x44bc899d019e 0x33e06f8ae7068e 0x18a42c285cb1821 0xd6c1f08689133e) (w 0x9c54b82fb046a 0xcfc3228ae70002 0x37c59681fd0636 0x656697889e82f3))))) (q (q (q (q (w 0x1f4441d81790b8e 0x1f044ec8af10fca 0x19141e0810b0a56 0x406f8027019e) (w 0x149a067c6810856 0x2bc43eb852b0272 0x24c42e3892e8273 0x33e00080cf02f3)) (q (w 0x8d41ad841d1391 0x2b4322833f05f6 0x67618d8001152e 0x271c03b88930791) (w 0x37c18d8b3511ea 0x18fc06c846a83a7 0xd6c11d81f58af6 0x19c41e4839711ca))) (q (q (w 0x2cb459a8215018a 0x2b9c0ce81d30c8a 0x10ac06f80010636 0x74e0008178818b) (w 0x37c01380cf018a 0x31ec4e240c58002 0x82606f895f019f 0xcfc54b83cd12c1)) (q (w 0x31ec3f0420f8636 0x846416812d024e 0xc6c59a84af0781 0x2cb410a8210845f) (w 0x3ac63c888e8423 0x83c117821100de 0xc6c1048645067e 0x1a0406f8027068e)))) (q (q (q (w 0x8262e5853280df 0x1bc0bc42119aa2 0x224c11a865080df 0x1dc1d58bc501d6) (w 0x271c056895f1142 0x90618d80df068e 0x5dc1e688d312c5 0x3ac416886c84bb)) (q (w 0x9864b1888f0792 0x984132c3a9077d 0xcfc59a821504ba 0xc6c1208645165a) (w 0x314037817901be 0x1be00080df004e 0xbda062c0010199 0x33620d841505f6))) (q (q (w 0x4fc29284a31785 0x2adc37e8a190a02 0x15c29587c90f82 0x1360e7810b009a) (w 0x26740fe87e51b21 0xa4c72485e70f82 0x4441ed85770a56 0x23045c689c50a8a)) (q (w 0xd644d480cd16a2 0x14d40e7804d05d6 0x41c43e897b0472 0x1bc062810301fe) (w 0x1a0400088f70856 0x13dc314896a809b 0x3166ac88a080af 0x136037804d0002))))))))) (q (q (q (q (q (q (q (q (w 0xe5c17d82130679 0x25ec11c835b083a 0xc6c05680ff020e 0x1344e3864911ee) (w 0x406b40ad8002 0x90659a859281af 0x447b831b01ae 0x224c358897a81af)) (q (w 0x406b810501fa 0x150469140d78636 0x15ec4e2863f05a6 0x457386490636) (w 0x9861db89c484bb 0x97411d8e03083a 0x90400088f70636 0x366400088f70636))) (q (q (w 0x982120c42b0ce2 0x29cc12ec00111ee 0x2e4420f835b046a 0x192418d80d10212) (w 0x84c12e833c84c3 0x90413085930596 0x271c32480ad01ae 0xc6c00088f7009a)) (q (w 0xb2c09381f2809b 0x9c59682fb042a 0xd1c081862519fe 0x15a056c6450636) (w 0x2ddc1fa868b0a76 0x20ec21d81970336 0x2bc43c0870d0fca 0x14ac0db87c90f82)))) (q (q (q (w 0x267c4be80ab172e 0x8d41ad83e110fe 0x7f41d782fb055e 0x2a5c596833f00a2) (w 0x191418d802715ce 0x4ca028c001015a 0xd6c06682c507b2 0x191418d82fb046a)) (q (w 0xf6c19d88fb00af 0x8d413540ab81fe 0x1f84235835b0c7e 0x35e098841503f6) (w 0x22d20f9c5c710f5 0x22e46c382418b96 0x2bc04e425d916e 0x136c26086e1156e))) (q (q (w 0x14ec16084f708c2 0x65c0cd85250d16 0x1c3450c883b027e 0x1f243e08af10dfa) (w 0x2760db8b970a56 0x27604e85b504b9 0xfc47283e103e6 0x7f410980d70266)) (q (w 0x2ac59d829319f6 0x42c02880ff020e 0x2b4322831b00de 0x1ca2028c001009a) (w 0x41c213897f03f6 0x8e411780cd01fe 0x17dc165835f03ee 0x10ac18d868100a2))))) (q (q (q (q (w 0x672028c04d0c8a 0x15a055c001004e 0x2c3202bc0ff0676 0x11ac1ad863f046a) (w 0x4c420a87f903f6 0x3362e58992815f 0x16d44d6413f9b0e 0x4fe1cb89a1027e)) (q (w 0x2bc099819d91ca 0x2cec14981fd0426 0x3fc322831b00ae 0x107c0d440af820e) (w 0x191405788ff1706 0x2cec10983c8815f 0x7dc11c82fb0ff2 0x41c05782cb06be))) (q (q (w 0x2b402880ab01fe 0x191418d806f0002 0x2f7400e4051809a 0x4ac093812d1166) (w 0x972055cb2d042a 0x15ec31f865f15a2 0x7f418d8ae70c8a 0x4cc06c85b5165a)) (q (w 0xfc04e40ad8216 0xf8420a81f3015a 0xc6c59a8ae70216 0x1440558b2d03fa) (w 0x7d201fc06f009a 0x27611a823b074a 0x85401f88e506b6 0xc6c5738b2d067e)))) (q (q (q (w 0x7201fc04d0c8a 0x4b4082801d9ab2 0xc420a40ab81a2 0x3564451403186ae) (w 0xd6c11a83b7015b 0x4245988b910062 0x1bc01f80d10156 0x14402686450636)) (q (w 0x6a45a28108807f 0x3c13f82830eca 0x1914215803f0032 0xfe3408051009a) (w 0x7608280fd0039 0x15ec06a83090c7d 0x2cec14981090426 0x7405683b71662))) (q (q (w 0xd7c0fb8239045e 0x1a0401f82eb0596 0x134322831b00de 0x4fc1ad401d80a2) (w 0x7f418d8b3515ce 0x191404e8645165a 0x85418d833f15ce 0x2cd40fe819d165a)) (q (w 0x40138ae7165a 0x2dc3fc403f8636 0x34418d81050292 0xc4099409d8676) (w 0xc6068809d0212 0x2cec3fc8213072d 0xc6c1ad80311662 0x2ad2018c0d10c8a)))))) (q (q (q (q (q (w 0x4bc0e1809d8a9e 0x2e440c889c919fa 0xd1c1db87e1020a 0xc411a80d10216) (w 0x14400e806f007e 0x33cc3f04031809a 0x2cc43fc81fb08d6 0xfc068831b0062)) (q (w 0xc6037804d003a 0x344005812d0211 0xf7c0a588f08157 0xa0c47f8cfb0212) (w 0x2ac0188279001e 0x10ac037803f01a2 0xc600e8051009a 0xfe19f83b70545))) (q (q (w 0x230c4c881111c4d 0x172c43f89ab133e 0x2b64e4841f0b82 0x9bc1af40af81fa) (w 0x2dc08280ac816f 0x87c17583b7015e 0xb2c1af81f7007e 0xc6c21585f70c8a)) (q (w 0xa1c0d987f8815b 0xa4c109857b0b26 0xfc0568b311676 0xb2c1af81f70472) (w 0x7401882eb0bee 0x10ac026864500a2 0x17244df401d8636 0x11dc026c98f0063)))) (q (q (q (w 0x1f0450c852500a3 0x267408580ad8a56 0x2be00083cd0526 0x12d205bc31b1289) (w 0xd6422580d98426 0x3fc4bd823906be 0xf344e880af016e 0xc6c00088f712be)) (q (w 0x2de2e58b98815f 0x42c29587c11432 0x239406b8132825b 0x191418d812d096a) (w 0x15c59d82930426 0x15e08380ff0206 0x1f7a06bcd0511a9 0xbec11c8b3b01b2))) (q (q (w 0x15c2fb82cb06be 0x83c07f810701ae 0x1bc0bb80af0c8a 0x271202bc01d0636) (w 0x2ac4bd81050072 0x44af80cf01a2 0xefc25a8a988073 0x34c4bd40af8796)) (q (w 0xd641438239075a 0x12bc25a86311532 0x2bc5398e490426 0x23dc4af80cf0072) (w 0x223a01cc31b0002 0x12d468f40af9a9e 0xc6c6e28b35077e 0xc6c13240cf8c8a))))) (q (q (q (q (w 0x52c6a887e081a7 0x2ac0698b310212 0x191405780cf01a2 0x52c32e40ab8072) (w 0x6a467d81090886 0x6400788d50eca 0x3e01c86450156 0x15ec06a8729050d)) (q (w 0x2cec14987df0426 0xbac01f8b9b1662 0x8e40fb82cb0bee 0xc6c01c864506be) (w 0x12bc1098b3a807f 0xd7c0fb803f01a6 0x15c01c8645001e 0x74c037831b003a))) (q (q (w 0x249c3db8ba0801f 0xe62978df2803b 0x3c1ba83671261 0x4a44bd400f8002) (w 0x25b4292403f824a 0x1be02e84a680af 0x2ae1438b0d1781 0x3652057c2fd10b5)) (q (w 0x6fc55a40cf9b06 0x25ea06ac11f01a7 0x3f4082833b046e 0x70c5a640d782aa) (w 0x36643e88a100ee 0xf6c0d589d1007d 0x22840e4809c81ff 0x25ea083c00101fe)))) (q (q (q (w 0x35c07e810500fa 0x141c51540d791ba 0x21ba097cb13025b 0x17244c741338ab6) (w 0x216c097c12f027f 0xedc17680d703b6 0x22840e4854f11ee 0x1c4a06bc00101fe)) (q (w 0xe9c50c87e50502 0x1a2407987d30c52 0x34bc5068e31160e 0x7242a783eb1ab2) (w 0x148c2ba825e8293 0x112c06f89a903fa 0x156c3d087b11b62 0x331451785590bce))) (q (q (w 0x1a7c66682c701ae 0x42c2a7842b11ee 0x4840a489c70cd2 0x3fc45081070236) (w 0x35e00089bf0002 0x15142a78a791141 0x73c34f8ab501ff 0x26a2083c66910fa)) (q (w 0x41c4df419d9b22 0x21f408b80e9138e 0x252449c800101ae 0x85a06bc001138a) (w 0x5b430080c9172a 0x271c61a83f50582 0xf6c0df83e9198a 0x26fc3a288071142))))))) (q (q (q (q (q (q (w 0x35a42788bfb0e0e 0x1f4441d819b032e 0x1e043868a190fca 0x15142a7854d0a8e) (w 0x1f243e089d915e2 0xfa40df852b156a 0x24e406b88c1023e 0x32600089c51292)) (q (w 0x2bc407f883b15ed 0xf840d7852b156a 0x1ab44e384571492 0x26fc1e784f505fe) (w 0x26fa06bc9c512be 0x7740f881078d5a 0x47c08b88c110fa 0x3244af83cf01ae))) (q (q (w 0x447b8949138a 0xf6c5b040c9801e 0x6ce2fa828681af 0x3620dbc1c91569) (w 0x200a06cc8a10a9e 0x3240e1c99d0002 0x18dc3f640c98002 0x76e1a28341076e)) (q (w 0xe9a092c125101d 0x7d64e684c11af2 0x16142c08e390529 0x1f940bd879d1846) (w 0x272c3e087c51432 0x263423b89a70aea 0x76c21141fb9272 0xd141e383cf0eca)))) (q (q (q (w 0x7ea0edc3410c6e 0x266a0fdc5c70b6a 0x2eda0fdc1fb0b8e 0x1612107cbaf1526) (w 0x11dc2ba848d1b96 0x25dc2428cf08427 0x85e65b8584842b 0x32211ac5c71319)) (q (w 0x2c4a0fdc00f03f6 0x25742a78d2f1436 0x16d44d34237913e 0x9766cd88968473) (w 0x172c06485c103f5 0x284c67540c98192 0x97e73c87c883f7 0x2ad2130c3db041d))) (q (q (w 0x3940e481490242 0x6bc5a841498a9e 0x27640fa42658a8a 0x9a608b8ab483eb) (w 0x74a135cbad0a3d 0x38e45fd40c98192 0xe9c50c879d1626 0x2c401187c10f8a)) (q (w 0x147a011c2131396 0x33144df41d39bde 0xf6c07489c70a8a 0xde44af80d9138a) (w 0x21f40078949022e 0x3241c082471422 0x257c0e78ab50002 0x284443e811706f2))))) (q (q (q (q (w 0x3241c08949048e 0x21ba007c00f0002 0x9429240c98a86 0x9b670c834e81b3) (w 0x5e2134c1cf04d1 0x2e02007c001001e 0x1f1457887f11076 0x5e624985fb0a4e)) (q (w 0x2c4a130c10304c1 0x1574099426f9aa6 0x9fe23b8bb68267 0x1d0a141c5331561) (w 0xa261e782e302a2 0x222c58a854f1699 0x11642fa82ba8517 0x286460d428d8cf2))) (q (q (w 0x11dc6848bcf0f82 0xcb42c2428f8aea 0x28643f287a30a4a 0xa5e1068a908527) (w 0xaa14dc7c10a55 0x152410680a907de 0x20dc3de86d10672 0xae2928bb30ef6)) (q (w 0x3632054c0011389 0x64c3da429f81be 0x36020c9c525152a 0x2acc3a442a38926) (w 0xb1e08b89d50553 0x1f52092c1290249 0x7ec4e5412980ba 0xb4e07a8d5883f7)))) (q (q (q (w 0x14aa171c7130a4d 0x36ec5fd8e390f2e 0x2c0c5458db285d3 0x283c4e542eb861e) (w 0x75402c42ed88ee 0x744094815485eb 0x227c42c81d51ad6 0xbde1f48e208253)) (q (w 0x1d2217ecbfb0a3d 0x73c71543019aaa 0x25ea184c0ef060f 0x714585433b8646) (w 0x2c621a4cb030a9e 0x4b458143578832 0x78c0f388a110b6 0x171c054412d835e))) (q (q (w 0x171c11c43679382 0x238c00388968473 0x124c7174379927e 0xcec6e6437f892a) (w 0x231c058433b80b2 0x1aca1c0c47705da 0x26a42d8823b1b26 0x4ac00086810702)) (q (w 0x285411d85cc8703 0x4ac1c089c70d3e 0x14c42be8001131e 0x335c315820a8477) (w 0x257c36882931076 0x1f0457885fd0bf6 0x1ab42a685470f92 0x15d44fb89cb03f6)))))) (q (q (q (q (q (w 0xd9c00789a90b9a 0x263c23b857d12f2 0x49c19d43818002 0x1acc0f18e230026) (w 0x14c434083810b62 0x8ec4608e051142 0x8ee000800f06ce 0xcee4e3869f137d)) (q (w 0x21f400083670476 0x74467b423b8002 0x574709805d0703 0x3a4460810b03aa) (w 0x21f416982f71142 0x41c4af43958002 0x11dc00083950737 0x237403e8de4872b))) (q (q (w 0x754562803f02ba 0xbac17b88a11182 0x25242988395140a 0x21f41b3800f0476) (w 0x1aca01fc001131e 0xe6c340842b0b7a 0x8ee000833b0002 0x26721cac71b0089)) (q (w 0x41b3803f0476 0x13c41608cd6807f 0x1c3441d819b0d16 0x14ac26b87c915e2) (w 0x6fc5068ab701a6 0x1724359423b87e2 0x41cd86810856 0xb429243a586ce)))) (q (q (q (w 0x2a0c50c83350dbe 0xefe70c88d88753 0xe941b380010675 0xefe08f83be874b) (w 0xe9401f43cb9182 0x2241c0885a807f 0x1ae41ca408980ba 0x1ed4106875d13ca)) (q (w 0xbb42928a910f7a 0x11dc044815701be 0x23040ea8979048e 0xbac450830f077e) (w 0x48408583eb0002 0x26721c0c0e90236 0x1a0435983810b7a 0x2a1c298898f070a))) (q (q (w 0x91c01f89ed10fa 0x2d201fc001001e 0xfc19d43818a8e 0x159201fc00106ce) (w 0x11fc14b433b88fa 0x1ed42ca8ade852f 0x38c428f868b008a 0x17ac7218436870b)) (q (w 0x99c15887810fca 0x1146f6883d106e 0xe142a68bfb02f2 0x1ffc1f582471602) (w 0x48435c871b1b76 0x3c07380f701d2 0x149c2a6871284cf 0x2864578883d0a3e))))) (q (q (q (q (w 0xac63aa875b0eba 0x99c55488331845 0x4846dd83eb0562 0x112133c00f01d2) (w 0x38c40bc87131596 0xac600782470982 0x149c34585950089 0x2c0438d89d913ca)) (q (w 0x1ed4106875d0d72 0xfac2928a910f7a 0x116074811b0242 0x44df85c9007d) (w 0x18ac0c9802a807f 0xc4c19d802b8c5a 0x2b6c23a856c841b 0x1ef450c86d10fa6))) (q (q (w 0xcee0e780ef08ca 0x14941c2c477027d 0x3c000803f01de 0x1f4c18c8526872b) (w 0xe543da8a1913b2 0x277c00089790676 0x3c01f80ef039e 0xe541c2802a872b)) (q (w 0x1a7c4e389df022a 0x73c4bc8367137e 0x4007803f01de 0x70c00083670736) (w 0x18b419b403f8002 0x14945458337952a 0x8b424a8b0e870b 0x27f41d9823a872b)))) (q (q (q (w 0x4ac1cdc8c10477 0x4007897911ba 0x25e40ea839a874b 0xe6e4e382d31142) (w 0xf3671180310a61 0x2a1c1cd83a501f6 0x22843ae8ddf1292 0x271c29582d30f92)) (q (w 0xf321cdc00f0002 0x37c1b988dd024e 0x400780f51142 0x12ac02184a486e7) (w 0x11dc589850705d2 0x1f1450c879d009a 0x216c4bc852b0f82 0x3d4450837303c2))) (q (q (w 0x2b2021c001001e 0x2282021c0430002 0x155c53440ad9a9a 0x2fc4307813305ce) (w 0x26a4323865b0c0a 0x39c07b86c1072a 0x19a447b897901be 0x1c4461442e9861e)) (q (w 0x2e5c19983350a4a 0x82c39c873b05d2 0x23043688a1903aa 0x1f041f083e307ce) (w 0x9b41df88a10f92 0x252418782eb0a56 0x41cd86810086 0x15f401f8367001e)))))))) (q (q (q (w 0x2aec17f89be8087 0x1f0450c8b031142 0x10c4af89ed0a56 0xfc1b3800f048e) (w 0x662021c00110fa 0x5b60b687790e12 0x1ce4381809b05ba 0xec450686c10d76)) (q (w 0x27f41f8811d0766 0x7840ea885b1182 0xb4c4508979035e 0x26e07b80e7138e) (w 0x74441d84bb15dd 0x14741588a0d1552 0xfac133847708fa 0x1b043908dbb0f66))) (q (w 0x48400780e701ee 0x37c04d88dd150e 0x3c4e3810b12f2 0x1724298409b8002) (w 0x3ec4bd807d02ba 0xb4c450805911ba 0x44df8001001e 0xb3)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121),(1,3456759802112509794809503356645026060241616900),(2,9371815265544851341364),(3,633883637574137177382560440473),(4,1805979735667294212),(7,11342266420),(8,119860593524869),(10,7121267464103368245278),(11,119860593524871),(13,119860593524883),(14,68915413009811295680380948),(17,262474421894926798029815169030),(19,824248351939559476),(21,21103644618587968669256120562100633606),(23,544758906216522944908151144581),(24,136352932110456),(26,76472970526553827111780376),(27,6493907013966452818001),(28,75263048690883548272599190),(29,1612345298024652847),(30,108313439436965),(31,141303888552042),(32,1540393803033378823),(33,9150346227177857679382),(34,2576116104105871987087472073179156),(35,1643850149081956356),(37,1148557008100139191),(38,136350784225352),(40,1116985624374321221),(42,33249260523574189116170278),(43,306258520033099784),(44,614073876308971046268916547649),(45,4016352904779426658705620790739079),(49,633901771793504323591487111328),(50,1477220814515675143),(52,567612091668746423928229493552451414016006),(55,1477255999223545924),(59,1116978479696379925),(61,5030552625516973389041000359534712),(65,819740904289386517),(66,40136872591368),(68,614069342246748080112266674241),(70,1148519070989205558),(71,633901771793477301443027525789),(72,5192923314532166053426229494939798),(73,77078356079876674463203382),(77,5152346108669770896140679747133461),(78,2147721238),(79,479174071467395030832585308140985584361481),(84,2064632),(85,631406246227570903356657623197),(86,1116978477548093460),(87,9150454352606141546512),(88,56629748334600),(89,6247616059698279057990599152410644),(90,32039854962522750940889106),(91,102767882172718466705391636),(92,8194826378765837733804833243471880),(93,7674552683927042113669),(95,7674638256168252850309),(96,262470492037462823644113813510),(97,6678405983748827086872),(98,1116978477548445716),(100,5172628533689330145892145760018552),(101,77078355863637919235735582),(102,1144051205892194376),(103,3800470670434248212505),(105,50581897207830),(106,50581897404447),(107,9334881263145278742681),(108,186918318972933),(109,100067639189659),(110,63475357754257671850197139),(113,103367253083034217726754820),(116,69823350890518),(120,30240126844950),(124,163423802254450952530827460612),(127,77380587633873822646468701),(131,1157564209099710584),(134,1842008533156159492),(137,17614319630945720442027993338986151940),(145,1067455377946484898),(146,6715330999293802741814),(148,21924754884957640399176456480648775718303651340316),(150,614076596096885730661980774453),(151,614091103501720382158366048273),(153,9408956492908697215096),(154,100066162565253),(156,235852357902357),(158,67102024383988087071866910),(159,1117025210081411144),(160,14647012062338903851012),(164,314468810239245953700062273557),(177,2150128559605231334346751075393563),(180,13208364209366676987945),(181,5940558740992907526172),(182,53340993193225926732863732435355058190),(186,8781690634857772146854),(188,69825901223998),(189,229255087431757),(190,470474342577095557939710771341),(191,77380587633863377756274742),(201,36875964181939230129692692),(202,193530153893953),(206,107603548566656448727916580),(209,67405731727066671241920652),(212,1107989974287311011),(213,74960079298657450426835094),(214,11363433064927097757716),(217,9335119980315284979874),(218,633901772863370411977147334708),(219,50581897191446),(221,1010266677818465261066681393172),(224,10330307299411780313096),(225,136350784225380),(229,2398355975300804935697),(233,881516076111730513098773905476),(237,5192928284427612446227116366004372),(245,13208364209364596613161),(246,20737073181),(247,196269604307017),(248,5192774760216294470220711923540121),(249,136900540301336),(250,8376897640729628997028321618444292),(253,60480052568137),(260,136903761666200),(261,11363649248705133297709),(262,172881056715527112327089102753156015751174),(263,633901771609009859605614600260),(264,76473745677165626211508376),(265,56631627423780),(266,77078356174462170833584300),(267,454917444608753700),(269,810742502202318980),(270,1026915284316102788),(273,32039965665502439132938244),(277,11437445232199360462895),(279,628947895684105556716598509716),(280,69520023853918550204661788),(281,1148557009375428781),(282,136902620815432),(283,1080969474154995785),(284,16711491686),(285,38387305779781415813242902),(288,1121489226551590942),(289,69823350890521),(290,1035923583082487942),(292,60453080143743038347804700),(294,3456788386828373837507289138230258900228161540),(299,42041723996923200064452468807836680220),(300,1035925232752582793),(301,77380587498735597457416340),(302,1026906483658899521),(303,1544748417559986184),(304,633901771461422383023252086852),(306,14832377876),(308,50581897404441),(309,486444291670638660),(310,34088551858198),(311,55531511816214),(312,463924642386853910),(313,7121303497298836471967),(314,32038895677780574146494492),(318,56826647010269317434192541028481966086),(319,841876607301413202392781725769),(320,1603468391099416653),(321,9408960983863202873496),(322,8191165085933495566388),(323,102266259734690),(324,42540468506029490334268419510201761945),(325,6641530456666758389782),(326,42540427933786269572692149901135708319),(327,4501469480276986339350),(329,15385134052160219676725),(330,4021795574921199894565),(331,454893802491117573),(333,3407894),(335,671095724884901956),(337,495452590436900886),(338,810740302977540228),(340,2531350),(341,9445800424966601416864),(346,5192923328738667850969845393948700),(347,1148524020670759074),(348,3300654586221377625692393813007578311145078788),(349,869299742987010207),(351,684616416888258584),(355,32989040255001),(357,9076626847213997645974),(361,4362510365),(362,131957436235919),(365,15238406774648604123174),(369,1010274537090788463253096251454),(370,77378373727307818400473245),(371,1139514621251829917),(373,35737819324445),(374,56631627423764),(378,55616823417928518548504709),(379,35737819324447),(381,851279847053607069),(382,15054074446299651407938),(384,20737482825),(386,108210298300744259745538086),(387,35737819095060),(388,35737819324441),(389,22884966473),(396,193519348670496),(402,328801260268584968),(404,633898145016036472503902929055),(407,105015844151461),(411,93091014658907099348893716),(413,2150185505451501457220053019861015),(420,3557007385),(427,77077212197062438848536726),(428,855785096552431766),(432,2892073),(435,2064553),(444,5192861417530201721353289500901404),(447,262474421489111940856354586628),(448,32039965642987193198198802),(450,3726548580652896518164),(458,463901001544548359),(459,1148522920622260386),(462,633898145016036472505312231584),(463,77378373745326614956466321),(464,1139516821281816738),(465,1396185707164516383),(467,1842008532686258180),(468,8458012414493703604840307800293382),(469,1148524020133961878),(475,1139514621721690274),(477,115461676867485037076070527),(478,633902378211913112409670434975),(479,35737819299871),(480,5152341163862081262357426180636820),(482,633902378470018916152197423266),(484,77075810226509984157679766),(485,9150296695276122333234),(502,9334903781686459678748),(506,210015244214303),(511,311992928795602618697247981598),(512,77075810226508334890238102),(514,5192923325110599020957758645354656),(515,633883637721715641268445642897),(519,65289115531152180200521864),(520,77078355922229802355146912),(522,860288145685758111),(523,5192923314532387405344066262769809),(529,5192928284428498061084938158391454),(530,4605244096116613658790456066933944332945768452),(534,77380661434355418943291456),(536,77380587498732848208527522),(537,869296994543485073),(542,314467902216666120478404116488),(544,623990696688986379089479933980),(547,1396149973036736537),(548,981897982156128310),(552,1720444884832018511),(553,77078097884015240020369570),(554,139648446742621),(562,841831266974871994550360137748),(563,229254952984596),(564,126457663250566),(577,633901773896662832675353378978),(578,1080994217999302828),(579,125359158239381),(584,487301963791058876397327476192998517260292),(587,9298064320797154025604),(588,1080995317645164718),(591,631425893670518123384370798754),(602,869299743725289634),(607,631425893670518123384773476514),(608,15053020595190753755202),(612,10920927390935567114248),(613,932334193106534532),(615,1085473625552068770),(616,7221171720672784290419942993207364),(617,119860593524899),(620,77380661434359819338760350),(622,210023566270574),(623,631425893781140035533712720034),(631,115461750888668854173556846),(645,9150670547930928717944),(650,1603336999258103813),(651,4868288397835182769117675557847176),(652,76473450290564718738555040),(653,14631461010),(656,9335174030108285902912),(660,633898145016018457555637633181),(670,1878068120997552154),(680,633892100386920383311192031389),(681,77380661434355418943291554),(687,11363487112520941248532),(689,17047478430),(696,8412584591855373287478),(700,5192923325110599038973807294742688),(701,15436906723),(710,7969822190145161560199),(713,77075810226505036154028182),(715,1612349146651181129),(719,131957436039335),(720,9408979019154983493822),(721,430166095799932278251973865567090727157783),(745,626473526762809309505936179350),(751,76472712479359561232523328),(753,14093884465204995448865),(757,200118431744044),(763,1121500773102297238),(768,1648378493358686254),(769,1860040526267899959),(770,1148557009375518910),(777,1144046262788341934),(778,1148518522441425049),(780,16321605477540953281576964),(786,1139511323186667673),(791,235303676428338),(798,569516195697485668369336287366),(809,1333162807554023462),(818,7261835529744121302002566739337252),(819,1333088032240345093),(823,1531279403542552601),(826,76473007717346079250292900),(843,1153061708313116862),(844,1035927980457377815),(845,981897982156111924),(849,17249017982),(850,89767428043307229095829545),(858,1751936540138848260),(859,210015244230715),(861,1787965337157812228),(862,402911438273266020244616838021278964269062),(863,122105418783589787358388268),(864,1823994134176776196),(866,463910897484898329),(868,4698054685),(869,2150158270166432550494117516427270),(870,463910897484898326),(871,315286062467817510),(872,3547445),(873,6174588948),(877,3350793),(879,841829452516177347846678298628),(884,1080952431925788700),(887,1153060608666992819),(892,1603336999258365988),(893,3514649),(894,3547417),(896,3219739),(901,30528070449144919419494422),(902,3547423),(905,1010274529158593919472804315198),(906,69292418771807935838989653927132430364),(911,77380587377136758250799261),(917,3481897),(919,3547433),(920,14757656497436332810258),(921,562167573797939605874769175981462533611526),(922,1783483730447679532),(923,14499618272979467206722),(924,1819512527466643500),(926,27716837426),(928,633902376256405123706685505696),(931,1860053722488070170),(933,76776124413251055037677592),(936,125357747904517),(937,2548009),(939,4686022467965317169190),(942,3547447),(943,224307217989731),(945,93697949837745357125492776),(946,101167217795220),(947,901327954361351796875558461460),(948,77378373745326616365760671),(949,42540427792647504272580475207966507036),(950,633883637795511625312764182688),(952,990861194435231796),(953,3456788386828252150479121295447848218536230916),(955,119687567306487366009823269),(958,1396151622304055327),(960,3547457),(962,869283249036443676),(968,2150187984958800258232302042628102),(969,633901771793477301443631530144),(971,2810185),(973,2892105),(974,3481929),(975,3514697),(976,5192928283521803781958850932129951),(977,229256362475570),(978,14610298737421724516418),(980,1783494729120989230),(981,9408699767386824523935),(987,1535784104560762918),(989,486444291267829796),(993,77380661434325732129390767),(995,3800344565246635327510),(997,77078356138432821441503394),(998,20737392660),(1003,3514721),(1004,1026900988382969956),(1006,900800198816596040),(1008,138548264091780),(1010,3416421),(1011,3481957),(1016,3481959),(1017,2940998),(1018,2941239),(1020,1143994578694602878),(1021,77380661294709194334920854),(1024,9445881514501053210783),(1026,131951194325124),(1030,227057339220018),(1031,819735405523927094),(1038,131953476173845),(1039,98966516727829),(1040,609136019573626447386241253544),(1043,1026919681288339477),(1044,1531349228101337141),(1045,107605761626495690282967060),(1047,13134568224770857803817),(1048,15385039458423552778281),(1058,51177427936563469212387987541813526534),(1062,68915560935102388437680265),(1067,725166961448943632),(1073,9335174032858675683481),(1079,1117012568181407864),(1090,77378373745326615895941265),(1111,9408830369026969960488),(1113,711649014467035166),(1118,74355727132375418643136664),(1125,1387212592636117028),(1132,1396151622304153631),(1133,77380587633869427754893516),(1136,1333140808999944228),(1138,1121500773102297223),(1141,1148557008569901229),(1144,1148557009912266936),(1148,9408924951217557463185),(1150,9408979020804116619421),(1174,9408839369072419717160),(1180,1491011),(1208,10134192148),(1209,1144039663100477509),(1211,1148557009912176828),(1253,22952075337),(1254,22952075343),(1257,6383316631413488566420),(1258,1387141674270367769),(1260,3383639),(1261,3383607),(1263,17593863946260),(1264,1396149973036736543),(1265,1153061709319864540),(1266,3383679),(1267,69823149563926),(1268,8523276319),(1270,833231906056503320),(1272,1720513054888542270),(1273,1148557007965921468),(1275,56631627579465),(1276,77380439996853246471110782),(1277,186933889433620),(1278,571992890830921759),(1280,139654688481406),(1281,9445854480806110543944),(1282,141295700869184),(1283,1153061709319733436),(1284,1148557007965921461),(1286,69825095778336),(1290,9408668240539762811030),(1292,3416405),(1294,684613120769458200),(1299,188572418834464),(1303,1153061709319864508),(1304,1720444884831707191),(1305,572017630178050079),(1307,163424406791147737239764647940),(1308,57429843203460139597349006),(1309,1157562008733728868),(1310,1112492474403037332),(1314,8006697660043565269044),(1317,252563344724350999821138575364),(1318,77380587377128510772732061),(1321,9445872508951536042172),(1323,1153058408301527223),(1324,846777897163399315),(1328,9445872513898734166197),(1329,77380661164109754017243289),(1330,1153060609606778941),(1332,5192923328738667914020240177209492),(1336,71636529450430094686429320),(1337,846777897163571333),(1339,8412562077158187901096),(1340,9445872513898734067869),(1345,3416373),(1347,833258850064728118),(1348,9445872508949925167261),(1350,1535756613347213332),(1351,306273915075067924),(1352,306275014788022292),(1354,454917442997878804),(1355,9334881264245931221140),(1357,3514709),(1358,1153060607593250925),(1362,3383655),(1364,210015244476478),(1369,3383318),(1370,6174277654),(1371,5368971286),(1373,77380587377133459179020441),(1374,1121498015665127448),(1375,11437553318590417354790),(1376,1391638675888324644),(1382,4685936903971114770473),(1383,3449175),(1385,1441221704109391903),(1386,360328107061936136),(1387,9445881522749001547998),(1388,6936846558870360396928064763772932),(1389,11363649242107861958661),(1391,3383366),(1392,1603411766250586148),(1393,1387141674270367780),(1397,1396149973036736550),(1398,13134536697924198768681),(1400,3514711),(1405,10920927384338698674214),(1407,9334881264245931221125),(1408,11437553318590417379366),(1409,22817447965),(1411,6174588960),(1412,1026930679088717888),(1415,315282213841453078),(1417,186923755470921),(1418,98966515687445),(1421,10330361346455935041553),(1422,1026930678283411508),(1423,945824577910286286125187735596),(1424,1026930678417629238),(1426,846777897297813668),(1428,1387138925356941337),(1430,1121496924677243028),(1432,1121499673590669445),(1433,9187334333253817720985),(1434,828761849185280148),(1435,1387137825643986969),(1438,9445872477612233072813),(1439,210015244238899),(1445,1950087779065298969),(1446,414348759582031892),(1447,995384038536683655),(1448,6174277652),(1449,50581897388057),(1450,9445881522749001547966),(1451,1396220891536605206),(1452,100066027872310),(1453,10920927384338228887560),(1455,16912711773),(1457,67076786536498),(1459,10805280838),(1460,4990042273254063587134293620932776),(1462,22818234460),(1464,75263048623324056102576276),(1467,1720444884831707167),(1468,3394507171931082620936),(1469,1080994217999442085),(1470,4685788276936067563551),(1472,115465624213971494951764030),(1475,633901773896608790579537944754),(1476,633901773859715317825550090421),(1478,1144019871287582878),(1482,186923755315220),(1483,6174195732),(1484,12544812900801583775764),(1486,3006791),(1487,633901773785923822537653264552),(1489,614075085788296581294037450872),(1490,314470321470415540720478142508),(1492,463921344053166100),(1496,65289410679057909577621637),(1497,27984953364),(1502,38387195256937462955900969),(1503,2150190453584585897409895756611588),(1508,9445872513900143747260),(1510,131954817949767),(1511,463926291855605782),(1512,633901771793477300343650123924),(1513,12101424440460393652241),(1515,131953610440727),(1516,77077913200374231879385247),(1522,56498842713674276153869891402828423189),(1523,1080943079768596521),(1524,77378373727311667563593878),(1527,1612345298226061350),(1528,9445881522749001416894),(1532,10330361346455935025169),(1533,1837526928325197890),(1535,633901773084911518939671339176),(1536,1544778657552711688),(1538,65288783485255803959713940),(1539,13134545706772720951337),(1541,138550680207383),(1542,77380587570812985120686244),(1545,125355601207437),(1550,454914145268604936),(1551,7121280982050014674960),(1554,23623065632),(1555,1153060605445120093),(1557,869299739899117598),(1558,463926293130977321),(1559,633901773896658352168154661036),(1560,32038784983802034472189980),(1561,9408979023553700946079),(1563,247610980104290664207699984388),(1565,981897982156210240),(1567,12027736547755672788998),(1568,1144034165945630846),(1574,93701159728911094554992664),(1575,614076294861681134167680811156),(1576,77380587633867216986079252),(1577,4021795574921199894572),(1580,262470492148165809933201719312),(1582,200118431744049),(1584,9445881522747390484639),(1587,50581226070036),(1588,1153060607526084765),(1591,1612345298024325127),(1593,1261030437799796741),(1594,7261984150550986895125063964065833),(1597,1139516820879220884),(1600,1603340847884836932),(1601,3800484193328966434857),(1602,1139516820879220900),(1607,77380587498732848476881044),(1608,4021809092317285990449),(1610,25636626539),(1617,1153060609606778989),(1619,14094897809210108141600),(1620,14831321110),(1622,1026940575633997924),(1623,14508622630536774728974344),(1625,210019539738746),(1628,1112492474201571476),(1629,195720251220036),(1630,8153924806871477682217),(1631,9445881522748665594029),(1632,1153058408301519029),(1633,6896281739058151410905390025973766),(1634,1148557009375428796),(1636,14905446628855839596585),(1638,1148557009375109293),(1639,77378373745326066475860143),(1640,77378373745326066475860127),(1641,414375151082700808),(1642,360328106927718408),(1643,63473212927219888730776961222961381420),(1644,9335169515514481582200),(1646,31133566412661804285370376),(1647,31133566403654604560826376),(1649,13134536697922923634724),(1650,9445872508951535780027),(1651,75264044833085625088704680),(1653,1612349146651205705),(1654,13134545706773056495657),(1655,9335174030109158318237),(1656,1148557009912430780),(1661,103366442524835),(1664,633901773527669423647929819301),(1665,228704593248288),(1667,131956026753228),(1668,188023401160726),(1669,9335178522162772680869),(1670,633902378359608698477062373582),(1671,77380587633837538762530870),(1672,72845455265533977341075596),(1673,77380661420849022000029855),(1675,136905372672152),(1676,1612345298024800335),(1677,13209454080476299517984),(1678,1765480330611507246),(1680,1035913682980986908),(1683,22951682079),(1687,23622852637),(1688,855785096552431639),(1689,170427993604115),(1690,22951878729),(1692,9224480046622554079378),(1694,9445872513900143747292),(1696,1035923583082487945),(1699,609131788111892360949530787975),(1700,56631023444000),(1702,1946337300),(1703,10133676052),(1704,9335174032858675683512),(1706,27716804681),(1707,9335174030109896540343),(1708,4362313748),(1711,7969822189595405721735),(1714,53199193144132843315724369),(1715,14831321108),(1717,131954817769489),(1719,9445854497302610641048),(1720,1860043277731438630),(1722,9445818464107209556049),(1723,9408979025203304448222),(1727,77379997081326399813779629),(1730,454917443333423124),(1731,463926291855605780),(1733,19949305399692064763060228),(1734,486444291670442004),(1736,1603340847884836900),(1742,23622950944),(1743,306277763567206420),(1744,270245118056046612),(1747,50581226119197),(1748,3456759802610970310560007358970267057571020804),(1750,67),(1752,9445881521099398504670),(1754,1148557007965921437),(1757,1842008535035191302),(1759,1607818055877279780),(1760,9187325324955051303060),(1761,4501446939737518915604),(1762,9187347846801680384148),(1763,55616823417926319323906193),(1764,75263602133731558665928852),(1767,15975452360722967052326),(1768,24092926025),(1771,1878068121399910453),(1774,136905305170020),(1775,11437553318590417379350),(1776,1387212592770359321),(1777,4624924240484863793642370216673428),(1791,58035265456530580094386199),(1794,3557023773),(1800,981897982155882520),(1802,9445872506202622533789),(1804,2547734),(1805,30239925518358),(1806,6107168788),(1808,34088551882783),(1810,136905774579814),(1811,463926291855622166),(1812,14831239188),(1813,30238717452308),(1814,30238717485081),(1816,14130683397553529765954),(1817,9335047910074916995096),(1818,122105418783589787157012521),(1820,180325209153604),(1822,6247440241682858900109815296753684),(1823,1441187619047604249),(1827,35736208482324),(1829,163423802254450953630540414980),(1841,1112492474403037317),(1842,3800344565246635327519),(1844,11437445230550093045801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91c54380510089 0x44e38979001e 0x9dc21340458136 0x18ec33685d306ba) (w 0x25242a2867b0c62 0x27f408f83af16a2 0x1640d781d51182 0xb4c450809b008a)) (q (w 0x23dc1b3800f138e 0x10ac085803f0002 0x11dc0448156808b 0xc2028c98f0a62) (w 0xf8c35f40318002 0x183c2108b5480b3 0xc402840898c8e 0xc600080df0216))) (q (q (w 0x26fc1198545025d 0x47c4a48a870b26 0x7840ea885b1182 0x3d44508031035e) (w 0x447b8367001e 0x4fa018c0450216 0x26fc2d889a905da 0x132018c0310002)) (q (w 0x244450854f025a 0x447b8949000e 0xf0c15d876c808b 0x1460ee81f107a6) (w 0x27b4022811f1182 0x10c085803112be 0x23dc1b3800f048e 0xc6000887d007e)))) (q (q (q (w 0x1a5c31a86110191 0x17cc17384210d2a 0x19a447b86770cf6 0x1162fa8a2e8087) (w 0xc600080310385 0x17d42aa839709b1 0x4ca048ca2f0cf6 0x19a402186770be6)) (q (w 0xcec3ce8e388087 0x11dc292802b0f72 0x3bc0e789df022a 0x3c4bc804d0057) (w 0x26fa04dc0310002 0x4cc2ab89e30bde 0xd9c04d89c718c2 0x26e0008949007e))) (q (q (w 0x3c04d83491141 0x230204dc0310002 0xc4077809b1c8e 0x40e18001001e) (w 0x26e00780310612 0x132064c29104e9 0x28643e9856b0a0e 0x216c4508b030a9e)) (q (w 0x1e4c0d781df03b2 0x115a026c8f706da 0xdb417f85f1096a 0x2e5c2a289bf0cfe) (w 0x44405688f707aa 0x136077804d1182 0x2b62a781c51699 0x7341f080af08b5))))) (q (q (q (q (w 0xf54715826d035e 0xc3c08b80ad1142 0x26c4af804d1292 0x401f803101de) (w 0x12a2018c367001e 0x216402e848d0a0e 0x371c0aa898d134e 0x4ac0ea8b710b6a)) (q (w 0x21ec4a3889f117e 0xecc5d28b80807f 0xfc461283f51b3a 0x20ec01f81bf13fa) (w 0x2bc43ce87f10fa2 0x2f3429387c513b2 0xe2c2da89a70b96 0xc43548dad10f6))) (q (q (w 0x3c07a80df06ce 0xc435486ab12ba 0xbb46ee403f86ce 0x16d42e589a7131a) (w 0x1f432c815c809b 0xc4354804c80fb 0xc4351803f06ce 0x1d746ef895c807f)) (q (w 0x1aa4355852b0f92 0x3c01f83670062 0x2b5450680b4809b 0x1740e8850719aa) (w 0x36b46e3815510b2 0xe44c683eb0236 0xfc1a38bd703aa 0x42c00782d3113e)))) (q (q (q (w 0xc4354838b009a 0x1f4402403986ce 0x75417a803901f6 0xd9c3548bd7113e) (w 0xfc026810b068e 0xc41c5800f05a6 0xfe2d388728073 0xc4354803910f5)) (q (w 0x1aa4355895d06ce 0xc435183670062 0x25d40158ddc8073 0xc4354800f0072) (w 0x172c4c6402b86ce 0xd9c01886a90056 0x26b41768a3a8057 0xac06685b50b82))) (q (q (w 0x3bc01883670d3a 0x255a015c00f0072 0x172c4a940398b6a 0x1f6354895c809b) (w 0xac1b380af8d56 0x172c11a402b8062 0x21c2097c031019b 0xe9c3af413f8b96)) (q (w 0x370c23c84770333 0x171c6ee41c39b3e 0x784176823883c3 0x8ce2e5893c83e3) (w 0x1c4a11ac37514ad 0x1f940e942679c62 0xa3c3e0865f1432 0x9d62ba84771a12)))))) (q (q (q (q (q (w 0x1f94149865f03a5 0x1f044e541d39432 0xa3e23b857503a6 0xc4007823903c2) (w 0x4be097802b06ce 0x552104c2090469 0x74c085879900de 0x12342ba847704ea)) (q (w 0x36c0b78d3880df 0x21ac299823481b7 0xa4e1bc895484eb 0x74e2ba847703a5) (w 0x1f040e985c10525 0x8e424689cb0d92 0xa4e1858b028473 0x27b424d823904e9))) (q (q (w 0x3c015864d048e 0x28646b58d028473 0x79c2a78b03109e 0x1c3c98895035e) (w 0x172c299895311be 0x8e411985c7046a 0x91c4f6802b001e 0xbfc4cd40078c9a)) (q (w 0x8ce4aa88971576 0x8ca11ac5570bbd 0x149c3e081d30b82 0x27b4246800f0d92) (w 0x8ce015864d048e 0x226455d82ff134d 0x14ac3e08a191606 0x255c47380510d32)))) (q (q (q (w 0x27b42da800f0466 0xd1c015864d048e 0x9220f9c1f3000e 0x14ac3e08a191606) (w 0x237c02888b5023e 0x7cc09f85cb12a6 0x193412389ed001e 0x2da003c0070056)) (q (w 0x27541d784590b82 0x1f041f086d11432 0x14ac13681af0f92 0x45c18780ef13be) (w 0xb94139845880a3 0x172c44a40b783b2 0x2dc00a88d0827f 0x5608581110482))) (q (q (w 0x151433d86310421 0x4fc1ea8015172e 0x13407781370692 0x5607781f100a2) (w 0xa4433d8ba509b9 0x20ec4ea8b29075e 0x15343e48af10da2 0x14ac1f985450a8e)) (q (w 0xc3c077826d172e 0x19ec3688de0809b 0x2e5c29585450f92 0x2de334805181de) (w 0x2dc4b1804d0071 0x541c38dff126e 0x91c32682091272 0xac0038015826e))))) (q (q (q (q (w 0x171448a4007801e 0x2a94332402b9216 0x1a9419a87490073 0x148a09fc30f040a) (w 0x1d3c35e8a9b0a9a 0x7c618783331b3e 0x93c0f9c2030ee5 0x7c41d7845705ae)) (q (w 0x39a429383e107e6 0xea43aa87270f82 0x89c187811b0242 0x1fd41264209827e) (w 0x2ef435282510cca 0x846113830f040a 0x2254297878502b1 0x2872119c0df103e))) (q (q (w 0x1d4c73442398c9a 0x116402e83e104a6 0x2aec0f1815505ae 0x84411983d50472) (w 0x82406f80f501ee 0x42c08d811f0242 0x36b401582271c36 0xe52104c30f064e)) (q (w 0x1c10442338242 0x8e62dc890c8413 0x27c1284241922a 0x8cc1f981f3066a) (w 0x9041138e691a66 0x28640e9879d0fa2 0x27643ae872f0da2 0x149c3e487c10f8a)))) (q (q (q (w 0x1c104848d061e 0x11dc547409f9b5a 0x16b448a4209840a 0x149a139c90f0493) (w 0x1d2433089d9016a 0x9d61998d9f0386 0x149c29183810a49 0x1d243a789d91536)) (q (w 0x1d7430181f28563 0x2d8a16ec7bd0f6a 0xee42a38663016a 0xb7458185230a4a) (w 0xe9c35a875f0ec2 0xac419a82910406 0x82408d812104ea 0x32419a40b5861e))) (q (q (w 0xfdc3e486d10666 0x9b4295854f07e6 0x2d618780b5172e 0x149c69a873305f9) (w 0x1d243a789d91536 0x12aa064cdbb061e 0x198439984c10a0a 0x20343ce85271a6a)) (q (w 0xc3c3da87b913b2 0x169c44b42759b76 0x20dc55442919132 0x2fec28f80690182) (w 0x140c600852680d3 0x11641f080690916 0x1e140aa805d04ea 0x39c07a80df061e))))))) (q (q (q (q (q (q (w 0x4846dd811f0216 0x1a401f887480d3 0x3d43af829107aa 0xfe6d681211b76) (w 0x28644ec8d351985 0xb5c12a87270e4a 0x32419883af08be 0xc3c3c2815500ba)) (q (w 0x11dc10280f501be 0x21d4321865c80d3 0x1a401f40c98a66 0x36b4085811f0242) (w 0x232a01fc49b0192 0x1d74368845903e6 0xfe43e482250f0a 0x14ac70d83e107e6))) (q (q (w 0x39c064803f04da 0x126c13980b501ea 0x27c1878dad000e 0x1a65468522807f) (w 0x32648785b31215 0xf5419981ed0521 0x66416e4275875e 0x1b4419983350406)) (q (w 0x9520ccc30f0f7a 0x94016845f05ae 0x2c0c36f85250f0a 0xea439382750332) (w 0x16cc44c402d861e 0xf844f84199912a 0x6641ea84590cf6 0x151c2a6879109e6)))) (q (q (q (w 0x2c0c29187850a8a 0x27644f28a9b0a4e 0x81419a87490e9e 0x47c08d830f005a) (w 0x16cc43a402d8242 0x1c7c0cc427590e2 0x153c1f083f90f0a 0xc3c0168b9704da)) (q (w 0x15a41b08254805b 0x213c4c28d6b040a 0xca41cf85450b4e 0x237c4c388b50862) (w 0x37240aa852f00ba 0xb14136810b023e 0x78c22c82d707c2 0x3d40cc83d51576))) (q (q (w 0x32413a802d01be 0x36b4003809f007e 0x179c417402d861e 0x151428e867f007f) (w 0x21d42d6887a813f 0x2c3a064c02d0712 0xcc216ec225091e 0x39a41f981f30b46)) (q (w 0xc3c3ae872f0da2 0x21cc2dc887a85cb 0x8cc07b821105d3 0x36217ac0e7061e) (w 0x9443a7824d1536 0xfcc0f98335049e 0xea43aa87271cd2 0x4fc113830f1b5a))))) (q (q (q (q (w 0x36408d8e1a81b3 0x89c187823305ea 0x9363e4852683e7 0x2b7c3f18ced05d1) (w 0xe2406481f3091a 0xb6326802d13da 0xfcc3e087610e29 0xb74136852b0d6a)) (q (w 0x39c07b80f5061e 0xee2064c477040a 0xcc441782990d6e 0x1ee436889e50fce) (w 0x151458987bd0f6a 0x7ce23b8205061e 0x330a14cc5ad14d1 0x1e643a78e391536))) (q (q (w 0xa641d788310662 0x5ac35a876103e6 0x11dc064811f0242 0x2414187857d040a) (w 0x255c2d98953000e 0x223c07380f701be 0x169c4aa416b81ea 0x2d44a9416b82d6)) (q (w 0x255c0b589570b66 0x255205ac007120a 0x272c4a982110b7e 0x89c70d82e50f92) (w 0x3dc35a876101ea 0xc3c48282331b5a 0x36b443680b501ce 0x294a0b5c007005a)))) (q (q (q (w 0x1b4c4ae83af0a8a 0x364158848d0666 0x8cc6d68e1b0236 0x4fc4aa8227061e) (w 0x21b448280b502d6 0xb66d68007005a 0x21ea05ac5b30a65 0x3544299816b8b8a)) (q (w 0x7ce435864506e2 0x24f214cc2051b0d 0x2632158c9410b66 0x218c29788df0a32) (w 0x6640f182b10c8a 0x16b44a342dd8712 0x239c12b42e59282 0x307212bc3890b5a))) (q (q (w 0x151442c850700e2 0xf540f18a69080e 0xb9412b889f11e6 0xb7406f83890afa) (w 0x169c49f42dd81ea 0x169c4d342e59282 0xb9412b803505d3 0x3d416e829103c6)) (q (w 0x1c139802d03e6 0x22d40de8d6684af 0xb14205884f0862 0x2aec0f18459080e) (w 0x18a0dec8df07aa 0x42c0d7840b17d2 0x38145cb8b51116a 0x237c0de88950a9e)))))) (q (q (q (q (q (w 0xac432288630a5e 0x141c5e940638712 0x212c60f8884837b 0x18ec33681bd0776) (w 0xcdc2f383af0cf2 0x1b441c48205105e 0x1e743da89e50f7a 0x11dc29287b90fce)) (q (w 0x276429582730216 0x18c23b85250f6a 0x16b42dc899480c7 0x9cc174899a84e7) (w 0xb40f9825700c6 0x13fc00d4063800e 0x15542ab86130ac6 0x12cc045880f014e))) (q (q (w 0x29a41628125095a 0x37245d8815f0b1a 0x78c29785c508b2 0x22341f6893d1576) (w 0x78c1ce40a78712 0x237c44a85cf07aa 0x29c32288630a5e 0x15f414780a78712)) (q (w 0x49607a80df0b22 0x16e412bc5bf1319 0x29e2c88681014e 0x19141f6817f127d) (w 0x16e44a3417f8c62 0x78c01a42b1927e 0x38542c74035912e 0x100c25a832f0bea)))) (q (q (q (w 0xf5455d81e308b2 0xd42dc889f11e6 0x1e745f2846f0562 0x9043e087c51432) (w 0x494053848d1396 0x7cc1c486811b5a 0x37c0318007005a 0x15144b8412581ea)) (q (w 0xb1403f843102ba 0x3ec22c852f101e 0x24f455d81e30202 0xe24468888d07da) (w 0x237c28c85ce81f7 0x1914431852f02a2 0xe242c880a701f6 0x3ee2e28946814f))) (q (q (w 0x5943a34101927a 0x57608c837f0cc2 0x146423e81dd116a 0x237c2e78c070a2a) (w 0x1914431852f1216 0x1ed43dc87e70202 0x153c58186c9172e 0x1c2be8575014e)) (q (w 0x24fa053c3890b22 0x26320b2c93d0b7e 0x14bc4c282dd8b72 0x29c0b2864510c6) (w 0x10c42048458814f 0x23cc1ea8abb03c6 0x15142dc82b1113e 0xbb436486d3006a))))) (q (q (q (q (w 0xe246d680a7091a 0x494031802d03e6 0x18e2d6895c806b 0x25740e985b912a9) (w 0x255a053c9cb0f82 0x14bc4a980a700c6 0x24dc1bb86450cba 0xb6016803510da)) (q (w 0x1fac3f1872f0071 0xc3c2ba82050b06 0xe60b58870806b 0xf842098e2110c1) (w 0xada031c6690d26 0x173c34a80a791d6 0x18c30b84f90c1a 0x14cc478837110d6))) (q (q (w 0x27cc71980390936 0xc9c40f83d5145e 0x18e320866910ca 0x2c0c2a28db510bd) (w 0xabc24c41258a46 0xebc27c80031792 0xe4c43981ff0406 0xcd4199869317e2)) (q (w 0x31347348d331c7a 0x19a46d6875d0da2 0x7ce43a8227061e 0x1f9c6c885e718a1) (w 0x287409282050f72 0x496334864d04ea 0x21d40f9848d0499 0xc3c10488730b4e)))) (q (q (q (w 0x1904326837110d6 0x49424d8283024a 0x1c433888100c6 0xa845174063805a) (w 0x116446f8993056e 0xf5455d81e30a5e 0xe24712819910c6 0x2aec30d8452824b)) (q (w 0x237c4c988950b9e 0x16441c488630a5e 0x78c3a04125824a 0x225447583d503e7) (w 0x49429788df1326 0x1212092c38910c6 0x188415085bf0aae 0xf5455d89f90cf6))) (q (q (w 0x19044c988a50a5e 0x4961c481250c62 0x1b3a126c5ad1385 0x270a13ac48d044e) (w 0x1bc4d082838b72 0x22940f1824d135a 0xe2407a812501be 0x7be0f7882e80df)) (q (w 0x28bc4f985e70a8a 0x183c34942e588ee 0x221c17ac3a1056e 0x19a41e983d51132) (w 0x2aec150821485fb 0x243c44485ad05ff 0xa42184ca2f0712 0xc24172827305fe)))))))) (q (q (q (q (q (q (q (w 0x7ca17fca2f0712 0x15f42d3829111ce 0xbf451782ff0bea 0x188455d41f38712) (w 0x34e2148c5cf112e 0xadc17ec01903f2 0x19a40f1855508b2 0x14fc5f842ff93e6)) (q (w 0xbfc4438559056e 0x27cc14888eb0b12 0xa461c48a2f12ee 0xf5444b85b9113d) (w 0x1644147829105ff 0x49424d806f03e6 0x2312037c00701ea 0x116458782bb023e))) (q (q (w 0xc3c11386790542 0x12341ea8abb03c6 0x246c47f88a5129a 0x18c432086451c4a) (w 0x1c07a812500de 0x179c415406f8712 0xbd2197ca2f0613 0x169c4c2832f07a6)) (q (w 0x218c29788df130e 0x185c686432f8cd2 0x1564266853f0d22 0x19a4517897713e6) (w 0x7c41ac8164866f 0x22d40a684950232 0x11742938b970afa 0xb3c16485cf14c6)))) (q (q (q (w 0xe8415b8693097e 0x164419b83af07a6 0x1b444ec87e7065e 0x1ef43da87b90e5e) (w 0x264c581854f0cd2 0x218c297890b11be 0x46609281770712 0x81462885e70069)) (q (w 0x25342df89a1029b 0x1914712891b1326 0x46608c86310c82 0x59654a862d0411) (w 0x169c4d08973040a 0xc2c29141f18936 0x116416284310a8a 0x2292164cabb03c6))) (q (q (w 0x23fc16482938526 0xb241ea82928593 0x46448d81f1135a 0x278445b41f18712) (w 0x24b2149c2e50126 0x104c3ae82930ec6 0x148c34a87bd07c2 0x15642a285a70a7e)) (q (w 0x19a44bb89f3066e 0x11dc10283848527 0x265447182f48593 0x9cc17483d30cd2) (w 0x243c46482f485d3 0xebc1e982e90592 0x19a40f981770526 0x18842be85ce83e7))))) (q (q (q (q (w 0xcdc0bb8abb0522 0xbfa148c389145e 0xebc24682c90d92 0xa4e24d85910522) (w 0xf5414986c91111 0x7cc2c8848d0522 0x1bc08c849b03e2 0x2b7c3a441f1800e)) (q (w 0xa341d782938666 0x2c3c08f88c503ba 0xa6418782271342 0x246c47f894d091a) (w 0x18c432086451c4a 0xe24037811903e2 0xb46d6800700c6 0x1be4ed82da80c7))) (q (q (w 0x22c208cc5c512b9 0x2c240f741f19c42 0x2fc20f7c95312aa 0xb6e334869309f2) (w 0xf841cb8275126d 0x169c2fa895705b6 0x179c2a2823503de 0x19a446a8a2f0cf6)) (q (w 0x223c08c89530c82 0x466003890501ea 0x19a4349860b12b9 0x10840f8893683df) (w 0xb9c0f783e1072e 0x3d4447811907ba 0x255208cc64111aa 0xddc2df8937029a)))) (q (q (q (w 0x14bc2d988f112ae 0xfc517414d8cd2 0xb243dc83af0fce 0x254c4aa8b091732) (w 0x19ec2a286d2807f 0xc3c14941f18cd2 0xc3c1808332846b 0xb9c20e81ee84eb)) (q (w 0x1b2444741ef91aa 0xebc13a893703de 0x169c4ab848d03e2 0x4640a68953007e) (w 0x21b448289630c82 0xb6003802d00c6 0x19e42df85c516f5 0x96c1a28dc50c76))) (q (q (w 0x21a4438837d079e 0x261c1138354807f 0x12143e485ad0eba 0x162c27382a70a56) (w 0x22d433c83f9023e 0x77449e830d0c76 0x31ec12d83451b8a 0x237c4c983cf17a2)) (q (w 0x218c2978a451216 0x10a2031c3890c9a 0xa8422f845703ba 0x1714242827704f6) (w 0x19e449284e70b7e 0x4661c48dc50cf6 0x53649285c5125d 0x191408c81ef879e)))))) (q (q (q (q (q (w 0xfc03186310c6e 0xfe016800701be 0x16fc202826517fd 0xf3c1be887110ca) (w 0xb74202411990d2 0x14bc522815111be 0xe24326886300c6 0x5365cf814c80c7)) (q (w 0xe240a68bc904ad 0x4640f780630c62 0xfe0168007007e 0x28f4031c5331aa1) (w 0x466434837d079e 0x96c1a28d011b81 0x83a0a6c389125e 0x9cc49481ef88ee))) (q (q (w 0x1fc463a41f18b5a 0x1f043e287e50f3a 0x249c58e85270aea 0x96e246849b1202) (w 0x22dc5be82271219 0xc340ee81ef0ae2 0x96c3b28dc1080a 0xe240a681f1091a)) (q (w 0x37042c586ee829b 0x16e44978265868a 0x26820a6c389029a 0x53449a81ef04ca) (w 0x16b4497414d8712 0x24ba13ac25b1252 0xf3c13a827b8b72 0x126c08c814d0527)))) (q (q (q (w 0xdf424d80628233 0x2e7c2998b8880c7 0x21a41be83cf00c6 0x15e413a40638936) (w 0x19b418e8b86829b 0x24bc67d8b3d050e 0x117c162814d0b72 0x218c0a8829308b2)) (q (w 0x320c494414d8712 0x2e7c4938b1d1202 0x2f2449742758936 0x25046d388b88527) (w 0x89c3e342c99132 0x123448a894717ae 0xa3422c83e10592 0x33ec0818b8902a2))) (q (q (w 0x151413a8bc90526 0x190c31883890cf6 0x7213ac14d0c8a 0x24a448e822704f6) (w 0x191413a83cf1202 0x37c031814d0c86 0xb4003803f0232 0xa9c0a881da803b)) (q (w 0x137c10a85790a7e 0x28bc4bb85a70ab2 0x28241e7849f066e 0x49452288df02ee) (w 0x218c29786810c9a 0x1c2a01fc3890c82 0x4f4493888b023e 0xf8429f8345050a))))) (q (q (q (q (w 0x115c2ac81af02a2 0xa841538abb08be 0x16442d385ad042a 0x28bc4bb89f30522) (w 0x1904431852f0d02 0x24ba01fc03f0712 0xf3c46682b7097e 0xafc1c4803f07a6)) (q (w 0x1c00e86810c82 0x133428b401d805a 0x15640a882a1055a 0x25dc33d81ef042a) (w 0x18e3348383145e 0x1564266853f1a19 0x25dc33d82650206 0x4662d386690706))) (q (q (w 0x1a4c2fc8dd103d5 0x2572092c48d0cd2 0x7409ec91f0a42 0x2a34581401d805a) (w 0x2bc00e402d81ea 0x2be0e68b1a803b 0x53608881b913bd 0xbe43368c2f0861)) (q (w 0x76e22d843305de 0x79437e80af1091 0x38b4295888b0f92 0x7960d7891d022e) (w 0x1494125857f1219 0x1b4450c81431652 0x1f04578862f0dfa 0x14ac70d865f0f92)))) (q (q (q (w 0x3bc08b830f00a2 0x16b4497894703d7 0x35441be83710b4e 0x4dc00385b30a66) (w 0x116a13ac6ab003a 0x214c47383d50866 0x13433683e11132 0x279c05681af039a)) (q (w 0x45c715893900a2 0x1d9a026c0ef068e 0x2fe2028ca830fca 0xa6449e41cd839a) (w 0x240c4a385c50562 0x13407780071282 0x9ee00e86ab04ea 0x22fc44f86e9011d))) (q (q (w 0x17141a480ef029a 0x9ec1b8865d0a66 0x23e355801d026e 0x249213dc37d1add) (w 0x45c36682858b8a 0x24a448e89010523 0x251a149c13704f6 0x6bc2a28ab5022e)) (q (w 0x14cc2df857917fe 0x24bc1be83cf0cba 0xa663558293026e 0x42412280d106bd) (w 0x2ffc0c08b4f04ee 0x31ec2028ce71662 0x1aac1e78cfb0636 0x16fc49780d186e2))))))) (q (q (q (q (q (q (w 0xdc432e85330b8a 0x1c13a808f0532 0x23e355801d026e 0x111a0c0c62d1529) (w 0x50a13ac1171c32 0x1f2459486fd0496 0xc3c29582a91c36 0x14aa14cc0ef022e)) (q (w 0x11dc0b2425f84be 0x2d432e4165840a 0x24f409f8986816b 0x44412f42ad82ca) (w 0x190c02680fa857f 0x74355808f0c8a 0x1234364817e81f7 0x240c07d893d055a))) (q (q (w 0x1c077804d1282 0x191432186ab003a 0xa44497404d811e 0x251a07dc929123a) (w 0x151406f8bc918ce 0xf3c5308dc5173e 0x18c435580fb06fa 0x1c32286430c6e)) (q (w 0x3ee026808f003a 0x5340d7828d1155 0x45c5cf80df13be 0x240c1be83cf1b8a) (w 0x13407d89011192 0x18c4355801d000e 0x13604786450c6e 0x23e08881b113bd)))) (q (q (q (w 0x1aac1be83cf173d 0x5fe1fc826c81f7 0x1ee436887e71055 0xfb44f941b18f7a) (w 0x6c458185230a8a 0x19a41028c510bce 0x2292146c94d127e 0x42c5268291815a)) (q (w 0x23141ad835d1042 0x18ec334814d1856 0x10344d042ad81de 0x148c15081b108ae) (w 0x151427385e7090a 0x160a164c67b0cf2 0x6c43f38b031a42 0x314419c85e70e9a))) (q (q (w 0xb3c1ac42e9840a 0xe8445b8411033e 0x5344d08c2b0352 0xba44d08093085a) (w 0xb241d783d307aa 0x14cc2e285b3055a 0x7ac14683710cba 0x3bc02686ab026e)) (q (w 0xffa049c007003a 0xb1c594822103fe 0x38641548351069e 0x3bc08b830f029a) (w 0x25dc29f8448833f 0x21120d4c6690cf6 0x1ef436881ad835a 0x2b458182af022a))))) (q (q (q (q (w 0xebc1f683a1051b 0xadc5f882db0352 0x24e44a688d111d6 0x6a60cf80ef0d56) (w 0x1974154c5bf0a65 0x24c0d482ad86e2 0x7402686ab026e 0x2de08b80b68127)) (q (w 0x12641678d3113bd 0x1a4c16d85330b66 0x103432e84bf035e 0x2dc48183710822) (w 0x24c48d88c90cd2 0x7409b800701de 0x3712049c04d0d56 0x18ec3348935079e))) (q (q (w 0x1742808a708353 0x5142b58445056e 0x32c0c881b909b2 0x1bf43e880af1092) (w 0x14ac2aa87c913b2 0x24d44668b1503ca 0x19e408b834706fa 0x6a4355867b0a8a)) (q (w 0x164405a80cb81be 0x2d5a0dcc6ab026e 0x8543e482ab0eba 0x89c0f282930a56) (w 0x1c1be80cb126a 0x6a433c8117068e 0x24c0dc86ab01be 0x117a065c01d009a)))) (q (q (q (w 0xa9c150834503ca 0x197429985c5090a 0x19ec33c84e70196 0xd1c355801d026e) (w 0x13404980df0352 0xf541e78b148197 0x32e00e80cb0373 0xdf420281d90521)) (q (w 0x1aac49a88ff118a 0x16cc2a8833683cb 0xa4629982a70542 0x222a149ce2913e5) (w 0xa4c1ea83cf1a9a 0x1c065814d03ca 0x7408b8093009a 0x155416d869a8197))) (q (q (w 0x24d44668b15056e 0xdf42c5834483cb 0x19e427385f503ca 0x37c0d486ab0cf6) (w 0xaa45c441a98372 0x1a6a0dcc6ab06fa 0xadc5f882db0a7e 0x23344bb89f311d6)) (q (w 0xaa635581b9126a 0x222c155c1c51c55 0x6a415483d5079e 0x13400e81370196) (w 0x10346bf40cb8126 0x25dc48e81e506e2 0x144f986ab145e 0xa9c10a41a981be)))))) (q (q (q (q (q (w 0xdf413d834503cb 0x37c0028a2f0352 0x1562002c6ab026e 0x103429f84d903b2) (w 0x25dc4f983710822 0x24d4466891d036a 0x5dc3b541a98d56 0x3444a68337029a)) (q (w 0xdf432e85330b66 0x1aac09b80050352 0xb3c698828a800b 0xe841cb8371085a) (w 0x24d4466891d038a 0xf4c1ea83cf1116 0x2472002c6ab000a 0x1415483cf055a))) (q (q (w 0x7409b80070196 0x16049804d0d56 0x19740dc82910909 0x9ec065c977145e) (w 0x246c457837d079e 0x1c04980051202 0x134355801d026e 0x3ec5e489c2800b)) (q (w 0x25340cf8935079e 0x18c432086451236 0x1aac00e8007000a 0x45c0784005809a) (w 0x1b443f28308809b 0x15143e487c10cfe 0x6ea049cb970a56 0x64c28a847d021a)))) (q (q (q (w 0x1f9c59b83390c5a 0x8143de87b90da2 0x2572078c0ef0126 0x151461d867f0bde) (w 0x3c4232852309d6 0x24c4a7865f0cd6 0x6c429140f181de 0x314433d85e70a8a)) (q (w 0x3c610280ef01e2 0x119424985b312ad 0x276454d85270a56 0xebc19c87490e9e) (w 0x8140b2895301e2 0x3bc003894f120a 0x2572003c005003a 0x1400389550b72))) (q (q (w 0xce2003c00500fa 0x14ac1d787c90da2 0x4f200ec2050126 0xef2002c005000e) (w 0x2fc421083b7008a 0x1161138e1a800f 0x14ac578883b1929 0x116415082b680fb)) (q (w 0xf540f18abb145e 0x268c2da81f281e3 0x14bc4c480f51752 0xe24078889b10c6) (w 0x1447689590d56 0xf3c144803e81f7 0x153c07d803f9256 0x1f44dd80f11136))))) (q (q (q (q (w 0x1aac476838910c6 0xb2207dc00512b2 0x354425f85330b7e 0x226c1b8840d07aa) (w 0x2dc05689111286 0x21dc47680ef002a 0x3ec03e89bb0cd2 0x5600289590d56)) (q (w 0xdf41e7849f0195 0x26ec00a892b0ee2 0x1aac47680fb00fa 0x95200ac00512b2) (w 0x20dc39787a3065a 0x98c3468911107a 0x55416b83e100ba 0xf540f18abb08b2))) (q (q (w 0x177406f80f51136 0x26ba03ec5db0bb2 0x11dc6c640ad8b72 0x1f40568997016f) (w 0xe24431852f1312 0x1f635585db0bae 0x354429985c5135d 0x21dc08b894306e2)) (q (w 0x42c002895900fa 0x11dc14f407d802a 0x175c056899703de 0x45c4a140ad8bb6) (w 0x16cc2df887701a2 0x2b44c485cb0a5e 0x24ac1be83cf1aa2 0x144ac86ab00fa)))) (q (q (q (w 0x165c0f9407d802a 0x2a9405b89970b82 0x226c07a8b030f6a 0x218c29780f11312) (w 0x176447685d70712 0x144ac86ab0bb6 0x2de1678498815b 0x1a4c16d84bf0b3d)) (q (w 0x22ec6158371142a 0x23b408b81111286 0x26ec334810b0d56 0x218c056803e8197) (w 0x26ec06588770712 0x1aac476801500fa 0x1a3200ac00512b2 0x20dc29585990696))) (q (q (w 0x28f201fc7c10fde 0x29842a2837d16da 0x28646eb892b079e 0x176c2ec85dd007e) (w 0x19044dd86310d56 0x19144a186431346 0x160028959002a 0x242a00ac1ed0671)) (q (w 0x20ba01fc8670a5e 0x1cbc3f3825518ba 0x30743de87b90a0a 0x2142458bfb1986) (w 0x55c6dd805d0ffe 0x14c4064810b0242 0x59406f8477040a 0x40188917131e))))))))) (q (q (q (q (q (q (q (q (w 0x104c71088c080fb 0x1f44e3860507c2 0x59407a88a103c6 0x245c6d685af131e) (w 0x25241bd89310062 0x14000887d06de 0x3dc3e68ada80fb 0x1400089be815b)) (q (w 0x1400089a900fa 0x32629f886e80fb 0xe8451789f309ce 0x2fc42d082db0c1e) (w 0x32e47b88eb056e 0x26a4068c5a5137d 0x403e899d01e3 0x47c0bf407d800a))) (q (q (w 0x263c2d789be81f7 0x5fe002813d9352 0x64e09082251c35 0x26fa0cfc1dd0ed1) (w 0x23dc0f181a98a32 0x14000813c836b 0x9543a9834e827b 0xb5c1f0805d0216)) (q (w 0x2aec22c815f02b2 0x37c45083d503c6 0x41878209005a 0xb6102849b0a62) (w 0x4b40f1854f1141 0xb44a481a9025b 0x4018891711ee 0x216c3ce81bc805b)))) (q (q (q (w 0x101413f81e70f72 0x11dc0168931079e 0x245c47b887d027a 0x1f400280010062) (w 0x191c065402d8afa 0x78c0818bd080fb 0xaec6d388c08197 0x23dc22c845f167a)) (q (w 0x774460413d879e 0x141c513852a8353 0x79c460885b023e 0x153c09e81af03ba) (w 0x4f647b80cb1142 0x26a401680d11339 0x3ea016c0050002 0x60405640d1861e))) (q (q (w 0x2d420c0c0f708fe 0x12f413341b9838e 0x3dc6dd8a4b0972 0x4083802c8377) (w 0x344460402d800a 0xdbc0688948838b 0xb400089b281a3 0x39c108402d800a)) (q (w 0x89c09f82330cce 0x24c44a486a5061e 0x245c43e837b06de 0x25220f3c9b30062) (w 0x2aec0da82d7177a 0x67c0ae88c0836b 0x2e5c4a4847f08fa 0x153c09f8a950f6a))))) (q (q (q (q (w 0x228407a8b030d92 0x21f46d68205036a 0x15d44d98031122e 0x1fc4332415d83ce) (w 0xc3c10287590e56 0x47c0d48458833f 0x67c734835107c2 0x12fa0d4c30f044e)) (q (w 0x28ba0dac40d0c92 0x23040ee8bd90c42 0x67c1138351023e 0x24c44a489c7061e) (w 0x21f41bd836f03ce 0x26744d98031122e 0x25220f3c98f0b76 0x5740d489c7036a))) (q (q (w 0xc448b88f710fa 0x263c2dd899d1366 0x142c25b415d83ce 0x120c369866b0912) (w 0x37c0a8814f090e 0x369c4a48c7b199e 0x22840ee85451182 0x32c2bc8bff099e)) (q (w 0x79c0ae893114ee 0x263c47b887d0b76 0xb44df89b30062 0x40028107000a) (w 0x53e1878da08197 0x3d443e836f1292 0x1d244ed8d3282a3 0xc3c119833301b2)))) (q (q (q (w 0x4ac5f440d9844e 0x3814460415d83ba 0x21f406c894902ba 0xc448b815101ea) (w 0x3d40a740d99366 0xb3c6a78358829f 0xadc0a78949085a 0xb40a880d9138e)) (q (w 0x23dc1d083d3075e 0x24c41ea88a101ea 0x36600280cb079e 0x216c2b4808b1ac9) (w 0x2d4450c81c70fa6 0x38142a78b031182 0x3d406c844d089e 0x263c45089310742))) (q (q (w 0xf54002887d11ee 0x32e00080cb079e 0x1d544e981610a79 0x2bac450858f0982) (w 0x36ec237847102f2 0xf8415d80df01ea 0x197c22d85230a3e 0x2f2426785450c72)) (q (w 0x26fc2f68ce514a6 0x1ed43f18ced133a 0xc3c56f81dd0466 0x3444a488c1044e) (w 0x23dc4d9848d06de 0xca40e2894881a3 0x252206cc8f7073a 0xaec25a88c11c42)))))) (q (q (q (q (q (w 0x17420a7c3e111ee 0x1644068812d01b2 0x3372068c2470936 0x23e44ce885b00e2) (w 0xb5c4df86691792 0x23040ee841308b6 0x89c1878b0f023e 0x1c6246836f1292)) (q (w 0xb9422c80a71339 0x23dc06889c700e2 0xc448b4071825a 0xb46d68071014f) (w 0x1443e89b30196 0x11dc65e8bfe80e3 0x2522068c2470afa 0xcf410c813d096a))) (q (q (w 0x2f24267863b08ae 0x26fc1bd88f719ca 0x3461bd80d1133a 0x24c4068800f122d) (w 0x26cc065802d00e2 0x2522007c00510fa 0x26fa038c36f046a 0x1c40a7845d05e2)) (q (w 0x24c409680f5091a 0xf541e783a11142 0xb400783af07a6 0x1447b887d0196) (w 0x3e0008005020e 0x5c437d81c11141 0xafc12a88c10e5a 0xc8442d83ad00da)))) (q (q (q (w 0x111426783030cda 0x2302016c8f705ae 0x26a2038c1d9029a 0x309c41540cb8b5e) (w 0x2a0c50c87e50a46 0x1ef437e81cc81a3 0x23040ef8b0310b6 0x3bc03888a1011e)) (q (w 0x230403682be80e3 0x2524203840b10b6 0x1c422c83e104ea 0xc2036c0ef11ee) (w 0x23e48b80051366 0x230206cc1af1c55 0x25240ec830d01f6 0x1dc63d8bd1067e))) (q (q (w 0x230207dc8f701be 0x2cf45cb8cd10222 0x32145ff821d0a8a 0x22841a48930825b) (w 0x1ea09ec3cf07aa 0x5bc04b886f0a1a 0x1ee0c6818f02e6 0x267204bc005020d)) (q (w 0x133c0168ce5040a 0xe3c49880ef11ee 0x116c4df8137048e 0x3bc0a688c10816) (w 0x4dc123838f1262 0x24c40368071005b 0x76a0a7c005001e 0x73442d81df11f2))))) (q (q (q (q (w 0x23dc4ce80d10dea 0x28ba0a8c40d01de 0x230409981510be6 0x3bc02582930222) (w 0x136113804c8097 0x1ce442d82e1049d 0xd0c360841703fa 0x4dc06f80ed00ee)) (q (w 0x44647b89791366 0x116c2a282f10861 0x26fc08880d918ce 0x125446083e107ee) (w 0x1fc42cd83a306a6 0x18b418a83170eba 0x1f243e28725061a 0x23dc2958ab31c36))) (q (q (w 0x89c0078117000a 0x16ec4df40d9829e 0x4dc07d8247025a 0xc6c5398005001e) (w 0x1406c894906ca 0x17425b40d9829e 0x7f4244850d04a2 0xd0c2cd885b08de)) (q (w 0x18b43f880af0a3e 0x1bcc39287b5061a 0x14ac5598e1b0f8a 0x21bc29a8117044e) (w 0x1dc63d8c691292 0x139c2a2813701be 0x2da2088ca09145e 0xc6c324840d0f86)))) (q (q (q (w 0x444633415186ca 0x5444a48a090a8a 0x3644e38591048e 0x29c0078005029e) (w 0x5fc08380051366 0x1409e8005131e 0x5c3ee40d9801e 0x362088c01b0022)) (q (w 0xabc0d640d98002 0x14e4365413d8da2 0x70c293852308e2 0xc344ec8a9b1b3e) (w 0x6b41b187490e9e 0xe8445082af047a 0x25e44d983af07aa 0x5464d4864b11ee))) (q (q (w 0x43c0a8802d00d9 0x1c412f810b022a 0x230414c89490816 0x24c40778073057e) (w 0xb606c8005001e 0xe843e4813d1141 0x53c29383af07aa 0x97c0168115091a)) (q (w 0x25e44d980d900e6 0x1449880ef11ee 0x4002808f001e 0x1342016c001012e) (w 0x28643f28b130a8a 0x15c06f829b08ee 0x15e08b807308ee 0x267408b86cd01e1))))))) (q (q (q (q (q (q (w 0x1401683cf00ae 0x32ba036c00f01b2 0x115c22c82d7035e 0x23dc1e78219096a) (w 0x32140fe836500e6 0xc6c07d8a73025a 0x91c036894906ca 0xf3c06c800f026e)) (q (w 0x26cc0538005005a 0x40028107000a 0xe8414688a0805b 0x252402583af07aa) (w 0x267403e89a9009a 0x23dc4bc89b302ca 0x26cc053893101de 0x1f436689a88097))) (q (q (w 0xf3c08b8057133a 0x2d3c5d1404d8096 0xd9463d83ab0822 0x15e50483cf11ee) (w 0x15c4a4804d014d 0x26cc50289c70096 0x3640078137000a 0x257a007c001005a)) (q (w 0x16002800f0002 0x2242f88419050d 0x1ce2007ccf10c0a 0xcc410582210d6e) (w 0x1d74368883b1602 0x6ec29387c915e2 0x81405686c100d2 0x46c187819307d6)))) (q (q (q (w 0x16bc4c7402d81d2 0xc64232404b8b5a 0x1f5c2938c951b5a 0x1d3c4ec89e51536) (w 0x3bc19c89df0e92 0x5b2026c1cf040a 0x1c145198ad30582 0x1b040048cc90e72)) (q (w 0xecc1d88a0d023a 0xfc44fe81bf0476 0x15e07380f705a6 0x1d244ec89e505c5) (w 0xc3c14b8335074e 0x1b61f589e70236 0x185c2a980351279 0x264c67885e70be2))) (q (q (w 0x171446f8985130e 0x1c6142804b0d52 0x14ac29180570c31 0x1cbc4ec8a9b0082) (w 0x36b43f587e30fd2 0x42c1dd407d96a6 0x18ec0688093106e 0x55420d8d40811f)) (q (w 0x4ac0ea8b3306be 0x23c06f8057116a 0x179c1bb86790c76 0x1f45a9858310e2) (w 0x262432283470302 0x261c2ba820512ca 0x23e00282d3112a 0x27345fd8dbb0419))))) (q (q (q (q (w 0x1cbc4ec880d0082 0x197c2c187eb0fc6 0x151c33f867b0bce 0x2624002808f0a8a) (w 0x261c2ba820512ca 0x1aa402585c5130a 0x67c734408f80e2 0x250204bc3eb0127)) (q (w 0xb649c89a3005a 0x26144c380971279 0x1404780a78b8a 0x1c4a038c0710096) (w 0x1b0439789e50172 0x38408a810d0276 0x11fc23e87db0fa2 0x15b45a88ab5160e))) (q (q (w 0x19ec2f3854504d6 0x23e00281cf0cf2 0x2438983990e61 0x4340bd87a313ca) (w 0x1f4407080ed022a 0x2d4455a8b070fa6 0xa12004c5750ada 0x182c2a9407180e2)) (q (w 0xba2056c2e707ba 0x19a4056889501ea 0x171446f89851326 0x364205cc3af0d52) (w 0x31443a685e70fce 0x2e206cc2050672 0x149a05cc0710096 0x27642a6854706fe)))) (q (q (q (w 0x39c07b87e300fa 0x1cac0208a3680fb 0x1d3423f831313b2 0x7454a8dc30e92) (w 0x36b410289fd0672 0x552078c005009a 0x1d3406f872b11c2 0x18ec10f833101b2)) (q (w 0xddc5998359061a 0xf7409581d5082a 0x261c44a88b510e2 0x81402685c511be) (w 0x144fe82d30d52 0x17144c240fb875e 0x1c402580b901f6 0x22d461982e68173))) (q (q (w 0x67c17588d9112a 0x264c49e8641061e 0x171446f8985130e 0x29c00240fb800a) (w 0x1c402580b901f6 0x1f143f88d1a80e3 0x109456c87a50fa2 0x11fc54a40a78d76)) (q (w 0x43c2a680a7040e 0x277c70e8b51022a 0x1c414240a78aea 0x1824064869480e3) (w 0x17c42f78553072e 0x19a447b8a2f0cf6 0x154a05cc6490d3e 0x1c405c40c98c2e)))))) (q (q (q (q (q (w 0x228407a801481f7 0x23dc07d83af015a 0x1c4498899d040a 0x5603889c70d3e) (w 0x4542a687c104f9 0x2d4c0688a951c3a 0x1407781cf13be 0x364207dc575040a)) (q (w 0x1d342a387e718a6 0xae4189833500d2 0x11f423f83b30762 0x41e2ba8205152a) (w 0x1f9c2a28a9d1b21 0xce4315874d00d2 0x31bc4e6810701e2 0x7439387c10fde))) (q (q (w 0x3ec2ba820501a2 0x1fcc637401d800a 0x152068c6190092 0x2e945df86c11992) (w 0xecc1d88115021e 0x73c02689df1c3a 0x81454a847d08fe 0x151c62940558aea)) (q (w 0x28643f2882b0a46 0x12408387271506 0x2a5423e8527139a 0x141d98575040a) (w 0x31bc18986b481e3 0x1443f883350fee 0x1f243e087c50da2 0x1d2028c575040a)))) (q (q (q (w 0x1b6c264843f03a2 0x19845fd8c531922 0x1dec6e180691b22 0x2a0c189872b0fce) (w 0x27f419c8a370e9a 0x149c4e680f10092 0x2a5423e847f00a2 0x1402a8575040a)) (q (w 0x2e941518c5280a3 0xce42af882b0762 0x1f042a386d10fca 0x1442958b970f92) (w 0x8140028a9508fa 0x1c040b340518aea 0x14f455487af07ca 0x346462c85090cc2))) (q (q (w 0x1fc43e8883b0ad2 0x1f144ec8af103a2 0x14742958ab50f82 0x15c60380d108fa) (w 0x3bc07b80e700fa 0x26cc00282d300a2 0x542ba820512f2 0x26a44ce8931068e)) (q (w 0x7d200ac04b00e2 0x1a423e87490a8e 0xc3c14b8a91066a 0xb7c560820a80ab) (w 0x34cc02a80f71b52 0xc3c113819f0466 0x26a410280151292 0x26cc4bc8931133a))))) (q (q (q (q (w 0x56002804b00e2 0x8ac69983e30005 0x7fc101875d1cd2 0xc3c29180690f7a) (w 0x16e400a4003844e 0x19ac2aa867c8097 0x12c2dd898e80ab 0x17144854015802a)) (q (w 0x32200ac015122e 0xc44248404b8be2 0x1c6199862d0626 0x1ef43da86d1154a) (w 0xebc0ff82030a46 0x19dc5178c510a8a 0x268424686690096 0x265c471896904e6))) (q (q (w 0x2f9203ac6a902ca 0x12343f487991536 0x26ec4b98ced03a6 0x36b424d89a1135a) (w 0x238c4fb88e680fb 0x33c433d804b0a8a 0x32633486a90b5a 0x7e431f85410a35)) (q (w 0x185c0258d770032 0x6633486450d52 0x12e44c8c2d112d 0x12c056855505f9) (w 0x32400c86770a8a 0x1d407a807d0cd2 0x1aa42d6857b0c8a 0x1a141f28ba48033)))) (q (q (q (w 0x2e942cb40758d12 0x157c03a86290cc6 0x151c36887f11076 0x1f243e28af10a9a) (w 0x32624689cb0da6 0x3460b2896904e6 0x28e2078c2050f75 0x1f64471841502de)) (q (w 0x214404080790146 0x2c1c09581d102aa 0x12341bb8b67116e 0x9cc4138cad00ae) (w 0x12c2aa80f1132e 0x37c16985ad0a8a 0x1400c80d11b5a 0x12e2f785f10bce))) (q (q (w 0x15c45c84151665 0x36b447389a310ea 0x2ccc45b40fb81de 0x209c3448b7707c2) (w 0x1f0457881d31076 0x18ec32f80fb1396 0x16b42f8804b0cf6 0x14354801901a2)) (q (w 0x20844f28cb28097 0x2c4c1bb82770f6a 0x19144ca887501f6 0x4ac1dd410781de) (w 0x6fc41d8377116e 0x27dc5838af1104e 0x197c083848d1396 0x19fc33c85450c76)))))))) (q (q (w 0x6406885ad0096 0x161a025c0050d52 0x81423b830d1b7e 0x214207dc99501f6) (w 0xb340e887d9017e 0xd64583804f0646 0x106c28e81551666 0xddc17381d50256)) (q (w 0x209c44b88b717ca 0x74c3ce899711c6 0x272c3e087c51432 0x187c31080fb091a) (w 0xb4c2d685e70be2 0x1aa40688dad01be 0x6400283af13fa 0x17f)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121),(1,17614360279955127024219283512006877204),(2,2072640),(3,5192928284428498092626627888693407),(4,172883715272962923570397380354260311736345),(7,5192928284428608827139213946536095),(8,119860593524869),(10,9335137967774551179336),(11,119860593524871),(12,5132066196709629907942579611541545),(13,119860593524883),(14,23386847497475504384255635818965498016301542875156),(17,262474421894926798029815169030),(19,824248351939559476),(21,136900472537128),(22,38218996591831797263545047892955144233),(23,544758906216522944908151144581),(24,16644382826),(26,3984960646211910934569),(27,6493907013966452818001),(28,136899398795288),(29,1612345298024652847),(30,108313439436965),(31,9187455922190305001496),(32,1540393803033378823),(33,5192928284428571879601821738836088),(34,463901001544704022),(35,1643850149081956356),(37,344407132433983802495711780251187926179881),(38,38387121307834330311368729),(40,344386858968613274727620877616335850643476),(42,1139540462795194525),(43,314468808947969358342757015573),(44,14905446628856175190060),(45,4016352904779426658705620790739079),(49,12857067688863428799897822243467063441193097126975153296416841),(50,1477220814515675143),(52,414360306131959828),(54,172881056715492446379174714737426616713222),(55,1860040526133649446),(56,3992252636027388344192746876174406448268345348),(58,7748194942240954521428800699899948),(59,1116978479696379925),(61,337596665832684889929569260769164446015608),(62,42540448223623816982522560107635875861),(65,819740904289386517),(66,40136872591368),(68,9445881522747994398879),(70,1148519070989205558),(71,348491185633475589305971027304132492206105),(72,348491518001475304880847076119080573583517),(73,3800484176835083935785),(75,38387195256942960648298537),(77,136350784110657),(78,2147721238),(79,7221171720671603306937673113214997),(83,17614360282423148642182136709993668628),(84,2064632),(85,631406246227570903356657623197),(86,633902378470253106081599602845),(87,1261030437330010129),(88,56629748334600),(89,6247616059698279057990599152410644),(90,9445854497301939552408),(91,1080995317645164711),(92,77078356169959118277632120),(93,7674552683927042113669),(95,344407132434006097505898487688708323975209),(96,262470492037462823644113813510),(97,6678405983748827086872),(98,1116978477548445716),(100,314467902511863574600312234004),(101,1117025212228894822),(102,16711491656),(103,3800470670434248212505),(104,5050916747321659008682462615511060),(105,50581897207830),(106,50581897404447),(107,9334881263145278742681),(108,5192923331756370241039654143205396),(109,5071211535724598421478847825551515),(110,63475357754257671850197139),(113,103367253083034217726754820),(116,69823350890518),(120,3984951634066061828137),(124,163423802254450952530827460612),(127,77380587633873822646468701),(128,136901412061238),(134,1842008533156159492),(136,981897982156275784),(137,17614319630945720442027993338986151940),(140,5192928284428608822634514807693465),(145,1067455377946484898),(146,5192928284428497916920814230757417),(148,21924754884957640399176456480648775718303651340316),(151,1384554),(153,9408956492908697215096),(154,100066162565253),(156,235852357902357),(159,38387195256937462955843604),(160,14647012062338903851012),(164,314468810239245953700062273557),(166,2080579604),(177,2150128559605231334346751075393563),(178,454903698095939604),(180,13208364209366676987945),(181,136902687784984),(186,8781690634857772146854),(189,229255087431757),(190,470474342577095557939710771341),(201,30239925542919),(202,193530153893953),(204,1121482075967914012),(206,107603548566656448727916580),(207,11474338740137988890665),(209,67405731727066671241920652),(213,74960079298657450426835094),(216,12581165902558564524052),(217,9335119980315284979874),(219,50581897191446),(220,50579481198609),(222,1477220814515675153),(229,2398355975300804935697),(233,126039962567258168105705525),(240,16711491684),(242,631425893781194108419209396389),(245,77380587534750641922940953),(247,633901771609009859605614600265),(248,42540427931314016087094758308020035636),(250,8376897640729628997028321618444292),(253,60480052568137),(261,11363649248705133297709),(263,633901771609009859605614600260),(265,56631627423780),(266,77078356174462170833584300),(267,454917444608753700),(269,810742502202318980),(270,1026915284316102788),(273,32039965665502439132938244),(279,628947895684105556716598509716),(280,69520023853918550204661788),(281,56628540227591),(283,1080969474154995785),(284,1121528809641508904),(288,136900472766504),(289,69823350890521),(290,1035923583082487942),(292,136904701181992),(294,139654688727166),(299,136905305661512),(300,1035925232752582793),(301,8412526037910371770420),(302,1026906483658899521),(303,13745371906056),(304,633901771461422383023252086852),(306,5192923331458787757523917549543572),(308,50581897404441),(309,486444291670638660),(310,34088551858198),(311,55531511816214),(312,463924642386853910),(313,136905371730020),(320,1603468391099416653),(321,139654688710782),(323,102266259734690),(327,9445872433076642586677),(330,4021795574921199894565),(338,810740302977540228),(341,30238516125716),(344,136901412290614),(346,5192923328738667850969845393948700),(355,32989040255001),(357,9076626847213997645974),(361,4362510365),(362,131957436235919),(365,9445881522749001294014),(366,136904567226440),(371,1139514621251829917),(373,35737819324445),(374,56631627423764),(379,35737819324447),(381,851279847053607069),(386,108210298300744259745538086),(387,35737819095060),(402,328801260268584968),(404,633898145016036472503902929055),(427,77077212197062438848536726),(428,855785096552431766),(435,2064553),(447,262474421489111940856354586628),(459,1148522920622260386),(467,1842008532686258180),(475,1139514621721690274),(477,115461676867485037076070527),(478,633902378211913112409670434975),(479,35737819299871),(480,5152341163862081262357426180636820),(482,633902378470018916152197423266),(484,77075810226509984157679766),(485,9150296695276122333234),(506,210015244214303),(512,77075810226508334890238102),(519,65289115531152180200521864),(522,860288145685758111),(529,5192928284428498061084938158391454),(542,314467902216666120478404116488),(544,623990696688986379089479933980),(548,981897982156128310),(552,1720444884832018511),(554,139648446742621),(563,229254952984596),(564,126457663250566),(577,633901773896662832675353378978),(587,9298064320797154025604),(612,10920927390935567114248),(613,932334193106534532),(616,7221171720672784290419942993207364),(617,119860593524899),(620,77380661434359819338760350),(623,631425893781140035533712720034),(631,115461750888668854173556846),(650,1603336999258103813),(653,14631461010),(660,633898145016018457555637633181),(681,77380661434355418943291554),(687,11363487112520941248532),(701,15436906723),(753,14093884465204995448865),(757,200118431744044),(763,1121500773102297238),(768,1648378493358686254),(770,1148557009375518910),(778,1148518522441425049),(786,1139511323186667673),(798,569516195697485668369336287366),(809,1333162807554023462),(818,7261835529744121302002566739337252),(823,1531279403542552601),(826,76473007717346079250292900),(843,1153061708313116862),(844,1035927980457377815),(849,17249017982),(859,210015244230715),(861,1787965337157812228),(864,1823994134176776196),(866,463910897484898329),(870,463910897484898326),(872,3547445),(873,6174588948),(892,1603336999258365988),(894,3547417),(902,3547423),(917,3481897),(922,1783483730447679532),(923,14499618272979467206722),(924,1819512527466643500),(926,27716837426),(933,76776124413251055037677592),(936,125357747904517),(939,4686022467965317169190),(942,3547447),(946,101167217795220),(955,119687567306487366009823269),(958,1396151622304055327),(960,3547457),(971,2810185),(973,2892105),(974,3481929),(975,3514697),(976,5192928283521803781958850932129951),(980,1783494729120989230),(981,9408699767386824523935),(987,1535784104560762918),(993,77380661434325732129390767),(995,3800344565246635327510),(997,77078356138432821441503394),(1003,3514721),(1008,138548264091780),(1010,3416421),(1011,3481957),(1016,3481959),(1020,1143994578694602878),(1021,77380661294709194334920854),(1024,9445881514501053210783),(1026,131951194325124),(1038,131953476173845),(1040,609136019573626447386241253544),(1043,1026919681288339477),(1044,1531349228101337141),(1048,15385039458423552778281),(1058,51177427936563469212387987541813526534),(1062,68915560935102388437680265),(1067,725166961448943632),(1073,9335174032858675683481),(1079,1117012568181407864),(1113,711649014467035166),(1118,74355727132375418643136664),(1133,77380587633869427754893516),(1138,1121500773102297223),(1144,1148557009912266936),(1150,9408979020804116619421),(1180,1491011),(1209,1144039663100477509),(1211,1148557009912176828),(1253,22952075337),(1254,22952075343),(1260,3383639),(1261,3383607),(1263,17593863946260),(1266,3383679),(1267,69823149563926),(1268,8523276319),(1275,56631627579465),(1277,186933889433620),(1278,571992890830921759),(1280,139654688481406),(1281,9445854480806110543944),(1282,141295700869184),(1283,1153061709319733436),(1286,69825095778336),(1290,9408668240539762811030),(1292,3416405),(1294,684613120769458200),(1303,1153061709319864508),(1304,1720444884831707191),(1307,163424406791147737239764647940),(1308,57429843203460139597349006),(1317,252563344724350999821138575364),(1321,9445872508951536042172),(1324,846777897163399315),(1330,1153060609606778941),(1337,846777897163571333),(1339,8412562077158187901096),(1340,9445872513898734067869),(1345,3416373),(1348,9445872508949925167261),(1351,306273915075067924),(1354,454917442997878804),(1355,9334881264245931221140),(1357,3514709),(1362,3383655),(1369,3383318),(1370,6174277654),(1371,5368971286),(1374,1121498015665127448),(1375,11437553318590417354790),(1382,4685936903971114770473),(1383,3449175),(1387,9445881522749001547998),(1392,1603411766250586148),(1393,1387141674270367780),(1398,13134536697924198768681),(1400,3514711),(1405,10920927384338698674214),(1407,9334881264245931221125),(1409,22817447965),(1411,6174588960),(1415,315282213841453078),(1417,186923755470921),(1423,945824577910286286125187735596),(1424,1026930678417629238),(1426,846777897297813668),(1428,1387138925356941337),(1430,1121496924677243028),(1434,828761849185280148),(1439,210015244238899),(1445,1950087779065298969),(1448,6174277652),(1449,50581897388057),(1450,9445881522749001547966),(1452,100066027872310),(1453,10920927384338228887560),(1455,16912711773),(1467,1720444884831707167),(1468,3394507171931082620936),(1478,1144019871287582878),(1482,186923755315220),(1483,6174195732),(1486,3006791),(1497,27984953364),(1503,2150190453584585897409895756611588),(1508,9445872513900143747260),(1511,463926291855605782),(1515,131953610440727),(1522,56498842713674276153869891402828423189),(1523,1080943079768596521),(1527,1612345298226061350),(1533,1837526928325197890),(1538,65288783485255803959713940),(1541,138550680207383),(1542,77380587570812985120686244),(1545,125355601207437),(1558,463926293130977321),(1560,32038784983802034472189980),(1561,9408979023553700946079),(1563,247610980104290664207699984388),(1567,12027736547755672788998),(1568,1144034165945630846),(1575,614076294861681134167680811156),(1580,262470492148165809933201719312),(1582,200118431744049),(1584,9445881522747390484639),(1588,1153060607526084765),(1593,1261030437799796741),(1600,1603340847884836932),(1607,77380587498732848476881044),(1610,25636626539),(1617,1153060609606778989),(1619,14094897809210108141600),(1620,14831321110),(1622,1026940575633997924),(1628,1112492474201571476),(1629,195720251220036),(1631,9445881522748665594029),(1632,1153058408301519029),(1633,6896281739058151410905390025973766),(1634,1148557009375428796),(1636,14905446628855839596585),(1638,1148557009375109293),(1641,414375151082700808),(1643,63473212927219888730776961222961381420),(1644,9335169515514481582200),(1646,31133566412661804285370376),(1647,31133566403654604560826376),(1649,13134536697922923634724),(1651,75264044833085625088704680),(1653,1612349146651205705),(1654,13134545706773056495657),(1655,9335174030109158318237),(1656,1148557009912430780),(1661,103366442524835),(1667,131956026753228),(1669,9335178522162772680869),(1670,633902378359608698477062373582),(1671,77380587633837538762530870),(1672,72845455265533977341075596),(1673,77380661420849022000029855),(1675,136905372672152),(1678,1765480330611507246),(1683,22951682079),(1687,23622852637),(1689,170427993604115),(1694,9445872513900143747292),(1699,609131788111892360949530787975),(1700,56631023444000),(1706,27716804681),(1707,9335174030109896540343),(1708,4362313748),(1711,7969822189595405721735),(1720,1860043277731438630),(1722,9445818464107209556049),(1723,9408979025203304448222),(1730,454917443333423124),(1731,463926291855605780),(1733,19949305399692064763060228),(1742,23622950944),(1750,67),(1752,9445881521099398504670),(1757,1842008535035191302),(1760,9187325324955051303060),(1767,15975452360722967052326),(1777,4624924240484863793642370216673428),(1800,981897982155882520),(1805,30239925518358),(1811,463926291855622166),(1818,122105418783589787157012521),(1820,180325209153604),(1823,1441187619047604249),(1827,35736208482324),(1829,163423802254450953630540414980),(1841,1112492474403037317),(1842,3800344565246635327519),(1844,11437445230550093045801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9c02e821f16b5 0x106c418815506b2 0xddc17381d50256 0x21d444c88b908ee) (w 0x3ee1d7899511ce 0x15a416182cf1ae9 0x4ac20d851d06b2 0x22dc5f2837705ce)) (q (w 0x265c4718827112e 0x28640e9879d0fa2 0x272c3e087c513b2 0x27f405f80fb091a) (w 0x3bc6d6804b075e 0x6416980d101be 0x6635485ad000a 0x16b400c825b1251))) (q (q (w 0xc4ca4019802a 0xb9c33d800f0a8a 0xbdc44b88b71a26 0x24fc334864105d6) (w 0x5944cb88e31342 0x3e00289390d52 0x3c403e8545140d 0x22dc20c87aa8097)) (q (w 0x265432082f7024a 0x12c47189a1127e 0x1aa400285e70be2 0xc3c4a1404b801e) (w 0x38e403283311986 0x1fa43cc86d11536 0x11dc2c388310fd6 0x22da05fc939040a)))) (q (q (q (w 0x225c17b82e71866 0x3ee47189a1127e 0x1b4410b862d0661 0x330c1d387bd17f6) (w 0x175c3cc8e3900ca 0x81423b80bf1062 0x2fe07380f71272 0x2fc4d0864101f5)) (q (w 0x3c07a8005075e 0x1f40258cf081f7 0x1aa400780fb0b5a 0x272c71c8b1e801f) (w 0x279439e879f0cbe 0x1f8c3f4867b13b2 0x1407885870a8a 0x28c2025c477040a))) (q (q (w 0x25043da807d93ca 0x151432f89f71626 0x12c2f3867f0cf2 0x3ee2468acc8097) (w 0x2fc19583b30095 0x3ec139404b800a 0x34402582b1020f 0x3c35480050b5a)) (q (w 0x2fe05f81648097 0xebc05f8107127d 0x3e002800f0096 0x3c12d85ad1251) (w 0x3c2007c0150032 0x33c433d85e70a8a 0x16e400740198cd2 0xa3c2d6890e801f))))) (q (q (q (q (w 0x3c11c89010d52 0x194661400f802a 0x11dc3cf8a9b1c72 0x252424481748097) (w 0x141410f8221094a 0x1cd466485eb15f6 0x36ec35d86c10ffe 0x27643ce86070082)) (q (w 0x15543da87b910de 0x2a2404f867f1626 0x3d445080e701ee 0x26a42b9872d02ca) (w 0x82c2c385e719da 0x18b419883b1075e 0x1d3c23b87e915da 0x8144d989790096))) (q (q (w 0x1e5c71c4041800a 0x1a1458f85ff01c6 0x82c020869f138e 0x2bb4676862d0c52) (w 0x12c41d874f0fd2 0x3dc23b89791366 0x106002816501ce 0x189c1b182f304b1)) (q (w 0x55c28785f907c2 0x216c43786850d12 0x2304544883b0256 0x2bc443e81af03a2) (w 0x2c1c02b88a11292 0x3ec29380df01de 0x15144e386d305a6 0x18c431d865f0cd6)))) (q (q (q (w 0x145e48a53145e 0x26742f689791366 0x123424d85310082 0x344442d40659352) (w 0x2c1c2b481d10a02 0x27e2a28183030e 0xcc43e812b02ad 0x2cc10d80df01de)) (q (w 0xce2f68931181a 0x1f0450c8be51765 0x21f2068c7c50f3a 0x2cc01980ef03aa) (w 0x230404f80d108de 0xb9c05689c713fa 0x1f4458188a107ba 0x1f044ec86d11432))) (q (q (w 0x25e44d989cb0f92 0x1234298800511ee 0x169403283af1352 0x245c24d8041133a) (w 0xce00a800f1262 0x754021818502b1 0x23044e388a10216 0x2b341758b0f10fa)) (q (w 0xc3c16382f7044e 0xebc0198949071a 0x16944d4848d00ca 0x1044ce80050856) (w 0x3c2988931122e 0x1052019c0150936 0x5bc0c481a7012a 0x55c05d80790996)))))) (q (q (q (q (q (w 0x230442d812b0146 0x6bc0e8887d0a02 0x15a443780df00ae 0x155c3698b0716a6) (w 0x23dc4bc89b30a8a 0x10e00282d31142 0x157c2a6854719ad 0xbc15240658da6)) (q (w 0x4ac2c781d5031e 0x3bc5f2887d08de 0x2ddc460806501be 0x18e432f85fb0bfa) (w 0x154021867d09de 0x123424d85310bda 0x1f2436880fb1292 0x1f143ce87c11432))) (q (q (w 0x2bc441d89d90fa2 0x22842d289a91396 0x1044ce800505a6 0x26cc4bc8931122e) (w 0x3c019869f138e 0x18ac228402f802a 0x3442021c0650666 0x140442d80a102fa)) (q (w 0x15a409581d503a2 0x3bc28e887d160e 0xabc46084150086 0xf7417389fd01a2) (w 0x1f4441d802f075e 0x1f244ec8af10da2 0x123407d89cb1292 0xb4c45085a51352)))) (q (q (q (w 0x26cc019869f138e 0x267400288f712f2 0x5449889170082 0x178c5a8400f801e) (w 0x1a429187b513ca 0x16cc4c640158672 0x270c5708cf0805f 0x1f9c10280690c5a)) (q (w 0x3182019c5230f72 0x268449f88b70aba 0x7ac0a68033195a 0x1961bb865c8083) (w 0xc320852f127e 0x265c4ca89a110e6 0x1046d68033130a 0x1b4400a4003800a))) (q (q (w 0x266a00ac5230f7a 0x140018015040a 0xabc24a88448007 0x26545df82e70b36) (w 0xc444cb88e312d2 0x80c102862d0626 0xc1d783390666 0x1ed43688aa50abe)) (q (w 0xe00285230f7a 0x14bc019c64500c9 0x261c01688750083 0x21ec0208946805b) (w 0x19604b8041931a 0x24a016c0ef005a 0x341c02082db07c2 0x3bc4d389c30c82))))) (q (q (q (q (w 0x15542ab802f0006 0x3c4cd800f0a8a 0x1a4016899a80d3 0x15542ab802f0006) (w 0xe002800f0a8a 0xb62a9860f05cd 0x270a034c00f005d 0x269a049c67b0cd2)) (q (w 0xebc4e1866901b2 0x2564cd80938126 0x25d44d3813f0039 0x1b4020401d935e) (w 0x149c2958c950092 0x1d244f289d9009a 0x2a6c292847d1b5a 0xebc10283390e9e))) (q (q (w 0x266c00ec005003a 0xc0078069012a 0x6940d0818a809b 0x2565aa8d770ac2) (w 0x1043348ca30069 0xbc07789c3134e 0xd60078003009a 0xb540d180db1471)) (q (w 0x343404a88b70d1e 0x131c274830f077e 0x19dc46d893f0986 0x14bc33486410066) (w 0xd44c288271342 0x134017857b01be 0xe00780050006 0x140778065134d)))) (q (q (q (w 0x13401780031336 0xb44a34003801e 0xb61ee88f31386 0x229467885e70361) (w 0x81419c83af076a 0xd64cd87bd0da2 0x148c41485450125 0x7600e8005006a)) (q (w 0x1a400e82d3112d 0x76001800f000a 0xc00e80f5113d 0xe0078915001e) (w 0x26bc4ba8051134d 0x64c036401d9336 0x81400a854d061e 0x542d9801c802b))) (q (q (w 0x144c6899b135e 0xc00786a31b5a 0x251c1bb8c04802b 0x75401789a7012e) (w 0x227c02b852f117e 0x144c689af103a 0x266c6d680f501be 0xc00780150d46)) (q (w 0x6ca001c00f122a 0x2dc5aa40158cda 0x107c50a85a70aba 0x19041bb812b18c2) (w 0xc0078256803b 0xd633480908007 0x1062f985570ced 0x1362ad855d0221))))))) (q (q (q (q (q (q (w 0x14608a806104bd 0x24ba030c65902b1 0x1bca001c003001e 0x1960a389a71aaa) (w 0x11e433d83af00e1 0x157c29185250a8a 0x1f143688a190fe2 0x12344e587c90f82)) (q (w 0x270c33485a7134e 0x144cd89af12ea 0xd1c05f406982ca 0x266c00c83af005a) (w 0x39a200cc9c30b4e 0x302016c12507c2 0x17e429b859d0452 0x10742a9850309b2))) (q (q (w 0x6fc17383dd0ad6 0x251c00e88bf006a 0x266c5f2851d005a 0x74c3ce87f10fa2) (w 0x1f144ec875d1432 0x12344e587c90f82 0x227c3208019134e 0x23cc4d789c3103a)) (q (w 0x36b407380f5000a 0x19fa00cc91500d2 0x56173867b002a 0x762d381651335) (w 0x1d4021865f14c9 0x20ec00a855f055e 0x15142a685470da2 0x272c36987c915e2)))) (q (q (q (w 0x23cc4d789a7091a 0x140b2899b1b5a 0x14169801d113e 0x373c3e440158032) (w 0x251c4e5830f044e 0x13ac15a402d934e 0xcc410583af163e 0x1fa42c2862d0c52)) (q (w 0x11dc025883b0e9e 0x22fc4cd81d5040a 0x37c4d780570b4e 0x16440028dad01ea) (w 0x5407a881d113e 0x18f406e40358032 0x4a40408079100a 0x1e740aa8be50a3a))) (q (q (w 0xddc09581d51432 0xb445f87c10f8a 0x227c02b848d1396 0x126c47989af134e) (w 0xb66d680f501be 0x640028035103a 0x3a200ac915002a 0x3244d340198216)) (q (w 0x764ba8005003a 0x10bc71c879b194d 0x82c1988689163e 0x1fa42c2862d0c52) (w 0x11dc025883b0e9e 0x16442d3899b040a 0x25d400e881d005a 0x543518005135e))))) (q (q (q (q (w 0x3c001892f122a 0x5400789be802b 0x766d680f8801f 0x28da016c461186d) (w 0x36b472540359b5a 0x12e2318a4a8087 0x2aa02bc1f91179 0x118c1bf406985f6)) (q (w 0x1c63b283c080db 0x199203ac63b0775 0x75c03d4081840a 0x2461ed8a5880f7) (w 0x109a017c5ad005d 0x8fc472835f0262 0x137c67387f904ee 0x2bfc18d864314ee))) (q (q (w 0xdac1ed8cfb0122 0x23cc26f40938b4e 0x542d385ad1386 0x25e155889e812b) (w 0x33c204fc089076d 0x2861ed80d703ca 0x2de2051cd591129 0x21ec23b8073039e)) (q (w 0x29e42a285ad1336 0x251c04b887a8157 0x19a400280ab0b5a 0x54c03140978d3a) (w 0x216404483b7041e 0x1e7469381bd117e 0x14943da87b913b2 0x266c4a388f308ee)))) (q (q (q (w 0xe0c2d688f10142 0x169c34e849b012e 0x254124802f049a 0x73c053402f802a) (w 0x26ec4c08347064e 0x35643a54063800a 0x246c1a389a100c6 0x26b44c985bf000a)) (q (w 0x2340a5805680c7 0x33c202bc347004e 0x137c1e283970bea 0x1f0c410841f00ae) (w 0xdac193869d11e2 0x35c202bc31b0c8a 0x361c19287b50496 0x26844b9808d972a))) (q (q (w 0x256141848d0936 0x15c4d6891b00c6 0x12031c02f002a 0x1a8c5014097860e) (w 0x25c440852f0706 0x246c4a680951326 0x343c5a84095935a 0x1a743348005039e)) (q (w 0x38441db89768157 0x2b62ae855b0842 0x21842fc8ad716aa 0x27645528d2702d2) (w 0x219434e86410f6a 0x153c53c885e8167 0x2cc29140b78a8a 0x2ce334869d016e)))))) (q (q (q (q (q (w 0x2872055c0ab10d5 0x2ac04b88750166 0x240c04b88668157 0xbc03180950156) (w 0x106424140ab802a 0x17e46898b550177 0x2a943be8169116a 0x19a43de87b50eba)) (q (w 0x225205fc22711be 0x3062a2854f14f2 0x26142e780bf0a45 0x30416e8987000a) (w 0x23c4297803f127a 0x190405581370706 0x18c04a869d0cd2 0xac2055c015005e))) (q (q (w 0x19a44a08d0f185a 0x25e04b80bf8d3a 0x344c1db8a770905 0x1ed44ec8d271172) (w 0x19a44ca85cf172a 0x269a060c8e70936 0x21d41c180c10b72 0x1a060c69d0c82)) (q (w 0x21944308873015a 0x2b634e86410166 0x238c45b84210175 0x1edc5ca40b38cd2) (w 0x34605985ce8193 0x23cc1db8421117d 0x2b406885b90232 0x4941f087c7023e)))) (q (q (q (w 0x123424d869d0c82 0x2b606082270192 0x2b2060c3e91cc9 0x25604a80bf012e) (w 0x90204bc5b91229 0x254056c90f05da 0x5401780630156 0x19141b580b4805f)) (q (w 0x15bc276804a80c7 0x2b3c3eb8c730a4e 0x20f441c883b0dfa 0x15146858ce68097) (w 0x12c03a8b510b4e 0xd7c0fb83b7164a 0x277c085810f0596 0x19141b581cf00a2))) (q (q (w 0x25600285910636 0x23941af81311719 0x2a5c67380c3047e 0x10ac6ac885f07b6) (w 0xc6c322836b0d02 0x18946ac81988157 0x2542d385910156 0x25600a802f000a)) (q (w 0x1b428080bd10a9 0x31cc2938d9d0ade 0x12c37e8acf0fae 0x1d441e88391076) (w 0xa9c02a851b0c7e 0x15ec6738c13053a 0xf845068053009e 0xedc59281cf0bee))))) (q (q (q (q (w 0x4dc009810903ee 0x1a04002842b00e2 0xc6c1af82450016 0x2e322836b0596) (w 0x16e410c8415117d 0xedc0e58b250016 0xd7c2fb81f707c2 0x277c085810f0596)) (q (w 0xdac0e78e4700a2 0x2e002831b0c8a 0x1714009cd59113d 0x1401c86250146) (w 0xbc00a80950016 0x1412181008017 0x12e6ac88988073 0x21c03f81d51165))) (q (q (w 0x27a400c815b02b2 0xe0c29781030122 0x14009800510f6 0x2c01c81010b8a) (w 0x1d5a009c015005e 0x11f4186806d0cc2 0x40c1308dc10ea2 0x2b34051811b07b6)) (q (w 0x262400283eb01d2 0x16e44c282270d52 0x4041c185ad130e 0x2c01c801310e2) (w 0x4c4c68015005e 0x272c139400b8056 0x1bcc50c89d9172a 0x140e781470dea)))) (q (q (q (w 0x119c4cd401380e6 0x1cc0e781470dea 0x169c0e780648033 0x4c00280730032) (w 0x361c12580c88027 0x97423b808c8033 0x14cc312804b091a 0x126c2dc80051aae)) (q (w 0x64058402b8b5a 0xac49f8b211282 0x6624d85b90b5a 0x2ac312842b046d) (w 0x173c4cd80050026 0x3522015c5a70936 0x227c4d381c90a9e 0x64015887b0c4a))) (q (q (w 0x140098327157a 0xc9c55e8019128e 0x16b443a40198026 0x3ec0f8402b81f6) (w 0xc9c00283db0206 0x97201cc3830d52 0x12c113848d0192 0xac2dc85ad0072)) (q (w 0x42c030404b800a 0x22fc07481ef03aa 0xe0c00289e91336 0x12c43d810307b6) (w 0x266a027c0130032 0x10ac0278051846e 0x1400980190096 0x3ec4d3404f8b4e)))))))) (q (q (q (q (q (q (q (w 0x14a030c00500a7 0x64009804b009e 0x8840894013800a 0x198c55f8515152a) (w 0x92200cc62b0c52 0x2c00980ad0026 0x334005c015005e 0x1f9c65d812e8027)) (q (w 0x2c23b8b950f72 0x2e00581e10026 0x26a009c7790869 0x3c00580051366) (w 0xa1c1738cbe805f 0x12e34f83570ff6 0x25e44d980a70195 0x140e7802f064e))) (q (q (w 0x16ec4ce404f8016 0x13e005804f00a7 0x2674032c5a51351 0x28644ec8b951396) (w 0x1cc0a386f50de6 0x140e7804f131e 0x3fc5a8404f8016 0x21f402789be80eb)) (q (w 0x1894062404f8016 0x1fe002800b005e 0x1fc027809b122d 0x2c4a480051366) (w 0x1fe4e58064809f 0x1443e8243138d 0x88a046c00b009e 0x21bc04c84eb003e)))) (q (q (q (w 0x188c2f885ef00f6 0xd0c647863b0cfa 0x63c0c68c1302e6 0xf6c4bc89b30a8a) (w 0x30fc5ce860080f7 0xd3427982bd0b2a 0x1f4c59f868b0ad2 0x1ed450c875d13ca)) (q (w 0x1ec36985230f7a 0x2284460810303aa 0x35644f4811b0242 0x271c1f5802f01d2) (w 0x26fc2be808d0936 0x1ee002804f0016 0x42c45081ab1181 0x2460748d5913d2))) (q (q (w 0x2c4df85c900f5 0x1f9c00c8a3080f7 0x14a00cc75d13ca 0x2c4df800b00f6) (w 0x1ed400c87b880a7 0x6623b8b950f7a 0x26a400c85a51339 0x26cc048891701f6)) (q (w 0x14c4c7802f12f2 0x3a4090811b011a 0x13c0058005138e 0x154a00cc00b137e) (w 0x1a7c47b80b90f96 0x3fc5cb404f999a 0x252408f869f0cd2 0x2c0178019009e))))) (q (q (q (q (w 0x2a24099804a80a7 0x6bc0e488a107b6 0x1d2025c69f11ee 0x42c025869f0cd2) (w 0x644df80531182 0x2e5c0058005005e 0x26fc34f866901fe 0x2e005802f0032)) (q (w 0x19a404480bb0c09 0x29dc09140198d3e 0x1f0c1e2833d145e 0x227a017c31b06d2) (w 0x37c54b804b81d6 0x14c04e885e80a7 0x217a029c0df152e 0x42c02981c9039e))) (q (q (w 0x8bc2e28a9700a7 0x37c013864506d6 0xc19380050016 0x362c07440038936) (w 0x24e46208449004f 0x23a03ac0eb01da 0x2fec2ba80090cbe 0x250c481893f1282)) (q (w 0x24e46c5810d129a 0x3ac00281cf01da 0x151428e84d08013 0x24fc09c8ab50fd2) (w 0x140e780df1286 0x223401388a480f7 0x9e07580ed1272 0x45c067862d161d)))) (q (q (q (w 0x45c07489c2811b 0x142e2808f928e 0x1c2001c00302d6 0xdac3548a9700a6) (w 0x10ac06f86451982 0x89c7134053800a 0x264c4d089ad0123 0x2403d80e91236)) (q (w 0x31a403a84eb0b5a 0xf6c3548cef0b72 0x23c0028327004e 0xac43d4009800a) (w 0x21c4433888110d6 0x14cc02980050012 0xe0058003002a 0x11a425b8501156d))) (q (q (w 0x18fc0d7851b099a 0x49c01e867302be 0xcfc4268d470216 0xc6c5968071166a) (w 0x218c00580df002a 0x16cc2bd864506ee 0xc29780330b7e 0x6bc5f3843c8013)) (q (w 0x56c0ac805d0116 0x14bc074810b134e 0x28044a389150706 0x142e285b301be) (w 0x24001800b002a 0x8c45e788968013 0x27643e88d2f112a 0x7f42d685b90a56)))))) (q (q (q (q (q (w 0x10ac038810b165a 0x652013c645000a 0x9c29589d90fa2 0x10ac038810b0c4a) (w 0xddc06f8645000a 0xc004800b002a 0x30b41308454804f 0x16e44d689731342)) (q (w 0x264c1c186a90b5a 0x2d62015c91b1386 0x24fc5908c2d04c2 0x982019c93d1282) (w 0xe4021898508fe 0x1aa4193813702ee 0xe609083830b72 0x262444a81491309))) (q (q (w 0x22640a48994807b 0xe401e80fb1346 0x1aa40028dad0066 0xe61c185b90b5a) (w 0x243409084770045 0x2444485890f1206 0x16b46d680c70072 0x3a401940238b72)) (q (w 0x3a44814039800a 0x16b42dc80230072 0x8e1c180050d52 0x215c052807900b5) (w 0x341c4028bd710b2 0x15142ab8cd30a0e 0xa9c244867d00aa 0x18ec10e8085053a)))) (q (q (q (w 0x304c00f847900d6 0x35c52c80431b82 0x4dc06f817707b6 0x4840858383064e) (w 0xfac4f3842b00a2 0x8c4a3898d000a 0x18201cc023122a 0x24544a3898d0b4e)) (q (w 0x9c01580230072 0x2c0018009002a 0xb7c35b8c308007 0x73c71f843905b2) (w 0x2bc0eb885a8013 0x1f242a286fd031e 0x1cd200ac52b156a 0x4ec08a86bb0992))) (q (q (w 0x37c4ce8c13002a 0x245c0e789791366 0x15bc2fd8c58802b 0x1bf43e884ef015e) (w 0x27642a285470a9a 0x73c2958ab50f92 0x332412a4023800a 0x8c09d81150d82)) (q (w 0x3b424d85a91352 0x241f2872d01c2 0x3ac09c877f1076 0x144df85ed01de) (w 0x8e4d989790016 0x15b4086850317f5 0x1bf43e881450ade 0x1cc03f87c913b2))))) (q (q (q (q (w 0x230400a8023131e 0x241f883e507de 0xf6c4df8c4f03fa 0x24c43bf872d1076) (w 0x73c07580e10272 0x21f403b80ed01de 0x25e44d9800b01be 0x26002842b122e)) (q (w 0xfc41fa8cc90875 0x279402480350d82 0x1f445838ab50f02 0x7242a783af0fb6) (w 0xcfc07980e51a5e 0xda4312831b1142 0x26cc00580df068e 0x5609b800512f2))) (q (q (w 0x81c0108cdf0195 0x245c0bb804308fe 0x2c0078327026e 0x141f589e70242) (w 0x5244504021933a 0x2c4bc89b30042 0x3c00a8949000a 0x864ce89170012)) (q (w 0x85c3da862900f9 0x19f2011c4771626 0xd0c647863b0c3a 0x8c2a2818f1826) (w 0x10c1ed81d5040e 0x844c781491142 0x25e44d9800b01be 0x279c0908327026e)))) (q (q (q (w 0x25244f488c107d6 0x271c004800f002a 0xc4ce8005122e 0x192010c003137e) (w 0x25242dd898f01f6 0x844df8005002a 0x245c4e38009001e 0x30b44a040038006)) (q (w 0x16b4158893d1a1e 0x1a7433485331982 0xef445940098b8a 0x134c008801b002e) (w 0x190456b86090c16 0x157426940118d3a 0x644619801100d2 0x1a746348ccd0c82))) (q (q (w 0x3428d401199de 0xd0c31f821d001b 0x13641f0826d061a 0x19a41ed8c690022) (w 0x56666869d0c82 0x5e43280eb110d 0x47c0598c2d10e1 0x13642a28699022e)) (q (w 0x31a453c8011002a 0x15ec1a386410cd2 0x21d2008c69d0b5a 0x2dc4398871185a) (w 0x225c04888988037 0x6c0758117112a 0x242e285ad0022 0x2634e866901be))))))) (q (q (q (q (q (q (w 0x85413c84df128d 0x5c26f401187b6 0x21ea008c0110106 0x73c55a4017822e) (w 0x151400b887b000a 0x4434e866914f2 0x6dc42f401b8012 0x1434e8669016e)) (q (w 0x4400d80170096 0x24c02b40098012 0x4621589470d02 0x5e34e806300ad) (w 0x1400580110105 0x9a40024011801e 0x1a743348a790a8a 0x21842ae80068037))) (q (q (w 0x6c4328e1101aa 0x31a453c80410a8a 0x1a7432080050cd2 0x1c025887a800f) (w 0x242dc80170022 0x1e001800f0016 0x5410e801f1b15 0xc9c06f817701ae)) (q (w 0x16b42bd8ccd1b5a 0xa410940098706 0x225c44a88991b16 0x25dc02640119b5a) (w 0x22d461987a1076e 0x333434e86410cd2 0x6e1e38a76802b 0x5445b854f1859)))) (q (q (q (w 0xc9c08f80110d32 0x8742a0800c8023 0x9b418683410c7e 0x108c34983e10022) (w 0x242418c330c16 0x33342d680330af6 0x1904002842b0cd2 0x1d9401788f10a5e)) (q (w 0xe0c00d869d01be 0x2f5c04f81ee8013 0xd12006c7651336 0xedc1438a2f054e) (w 0x344c640118eca 0x15aa006c69d01be 0x7242a781e9006e 0x7c09a801d02aa))) (q (q (w 0xd4c609821d044a 0x1d743e88341109a 0x1f244ec830d062e 0xb14168852b04da) (w 0x183c349800d07c2 0x251c00882770112 0x6c00480a10b9e 0x142158669005e)) (q (w 0x1a743208137064e 0x23c429780df0eca 0x4944d340098706 0x269a006c69d0c82) (w 0x342108bd70d9a 0xedc1e28947131a 0x242dc82650b4e 0xe0c47887650a5e))))) (q (q (q (q (w 0x3c00580df000e 0x29e2003c0030d3a 0x222434e86691952 0x240c0e780eb022e) (w 0x14005801710ce 0x260038003001e 0x22ac61980890b9d 0x2c4c3da89d91a4e)) (q (w 0x441ed88890a9e 0x243400d890303de 0xfc04b88c9005e 0x4dc1c188f10a5e) (w 0x190434e80070012 0xc007800b01be 0x4421083ca800f 0x29cc00d82db061a))) (q (q (w 0x25241c8886f1cc6 0x13c5448c69043a 0xf6c627869f199a 0x3c002842b00ee) (w 0xc4df800b01be 0x23f44df4009800e 0x3c00580770012 0x34a004c0070006)) (q (w 0x2cd42a783c90216 0x189418d88c11142 0x2c06f861506d2 0x3647b800f000a) (w 0x23dc03481331001 0x1f942d7819c8023 0xd0c3e0898f03fa 0x47c186852b04de)))) (q (q (q (w 0x182400888c1077e 0x3fc5178cd90bce 0x1a7c6668a89198a 0x2674334800b01be) (w 0x3c1ed80051292 0xc004800d137e 0x7f465c4011800e 0x1f8c46085830f42)) (q (w 0x11f403681f50182 0x26a4113857504d6 0x156429b853f1b62 0x331451785e709ce) (w 0x26cc002866901be 0x39407988f712f2 0x1a7c450854f0016 0x1ea40b44015999a))) (q (q (w 0x1c944ec8aa5139a 0x4a00bc227049e 0x5a009c06f07c6 0x17c66e40178eee) (w 0x4c00b86bb092a 0x189c16b82f310b6 0x4cc4c785110bde 0x1a5c1138575185a)) (q (w 0x1a0400c84211352 0x23dc4bc89b3000a 0x4e30582af0d3e 0xb7c23e84f102c5) (w 0x65c0cd851f0ad6 0x1c3450c87d1086a 0x1f243e089d90f02 0x23041f4811f0a56)))))) (q (q (q (q (q (w 0xebc1db82af0026 0x23dc4bc89b3002a 0x72400580e501e6 0x26fc450854f000a) (w 0x267400689490022 0x1c48b8003001e 0x194c31340098012 0x139427087250cea)) (q (w 0x18cc34b81331aaa 0x3044608c330842 0x89c2dd898f091a 0xedc30585a51352) (w 0x17b45e48d3d1292 0x14334869f009e 0x245c00489bf11ee 0xe001800f000e))) (q (q (w 0x1f143ae87f10609 0x26bc09740058f92 0xa003c0030b8e 0x400389b30062) (w 0xe1d88cc88003 0x268a003c11b0281 0x3472004c5d919d6 0x33ac5f78737057a)) (q (w 0x8146c240098012 0x3623b8c808017 0x3e11684950119 0xddc0f186af0a51) (w 0x89c2468b0e8023 0x5600089328027 0x1be4006817b0529 0x1644004400d8fca)))) (q (q (q (w 0x148c26d802c8013 0x100403840178a4a 0x20200cc31b166a 0x1d9400c401b861e) (w 0x19c07681428033 0x123400289ca803b 0xdf432e4005844e 0x18b45a5401f802a)) (q (w 0x814337800b0f7a 0x9400b400b81de 0x1cac54d8d3304a2 0x1d243a6874f13b6) (w 0x8cc1138a8f066a 0x16e44cf4017861e 0x24644e080a9040a 0xc4b040219266))) (q (q (w 0x302c0ea81550712 0x17402286c10216 0x21fc06f80f71146 0xcd45818251049e) (w 0x28643958b290662 0x26dc3aa87591506 0x89c1a380a912fa 0x24cc18782331232)) (q (w 0xe2419440038042 0xecc02c40238d5e 0x26dc1d7802312c2 0x38d44b0402391f6) (w 0x93c02e81550712 0x2b8c3a6872b04a2 0x228c36081d50046 0x26dc06f80f501ee))))) (q (q (q (q (w 0x6c00b402392fa 0x1d34552872b1aaa 0x21fc01183350e92 0xd4408581171816) (w 0xd1c05480031cd2 0x8cc48c82271382 0xe0108933061e 0x39c009819f002d)) (q (w 0x84001811b1a66 0x24cc1878919044e 0x4e2d689aa8007 0xe05489c10006) (w 0x110200bc0130151 0x270200dc5450a9e 0x16fc0544017802e 0x5c48c86c51322))) (q (q (w 0x160c62e824e8043 0x1ffc011c7390402 0xd4c1d386c10076 0x1d740bd87f1003a) (w 0xc5437987250fc6 0x1f243e087c5062e 0x15d42958e1b1566 0x45c0078021133e)) (q (w 0x5c113897d136e 0xec011400f9232 0x1d743f886c106a6 0x1f243e28317062a) (w 0x25f44db852b1c36 0x1ed41408725044e 0x15d448c87e30a2a 0x804671401d802e)))) (q (q (q (w 0x774502845c8043 0x16439a896107e6 0x26dc16b82b30042 0x14bc4c8402187c2) (w 0x258400d840f185a 0x93c02e820100b2 0x19344db802104a6 0x21fc1c18919044e)) (q (w 0x15d400180a9001e 0x1f8c3928017133e 0x37c08189fa8037 0xc7c04384968043) (w 0x14bc011cde302b6 0x1b0400d80051322 0x42c08d8c0b000e 0x2a41c1834712fa))) (q (q (w 0x15d448c87e30a2a 0x267c3da8021002e 0x16001800f10fe 0x386c00e8317008d) (w 0x1454113897d000a 0x267c2ba89190fc6 0x4841384005802e 0x6e442e4007892a)) (q (w 0x3f445187e11abe 0xe0c06f8103020a 0x8c0818b5f0a5e 0x42c60589910a5e) (w 0xd1c0028ab31aaa 0x2a4007887f0706 0x267c2ba80070006 0xe00b8919044e))))))))) (q (q (q (w 0xc05485b91381 0x153c61680128007 0x171400889911146 0x16e44cf891911f6) (w 0x2a4001894b1382 0x17144c8400592c2 0x21fc2dc899f0016 0x2a448c89c1000a)) (q (w 0x1c68b801e800f 0x25844e086af000a 0x2a4001894b0c8a 0x42c0fe8bce800b) (w 0x228c0818019165a 0x26442998c2d0a9e 0x16b44cf85c51356 0x191448c85b91982))) (q (q (w 0x541b580050856 0xe05480031296 0x1f042fd85470019 0x15d44e581fb185a) (w 0x16b42dc89ab133e 0x1648c80a912fa 0x2a400186a31322 0x2a2001c0a90b8a)) (q (w 0x273400440078b8a 0x151c2a689d9154a 0x267c6768c2d0fc6 0x16b42dc80051356) (w 0x25f400180071322 0xd9c4e089190152 0x2 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h42 h43 h47 h48 h56 h58 h59 h62 h64 h112 h116 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u48 (R u43 (R u42 Z2224 42) 43) 48)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3820,(R u1 Z5 1),(R u1 Z5 1)⟩,Z896,Z1579,(R Z2829 u56 56)⟩,⟨⟨Z178,Z3939,Z178,Z178⟩,(R u85 Z1068 85),Z1735,Z3211⟩,⟨⟨Z496,Z4017,Z496,Z496⟩,Z1227,Z2011,Z3443⟩,⟨⟨Z710,Z4101,Z710,Z710⟩,Z1435,(R (R Z2562 u52 52) u58 58),Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R u1 Z37 1),(R u1 Z37 1)⟩,Z941,Z1599,(R u116 Z2898 116)⟩,⟨⟨Z334,Z3958,Z334,Z334⟩,(R u85 Z1106 85),Z1825,Z3294⟩,⟨⟨(R u43 Z532 43),Z4036,(R u43 Z532 43),(R u43 Z532 43)⟩,(R u121 Z1274 121),(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3505⟩,⟨⟨Z760,Z4147,Z760,Z760⟩,Z1470,(R u116 Z2629 116),Z3661⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3896,(R u1 Z90 1),(R u1 Z90 1)⟩,Z983,Z1634,(R u121 Z3026 121)⟩,⟨⟨Z404,Z3978,Z404,Z404⟩,(R u21 Z1145 21),(R u37 (R Z1888 u5 5) 37),Z3325⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4058,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R Z1338 u122 122),(R u101 Z2313 101),Z3546⟩,⟨⟨Z788,(R (R Z4163 u56 56) u62 62),Z788,Z788⟩,Z1529,(R u116 Z2688 116),Z3718⟩⟩,⟨⟨⟨Z149,Z3919,Z149,Z149⟩,(R u116 Z1033 116),(R u37 (R u1 Z1666 1) 37),(R u57 Z3117 57)⟩,⟨⟨(R u42 Z463 42),Z4001,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1194,(R u101 Z1933 101),Z3390⟩,⟨⟨Z618,(R Z4077 u62 62),Z618,Z618⟩,Z1392,(R (R Z2430 u107 107) u112 112),Z3598⟩,⟨Z814,Z1553,(R u101 (R u85 Z2742 85) 101),Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3825,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z900,Z1584,Z2840⟩,⟨⟨Z184,Z3943,Z184,Z184⟩,Z1076,Z1765,(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z507 u106 106),Z4021,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1231,(R Z2034 u56 56),Z3460⟩,⟨⟨Z718,Z4108,Z718,Z718⟩,Z1439,(R u116 Z2568 116),Z3637⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,Z946,Z1605,(R u57 Z2923 57)⟩,⟨⟨(R Z348 u69 69),Z3962,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1110 85),(R (R Z1843 u44 44) u52 52),Z3301⟩,⟨⟨Z543,Z4043,Z543,Z543⟩,Z1293,(R (R (R u43 (R Z2192 u41 41) 43) u44 44) u47 47),Z3510⟩,⟨⟨Z772,Z4151,Z772,Z772⟩,(R u85 Z1488 85),(R u116 Z2676 116),Z3668⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3901,(R u1 Z103 1),(R u1 Z103 1)⟩,Z990,Z1643,(R u121 Z3038 121)⟩,⟨⟨(R u1 Z411 1),Z3982,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1159 85),(R u101 Z1892 101),Z3331⟩,⟨⟨Z593,Z4062,Z593,Z593⟩,Z1355,(R u48 Z2333 48),Z3563⟩,⟨⟨(R u48 Z793 48),(R Z4167 u62 62),(R u48 Z793 48),(R u48 Z793 48)⟩,Z1536,(R u116 Z2692 116),Z3724⟩⟩,⟨⟨⟨Z156,Z3923,Z156,Z156⟩,(R u21 Z1045 21),(R u101 (R u65 Z1698 65) 101),(R u121 Z3132 121)⟩,⟨⟨Z471,Z4005,Z471,Z471⟩,Z1213,(R u101 Z1941 101),Z3424⟩,⟨⟨(R Z640 u5 5),Z4087,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1423,(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3603⟩,⟨(R Z827 u112 112),Z1559,(R (R Z2774 u56 56) u62 62),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,Z908,Z1588,Z2852⟩,⟨⟨(R Z272 u5 5),Z3947,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1081 21),Z1775,Z3258⟩,⟨⟨(R u43 Z519 43),Z4028,(R u43 Z519 43),(R u43 Z519 43)⟩,(R u57 Z1242 57),Z2049,Z3488⟩,⟨⟨Z724,(R Z4112 u62 62),Z724,Z724⟩,Z1445,Z2594,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,Z959,Z1614,(R u121 Z2935 121)⟩,⟨⟨Z363,Z3966,Z363,Z363⟩,(R u21 Z1130 21),(R u116 Z1861 116),(R Z3311 u112 112)⟩,⟨⟨Z555,Z4047,Z555,Z555⟩,(R (R Z1310 u28 28) u58 58),(R (R (R Z2270 u106 106) u107 107) u112 112),Z3517⟩,⟨⟨Z778,(R Z4155 u56 56),Z778,Z778⟩,Z1501,(R u116 Z2680 116),Z3694⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3910,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1013 u28 28) u52 52),Z1650,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),Z3986,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1169 85),(R u101 Z1901 101),Z3339⟩,⟨⟨Z604,Z4066,Z604,Z604⟩,(R (R Z1365 u28 28) u59 59),(R u48 Z2344 48),Z3570⟩,⟨(R u48 Z797 48),Z1540,(R u116 Z2698 116),Z3758⟩⟩,⟨⟨⟨Z160,Z3928,Z160,Z160⟩,(R u21 Z1053 21),(R u42 Z1723 42),(R u121 Z3144 121)⟩,⟨⟨Z476,(R Z4009 u56 56),Z476,Z476⟩,Z1217,(R u37 Z1962 37),Z3430⟩,⟨⟨Z647,Z4092,Z647,Z647⟩,Z1427,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3609⟩,⟨(R u21 (R u1 Z847 1) 21),Z1563,Z2794,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,Z927,Z1595,Z2889⟩,⟨⟨(R Z296 u69 69),Z3954,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1085 21),(R Z1817 u107 107),Z3262⟩,⟨⟨(R u43 Z525 43),(R Z4032 u62 62),(R u43 Z525 43),(R u43 Z525 43)⟩,Z1256,(R Z2059 u112 112),Z3498⟩,⟨⟨(R Z748 u47 47),Z4143,(R Z748 u47 47),(R Z748 u47 47)⟩,(R u21 Z1458 21),(R (R Z2616 u52 52) u59 59),Z3653⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,Z970,(R (R Z1629 u28 28) u64 64),(R u121 Z2939 121)⟩,⟨⟨Z400,Z3974,Z400,Z400⟩,(R u21 Z1140 21),(R u37 Z1873 37),Z3319⟩,⟨⟨Z566,Z4051,Z566,Z566⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2284 37),Z3524⟩,⟨⟨(R u48 Z784 48),(R Z4159 u62 62),(R u48 Z784 48),(R u48 Z784 48)⟩,(R Z1524 u62 62),(R u116 Z2684 116),Z3712⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3914 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1021,Z1655,(R u116 Z3095 116)⟩,⟨⟨(R u65 Z447 65),Z3990,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1187,(R u37 Z1908 37),Z3357⟩,⟨⟨Z614,Z4073,Z614,Z614⟩,Z1388,(R (R Z2377 u106 106) u112 112),Z3577⟩,⟨Z806,Z1544,(R u37 (R u21 Z2716 21) 37),Z3763⟩⟩,⟨⟨⟨Z172,Z3935,Z172,Z172⟩,(R u85 Z1061 85),(R u42 Z1727 42),(R Z3206 u122 122)⟩,⟨⟨Z480,(R Z4013 u62 62),Z480,Z480⟩,Z1222,(R u101 Z1998 101),Z3436⟩,⟨⟨Z678,Z4097,Z678,Z678⟩,Z1431,(R u121 Z2516 121),Z3614⟩,⟨(R u85 (R u65 Z873 65) 85),Z1572,Z2806,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3821,(R u1 Z6 1),(R u1 Z6 1)⟩,Z897,Z1580,(R Z2830 u56 56)⟩,⟨⟨Z180,Z3940,Z180,Z180⟩,(R u85 Z1069 85),Z1754,Z3226⟩,⟨⟨Z497,Z4018,Z497,Z497⟩,Z1228,(R u48 Z2016 48),Z3445⟩,⟨⟨Z713,Z4102,Z713,Z713⟩,Z1436,(R (R Z2563 u52 52) u58 58),Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,Z943,Z1600,Z2900⟩,⟨⟨Z335,(R Z3959 u62 62),Z335,Z335⟩,(R u85 Z1107 85),Z1831,Z3295⟩,⟨⟨Z533,Z4037,Z533,Z533⟩,(R u121 Z1277 121),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3506⟩,⟨⟨Z763,Z4148,Z763,Z763⟩,(R u85 Z1475 85),Z2646,Z3663⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3898,(R u1 Z92 1),(R u1 Z92 1)⟩,Z984,Z1636,(R u121 Z3027 121)⟩,⟨⟨Z405,(R Z3979 u62 62),Z405,Z405⟩,(R u85 Z1156 85),(R u101 Z1889 101),Z3326⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4059,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R Z1339 u122 122),Z2325,Z3547⟩,⟨⟨Z789,(R Z4164 u56 56),Z789,Z789⟩,Z1530,(R u116 Z2689 116),Z3719⟩⟩,⟨⟨⟨Z150,Z3920,Z150,Z150⟩,(R u116 Z1034 116),(R u37 (R u1 Z1672 1) 37),(R u57 Z3118 57)⟩,⟨⟨Z465,Z4002,Z465,Z465⟩,Z1196,(R u101 Z1934 101),Z3399⟩,⟨⟨Z621,Z4078,Z621,Z621⟩,Z1393,(R (R Z2431 u107 107) u112 112),Z3599⟩,⟨Z815,Z1554,(R u101 (R u85 Z2745 85) 101),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,Z901,Z1585,Z2841⟩,⟨⟨Z185,Z3944,Z185,Z185⟩,(R u21 Z1077 21),(R u43 Z1770 43),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨Z512,Z4022,Z512,Z512⟩,Z1232,Z2043,Z3463⟩,⟨⟨Z719,Z4109,Z719,Z719⟩,Z1440,(R u116 Z2580 116),Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3870,(R u1 Z44 1),(R u1 Z44 1)⟩,Z954,Z1606,(R u57 Z2925 57)⟩,⟨⟨(R Z349 u69 69),Z3963,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1111 85),(R (R Z1844 u44 44) u52 52),Z3303⟩,⟨⟨Z544,Z4044,Z544,Z544⟩,Z1294,(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u47 47) u59 59),Z3512⟩,⟨⟨Z773,(R Z4152 u62 62),Z773,Z773⟩,(R u85 Z1490 85),(R u116 Z2677 116),Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3902,(R u1 Z104 1),(R u1 Z104 1)⟩,Z992,Z1646,(R u121 Z3040 121)⟩,⟨⟨(R u1 Z417 1),Z3983,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1166 85),(R u101 Z1894 101),Z3333⟩,⟨⟨Z595,(R Z4063 u62 62),Z595,Z595⟩,Z1358,(R u42 Z2336 42),Z3564⟩,⟨Z794,Z1537,(R u116 Z2693 116),Z3733⟩⟩,⟨⟨⟨Z157,Z3924,Z157,Z157⟩,(R u21 Z1046 21),(R u101 (R u65 Z1703 65) 101),(R u121 Z3137 121)⟩,⟨⟨(R u42 Z472 42),Z4006,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1214,Z1958,Z3425⟩,⟨⟨(R Z642 u5 5),Z4088,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1424,(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3604⟩,⟨Z830,Z1560,(R (R Z2777 u56 56) u62 62),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,Z920,Z1589,Z2854⟩,⟨⟨Z284,Z3948,Z284,Z284⟩,(R u21 Z1082 21),(R u43 Z1782 43),Z3259⟩,⟨⟨Z520,Z4029,Z520,Z520⟩,(R u57 Z1245 57),Z2050,Z3491⟩,⟨⟨Z730,Z4113,Z730,Z730⟩,(R u21 Z1449 21),Z2610,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,Z962,Z1620,(R u121 Z2936 121)⟩,⟨⟨Z370,Z3968,Z370,Z370⟩,(R u21 Z1131 21),(R u116 Z1863 116),(R Z3315 u112 112)⟩,⟨⟨(R Z560 u107 107),(R Z4048 u62 62),(R Z560 u107 107),(R Z560 u107 107)⟩,(R (R Z1311 u28 28) u58 58),(R (R (R Z2271 u106 106) u107 107) u112 112),Z3519⟩,⟨⟨Z780,Z4156,Z780,Z780⟩,Z1511,(R u116 Z2681 116),Z3696⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3911,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1014 u28 28) u52 52),Z1652,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z3987,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1170 85),(R u101 (R Z1904 u69 69) 101),Z3341⟩,⟨⟨Z606,Z4067,Z606,Z606⟩,(R (R Z1366 u28 28) u59 59),(R u42 Z2347 42),Z3572⟩,⟨Z798,Z1541,(R u116 Z2699 116),Z3759⟩⟩,⟨⟨⟨Z161,Z3932,Z161,Z161⟩,(R u21 Z1057 21),Z1724,Z3188⟩,⟨⟨(R u42 Z477 42),(R Z4010 u56 56),(R u42 Z477 42),(R u42 Z477 42)⟩,Z1218,(R u37 Z1970 37),Z3432⟩,⟨⟨Z648,Z4094,Z648,Z648⟩,Z1428,Z2488,Z3610⟩,⟨(R u21 (R u1 Z849 1) 21),Z1566,Z2796,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,Z930,Z1596,(R u116 Z2892 116)⟩,⟨⟨Z308,Z3955,Z308,Z308⟩,Z1102,Z1818,Z3263⟩,⟨⟨(R u43 Z528 43),Z4033,(R u43 Z528 43),(R u43 Z528 43)⟩,(R u121 Z1265 121),(R (R Z2112 u106 106) u107 107),Z3500⟩,⟨⟨(R Z749 u47 47),(R Z4144 u56 56),(R Z749 u47 47),(R Z749 u47 47)⟩,(R u21 Z1461 21),(R (R Z2618 u52 52) u59 59),Z3654⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,Z971,(R Z1630 u64 64),(R u121 Z2941 121)⟩,⟨⟨Z401,Z3975,Z401,Z401⟩,(R u21 Z1141 21),(R u37 Z1875 37),Z3321⟩,⟨⟨Z567,Z4052,Z567,Z567⟩,Z1331,(R u37 Z2285 37),Z3525⟩,⟨⟨Z785,Z4160,Z785,Z785⟩,(R Z1525 u62 62),(R u116 Z2685 116),Z3713⟩⟩,⟨⟨⟨Z139,Z3915,Z139,Z139⟩,(R u116 Z1022 116),Z1656,(R u116 Z3098 116)⟩,⟨⟨(R u65 Z449 65),Z3992,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1188,(R u37 Z1910 37),Z3359⟩,⟨⟨Z615,Z4074,Z615,Z615⟩,Z1389,Z2424,Z3578⟩,⟨Z808,Z1545,(R u37 (R u21 Z2719 21) 37),Z3764⟩⟩,⟨⟨⟨Z174,(R Z3936 u56 56),Z174,Z174⟩,(R u85 Z1062 85),Z1728,(R Z3207 u122 122)⟩,⟨⟨Z486,(R Z4014 u62 62),Z486,Z486⟩,Z1223,(R u101 Z1999 101),Z3437⟩,⟨⟨Z681,Z4098,Z681,Z681⟩,Z1432,Z2537,Z3615⟩,⟨(R u85 (R u65 Z875 65) 85),Z1573,Z2823,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R u1 Z10 1),(R u1 Z10 1)⟩,Z898,Z1582,Z2837⟩,⟨⟨Z181,Z3941,Z181,Z181⟩,(R u85 Z1073 85),(R Z1760 u106 106),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z499,Z4019,Z499,Z499⟩,Z1229,(R u48 Z2022 48),Z3446⟩,⟨⟨Z716,Z4106,Z716,Z716⟩,Z1437,(R (R Z2565 u52 52) u58 58),Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,Z944,Z1601,(R u116 Z2903 116)⟩,⟨⟨Z344,Z3960,Z344,Z344⟩,(R u85 Z1108 85),(R (R Z1839 u44 44) u52 52),Z3297⟩,⟨⟨Z539,Z4038,Z539,Z539⟩,Z1282,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3508⟩,⟨⟨Z766,Z4149,Z766,Z766⟩,(R u85 Z1482 85),(R u116 Z2674 116),Z3665⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3899,(R u1 Z99 1),(R u1 Z99 1)⟩,Z985,Z1637,(R u121 Z3029 121)⟩,⟨⟨Z406,Z3980,Z406,Z406⟩,(R u85 Z1157 85),(R u101 Z1890 101),Z3327⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4060,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R Z1340 u122 122),Z2329,Z3559⟩,⟨⟨(R u48 Z790 48),(R Z4165 u62 62),(R u48 Z790 48),(R u48 Z790 48)⟩,Z1532,(R u116 Z2690 116),Z3721⟩⟩,⟨⟨⟨Z151,Z3921,Z151,Z151⟩,Z1036,(R u37 (R u1 Z1678 1) 37),(R u57 Z3124 57)⟩,⟨⟨(R u42 Z466 42),Z4003,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1199,(R u101 Z1936 101),Z3408⟩,⟨⟨Z622,Z4079,Z622,Z622⟩,Z1421,(R (R Z2433 u107 107) u112 112),Z3601⟩,⟨Z817,Z1557,(R u101 (R u85 Z2746 85) 101),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,Z1586,Z2849⟩,⟨⟨Z186,Z3945,Z186,Z186⟩,(R u21 Z1078 21),(R u43 Z1773 43),(R (R Z3237 u47 47) u59 59)⟩,⟨⟨Z515,Z4026,Z515,Z515⟩,Z1235,Z2044,Z3467⟩,⟨⟨Z720,(R Z4110 u56 56),Z720,Z720⟩,Z1442,(R u116 Z2583 116),Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3871,(R u1 Z45 1),(R u1 Z45 1)⟩,Z956,Z1608,(R u57 Z2927 57)⟩,⟨⟨Z353,Z3964,Z353,Z353⟩,(R u85 Z1112 85),(R u116 Z1854 116),Z3305⟩,⟨⟨Z546,Z4045,Z546,Z546⟩,Z1296,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3514⟩,⟨⟨Z775,Z4153,Z775,Z775⟩,Z1496,(R u116 Z2678 116),Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3905,(R u65 Z116 65),(R u65 Z116 65)⟩,Z995,Z1647,Z3052⟩,⟨⟨(R u1 Z420 1),Z3984,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1167 85),(R u101 Z1895 101),Z3335⟩,⟨⟨Z598,Z4064,Z598,Z598⟩,(R (R Z1363 u28 28) u59 59),(R u48 (R u42 Z2340 42) 48),Z3568⟩,⟨(R u48 Z795 48),Z1538,(R u116 Z2694 116),Z3735⟩⟩,⟨⟨⟨Z158,Z3925,Z158,Z158⟩,(R u21 Z1049 21),(R u101 (R u65 Z1704 65) 101),(R u121 Z3138 121)⟩,⟨⟨(R u42 Z474 42),Z4007,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1215,(R u37 Z1959 37),Z3427⟩,⟨⟨(R Z643 u5 5),Z4089,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1425,(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3606⟩,⟨(R u21 (R u1 Z836 1) 21),Z1561,Z2790,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3841,(R u65 Z26 65),(R u65 Z26 65)⟩,Z923,Z1591,Z2855⟩,⟨⟨Z287,Z3949,Z287,Z287⟩,(R u21 Z1083 21),(R u43 Z1785 43),Z3260⟩,⟨⟨(R u43 Z521 43),(R Z4030 u56 56),(R u43 Z521 43),(R u43 Z521 43)⟩,(R u57 Z1248 57),Z2056,Z3495⟩,⟨⟨Z736,Z4141,Z736,Z736⟩,(R u21 Z1452 21),Z2613,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,Z967,(R Z1627 u28 28),(R u121 Z2937 121)⟩,⟨⟨Z372,Z3969,Z372,Z372⟩,(R u21 Z1132 21),(R u116 Z1864 116),Z3317⟩,⟨⟨(R Z564 u107 107),Z4049,(R Z564 u107 107),(R Z564 u107 107)⟩,(R (R Z1312 u28 28) u58 58),(R (R (R Z2272 u106 106) u107 107) u112 112),Z3521⟩,⟨⟨(R u48 Z781 48),Z4157,(R u48 Z781 48),(R u48 Z781 48)⟩,Z1512,(R u116 Z2682 116),Z3707⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3912,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1015 u28 28) u52 52),Z1653,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z441 65),Z3988,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1171 85),(R u37 Z1906 37),Z3351⟩,⟨⟨Z612,Z4071,Z612,Z612⟩,(R Z1367 u59 59),Z2365,Z3574⟩,⟨Z804,Z1542,Z2700,Z3760⟩⟩,⟨⟨⟨Z163,Z3933,Z163,Z163⟩,(R u21 (R Z1059 u5 5) 21),Z1725,Z3204⟩,⟨⟨(R u42 Z478 42),Z4011,(R u42 Z478 42),(R u42 Z478 42)⟩,Z1219,(R u37 Z1971 37),Z3433⟩,⟨⟨(R Z669 u69 69),(R Z4095 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1429,(R u57 Z2490 57),Z3612⟩,⟨(R u85 (R u65 Z862 65) 85),Z1569,Z2797,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3860,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z932,Z1597,(R u116 Z2896 116)⟩,⟨⟨(R Z323 u5 5),Z3956,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1103 85),Z1819,Z3291⟩,⟨⟨(R u43 Z530 43),Z4034,(R u43 Z530 43),(R u43 Z530 43)⟩,(R u121 Z1268 121),(R u42 Z2135 42),Z3501⟩,⟨⟨Z751,Z4145,Z751,Z751⟩,(R u21 Z1462 21),(R (R Z2619 u52 52) u59 59),Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,Z980,(R (R Z1631 u28 28) u64 64),(R u121 Z2944 121)⟩,⟨⟨Z402,Z3976,Z402,Z402⟩,(R u21 Z1142 21),(R u37 Z1879 37),Z3322⟩,⟨⟨Z570,Z4053,Z570,Z570⟩,(R Z1336 u122 122),(R (R Z2299 u41 41) u47 47),Z3534⟩,⟨⟨(R u48 Z786 48),Z4161,(R u48 Z786 48),(R u48 Z786 48)⟩,(R Z1526 u62 62),(R u116 Z2686 116),Z3715⟩⟩,⟨⟨⟨Z141,(R Z3916 u62 62),Z141,Z141⟩,(R u116 Z1028 116),Z1657,(R Z3101 u122 122)⟩,⟨⟨Z455,Z3993,Z455,Z455⟩,Z1190,(R u37 Z1911 37),Z3375⟩,⟨⟨Z616,(R Z4075 u56 56),Z616,Z616⟩,Z1390,Z2428,Z3579⟩,⟨Z809,Z1546,(R u37 (R u21 Z2720 21) 37),Z3765⟩⟩,⟨⟨⟨Z175,Z3937,Z175,Z175⟩,(R u85 Z1064 85),(R u42 Z1729 42),(R Z3209 u122 122)⟩,⟨⟨Z488,Z4015,Z488,Z488⟩,Z1225,(R u101 Z2000 101),Z3439⟩,⟨⟨Z705,(R Z4099 u62 62),Z705,Z705⟩,Z1433,Z2541,Z3616⟩,⟨Z883,Z1574,Z2824,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3824,(R u1 Z15 1),(R u1 Z15 1)⟩,Z899,Z1583,Z2838⟩,⟨⟨Z182,Z3942,Z182,Z182⟩,(R u85 (R Z1075 u69 69) 85),(R Z1763 u106 106),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z502,Z4020,Z502,Z502⟩,Z1230,(R u48 Z2029 48),Z3449⟩,⟨⟨Z717,Z4107,Z717,Z717⟩,Z1438,(R (R Z2567 u52 52) u58 58),Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,Z945,Z1603,Z2909⟩,⟨⟨(R Z347 u69 69),Z3961,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1109 85),(R (R Z1842 u44 44) u52 52),Z3299⟩,⟨⟨Z541,Z4042,Z541,Z541⟩,Z1288,(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u47 47) u59 59),Z3509⟩,⟨⟨Z771,(R Z4150 u56 56),Z771,Z771⟩,(R u85 Z1487 85),(R u116 Z2675 116),Z3666⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3900,(R u1 Z102 1),(R u1 Z102 1)⟩,Z989,Z1641,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z408 1),Z3981,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1158 85),(R u101 Z1891 101),Z3328⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4061 u56 56),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1341,(R u48 (R u42 Z2330 42) 48),Z3560⟩,⟨⟨(R u48 Z792 48),Z4166,(R u48 Z792 48),(R u48 Z792 48)⟩,Z1533,(R u116 Z2691 116),Z3722⟩⟩,⟨⟨⟨Z155,Z3922,Z155,Z155⟩,(R u21 Z1044 21),(R u101 (R u65 Z1692 65) 101),(R Z3129 u62 62)⟩,⟨⟨(R u42 Z469 42),Z4004,(R u42 Z469 42),(R u42 Z469 42)⟩,(R Z1206 u56 56),(R u101 Z1939 101),Z3412⟩,⟨⟨(R Z639 u5 5),Z4080,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1422,(R u48 Z2450 48),Z3602⟩,⟨Z820,Z1558,Z2753,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,Z906,Z1587,Z2850⟩,⟨⟨Z187,Z3946,Z187,Z187⟩,(R u21 Z1080 21),(R u43 Z1774 43),Z3257⟩,⟨⟨(R u43 Z516 43),Z4027,(R u43 Z516 43),(R u43 Z516 43)⟩,(R u57 Z1239 57),Z2047,Z3471⟩,⟨⟨Z723,Z4111,Z723,Z723⟩,Z1444,(R Z2592 u122 122),Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3872,(R u65 Z62 65),(R u65 Z62 65)⟩,Z957,Z1609,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z360,Z3965,Z360,Z360⟩,Z1129,(R u116 Z1858 116),Z3308⟩,⟨⟨Z550,(R Z4046 u56 56),Z550,Z550⟩,Z1305,Z2269,Z3515⟩,⟨⟨Z777,(R Z4154 u56 56),Z777,Z777⟩,Z1500,(R u116 Z2679 116),Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3906,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1011 u28 28) u52 52),Z1648,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z429 u41 41),Z3985,(R Z429 u41 41),(R Z429 u41 41)⟩,(R u85 Z1168 85),(R u101 Z1896 101),Z3337⟩,⟨⟨Z602,Z4065,Z602,Z602⟩,(R (R Z1364 u28 28) u59 59),(R u48 (R u42 Z2342 42) 48),Z3569⟩,⟨(R u48 Z796 48),Z1539,(R u116 Z2696 116),Z3756⟩⟩,⟨⟨⟨Z159,Z3927,Z159,Z159⟩,(R u21 Z1050 21),Z1712,(R u121 Z3143 121)⟩,⟨⟨(R u42 Z475 42),Z4008,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1216,(R u37 Z1961 37),Z3428⟩,⟨⟨Z645,Z4090,Z645,Z645⟩,Z1426,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3608⟩,⟨(R u21 (R u1 Z842 1) 21),Z1562,Z2793,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,Z924,Z1592,(R u116 Z2886 116)⟩,⟨⟨Z288,Z3953,Z288,Z288⟩,(R u21 Z1084 21),Z1788,Z3261⟩,⟨⟨(R u43 Z522 43),Z4031,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u57 Z1251 57),(R Z2058 u112 112),Z3496⟩,⟨⟨(R Z747 u47 47),Z4142,(R Z747 u47 47),(R Z747 u47 47)⟩,(R u21 Z1456 21),(R (R Z2615 u52 52) u59 59),Z3652⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,Z968,(R (R Z1628 u28 28) u64 64),(R u121 Z2938 121)⟩,⟨⟨Z376,Z3973,Z376,Z376⟩,(R u21 Z1133 21),Z1866,Z3318⟩,⟨⟨Z565,Z4050,Z565,Z565⟩,(R Z1313 u58 58),Z2276,Z3522⟩,⟨⟨Z783,(R Z4158 u62 62),Z783,Z783⟩,Z1517,(R u116 Z2683 116),Z3708⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3913,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u116 Z1019 116),Z1654,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z3989,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,(R u37 Z1907 37),Z3352⟩,⟨⟨Z613,Z4072,Z613,Z613⟩,Z1384,Z2375,Z3575⟩,⟨Z805,Z1543,(R u37 (R u21 Z2710 21) 37),Z3762⟩⟩,⟨⟨⟨Z165,Z3934,Z165,Z165⟩,(R u85 Z1060 85),(R u42 Z1726 42),(R Z3205 u122 122)⟩,⟨⟨(R u42 Z479 42),Z4012,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1221,(R u37 Z1974 37),Z3434⟩,⟨⟨Z671,(R Z4096 u56 56),Z671,Z671⟩,Z1430,Z2511,Z3613⟩,⟨(R u85 (R u65 Z868 65) 85),Z1571,Z2802,Z3810⟩⟩⟩,⟨⟨⟨⟨Z35,Z3861,Z35,Z35⟩,Z936,Z1598,(R u116 Z2897 116)⟩,⟨⟨Z331,(R Z3957 u56 56),Z331,Z331⟩,(R u85 Z1104 85),Z1822,Z3292⟩,⟨⟨(R u43 Z531 43),Z4035,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u121 Z1271 121),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3503⟩,⟨⟨Z757,(R Z4146 u62 62),Z757,Z757⟩,(R u21 Z1467 21),(R u116 Z2627 116),Z3658⟩⟩,⟨⟨⟨Z88,Z3895,Z88,Z88⟩,Z982,(R (R Z1632 u28 28) u64 64),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z403,(R Z3977 u56 56),Z403,Z403⟩,(R u21 Z1144 21),(R u37 Z1880 37),Z3323⟩,⟨⟨(R Z587 u44 44),Z4057,(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z1337 u122 122),(R u101 Z2304 101),Z3545⟩,⟨⟨(R u48 Z787 48),(R Z4162 u56 56),(R u48 Z787 48),(R u48 Z787 48)⟩,Z1527,(R u116 Z2687 116),Z3716⟩⟩,⟨⟨⟨Z147,Z3918,Z147,Z147⟩,(R u116 Z1031 116),Z1658,Z3105⟩,⟨⟨Z459,Z3994,Z459,Z459⟩,Z1193,(R u37 Z1913 37),Z3388⟩,⟨⟨Z617,Z4076,Z617,Z617⟩,Z1391,(R (R Z2429 u107 107) u112 112),Z3589⟩,⟨Z811,Z1550,(R u101 (R u85 Z2736 85) 101),Z3773⟩⟩,⟨⟨⟨Z176,(R Z3938 u62 62),Z176,Z176⟩,(R u85 Z1065 85),(R u42 Z1732 42),(R Z3210 u122 122)⟩,⟨⟨Z491,Z4016,Z491,Z491⟩,Z1226,Z2009,Z3441⟩,⟨⟨Z707,(R Z4100 u62 62),Z707,Z707⟩,Z1434,Z2551,Z3618⟩,⟨Z894,Z1577,Z2826,Z3817⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
