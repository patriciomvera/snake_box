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
private def s1652298 : Store4 := (node (node (node (node (node (lf 155655) (lf 11879653543) (lf 1794255) (lf 10939990040)) (node (lf 112711552966797) (lf 864788446912544912) (lf 6174670880) (lf 2064419)) (node (lf 7969714099905612644488) (lf 4228358203) (lf 7449976913) (lf 126457259802696)) (node (lf 88521357598865) (lf 140200551833775) (lf 141304291885248) (lf 88521357598865))) (node (node (lf 9463472261) (lf 1417261) (lf 16040845519) (lf 10469269532)) (node (lf 7674638256168252850312) (lf 29140480991253) (lf 1892455) (lf 139649252048936)) (node (lf 103914386186389) (lf 106115557187765) (lf 1126035161941164210) (lf 2031723)) (node (lf 1859747) (lf 106115691389105) (lf 3178789) (lf 1859747))) (node (node (lf 13355835527) (lf 4228243495) (lf 6241689621) (lf 10603487262)) (node (lf 83417800140907063963435012) (lf 3691397158) (lf 16711753897) (lf 109963377180726)) (node (lf 34086941048846) (lf 9298023808194401697964) (lf 8523833403) (lf 34086941048846)) (node (lf 125906229436549) (lf 1728707) (lf 3244363) (lf 125906229436549))) (node (node (lf 110510650499207) (lf 3288719401) (lf 761933) (lf 12214255651)) (node (lf 711652314142883974) (lf 136902151184567) (lf 139104127590605) (lf 16913006656)) (node (lf 2214846493) (lf 69823216607263) (lf 69827243663423) (lf 2214846493)) (node (lf 96218610196615) (lf 1035941177416278210) (lf 86871082516496) (lf 96218610196615)))) (node (node (node (lf 1335429) (lf 385069) (lf 6241787981) (lf 105563317338136)) (node (lf 113809185431687) (lf 3691421747) (lf 8634112179769926238370) (lf 98967321215016)) (node (lf 7969822190145161560200) (lf 12819341499) (lf 60480387940400) (lf 16913072200)) (node (lf 106113677893785) (lf 9371810785588751483038) (lf 3195139) (lf 106113677893785))) (node (node (lf 11074183301) (lf 7315365933) (lf 5436465225) (lf 100066027552796)) (node (lf 10403094675) (lf 29140413874196) (lf 60480052314150) (lf 13087703092)) (node (lf 121506840682645) (lf 139100906021045) (lf 17114783975) (lf 17046683755)) (node (lf 29139809902597) (lf 141300197695665) (lf 3244331) (lf 29139809902597))) (node (node (lf 7305658333200028598407) (lf 11879702695) (lf 136903761928345) (lf 105563719991326)) (node (lf 86321931657349) (lf 7010591510958326464662) (lf 136354744303784) (lf 15772074038)) (node (lf 105014032031895) (lf 35738356244511) (lf 16980598971) (lf 105014032031895)) (node (lf 1368103) (lf 6778626117) (lf 3228003) (lf 1368103))) (node (node (lf 84122371432581) (lf 35737416572945) (lf 121510666272924) (lf 1597475)) (node (lf 2147688468) (lf 106115288703145) (lf 8523735143) (lf 15301640259)) (node (lf 4362346527) (lf 106115691405471) (lf 141304358756543) (lf 4362346527)) (node (lf 127005875298439) (lf 44535120437257) (lf 100065222246416) (lf 127005875298439)))) (node (node (node (lf 1597575) (lf 1532077) (lf 15906513101) (lf 125354526933016)) (node (lf 113810124955783) (lf 3691405331) (lf 59380406698052) (lf 13087604776)) (node (lf 87421711769747) (lf 16845889723) (lf 1007667) (lf 15772450916)) (node (lf 1335331) (lf 35738289143856) (lf 3326211) (lf 1335331))) (node (node (lf 2617319431) (lf 12684992677) (lf 663625) (lf 109961632350236)) (node (lf 1220629) (lf 846777897163571364) (lf 15504023753) (lf 12080472116)) (node (lf 8117288054694580748428) (lf 139101174472885) (lf 141303956299961) (lf 17047715966)) (node (lf 55528894275589) (lf 9445602264933595545760) (lf 3178813) (lf 55528894275589))) (node (node (lf 22541666164741) (lf 11745419407) (lf 8255152219) (lf 15771877406)) (node (lf 702645114753925252) (lf 9076653869361651826838) (lf 1007723) (lf 12885450816)) (node (lf 122608365592719) (lf 69823350956087) (lf 141304224653501) (lf 122608365592719)) (node (lf 56628540153895) (lf 125907571875973) (lf 3252619) (lf 56628540153895))) (node (node (lf 92919001391241) (lf 106114751783081) (lf 122610177917086) (lf 15302156388)) (node (lf 84122774184073) (lf 136901614280873) (lf 8523735087) (lf 1925315)) (node (lf 4362346525) (lf 140200686117047) (lf 9445881521099733975230) (lf 4362346525)) (node (lf 1384489) (lf 43985364615176) (lf 126453501706256) (lf 1384489)))) (node (node (node (lf 1089541) (lf 1925295) (lf 8707854109071898083468) (lf 16644243480)) (node (lf 6493974569610265067656) (lf 12550856883) (lf 15906676963) (lf 11275165736)) (node (lf 981886983818403986) (lf 35738222026805) (lf 2023635) (lf 15772467302)) (node (lf 811043) (lf 35738154827808) (lf 3178773) (lf 811043))) (node (node (lf 11208302727) (lf 15906349229) (lf 114912724066449) (lf 15771861020)) (node (lf 1677893637) (lf 846777897163456660) (lf 15503794345) (lf 139650057355316)) (node (lf 8117414157133615890572) (lf 103915996946589) (lf 141303956054201) (lf 8117414157133615890572)) (node (lf 125906229469349) (lf 565315) (lf 3350935) (lf 125906229469349))) (node (node (lf 40134926082057) (lf 16040452239) (lf 14967070931) (lf 11274616867)) (node (lf 100615985504407) (lf 101717107974297) (lf 2056427) (lf 126456722931776)) (node (lf 8191210140627843072142) (lf 69823216705591) (lf 1153060609606779068) (lf 8191210140627843072142)) (node (lf 88858040197222780681601030) (lf 4899528711) (lf 3309947) (lf 88858040197222780681601030))) (node (node (lf 7379454313395251101828) (lf 106114751766673) (lf 753744) (lf 1335403)) (node (lf 119307817394325) (lf 136902151184537) (lf 140203773452463) (lf 2064579)) (node (lf 87045020344130017658339344) (lf 105015911309471) (lf 141304359002361) (lf 87045020344130017658339344)) (node (lf 26391030841380) (lf 12175328519692063703106) (lf 139647641436176) (lf 26391030841380))))) (node (node (node (node (lf 9518817198302440767492) (lf 12416589993) (lf 1925327) (lf 92369177608216)) (node (lf 918828891648401540) (lf 864788446912512144) (lf 6913040483) (lf 2064547)) (node (lf 7969822190145161576596) (lf 4094124059) (lf 7449747505) (lf 13422649416)) (node (lf 106113677910169) (lf 140200551833759) (lf 141304291852480) (lf 106113677910169))) (node (node (lf 10000343173) (lf 3288703013) (lf 16040714383) (lf 10940022812)) (node (lf 7674638256168252833928) (lf 33538661720085) (lf 60480052543558) (lf 100067638165556)) (node (lf 103914386186381) (lf 106115557187741) (lf 17114800375) (lf 2031851)) (node (lf 1351717) (lf 106115691389089) (lf 3227943) (lf 1351717))) (node (node (lf 11208417415) (lf 7449468967) (lf 753732) (lf 92369580261406)) (node (lf 86321931657363) (lf 4161200166) (lf 136354878750920) (lf 125356540198966)) (node (lf 122606352326807) (lf 9298023808194401632412) (lf 13946306040904549089338) (lf 122606352326807)) (node (lf 6641602578041397330052) (lf 1859779) (lf 3293515) (lf 6641602578041397330052))) (node (node (lf 92919001325703) (lf 26941055115281) (lf 761885) (lf 12215148598)) (node (lf 819742003734659206) (lf 101717107875993) (lf 139104127590573) (lf 139650862661696)) (node (lf 35736342749209) (lf 96114251527134608856825886) (lf 8523825262) (lf 35736342749209)) (node (lf 100616656707719) (lf 927851487757353094) (lf 9663963152) (lf 100616656707719)))) (node (node (node (lf 1597573) (lf 10994736881380318609442) (lf 6241755205) (lf 10201096216)) (node (lf 96217938927759) (lf 3959857203) (lf 1876069) (lf 100066832859176)) (node (lf 1269787) (lf 12685107379) (lf 7382630448) (lf 139651399532616)) (node (lf 106113677893777) (lf 9371806279240076607646) (lf 3227907) (lf 106113677893777))) (node (node (lf 13221798021) (lf 11879686309) (lf 5436465225) (lf 105563585773596)) (node (lf 14161191059) (lf 270245118056103956) (lf 16040911015) (lf 109963242962996)) (node (lf 121508719763613) (lf 139100906021021) (lf 17114783927) (lf 17047576702)) (node (lf 55528894308389) (lf 141300197695649) (lf 3260715) (lf 55528894308389))) (node (node (lf 1122313) (lf 12819243183) (lf 16644776136) (lf 109961766567966)) (node (lf 99516339658901) (lf 9076653869361651925158) (lf 893035) (lf 16644489270)) (node (lf 122606218076311) (lf 69823350956091) (lf 17114816731) (lf 122606218076311)) (node (lf 30239724216359) (lf 6778560517) (lf 3342691) (lf 30239724216359))) (node (node (lf 110510650499205) (lf 4362477609) (lf 140202699612319) (lf 13422362659)) (node (lf 1677885448) (lf 106115288703129) (lf 7449927759) (lf 15302418532)) (node (lf 35736342732825) (lf 140200686117051) (lf 140203773386943) (lf 35736342732825)) (node (lf 6715398561535624495238) (lf 43985364631620) (lf 105562780467216) (lf 6715398561535624495238)))) (node (node (node (lf 1335443) (lf 1925293) (lf 15906611405) (lf 126454038577176)) (node (lf 113811198828687) (lf 12282405043) (lf 59380406698020) (lf 109962437656616)) (node (lf 102815008792731) (lf 12550824091) (lf 811059) (lf 16644866148)) (node (lf 303139) (lf 35738289143840) (lf 3350935) (lf 303139))) (node (node (lf 4764803079) (lf 11611185293) (lf 5436416017) (lf 125354795368476)) (node (lf 1677893651) (lf 846777897163571348) (lf 15504023721) (lf 15772057652)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 16712130745) (lf 8117414157133615939732)) (node (lf 88255274378863047984037892) (lf 9445602264933595480224) (lf 3277117) (lf 88255274378863047984037892))) (node (node (lf 40134925950981) (lf 16040452263) (lf 6241869851) (lf 16644292638)) (node (lf 87421443301523) (lf 9076653868811560468630) (lf 1941739) (lf 13087801408)) (node (lf 7010483411371519295630) (lf 35738356146207) (lf 141304224522429) (lf 7010483411371519295630)) (node (lf 56627600613383) (lf 1630279) (lf 3187075) (lf 56627600613383))) (node (node (lf 110511187435657) (lf 97318524493969) (lf 139652943790238) (lf 15435874339)) (node (lf 101715094462613) (lf 136901614280857) (lf 69826438291535) (lf 2031683)) (node (lf 2214797329) (lf 106115691307167) (lf 9445881521099197104318) (lf 2214797329)) (node (lf 22542605918217) (lf 13490512009) (lf 15771762704) (lf 22542605918217)))) (node (node (node (lf 1409359877) (lf 1532067) (lf 5436465167) (lf 16912678936)) (node (lf 7674566190327676371080) (lf 12282388627) (lf 15906676901) (lf 15771959336)) (node (lf 981886983952621714) (lf 35738221977645) (lf 2023603) (lf 16644882534)) (node (lf 1351843) (lf 106115691421881) (lf 3162395) (lf 1351843))) (node (node (lf 13355786375) (lf 15906218125) (lf 114912791199944) (lf 16644276252)) (node (lf 3556974613) (lf 1499191) (lf 16711983305) (lf 105565330604086)) (node (lf 1302559) (lf 139100905971885) (lf 1153058410315055288) (lf 1302559)) (node (lf 125905424130181) (lf 581699) (lf 3178821) (lf 125905424130181))) (node (node (lf 79791760533807327459983364) (lf 8781505959783715618958) (lf 9224371956933029675162) (lf 11275624488)) (node (lf 100615582834823) (lf 136901614297269) (lf 1941613) (lf 12885778496)) (node (lf 8191210140077751713934) (lf 69823216705567) (lf 1139548160517701820) (lf 8191210140077751713934)) (node (lf 88859811084653856798556166) (lf 6912860231) (lf 3342715) (lf 88859811084653856798556166))) (node (node (lf 86321394720901) (lf 106114751733905) (lf 6174670880) (lf 1925283)) (node (lf 101715094446217) (lf 136901614182553) (lf 140203773255855) (lf 17046683715)) (node (lf 88521357631641) (lf 140200551866551) (lf 141304359002305) (lf 88521357631641)) (node (lf 22542538801160) (lf 1695949) (lf 85772107743256) (lf 22542538801160))))) (node (node (node (node (lf 1106053) (lf 11879653513) (lf 1925339) (lf 98966247473176)) (node (lf 9961593105863934074886) (lf 864788446778294416) (lf 106993846205060452603936802) (lf 17046683683)) (node (lf 7969822186296669536392) (lf 8254890043) (lf 7382859856) (lf 15772221512)) (node (lf 106113677910161) (lf 140200551768223) (lf 3162371) (lf 106113677910161))) (node (node (lf 11074084997) (lf 7315267629) (lf 8781650092566125265038) (lf 92369446043676)) (node (lf 27489535688723) (lf 32988906012708) (lf 60480052543526) (lf 105565196386356)) (node (lf 121506572230797) (lf 139101174472891) (lf 16712130791) (lf 2064491)) (node (lf 29140078370853) (lf 141300197744817) (lf 3309863) (lf 29140078370853))) (node (node (lf 13355901063) (lf 7449600047) (lf 753684) (lf 98966650126366)) (node (lf 99516071190675) (lf 34088551858214) (lf 136354878750888) (lf 126456051843126)) (node (lf 122608365609119) (lf 1564735) (lf 17114833147) (lf 122608365609119)) (node (lf 8412526040113757855906) (lf 1613893) (lf 3342667) (lf 8412526040113757855906))) (node (node (lf 110511187370119) (lf 3288703017) (lf 139103053766813) (lf 12885426211)) (node (lf 1253401) (lf 136901614297257) (lf 1067481769849749676) (lf 13422362691)) (node (lf 2214846489) (lf 96114251522628260181950494) (lf 8523825214) (lf 2214846489)) (node (lf 127005875314855) (lf 1035941177349128326) (lf 92368640737296) (lf 127005875314855)))) (node (node (node (lf 1204359) (lf 1433773) (lf 7315497029) (lf 13087473688)) (node (lf 113810124972175) (lf 3557187603) (lf 55531981545509) (lf 105564391079976)) (node (lf 10404369013426501156891) (lf 12685107355) (lf 7248412720) (lf 126459138850916)) (node (lf 106113677861009) (lf 1581121) (lf 3252619) (lf 106113677861009))) (node (node (lf 7231862348606289805445) (lf 12685025453) (lf 663631) (lf 10469531676)) (node (lf 14161207443) (lf 32988905898004) (lf 9076870067985174806694) (lf 125356405981236)) (node (lf 121508719730829) (lf 106115557138605) (lf 16577781943) (lf 2064632)) (node (lf 55528088969221) (lf 7121298999747529801888) (lf 3309867) (lf 55528088969221))) (node (node (lf 22541666164743) (lf 16040468655) (lf 14564262040) (lf 125354929586206)) (node (lf 99516071190661) (lf 9076653869361651925142) (lf 909419) (lf 16912924726)) (node (lf 122608365592731) (lf 35738356211759) (lf 17114816699) (lf 122608365592731)) (node (lf 56628003282983) (lf 97926681079912863791333380) (lf 3309933) (lf 56628003282983))) (node (node (lf 92919001325701) (lf 3288670225) (lf 140202699514015) (lf 13423108168)) (node (lf 2147688456) (lf 136902151184565) (lf 7449927727) (lf 15435874371)) (node (lf 2214830105) (lf 106115691372719) (lf 9445881521099734106334) (lf 2214830105)) (node (lf 8486285992611741450374) (lf 40136872591368) (lf 109960827043856) (lf 8486285992611741450374)))) (node (node (node (lf 1597587) (lf 1433763) (lf 14832738445) (lf 10201423896)) (node (lf 783713206245908614) (lf 12550840499) (lf 55531914428452) (lf 125355600674856)) (node (lf 120407194837147) (lf 9224227824150620029082) (lf 8188084274) (lf 16913301604)) (node (lf 319523) (lf 292768064666468384) (lf 3178761) (lf 319523))) (node (node (lf 2617368583) (lf 15906218149) (lf 663569) (lf 126454307012636)) (node (lf 3556941843) (lf 828761849185206420) (lf 16711999689) (lf 16644472884)) (node (lf 8117414157133615939724) (lf 139101174472877) (lf 17249018073) (lf 8117414157133615939724)) (node (lf 99517413531813) (lf 9445602264933327044768) (lf 3277119) (lf 99517413531813))) (node (node (lf 22541666230281) (lf 12819226767) (lf 8255135771) (lf 16912728094)) (node (lf 100615582834835) (lf 106115288719541) (lf 1958123) (lf 109964048269376)) (node (lf 8191075032088930599054) (lf 69823350956079) (lf 1153060609606910172) (lf 8191075032088930599054)) (node (lf 56628540203047) (lf 5302198343) (lf 3219847) (lf 56628540203047))) (node (node (lf 110512261177481) (lf 106114751783057) (lf 139652943691934) (lf 15436374118)) (node (lf 119307280507029) (lf 106115288604825) (lf 69826438291503) (lf 2031811)) (node (lf 4362346521) (lf 140200686117039) (lf 9445881518900173848766) (lf 4362346521)) (node (lf 26940786663433) (lf 14027399305) (lf 16644177936) (lf 26940786663433)))) (node (node (node (lf 4630585349) (lf 1925307) (lf 7449731087) (lf 139648178307096)) (node (lf 7674638247921714299016) (lf 6863008549520194945170) (lf 15369543845) (lf 16644374568)) (node (lf 1286173) (lf 11658630518499585654812) (lf 2056371) (lf 16913317990)) (node (lf 1368227) (lf 106115691421873) (lf 3326235) (lf 1368227))) (node (node (lf 10134610055) (lf 1433647) (lf 114912791199888) (lf 16912711708)) (node (lf 3557007381) (lf 34088551858214) (lf 16711983273) (lf 12214362166)) (node (lf 34087008198682) (lf 139100905971869) (lf 2056315) (lf 34087008198682)) (node (lf 99517413499013) (lf 811075) (lf 3227973) (lf 99517413499013))) (node (node (lf 84122371432583) (lf 1450033) (lf 1810525) (lf 12080021539)) (node (lf 100615985488019) (lf 106115288719529) (lf 7315693613) (lf 15772155968)) (node (lf 1318945) (lf 69823216672815) (lf 1153060608667254972) (lf 1318945)) (node (lf 88859811120685952352403462) (lf 6912794631) (lf 83572547584016) (lf 88859811120685952352403462))) (node (node (lf 95118293082253) (lf 864788446912544936) (lf 753696) (lf 2031651)) (node (lf 119309428007061) (lf 9150449853405433594024) (lf 1144045712696983726) (lf 17047249022)) (node (lf 88521357631633) (lf 140200551866527) (lf 141304358969537) (lf 88521357631633)) (node (lf 26391030841352) (lf 1794253) (lf 86871619387416) (lf 26391030841352))))) (node (node (node (node (lf 1204357) (lf 6789194545579406164104) (lf 1053962173398220994) (lf 100065759117336)) (node (lf 87420906365063) (lf 1466419) (lf 15504023779) (lf 17046986878)) (node (lf 7969822190145161576584) (lf 8254873627) (lf 7382859824) (lf 16644636744)) (node (lf 88521223381137) (lf 7084410014100092207262) (lf 3187075) (lf 88521223381137))) (node (node (lf 11074117765) (lf 4094009381) (lf 1712209) (lf 98966515908636)) (node (lf 10134659219) (lf 32988906012692) (lf 56631426072614) (lf 12080144436)) (node (lf 88521223348365) (lf 103916399665309) (lf 16712130743) (lf 2064619)) (node (lf 55528357437477) (lf 141300197728433) (lf 3326247) (lf 55528357437477))) (node (node (lf 13356032135) (lf 7449468943) (lf 557076) (lf 100066161770526)) (node (lf 99516339626131) (lf 105015642742935) (lf 126459139653800) (lf 12214689846)) (node (lf 87421577519247) (lf 35738356244535) (lf 16980599003) (lf 87421577519247)) (node (lf 8412490009117514285188) (lf 6778593349) (lf 3318163) (lf 8412490009117514285188))) (node (node (lf 110512261111943) (lf 4362477613) (lf 139103053652125) (lf 12886237248)) (node (lf 17593863929864) (lf 136901614297241) (lf 1957999) (lf 13423370312)) (node (lf 2214846481) (lf 106115691405495) (lf 8523726910) (lf 2214846481)) (node (lf 127005875364007) (lf 1646665) (lf 98965710602256) (lf 127005875364007)))) (node (node (node (lf 1335431) (lf 1417379) (lf 7315628109) (lf 109961363914776)) (node (lf 96217938911367) (lf 3959873587) (lf 59930162274341) (lf 11274838056)) (node (lf 10404369013426366930962) (lf 16845873339) (lf 1007715) (lf 15301697636)) (node (lf 864779649745649808) (lf 35738356260897) (lf 3293443) (lf 864779649745649808))) (node (node (lf 1105927) (lf 15906250925) (lf 663629) (lf 13087506460)) (node (lf 12013756563) (lf 103915996881045) (lf 16711999717) (lf 126455917625396)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 141303956299993) (lf 17047683198)) (node (lf 55528894341157) (lf 9445602264933595545776) (lf 3326251) (lf 55528894341157))) (node (node (lf 40134925950983) (lf 12819226791) (lf 16644776088) (lf 126454441230366)) (node (lf 99516339626117) (lf 9076626847213796245654) (lf 876643) (lf 139650191573046)) (node (lf 122608365592727) (lf 35738356211743) (lf 141304224768189) (lf 122608365592727)) (node (lf 30239321546759) (lf 125907840344261) (lf 3285391) (lf 30239321546759))) (node (node (lf 110511187370117) (lf 4362477585) (lf 139652943790286) (lf 15301640227)) (node (lf 17593863929864) (lf 101716973658265) (lf 8523735119) (lf 15436636262)) (node (lf 2214830097) (lf 106115691372703) (lf 9445881521099734106302) (lf 2214830097)) (node (lf 8486322024707295297670) (lf 43985364631560) (lf 125353990062096) (lf 8486322024707295297670)))) (node (node (node (lf 873787397950718084) (lf 1532079) (lf 15906480269) (lf 15771828248)) (node (lf 44531361898505) (lf 12148170899) (lf 59380406452260) (lf 126455112319016)) (node (lf 102815008776339) (lf 1548349) (lf 2056439) (lf 139653278580836)) (node (lf 417827) (lf 35738289045536) (lf 3326223) (lf 417827))) (node (node (lf 10134560903) (lf 12684992653) (lf 114912858284177) (lf 10469859356)) (node (lf 1946361877) (lf 846776247694688404) (lf 16711999657) (lf 16912908340)) (node (lf 8117414155484147122316) (lf 139101174472861) (lf 17249018041) (lf 8117414155484147122316)) (node (lf 99517145063557) (lf 9445602263833815416992) (lf 3309887) (lf 99517145063557))) (node (node (lf 40134926016521) (lf 16040583343) (lf 14967087323) (lf 139648580960286)) (node (lf 87421443301511) (lf 101717107974313) (lf 1925347) (lf 125357211287616)) (node (lf 8191210140627843104918) (lf 69823350956063) (lf 1153060609606910140) (lf 8191210140627843104918)) (node (lf 56628540137479) (lf 6912811079) (lf 3277179) (lf 56628540137479))) (node (node (lf 110512261243017) (lf 106114751766697) (lf 6241787937) (lf 1925155)) (node (lf 119307817394327) (lf 136902151184553) (lf 140203773452495) (lf 2064451)) (node (lf 4362346513) (lf 140200686117023) (lf 9408965512754617893054) (lf 4362346513)) (node (lf 216195324652584968) (lf 7969930299079227113608) (lf 16912613392) (lf 216195324652584968)))) (node (node (node (lf 2483200005) (lf 1053944579064430754) (lf 14966972615) (lf 86871887822876)) (node (lf 7674638256168252850316) (lf 1482805) (lf 1062975421309026468) (lf 16912810024)) (node (lf 51129237069845) (lf 11658617006051033448476) (lf 1728691) (lf 139653412798566)) (node (lf 1466531) (lf 141300197744829) (lf 3211553) (lf 1466531))) (node (node (lf 11208351879) (lf 3288719399) (lf 119860928987282) (lf 139648446742556)) (node (lf 3556941829) (lf 4161200178) (lf 15369576617) (lf 13087719478)) (node (lf 34087008198670) (lf 139100905906333) (lf 8523833435) (lf 34087008198670)) (node (lf 125906229502117) (lf 1630403) (lf 3162443) (lf 125906229502117))) (node (node (lf 92918464454791) (lf 26941189333009) (lf 761947) (lf 12080930868)) (node (lf 100615985488007) (lf 106115288719513) (lf 13429720636300764741676) (lf 16644571200)) (node (lf 35736342749213) (lf 69823216672799) (lf 2089087) (lf 35736342749213)) (node (lf 100617059377319) (lf 127007083520135) (lf 85771570872336) (lf 100617059377319))) (node (node (lf 112710479126669) (lf 797232803100295312) (lf 655392) (lf 2031779)) (node (lf 6789122479188201341064) (lf 9150418326558640242840) (lf 1076488969238724782) (lf 125357748158536)) (node (lf 106113677910173) (lf 105015642808479) (lf 141304224751809) (lf 106113677910173)) (node (lf 26391030824968) (lf 1925325) (lf 10200834072) (lf 26391030824968))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb422a1c4d10a85 0xae2164c2c90a36 0x6f606781bd0672 0xae2168c2930599) (w 0x87a399c0cf036e 0xa9a1b5c36b06ea 0xaca39ac2890176 0xb0239bc32f05d6)) (q (w 0xf5c0e884a70a26 0x1cee05d80e88e73 0x82c1ae81cb0579 0x16342d085a90366) (w 0xc2c2858b0b0e 0x4e4186811a8367 0x144415f430d8262 0xa2415f45a18aca))) (q (q (w 0x1cfe2a285548e7b 0x1d0636f82fb0d19 0x1adc35c85790e7d 0xbac34647438d6a) (w 0xdcc10f474585de 0x60c083437386d2 0x1d2624184a28e8f 0x1d2e2a2857b0ab1)) (q (w 0x145c29185570e61 0xbe43a0474d8a76 0x15f42bc86e08e9f 0x1cc42bf86e28ea3) (w 0xbd434e47538ea2 0x15623a0c7410e9e 0xcc43a5474f8a8a 0xbbc179869c8eab)))) (q (q (q (w 0x1cbc2bd86de8eaf 0xb223acc7530e5a 0xe0c166475b8706 0x12ec30c475d8a56) (w 0x18623afc60f0c22 0x1d04301860905ee 0x1a2417d86b48e83 0x15142ab47578eae)) (q (w 0x1d8e0c4861e8ec3 0x87a0a9c17b02a5 0x146c1594765836a 0x1da613b821e8ecf) (w 0x1dae35584490d69 0x156a0aac17b02a9 0xa24154476d882e 0x1dc627485668edf))) (q (q (w 0x1dce22e84db0ab5 0x1444145856306c9 0x1dd628e855686cb 0xfe42d685c70b85) (w 0x149c29d47778416 0x1dee14b82b28ef3 0x15623bec1b50571 0xc5c2ac477f8662)) (q (w 0x164c2d7478188ba 0x14ac16645af8416 0x1e160f182c88f07 0xcc40da836b075d) (w 0x1e2628984948f0f 0x87a3c5c33d0ab1 0xd141cb478d8a92 0x1e460bd86428f1f))))) (q (q (q (q (w 0x5a3c9c22b043d 0x1b2a37ac67f0dea 0xaca3cac2e305f6 0x77c1644797867a) (w 0xdee1bd821e8f33 0x15923cdc4db0ab9 0x147c167479d8a7e 0x14ac167479f8a32)) (q (w 0x16b62d6820a8f43 0x1e5a3d1c5230a75 0x35400b47978526 0x1e9637e86cf01b6) (w 0x1e9e0c48337076d 0x4023d4c1ab0559 0x1ec04c47ab80e6 0x181416d86068f5b))) (q (q (w 0xb9c17986a28f5f 0xd4415e47af8f5e 0x1ece0d582a48f63 0x4223dac0b10209) (w 0x5a42fe47b78192 0x5a41ab83968f73 0x1ef62a2856c8f77 0xc2d485d10b15)) (q (w 0xca419d821e8f7f 0xad23e1c2b30f83 0x17442e047658eca 0x1f1e14982b48f8b) (w 0x87a3e4c2890579 0x12523e5c32b067e 0x164c2c847cd8356 0xde4118821e8b23)))) (q (q (q (w 0xa4c16882b50566 0x1dee063877a8b27 0x1f3e1a2853d0ac9 0x87a3e8c1ab03f1) (w 0x33c3cb47d38532 0x1f5e05e84448fab 0xf1c36a47d988c6 0x10c424047db8dae)) (q (w 0x1f7e2a6821e8fbb 0xdca3f0c26b03f9 0x5fc1db83b50666 0x1f9621a847e8fc7) (w 0x189a3f3c3c70885 0x162c00147e9816e 0x9241d7458b8b1a 0x9241d9458d849e))) (q (q (w 0x44c0ab47eb849e 0x1fbe02a80ec8fdb 0x1fc635583c70d59 0x1fce36183c70d81) (w 0x6740f387d30599 0x1fde14982b08feb 0x14823fcc4330bcd 0x10c41f747fb8622)) (q (w 0x1dba3ffc0590ffb 0x1efc10548018176 0x6fe0df87f68f7f 0xfaa401c2db0f8d) (w 0x16a410548058862 0x17062e083f88b53 0x87a403c321043d 0x18ac193c339064e)))))) (q (q (q (q (q (w 0xc3c3b248098dba 0xfaa187c4d90a3a 0x15e438b4765878e 0x45422d480b8e2a) (w 0x1f4222dc54b08d6 0xa4159454b84d6 0x203e11882b2901b 0x1fa2408c0bb0551)) (q (w 0x2bc14e47e98176 0xa7621a85ec815f 0x28a409c2db0fed 0xb6c16848158876) (w 0x5d40b6862a902f 0x206e28885649033 0x16162c385850005 0x11122c3c36f0759))) (q (q (w 0x118c23e481d88c6 0x1f7e26c87de903f 0x2042410c0b70889 0xc52411c193032e) (w 0x15142b748258532 0x20a63ec863e904f 0x1faa415c4630c51 0x1f0a3f5c33702fe)) (q (w 0x1f0e0ce81eb0526 0x166a416c3830aed 0x57423f459b8ba6 0x20c6034809a905f) (w 0x1112419c35f0b41 0x1ec41848358162 0xbec03b81089063 0x9a41cc48378892)))) (q (q (q (w 0x201e196880684d3 0x20da118c2310685 0xd5c2b2483982f6 0xb9c06c82cc9077) (w 0xaa42898492907b 0x4c00780e0907f 0xec413a8806801f 0x2dc3144841876a)) (q (w 0x155c24d82b09087 0x14ec28b851b108b 0x147411582b0908f 0x158a424c22f0aae) (w 0x84413e484b89d2 0xe22426c24b0712 0x382427c20d0422 0x87a428c007000a))) (q (q (w 0x8b413f485389f2 0x21561da83b1049a 0x2036149880d1025 0x201a42bc3c7088d) (w 0x87a42cc3310e4e 0x127a42dc3230666 0x1f6c223485d878a 0x21863e086e090bf)) (q (w 0x84414a81c70561 0x11402382ce90c7 0x13cc27a8776808f 0x42401282b489e7) (w 0x144c25344f5819a 0xedc1b6885a90cb 0x21941624867876a 0x21ae26d855690d3))))) (q (q (q (q (w 0x21b61f387f1088d 0xb2a437c06f0f6d 0x12ae1b8856f0956 0x21c608380230205) (w 0xad415983090461 0x21ce06582b88463 0xdcc43ac2490769 0xdca43bc32d100e)) (q (w 0x21e61d883b704f2 0xdcc13a808b04b5 0x21e4196880710ee 0x21ee28e82b290ef) (w 0x68c28e886b092d 0xb2a435c2b90566 0xd9c10f487d83ce 0x2206089831490ff))) (q (q (w 0xb2a441c3c507ed 0x1c9a442c52b06e2 0xf1c24a48878aae 0x92c3c948898906) (w 0xacc15c82950f27 0x1644001488b876e 0xdb443a82ca8b23 0x1c2c1eb886890eb)) (q (w 0x21c050488d8d9e 0x22461848388911f 0xad21bdc38106f5 0x47c09e48938382) (w 0x47e1e384470886 0x15bc44ac2530595 0x225e29585450702 0xa4c168824f059d)))) (q (q (q (w 0x145c2a4821f049f 0x226e24184a49133 0x2246168824f1121 0x38a407c80f0569) (w 0xe5244ec007000a 0xd5c1ca489f84d6 0x7241a282c89143 0x220e44187069147)) (q (w 0xb42452c2490591 0x120c25348a786f6 0x164c44848a987ae 0x164e14982b3049e) (w 0xb42448c52b114d 0x1b52168c3710a56 0xf5c25448a78976 0x225c3e048ab89d2))) (q (q (w 0xfc04c48ad8526 0x2ac29048af8072 0x218636e88609163 0x87a459c0430595) (w 0x209a45ac335064a 0x15ba45bc8b5049a 0x22941da48b98a3a 0xf4c1fb48a586da)) (q (w 0xfe43e285bc9177 0x3643ae45bd879a 0xdf42b847c58526 0x155a45ec7df043e) (w 0xacc445851d09a6 0x15d2445c3310762 0x1c522b9c5730a2e 0x38a2bac709078e))))))) (q (q (q (q (q (q (w 0x71a071c293052e 0x8ce0cd80270466 0x13fa1f2c3bf07c9 0x135427e44ff89aa) (w 0xf861df83e089fb 0xf8a244c3c30911 0xf0421f43bf877e 0x7ae0ce81ea87c7)) (q (w 0x7b20f7c19d03dd 0x134c27241ed833a 0x71e0cd81c6887f 0x7120e1c19b0385) (w 0x149c40b41c58336 0x2be18980ae89cb 0x1f12168c2d505a1 0x66c3c9431385b2))) (q (q (w 0x1cde06587368f27 0x76226fc4cb09bd 0x6540ee41d9832a 0x76e0ca81da83bb) (w 0x12121e6c3b90799 0x1a1c3d24485899e 0x1f1633388088f4b 0x20f2404c2db1019)) (q (w 0x61c418480d8a4e 0xcee19d8848902f 0x218a3fac52d0fe9 0x61443c48318436) (w 0x21261d388b6907b 0x13ca255c52b0955 0x61443b44f3899a 0x1e1e0cd878690c7)))) (q (q (q (w 0x6ca1b2c28906c9 0x163c00141b38326 0xe2c480028b1f 0xfe2105c5ab0415) (w 0x170c1fc45898b7e 0xfe62e283f88b57 0x12122dfc5c90909 0x175c2a144858b96)) (q (w 0x17162ed85428b87 0x16222a1c5d90a85 0x175400145898ba6 0x168e2e885a28007) (w 0x82a2dfc5d10b7d 0x171c2c7420b8b9e 0x16ae2e385aa8b1f 0x16722cbc5b90b2d))) (q (q (w 0x16e42d3459d8b72 0x16e637880168b4f 0x5a1e0c3c1002d 0xf0c00b45c78cd2) (w 0x172634880168787 0x5a2e5c6eb002d 0x1b4c00b45cf8dce 0x174e37c80168ba3)) (q (w 0x5a2eac6fd002d 0x1bbc00b45d78d7e 0x176e30680168bb3 0x5a306c6a9002d) (w 0x5420340178c5e 0x2e0058406802b 0x16e2008c011080d 0x68424444078cf6))))) (q (q (q (q (w 0x2be0cf80ae8913 0xf0a2dcc1910b8d 0x66424241a18342 0x12160cc85be8787) (w 0x172a2dfc65b0b91 0x19b42e745c78ce2 0x172e33385d08b93 0x17522e7c6830ba5)) (q (w 0x198c2eb45d18d0e 0x175633a85d88ba7 0x18322ebc6010bb5 0x188c00b45d98cbe) (w 0x176e3fa82c8802f 0x2122306c16908fd 0xba43c3439d873a 0x19a60d5883e8c5f))) (q (q (w 0x19ee06d80d50b95 0xa92348c1ab092d 0x1efa354c1ab0f12 0xa9c0d4828d0516) (w 0x940e346bf855a 0x1bd2012c2b5101e 0x1c8c0058011002a 0x36c06a86f48da7)) (q (w 0x1bae1a782be8dcf 0x1bbe21f82390ab1 0x153440783430565 0xdec3c1454d8a3a) (w 0x89420687768de3 0x89624984950996 0x1be635583d70d5d 0x1ef42b88257070d)))) (q (q (q (w 0x13a435746fd8a8a 0xa4c0db82b48f07 0x1e7c0f183c08f0f 0x1bbe37785548f13) (w 0x1e7e06d80d50b7d 0x1fd606d80d50bb1 0x22d41ce83750769 0x9d413c887e873b)) (q (w 0xed241fc3b70762 0xe741d8484986da 0x21de11d80a2873b 0x26243cc4270145) (w 0xac243fc24b04aa 0x20c414a88b78052 0xcec125821f1063 0x22fe44583b70762))) (q (q (w 0x230615c82330271 0x11ea461c43107e1 0x8d421f48c588c6 0x156415888c78826) (w 0x232628b851b0aae 0x15742ac822f0f19 0x7340e987be8f1b 0x1efe2a28570839b)) (q (w 0x71a45fc331117d 0xac41598029046a 0x232e2ae85590a3a 0x20c614a88310565) (w 0x233613c8275043d 0x120c27481d10949 0x10b421783f8919f 0x10fc28e855a91a3)))))) (q (q (q (q (q (w 0x8cc03e807f056e 0x74444d48d38272 0x220614a88809137 0x235626584cd0a0d) (w 0x235e0ca819303f1 0x19fc39188cd0be9 0x16ac2e684de91b3 0x173614882be89bf)) (q (w 0x110a46dc36f0599 0x117c23e48dd88be 0x2386246851491bf 0x238e36783770c8d) (w 0x238c1b783710cad 0x239605980e891c7 0x239e2ab8413087d 0x16ca474c08d013d))) (q (q (w 0x18aa18fc31f0416 0x129a475c5eb02fa 0xd7c2b348ed83a2 0x23c6209855891df) (w 0x2c00880150b95 0x1504230877691e7 0x159c2b2847909de 0x73c16048f58f3a)) (q (w 0x1ec03580a291ef 0x23e62bd87be80d7 0x128a447c061111d 0xeb247dc48309d2) (w 0x1f404c48fd85aa 0xdbc47e48ff810e 0x2406217848091fb 0x3b21adc35b0ac9)))) (q (q (q (w 0x124c3374903809a 0x4d2482c1930332 0x82c2da49078236 0x1bd21b1c30106c6) (w 0x1d822dac06b111e 0xb54159488f8af6 0xe0c3df49098526 0x6540c981fa9217)) (q (w 0x14405c80ee921b 0xcc4197863c921f 0x244e19889089223 0x245616a83310fed) (w 0x245e2e080b30b15 0x246615b851d0ab1 0x246e26884cd0ac5 0x24761a585410ac9))) (q (q (w 0x1c9436d87550e51 0x24862898490923f 0x4f2207c40f0921 0x136c2aa4923821e) (w 0x5400885c6924b 0xd142b249278016 0x23ce36e88f29253 0x1dda2dac17d0b69)) (q (w 0x1194369491d923a 0x15242ad492b88ce 0xcf40e387f6925b 0x20240e3492f8faa) (w 0x162a498c2db0fee 0x239648188e5121e 0x1e5a481c5790ec1 0x1174221490f8162))))) (q (q (q (q (w 0x201a499c5450ab2 0x20f4431884104ae 0x10cc23f4807830a 0x67c0cd82b090c7) (w 0x24de09480d0926b 0x24e628e88c70aad 0x24ee311832f1269 0x24f638888070bdd)) (q (w 0xaca244c4d70911 0x95c27f48b7916e 0x23c64788902927f 0x1174231878b0c51) (w 0xb6c45689309283 0x21f61bf887c9287 0x250c2ab82351025 0xb6c2bc8545115a))) (q (q (w 0x8cc14b82b69287 0x496092809a928b 0xaf61a681d50579 0xefa4a3c1df0595) (w 0xf8a4a4c045083e 0x5cc431494b815a 0x25360b8881e90c7 0x15ba4a7c0cb0565)) (q (w 0x1cc084495189fe 0x30c03285be92a7 0x21bc3cf8103020e 0x1bc06681088f3f) (w 0x255e295882692ab 0xe724acc3e30a41 0x1e8a1cec3710a56 0xe408247a38afa)))) (q (q (q (w 0x15ec1ce4039859e 0x256e2bd8826873b 0x14ea4aec0690211 0x61c2f2495f8afe) (w 0x10d4240479f8f3e 0x60406b810692c3 0xd5c3b8496380ba 0x259e06985be92cb)) (q (w 0x71a4b4c45d08f9 0x422015c02b093a 0xf3224ec103006e 0x71a4b5c5850b76) (w 0x28a4b6c2b5101e 0x117422240a380fa 0x25c61bf880c92df 0x25ce064806901fd))) (q (q (w 0x139212bc2571129 0x225614985271166 0x79c27c88b91109 0x22e602181ec9167) (w 0x20f419188cd0fc5 0x1f8e29187be8647 0x20f60c288cd0759 0x1e4a4bac7550d3d)) (q (w 0x6fa3c9c7f706ce 0x120c24941bf8672 0x50c0a5813092ef 0x1ede03687b68297) (w 0x16824bcc0bb088d 0xeec402497b86a2 0x15fc3bf48058772 0x25fe0b387e492fb)))))))) (q (q (q (q (q (q (q (w 0x15724c0c16108f9 0xcdc2ac4983866e 0x23b24c2c57b0a8a 0x155a476c3bd0776) (w 0x261e2718545066a 0x1eaa4c4c5030acd 0xbcc15947ab8302 0x263617682b29317)) (q (w 0x263e0c0807101fd 0x40a3f1c5790fc5 0xe5a4c8c2f90312 0x1b924c9c34f02d2) (w 0xee44bc4995900a 0x15b449f857092f3 0xdcc1d6493f8a46 0x26660ae847c932f))) (q (q (w 0xe4a4cdc2890a29 0x1bb24cec34f02c6 0xd4415f48ed91da 0xc5c39a499f8512) (w 0x12d4476868e9343 0x1af440286e50982 0x23b6135850a8d7b 0x1bca35ec6bd0de5)) (q (w 0x19408349a385ce 0x36c01c49a581b6 0x1bcc25d89948073 0x269e2bc853a932b) (w 0x1bec25a88fb0dd9 0x1ba41dd86f7134e 0x201437286bd0a4e 0x265440286e50892)))) (q (q (q (w 0x117449243bb8de6 0xa8428a46e58922 0x1af44d183ba8dd3 0x1bb60f282ce8777) (w 0x77237dc077020d 0x14ac41648058b46 0x249616b82b2905b 0x1f1e16b81b90f8d)) (q (w 0xac2440c37d1101 0x1da24cac1b9052a 0x14b4165476984e2 0xd641ae87769347) (w 0x18ac3c586a49353 0x18aa4d5c0b70176 0x126c40949ad867a 0x26be2a288ad0aae))) (q (q (w 0x24b23dcc1750f71 0x1642496c21f0f96 0x175a4d8c0b5017e 0x185c0058011002a) (w 0x255e1bd89569367 0x8e4184c309043d 0xeda4dac5590aaa 0x81a4dbc2b90252)) (q (w 0x11fa011c0290046 0x26ee21989b982ce 0x13fa4dec0cd101d 0x21d2211c2590846) (w 0xa5c2dc49bf8a3a 0x4244aa802500ca 0x1a024e0c44905e6 0xb024e1c6850af2))))) (q (q (q (q (w 0x235a4e2c197032a 0xf5c25348d784d6 0x6640ca84af0ce6 0x6640cb8514938f) (w 0x272e2bf86809393 0x12c4c7890d0cb1 0x5740bb80ff0bc6 0x10c4306847f0c82)) (q (w 0x199429c84490cd6 0x40a29cc0b11396 0x273621880b1105e 0x1ec617387b10cc1) (w 0x19940cb8195139a 0x65c0ca87b0939b 0x196413581f68f63 0x6544e6866b00ee))) (q (q (w 0x1ec4082804b0326 0x272c29c80b10cca 0x271433041059386 0x19ca29cc0d903ef) (w 0x130425b866b1156 0x9ac1cb4661832a 0x1a141ab86610cb2 0x10c423f46618af2)) (q (w 0x5a4224866b0f63 0x19940b486609157 0x1a0429c86411396 0x243c3104105820a) (w 0x14e60ba894d01d2 0x25f4330c0b112dd 0x1a0429c86651226 0x14e616d89c90a7a)))) (q (q (q (w 0x202415980a70b71 0x225416581df0f82 0xa4c33b819109ca 0x19ca487c2db0a4e) (w 0x12dc337866b1152 0x25f60ca84bd0982 0x3542dc80cd1125 0xe5a4e1c29301b6)) (q (w 0x9ac4e185ff02c6 0x270433549c585b6 0x2742f1818f0866 0x109c4018025004e) (w 0x3542dc847f019a 0x57c29c85ff01b6 0x19644e2892f0c42 0x92c332864112fa))) (q (q (w 0xdb4127837f04aa 0xb6c2938293041a 0xc44458415f868a 0x178e29c85fe8623) (w 0xacc058881d0c41 0x64433b815f0f82 0x178a458c2db0526 0x1f0415988b10196)) (q (w 0xa4c0c8867702be 0x9ac1cc415f85b6 0x1884332816b1163 0x20243ea83170662) (w 0x196444a80a70b72 0x13944e185ff121e 0x1902497c2db02be 0x9ac0b580dd1142)))))) (q (q (q (q (q (w 0xc5c33286210b72 0xacc48987971126 0x19641498895125e 0x13944e185ff121e) (w 0x26ba497c2db02be 0x64449786850af2 0x272342c2db0cee 0x924013892f884e)) (q (w 0x9423f818f04a2 0x1f5427a87c11006 0x5a44558809019a 0x36406a86410b72) (w 0x15fc33285390bfe 0xa4c16d82cb112a 0x64434284e50a4e 0x6460af890f0cee))) (q (q (w 0x64429d84490bc5 0x243227ac2db0a4e 0x57c487865900b2 0x22a229cc4f50cd6) (w 0x19cc27a866b032a 0xb2c44a87c303ce 0x19dc342866f0526 0xb6c293815f121e)) (q (w 0x3d429c85fe832b 0x13940c8853b032a 0x57e16d852702be 0x251a011c22d0045) (w 0x49c04e419186da 0x57c340409d8142 0x3343c341278cfa 0x154077415f85ae)))) (q (q (q (w 0x49e09381f6832b 0x15c20fbc1830761 0x60c4cb44f58a52 0xba419089948a73) (w 0x36c03180fe8643 0x178e11d843e8b73 0x1dc2254641882e 0x2402337c10301fe)) (q (w 0x2f4155467388c2 0x65c18b83370c42 0xaae093865d0326 0x6640cb853d0a29) (w 0x24144e3867c8333 0x19ac25d89048c43 0x155c26d867d0c42 0x66634082ab0332))) (q (q (w 0x6660cc88d70cc9 0x19f40cc897d0cb1 0xaa408285fe8333 0x19740c981971046) (w 0x41633e8199024e 0x257a093c2f503ed 0x12c3da419385f2 0x66618b82a4832f)) (q (w 0x182a0fbc2dd0759 0xef424242ab8776 0xeee1de83c285eb 0xaaa1dec2db1129) (w 0x15ec4c343c392f2 0x17fe29189a6890b 0x21f2305c2d70f0d 0xb8c2dc46218a5a))))) (q (q (q (q (w 0x15362a2854c8b73 0x18ba32cc54511e1 0x132c26f462f8af6 0x1976338893c89bf) (w 0x26da332c52d1165 0x15e4499466b865e 0xa0c10682848cef 0x11cc20084748507)) (q (w 0x11ce2bc8658850b 0x1bd223ac3810cc9 0x2452033c69d00ce 0x3449b4659836a) (w 0x11841fc4665800a 0x120c3e6467d88be 0x1a1637484468d03 0x1574320c6410271))) (q (q (w 0x74414482c08dd3 0x6c60d882a88f0f 0x15523dac10512d5 0x11943c547c392de) (w 0xb6c3bc47cd8a8e 0x111c4d8867c8fab 0x242a411c1050fce 0x13c42d6487d8a56)) (q (w 0xa3414585630b1e 0x137424782a90a22 0xf5c2514895820a 0x15142bd84f49157) (w 0x22ce388892689eb 0x235e2a2852b0a41 0x1952478c57b1305 0x186c36687310626)))) (q (q (q (w 0xbbc4a749018d6e 0x56c0bd8118920b 0x1664060411982b2 0x19ba060c1050b0a) (w 0x3344ae415b85de 0x166627c857685df 0x14a425684d510a5 0x1ef62bc87bc90a7)) (q (w 0x242e1b782dd0591 0x90e11f82430a15 0xc22486c2931249 0x4c40998255046e) (w 0x1dda0abc15702aa 0x1254249840d09ba 0x14fc2b14237820a 0x13ce08284f28613))) (q (q (w 0x1afa47ac10511e9 0x4140e646bf820a 0x8960828224839b 0xa2c2c1050b09) (w 0x4142c84003820a 0x162e082858a8b23 0x16b22c7c1050b1d 0x4142d745ad820a)) (q (w 0x16a608285a88b5f 0x2472105c1050415 0x4143bb490f820a 0xc7e082831e8eef) (w 0x245a472c10511c9 0x4141b14917820a 0x247608289a886c7 0x1bd2082c1051361))))))) (q (q (q (q (q (q (w 0x12f438649258186 0x32437a4927896e 0x5a41c949338186 0x1c4103439386ae) (w 0x14740ef82ce926f 0x24f62ad892d0a2e 0xa4013811b026d 0x16142ca411b800e)) (q (w 0x16a42d181d8826f 0x2576218850a929f 0x41a4b5c45f0889 0x1edc37386f500c6) (w 0x148c292871e92f3 0x260e05b80e892fb 0x26ca4c3c59107f1 0xfaa4cac46708ca))) (q (q (w 0x26ca1eac42907aa 0x256c3df84570842 0x223c3aa84130af6 0x148c30c44298662) (w 0xbb415c44298852 0x117422286190162 0xcc444782350eaa 0x185c300842906d6)) (q (w 0x223e0d582a88853 0x8e409c49978512 0xb5c3fb42398476 0x1bc40ef87d28fef) (w 0xb6444947d38592 0xdec2bb4893819a 0x1bb629686ec934f 0x221e26984d9110d)))) (q (q (q (w 0x26a626984d90aad 0x42201dc03b077d 0x1f224d7c107014e 0x2ec07547c983a2) (w 0x10141ff84689363 0x13642698555136f 0x7b416549c1866e 0x27162bf89a89387)) (q (w 0x22e616588b90599 0x149c1de82931385 0x271e21a850a9387 0x27062bf89c11389) (w 0xfaa4e4c7270e46 0x271439349cb87ae 0x2736294856e938b 0x256a4e7c0c901fd))) (q (q (w 0xfc08c49d18a52 0x221a01fc00d0086 0x84c13e4043862e 0x1c8a443c2191392) (w 0x253a4e9c887096e 0xe3c23f494f89ba 0x275e06c838893ab 0x2766145828d0399)) (q (w 0x11fa09bc13700b5 0x240c39349db82ea 0x5d41cb49dd862e 0x84c0f8827c93bf) (w 0x101a4f0c9c90432 0x3fc40b89e38186 0x5d40b886170c72 0x53c0a883e10092))))) (q (q (q (q (w 0x1b740ae81690ca2 0x15bc101820513a6 0x135426c85230ada 0x84c10c89c90502) (w 0x1c8c26083ff0876 0x80e20189e10d36 0xd1410189dd0729 0x136439185230ade)) (q (w 0x1b7412e84d309aa 0x15e439342039392 0x80e1018723040b 0x26bc4b187b7080d) (w 0xf863d887048503 0x120c26088ab0e09 0x221c27484bd0e22 0x274c38c82030e56))) (q (q (w 0x205e28d82b08407 0x1c8a443c1cd03f1 0x80413e42038406 0x80c4e482190426) (w 0x80e27687768403 0x1c9a109c58f0b49 0x10c423c427d9382 0x117426087050b4b)) (q (w 0x1c9c26c84d30aaa 0x18e403882809157 0x5c430b85f30ca2 0x5740ba817702d2) (w 0x1c1413e86dd0f62 0x1a6c45585350982 0x1cee39d86b28503 0x26dc30b833d02ea)))) (q (q (q (w 0x9f436e85ff0892 0x136426985551352 0x26de0ba83989157 0x14ec293889b0d91) (w 0x13a44db86170892 0x26a418b88ab0e56 0x9f436e828104d6 0x12ec38884b50e32)) (q (w 0x26bc20347118e4e 0x18e4039896310de 0x5a40b885f30ca2 0x1c42203c15d02ee) (w 0x270c39d4205840a 0x25ec1cb86c9068a 0x9ac0f8821902ea 0x12d413e86dd0502))) (q (q (w 0xb2401f81ec8e77 0xd4432886c901b2 0xc5c44f88a1068a 0x101c23e845d0ab6) (w 0x1604237873b0c2e 0x1c4429a82050e56 0x100c10e821909b2 0x9ac0f884d3080a)) (q (w 0x12d413e86dd0502 0x1b7421889da807f 0x81601f870504fa 0xf8208dc11b038d) (w 0x4b404f421d807e 0x1ef43b0855502a2 0x135426c8579104e 0x1c9c291820109a6)))))) (q (q (q (q (q (w 0x5c42f986510c72 0x1b740ae817702d2 0x100c1ff843b04fa 0x278a0a8c21d007e) (w 0x7ac06c810310e2 0x13544b183bf095a 0x7ae26b84030432 0x1554100c45d08f1)) (q (w 0x134c26c81eb0a6a 0x1c14218828103e2 0x5741028617007e 0x5a432881770be6) (w 0x1b7410e81710c72 0x131c393852504fa 0x7ae01f828103e2 0x12bc38c84e912b9))) (q (q (w 0x1c14140826b03d6 0x1cac13e86dd007e 0x5d423e403f82a2 0x15bc1cd89c482a3) (w 0xfc29b85330e56 0x1b720f5c4d509b2 0x155422e81eb02a2 0xfc29b84d909a6)) (q (w 0x10c1c842058e4e 0xbec34d804384d6 0x7ac36e82050c2e 0x1364395856f068a) (w 0xfc299853709aa 0x1b2439a86b283d7 0xc5c30b82e505e2 0x81601f85371352)))) (q (q (q (w 0x26a418b89b70c2d 0x1a6c135803f0a6e 0x1c9c13e86dd040a 0x1a6c1a88042840b) (w 0xb9c17d86dd0d92 0x14dc0f5820505f2 0xf2c24a403f807e 0x1641f84043835a)) (q (w 0x7ae028858a835b 0x16b2102c8d108fd 0x56a10cc3550696 0x143c252421d8196) (w 0x1c8a13ec4e91096 0x1b44e7403f807e 0xe6e21a81368503 0x91612082450949))) (q (q (w 0xf861e4840f0885 0x3421ffc3311359 0xa648989150052 0x158a201c37709e9) (w 0x82c2d944058a7a 0x2302207c31d080f 0x11be17580cb065e 0x134e06582d90f2d)) (q (w 0x1aea26ac2d90f41 0x135e370862b09a6 0x136631f84d30d9d 0x181430d84290c39) (w 0x11be0c4846e8853 0xdc416644f58c7a 0x228c3b8453385be 0x135c30445b384fa))))) (q (q (q (q (w 0x17ce01f889889af 0x185e2ac87cf0761 0x145c29e89290599 0xdb40ce821e8c73) (w 0xfc16682cf06ce 0x6c00f81fe8ca3 0x7e26c861c8037 0xab212fc25f0b51)) (q (w 0xd6a26cc1a50636 0x8a418e435b8a82 0xec224bc4970d52 0x6940d9469b86de) (w 0x1a920d9c1ab0512 0x244c30344d789ae 0xc042b246b38c0a 0xcdc35d43018a82))) (q (q (w 0xdc433346c98c52 0xfc295882712ae 0xdc4333837a8dbb 0x9842d44705807e) (w 0x98c12f426184ca 0xc6c18c888684bf 0x8fc09b81fa84c7 0xaac2c585a904be)) (q (w 0xd241a985a8847f 0x73411f81f884bf 0x102c3da423f8556 0x1712132c445088e) (w 0xec2182c451060a 0x247c3584349866e 0xfe4206850c88a3 0xdc447c440d91a2)))) (q (q (q (w 0x171636186d70a56 0x1c460cf819d0595 0x1c6635d887d0c91 0xfb211fc28b047d) (w 0x12a2391c3d9009e 0x36c2e7472783a2 0xdae01f836a8e57 0xdca10fc03f043d)) (q (w 0xfc3174373807e 0x176e01f85da8c5f 0xc9a39dc03f0f95 0xfc42d4327807e) (w 0x1f2e01f88668f6b 0x22d21bdc03f06f5 0xfc3e047cf807e 0x216e01f88bc8f83))) (q (q (w 0x22b22c9c03f0b25 0xfc4484867807e 0x210601f8840910f 0x2a378c03f0de1) (w 0xfc45f400b807e 0x20fe01f883e9123 0x23323c6c03f0f19 0xfc0084899807e)) (q (w 0x5601f80148023 0x250a403c03f100d 0xfc1ce489f807e 0x20f601f883c873b) (w 0x1e4a191c03f0645 0xfc4da4793807e 0x228e01f89569143 0x24b23b4c03f0ed1))))))))) (q (q (q (q (q (q (q (q (w 0xfc0ab48ab807e 0x14e601f853882af 0x269a456c03f1279 0xfc3e948b5807e) (w 0x1ae420186ae807f 0x181a201c6450d4a 0x216415c82d505d6 0x22f606985ce8fa7)) (q (w 0x143245fc00b0bb1 0x95c45a48cd84d6 0x100e20186b684af 0x172a45ac9351121) (w 0x5ec32348f9818a 0x8e421f491f89a6 0x24a609c855b082e 0x174a496c545067a))) (q (q (w 0x173a49ec00b002a 0x442ea4943802a 0x24b24abc00b002a 0x1f4a4d3c0cb02f6) (w 0x5fc2ef47d3836e 0xec2475c8eb030a 0x4445f49a986d6 0x9dc1b548bf802a)) (q (w 0xad24d6c3b1076e 0x15c24dac19f0336 0x3641c1875d0a3a 0x1da41d649c18a56) (w 0xa543b449c386e6 0x24d415c82b30c5e 0x542df462f8662 0x1da41da45bf8016)))) (q (q (q (w 0x1d163a2888a938b 0x1da23b1c1830ec5 0x27261db83b106ce 0xc943e787691091) (w 0xe1410f48499392 0x1a8c05d860693a7 0x277603d802c93b7 0x250e00580111285)) (q (w 0x278618c831b0b59 0x77c2e783270e65 0x1c4416580df01ba 0xa4c29583830eba) (w 0x2796241849493c7 0x5624f3c3850f7d 0x14ac12b49e98846 0x2f430242578a8a))) (q (q (w 0x18424f5c7e90bf6 0x10fa4f6c6ad0176 0x4e42ad807d00fe 0x14a41c2859893df) (w 0x27c63ec86328b33 0x27ce0bd81810bbd 0x27cc30f81870bc1 0x1e463c8862493eb)) (q (w 0x278e32a89e30c79 0x26d440782570f81 0x1a3212bc293121a 0xdec4a3497592ea) (w 0xa4c19c87c513ef 0xc9a3e2c6670a56 0x27de486833913ee 0x27e60ce800f059d))))) (q (q (q (q (w 0x26226ac1e309a9 0x4e40a3873b04e6 0x1e120a3c07b0262 0x12cc36c478581b6) (w 0x27f60dc87f693f7 0xae43b381b50ca1 0xdfc1bc821e93ff 0x14740dc89ee86f3)) (q (w 0x27be19e82b30572 0x11e2214c4290c11 0x10842384a01886a 0xfa501c7bf104e) (w 0x1194479403f86f6 0x11fc21a85ea940b 0x28260ae8187140f 0x23ca505c0c30205))) (q (q (w 0x1a22506c46b08da 0x283e345862509a6 0x872508c1b50fed 0x22c0a9421d82f6) (w 0x4cc0ab873b0ad2 0x11b44a8456982f6 0x1d6c4e0851d03ca 0x254629583830eba)) (q (w 0x181a4e0c1770fc9 0x4440ab48439086 0x6743d0866282af 0x33c2eb47a1833e) (w 0x1b322ebc5fb018e 0x6bc152472b8e56 0xdc1034a138636 0x16fe00885be942b)))) (q (q (q (w 0x241a49ec0111279 0xd9c10f49078186 0x272445287ce942f 0x2866045809a914b) (w 0x186a50dc2930dd9 0x1f92359c6090d66 0x1e5c3154a1d82ba 0x1db250fc6bb0dc2)) (q (w 0x27bc0da80830a3a 0x1ccc15c81390566 0x270e08989c28edb 0xeb413b89ef8266) (w 0x105413d80829443 0xdcc4f7812f075a 0x21ec3bf40839386 0x35c07f44158662))) (q (q (w 0x34c0ab487b80c6 0x270e2a4821e82af 0x49c1db827706e5 0x9de1b68a16824f) (w 0x55a0edc5a703b5 0x120c1f041578026 0x27be39d81388b4f 0x217a1f6c3d707d9)) (q (w 0x275415349fb93f6 0x285e11a821e93ab 0x7660ec85a30b81 0x27243e582710f69) (w 0x19fa4e4c1890b47 0x288e0cd865f1006 0x203c1938379128d 0x289614985270566)))))) (q (q (q (q (q (w 0x289e06f80dd0de9 0x28a631d80b70c31 0x28ae32287970ca9 0xa4c397852b13ed) (w 0x1abc37c874893ef 0xdea517c3e7145b 0x14ac1658207045a 0x18fc05b861c9463)) (q (w 0x2c415d85930f4a 0x28d63cb872c9467 0x57c3734a378162 0x28e64a6863a82bf) (w 0x13042ba4a37946e 0x159438a850f092a 0xc9c0ef82cb068a 0x149c3e38a230f2e))) (q (q (w 0x200c0d182930566 0x253431e4a3b8162 0x28fe4a6861e947b 0x36c06a894d002d) (w 0x183428183949483 0x159c51f8a410f72 0x77c165834506fe 0xc5c51d8a3d0f82)) (q (w 0x200c1598593036e 0x288c1498a370a4e 0x140e2af838d0162 0x19143dcc4310c19) (w 0x28de26080d90d56 0x3740be81470bb1 0xd5c1ad89229477 0x1d40178a3b0c8a)))) (q (q (q (w 0x179c48b86ab0b3a 0x1174218842d11a2 0x19cc23f87e511be 0x2cc05c817508fa) (w 0x1a9c0588a370c0a 0x11fa03ac6b7023a 0x263c2f3892382ee 0x28ec30686449477)) (q (w 0x2c426086ab0862 0x1ec43554a3d8d6a 0x12e42d986ae9483 0x28f430281751482) (w 0x1ad40588a2300ea 0x253431340758a06 0x1d62818075147b 0x77c16583810e61))) (q (q (w 0x27dc29382b3064e 0x221a281c2930f2e 0x1cbc5148a438dce 0x2c4149880f0c16) (w 0x148405683c08c17 0xb2c0f28a458912 0x1534443837b077a 0x200c40781b71466)) (q (w 0x1f1c281860b0a4e 0x182e1c680b10526 0x1aac4c787f91475 0x156422e87dc8ff3) (w 0x1adc2bc8545067e 0xfc3fc864502d2 0x288c26086ab146e 0x1fe635a86b90162))))) (q (q (q (q (w 0x130422685ff0d6d 0x1ad435c87f91467 0x2c451180750c16 0x288c03a860b147a) (w 0x244c39640758162 0x1fe605886df0c17 0xacc3cb832f0dc1 0x244c2e74a378526)) (q (w 0x28ee33d80db01aa 0xa4c40786510b25 0x200c0db8a3a947b 0x2dc488862a9477) (w 0x28dc51e8a3b0d66 0xa4c3fc85270566 0x157c0588a230576 0x9ec29a87ca8d67))) (q (q (w 0x1edc32289bb0bce 0x1fd60c487f501b2 0xb3435783450ee1 0x1b42ec829b0dda) (w 0x20dc35587f501fe 0x16e629381890b72 0x257c2ecc4c10899 0x2c42dc86b70feb)) (q (w 0x19122dcc5270d4a 0x1fe606c847d02c2 0x15fc452815d0f61 0x1fe426086ab0d6e) (w 0x16e431389eb08c6 0x288c35986b50d4a 0x77c3e945b98162 0xb4444280b70dce)))) (q (q (q (w 0x27dc36f863b1452 0xa4c05882bb0e5e 0xcbc3e286e28d67 0x19ec30447c5823a) (w 0x1b8c3158887016e 0x6460c888588fa7 0x203c0db87c50fa6 0x1acc29388030566)) (q (w 0x28ca359c0b10526 0x1ae42be85a30312 0x1fe429947c58d4a 0xed40ae87dc8a67) (w 0x1e8c3b4876b0fa7 0x27ac23185330532 0xdc42be87c50c4e 0x1ad435c86a50a4e))) (q (q (w 0x288c03a85b90d66 0xc9c50840758162 0x220a299c37f06f2 0x109c073844707d2) (w 0x5d401b804508fe 0x1c4c0d18976806f 0x22b44fe87f709b6 0x213c396845d067a)) (q (w 0xb2438d8533088a 0x78c22780371436 0x31c06786190dea 0xe3403a8a350196) (w 0x89201bc55f0cfe 0x18ea022c41d0a1e 0x1d401b8225903a 0xc9c0da82b0806f))))))) (q (q (q (q (q (q (w 0x78c165838106f6 0x27dc06380cf0dea 0x1cbc295867f0526 0x203c01f43e9806e) (w 0x19fc149815f0b73 0x1b9c26a86f482bf 0xa4c0af80cd018a 0x95c22c894a82bf)) (q (w 0xa4c244872d0a42 0x1cb212bc7c70a56 0x268c1c084598f82 0x19fc149825703ca) (w 0x243433f82930b72 0x116212bc38d0a9a 0x77c45b84598cfe 0x34442883830596))) (q (q (w 0x13562958293014e 0x93c0da84590561 0x57c12b84d5007e 0xdc397852b07d2) (w 0x1caa01bc2930cfe 0xc9c0db824f01aa 0x134c4828a231006 0x149c14982bb0196)) (q (w 0x159c229804482bf 0x4f409f883b06b6 0x28ac2228163072a 0xd1430d87150dee) (w 0xc9c11e81df0596 0xacc51281a3062e 0x288c3e387971006 0x1160af85270526)))) (q (q (q (w 0x14cc1258a1501c1 0xa4c19381df0596 0xabc34182578a4e 0x270a1f4c0c7067a) (w 0xf04165852103be 0x37c1bc81a10b9e 0x13c4277823688b3 0xd6c2b3850f0a7e)) (q (w 0xaac30885fd1076 0x2224260864a89ab 0x2122a6c64d0c9e 0xfe42cb847f012e) (w 0x91c20e83b90816 0x4fc223856708a6 0x58c22280e7027a 0x21425b854c810b))) (q (q (w 0xef41a284d5010b 0x6d422c80e1005e 0x204c4fe89350346 0x11406380cf07d2) (w 0x57c293829300ea 0x6843fd4045806e 0x31c06783890f12 0x6740f18a3d0a66)) (q (w 0x114272824f059e 0x149c1c682930abe 0x288c2814045806e 0x31c1578256812f) (w 0x14840ef87de82c7 0x17440d083c10596 0x1c2a12bc0df06f2 0x1c7a1c4c8890982))))) (q (q (q (q (w 0x1c5c1c483b9896e 0xfa61de838986f6 0x68c0da825701c2 0xa4c0b1881313fa) (w 0x95e06780c70a4e 0x1a1c00783830e21 0x221a007c52704ae 0xc9c2e88813036a)) (q (w 0x93c167819d03c6 0x25c06380cf001e 0x149c149815f008a 0x207400b400f806e) (w 0x6dc06a80db002f 0x20ec2a640459006 0x149c24485210a7a 0x200c0d182930f8e))) (q (q (w 0x25e07080ad096e 0x135404b802f0109 0x203c3e3834506f2 0x11440181a30526) (w 0x11603a8037001e 0x77c0f2830f1489 0x1141de82cb010b 0x1f1c40182b3036e)) (q (w 0x11601b85270526 0x29c06d80cd002d 0xb1c0118378812f 0x2b640e863c8047) (w 0x8c16581df0f82 0x25c068880910a2 0xa4c03a8045014e 0x11600780370a4e)))) (q (q (q (w 0x26d438889d701a1 0x4c00482150436 0xdc293838d008a 0x5a022c55f001e) (w 0x148200bc0cd018a 0x6d424480ab0be6 0x202440989fd01a2 0x28f400b80ad0f82)) (q (w 0x93c167819d03c6 0x1d42af80451436 0x3c01b85270526 0x1f1c1c482ca802f) (w 0x200c0d18293101e 0x1f1c29380850a4e 0x200c0db82930566 0x200c40781a307d2))) (q (q (w 0x1161498a230f8e 0x3340788a310ba1 0x21615780a70526 0x214068802301c1) (w 0x6d41bd4023814e 0x8c40488130ba2 0x29c29382930596 0x278c0b5881e8047)) (q (w 0x214409d87311202 0xaec3e085cf019a 0x11401181df014e 0x8e01b800f002e) (w 0x6841e088d70b9d 0xa4c01188090ba2 0xdc00b8045014e 0x1406d80d08047)))))) (q (q (q (q (q (w 0x3d42ff4085814e 0x1a1c49a80d10686 0x8c10780090436 0xe3402280a7010a) (w 0x8e00b800f006e 0x11615987c10461 0x1c7438a88a90e11 0x286c3e084bd0982)) (q (w 0x93c167819d0392 0x174204bc2930a4e 0x122401f821f0622 0x202440989fd036a) (w 0x6740f18045012e 0x286c272824f059e 0x149c00780170046 0x3e149838d006e))) (q (q (w 0x9f44bb8361129d 0x9dc4d1871b0ee2 0xd6c15881a3036a 0xbc0f188850e5e) (w 0x194c30580c70dea 0xa4c15d81f1144e 0x27f438987330cfe 0xa4c4ff4017865e)) (q (w 0xde0da82768047 0x78c16782c9102e 0x5c01180c70dea 0x19fc36f832f0e66) (w 0x130442f40178526 0xef422c80e08047 0x149c149802304ee 0x58c40989fd036a)))) (q (q (q (w 0x25e06780c70196 0x172a056c93b0ccd 0xc9c0f18813006e 0x25c272824f059e) (w 0x28dc06380cf015a 0x1d408e80170a4e 0x1cb200bc00f0526 0x21437a80cd0052)) (q (w 0xa636f860b014e 0xcb442c82770f31 0xc5405486f4806f 0x1e64164821f03c6) (w 0x6d432882770a2e 0xa401b88b70fee 0xa4c33f86df0c16 0xde40e862a8053))) (q (q (w 0x203c42c8277128d 0x25e2938293131a 0x173a054c2930321 0x202406880f512be) (w 0x25c05380850152 0xde0148527006e 0x3441cf80f50a75 0x199c4da8711126a)) (q (w 0x149c01b80130012 0x1fec10f40098052 0x172c0da84890156 0x2184404881313fa) (w 0x93c2728a1b008a 0x149c16781e3033a 0x204a01bc2930052 0xdc0548651036a))))) (q (q (q (q (w 0x149c00482cf033a 0xa4c00780170052 0xcfc35b400980ea 0x13043dc86aa801f) (w 0x197c00783790c8a 0x1ab200bc0090d6a 0x1ad43558a2f097a 0x12dc3c186b50982)) (q (w 0x1ada014c0090d6a 0x1ab201bc1df0e76 0x12f426084e7145a 0xd042bc88a3096e) (w 0xb2c14c800f0cbe 0x1ae401b86b50a4e 0x2432f80170052 0x15e43a7400f871a))) (q (q (w 0x1ae4222845d0d6e 0x2435a80750052 0x112437d400f801e 0xa640e8626802f) (w 0x3e03a8009001e 0x168c0ae84c11481 0x1a9432f86b70afe 0x2435a800f0052)) (q (w 0xb5c35a400980ea 0x1bd2004c00905ca 0x20a007c0d301ae 0xde19787330efa) (w 0x11610f87df1101 0x11f203ac27b0be9 0x22c42c408382d2 0x17d413d83ad0142)))) (q (q (q (w 0x21633f8427086a 0x25e15c81b7001d 0x3a054ca290889 0x2ae19e821d0e66) (w 0x28e204bc09702b5 0x11ac36940ab8156 0x31605880e8815b 0x33621a826f0a19)) (q (w 0x314496817d0bea 0x18ec19e855b09b6 0x5d4245845d08c6 0x18644bd872f0a8a) (w 0x18640ba847d0156 0x2ae39686cb0156 0x186419e8a2901d1 0x3c613785f481c3))) (q (q (w 0xcf406581870ed9 0x1734181810e82b7 0x17d40ad8619133a 0x106c33e859d086a) (w 0x18ec09f813d0c1a 0x11f422e846308be 0x2ac329834f02d2 0x2ae39686cb0d7a)) (q (w 0xcc406581890ed9 0xb140ed867c82b7 0x206c3b884ef09e2 0x5cc2fa415f8ace) (w 0x2141d6847f04f6 0x1c1c033815f068a 0x111c37a83c7005e 0x5fc01b80b1018e)))))))) (q (q (q (q (q (q (q (w 0x18ec399867f03e2 0xd4162402f88c6 0x59440d815f027e 0x1864017865306be) (w 0x1d5431d872f02b6 0xcc40f8845d08c6 0xf405085f4805f 0x109c21a876900c6)) (q (w 0x19bc23c829501c6 0x2c40ae82b3012e 0xcc433f844508fa 0x59401b8652807b) (w 0x11f40588a2902ba 0xde30c867f088a 0x1cb436f802f007a 0x1b2c35e80ab005f))) (q (q (w 0x17c47f40678012 0x25e19e8872810b 0x11f2055c4e3043d 0xf436f80e382e2) (w 0x6e404b863b08c6 0x18ec23180a8807b 0xcf406282b88153 0x186439681750152)) (q (w 0x81c02f85f482b7 0x1c1c37a81e110c6 0x138c25f8733043e 0x1174231855b0c76) (w 0x19fc3b48619006e 0xac414b851d0642 0x56c36f81b90662 0x1cb438981b9007a)))) (q (q (q (w 0x146c4f3403780ce 0xf615c82b50f82 0x1c7202fc0d30ba5 0x1c2421889cb096e) (w 0x56e24580678aea 0x1f9a0b1c4630b49 0x56c01b416b88c6 0x64643d864c82b7)) (q (w 0x1b5c326857d0cb9 0x5860b8816f02c2 0xdc0ad84bd0e29 0x1ec20adc0370982) (w 0x18a435d819d82e2 0x5ac31a41a18d82 0x76c1eb88fa83b7 0x8561a8877083c3))) (q (q (w 0x6840f086d50e02 0x1b040b586288343 0x155426d849083c3 0x1174231863f0af2) (w 0xf1c0ed84830fce 0x26d401e86fc8437 0x146c15c83290662 0x253436a403d856a)) (q (w 0x12dc0d0821b0c62 0x147415c8331012e 0x1da41db41a1856a 0x24d415880f9052a) (w 0x86e198895f0afe 0x215c10ec81d0c61 0x68404b80b10463 0x95e0b887dc8343))))) (q (q (q (q (w 0xae4198819d0dad 0xabe04b86330dfe 0x118c10d82570dad 0x1b5a10dc0970c66) (w 0x205c198847d02e2 0x18cc15784630436 0x68604b81a10dfe 0x279410dc4b70d89)) (q (w 0x20bc24e42578fe6 0x175443584310a6a 0x76c19e8905052e 0xdc44483c7036e) (w 0x240a0edc1a302b6 0x18c2157c473087e 0xabc19e82c7929a 0x95c36a82150e16))) (q (q (w 0x1c040d081a3036a 0x18c44c0864a84af 0x1d1422e81890306 0x95c1c6857f082a) (w 0x6840cd81f103b6 0x12dc004803702b6 0x58c31a419b806e 0x2c4065823083b7)) (q (w 0x5740c8419b8336 0x171c3b887b106be 0xabc14b870d0e2e 0x6d419e8905096e) (w 0x18cc06586ff036e 0x66c36186ff02c6 0x56c01b80090342 0x18d20adc037097a)))) (q (q (q (w 0x64623e846311f6 0x56e01b84c102b5 0xafa0cdc9370bd9 0x10c44e541a19242) (w 0x19e0338036836b 0x245a0dbc33d10d5 0xf5423080b907b2 0x1f9c46e844707d6)) (q (w 0x8c61e386130862 0x8c40dac3c70369 0xdc00486bd096e 0x88c283423182b6) (w 0xd6448e823709ba 0x12943b8830903aa 0x120c25183db0b4e 0x12dc385870109d2))) (q (q (w 0x8c4360844d0bfe 0x56c01b80090d7a 0x143c251422380ce 0x8c627483d71096) (w 0x12dc38b82578e1a 0x88c37f844d0bfe 0x12f40ad803700ce 0x75c2534067806e)) (q (w 0x118405c891707ba 0x10b423f415b88be 0xdc26080668447 0x13b40ea84a4806f) (w 0xfac280849080cf 0x1ab43f88483145e 0x12dc37c86af0d56 0x8da0eac0370d6a)))))) (q (q (q (q (q (w 0x13040ea42978a1e 0x1ad425e80370d6a 0x1b942214037806e 0x3a422081a083ab) (w 0x11742ad84db02ea 0x1cbc3968545067a 0x10d42fa41a192f6 0x24b423f817d05af)) (q (w 0xd3c32980e90162 0x1cbc0ba845d0342 0x1b7c054872d12f6 0x186400486cb05d2) (w 0xbc438981f10eae 0x1b7c0ba847d006e 0x7c43ab861905d2 0x1b4a054c03705e2))) (q (q (w 0xa1c15f41a188b6 0xc46058830f856e 0x3a2190c4b30e35 0x3840ba81b90622) (w 0x38630c872d02ea 0x15da188c4bf0e0d 0x116c369846d09f6 0xada196c51b0a3e)) (q (w 0x1384022832d018a 0x18ec19e855b09c6 0x5d433f845d08c6 0xd3c329847d0a8a) (w 0x5d439780e1068a 0x2a40dc872d12f6 0xbc436f86cb0c32 0xdc3ab800905d2)))) (q (q (q (w 0x88c0ad40a983e2 0x1abc35680e90906 0x5d435e84b7097a 0x1d5c30282f70d4a) (w 0x2435181f1006e 0x5d423e80a90d6a 0x1d5c30282f70d4a 0x2a435a81f1006e)) (q (w 0xde06581b68013 0x26b2054c46d0159 0x2b6198862f01f2 0x4f2062c4631041) (w 0x138c1b940e18216 0x2222085c5570762 0x56e24183c70d0a 0x145422382a10929))) (q (q (w 0x6e606b88bc836f 0xfe2150c3db0945 0x24082844107aa 0x17e06b805e85e3) (w 0x12dc197c4c10e01 0x1b0441c86288683 0xe260bb896086c3 0x1dda1cfc1770901)) (q (w 0x130438443c1848e 0x1c5425b871d036a 0xf5433e43e98e5a 0x193a20ec1050817) (w 0xa02229c0d9096e 0x10c41cf445982f6 0x173a1cfc7010be2 0xfa206ec0dd01be))))) (q (q (q (q (w 0x1cf21f4c72d097a 0x5d4074445b869e 0x4ca26ac0bb0967 0x81a276ca210292) (w 0x13bc3bb41bb8376 0x112c0c48978840f 0xb743ec84b90c76 0x140e14d86f48a03)) (q (w 0x230c1f580331045 0xd7c3b8451f87aa 0x15361be87ec8a67 0xb8c01f820d12a1) (w 0xb4e1bf82d28afb 0x6241bfc7d90c75 0x168e1c1880c8b2f 0x16e60c487b51359))) (q (q (w 0x16e41ba82710769 0xdd64e4863284e3 0xdd22dcc4c10dfd 0x9c21bac6c30ce2) (w 0xf6c4c342718312 0x140c37645c787ba 0x65c1f645038502 0x160a0cbc3c710ae)) (q (w 0x65c38d81e51216 0x130a0cbc0d90abe 0x65c397875b03ca 0x112c245870701b2) (w 0xfb624584c2832f 0x25e400680d50a05 0x157c1f685830312 0x243ec863b0896)))) (q (q (q (w 0x343dc8758801b 0x186438381970ca6 0x3c3db837e801b 0xfb602588c2832f) (w 0x65e0c181970e8e 0x1b7c0cb88330ca5 0x65e1e3861912f6 0x41c33780631249)) (q (w 0x194c0bd87b7001e 0x130e3ec845b0c76 0x1b2c22581970eb2 0x1c1c30c8009001a) (w 0x1cbc2d98320801b 0x160a281c0d9032f 0x25e22e6c55f071a 0x1b7c0c4819701aa))) (q (q (w 0x157c3ec863b0b9a 0x25e20cbc6190896 0x3640bd875d0536 0x17cc30686528be7) (w 0x1d6421887d90c76 0x186422581970e5e 0xc41f741978e0e 0x1c1c118832087df)) (q (w 0x130a190c00d0e26 0x1b2c19087590896 0x240068713032e 0x91c487400d8c32) (w 0x102409f85670836 0x5a43ce847f0106 0x9040ec419786ae 0x9f4150830907ba))))))) (q (q (q (q (q (q (w 0x13a42d388fb0ee2 0x1c6a0ecc1f10906 0x2406a81d90a02 0x1c6a120c2bb0de6) (w 0x904123c4b90b66 0x16d2120c5cd0dbe 0x109c21a85f504f6 0x324276845d08f2)) (q (w 0x62433f800f01a6 0x102625c871a8643 0xc84329835f0ee2 0xfa43ec863b066e) (w 0x6bc11b43218012 0x16ac2a080670b5a 0xa84230845f0a2a 0x13a42418289088a))) (q (q (w 0x2425c871b00cf 0x62433780b10de6 0x1b2c19087d90c76 0x242e686df0482) (w 0x8de25f8712835f 0x1ec4f741af835e 0x17d40c3806b04e6 0x11743068427086a)) (q (w 0x1ae064867f0106 0x1b9c32987d90c76 0x2d4052424181b2 0x16a42e1858b08aa) (w 0x284c1a381d70416 0x145415f82bd0582 0xa24379800f0032 0x241f482410d96)))) (q (q (q (w 0x194c25c871b0906 0x90436582890dd6 0x82e11b83e90012 0xdfa139c3070a85) (w 0x1e1414d86f508b2 0xc1e39783830eba 0x16ac28a82730279 0x25ac222822308c2)) (q (w 0xb3c38d82870906 0x1e140f184b9068a 0x19bc05880c30dea 0x18ec0b4852b0de6) (w 0x2418386530fb2 0x183209ec20b0e5e 0x61c2fa8223886a 0x194c3ec863b027a))) (q (q (w 0x1ac004820b060e 0x194c3ec863b00d7 0x1d641058009060e 0xe5a09ec1af07d2) (w 0x16ba137c17704de 0x111418c8305057a 0xa2428a8a13054e 0x12e438d84830012)) (q (w 0x1b2c105866f0162 0x82e0d78759027a 0x82c0bd86eb0ca5 0x1b2c14487d90c76) (w 0x6bc3ac8009027a 0x3630c800d046e 0x4f61ec83ef0581 0x11e4230845f05e1))))) (q (q (q (q (w 0x242188289027a 0x82e3ca86f3035f 0x9ce14489d5057d 0x1d0438384310416) (w 0x1864006879503e2 0x75c204420b8012 0xb0450985a90b16 0x2fc05a82890de6)) (q (w 0xafc1a683470012 0x18643ca820b0512 0x240f8800d0e82 0x2215ec20b046e) (w 0x186400687950e7a 0x16bc1c7820485e3 0x111422f8a13054e 0x1bcc1788347069a))) (q (q (w 0x1e5414481f10e82 0x186400682bd0012 0x16bc4b58204801b 0x8da15ec31b071e) (w 0x22006c20b001a 0x8de006820b89aa 0x16c428284ef0b11 0xc04113831d091e)) (q (w 0xbc605d82a71022 0x206c365834503ed 0x17d413d82f10512 0x3a40ae817308ee) (w 0x1114230845f088e 0x18ec19b80bb0de6 0x1d64004800d0fb2 0x7de1f482370dbe)))) (q (q (q (w 0x17d4329827b0b0d 0x8de0ae817302ca 0x74218842d0b79 0x8da00ec0e708fe) (w 0xd74203423785ba 0x20041808227063a 0x8dc36587350b42 0x118422f8447003a)) (q (w 0x1b7c3ac8337088a 0x18ec05d86f309aa 0x2400681f70fb2 0x75c160400d87d2) (w 0x7de45082c8803b 0x194c1c9831b032d 0x1bcc33780d9032f 0x5ec0cb42378012))) (q (q (w 0x1cbc3ec863b0de6 0x1b9c123844a832f 0x8dc06180c912f2 0x267c3658795032e) (w 0x2439787d90c76 0x25e4120844a832f 0xb8c1f4866f01aa 0x2405e863b0162)) (q (w 0xfc401983ea846f 0x1f9c2198033883a 0x41433e4247878e 0x91c035870685e3) (w 0x17d42af86f307d2 0x8dc0bd8653030e 0x65c00480bd0c76 0x78c0fb406b85c6)))))) (q (q (q (q (q (w 0xfc06186f5041a 0x1c1c120866f0502 0x19fc222845d10ae 0x3320f1c2e30a8a) (w 0x111422e873f09b6 0x240f181870bea 0x1ac1f48197001a 0x1ba2035c06b044a)) (q (w 0x13e4054873b08ce 0x1c6c29489cd0f7e 0x2d405f858f003a 0x151433f86f30162) (w 0xc1447040cd8512 0x111415382a9088e 0x284c2d685af019a 0xd1c1a6865302f6))) (q (q (w 0xafc375863b068a 0x1ac36582890fb2 0xfa400481970abe 0x194a035c48b001a) (w 0x9ec09385f512fe 0x18ec0c487a7066e 0x1b7c3a0867f0fb2 0x240f8806b019b)) (q (w 0x1ae30c800d07d2 0x14a427c8385104d 0xc941b989c4832f 0x49e0c18127066a) (w 0x15cc28c84fb0341 0x138439d83850ae2 0x151433f85550ab2 0x78e27187608343)))) (q (q (q (w 0x7de3ca85030d95 0x87c468823d0b5d 0x15742a484e30c1a 0x25a433f86f30ab2) (w 0x1e7418b831b0632 0x194c0b4839306ae 0xfa4004855f03ee 0x18640358713001a)) (q (w 0x8de06c857c83ef 0x1b9c126806d0375 0x1cec01f88a303be 0x280a01fc67f067e) (w 0x1564271846506f6 0x151401f806d8ec2 0xdfc33f82370a56 0x1b2c3ca81f70e5e))) (q (q (w 0x186400683e90012 0x25ec01fc06b0e26 0x155427080a88377 0xc420d0c5450342) (w 0x68422e8445035e 0x18ec32981bb0e5e 0xfc14487d90dd6 0x3437983e90012)) (q (w 0x1864066806b0e26 0x341f4800903e2 0x103a035c20b007f 0x1f942fa40cd844e) (w 0xb74424815d0316 0x68605d82250cfe 0x5cc1a280750765 0xcdc07482bf02ba))))) (q (q (q (w 0x1b2c144881d0c76 0x2ec03586df0342 0xfa4004800d007e 0x26bc06b85d0801b) (w 0x112403b886f002e 0x17c201fc17b05f6 0x12dc4c78701048e 0x2c4006800901b2)) (q (w 0x1de25b861280eb 0x1304155800d00ea 0x1d600682ab03b2 0x16cc4c784b70be1) (w 0x12f44f641a181b2 0x2414f80750342 0x51a03ac0b1001a 0x6ee02f85a508ba))) (q (q (w 0xd5c23f89890f75 0x114c07f41df82d2 0x192c03881870462 0x1d4260861f0bc2) (w 0x270400480bd0162 0x7de00682fb03be 0x27cc03881bb131d 0x18a432385e906c2)) (w 0xfa417d81f70cc6 0x2405e80b1001a 0xddc1df1382 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(4,11342266420),(5,119860593524869),(6,16644382826),(7,1116980129031184516),(8,119860593524871),(10,119860593524883),(11,75263048690883548272599190),(13,26391030702085),(14,56628540227591),(15,76776124413251055037677592),(17,9187505474986855366676),(18,68915560935102388437680265),(20,98966515908628),(21,108313439436965),(23,5030493198350200099576055448731703),(25,262471398805614510361077522453),(27,633901771461422383023252086852),(28,609131788111892360949530787975),(29,113263121064073),(30,5192928284427612446227116366004372),(31,628948803005596503704857682046),(33,55531914207237),(34,631406246227570903356657623197),(35,9076694401758298259591),(47,6715330999293802741814),(51,314468810313190556531614457876),(53,136350784110657),(54,348491518001475304880847076119080573583517),(58,30575956002482326098213765130183942160),(59,1121489226149183512),(65,6174547999),(66,435807186105872349752217182343),(75,9334881263145278742681),(78,62870636581021727692275848),(81,62870636653085369849487496),(84,1148554259388268703),(85,9335119980315284979874),(86,42540468506029490334268419510201761945),(87,100067639189659),(96,163423802254450952530827460612),(98,237593),(102,32038895677780574146437148),(110,1135007722082852996),(112,85216312164383),(113,6174547997),(120,136349106053169),(130,1842008535035191302),(133,42540427933786269572692149901135708319),(140,4503234731298638596562915014361230),(141,37887460549781589250162963966414012573),(143,3726571099749135671325),(146,547232367410423296172934414472),(147,633901771793477293746580349081),(155,178283313818643190094904737796),(158,360328106055450631),(163,2821343744180241810753128682455294829202047109),(165,67405731727066671241920652),(168,6174547993),(169,57429843203460139597349006),(170,67101249760377172994998414),(171,549711874266461908909560070291),(173,549495786166624309),(175,314468809944098046871442096134),(176,631424684080359010320183992349),(177,598045),(181,6778593309),(200,8486204905274030473248),(201,9335174032858675683481),(202,184665178586120209),(203,9445881522747994398879),(204,103907406004260),(205,4056937535863762914958919015661584),(206,4899479581),(208,5050775608558314918526690343772176),(214,360328106927792153),(215,6235476918610933768213),(216,454892702778163205),(217,172881056005563541084963187352185109266436),(218,6913040457),(219,549494686453628981),(220,1134994527540666500),(221,418469979377009204502315859989),(222,828761848849604741),(223,8449437548707872874653),(225,810742502202318980),(226,1026919682631073957),(227,1026915284316102788),(230,2150190453584585897409895756611588),(234,9445872513890747433028),(236,51081801829150996986085430),(237,126454307012681),(238,10847144912193109417990),(239,8523358239),(240,900819991502037046),(241,9445881522747860287661),(245,119988322751631005075972102),(246,1035923583082487942),(247,1035927981531652230),(256,1810512),(257,2251609940426824538008949281472556),(258,1837526928123772960),(259,2576140874392338474293128824471596),(265,1328598175166021636),(266,69825901109303),(268,14905541226988472623148),(269,1121496374115614774),(270,109961632350228),(271,102266259734690),(273,4362330129),(274,16644276244),(280,8523669577),(281,125355601207437),(283,77380661119065510466805913),(284,8744747577974843482260),(287,1182079703821421509204760077375063581909893124),(289,5369094183),(290,56631426015279),(295,9076626847213997645974),(299,1035953267144425545),(303,14610298723676822274079),(304,1783483730447704105),(305,144296838723723623784526137673458947080196),(306,30225802118760915273826308),(308,292766963879641105),(311,4362584081),(312,633902376256387101061167685785),(313,360323708008964116),(315,869299743725289634),(318,8523669542),(321,105564995911824),(322,17047478430),(331,2494998855066181673283503614443556),(334,109960827117640),(336,60480052543567),(341,548888),(343,9408979025202096079020),(350,2150098845719631868377173477146644),(355,109961632350273),(356,855785096552431766),(360,1148524020133961878),(361,74355690216367624021074070),(363,16644178001),(375,65288783476248604302254213),(376,32039965665502441481871366),(378,218259904036963),(388,8523726939),(390,544759509646406076895413289100),(391,6936791013417231564855),(393,1148518522441425049),(399,32038784983802034472189980),(401,77378373727300121617735825),(403,851279847053607069),(406,42374213582129864299169622234565435549),(407,1121522762394681416),(413,9445872477612233072813),(416,136900539891784),(420,77380587377136758250799261),(429,8523309087),(433,311992928795602618697247981598),(434,96113661226815152495902750),(437,1148524020670759074),(441,869299742987010207),(442,5192861417530201721353289500901404),(444,860288145685758111),(445,1148522920622260386),(447,16644276277),(452,6174547985),(457,69823350931487),(461,200568049464062981875729219588),(462,77078355922229802355146912),(463,8486403073003550900289),(476,1144051205892194406),(477,224307217989731),(478,1121500773102297223),(479,113263121064070),(480,2251609936497372893390938084573199),(481,548917),(486,11953940561512800755716),(490,5302198340),(496,6778798157),(497,14631461010),(498,126457663250566),(500,2064553),(502,9194512452),(508,15053020595190753755202),(511,1139514621720789020),(513,67102024383988087071866910),(514,16845365358),(517,15053020596839685587010),(518,123314344715802654292852784),(522,77380587498735597457416340),(529,16040902799),(532,684616416888258584),(543,130307430383788),(552,990861194435231796),(553,75262384540534103620763678),(556,55616823417928518548504709),(557,35737819324447),(567,68916889154720540321357977),(569,1148557009912176828),(570,77380661335251488196714671),(578,1148557008569901229),(580,15436906723),(587,6409491519195963878710910019469340),(590,7969822190145161560199),(597,633902378359527607842159124658),(601,4362280980),(617,1139511323186667673),(618,4362510361),(619,7083837984370923372568),(620,292763115857453076),(623,32946918338680239438708780),(626,1121500773102297238),(633,314470321470415540720478142508),(634,623990696688986379089479933980),(638,139654017630382),(639,131407076245678),(655,32040260822418669387137077),(665,69825901027359),(668,477901681466873220910678270105),(677,454899300049428518),(678,77077212197062438848536726),(692,2865992888066742328871473610975229720875139217),(697,1153061708313116862),(698,138553767559237),(706,1751936540138848260),(709,1787965337157812228),(710,9445602263833815408807),(711,1823994134176776196),(712,1842008532686258180),(713,5152341163862081262357426180636820),(715,1116998821265743925),(716,9408965504507206557855),(717,3186971),(718,3350811),(720,8523333687),(721,9408960974516347199641),(722,753737),(723,6913040461),(725,14942340130748496445506),(726,1819512527466643500),(729,828762946817482855),(730,614081131044552415654418989201),(732,1121521662883037256),(735,981897982156013608),(736,14610298737421724516418),(738,77078356079876674463203382),(739,262474421489111940856354586628),(740,900800198816596040),(741,864771401797632064),(743,138548264091780),(744,1143994578694602878),(745,819735405523927094),(746,1035908187637710950),(747,6678405983748827086872),(748,136903761666200),(749,8523251547150365327510),(753,130307430383757),(767,1148557009912266936),(774,5369241631),(779,633901772789642016570379337855),(784,8523224525002509770911),(796,9261094287950891630719),(800,71637267518359673010102420),(808,74356059178275094828253334),(812,9334921796642577686697),(816,1810581),(818,995384038536683655),(820,486444288650321940),(821,633892100386920383311192031389),(825,630816),(827,1148557009912037444),(829,7084373967159050666048),(830,1837526928325197890),(832,463926291520200745),(840,486444289657053225),(845,77378373745326616365760671),(852,454900949786730537),(862,1491011),(863,2150098844208105591415721020260358),(868,9334903781686459678748),(873,136354073264332),(878,77380661434355418943291456),(883,1116993323170717828),(884,633901773084911518938060529812),(885,35737819299871),(887,9445872513899271258316),(888,77075810226508334890238102),(890,136349240836228),(898,1148522920622260288),(904,1107989974287311011),(908,633902378470167539329960165406),(913,40136738152455),(915,495452588557656105),(917,9297848146915528572982),(922,32989040255001),(923,869294245831483545),(924,56629748228137),(925,1139514621251829917),(926,4161200181),(928,101709120864280),(929,1062970470419120180),(932,60480052568134),(933,1148557007965921468),(934,77380439996853246471110782),(936,141304358969408),(937,141303955308608),(938,1148557007965921461),(940,17248010304),(941,9408668240539762811030),(942,9408668240540568117398),(943,83569595187224),(944,1153061709319864508),(945,869283249036443676),(946,55530706509894),(947,1112492474403037332),(949,977380085454143540),(951,30240126828564),(952,8523669566),(953,1139548157295566941),(954,1153060608666992819),(955,262470492037476332793191841836),(956,1153058408301527223),(957,846777897163399315),(959,9445872513898734166197),(960,1153060609605738557),(961,1035926878865449012),(963,56628540252201),(965,9445872513898734067869),(966,77380587498732848208527522),(967,105007722922016),(968,6198831172421740118044),(969,58337718299419912026103985),(971,9334881264245931221140),(973,1153060607593250925),(974,8523571262),(975,4381498181901893501738094787100688),(976,1148519070989205558),(977,1148554808674230456),(978,9371635123209427206198),(979,77380587377133459179020441),(980,454896551270359060),(981,65289410566464070132859025),(982,53198639728292136364343429),(983,1121498015665127448),(984,598048),(985,454896551270432809),(986,869298643609600157),(988,4899479583),(989,69823350833183),(990,9408979025203304448222),(991,9445881522749001416894),(992,1139514621721690274),(993,1153060609606909972),(996,463904850171043881),(997,633883637574137181230851162269),(998,1153060607526084765),(999,1139516821281816738),(1000,454892702644117542),(1001,77378373754333815150182473),(1002,1153058408301519029),(1003,6174449693),(1004,434205),(1005,1026930679088717888),(1007,1148555905367113890),(1008,35736879677448),(1009,1148557009912316094),(1010,262161),(1011,6778749001),(1012,98966515687445),(1013,77380587377128510772732061),(1015,22542136057873),(1016,1026930678283411508),(1017,1026930678417629238),(1018,76473745677165626211508376),(1022,4899520520),(1023,40136872370201),(1024,30240126828569),(1025,1121496924677243028),(1026,14647174191377277050886),(1027,77378373727310567179542673),(1028,1121499673590669445),(1029,1157562008733728868),(1030,9187334333253817720985),(1031,828761849185280148),(1032,29140413874201),(1033,1121499673590669476),(1034,510092958781867370335249203336),(1036,105563585519641),(1038,237588),(1039,262173),(1042,9224227824150620070042),(1043,9445881522749001547966),(1044,139648446742581),(1045,100066027872310),(1046,9408965508355497320607),(1047,1318992),(1048,8412562077158187901096),(1049,8523276319),(1050,1220700),(1051,9187383865151929393300),(1054,477902286077402023408285507729),(1055,633883637721715641268445642897),(1056,633883637795502616463772221585),(1057,819740904289386517),(1058,633901773896608790579537944754),(1059,633901773859715317825550090421),(1061,8523825255),(1062,9371810785588147454110),(1063,1144019871287582878),(1065,631419243840446821342454792354),(1066,633897540553135672388972970128),(1067,6778593300),(1069,633902378211913112409670434975),(1070,1062975421308764229),(1071,1026930679088676884),(1074,56629546868774),(1075,633902378470018916152197423266),(1076,463909248687333414),(1077,633901771609009859605614600260),(1078,1026919675986346004),(1079,65289410679057909577621637),(1080,7969822190145161576581),(1082,633899656173292975843179880608),(1083,71636529450430094686429320),(1084,6493974569610130817105),(1085,55616823422433217687486599),(1086,9445881522747390484639),(1087,7047444454062500708488),(1090,9408708773487305965734),(1093,633901771793477300343650123924),(1094,76774169062882844741189670),(1095,454892702778335252),(1096,5192923325110599020957758645354656),(1097,8449433044008532385925),(1098,21103705478206153765817983883341250564),(1099,77380661434325732129390767),(1100,869296994543485073),(1101,495452590638030889),(1102,100066162565253),(1103,631425893781140035533712720034),(1105,77380661434355418943291554),(1107,1121522214182125632),(1109,76473265944715673285705885),(1111,6494006103054195196039),(1112,35738154770464),(1113,1026940575633997924),(1114,5192923325110599038973807294742688),(1115,846777897163571333),(1116,609136019573626447386241253544),(1117,7969930299079092404295),(1119,981897982156111924),(1120,4624934140076169162931527503552660),(1121,4899504136),(1122,5368971293),(1123,130307430523045),(1124,77380587620352029118365877),(1125,633901773084911518939671339176),(1126,59378997141545),(1127,572013784303329321),(1129,42041460300838040539006814173208412305),(1130,876592),(1132,1116998822943662096),(1133,74356059178275094828146838),(1135,745504),(1137,869299739899117598),(1138,1787965338701529113),(1139,77380587633862830215102636),(1140,62871780364728738858016908),(1141,725166955476254736),(1142,60478508769321),(1143,69826370789407),(1144,9408979018054733668509),(1145,981897982156210240),(1146,38387305842832360956346412),(1147,30239925542919),(1148,58035117751989548841205824),(1149,69825901404230),(1150,58337607596435821894566047),(1152,9297726496392966553624),(1153,1148557009912430780),(1155,36558191914900458294591936927297085580),(1156,869298094457921684),(1160,106115557138460),(1161,1139516820879220884),(1162,1139516820879220900),(1163,2150158270771006118223683948429316),(1164,77380587498732848476881044),(1165,1040491),(1166,2576128490155799620174094440783916),(1167,76471236537145840095379486),(1169,5369241617),(1171,136900539891812),(1172,626473226154834526316784754836),(1173,1139547059999326365),(1175,6493907013966452818001),(1176,75264044833085625088704680),(1177,1116979029519540358),(1178,103366442524835),(1180,77380587534779787907588261),(1182,981897982156128310),(1183,77380661420850670529659086),(1184,77380587633837538762530870),(1185,138553096519884),(1186,68915708509049479213768845),(1188,122608969900183),(1190,532509),(1193,65289410679057909309145233),(1194,65289410679069454651039877),(1195,1035947774888738918),(1196,9224480046622554079378),(1197,9408979023553499766974),(1198,7382573104),(1199,9335174032858675683512),(1200,6174277649),(1201,7969822189595405721735),(1202,69825901109279),(1203,50780751177563630084325416),(1204,1810464),(1205,745492),(1206,68915560935102388437680260),(1207,1810452),(1208,9187302805307445731481),(1209,55616491367525793297211525),(1210,9408830369026969960488),(1211,59380540940324),(1213,8523358263),(1214,136905774579814),(1215,253969),(1216,6174269469),(1217,2147721241),(1218,1148557007965921437),(1221,9187325324955051303060),(1222,9187347846801680384148),(1223,55616823417926319323906193),(1224,75263602133731558665928852),(1225,35737819283487),(1226,9335047910074916995096),(1227,454893802491289620),(1228,1319004),(1229,67076786413621),(1231,69823350890549),(1232,103907540246553),(1233,8523251547150365376678),(1234,65289410679070554162667655),(1235,631425893006340754539904475289),(1236,633902376256405123706685505696),(1237,633901773896568260373860524053),(1240,3556974600),(1241,981897982155882520),(1242,101167217795220),(1243,35738154827801),(1244,5368963089),(1245,4899201041),(1246,6789217068525815013509),(1247,633901169285962898889598427296),(1248,532497),(1251,7382368273),(1252,633883637574137177382560440473),(1253,56630218137668),(1254,9445881521099197178046),(1255,55616491367525793297137797),(1256,9408979019154983493822),(1257,9408699767386824523935),(1260,2150190453584401461496005454520324),(1261,819754098428919829),(1262,59243416400319521383055493),(1263,35738289045529),(1264,14905446628856040955950),(1268,72241804224151581202047126),(1269,98966516727829),(1270,1026919681288339477),(1272,125354795368501),(1273,725166961448943632),(1274,725163654659670032),(1276,74355727132375418643136664),(1277,7379562413527853957140),(1280,753681),(1281,77380661434359819338760350),(1282,76472712479359561232523328),(1283,105562780467232),(1284,864779649678516288),(1285,65288783381671362860073107),(1286,9408843892471847182400),(1287,76470756885714495001133084),(1291,1067455377946484898),(1292,62870599701049876713406600),(1294,1318929),(1295,58035228558554226210816028),(1297,100616253898804),(1300,136349912072213),(1308,16644276289),(1311,86871888109598),(1313,5172628522808001532572920202862724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x276c2fe82e500e9 0xa7c4e081df0376 0xca03ac00d0012 0x1b5421885a50882) (w 0x18ac5048033906e 0x342bf80750c12 0x2f405882ab07d2 0x8c422940758012)) (q (w 0xf020ddc0d90c96 0xc6c09f8567085a 0xe4c1ab847f06b6 0xf1c493413f82d2) (w 0x6ec2d984b70e02 0x1da0ddc2e50982 0x77e260860f0462 0x3240a341bb8376))) (q (q (w 0x1c6038866300be 0x8c40a3c4af0d89 0x1c400b86c10fe6 0x191c2f482fb13e6) (w 0x4fc0dd86070c52 0xaac1f4800d1382 0x117c230846308ba 0x1d40048447088a)) (q (w 0x1b5411889fa80e3 0x15fc03884c1027f 0x1c603a83e9001a 0x12dc4c789230be1) (w 0x41a03ac00d05ca 0x175403181bb8a6a 0x116421880750186 0x12dc31a870102f6)))) (q (q (q (w 0x18e00684c105ca 0x18c0da84bd1015 0x1f64306865701b2 0x1b3c260870b0862) (w 0x1c400487530c3a 0x18e00683e90af2 0x282415580b10065 0x267c30487d90c56)) (q (w 0xfa42bf800900c6 0x20dc09f4033801a 0x35c2e540718192 0x43c0a0407581a6) (w 0x19f400080350b3a 0xd6c27782c502be 0x622f88ef06be 0x8c401ac4af0db1))) (q (q (w 0x1d400b86d510be 0x111403880010c92 0x18243158a090066 0x7c44cf87d90e82) (w 0xaac1f4800d0afe 0x600480630512 0xfc38582ab035d 0x187414486eb0cae)) (q (w 0x18c3a987d90c7e 0x341f485790012 0x10c413940178002 0x10c400b82728067) (w 0x18fc32b803f0e16 0x1d4c30e87d90dd6 0x2403182890002 0x135400683e90af2))))) (q (q (q (q (w 0x12dc36c40018012 0x1b5201fc231002f 0x1d6401f80638982 0x3400083e90afe) (w 0x1c341e3851e8003 0x2405d82ab097a 0x8c4218800d096e 0x1b040d0864a807f)) (q (w 0x1c044e0899f12ca 0xbec26084b7007e 0xfe00480b1001a 0x77a038c4c10c1d) (w 0x3400480bb007e 0x34e26086c0807f 0x12dc25e88570e19 0x35e118803f001a))) (q (q (w 0xd02087c2e50ef1 0xaac25e85b903b2 0xfc25980d7001a 0x14f40ea403f92f6) (w 0x120c1e3815b01af 0x35e06b81b6827f 0x8dc0a0c60d0c9d 0x184c38f86750862)) (q (w 0x86a0adc21b096e 0x394226853b05ca 0x56e1f3897d02b6 0x10c411b860d0c99) (w 0x4fc25e86710e2e 0xb94293853b089a 0x1b0a0afc15b07ce 0x56c0af84bd027e)))) (q (q (q (w 0x41f4800d0012 0x110423e415b807e 0xfa4241800901ae 0x24fa06bc1690002) (w 0x1bbc1fd83fd08e2 0x192c06b844508ba 0x1c2c3368545046e 0x16e42608341089a)) (q (w 0x34c25e810f096e 0xfc00083e9001a 0x176408740d782b6 0xf1c39d867682b7) (w 0x44422c85d482bf 0x1bbc20b81310296 0x6860bd887b0aaa 0x4b41cf843b013d))) (q (q (w 0x9340d0845d08ce 0x1f8c413846d04b2 0x57c1068385055e 0x19d431a864f02f6) (w 0xf9c2a282fb096e 0xd0403b89270916 0x25f41dc80330162 0xfc3ec82890dd6)) (q (w 0xfa4006800101ae 0xce00683410012 0x12f438b84310ec9 0x130438583d70e16) (w 0xfe006803f0066 0x35c15d86bd035d 0x11143c082a680ef 0x406b828900ee)))))) (q (q (q (q (q (w 0xfa401f85450012 0x8d41c4819a80ef 0x155c157845d045e 0x151439d81ef0ab2) (w 0xbec260866d097a 0x44422c85c882bf 0x1bbc20b81310296 0x66e0bd887b0aaa)) (q (w 0x119c00a800b0b91 0x1f8c235846d0336 0x151443d815f070a 0x5ec17d84bd0982) (w 0x2141c485ec82bf 0x155c157845d045e 0x54a042c5450ab2 0x1cec0908385011e))) (q (q (w 0x32406185c9010a 0x192c0bd815f01ea 0x17fc25e866d0c62 0x2562042c2fb0982) (w 0x1c2047c0af0222 0x128401f8077010a 0xfa43ec86eb0066 0xa2415d8001001a)) (q (w 0x2426a800901ae 0x181c226810e8067 0x12f41ba86d6807f 0x18d203bc7d9027e) (w 0x1b6433a89c90fb2 0xfc25b80770d8a 0x40f8874107ce 0x1f64318403f8012)))) (q (q (q (w 0x113436a866d1392 0xfc069810f0982 0x7c43a080010012 0x49c299864c807f) (w 0x281203bc6710dae 0x12f403b408588ce 0x1d0401f8009027e 0x1b5a03bc00103e2)) (q (w 0x27c438b867104e2 0x403b84bd027e 0x1de0f887410012 0x1e9c13d897f0be1) (w 0x49c32787d90c6a 0x2403b86d90cea 0x40f88741096e 0x1e8c118861c80ef))) (q (q (w 0x1dc3048613089a 0x7c43a084b707ce 0x9c4299870a80ef 0x49c32587d90c62) (w 0x1c426086d50cda 0x12dc0048077065e 0xfc00081f10e82 0xec425e8022807f)) (q (w 0x5741a28735062e 0xa2405d80e9057e 0x1c626086308047 0x11742ac85170fe9) (w 0x1f640388337088a 0x8c403180bb01ca 0x17fc08786ce80c7 0x8c03184c1089a))))) (q (q (q (q (w 0x8c362406381ca 0x3940ad84b700c6 0x156427984048047 0x1cd44008317044e) (w 0xd6422e845f08c2 0xa2405d82bf088a 0x11744d0855880c7 0x1514038c0bb088a)) (q (w 0x1b8c031801680ef 0x8c17b86bb00ee 0xfc072815b0d7a 0x259a000c0090002) (w 0x424081849d00de 0x190c0c180670162 0x12ec34a84e911de 0xaac34986030892))) (q (q (w 0x5e0d481b28013 0x24011c1d10581 0x11e2004c0010512 0x8c4004403f8882) (w 0xf1c218851e8013 0x34e2578695015f 0xaa206bc2ab0d2e 0xd641ae82a7019a)) (q (w 0xa2422282bf08c6 0x18d42578632819b 0x184c292853a821f 0x5c0cc4111889a) (w 0xd7c0e787630762 0xafc160834506b2 0x33405e80b50222 0xaac00083e701ae)))) (q (q (q (w 0x1a4a00bc0090512 0x12d431a40d7896a 0x184a090c6310223 0x482093c60f096a) (w 0xd141af87630692 0xa2422282bf08c6 0x56e1a282be827f 0x48419b81890762)) (q (w 0x5c093813f017a 0x1a42004c2890012 0x11042ae801789b6 0xbe4093413f88ba) (w 0x2bc308415f8012 0xbe430982ab095e 0x1d043c3815f0012 0x16c424b40098012))) (q (q (w 0x23dc15f858506b2 0x2d405f80bd0512 0x434683c70356 0x57e36c84b50daa) (w 0x3340af84af0dad 0x8c346415f8db2 0x24155815f0512 0x12d422640098002)) (q (w 0xb844af861302bf 0x14fc2e3419b8a4e 0x120c25185a70a2a 0x13a405a80bf0556) (w 0x6a6288884a8343 0x11341f3875f0342 0x66c29382e112be 0xcdc3cd41a18c0e))))))) (q (q (q (q (q (q (w 0x1f6422e85fb12ee 0xf9c3af81ab088a 0x149c170895f089a 0x180c30381a10336) (w 0x68625a86c08337 0x59c23e41af8d8a 0x1e3441f845d0bda 0x64c224866d0c96)) (q (w 0x92c0d7852706de 0xcdc3d381890762 0x8020d9c2f90242 0x2bc0d941b58862) (w 0x6d437441b7817a 0x1e320eac3370162 0x12bc33a81d9836a 0x6241d8824b03aa))) (q (q (w 0x6dc08783370f4e 0x66c05e81b305f2 0x6ce15580090002 0xec4125896f0f19) (w 0xcdc0dbc7a70312 0x112410e81d58cda 0xbe40d785270326 0x136c28641af90ae)) (q (w 0x111422e861683bf 0xbe408783370312 0x66c0d981af103a 0x520d7c0010012) (w 0x119c27e8285084a 0x1cc2e9809508ca 0x92c02f83f307ea 0x21bc084849d0dd2)))) (q (q (q (w 0x62422483b11322 0x18a436486c10f4e 0x1124263405f85f2 0x149c0d9c193012b) (w 0x142a02fc05f03df 0x62412e883f053a 0x18c427483370f4e 0x17c25d86c10cda)) (q (w 0x8c425082f90abe 0x6bc00080090336 0x6da02fc0bd0162 0xbe433186290d92) (w 0x18c20f7c4a103de 0xbe40f784bb03aa 0x1b0425d86c283ab 0x43ec81d483df))) (q (q (w 0x4004819b0462 0x1b5a02fc05f035e 0x1b64257819b815e 0x14ec22486d50462) (w 0x182435d82e70a4e 0x26155800900be 0x17e24181ab0925 0xcdc3b084db024e)) (q (w 0x49e14f89eb0ebe 0x15142b783450e79 0x15c4242836a835f 0x6bc21084f7098e) (w 0x11342ff82e10c0e 0x1d2c4ca812707ce 0x180414f89eb066e 0x49e29185450c06))))) (q (q (q (q (w 0x1f6422e89850bf5 0x430e8127088a 0x8bc3b041278012 0xec4336870b06d6) (w 0xcdc3d381890892 0xbe44be81210326 0x6bc25081b2835f 0x6ce0c489a8835f)) (q (w 0x1c2c3188485066e 0x64c0d784490cda 0x119c21f41af85f2 0x1d342ac822f0976) (w 0x18fc22483370f4e 0x6bc28b85230e16 0x15c3fe41af85f2 0xec412581d883ab))) (q (q (w 0x18fc19b87a70312 0xbe405e81af0d0e 0xf1c00b876083b3 0xdac27c856e802f) (w 0xcdc31a86230f9e 0xaba0fbc545066a 0x1894105c7a7045e 0x43a10dc76105f2)) (q (w 0xbe410d80170416 0x19d40d940178ec2 0x138c24584af021e 0xbe40fb8761002e) (w 0x4c0cf8958802f 0x62423283b106d6 0x1efa009c74b0a8a 0x188c234836b08ae)))) (q (q (q (w 0x131c24284990026 0xbe43b084730e96 0x177c0ea86248027 0x15bc12683b5031a) (w 0xcdc31187cf06d6 0x12841eb8013066a 0xbe40ec8545002e 0x405e81af07ce)) (q (w 0x1a843c386ce821f 0x6ce291852712fa 0x19a2087c001021e 0x115c49f41d989b6) (w 0x1d2c0fbc4690802 0x6ba105c54508e6 0x136c02f421b8fb2 0x215c38b42278f86))) (q (q (w 0x1a1c0db8828846f 0x6dc19b8828836f 0x25bc3a541b785f2 0x5e3ec80168483) (w 0x4e105811d0025 0xed40c681d50bbd 0x1f3c1b5856f049a 0xf5c2a282f90c46)) (q (w 0x4c3ec8337066a 0x18920eac3e70942 0x4c19b81d50fb2 0xf9c0db80170942) (w 0x6cc000810f0436 0x5e0048001024e 0x17c26d81990ec1 0x1aec36b82890356)))))) (q (q (q (q (q (w 0x17fc36c82e70976 0x1a4202fc449096a 0x1efa087c6d70fb6 0x49e2a2856f0842) (w 0xd141bd87c90d75 0x12bc27186d9024e 0x156426d8085021e 0x148c2a286670ec2)) (q (w 0x1a3405e862b00be 0x1cf435d410f8002 0x15bc36e83450333 0x14220d9c54509f2) (w 0x136c3fe84a903ea 0x139c04285550862 0xf5c2a2856f024e 0xd141bd8198836f))) (q (q (w 0x1cec0d986d9036e 0x17c36a810f067e 0x434680bd0c56 0x1b5a02fc5230cce) (w 0x12d436c84bb044e 0x25bc2ac410f8a8a 0xa9a0d9c5450333 0xe040db41d58512)) (q (w 0x18aa0dbc6670e76 0x75435d81b70fb2 0x12bc36c81b3062e 0x17c08786d510be) (w 0x182434686e30a46 0x260008009002e 0x14742ab84bb118d 0xcc420a82b9131a)))) (q (q (q (w 0x5e302860f05da 0x14742ab849b118d 0xcc420a82b9131a 0x17e17c81930ed6) (w 0xedc1d781830715 0x10fc1068211045e 0x155c35584130976 0x43e17c898d0ab2)) (q (w 0x1a2435c88cf0d59 0x1a8c35786ab0976 0x149c08781b78662 0x17c28b851b0a4a) (w 0x2400080b1002e 0x43e4b788ca802f 0xcc4176860f0976 0x23bc32541f58c0a))) (q (q (w 0x1c041b981ef09d2 0x122c257833b0f26 0xcc444883b1076e 0x1dac07c866d0e16) (w 0xbe40c9805f0892 0x17c28b819880bf 0x17c2928527036e 0x24000801703ea)) (q (w 0x17e226895e802f 0x181417683310ece 0x189c0c486e8836f 0x1ab43f3845d08c6) (w 0xae449c898a83eb 0x7d617c81f5082a 0x1dd210dc3c710d5 0x89e15c898b0936))))) (q (q (q (q (w 0x89c123c2310d5d 0x7d617c81f5095e 0x1ae410d82270e2d 0x1ab20fac2f903ea) (w 0x12bc12342598fce 0x189c35c846304b2 0x7d4138c3370662 0x17a0dbc3e7036e)) (q (w 0x211a02fc2ed07ce 0xcc402f88c9089a 0x17e1f3860505da 0x197c12c845d0f19) (w 0xedc1d8824b116a 0x152414a884483eb 0x9ce49a833b043e 0x9cc13dc2470d71))) (q (q (w 0xedc12581f5095e 0x64c07c82710762 0x232412c41f585f2 0x18d44c0864e84b3) (w 0x74444642718462 0x9c4350897d0d9e 0x3e408583b1068a 0x9ec49a80cb108e)) (q (w 0xf9c2ac845d04b2 0x149c292851705f2 0xcc413d425983ea 0x17c0fa852504b2) (w 0x240008017036e 0x8d407c803c802f 0x227c15788b508ae 0x1d8423984af08d2)))) (q (q (q (w 0x4743aa83310416 0x157c0d7876b0cda 0xbe429181930892 0x1ab408f8626807b) (w 0xd1422b82b90806 0xebc234815d01f2 0x8bc11a87a7076e 0x4c25084af055e)) (q (w 0x157c3b084730e96 0xbe429181930892 0x9343e94013807a 0x1f3c1b584630ade) (w 0xcdc198865f0c4e 0xbe401e8013066a 0x157c2a285230852 0x5e0048001002e))) (q (q (w 0x149c274889b0d75 0x14ec36c86d70dc6 0x112425a84bb0bfe 0x18aa01ec0010d1a) (w 0x1f6c3f3803708c6 0x8c436c84af0dae 0x110a02fc2f30daa 0x1f6c01b862b08c6)) (q (w 0x7da01bc2f30dae 0x11cc2ac82270196 0x3e6257854505e6 0x15142b784e70e4d) (w 0xd14434411f87ae 0x1aec0e8811f823e 0x1b641eb80f910ce 0x17c3718037095e)))))))) (q (q (q (q (q (q (q (w 0x1b5417986670d1a 0x1b8c11886d8806f 0x1b5401b85230a4a 0x182435282f3007a) (w 0x260008009002e 0x282c2e540178a6e 0x28244d2886f0cf6 0x233c35d87d90c56)) (q (w 0x12d436c84bb0dae 0x15fc34686090892 0x5c00487530002 0x1b54155819a802f) (w 0x1b5411886d9095e 0x15fc35280170ea6 0x20bc46040178012 0x118c1ff862b0196))) (q (q (w 0x10c436b87e708ba 0x15fc25a84af0daa 0x93c0f6403785e6 0x25544d2867b059e) (w 0x1aec23189990526 0x12ec36b88cf09ae 0x1b6411886d50892 0x5c14f82f3006e)) (q (w 0x42bf868d0c12 0x23e200bc0090ea6 0x1d4083810300ca 0x604503403792aa) (w 0x1e1c352803702ba 0x13a447786d50c92 0x14c436c86bb0462 0x5c29285270a5e)))) (q (q (q (w 0x15fc3a986090d1a 0x1fba004c0010012 0x594074401782e6 0xf62028558806f) (w 0x2ec02fc44508ba 0x1524473878c80eb 0xecc44c827504f2 0x62c00b85e68337)) (q (w 0x6be0ae89830c4e 0x111c0f9848d0d29 0x14f428a80eb1002 0x2ec14480710582) (w 0x7d602c88c2836f 0x6dc360868b0fe6 0x1aac3f881f483ef 0xb8425781f70d12))) (q (q (w 0x12d4226895f05da 0x15fc00480e50002 0xcdc44c83b283eb 0xd1431a85f10cea) (w 0x5740b980630a92 0x1af403885a1103a 0x18e05d82bb01d2 0x1f92038c1730329)) (q (w 0x13a403a419582e6 0x18c36287d90d92 0x242bf81f500c7 0x18d419185f080eb) (w 0x18ca0fbc6750c9e 0x19c42f7864d0646 0x6ac0d48810849f 0x1f640ca81f7049e))))) (q (q (q (q (w 0x1a6a0fbc0bb006e 0x1894321833702fe 0x1f6405d803703ee 0xb8429d844d0976) (w 0x24072800100ea 0x129203ac1f50afe 0x1e0c0e882c10a26 0x25a20fbc6af0d46)) (q (w 0x12ec45a88cb02ba 0xbb4198853b089a 0x93e2bf80e503ee 0x201c1d88a1d0bc9) (w 0x23bc2d08643068a 0x1a2c176833109d2 0x93c34486970cb6 0x171c47d424f8afe))) (q (q (w 0xb3a12cc0b30612 0x83406881ed014e 0x202446581290cca 0xa4c48988911262) (w 0xb842bf8331126a 0x189c19b805e814f 0x10c12c844508c6 0x1e0c356848307c2)) (q (w 0x29c35786890d4e 0xb8429d844d0976 0x40fa8075049e 0x1d62bf800901ca) (w 0xb0440081f301d5 0x14ea053c0bb0512 0x18c004412982be 0x1d429385250afe)))) (q (q (q (w 0x1dfc330898c80c7 0x145c2bf81f70662 0x1d429385250a36 0x42c321415f80c6) (w 0x2c4074803702ba 0xbb4198898d1192 0x18c0af86890cb6 0x145c2bf80090002)) (q (w 0xafa031c0750a36 0x1b243a5407586be 0x1b3c3ec844508ba 0xb2c2c688b88217) (w 0x7ce40e863e82bf 0x195c16588b90fd6 0x14742a2803711c6 0x94c16441f58176))) (q (q (w 0x1f3c326839d0286 0xdc38b88e30e22 0x1ea438b85c50dba 0x7d40cc8317066a) (w 0xb8429d844d096a 0x15fc07281b70216 0x400480bb00c6 0x72c0d283628217)) (q (w 0xb0415f87351002 0x50e05d8289006e 0x156423984571279 0x207436441b78a8a) (w 0xdac3df8127036e 0x15fc3678663090a 0x11320dbc1430176 0xb8429d81f58976)))))) (q (q (q (q (q (w 0x15fc072810b036e 0x3a2085c00900c6 0xb841ce81b782ba 0x1a8432d80770d16) (w 0x2400080bb0216 0x263203bc0630afe 0x14742a286b90662 0x19141bb819a8217)) (q (w 0x109c43b41f78cbe 0x11ec1d0836b0096 0x4ec0b28a0301da 0x119400b85e703ee) (w 0x1ae432f87e9035e 0x156422e855705da 0x1dc058810b0afe 0xeda09dc00900c6))) (q (q (w 0x8d411782b9035e 0x155c209813b087e 0x42c2bf80090ab2 0x4ee03180770162) (w 0x6be19b83310fd1 0x7ca09dc0090276 0x195c176889102fe 0x7de2bf86b90d0e)) (q (w 0x8bc25a866b0415 0xa2105c44d046a 0x7dc12083370662 0x18c000813b006e) (w 0x22fa014c00900ee 0x1fa41b58465024e 0xae209dc6b90cbe 0x138c09d82ed0936)))) (q (q (q (w 0x15fc2ac85570826 0x42e0d780b10216 0x15fc17681f5108d 0x6be22b88be8277) (w 0x12141b587bf024e 0x1ae432f84730e96 0x3a20fac57f0276 0xcdc198862702da)) (q (w 0x394014810b03ea 0xa603b80630012 0x10fa085c235055d 0x1d8429d813b0416) (w 0x4ee176833108e6 0xa434486a112ea 0x24072800100ee 0x17e2014c0630afe))) (q (q (w 0xdc32b880700e2 0xbb4198898d0162 0x1a1c36781430d72 0x146c29185270d42) (w 0x15fc00480010052 0x29c346402980c6 0x18e00080090052 0x111422e81d90ab9)) (q (w 0x1b620a1c0bb00ef 0xc5c15641d9896a 0x7de1eb88a683eb 0x13422388950cd1) (w 0x82e05d80eb00a2 0x24000868d0da2 0x166c08642418052 0x16ec1538303021b))))) (q (q (q (q (w 0x9941e6828d014a 0x164028804d088e 0x1114075846108be 0x904127c0bb006e) (w 0x24368868d0fb2 0x1562120c0290002 0x6ac222845d03ea 0x13842aa42718a8a)) (q (w 0x192438c845d141a 0x1b5c2a28037088a 0x9043a986e304e2 0x2ec014868d00c6) (w 0x1b52031c0010012 0x90622e87e7096a 0x152411a88eb0235 0x1e2c48c855d0dd2))) (q (q (w 0x96208dc7cd07fe 0x110c36c83c909d2 0x46c120c45d0482 0x2e405886d10916) (w 0x229a08dc0b70c56 0x1b5c25786d90462 0x1a3400480170236 0xa403186a50002)) (q (w 0x1b5427481d88237 0x3ac1ff805900be 0x212c01a405f903a 0x2408d805e806b) (w 0x18c35280010d1a 0x8d4187405f8052 0x444f82af0d76 0xa403186a50cce)))) (q (q (q (w 0x7dc434411b868a 0x1b6438286bb03a2 0x1a3408d84af09c6 0xffc3b080b10002) (w 0x49c1a280630d4a 0x26ac05b862b010a 0x17c37180090a8a 0x25bc3c540858052)) (q (w 0x151440e862b0237 0x1f040f1885a83b3 0x7620f1c7bf070a 0x1b8c03186a5010a) (w 0x245a02fc02900be 0x19cc46f804d085a 0x21605c80ed08fe 0x1b4436b824111a5))) (q (q (w 0xffc31580b90162 0xb6c50f41d9816e 0x8c36c41f78d76 0x76401a84af0a22) (w 0x2140b985eb02ba 0x1d4c05880b703ee 0x4d20ecc68d0da2 0x151c08a855b0bc6)) (q (w 0x4d621b843911e6 0x13c435d891d11e9 0x142c40984dd09de 0x26c12e82330a1a) (w 0x172c04381350142 0x1b5c46980cf018e 0x4342dd40a18da2 0xf342888541014a))))))) (q (q (q (q (q (q (w 0x284245803504ca 0x1174230845f08ee 0x19243688445088e 0x12c0ca85eb006e) (w 0x20640ae804d00a2 0x1a3407580590daa 0x764074816d07fe 0x17c00487530002)) (q (w 0x2601480630d4a 0x148c37181a90581 0x1a3429286d903a2 0x2429386bb0002) (w 0x8bc1b540018052 0x6243d387610762 0x1f5c31b4009866e 0x1b6c2bf82f90012))) (q (q (w 0x4a014c0010cf2 0xa43588331015a 0x1ca4004863708c6 0x19e417c81931236) (w 0x2600086db0afe 0x207431b83370331 0x1ca42a286150176 0x1b6c2bf80091236)) (q (w 0x4ec22840138002 0x246c39480130d62 0x436d857f0012 0x4e12984fe8013) (w 0x117417688350ecd 0x266c35883310efe 0x145c2bf84cf09a2 0x1b6c00485270d8e)))) (q (q (q (w 0x112434940018002 0xb5c23c40098c06 0x19fc15f83450336 0x1cbc0ad81268053) (w 0x167c5008178806b 0xe155800308fa 0xa02fc0bf0361 0x20cc001c0b5039e)) (q (w 0x117402f80770582 0x1b4c01a82890fb2 0x1f6431d846508ce 0xcdc01ac0010512) (w 0xb7c36587d90c76 0x430c82eb0d6a 0x1ba405882a880c7 0x18ec19b818900c6))) (q (q (w 0xb7c36582890fb2 0xbac35a81ab0916 0x3434e80010c32 0xc22240638002) (w 0x117402f82890582 0x7fa001c2890fb2 0x98426e850d0736 0x2d42c7858b0b5a)) (q (w 0xd740e782a9017e 0xaac2d082c106b2 0x3434e81ab0512 0x286057800100bf) (w 0x1ad415580630eb2 0x186416f86cb05d6 0x12c438340638002 0x1c6c03180a58e26))))) (q (q (q (q (w 0x115c36940ad8002 0x1f3c3b0874b0826 0x1efc4e8812709f2 0x43633f848506d6) (w 0x9844cd856112b9 0x4142c583590776 0x2fc144813d0b42 0x3360668431016a)) (q (w 0xaac086872f015a 0x1ad4006869d0e36 0x186416f86cb05d6 0x2b600080630e26) (w 0x33400080a50e35 0xaac0568759019b 0xbac35a800d0d3a 0x430c82df0d96))) (q (q (w 0xaac050406380c6 0x1cbc06680010e5e 0x1ad436580630a52 0x186415582eb05be) (w 0x4006869d0e36 0x8bc001855c80c7 0x19fc03a865306e6 0x18640c483b10f4e)) (q (w 0xa243ec863b066e 0xd447840038002 0x1cbc294836b045e 0x6243d383b10006) (w 0x18643ec863b066e 0xe000871b0cfe 0x17d201ac1830d35 0x62441f80a192fe)))) (q (q (q (w 0xdfc01a86530cfe 0x2b619b837e806b 0x186400186cb006a 0x18c000800d0d3a) (w 0x11744b085f48007 0x2244465815d031a 0x3400186b50662 0x18c000867f0c32)) (q (w 0x12c0ff40038916 0x336294810c806b 0x4360c480cb1115 0xcec1b989810ca5) (w 0xcc433f83b1076e 0x26040c18652826b 0x19fc086863b026a 0x1c6c00180a48277))) (q (q (w 0x8043c640038002 0xcdc3d383b10496 0x165c3ec84310c76 0x10cc23d413d8cfe) (w 0x4d40ae818d0bea 0x19fc086863b08c6 0x1864001813d0d6a 0x1d62001c00100c6)) (q (w 0x17e000800300be 0x17c09ac4b10e25 0x17e00087070e36 0xa6c37a806f139d) (w 0x14b416482cd03d2 0x5e62788776827b 0x1e742b383c9085a 0x6c6221847906b6)))))) (q (q (q (q (q (w 0x159427884ef052d 0xdfa0ecc35b0ace 0x7de1b780d9027a 0x9e403d81c50059) (w 0x110c0b383c50bea 0x1f6431d829f08fa 0x4e403d80a0805b 0x1bc064802d08ba)) (q (w 0x18ec1d6813d0dce 0xb60fb86530fb2 0x8840d8845f03b1 0x194c016834504ee) (w 0x1c1c38d867f03ee 0x3434e81ab0916 0x1b2c2cb80ad026a 0x1c6c30c82ab00be))) (q (q (w 0x1c1c001875900c6 0x11bc31d402d8002 0x236202fc45d08c6 0x19407f406f9402) (w 0x1dec0de86f5001e 0x8cc43c40658196 0x17d415c847900e6 0x11f4222816f0162)) (q (w 0x19fc29c80650c76 0x25a032c48b00be 0x260443f863b0466 0x244a050c6530716) (w 0xeb403280a1106a 0x122c02f83311062 0x17d40c68073001a 0x20c402f806f1402)))) (q (q (q (w 0xcc4383800d0916 0x1c1c01686b5026a 0x15ec031871b0c32 0x1b2a016c0010006) (w 0x147429e86211336 0x17042ad88ab05ea 0x257428684ef09b6 0xaac218871b0cfe)) (q (w 0x118422e87d90c76 0x196000865308be 0x127c02b83c51185 0x844271822b11b2) (w 0x17d413a88aa80af 0x19fc28689bb09b6 0x15c032825d0862 0xcdc006869d04ba))) (q (q (w 0x1c4c24387d90c76 0x117438d82ab015e 0xc3ac802d0b4a 0x1b2a02bc00100c6) (w 0x241c09c40658b42 0x151c4dd85f500fa 0xd9c27186530ab6 0xd14032827706de)) (q (w 0x169422e8057075a 0x18ec19b80af0e26 0x186415585970fb2 0xb43ac80630cfe) (w 0x1f9a001c0010006 0x1bd202bc48b00be 0x25c3bd849d0382 0x1694231863b0196))))) (q (q (q (q (w 0x118c4c0405f8662 0x6240c1863b0ca6 0x1ad402b871300be 0xb41f3844b0006) (w 0x4006861900c6 0xb606185d08007 0xe00087210005 0x1c8400680230d39)) (q (w 0xbac35a80578512 0x17e30c82df0d96 0x17d2031c7870d95 0xedc41f825d138e) (w 0x17c274867f0b2e 0x1be02b86cb0c32 0x49c4ad824d09fd 0x1cbc1b8852b075e))) (q (q (w 0x128402b86cb00de 0x118c09d406f80be 0x186433f810d0c76 0xc03786b500be) (w 0x3642d9406f8002 0x28636586190ca6 0x111422181050819 0xeb4150845d04ba)) (q (w 0x74c1a2850f0272 0xc242b180c900f6 0x16cc373827d0ee2 0x1c84006869d09d2) (w 0x2be3ec863b0b2e 0x28e1d280a304ed 0x2844bf80af0be9 0x186415580570d96)))) (q (q (q (w 0x74413e405780be 0x1c84006869d00bf 0x134c05882248143 0x1ad405086cb1226) (w 0x1bc3ac861900ae 0x1ad2001c0030002 0xc02bc331015a 0x3434e40038002)) (q (w 0x5fc01b865280df 0x44c2a488248143 0xdc0ca865311b2 0x286050837e815b) (w 0xdfa057c1430005 0x2ec050410d815a 0x1c1c05781348143 0x17d2057c0010e36))) (q (q (w 0x1b2c41f807180e2 0x2841d883450e7a 0x3209dc0bb0cfe 0x2bc34e80010e42) (w 0x5cc04240af8002 0x1bcc390819b0bea 0x57404241438cfe 0x16820b3c6f30e42)) (q (w 0x59c0a1816f868a 0x1c20a1c2d50d96 0x5bc245867f0336 0x1b2c2458143036e) (w 0x405786b505aa 0x405240718006 0x1c6000871b00e2 0x5fc14380750ca5))))))))) (q (q (q (q (q (q (q (q (w 0x244c44582b30d96 0x1d633f80b11452 0x1c403a84b1021d 0x1c6c383800301ca) (w 0x7c400080af0d6a 0x49c1d1802880e3 0xadc3e682870da6 0x117429480b11452)) (q (w 0x10fc11a89150d96 0x1d8406687550826 0x8d422280b10572 0x1d8422e8413087e) (w 0x1c439780cd0eaa 0x1ad438d800301ca 0xba014c001015e 0xba400086f30e42))) (q (q (w 0x196413b89a2805f 0x1c6174829303ca 0x1b2c25f802f0e25 0x1a74000867f00e2) (w 0x1c1c05786b50052 0x402b80010e36 0x1c8410587128053 0x1c1c25880010de6)) (q (w 0x43ac86b50e36 0x16d44a2809e805f 0x11e43698427011a 0x234c22e846508ce) (w 0x2c451484b100e3 0x5c2fa81f101ca 0x1f421f855a813f 0x21c36980990a8e)))) (q (q (q (w 0x1bd422e84370872 0x33c06384450b6a 0x12c31d84b100e2 0x27c07480eb02da) (w 0x20cc32980170bea 0xeac01782d50d96 0x1c6c38380030752 0x7c401487590002)) (q (w 0xdbc05683ac805f 0x1c405386ca80e3 0x28401b863b0ca6 0xc35a80bb0fb2) (w 0x20f42fa40718002 0x214329834502e6 0x1b2c14a88330b42 0x1c8405889130566))) (q (q (w 0x19204cc67f0de6 0x236441e88fd068a 0x1962fa81850cfe 0xacc089811701a1) (w 0xda414a8315116e 0x65432980650a92 0x264032c0e5006e 0xc01780710133)) (q (w 0xa601487590002 0xbe00084b90d39 0x1c6c01780570051 0xeca014c0010e0e) (w 0xdc329836f021a 0x7c417f86b50176 0x1ad409d80a101ca 0x192017c0010006))))) (q (q (q (q (w 0x400180e500ea 0x402f86cb05aa 0x12c1fb4037805e 0x68c1e9843703f6) (w 0xadc25385f5078a 0xa1c28980170886 0x1b4c22781d10582 0x28a448987cd0d96)) (q (w 0x104c22e80e50162 0x117422287550ec2 0xbc01b872f0eaa 0x1c8403780030002) (w 0x82c127402f8002 0x1d6437987210fb2 0xa401780030d6a 0x1c8403780010e0e))) (q (q (w 0xb5404c40378002 0xdc037805f0d96 0xbc3ac87210006 0x15c00087070052) (w 0x442e440298002 0x6b2005c0150016 0x10c402c80eb007e 0xc000872100de)) (q (w 0x600086df0052 0x4e408a80810da5 0x1b12001c92b0266 0x11942ad401192f6) (w 0xdf44e940158a8e 0x156422e87e68053 0x1e1c38f402f8a8a 0x136435f40378d9e)))) (q (q (q (w 0x15e25a870a807f 0x4da02fc4b50dfd 0x5dc2a581ff0062 0x9ac0d582ab08fa) (w 0x2fc05a805f00cb 0x1be22280010176 0x1eaa038c2e70a75 0x195c01b807581b2)) (q (w 0x11f40bb81690bf2 0x1c62938070806f 0x1c2c30e8449006d 0x25da040c0bb0162) (w 0x2fc032409989b6 0x404fc0bb016a 0x23c11d812e8143 0x151429182af1206))) (q (q (w 0x29c4bd8716814f 0xa24375864d02f6 0x27b422480710d86 0x122400080a10dfe) (w 0xa243d940a18162 0x112403886c5015b 0xc5c05d87010c26 0xdec3e489da815f)) (q (w 0x26cc3008127068a 0x25403840cd8176 0x49c1a28390812b 0x148c18b8095127a) (w 0x9ac06680ad012b 0x405780810a46 0x1114050833f062e 0x1174232846700de)))))) (q (q (q (q (q (w 0x1bac1c2864c815b 0x148c04a81270512 0x27b438b873b04d6 0x28405686711166) (w 0x1194233806f088a 0x26a04ac00108ba 0x24c03980ad886e 0xe4c4e0864d0bde)) (q (w 0x19c445989ed0e76 0x4b404a809f0dfe 0x111405083170256 0x1174232846700de) (w 0x13e439d406f8002 0x1b0c33887171146 0xa9c15682890356 0x204ac317067e))) (q (q (w 0x7d403b40a18966 0x33602f80778356 0x136c2a289770e3d 0x3460d5855d0ab2) (w 0x344086c3170f51 0x44e2738506821f 0x24fc2388385104e 0x1cec26d83fb07fa)) (q (w 0x148c2ac85550dde 0x19c438b826b0a8a 0x141a087c001021e 0x9ac2aa811789b6) (w 0x13a4202800109d2 0x33408780770e1a 0x51409840cd80de 0x209c3de8471029a)))) (q (q (q (w 0x2fc09f8064821f 0x4ae00080bb016a 0x1aa2096c4ef0a15 0xc5c032813b8882) (w 0x2ec000805f0256 0x155202fc0b5017e 0x2bc04085450132 0xc5c09d80010356)) (q (w 0x1bc066805f01a2 0x52c04781528103 0x43c326856b0846 0x105c14486eb127e) (w 0x1bbc36183fb07fa 0x151429180710aaa 0x1bfc4f687170892 0x17c24480b10102))) (q (q (w 0x17e000806f019a 0x4ac037c3170d51 0x206000809f0882 0x1c404cc97b0d85) (w 0x20437f89ed0892 0x17e00080cd00be 0x20602f807713e1 0x1c431a87870c51)) (q (w 0x27ac3188449096a 0x17e02f8081017a 0x54a040c4ff104d 0x209c098842301e6) (w 0x105c1fe8385011e 0x15642aa86ef0e76 0x1bac321879112de 0x1c429d868b0512))))) (q (q (q (q (w 0x148c05086030012 0x196c00086a10a8a 0x1a4c25a8489023a 0x1c4033868a813f) (w 0x27c26a86030012 0x1a6434984b50d2e 0x19e00086950d1e 0x19e033881d0c49)) (q (w 0x16fc39d8385024d 0x196c2328467014e 0x23c098409f8a46 0x1554377841707fa) (w 0x27e2a28523013e 0x1e4404f82150d41 0x189400086eb0c86 0x1a5c244868b0512))) (q (q (w 0x180c0048071096a 0x19c05880bb017a 0x40a02fc05f0d26 0x36443789a5005a) (w 0xb60bd844905ce 0x26942e887a51415 0x17e2033c6cf10de 0x195c03381870446)) (q (w 0x265c36782e7005a 0x1c2c050861d0892 0xb62bc80011016 0x258a033c3790bb5) (w 0x32406185c90a6a 0x364033807d0272 0x192c2f682e702f6 0x12d4336860f0d82)))) (q (q (q (w 0x11743d483171382 0x9ac22287bb12f6 0xaa2033c0010142 0x175204fc1ab0352) (w 0x40c43889a50186 0x36438082e70892 0x184c32786c502f6 0x25ec3dd8067013e)) (q (w 0x19e00080a104d6 0x29e17380d9020d 0x17bc4fa80730132 0x11243dd89c10c9a) (w 0x9ac03386ff0c22 0x19e08e80010142 0x2be154828d047d 0x442016c0670059))) (q (q (w 0x1f643188633013e 0x17c2bc802d1052 0x19e0e5854a805b 0x23dc2c789e10549) (w 0x2fc03382890356 0x405d82ab016a 0x1254220803680cf 0x112425a871f0906)) (q (w 0x202c385861d0356 0x2ec05885790002 0x158c2788206806f 0x125418d83190a1e) (w 0x1104230845f0d52 0x2ec15581ab1236 0x2ec05a80bf00ca 0x17ba04fc00100cb))))))) (q (q (q (q (q (q (w 0x1eec4e0864d00ea 0x27b404c844904d6 0x2c401b809f0dfe 0xb602f8001005a) (w 0x1e7a01bc4d50001 0x180c00482e71382 0x1f643128693006e 0x25ec34540378002)) (q (w 0xde3508001006e 0xda04fc18712a5 0xb602f8579005a 0x2aa01bc3170731) (w 0x4c413405f8a92 0xe0c3ad84af08da 0x148c17380d910fa 0x2ae08988a28027))) (q (q (w 0x136c05581d50d81 0x15543188317067e 0x111422e84630ab2 0x12ec336870b0a8a) (w 0x2ae016800104d6 0x15e4066c4bb0e15 0x2ae01680ab01a3 0x5a401b854500d9)) (q (w 0x18c436080130c96 0x148c25d866d0c1e 0x119c2aa406d8002 0x11b400540f389c2) (w 0x56c3f1400b88d6 0x18c432580f30016 0x1b414486eb0976 0x151405e80bb0002)))) (q (q (q (w 0xb400080cd04d6 0x2e01680d10156 0x2c036c4bb0d25 0x12bc309400b805a) (w 0x25ec00040ab89d2 0x117c21684de819b 0x1114476850708c2 0x12bc38084e909b2)) (q (w 0xf0c25d869304d6 0x9f2068c48b0002 0x344016410783a6 0x8642b340d18016) (w 0xaac05a80bf0b1e 0x13a4083810f8176 0xe441b282a48223 0x43c2db8209034a))) (q (q (w 0xaac05a80bf0b1e 0xe42089c3930176 0x444380412b86a2 0xc6c088c703095e) (w 0x3fc0d280348277 0x2c4173811101b2 0xe4c325817b04d6 0x18c405d860f0276)) (q (w 0x4ac3604035817a 0x12ec135813b006a 0xb4068806d0002 0xd5415e400b8016) (w 0xb600083190786 0x163c4f084f1021d 0x2ec15580b5017e 0x13a40a340358636))))) (q (q (q (q (w 0x3463b5807080db 0x34606880a10c09 0x43e2a283170331 0xd1441384e71135) (w 0x12d4357810f0722 0x1ab4000852304d6 0x1ae435580d10d46 0x11cc0d7855881a3)) (q (w 0xd1418b87e3024e 0x148c2a289df0732 0x12ec068410f82ea 0x34600586890d56) (w 0x2088c26b0721 0x53c3d5410f821e 0x139c32288270f7a 0xe2425280830bce))) (q (q (w 0x148c2a2855908ba 0x1292095c4b50d5e 0x4441a2882709ce 0x120c0e8812b062e) (w 0x12d403886af0d46 0x1aac08786050ed6 0x4058852304d6 0x43c25d86ac821f)) (q (w 0x2c35c86890d56 0x85435140d181a2 0x12d403886af021f 0x1aac05086050ed6) (w 0x5d404241118002 0x1a8a09dc0010257 0x18143b5807112f6 0x1a9c35881110276)))) (q (q (q (w 0x2c34480d10002 0xc7c114850681a3 0x1e0c22284630223 0xe641a58355096a) (w 0x9ac3588175072e 0x4fe2bc86b90002 0x1cc0c080a7021d 0x1eec32289c10bce)) (q (w 0x18143b584b50d5e 0x413586ab027e 0x179a053c5790d72 0x1eec4e0864500ea) (w 0x18143b5897b0d46 0x1aac05380b10276 0x413586a70d62 0x1a2406885790d72))) (q (q (w 0x164077400b8016 0x77c2aa407582ea 0x18742a285a508ba 0x25448140a78862) (w 0x1c5c319850d09b6 0x10c43ec826b10ae 0x131a04ac4af0002 0x136426f40d187ce)) (q (w 0x13ac230845f021f 0x1d415588570b4a 0x5a4327413f8002 0x1cec1a28385072a) (w 0x19d44818827062e 0x4fc4be871f0c6a 0x143428584db09ce 0x10c413587d9012a)))))) (q (q (q (q (q (w 0x84c0ee40958002 0x152c0ff8243009e 0x1c5c39481ab00ce 0x2ec15580b5017e) (w 0x50e000826b0862 0xbe1e3806f005d 0x1ba4037c1970e75 0x57422e864d028b)) (q (w 0x19c423f84790c1a 0x2c40a1802f0c66 0x12840008431017a 0x51e068802f895e) (w 0x16941eb844107d5 0x4c0a0414d8862 0x5060ef89028027 0x1f8c093846b12ad))) (q (q (w 0x193c0a0873b070a 0x3cc00986c508b6 0x1c7c31a86750a8a 0x51c053814d12fa) (w 0x2f4218826b005e 0x4e00080950176 0x1174321806f0ab1 0x151432d84790c1a)) (q (w 0x1be2578694805f 0x10c43ec802f0c49 0xa2c3bb402f8002 0xa9c11e826709d6) (w 0xc5c39d850d0a0a 0x117c2aa855909b6 0x16940a6845d08c2 0x196c34c802f0d2e)))) (q (q (q (w 0x1f6431285450d1e 0x4c35080010862 0x156402f855c8027 0x49c040402f8e76) (w 0x12bc03a861080bf 0x25626d88cc8103 0x117421880a78aaa 0x18e20a0c001088a)) (q (w 0x26428e82e701b2 0x9ac3dd864d0282 0x20425788570002 0x184a040c00110ae) (w 0x4204cc23100ea 0x193c053851d12e2 0x117433a802f0f76 0x1114218826b0462))) (q (q (w 0x442b82570132 0x4411886348023 0x4600987d90102 0x412040c1e705a5) (w 0x117c1ea83f90e46 0x2662d2844108c2 0x2620a0c2310c25 0x235404cc0bb0556)) (q (w 0x46008800104d6 0x34e347869901a5 0x8c434b41478022 0x4c0088147029f) (w 0x4e069814e8023 0x1432069c4af0e3d 0x4135895d027e 0x12bc38f813f8862))))) (q (q (q (q (w 0x51e2bc88570e2e 0x50e25084af0285 0x51c0a1814d0e3d 0x9ac4ae41438af2) (w 0x16ac10c8390828f 0x13bc2d589e109b2 0x117c0a384cd09e2 0x9ac1e1844508c2)) (q (w 0x2620a9c1430002 0x10ac09640999236 0x50c04c8152825b 0x4c35041438022) (w 0x460a180110af2 0x1d0a009c4af029d 0x10c42d2845d012a 0x54e257886c8287))) (q (q (w 0x4434481430001 0x12bc35641438016 0x54e0a9824682cf 0x1ebc06c83ed01fd) (w 0x5ec4bd86050d46 0xf1c3f384630c4e 0x1eec32286050162 0x54c09d816704d6)) (q (w 0x91c00086a70d62 0x2c00886890286 0x2a427b882c8023 0x151423284670da6) (w 0x21c048843c8287 0x7a41fb80490822 0x24cc07d80fd07be 0x5ec22383c50c82)))) (q (q (q (w 0x36409e855b01b2 0x1fc50c404982f6 0x21e2fa80730872 0x15141c181430091) (w 0x1243b786ca8093 0x6ac2598619021a 0x1f6431d87070e26 0x4400086b50d3a)) (q (w 0x12600887070962 0x2461a9880504bd 0x7fc0188397069e 0x6ac3d4831b0a96) (w 0x194c09a816904d6 0x1c1c39084a10092 0x4400086b50d3a 0x3ee27582028093))) (q (q (w 0xc6c3e881d3015d 0x12541e5826b0f52 0x20b2057c1ab0906 0x12cc05740fd93d2) (w 0x1ad434e871b0e42 0x156c07d8116815f 0xe6418b831b0632 0x111407dc45d08c2)) (q (w 0x44b586f30e42 0xe0c06c80fc821b 0x1a74135810c81fb 0x1514024871b0d6a) (w 0x1062086c0010022 0xf3c233843900fe 0x3f4031411789c2 0x18642fa81170152)))))))) (q (q (q (q (w 0x4340ae817502ee 0x1a743ec863b0e0e 0x2bc389871b0d6a 0x4400085450092) (w 0x11144b580fa80c7 0x1c6c031865302d2 0x1ad437987210092 0x4434e800104d6)) (q (w 0x126008872f0a8a 0x50c031c5451251 0xde0bd8037015f 0x7fc18d80310121) (w 0x9ac1cc83970a96 0x1c8401b86530356 0x2ec30c80b104d6 0x128400080bd0c76))) (q (q (w 0x26a018c6cb0916 0x22c09180a90872 0x51439d85690b32 0x1cc06c8143015e) (w 0x5dc0b485f50ca6 0x19c365803102ba 0x151433f87210916 0x2ec30c80b10e5e)) (q (w 0x4d400080bd0c76 0xc600886b50d3a 0x21a01bc92b00c5 0xc5c39d839902ee) (w 0x3f423680a9006e 0x1514135867f02f6 0x18ec05d86190162 0x152a01bc48b017a)))) (q (q (q (w 0xe6418d8319039a 0x1b2c01b865302d2 0x9ac379872100ce 0x405a80bf0e5e) (w 0x5dc1cc40378e36 0x45c2ad85f5062e 0x11b4054892b09c2 0xa8c0fc40638a8a)) (q (w 0x16c0fe408783a2 0x1654043839902ee 0xa240e8801d0b0a 0x5ec03180fc80b7) (w 0xa8c13140878a8a 0x194c0b483990123 0x1c4c02d86cb010e 0x1c84018871b006e))) (q (q (w 0x1a74000826b0de6 0x2d405f872f0e0e 0x2f431d80bb0c32 0xc600886b50092) (w 0x160c38380770269 0xde000838d0abe 0x1dc41aa802d007d 0x1c8401b871b020e)) (w 0x1ad434e80010de6 0x1bc0110062 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072640),(1,5132063710249974631010828966666388),(4,9187455922190305001496),(5,1139547607003365448),(6,16644382826),(7,1116980129031184516),(8,139104932495528),(9,9187509965389524705320),(10,1139540462795194525),(11,2751668241),(13,26391030702085),(14,56628540227591),(15,76776124413251055037677592),(17,56628540227625),(18,68915560935102388437680265),(20,1148522919883980959),(21,108313439436965),(22,76469244041036216737898516),(23,77380587539282836839481501),(24,1139509673046556744),(25,11342266433),(26,38387305775275617162534918),(27,1139509673046114324),(28,609131788111892360949530787975),(29,113263121064073),(30,9445872497403911725166),(33,55531914207237),(34,631406246227570903356657623197),(35,9076694401758298259591),(43,1144051210052943944),(47,77380661434359820144066734),(49,42374274429361396038300830392501411888),(50,38387121339362276482031637),(51,76468469255262724216397845),(53,136350784110657),(54,9187509973086106411062),(55,1121523312083370024),(56,1153058408301519001),(58,328798509677617172),(64,74357461126318348146303126),(65,6174547999),(66,3911007003743967453205),(71,5071211535724598421478847825551515),(72,144296838723723623784526137673457940447236),(74,130297497133097),(75,9334881263145278742681),(76,571997288407572501),(78,62870636581021727692275848),(79,65289410679056260041703569),(80,16978747412),(81,42705668583690570088764369582725144712),(82,136354944811080),(83,77380587633858422705233961),(84,1148554259388268703),(85,9187509956593431994392),(86,62569327476830355533693064),(96,163423802254450952530827460612),(98,237593),(102,16979583031),(104,126459139391561),(105,1144051209918726246),(107,1121523312083140648),(110,1135007722082852996),(112,85216312164383),(113,6174547997),(120,136349106053169),(121,9445872513899338244253),(124,633902378470289156869186822297),(130,1842008535035191302),(131,69825900912647),(133,77078356174460521566142629),(135,18112759906382627864410073189140733972),(136,272378847427767462512413753372),(137,21103725760604876753011933298722775046),(139,9335083938325132976273),(140,4503234731298638596562915014361230),(141,9445872513896116625428),(143,42540468506038251725546731714814222374),(144,1121482075967914012),(146,547232367410423296172934414472),(147,9445881522749001294014),(148,9445854497301939552408),(149,3911007016938710966293),(150,69824290562096),(155,178283313818643190094904737796),(157,9334529919144169775125),(159,9334516412194383798292),(160,1035911485702348824),(161,631425893744260079076030800029),(163,60478039007273),(165,67405731727066671241920652),(166,6912811029),(167,1035920281795371048),(168,6174547993),(170,67101249760377172994998414),(171,549711874266461908909560070291),(173,12818243634),(175,42540285907390561996526975170991505576),(176,631424684080359010320183992349),(177,598045),(181,6778593309),(188,2576140874392338483305826174320684),(200,8486204905274030473248),(201,9335174032858675683481),(202,204817),(203,9445881522747994398879),(206,4899479581),(208,1121523313022664758),(217,1153061709319471124),(218,1810505),(220,1134994527540666500),(221,77682671217538934466855048),(223,8449437548707872874653),(225,810742502202318980),(227,1026915284316102788),(234,32989040254996),(237,126454307012681),(240,900819991502037046),(241,5192928284428498092626627888693407),(245,119988322751631005075972102),(246,1035923583082487942),(247,1121496369484857398),(249,139648446742548),(256,1810512),(258,1837526928123772960),(268,14905541226988472623148),(269,633901771609009859605614600265),(270,109961632350228),(271,102266259734690),(274,16644276244),(275,5192923331458787757523917549543572),(280,8523669577),(281,125355601207437),(283,1144039658133987348),(284,8744747577974843482260),(290,56631426015279),(304,1783483730447704105),(308,292766963879641105),(311,4362584081),(315,869299743725289634),(321,105564995911824),(341,548888),(343,9408979025202096079020),(355,109961632350273),(356,855785096552431766),(360,1148524020133961878),(375,65288783476248604302254213),(376,32039965665502441481871366),(390,544759509646406076895413289100),(393,1148518522441425049),(403,851279847053607069),(406,42374213582129864299169622234565435549),(444,860288145685758111),(445,1148522920622260386),(452,6174547985),(457,69823350931487),(478,1121500773102297223),(479,113263121064070),(490,5302198340),(497,14631461010),(498,126457663250566),(500,2064553),(517,15053020596839685587010),(557,35737819324447),(569,1148557009912176828),(570,77380661335251488196714671),(580,15436906723),(597,633902378359527607842159124658),(601,4362280980),(617,1139511323186667673),(626,1121500773102297238),(634,623990696688986379089479933980),(678,77077212197062438848536726),(697,1153061708313116862),(698,138553767559237),(711,1823994134176776196),(712,1842008532686258180),(713,5152341163862081262357426180636820),(716,9408965504507206557855),(720,8523333687),(721,9408960974516347199641),(722,753737),(725,14942340130748496445506),(726,1819512527466643500),(736,14610298737421724516418),(743,138548264091780),(747,6678405983748827086872),(749,8523251547150365327510),(767,1148557009912266936),(774,5369241631),(808,74356059178275094828253334),(832,463926291520200745),(862,1491011),(873,136354073264332),(885,35737819299871),(888,77075810226508334890238102),(913,40136738152455),(917,9297848146915528572982),(923,869294245831483545),(924,56629748228137),(925,1139514621251829917),(932,60480052568134),(936,141304358969408),(940,17248010304),(942,9408668240540568117398),(943,83569595187224),(944,1153061709319864508),(953,1139548157295566941),(965,9445872513898734067869),(967,105007722922016),(971,9334881264245931221140),(976,1148519070989205558),(982,53198639728292136364343429),(983,1121498015665127448),(984,598048),(986,869298643609600157),(988,4899479583),(989,69823350833183),(992,1139514621721690274),(997,633883637574137181230851162269),(998,1153060607526084765),(1000,454892702644117542),(1002,1153058408301519029),(1004,434205),(1007,1148555905367113890),(1008,35736879677448),(1011,6778749001),(1023,40136872370201),(1025,1121496924677243028),(1028,1121499673590669445),(1030,9187334333253817720985),(1031,828761849185280148),(1034,510092958781867370335249203336),(1038,237588),(1039,262173),(1043,9445881522749001547966),(1045,100066027872310),(1048,8412562077158187901096),(1049,8523276319),(1054,477902286077402023408285507729),(1055,633883637721715641268445642897),(1056,633883637795502616463772221585),(1057,819740904289386517),(1062,9371810785588147454110),(1063,1144019871287582878),(1065,631419243840446821342454792354),(1066,633897540553135672388972970128),(1067,6778593300),(1070,1062975421308764229),(1074,56629546868774),(1075,633902378470018916152197423266),(1079,65289410679057909577621637),(1080,7969822190145161576581),(1082,633899656173292975843179880608),(1090,9408708773487305965734),(1095,454892702778335252),(1097,8449433044008532385925),(1099,77380661434325732129390767),(1102,100066162565253),(1103,631425893781140035533712720034),(1111,6494006103054195196039),(1112,35738154770464),(1116,609136019573626447386241253544),(1117,7969930299079092404295),(1120,4624934140076169162931527503552660),(1122,5368971293),(1126,59378997141545),(1133,74356059178275094828146838),(1135,745504),(1138,1787965338701529113),(1140,62871780364728738858016908),(1142,60478508769321),(1147,30239925542919),(1152,9297726496392966553624),(1153,1148557009912430780),(1156,869298094457921684),(1160,106115557138460),(1167,76471236537145840095379486),(1173,1139547059999326365),(1175,6493907013966452818001),(1176,75264044833085625088704680),(1182,981897982156128310),(1184,77380587633837538762530870),(1185,138553096519884),(1188,122608969900183),(1190,532509),(1204,1810464),(1206,68915560935102388437680260),(1207,1810452),(1209,55616491367525793297211525),(1211,59380540940324),(1213,8523358263),(1215,253969),(1216,6174269469),(1221,9187325324955051303060),(1224,75263602133731558665928852),(1225,35737819283487),(1234,65289410679070554162667655),(1235,631425893006340754539904475289),(1240,3556974600),(1241,981897982155882520),(1242,101167217795220),(1243,35738154827801),(1244,5368963089),(1246,6789217068525815013509),(1247,633901169285962898889598427296),(1248,532497),(1253,56630218137668),(1254,9445881521099197178046),(1260,2150190453584401461496005454520324),(1262,59243416400319521383055493),(1269,98966516727829),(1276,74355727132375418643136664),(1287,76470756885714495001133084),(1291,1067455377946484898),(1297,100616253898804),(1308,16644276289),(1311,86871888109598),(1313,5172628522808001532572920202862724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1a7401b80650149 0x4400086b50062 0x41c01a8112807f 0x1c8401f871b09d2) (w 0x4018869d04d6 0xc600886b5006e 0x156a01ac0750001 0x25bc01bc545012a)) (q (w 0x1a74218803f8002 0x4418b872f0062 0x111c0e1885c8093 0x154420f83bf000a) (w 0x79c2bb8827095a 0xcfc39d837b09f2 0x15141f3867f007e 0x215c38984870a52))) (q (q (w 0x1f6431d80310862 0x1600886b50d3a 0x1ad400281d50d95 0x1602480110e5e) (w 0x1a74002813f0e35 0x1600880310d6a 0x118422f81790acd 0xc6c0968445005a)) (q (w 0x202016c0010632 0xb4002403f8a5a 0x1a7439086f304d6 0x4401880010d6a) (w 0x36428e803e805b 0x194c365802f014e 0x160c31d845d0c32 0x111403a839312f6)))) (q (q (q (w 0x19fc1c687d90862 0x42af88570e26 0x1a740188005005a 0x1c6a016c0110d6a) (w 0xc4002802d0462 0x10c401b40058022 0x1ee4329402d8286 0x1c84033402d805a)) (q (w 0x3c010812e805f 0x540818109011e 0x233432984db02f6 0x121c225843108b6) (w 0xc41f3802f0e26 0x2ec30c80b10d3a 0x1ad400280bd0c76 0x1b2c39785290a8a))) (q (q (w 0x41c6801105fa 0x96c0c38282805f 0xec22580410202 0x214c20f8949077e) (w 0xdec27c81e70aee 0x151419f832b0e76 0x1324243802d0a52 0x434e867f071a)) (q (w 0x2ec30c80b107ce 0x52a016c0bd0c76 0x4242a9800f0042 0x5ec0cb85990206) (w 0xf9c225845b0ca6 0xbc33f873b0a8a 0x18ec05d86190162 0xb417e86cb017a))))) (q (q (q (q (w 0x1ad401880050e5e 0xb6000838d0022 0xc4016814d0e35 0x224a016c011000a) (w 0xaac060402f8526 0xee1558136806f 0x11201fc19f13f1 0x26d42c94041864e)) (q (w 0x12628e832c808b 0x55a00dc01b0121 0xe14024405b8186 0x15e42a2811a8093) (w 0x19e2bc81b280cb 0x17f203ac317136d 0x118c4c087c1032e 0x403a85fb0c02))) (q (q (w 0xbcc032806780ce 0x1d6000826b0af2 0xcf404b810b1205 0x12d4226821d00ef) (w 0x12bc02b80750bfe 0x12bc11b805781ae 0x9ac2bc806680eb 0x1b0a032c0650002)) (q (w 0x584462406783c2 0x1dc21888570c66 0x1d4257806505e6 0x215c037406580ae) (w 0x4402b806500df 0x28440e801e80af 0x3d401f401f8576 0xfe15d8a230f42)))) (q (q (q (w 0x219c1bd84e31205 0x22e41c1803f113e 0xa7c2bc85ff112e 0xfe149852705b6) (w 0x7e02b8011003e 0xbcc04b81a303f1 0x28430e826b03e6 0xb02032c00103a2)) (q (w 0x1b3a03ac98b050e 0x19638f86a100ca 0x1174231878b0bf5 0x15142bc84450103) (w 0x15c00f80650142 0x1e2c31840878022 0xe62047c45d08c6 0x9ac318809182e2))) (q (q (w 0x131c07c8317067a 0xbcc2ff84490012 0x15e4000808701ca 0x4402b801f00ca) (w 0x15144a085a4810f 0x24431a40958af2 0x3e41358317067a 0x42bc861301a2)) (q (w 0x15e4291811e8123 0x28404881d107ae 0x1892048c065012a 0x1a5407c833d02c6) (w 0x244050860310ae 0x7c0328579010e 0x4a200fc01100ae 0x213a02bc52705b6)))))) (q (q (q (q (q (w 0x7a41de82cf01be 0xcf43cb89310bae 0x157c1c6881d0bf6 0x196149852705b6) (w 0x21e269881d0241 0x28425784a100ca 0x246008801f0002 0xfda043c0870c25)) (q (w 0x184023803d0a6a 0x109c2eb845d078a 0x1e5c22284470bba 0x17ec4e088ed067a) (w 0xb6c307881d09d2 0xf600082930a4e 0xf1421388bb0321 0x111c476807308ee))) (q (q (w 0x13a44e085df088a 0x25343194047903a 0x8742248047012b 0x4043803d09a6) (w 0xde4426809c807b 0x26cc1de80610112 0x6fc08b80150bae 0x136c213833d0f2e)) (q (w 0x253428388ed0bf6 0x9ac05589c10bba 0x157c1c6860f0c02 0xb1a00ac2db0002) (w 0xf400a84bb09a6 0x4404880010142 0xd540884015803e 0x13a41cb83990696)))) (q (q (q (w 0x40ba811d04d6 0x18a201ec29f0d8e 0x1b1401e8047903a 0x27c2f4403d8342) (w 0x207431480cb1382 0x181c3d784490002 0x25ec360829f007a 0x4400f80150002)) (q (w 0x25ec40e8a0e802b 0x400a80a10c06 0x5600f8011053e 0x19426988570129) (w 0xf9c2638001006a 0x8c40ed403d895e 0xd401e814109a6 0x12bc0da88c0807b))) (q (q (w 0x1b1419e891f0196 0x1eec02380658462 0x401e860704d6 0x33401a829f0f5e) (w 0xd40a7806f006b 0x56008801f002a 0x7e26087030065 0x7c00a40358002)) (q (w 0x1c3c019401f8002 0x7e42b801e807b 0x400f84bd0079 0x1c840354015802a) (w 0x1400fc0150002 0x18c08b80f0800b 0x12cc30c403d8152 0x892023c001002a))))) (q (q (q (q (w 0x11c00a800509a6 0x1cba023c0150d96 0x54023800112f6 0x118c4d3863a80c7) (w 0x1400a844508ba 0x462037c48b00c6 0x1b4c0208093070a 0x16c20b811509c6)) (q (w 0x4e4099855b0a9a 0x32c19e817b007a 0x19fc22e84630c76 0x4940aa405b8a8a) (w 0x5ec495808d086e 0x20c450b408780e6 0x225c43382b10ec2 0x124020408985b2))) (q (q (w 0x156c11c82b709c2 0xcf40bd80cb0382 0x118c02d863b001e 0x1262a2867f08ba) (w 0x140378713088a 0x4259861900c6 0x264c329405b802a 0x9ac00a805b00df)) (q (w 0x5434e87070002 0x1dca00fc01f008e 0x18ec4668479067a 0x10c400087b102e2) (w 0x18ec22e89a6808f 0x16e245816b0fce 0x18c2a280470009 0x1ac00a869d003e)))) (q (q (q (w 0x1600080150e42 0x189200ac2930111 0x2dc3168637010a 0x17ea00fc0b10f2e) (w 0x2c43cb801f103e 0x5c40ba85fa803f 0x2c416d8797003e 0x2c0008005003f)) (q (w 0x4ec345400b87ce 0x1872031c6bd0d8e 0x212035c60712f6 0x18c4bd86a10e52) (w 0x1ac35e800102ea 0x2e002800b0002 0x3b200fc01f0001 0x1a84385808580b2))) (q (q (w 0x40ba806312f6 0x4400f800100d6 0x11fa005c0050016 0x10041f283f7084e) (w 0x424290815d07c6 0xe406a802b0a9e 0x11440782b3004a 0x2c400882931006)) (q (w 0x149c1738193000a 0x1c425d84b50912 0x1d200fc00b0892 0x253431f402b867a) (w 0x1b3c38f81d10056 0x12d400080b10d42 0x61c415847c8073 0x17a4039810902ba))))))) (q (q (q (q (q (q (w 0x2c401c897b1382 0x4400082f30892 0x7e00f800b000a 0x28fc30684310c61) (w 0x11406c84d3129a 0x2c42938001071a 0x7c002801105ce 0x67431f40398016)) (q (w 0x5ec10088c080c7 0x262c14386eb0cae 0x1c5c0b5863f067a 0x4385843105e6) (w 0xac0e880d280d7 0x1b3c03580630d9e 0x405886a10e16 0x10c430680648057))) (q (q (w 0xbcc36086c303c2 0x51a031c0cd0002 0x33400086c100da 0x194009869280cb) (w 0x4401c802b00c6 0x2e002800b003e 0x1c84002813b0c31 0xc2008c69d0de6)) (q (w 0x1a7400286b50132 0x42698a388027 0x7c4bd86ca803f 0x1cbc00080110026) (w 0x2dc311400b8016 0x5f447440138c02 0x49c21385e9070e 0x24f40ba84810712)))) (q (q (q (w 0x8bc11d889f0c0e 0x1174106820f0422 0x1e2c3b08473055e 0xe342a2833d0f9a) (w 0x227a00fc5790a46 0x4e00f88430026 0x148c25a815b00bd 0x544000401f8af2)) (q (w 0x18443f3860e8057 0xadc143801f0056 0xabc22e820d046a 0x2c419e878b0ec2) (w 0x400985790a8a 0x2dc31b812a803f 0xe615d86bd0063 0x151404080e30bf5))) (q (q (w 0x7c01c80010af2 0xfa009c0010026 0xaa00fc57900ae 0x15e42a2878b08ba) (w 0x17f423681e28057 0xac30089b30106 0x1f343c580f308ba 0x15e429180010a8a)) (q (w 0x5c43d8875e8057 0x1af401580310bf6 0x14009848b003e 0x2c2af802d0002) (w 0x7e19488308027 0x87c3b082350571 0x11ea015c9b50f82 0x5c4231818f125e))))) (q (q (q (q (w 0x6444e803701fe 0xb0c11981c7039e 0xa1c14882b5004a 0xd141258255057e) (w 0x8340cb84f90ade 0x1dc26380670056 0xe342a28015003e 0x148c072829f0002)) (q (w 0x112405889b50af2 0x7ba00ac2f30bfe 0x18d200cc9410b4a 0x38c318401f833a) (w 0x7a015c001011e 0x219c00c802b0e72 0x122c11384af067a 0x17fc4da8449002a))) (q (q (w 0x14058801305e6 0x157c01680010a8a 0x1e2a009c00b0af2 0x18942bc854512d2) (w 0x143018175016e 0x2c2af802d0002 0x5ac31240158026 0x6634a821b067a)) (q (w 0x64257814d0d2d 0x39417985ff0012 0x2c42bc8013002a 0x2c2af802d000a) (w 0x20a008c0110013 0x134c329863b08c6 0x157c01680010626 0x21c02d87068027)))) (q (q (q (w 0x17d403e812f0292 0x1042bb834504de 0x1514294859909ee 0x11b40bd833d0cfe) (w 0x1c4c4d384c51256 0x14058855f005a 0x2400580110002 0x4c365826b00de)) (q (w 0x2434e800b0022 0x240008a390002 0xbc4078a428027 0x5633f82d90526) (w 0x151425880470e0d 0x157c01680090d3a 0x2b200cc0130016 0xe001807d011a))) (q (q (w 0x3c1e881c113b9 0x1041c2808b02b2 0x5dc2fa80730006 0xcf433f803d08fa) (w 0x1b2c4c9865302f6 0x2c42af802d002a 0x434e826b000a 0x14c14880368007)) (q (w 0x143f082c1009e 0x3e0e8829f0002 0x3c38380490005 0x39408e80190e36) (w 0x5436589930ca6 0x9ac00280b10022 0x157c016869d0026 0xe00480010016)))))) (q (q (q (q (q (w 0x1600e83dd10c9 0x400480031471 0x1242004c0350007 0x132c267870f078e) (w 0xc00484bd0066 0x3400140018002 0x176a000c0010e42 0xf6c3a4400384ee)) (q (w 0xb8446d400989d6 0x7e44ec82a48017 0x160eb8004801b 0x87c3ef830b0955) (w 0x11d41da83b1045a 0x8641cb400f86e2 0x98402681ea8023 0x1f440fd828d0516))) (q (q (w 0x26c2009c1ab111e 0x42e7401580b2 0x760bb82688033 0x1ada00fc2750f69) (w 0x21542b7402b8002 0x1f2c00f883e805b 0x203c3788044803f 0x33c00c402f8526)) (q (w 0x12bc3964019818e 0x1c22019c0010063 0x2a01ac69f028e 0x26d4017400b8a4e) (w 0x14405c80ea805f 0xe63ec863c806f 0x221201ec4af0e29 0x36c007887503da)))) (q (q (q (w 0xac176853a801f 0x1cc42d18654807f 0x10621882310c1a 0xd141ab880d0ca9) (w 0x2e06e800a808b 0x111c082840b08f1 0x1c9438485750862 0x1cb401884b50dee)) (q (w 0xa2434f88f70e3a 0xbc442b40318d6e 0x8c34f40478fce 0x7e4136803a8047) (w 0x8c018403b83f6 0x1c52011c6b70512 0x164410240318976 0x3b405c80b3009a))) (q (q (w 0x5d40a880e908be 0xa44de896c8093 0x1362b685730a3a 0x3fa027c4e70069) (w 0x147403f80250296 0xa40bb89cd0bee 0x230418b83391162 0x11b423c894308ba)) (q (w 0x5ec027804d08d6 0x10c40b5863d0196 0x12d425787090e2a 0x1c94024861b05e6) (w 0x149401186830dee 0x264c32a872d0e3a 0x1cc2012c69f04d6 0x13d2012c02512f6))))) (q (q (q (q (w 0x1f9c014c45d08c6 0x12d422687150e12 0x94370803f095e 0x1c742928023053e) (w 0x12d438440258e5a 0x1cb438a871d0fce 0xd1441e8654809b 0x5c2d088330bee)) (q (w 0xa4488861b1062 0x1d64176804d08c6 0x8c34f86830dc2 0x6e200bc0250e5a) (w 0x17dc29a810305de 0xc5c00e82f30caa 0xbcc065817b1182 0x1bdc39280490c36))) (q (q (w 0x264c32a80230e5a 0x9400b869f04d6 0x5e231863d08ba 0x5c25a85a50e11) (w 0x1cb4257871d0e5a 0x12ec39640178e3a 0x5c34f87390e12 0x69c26e8492803b)) (q (w 0xb0c2c782450b5a 0xb04148828f006e 0x1400e87150906 0x5c0e886f70e4a) (w 0x69c01d40058d3e 0x163c16182450b5a 0x1ce41608291051e 0x140e886f70e4a)))) (q (q (q (w 0x5c241869f0086 0xf7425340058e2a 0x74438a8483000a 0x1600e80170d3e) (w 0xa4c16880f7001d 0x3e17085270faa 0x9fa00bc1890071 0xec4116802d137e)) (q (w 0xe200ec371076a 0x1adc00b801d003e 0xb842938683001e 0x3e00286cd0e5a) (w 0x210431e89eb1039 0x149c341801d003e 0x1b341b8872d05c2 0x18f200ec00f000a))) (q (q (w 0x8e30d818b018a 0x57c48880b701cd 0xfc149844d096a 0x1cb417085270056) (w 0x9630d80050d9a 0x15401280bb01dd 0x740ae80230bee 0x1d441b8800f0c36)) (q (w 0x1b3439686e10d3e 0x6542fb400f800a 0x11f4231863d0316 0x28a00ec6e102ba) (w 0x242400c83bd00c2 0x18f44888709003e 0x11fc23184270862 0x1cb4170868308fa)))))))) (q (q (q (q (q (w 0x1954404800a8033 0x640b681651222 0xac14981950bee 0x4c018400b8e5a) (w 0x1bdc39282cb0392 0x4e1b782e10a4e 0xa6415383171079 0x543848013050e)) (q (w 0x17dc39682e10d06 0x1a7c00580bb032a 0x1b340b2865506de 0x2c05d80e9000a) (w 0x1436686e1003a 0x173c02e81ba8017 0x1f6431e801f12e6 0x1cb417086830536))) (q (q (w 0xf2009c0050d9a 0x112422e87090fce 0x7b406189910272 0x1f419988af0b9e) (w 0x9e43ec863d12e6 0xb3432882cf06da 0x1cb417085270026 0x1e2009c0050d9a)) (q (w 0x30c4c880ff0892 0x80409c4007800e 0x8c438e80030666 0x3fc22480210e12) (w 0xb8434180c910e2 0x1c2e740038e5a 0xdbc4dc8654800f 0x8c438e81e90592)))) (q (q (q (w 0x1b3439682e10e12 0x269200ac435000a 0x1cb417080150892 0x1a00ac0050d9a) (w 0x1b3439682e10006 0xe42fb8435000a 0x1cc400985f7002a 0x10041fe88148007)) (q (w 0x117409c830d074e 0x42422487090b4a 0x17dc034807b003e 0x1f6431e897f0192) (w 0x36406a872b0caa 0x1cb417086830006 0x2032001c0050d9a 0x260432a400786de))) (q (q (w 0x1cdc31e8463000e 0x1e396802b0526 0x186c00380170005 0x14366800f0016) (w 0x5a407040038dc2 0x3dc01386550262 0x200c06c80d50e56 0x118c31e80cb005e)) (q (w 0xc1c6852708ba 0x1cb400286cd05b6 0x1c8c1ea8046800f 0x1c5437b8725078e) (w 0x27643e8400b8d3e 0x6ac4bb84dd111e 0x2d400d800c801f 0x6ac4bb84dd001e))))) (q (q (q (q (w 0x1c7413586810796 0x1c540058709096a 0xc39686f70e4a 0x13ac087400b8d3e) (w 0x272c01a88cd0882 0x10c42d2845f08c2 0x12bc25d871d0e12 0x1cb437b800b0916)) (q (w 0x186a006c0030d3e 0x1a7c39687ff0082 0xf5c00180050d9a 0x17dc0be87ac801f) (w 0x202402580550686 0x92412881c903fa 0xb2c06e820d042e 0x24041c1875d1172))) (q (q (w 0xe34293869f0caa 0xac14982db0e62 0x1e3c27240138d9a 0x21bc39540158056) (w 0x186c224818701aa 0x10d42fb801511ca 0x118431e85c10c1a 0x5a423e845f08c6)) (q (w 0x12ec38a80090026 0x1c94250800f0e12 0xc34f826b0dee 0x34015829305b6) (w 0x2600286cd0e5a 0x3e218860d0005 0x3c48081750109 0x2438e84b50e12)))) (q (q (q (w 0x1434f872d001a 0x11400340098006 0x1c54384844d0fce 0x1f541498033096a) (w 0x160400286cd0056 0xc1c680090abe 0x16ac00840078e5a 0x11fc217842d11be)) (q (w 0x1c5430d84dd02ea 0x1c2425d84490a0e 0x1c38e823109d2 0x1bdc392802b0faa) (w 0x9ac00286cd0e5a 0x242af85810d3e 0x1c22001c003071a 0x12bc25d871d0462))) (w 0x1cb400480030016 0x107d2 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h11 h28 h42 h43 h47 h48 h56 h58 h59 h62 h64 h112 h116 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u171 := (R (R (R (R u43 (R (R Z2193 u11 11) u41 41) 43) u44 44) u47 47) u59 59)
  have u205 := (R u171 Z3716 171)
  have u208 := (R u171 Z3718 171)
  have u209 := (R u171 Z3719 171)
  have u213 := (R u171 Z3722 171)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3883 u210 210)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3463 u210 210)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3578 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u116 Z1022 116),(R u101 Z1895 101),Z3921⟩,⟨Z293,(R Z1232 u120 120),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),(R Z4013 u62 62)⟩,⟨Z613,(R u21 Z1449 21),(R u56 Z2862 56),Z4107⟩,⟨Z808,Z1597,(R (R Z3314 u112 112) u120 120),Z808⟩⟩,⟨⟨(R u65 Z62 65),Z1076,(R u101 Z1998 101),Z3941⟩,⟨Z404,Z1296,Z2594,Z4033⟩,⟨Z703,Z1527,(R (R u121 Z2945 121) u122 122),(R Z4156 u60 60)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1637,Z3488,(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1140 21),(R u42 Z2135 42),Z3961⟩,⟨Z480,(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),(R u116 Z2693 116),Z4053⟩,⟨(R (R (R Z750 u11 11) u47 47) u143 143),Z1548,(R u57 Z3118 57),(R (R (R Z750 u11 11) u47 47) u143 143)⟩,⟨Z929,(R u101 (R u65 Z1703 65) 101),Z3665,Z929⟩⟩,⟨⟨Z174,(R u56 Z1189 56),(R u48 (R u42 Z2340 42) 48),Z3985⟩,⟨(R Z560 u107 107),Z1427,Z2796,(R Z4077 u62 62)⟩,⟨(R u48 Z781 48),Z1573,Z3226,(R u48 Z781 48)⟩,⟨Z968,(R Z1812 u107 107),Z3897,Z968⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1044 21),(R u37 Z1907 37),Z3925⟩,⟨Z333,(R u57 Z1239 57),Z2537,Z4017⟩,⟨Z617,(R u85 Z1475 85),(R (R u56 (R Z2882 u52 52) 56) u184 184),(R Z4112 u62 62)⟩,⟨Z815,Z1603,Z3319,Z815⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1085 21),(R u48 Z2016 48),Z3945⟩,⟨(R u65 Z437 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4037⟩,⟨Z710,Z1533,(R u121 Z3036 121),Z4160⟩,⟨Z897,Z1650,Z3521,Z897⟩⟩,⟨⟨Z139,(R u85 Z1156 85),Z2269,Z3966⟩,⟨Z496,Z1388,(R (R u116 Z2699 116) u120 120),Z4060⟩,⟨Z762,Z1556,(R u121 Z3138 121),Z762⟩,⟨Z936,(R u42 Z1729 42),Z3769,Z936⟩⟩,⟨⟨Z178,Z1199,(R (R Z2377 u106 106) u112 112),Z3990⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),Z1431,(R u56 Z2811 56),Z4087⟩,⟨(R u48 Z787 48),Z1582,Z3247,(R u48 Z787 48)⟩,⟨Z982,Z1831,Z3902,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1062 85),(R u101 Z1934 101),Z3932⟩,⟨Z344,(R u57 Z1251 57),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4021⟩,⟨Z645,(R u85 Z1488 85),(R u57 Z2925 57),Z4143⟩,⟨Z830,(R (R (R Z1628 u28 28) u64 64) u160 160),Z3327,Z830⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1107 85),(R u56 (R u48 Z2028 48) 56),Z3949⟩,⟨Z459,(R Z1336 u122 122),(R u116 Z2676 116),Z4044⟩,⟨Z719,Z1539,Z3085,(R Z4167 u62 62)⟩,⟨Z903,Z1655,Z3598,Z903⟩⟩,⟨⟨Z155,(R u85 Z1167 85),(R u37 Z2284 37),Z3976⟩,⟨(R Z507 u106 106),Z1392,(R u37 (R u21 Z2720 21) 37),Z4065⟩,⟨Z770,Z1560,Z3199,Z770⟩,⟨Z945,Z1754,Z3854,Z945⟩⟩,⟨⟨Z184,Z1213,(R (R Z2430 u107 107) u112 112),Z4002⟩,⟨Z593,Z1435,(R u56 Z2815 56),Z4094⟩,⟨(R u48 Z793 48),Z1586,Z3260,(R u48 Z793 48)⟩,⟨Z989,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3911,Z989⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1068 85),Z1957,(R Z3937 u60 60)⟩,⟨Z400,(R u121 Z1274 121),(R u116 Z2568 116),Z4028⟩,⟨(R Z669 u69 69),Z1501,(R u121 Z2937 121),Z4149⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z1632 u28 28) u64 64) u160 160),Z3412,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1111 85),Z2050,Z3956⟩,⟨(R u42 Z474 42),(R Z1340 u122 122),(R u116 Z2683 116),Z4049⟩,⟨Z723,Z1543,Z3097,Z723⟩,⟨Z924,(R u37 (R u1 Z1666 1) 37),Z3613,Z924⟩⟩,⟨⟨Z161,(R u85 Z1171 85),(R u101 Z2313 101),Z3981⟩,⟨Z544,Z1423,(R u101 (R u85 Z2746 85) 101),Z4072⟩,⟨Z775,Z1566,(R Z3207 u122 122),Z775⟩,⟨Z957,(R u43 Z1774 43),Z3871,Z957⟩⟩,⟨⟨Z190,Z1222,(R (R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64) u176 176),Z4007⟩,⟨Z604,Z1439,Z2850,(R Z4100 u62 62)⟩,⟨Z798,Z1591,Z3291,Z798⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 (R Z1888 u5 5) 37),Z3917,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u116 Z1033 116),(R u101 Z1896 101),Z3922⟩,⟨(R Z296 u69 69),(R Z1233 u120 120),(R u57 Z2490 57),(R Z4014 u62 62)⟩,⟨Z614,(R u21 Z1455 21),(R u56 Z2869 56),Z4108⟩,⟨Z809,Z1598,(R (R Z3315 u112 112) u120 120),Z809⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1077 21),(R u101 Z2000 101),Z3942⟩,⟨Z405,Z1305,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4034⟩,⟨Z705,Z1529,(R u121 Z3026 121),(R Z4157 u60 60)⟩,⟨Z883,Z1638,Z3501,Z883⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1142 21),(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z3963⟩,⟨Z486,(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),(R (R u116 Z2694 116) u120 120),Z4057⟩,⟨Z757,Z1550,(R Z3129 u62 62),Z757⟩,⟨Z930,(R u101 (R u65 Z1704 65) 101),Z3668,Z930⟩⟩,⟨⟨Z175,Z1194,(R u48 (R u42 Z2342 42) 48),Z3986⟩,⟨(R Z564 u107 107),Z1428,Z2797,Z4078⟩,⟨Z783,Z1577,(R (R (R (R Z3232 u47 47) u59 59) u64 64) u191 191),Z783⟩,⟨Z970,(R Z1813 u107 107),Z3898,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),Z3926⟩,⟨Z334,(R u57 Z1242 57),Z2541,Z4018⟩,⟨Z618,(R u85 Z1478 85),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4113⟩,⟨Z817,Z1605,Z3321,Z817⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1103 85),(R u56 Z2017 56),Z3946⟩,⟨(R u65 Z441 65),(R (R Z1313 u58 58) u154 154),(R u116 Z2627 116),Z4038⟩,⟨Z713,Z1536,(R u121 Z3038 121),Z4161⟩,⟨Z898,Z1651,Z3522,Z898⟩⟩,⟨⟨Z141,(R u85 Z1157 85),(R (R (R Z2270 u106 106) u107 107) u112 112),Z3969⟩,⟨Z497,Z1389,(R u37 (R u21 Z2710 21) 37),(R Z4062 u60 60)⟩,⟨Z763,Z1557,(R u121 Z3143 121),Z763⟩,⟨Z941,(R u42 Z1732 42),Z3774,Z941⟩⟩,⟨⟨Z180,(R u56 Z1200 56),Z2424,Z3993⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),Z1432,(R u56 Z2812 56),Z4088⟩,⟨Z789,Z1583,Z3257,Z789⟩,⟨Z983,(R (R (R Z1839 u44 44) u52 52) u164 164),Z3903,Z983⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1064 85),(R u101 Z1939 101),Z3933⟩,⟨Z346,(R u121 Z1265 121),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4022⟩,⟨Z647,(R u85 Z1490 85),(R u57 Z2927 57),(R Z4145 u60 60)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1629 u28 28) u64 64) u160 160),Z3328,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1108 85),(R u48 Z2029 48),Z3953⟩,⟨(R u42 Z463 42),(R Z1337 u122 122),(R u116 Z2677 116),Z4045⟩,⟨Z720,Z1540,(R u116 Z3087 116),Z720⟩,⟨Z906,Z1656,Z3602,Z906⟩⟩,⟨⟨Z157,(R u85 Z1168 85),(R u37 Z2285 37),(R Z3978 u60 60)⟩,⟨Z539,Z1393,(R u101 (R u85 Z2736 85) 101),Z4066⟩,⟨Z771,Z1561,Z3200,Z771⟩,⟨Z946,Z1765,Z3866,Z946⟩⟩,⟨⟨Z185,Z1214,(R (R Z2431 u107 107) u112 112),Z4003⟩,⟨Z594,Z1436,Z2823,(R Z4097 u60 60)⟩,⟨(R u48 Z795 48),Z1587,Z3261,(R u48 Z795 48)⟩,⟨Z992,(R u116 Z1854 116),Z3913,Z992⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1069 85),(R u37 Z1962 37),(R Z3938 u62 62)⟩,⟨Z401,(R u121 Z1277 121),(R u116 Z2580 116),Z4029⟩,⟨(R Z670 u69 69),Z1511,(R u121 Z2938 121),(R Z4151 u60 60)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1633,Z3441,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1112 85),(R (R Z2058 u112 112) u120 120),(R Z3958 u60 60)⟩,⟨(R u42 Z475 42),Z1341,(R u116 Z2687 116),Z4050⟩,⟨Z724,Z1544,(R Z3101 u122 122),Z724⟩,⟨Z925,(R u37 (R u1 Z1672 1) 37),Z3632,Z925⟩⟩,⟨⟨Z163,Z1180,Z2325,Z3982⟩,⟨Z546,Z1424,Z2753,Z4073⟩,⟨Z776,Z1569,(R Z3209 u122 122),Z776⟩,⟨Z959,(R u43 Z1782 43),Z3872,Z959⟩⟩,⟨⟨Z284,Z1225,(R (R u48 (R (R Z2457 u44 44) u47 47) 48) u176 176),Z4008⟩,⟨Z605,Z1440,Z2852,Z4101⟩,⟨Z804,Z1592,Z3294,Z804⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1889 101),Z3918,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u116 Z1034 116),(R u101 Z1901 101),Z3923⟩,⟨(R Z323 u5 5),(R Z1234 u120 120),Z2511,Z4015⟩,⟨Z615,(R u21 Z1456 21),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4109⟩,⟨Z811,Z1599,Z3317,Z811⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1080 21),Z2009,Z3943⟩,⟨(R (R (R Z429 u11 11) u41 41) u137 137),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4035⟩,⟨Z706,Z1530,(R u121 Z3027 121),(R Z4158 u62 62)⟩,⟨Z894,Z1641,Z3505,Z894⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1144 21),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),Z3964⟩,⟨Z488,(R (R (R Z1367 u11 11) u59 59) u155 155),(R (R u116 Z2695 116) u120 120),Z4058⟩,⟨Z760,Z1553,(R u121 Z3132 121),Z760⟩,⟨Z931,Z1712,Z3670,Z931⟩⟩,⟨⟨Z176,(R u56 Z1195 56),Z2365,Z3987⟩,⟨Z565,Z1429,(R Z2802 u120 120),Z4079⟩,⟨(R u48 Z784 48),Z1579,(R (R (R (R Z3234 u47 47) u59 59) u64 64) u191 191),(R u48 Z784 48)⟩,⟨Z971,(R Z1817 u107 107),Z3900,Z971⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1060 85),(R u37 Z1911 37),Z3927⟩,⟨Z335,(R u57 Z1245 57),Z2551,Z4019⟩,⟨(R Z642 u5 5),(R u85 Z1481 85),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4141⟩,⟨Z820,Z1606,Z3322,Z820⟩⟩,⟨⟨Z87,(R u85 Z1104 85),(R u56 (R u48 Z2019 48) 56),Z3947⟩,⟨(R u65 Z447 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2646,Z4042⟩,⟨Z717,Z1537,(R u121 Z3040 121),(R (R Z4165 u60 60) u62 62)⟩,⟨Z899,Z1653,Z3524,Z899⟩⟩,⟨⟨Z149,(R u85 Z1159 85),(R (R (R Z2271 u106 106) u107 107) u112 112),Z3973⟩,⟨Z499,Z1390,(R u37 (R u21 Z2716 21) 37),(R Z4063 u62 62)⟩,⟨Z766,Z1558,(R u121 Z3144 121),Z766⟩,⟨Z943,Z1735,Z3816,Z943⟩⟩,⟨⟨Z181,(R u56 Z1201 56),Z2428,Z3994⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),Z1433,(R u56 Z2813 56),Z4089⟩,⟨(R u48 Z790 48),Z1584,Z3258,(R u48 Z790 48)⟩,⟨Z985,(R (R (R Z1842 u44 44) u52 52) u164 164),Z3906,Z985⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1065 85),(R u101 Z1940 101),Z3934⟩,⟨(R Z347 u69 69),(R u121 Z1268 121),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4026⟩,⟨Z648,Z1496,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),(R Z4146 u62 62)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1630 u64 64) u160 160),Z3351,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1109 85),(R u56 (R u48 Z2031 48) 56),Z3954⟩,⟨(R u42 Z469 42),(R Z1338 u122 122),(R u116 Z2681 116),(R Z4047 u60 60)⟩,⟨Z721,Z1541,(R u116 Z3095 116),Z721⟩,⟨Z920,Z1657,Z3610,Z920⟩⟩,⟨⟨Z158,(R u85 Z1169 85),(R u37 Z2296 37),(R Z3979 u62 62)⟩,⟨Z541,Z1421,(R u101 (R u85 Z2742 85) 101),Z4067⟩,⟨Z772,Z1562,(R Z3205 u122 122),Z772⟩,⟨Z954,(R u43 Z1770 43),Z3868,Z954⟩⟩,⟨⟨Z186,Z1216,(R (R Z2433 u107 107) u112 112),Z4004⟩,⟨Z595,Z1437,Z2824,(R Z4098 u60 60)⟩,⟨(R u48 Z796 48),Z1588,Z3262,(R u48 Z796 48)⟩,⟨Z995,(R u116 Z1863 116),(R Z3915 u60 60),Z995⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1073 85),(R u37 Z1974 37),Z3939⟩,⟨Z402,Z1282,(R u116 Z2583 116),(R Z4031 u60 60)⟩,⟨Z671,(R Z1524 u62 62),(R u121 Z2941 121),(R Z4152 u62 62)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1634,Z3449,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1129,(R (R Z2061 u112 112) u120 120),(R Z3959 u62 62)⟩,⟨(R u42 Z478 42),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u116 Z2688 116),Z4051⟩,⟨(R (R (R Z747 u11 11) u47 47) u143 143),Z1545,Z3105,(R (R (R Z747 u11 11) u47 47) u143 143)⟩,⟨Z926,(R u37 (R u1 Z1678 1) 37),Z3635,Z926⟩⟩,⟨⟨Z172,Z1182,Z2329,Z3983⟩,⟨Z550,Z1425,(R u56 Z2766 56),Z4074⟩,⟨Z777,Z1571,(R Z3210 u122 122),Z777⟩,⟨Z962,(R u43 Z1785 43),Z3895,Z962⟩⟩,⟨⟨Z287,(R Z1230 u120 120),(R (R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64) u176 176),(R Z4011 u60 60)⟩,⟨Z607,Z1442,(R Z2854 u120 120),Z4102⟩,⟨Z805,Z1595,Z3297,Z805⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1891 101),Z3919,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1036,(R u101 (R Z1904 u69 69) 101),Z3924⟩,⟨Z331,Z1235,(R u121 Z2516 121),Z4016⟩,⟨Z616,(R u21 Z1467 21),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R Z4111 u60 60)⟩,⟨Z814,Z1600,Z3318,Z814⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1081 21),Z2011,Z3944⟩,⟨(R u65 Z434 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4036⟩,⟨Z708,Z1532,(R u121 Z3029 121),(R Z4159 u62 62)⟩,⟨Z896,Z1647,Z3506,Z896⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1145 21),(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z3965⟩,⟨Z491,Z1384,(R (R u116 Z2696 116) u120 120),Z4059⟩,⟨Z761,Z1554,(R u121 Z3137 121),Z761⟩,⟨Z932,(R u42 Z1726 42),Z3756,Z932⟩⟩,⟨⟨Z177,(R u56 Z1197 56),Z2375,Z3988⟩,⟨(R (R (R Z587 u11 11) u44 44) u140 140),Z1430,Z2806,Z4080⟩,⟨(R u48 Z786 48),Z1580,(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191),(R u48 Z786 48)⟩,⟨Z980,Z1818,Z3901,Z980⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1061 85),(R u37 Z1913 37),Z3928⟩,⟨Z343,(R u57 Z1248 57),Z2560,Z4020⟩,⟨(R Z643 u5 5),(R u85 Z1482 85),(R u57 Z2923 57),Z4142⟩,⟨(R Z827 u112 112),Z1609,Z3325,(R Z827 u112 112)⟩⟩,⟨⟨Z88,(R u85 Z1106 85),(R u56 (R u48 Z2025 48) 56),Z3948⟩,⟨(R u65 Z449 65),Z1331,(R u116 Z2675 116),Z4043⟩,⟨Z718,Z1538,Z3084,(R Z4166 u60 60)⟩,⟨Z901,Z1654,Z3525,Z901⟩⟩,⟨⟨Z151,(R u85 Z1166 85),(R (R (R Z2272 u106 106) u107 107) u112 112),Z3974⟩,⟨Z502,Z1391,(R u37 (R u21 Z2719 21) 37),Z4064⟩,⟨Z769,Z1559,Z3188,Z769⟩,⟨Z944,Z1750,Z3823,Z944⟩⟩,⟨⟨Z182,(R u56 Z1202 56),(R (R Z2429 u107 107) u112 112),Z4001⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1434,(R u56 Z2814 56),Z4090⟩,⟨(R u48 Z792 48),Z1585,Z3259,(R u48 Z792 48)⟩,⟨Z988,(R (R (R Z1843 u44 44) u52 52) u164 164),Z3910,Z988⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1066 85),(R u101 Z1941 101),Z3935⟩,⟨Z360,(R u121 Z1271 121),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4027⟩,⟨Z656,Z1500,(R u121 Z2935 121),Z4147⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3390,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1110 85),Z2044,Z3955⟩,⟨(R u42 Z472 42),(R Z1339 u122 122),(R u116 Z2682 116),(R Z4048 u62 62)⟩,⟨Z722,Z1542,(R u116 Z3096 116),Z722⟩,⟨Z923,Z1658,Z3611,Z923⟩⟩,⟨⟨Z160,(R u85 Z1170 85),(R u101 Z2304 101),Z3980⟩,⟨Z543,Z1422,(R u101 (R u85 Z2745 85) 101),Z4071⟩,⟨Z773,Z1563,(R Z3206 u122 122),Z773⟩,⟨Z956,(R u43 Z1773 43),Z3870,Z956⟩⟩,⟨⟨Z187,Z1219,(R u48 Z2450 48),Z4006⟩,⟨Z598,Z1438,Z2849,(R Z4099 u62 62)⟩,⟨(R u48 Z797 48),Z1589,Z3263,(R u48 Z797 48)⟩,⟨(R (R Z1010 u28 28) u148 148),Z1866,(R Z3916 u62 62),(R (R Z1010 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),Z3940⟩,⟨Z403,Z1288,(R Z2592 u122 122),(R Z4032 u62 62)⟩,⟨Z678,(R Z1525 u62 62),(R u121 Z2944 121),Z4153⟩,⟨(R u85 (R u65 Z873 65) 85),Z1636,Z3470,(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1130 21),(R (R Z2112 u106 106) u107 107),Z3960⟩,⟨(R u42 Z479 42),(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R u116 Z2689 116),Z4052⟩,⟨(R (R (R Z749 u11 11) u47 47) u143 143),Z1546,(R u57 Z3117 57),(R (R (R Z749 u11 11) u47 47) u143 143)⟩,⟨Z927,(R u101 (R u65 Z1698 65) 101),Z3661,Z927⟩⟩,⟨⟨Z173,Z1188,(R u48 (R u42 Z2330 42) 48),Z3984⟩,⟨Z555,Z1426,(R Z2778 u62 62),(R Z4076 u60 60)⟩,⟨Z780,Z1572,Z3211,Z780⟩,⟨Z967,Z1801,Z3896,Z967⟩⟩,⟨⟨Z288,(R Z1231 u120 120),(R (R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64) u176 176),(R Z4012 u60 60)⟩,⟨Z612,Z1444,(R Z2855 u120 120),Z4106⟩,⟨Z806,Z1596,Z3303,Z806⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1892 101),Z3920,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
