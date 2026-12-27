import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 12953329823) (lf 16108052592) (lf 12953329823) (lf 12953329823)) (lf 35738356162593) (lf 128108608659657)) (node (node (lf 110510650499207) (lf 3211631) (lf 110510650499207) (lf 110510650499207)) (lf 1925293) (lf 8560262142083443769540) (lf 111225344864161882050265136)) (node (node (lf 3556941843) (lf 109961363914776) (lf 3556941843) (lf 3556941843)) (lf 132503030849681) (lf 14027448521) (lf 69827243663455)) (node (node (lf 981886983952621714) (lf 139649252048936) (lf 981886983952621714) (lf 981886983952621714)) (lf 8254873627) (lf 8523603999) (lf 3277083))) (node (node (node (lf 872488965) (lf 3539273) (lf 872488965) (lf 872488965)) (lf 55528894308389) (lf 581699) (lf 9150666052578913616040)) (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (lf 11879686285) (lf 1794253) (lf 1007667)) (node (node (lf 810731505810817156) (lf 109961632350236) (lf 810731505810817156) (lf 810731505810817156)) (lf 12148170899) (lf 6241689621) (lf 9408965512754617893054)) (node (node (lf 86322065875085) (lf 125357211287616) (lf 86322065875085) (lf 86322065875085)) (lf 33538661785629) (lf 122060556337312) (lf 3326245))) (node (node (node (lf 13221798021) (lf 3490133) (lf 13221798021) (lf 13221798021)) (lf 1324080283297005574) (lf 125907571875973) (lf 132507057823949)) (node (node (lf 113811198828687) (lf 3408255) (lf 113811198828687) (lf 113811198828687)) (lf 7449468967) (lf 15906480325) (lf 17114783975)) (node (node (lf 18143619768341) (lf 15436333086) (lf 18143619768341) (lf 18143619768341)) (lf 846776247694688404) (lf 136354006106264) (lf 3416479)) (node (node (lf 86441664369572614550765582) (lf 1597547) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100905971869) (lf 130307766132901) (lf 3309867))) (node (node (node (lf 22541666164743) (lf 3277151) (lf 22541666164743) (lf 22541666164743)) (lf 10920940892388331929608) (lf 40136939708425) (lf 140203907735783)) (node (node (lf 7674638256168252833928) (lf 125353990062096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622097) (lf 16040730831) (lf 17114833147)) (node (node (lf 32437673631771) (lf 16107044899) (lf 32437673631771) (lf 32437673631771)) (lf 2039961) (lf 1810525) (lf 3522835)) (node (node (lf 35736342749201) (lf 16913072200) (lf 35736342749201) (lf 35736342749201)) (lf 140200686117051) (lf 9076843046387410583718) (lf 3391803)))) (node (node (node (node (lf 155655) (lf 3293509) (lf 155655) (lf 155655)) (node (lf 12953329821) (lf 2064619) (lf 12953329821) (lf 12953329821)) (lf 70922862469153) (lf 132506789404841)) (node (node (lf 110512261111941) (lf 3342703) (lf 110512261111941) (lf 110512261111941)) (lf 128655344124076) (lf 8560262142083443753096) (lf 132507192107217)) (node (node (lf 1677893637) (lf 15771828248) (lf 1677893637) (lf 1677893637)) (lf 132504104607917) (lf 14027448465) (lf 14093889002893577404478)) (node (node (lf 51131384569883) (lf 109963242962996) (lf 51131384569883) (lf 51131384569883)) (lf 16845873339) (lf 17114587343) (lf 3522845))) (node (node (node (lf 4630618117) (lf 3260747) (lf 4630618117) (lf 4630618117)) (lf 88255274378863047984037892) (lf 1728707) (lf 876643)) (node (node (lf 918828892453707908) (lf 3473785) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218149) (lf 1925339) (lf 2023651)) (node (node (lf 2080579607) (lf 15771861020) (lf 2080579607) (lf 2080579607)) (lf 1482805) (lf 22817570836) (lf 70926621089857)) (node (node (lf 8117414157133615939724) (lf 131954281152576) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187741) (lf 13060772240729089523746) (lf 3260711))) (node (node (node (lf 4764803079) (lf 3424599) (lf 4764803079) (lf 4764803079)) (lf 15503532199) (lf 1630279) (lf 132507057627309)) (node (node (lf 26939175854089) (lf 3539327) (lf 26939175854089) (lf 26939175854089)) (lf 16040468655) (lf 5436465223) (lf 206716776947816)) (node (node (lf 10330320810210796666888) (lf 136350046027806) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1368215) (lf 6241869851) (lf 3211529)) (node (node (lf 122606218043535) (lf 16643981379) (lf 122606218043535) (lf 122606218043535)) (lf 1564735) (lf 1062975421309026468) (lf 3522863))) (node (node (node (lf 22541666164741) (lf 3162467) (lf 22541666164741) (lf 22541666164741)) (lf 15637815465) (lf 12101424440460528091144) (lf 140203907735727)) (node (node (lf 10109040946669330530323) (lf 131951059927056) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 62125695672361) (lf 13893165199) (lf 17114816699)) (node (node (lf 10404369013426501148690) (lf 98967321215016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12148088985) (lf 16980353243) (lf 3162391)) (node (node (lf 35736342700049) (lf 15772450916) (lf 35736342700049) (lf 35736342700049)) (lf 106115691307167) (lf 66528037642341) (lf 3277117)))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 16913399920) (lf 303139) (lf 303139)) (lf 11806492703664705503264) (lf 132506789388489)) (node (node (lf 6198790635083801870468) (lf 3457393) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315267629) (lf 876621) (lf 132507057856689)) (node (node (lf 3556941829) (lf 139648178307096) (lf 3556941829) (lf 3556941829)) (lf 132504104607889) (lf 14027432081) (lf 140204578824383)) (node (node (lf 51129237020685) (lf 15772057652) (lf 51129237020685) (lf 51129237020685)) (lf 9224227824150620029082) (lf 140202699514015) (lf 3244321))) (node (node (node (lf 9463472261) (lf 3178833) (lf 9463472261) (lf 9463472261)) (lf 125906229469349) (lf 55530505183301) (lf 1925347)) (node (node (lf 9961593105863934074886) (lf 3187075) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8707709976289488437388) (lf 6241787981) (lf 2056403)) (node (node (lf 10256524826167014998022) (lf 139648446742556) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 33538661720085) (lf 188022797156374) (lf 3195139)) (node (node (lf 18144022421519) (lf 13422362691) (lf 18144022421519) (lf 18144022421519)) (lf 139100906021021) (lf 59930162520101) (lf 3408169))) (node (node (node (lf 13355786375) (lf 3359067) (lf 13355786375) (lf 13355786375)) (lf 15503515783) (lf 127007486189767) (lf 8855504637150434525356)) (node (node (lf 82209907429028706310520840) (lf 86871082516496) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 12819226767) (lf 7449731143) (lf 206716776947816)) (node (node (lf 1261025489527668744) (lf 12080021539) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1482921) (lf 12765696389844770185242) (lf 3293453)) (node (node (lf 8191210140627843104918) (lf 17046683715) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956079) (lf 131407277777095) (lf 3309875))) (node (node (node (lf 40133852274697) (lf 3375461) (lf 40133852274697) (lf 40133852274697)) (lf 876589) (lf 114912455614661) (lf 131407143362735)) (node (node (lf 10403111059) (lf 85772107743256) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 8781650092566125265038) (lf 139105000063196)) (node (node (lf 102814874558611) (lf 109962437656616) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 14832738461) (lf 3375385)) (node (node (lf 10625612834976674545680) (lf 139653278580836) (lf 10625612834976674545680) (lf 10625612834976674545680)) (lf 12819226783) (lf 66527500738601) (lf 3211583)))) (node (node (node (node (lf 1597575) (lf 3408201) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 17047715966) (lf 1351717) (lf 1351717)) (lf 12953460897) (lf 136905372803273)) (node (node (lf 42333143965709) (lf 3359091) (lf 42333143965709) (lf 42333143965709)) (lf 4094009357) (lf 745539) (lf 1085498367919390896)) (node (node (lf 86321931657349) (lf 98966515908636) (lf 86321931657349) (lf 86321931657349)) (lf 3959857203) (lf 16174948497) (lf 1148555360443678910)) (node (node (lf 85837127537679366701088780) (lf 139650057355316) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 33539064504349) (lf 14832836769) (lf 3195173))) (node (node (node (lf 11074117765) (lf 3375445) (lf 11074117765) (lf 11074117765)) (lf 810742502202318980) (lf 6778560517) (lf 62129722662957)) (node (node (lf 113809185431687) (lf 3342715) (lf 113809185431687) (lf 113809185431687)) (lf 3288719375) (lf 7315628109) (lf 1126035161941164210)) (node (node (lf 10268893319) (lf 10603749406) (lf 10268893319) (lf 10268893319)) (lf 1387141674136010772) (lf 16711885001) (lf 3293443)) (node (node (lf 52231030431767) (lf 1884227) (lf 52231030431767) (lf 52231030431767)) (lf 139101174472877) (lf 13134568226422340206660) (lf 3162411))) (node (node (node (lf 13355901063) (lf 3277149) (lf 13355901063) (lf 13355901063)) (lf 57727112224777) (lf 1035937878814244998) (lf 69826572574799)) (node (node (lf 6493974569610265067656) (lf 105562780467216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450033) (lf 7449731087) (lf 8523833435)) (node (node (lf 10805780617) (lf 13422362659) (lf 10805780617) (lf 10805780617)) (lf 1581209) (lf 14967070875) (lf 3457297)) (node (node (lf 1318945) (lf 13422649416) (lf 1318945) (lf 1318945)) (lf 11732417495893935505438) (lf 131407143297191) (lf 3424565))) (node (node (node (lf 79791760533807327459983364) (lf 3244397) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 876603) (lf 119311039013061) (lf 1974385)) (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (lf 97318524493969) (lf 62127843385361) (lf 139104060407996)) (node (node (lf 120409073901723) (lf 15771959336) (lf 120409073901723) (lf 120409073901723)) (lf 4228341811) (lf 8523604059) (lf 3490073)) (node (node (lf 88521357598865) (lf 16644882552) (lf 88521357598865) (lf 88521357598865)) (lf 9371810785588751483038) (lf 62129453998121) (lf 3408193))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 155653) (lf 155653)) (node (lf 106113677893785) (lf 16643981419) (lf 106113677893785) (lf 106113677893785)) (lf 35738221944865) (lf 128108608659625)) (node (node (lf 110511187370119) (lf 3244399) (lf 110511187370119) (lf 110511187370119)) (lf 1532079) (lf 7969930299079227113608) (lf 111225898279995991730552880)) (node (node (lf 29139004497941) (lf 125354526933016) (lf 29139004497941) (lf 29139004497941)) (lf 97318390276241) (lf 132505178595529) (lf 69827243532351)) (node (node (lf 1286173) (lf 105565196386356) (lf 1286173) (lf 1286173)) (lf 94905178124558541550665754) (lf 12913288357382577569822) (lf 3293467))) (node (node (node (lf 1409359877) (lf 3162443) (lf 1409359877) (lf 1409359877)) (lf 55528088969221) (lf 811075) (lf 1925227)) (node (node (lf 112710479126669) (lf 3408249) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 1925325) (lf 811059)) (node (node (lf 1237015) (lf 125354795368476) (lf 1237015) (lf 1237015)) (lf 1532083) (lf 22817767492) (lf 70927023808625)) (node (node (lf 103914386186389) (lf 15436611648) (lf 103914386186389) (lf 103914386186389)) (lf 11658630518499585654812) (lf 122060287901856) (lf 3162407))) (node (node (node (lf 1105927) (lf 3539285) (lf 1105927) (lf 1105927)) (lf 1324083581831888902) (lf 125907840311429) (lf 132507057823917)) (node (node (lf 927837190414786694) (lf 3441023) (lf 927837190414786694) (lf 927837190414786694)) (lf 91277957943850287122137102) (lf 15906611405) (lf 2089207)) (node (node (lf 13745439023113) (lf 10604077086) (lf 13745439023113) (lf 13745439023113)) (lf 1564851) (lf 1794139) (lf 3547567)) (node (node (lf 122606352326807) (lf 1925315) (lf 122606352326807) (lf 122606352326807)) (lf 139100905906333) (lf 1062977070778040516) (lf 3326251))) (node (node (node (lf 40133852209159) (lf 3318163) (lf 40133852209159) (lf 40133852209159)) (lf 10920940892388331913224) (lf 44535120453641) (lf 132507192058063)) (node (node (lf 1204243) (lf 15436218384) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 14027448463) (lf 16980599003)) (node (node (lf 10404368998033204142098) (lf 16643981347) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953493673) (lf 6241869853) (lf 3178773)) (node (node (lf 18143888220177) (lf 139651399532616) (lf 18143888220177) (lf 18143888220177)) (lf 12953575599) (lf 9076870068535266164902) (lf 3178813)))) (node (node (node (node (lf 548871) (lf 3342661) (lf 548871) (lf 548871)) (node (lf 10805780625) (lf 17046683755) (lf 10805780625) (lf 10805780625)) (lf 11806208975238779502624) (lf 136904835915977)) (node (node (lf 110511187435657) (lf 3375473) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 647245) (lf 132507192107185)) (node (node (lf 3556974613) (lf 131951596797976) (lf 3556974613) (lf 3556974613)) (lf 132503030833297) (lf 14027432137) (lf 14093889002893577273406)) (node (node (lf 33537319477269) (lf 125356405981236) (lf 33537319477269) (lf 33537319477269)) (lf 16845889723) (lf 14966972575) (lf 3522847))) (node (node (node (lf 2483200005) (lf 3293515) (lf 2483200005) (lf 2483200005)) (lf 88255274414894044026257412) (lf 1859779) (lf 1007723)) (node (node (lf 1171471) (lf 3506553) (lf 1171471) (lf 1171471)) (lf 12684992653) (lf 1053962173398220994) (lf 2023635)) (node (node (lf 1677910023) (lf 131951865233436) (lf 1677910023) (lf 1677910023)) (lf 33538661834789) (lf 186923151294484) (lf 1729453183866896448)) (node (node (lf 8117414155484147122316) (lf 136352327729216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472891) (lf 15504023779) (lf 3309863))) (node (node (node (lf 2617434119) (lf 3473751) (lf 2617434119) (lf 2617434119)) (lf 127004935774343) (lf 5302198343) (lf 139104127590605)) (node (node (lf 26939175837705) (lf 3342721) (lf 26939175837705) (lf 26939175837705)) (lf 12819226791) (lf 6376005711) (lf 206716776947816)) (node (node (lf 1261025489527685140) (lf 16912728094) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 2023591) (lf 8255168603) (lf 3326217)) (node (node (lf 122608365592719) (lf 16644595832) (lf 122608365592719) (lf 122608365592719)) (lf 35738356244511) (lf 1062977070777794724) (lf 3244337))) (node (node (node (lf 40133852209157) (lf 3228003) (lf 40133852209157) (lf 40133852209157)) (lf 8560081976655523119240) (lf 12101532526851584983048) (lf 132507191861423)) (node (node (lf 10134659219) (lf 136349106503696) (lf 10134659219) (lf 10134659219)) (lf 35737416605713) (lf 16040845519) (lf 16846119099)) (node (node (lf 87421711769747) (lf 105564391079976) (lf 87421711769747) (lf 87421711769747)) (lf 16711590057) (lf 14832853149) (lf 3211543)) (node (node (lf 10625473221738958618640) (lf 131956697071716) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 140200686117039) (lf 62129454227529) (lf 3309885)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 139654083887216) (lf 319523) (lf 319523)) (lf 11806492703664571285536) (lf 132506789388457)) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (lf 4094009381) (lf 647235) (lf 1085498367919587536)) (node (node (lf 83417800140907063963435012) (lf 86871887822876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7084346957107568115856) (lf 16174948553) (lf 140204578693311)) (node (node (lf 51131384569877) (lf 131953475846196) (lf 51131384569877) (lf 51131384569877)) (lf 1548349) (lf 1144036915530023070) (lf 3293473))) (node (node (node (lf 11074084997) (lf 3211601) (lf 11074084997) (lf 11074084997)) (lf 125905424130181) (lf 6778593349) (lf 2056427)) (node (node (lf 9961593105864873598982) (lf 3219847) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1433647) (lf 7315529805) (lf 2056371)) (node (node (lf 87421443301523) (lf 92369580261406) (lf 87421443301523) (lf 87421443301523)) (lf 1387141674136125476) (lf 22952001558) (lf 3227907)) (node (node (lf 52229017165847) (lf 13423370312) (lf 52229017165847) (lf 52229017165847)) (lf 106115557138605) (lf 55531981545509) (lf 3457321))) (node (node (node (lf 10134610055) (lf 3178845) (lf 10134610055) (lf 10134610055)) (lf 1035923583082487942) (lf 127007083520135) (lf 9298240007368015970476)) (node (node (lf 82209907429036952849072140) (lf 9663963152) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16040583343) (lf 5302181903) (lf 16712016089)) (node (node (lf 10268893321) (lf 12885426211) (lf 10268893321) (lf 10268893321)) (lf 1482905) (lf 14967087323) (lf 3211535)) (node (node (lf 8191210140627843104910) (lf 17047249022) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 69823350956063) (lf 131407277777063) (lf 3326259))) (node (node (node (lf 40134926016521) (lf 3391845) (lf 40134926016521) (lf 40134926016521)) (lf 483375) (lf 110514274869385) (lf 8855513644349823500462)) (node (node (lf 14161207443) (lf 86871619387416) (lf 14161207443) (lf 14161207443)) (lf 62125695639569) (lf 1712209) (lf 139105000063164)) (node (node (lf 120407060603027) (lf 125355600674856) (lf 120407060603027) (lf 120407060603027)) (lf 4228358203) (lf 16980353181) (lf 3408153)) (node (node (lf 88521357631641) (lf 1884267) (lf 88521357631641) (lf 88521357631641)) (lf 17114325167) (lf 57731139051561) (lf 3244351)))) (node (node (node (node (lf 1597587) (lf 3424585) (lf 1597587) (lf 1597587)) (lf 29140078370853) (lf 869299194305052832) (lf 132506789159081)) (node (node (lf 9887797121270329483268) (lf 3391859) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315365933) (lf 876635) (lf 1085498367650955440)) (node (node (lf 99516339658901) (lf 105563585773596) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 8855378520966094717072) (lf 1148555360443547838)) (node (node (lf 85837127663781805736280084) (lf 12885450816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977645) (lf 122060556402896) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (lf 1026915284316102788) (lf 97926681079912863791333380) (lf 13429734148749316948012)) (node (node (lf 96217938927759) (lf 3416479) (lf 96217938927759) (lf 96217938927759)) (lf 7449485359) (lf 14027432133) (lf 17114800375)) (node (node (lf 10671546515) (lf 13087522846) (lf 10671546515) (lf 10671546515)) (lf 12685058213) (lf 14564270233) (lf 3318163)) (node (node (lf 86440483642843358226989070) (lf 1884355) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 139101174472861) (lf 13134568226422340206628) (lf 3195179))) (node (node (node (lf 13356032135) (lf 3293533) (lf 13356032135) (lf 13356032135)) (lf 10920688686960707141640) (lf 1035941177349128326) (lf 69826572574767)) (node (node (lf 7674566190327676371080) (lf 9664225296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622121) (lf 100949364644900102929432590) (lf 8523833403)) (node (node (lf 7969714099905612644488) (lf 15301640227) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 2040001) (lf 14698569883) (lf 3522833)) (node (node (lf 18144022470681) (lf 15772221512) (lf 18144022470681) (lf 18144022470681)) (lf 11732696719620923932718) (lf 9076870068535266394310) (lf 3473717))) (node (node (node (lf 79791760605864921497911300) (lf 3260781) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994736881380318609442) (lf 128107668971721) (lf 70926084186161)) (node (node (lf 1677893651) (lf 105563317338136) (lf 1677893651) (lf 1677893651)) (lf 132503030849705) (lf 12396716465226540220488) (lf 2089087)) (node (node (lf 120409073868947) (lf 131952670539816) (lf 120409073868947) (lf 120409073868947)) (lf 4228341787) (lf 6376087583) (lf 3522841)) (node (node (lf 10805829785) (lf 2064614) (lf 10805829785) (lf 10805829785)) (lf 1581121) (lf 66527500509225) (lf 3440961))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 286725) (lf 286725)) (node (lf 10805813401) (lf 16644923512) (lf 10805813401) (lf 10805813401)) (lf 70922862567473) (lf 136905372803303)) (node (node (lf 110510650499205) (lf 3285391) (lf 110510650499205) (lf 110510650499205)) (lf 1925295) (lf 8560226109437932765320) (lf 111225898279994892218925104)) (node (node (lf 1946361877) (lf 15436283928) (lf 1946361877) (lf 1946361877)) (lf 132503030833321) (lf 114912858284177) (lf 69826438225983)) (node (node (lf 33537051025429) (lf 12080144436) (lf 33537051025429) (lf 33537051025429)) (lf 12819341499) (lf 17114587355) (lf 3326235))) (node (node (node (lf 2483101701) (lf 3195211) (lf 2483101701) (lf 2483101701)) (lf 55528894341157) (lf 1614019) (lf 893035)) (node (node (lf 95118293049477) (lf 3424633) (lf 95118293049477) (lf 95118293049477)) (lf 12684992677) (lf 1794255) (lf 203417839222834)) (node (node (lf 17044108140563) (lf 15436316700) (lf 17044108140563) (lf 17044108140563)) (lf 1466515) (lf 186923151294484) (lf 70927023808577)) (node (node (lf 8117288054694580748428) (lf 12885778496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11658617006051033448476) (lf 120960776274080) (lf 3211559))) (node (node (node (lf 1543577607) (lf 3359063) (lf 1543577607) (lf 1543577607)) (lf 11745435815) (lf 918844288368394372) (lf 139104396091597)) (node (node (lf 927837191354310790) (lf 3473791) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879702695) (lf 15906480269) (lf 2023655)) (node (node (lf 18143619768329) (lf 15771877406) (lf 18143619768329) (lf 18143619768329)) (lf 1466535) (lf 6376104027) (lf 3383707)) (node (node (lf 87421577519247) (lf 16107044931) (lf 87421577519247) (lf 87421577519247)) (lf 7084401006900703232156) (lf 1062977070778040484) (lf 3359023))) (node (node (node (lf 40134925950983) (lf 3342687) (lf 40134925950983) (lf 40134925950983)) (lf 11342766217) (lf 44535120437257) (lf 132507192058031)) (node (node (lf 1543675923) (lf 9664552976) (lf 1543675923) (lf 1543675923)) (lf 35737416605737) (lf 14966972615) (lf 16980598971)) (node (node (lf 10404369013426501156891) (lf 2064419) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12953493657) (lf 6241755165) (lf 3227925)) (node (node (lf 35736342732825) (lf 15436906596) (lf 35736342732825) (lf 35736342732825)) (lf 12953575583) (lf 9076870067985174806694) (lf 3195197)))) (node (node (node (node (lf 548883) (lf 3162439) (lf 548883) (lf 548883)) (node (lf 12953329817) (lf 17047576702) (lf 12953329817) (lf 12953329817)) (lf 11806492703664705601584) (lf 128108608430249)) (node (node (lf 110512261177481) (lf 3408241) (lf 110512261177481) (lf 110512261177481)) (lf 3288703013) (lf 630851) (lf 132507192074417)) (node (node (lf 1946329093) (lf 136349643374616) (lf 1946329093) (lf 1946329093)) (lf 132504104607913) (lf 132505178579145) (lf 14093889002892771967038)) (node (node (lf 51129505521685) (lf 15436513332) (lf 51129505521685) (lf 51129505521685)) (lf 12550824091) (lf 17114587295) (lf 3178785))) (node (node (node (lf 4630683653) (lf 3342667) (lf 4630683653) (lf 4630683653)) (lf 99517413531813) (lf 1613893) (lf 1941739)) (node (node (lf 25840603766799) (lf 3539321) (lf 25840603766799) (lf 25840603766799)) (lf 15906349229) (lf 1679437) (lf 2023603)) (node (node (lf 2080563219) (lf 136349911810076) (lf 2080563219) (lf 2080563219)) (lf 33538661834773) (lf 6375923735) (lf 3162371)) (node (node (lf 8117414157133615890572) (lf 16913006656) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399665309) (lf 1876069) (lf 3326247))) (node (node (node (lf 4764917767) (lf 3490135) (lf 4764917767) (lf 4764917767)) (lf 11745419399) (lf 4899528711) (lf 139104127590573)) (node (node (lf 26940249612297) (lf 83572547584016) (lf 26940249612297) (lf 26940249612297)) (lf 11745419407) (lf 7449747535) (lf 25233981561)) (node (node (lf 1261021641035644936) (lf 139648580960286) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1107989973884518550) (lf 6376087579) (lf 3178765)) (node (node (lf 7010483411371519295630) (lf 2064451) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 69823350956091) (lf 131407277777123) (lf 3227955))) (node (node (node (lf 40134925950981) (lf 3309923) (lf 40134925950981) (lf 40134925950981)) (lf 385069) (lf 12101532530700077023240) (lf 140203773452495)) (node (node (lf 10403094675) (lf 16912613392) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 14966972559) (lf 139105067049149)) (node (node (lf 102815008792731) (lf 11274838056) (lf 102815008792731) (lf 102815008792731)) (lf 12953395353) (lf 139103053766813) (lf 3277079)) (node (node (lf 10625612834976808796184) (lf 136354743648356) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 12819325087) (lf 62129454227497) (lf 3326269)))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 16913465464) (lf 417827) (lf 417827)) (lf 12953575601) (lf 136904835899593)) (node (node (lf 15944059559941) (lf 3506545) (lf 15944059559941) (lf 15944059559941)) (lf 3020201997) (lf 745551) (lf 1085498367919587504)) (node (node (lf 86321931657363) (lf 10469269532) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827497320616) (lf 14027399313) (lf 140203773386943)) (node (node (lf 51131384569869) (lf 136351522422836) (lf 51131384569869) (lf 51131384569869)) (lf 35738222026805) (lf 14967087321) (lf 3326241))) (node (node (node (lf 13221568645) (lf 3293521) (lf 13221568645) (lf 13221568645)) (lf 125906229502117) (lf 4899512325) (lf 1941613)) (node (node (lf 87420906365063) (lf 3277179) (lf 87420906365063) (lf 87420906365063)) (lf 3288719399) (lf 6241755205) (lf 1859795)) (node (node (lf 10268893331) (lf 98966650126366) (lf 10268893331) (lf 10268893331)) (lf 1387141674136125460) (lf 22951804950) (lf 3252619)) (node (node (lf 52231030448159) (lf 15301640259) (lf 52231030448159) (lf 52231030448159)) (lf 139101174472885) (lf 57731139018789) (lf 3506473))) (node (node (node (lf 11208351879) (lf 3195229) (lf 11208351879) (lf 11208351879)) (lf 1384489) (lf 127007486173319) (lf 9298226494919463764140)) (node (node (lf 82209907429036952849072136) (lf 92368640737296) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16040452239) (lf 7449862223) (lf 136905708339416)) (node (node (lf 10268876937) (lf 548899) (lf 10268876937) (lf 10268876937)) (lf 2039989) (lf 14832853203) (lf 3244303)) (node (node (lf 8191210140627843072142) (lf 125357748158536) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 69823216705567) (lf 128108608413863) (lf 3375413))) (node (node (node (lf 40134926082057) (lf 3457381) (lf 40134926082057) (lf 40134926082057)) (lf 876591) (lf 119311039013063) (lf 9372026984762365821102)) (node (node (lf 14161240211) (lf 10200834072) (lf 14161240211) (lf 14161240211)) (lf 62126769446929) (lf 62127843434569) (lf 139104999932092)) (node (node (lf 120409073885339) (lf 15436415016) (lf 120409073885339) (lf 120409073885339)) (lf 4094124059) (lf 139103053652125) (lf 3424537)) (node (node (lf 88521357631633) (lf 1925350) (lf 88521357631633) (lf 88521357631633)) (lf 17114325151) (lf 66528037642313) (lf 3350935)))) (node (node (node (node (lf 106662426886276) (lf 3457353) (lf 106662426886276) (lf 106662426886276)) (lf 55528357437477) (lf 1597507) (lf 9150666052579048063144)) (node (node (lf 9887797121271134789636) (lf 3424627) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879686309) (lf 12175328519692063703106) (lf 1085497268139327664)) (node (node (lf 99516339626117) (lf 10469531676) (lf 99516339626117) (lf 99516339626117)) (lf 11289668610479358230546) (lf 14698569875) (lf 1148555359906676926)) (node (node (lf 85837127663781805736280076) (lf 13087801408) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738221977629) (lf 999920078052524192) (lf 3260709))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (lf 1026919682631049348) (lf 125907840344261) (lf 13429720636300764741676)) (node (node (lf 113810124972175) (lf 3359103) (lf 113810124972175) (lf 113810124972175)) (lf 4228243495) (lf 15906513101) (lf 16712130791)) (node (node (lf 10671546503) (lf 109961766567966) (lf 10671546503) (lf 10671546503)) (lf 12685058197) (lf 16711884953) (lf 3326211)) (node (node (lf 86441664369572614550798358) (lf 876611) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103915996946589) (lf 13134550210374361710628) (lf 3244331))) (node (node (node (lf 7305658333200028598407) (lf 3342685) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10920940892388331929636) (lf 1646665) (lf 13503521126143666798638)) (node (node (lf 7674638256168252850316) (lf 13087408144) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 26941189333009) (lf 14027448519) (lf 8255135803)) (node (node (lf 1269787) (lf 1884195) (lf 1269787) (lf 1269787)) (lf 1384601) (lf 16846119067) (lf 3358995)) (node (node (lf 35736342749213) (lf 131954818023496) (lf 35736342749213) (lf 35736342749213)) (lf 12953575611) (lf 9076870068535266394278) (lf 3506485))) (node (node (node (lf 79791760605869319544422404) (lf 3309933) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1433773) (lf 128107132035209) (lf 111225898279995991999184976)) (node (node (lf 29139004465171) (lf 10201096216) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783057) (lf 12396576851988690042896) (lf 70927023726687)) (node (node (lf 981871590655615122) (lf 136350717116456) (lf 981871590655615122) (lf 981871590655615122)) (lf 8254906427) (lf 8523604047) (lf 3195163)) (node (node (lf 106113677910161) (lf 17047535742) (lf 106113677910161) (lf 106113677910161)) (lf 35738356260913) (lf 132506789404901) (lf 3506497))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 548869) (lf 548869)) (node (lf 10805813393) (lf 2064491) (lf 10805813393) (lf 10805813393)) (lf 70922862567457) (lf 132506789404873)) (node (node (lf 110511187370117) (lf 3309935) (lf 110511187370117) (lf 110511187370117)) (lf 1925307) (lf 8560262142083443769480) (lf 132507192107241)) (node (node (lf 29138736029701) (lf 10201423896) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766673) (lf 16174948559) (lf 14093889002893577404510)) (node (node (lf 51129237069845) (lf 13087703092) (lf 51129237069845) (lf 51129237069845)) (lf 12685107355) (lf 14967070879) (lf 3440925))) (node (node (node (lf 4630585349) (lf 3244363) (lf 4630585349) (lf 4630585349)) (lf 55528894275589) (lf 1630403) (lf 909419)) (node (node (lf 918828891648401540) (lf 3449251) (lf 918828891648401540) (lf 918828891648401540)) (lf 11611185293) (lf 1925327) (lf 2056439)) (node (node (lf 1677910035) (lf 10469859356) (lf 1677910035) (lf 1677910035)) (lf 12550824083) (lf 22817767444) (lf 70927023743041)) (node (node (lf 8117414157133615939732) (lf 15772155968) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187765) (lf 1859683) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3408215) (lf 2617319431) (lf 2617319431)) (lf 127005338443943) (lf 1026932878448541828) (lf 139104396091565)) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 1695823) (lf 2039929)) (node (node (lf 18143619751945) (lf 131951999451166) (lf 18143619751945) (lf 18143619751945)) (lf 1564839) (lf 8255152219) (lf 3178761)) (node (node (lf 122606218076311) (lf 16107724912) (lf 122606218076311) (lf 122606218076311)) (lf 9298023808194401697964) (lf 1044961022799544484) (lf 3457327))) (node (node (node (lf 13745036271621) (lf 3514795) (lf 13745036271621) (lf 13745036271621)) (lf 15637749927) (lf 12101532530700077023300) (lf 140203907735759)) (node (node (lf 3422740499) (lf 15771762704) (lf 3422740499) (lf 3422740499)) (lf 26941055115281) (lf 16040714439) (lf 17114816731)) (node (node (lf 10404369013426366930962) (lf 17046683683) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16711688373) (lf 1567303803656044572) (lf 3326229)) (node (node (lf 35736342732817) (lf 15301697636) (lf 35736342732817) (lf 35736342732817)) (lf 17114341567) (lf 1908841) (lf 3244349)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211591) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7084274890716363292816) (lf 136355548954736) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11806492703664705601568) (lf 136905372803301)) (node (node (lf 110512261243017) (lf 3441009) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 745549) (lf 132507057856721)) (node (node (lf 3557007381) (lf 16912678936) (lf 3557007381) (lf 3557007381)) (lf 132503030800529) (lf 16174948557) (lf 14093884496544365527102)) (node (node (lf 51131384602653) (lf 12080472116) (lf 51131384602653) (lf 51131384602653)) (lf 16845856923) (lf 140202699612319) (lf 3211553))) (node (node (node (lf 4630814725) (lf 3359055) (lf 4630814725) (lf 4630814725)) (lf 125905692598437) (lf 5167980613) (lf 1958123)) (node (node (lf 25840603750407) (lf 3162491) (lf 25840603750407) (lf 25840603750407)) (lf 15906218125) (lf 5436448837) (lf 2056419)) (node (node (lf 2080563207) (lf 16912711708) (lf 2080563207) (lf 2080563207)) (lf 29140480991253) (lf 22952001606) (lf 3187075)) (node (node (lf 1302559) (lf 139650862661696) (lf 1302559) (lf 1302559)) (lf 139100906021045) (lf 59930162520133) (lf 3375401))) (node (node (node (lf 4765048839) (lf 3539287) (lf 4765048839) (lf 4765048839)) (lf 15503581351) (lf 12027628456416746422278) (lf 139104127393965)) (node (node (lf 82209907356971112272592904) (lf 85771570872336) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 16040452263) (lf 6375989319) (lf 25233924200)) (node (node (lf 1261025489527685128) (lf 11274616867) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1581237) (lf 8255135771) (lf 3244301)) (node (node (lf 8191075032088930599054) (lf 2064579) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738356146207) (lf 135805726957799) (lf 3277107))) (node (node (node (lf 22541666230281) (lf 3342691) (lf 22541666230281) (lf 22541666230281)) (lf 483373) (lf 12101532530700077006856) (lf 140203773452463)) (node (node (lf 14161191059) (lf 139647641436176) (lf 14161191059) (lf 14161191059)) (lf 35737416572945) (lf 16040714383) (lf 139104127525053)) (node (node (lf 120407194837147) (lf 13087604776) (lf 120407194837147) (lf 120407194837147)) (lf 1116998272785121432) (lf 16980353229) (lf 3293463)) (node (node (lf 10625612834976808796176) (lf 16913301604) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 17114325179) (lf 66527500738633) (lf 3162431)))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (node (lf 811043) (lf 139654620758136) (lf 811043) (lf 811043)) (lf 12953559217) (lf 128108474212521)) (node (node (lf 24740957921293) (lf 3539313) (lf 24740957921293) (lf 24740957921293)) (lf 7315234853) (lf 876623) (lf 8892402629997261095088)) (node (node (lf 99516339626131) (lf 92369446043676) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 132505178546321) (lf 1148555360443678942)) (node (node (lf 85835946946058649289785356) (lf 16912908340) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738222026781) (lf 14832836817) (lf 3178789))) (node (node (node (lf 10000375941) (lf 3342673) (lf 10000375941) (lf 10000375941)) (lf 125906229436549) (lf 6778626117) (lf 62129722662989)) (node (node (lf 96216999387271) (lf 3309947) (lf 96216999387271) (lf 96216999387271)) (lf 4228259887) (lf 7315497029) (lf 1859763)) (node (node (lf 10671562903) (lf 105563719991326) (lf 10671562903) (lf 10671562903)) (lf 1387137825643986964) (lf 188022797156374) (lf 3260675)) (node (node (lf 34636696870935) (lf 15302418532) (lf 34636696870935) (lf 34636696870935)) (lf 106115557073053) (lf 59930162274341) (lf 3522857))) (node (node (node (lf 13355835527) (lf 3244381) (lf 13355835527) (lf 13355835527)) (lf 26940786647049) (lf 927851487757353094) (lf 1957999)) (node (node (lf 82209907429036952849055752) (lf 98965710602256) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8781505959783715618958) (lf 6375989263) (lf 2056315)) (node (node (lf 14563877013) (lf 1597475) (lf 14563877013) (lf 14563877013)) (lf 1581225) (lf 14967070931) (lf 3293455)) (node (node (lf 8191210140077751713934) (lf 15436677192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 69823216607263) (lf 135805726941383) (lf 3391797))) (node (node (node (lf 79790579942186610048679940) (lf 3178861) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 483363) (lf 128107668906183) (lf 9372022478413690945710)) (node (node (lf 7748434236364146507923) (lf 92369177608216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 91882494649641645491191824) (lf 62127843418185) (lf 1139548160517701820)) (node (node (lf 102815008776339) (lf 11275165736) (lf 102815008776339) (lf 102815008776339)) (lf 8254890043) (lf 1826911) (lf 3473689)) (node (node (lf 10805829789) (lf 16108011632) (lf 10805829789) (lf 10805829789)) (lf 140200551768223) (lf 66528037642281) (lf 3375425)))) (node (node (node (node (lf 1089541) (lf 3490121) (lf 1089541) (lf 1089541)) (lf 29139809902597) (lf 565315) (lf 9150666052579047833768)) (node (node (lf 86321394720901) (lf 3252619) (lf 86321394720901) (lf 86321394720901)) (lf 12685025453) (lf 1695949) (lf 1007715)) (node (node (lf 702645114753925252) (lf 13087506460) (lf 702645114753925252) (lf 702645114753925252)) (lf 1482931) (lf 119860928987282) (lf 1148553160883421374)) (node (node (lf 85837127663781805736230924) (lf 109964048269376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221912093) (lf 122060556402848) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3473749) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 112713432342661) (lf 139104396091621)) (node (node (lf 96217938911367) (lf 3383707) (lf 96217938911367) (lf 96217938911367)) (lf 3154436111) (lf 14832738501) (lf 2040055)) (node (node (lf 1253401) (lf 125354929586206) (lf 1253401) (lf 1253401)) (lf 12148056213) (lf 136903761928345) (lf 3350935)) (node (node (lf 86441664369572614550798350) (lf 1925187) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139100905971885) (lf 13134568226422339960868) (lf 3260715))) (node (node (node (lf 1122313) (lf 3211615) (lf 1122313) (lf 1122313)) (lf 10920940888539839889416) (lf 44535120453701) (lf 13503584176538449985582)) (node (node (lf 7674638256168252850312) (lf 109960827043856) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695688745) (lf 14966989007) (lf 13946306040904549089338)) (node (node (lf 17044376608787) (lf 1925155) (lf 17044376608787) (lf 17044376608787)) (lf 2039977) (lf 9224371956933029675162) (lf 3490067)) (node (node (lf 35736342749209) (lf 136352864600136) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405471) (lf 8781695141208057757862) (lf 3522869))) (node (node (node (lf 84122371432583) (lf 3342701) (lf 84122371432583) (lf 84122371432583)) (lf 1532077) (lf 128107668906121) (lf 111225898279995991999184944)) (node (node (lf 1946329107) (lf 13087473688) (lf 1946329107) (lf 1946329107)) (lf 132504104607919) (lf 12396716465226540220432) (lf 70927023595583)) (node (node (lf 981886983818403986) (lf 16912810024) (lf 981886983818403986) (lf 981886983818403986)) (lf 3959840795) (lf 6375989279) (lf 3244315)) (node (node (lf 10805829777) (lf 16107044971) (lf 10805829777) (lf 10805829777)) (lf 35738356260897) (lf 136904835916005) (lf 3522881))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2236fc62b0dbd 0x21ca1f0c3e107d6 0x21ce44683eb9176 0x1dc43a288450a61) (w 0x42c19a4a1b829e 0x287e45f8844943b 0x288635686b70bb9 0x1c5a511c6c30e2d)) (q (w 0x1dc2512c6ab0d62 0x28a62998a27943e 0x28ae2c585870955 0x22f2516c6e10de1) (w 0xc8c0bf4a2f917e 0x22143d44a31864a 0x265c51689988f53 0x265c31f898a9467))) (q (q (w 0x8044a54a359326 0xd944b54a37935a 0xfa4144436986d2 0x14ec4ef43df87be) (w 0x14e44804a398a7a 0x1bd251dca39121a 0x22fc41c4a3d8dc2 0x8044d54845908a)) (q (w 0x21142974a3f9292 0x290e45d87f89483 0x12743a988b31049 0x1e00380010166) (w 0x166a3a9c88510f5 0xed451e487b8a26 0x14bc4228528948b 0x1d1444c86a4948f)))) (q (q (q (w 0x2266392870a8e8b 0x292637083bf0de9 0x20ea3ecc8a70fb1 0x18544864a4b9176) (w 0x25aa526c9011206 0x23ea527c35906ba 0x293c47b8a5186ae 0x290e52187d694a7)) (q (w 0x14ac3c388a71079 0xd8c47d452b833e 0x267a3c3c36911ee 0x14ec4f1483d8a76) (w 0x295e37086f294ab 0x8b411889e90511 0x296645f87f6845b 0x4c23bec8b30ef9))) (q (q (w 0x1f6419c4a5b8ed6 0x73a3ecc40b0ff6 0x144c2d241f383e6 0x297e45f888a94bb) (w 0x1dba530c63f0df1 0xaa4144473b8e76 0x260c1b689688edf 0x22ec446436986d2)) (q (w 0x1f04431882a94c7 0xa22532c27b093a 0x134c2974a678cd2 0x29ae334869494d3) (w 0x1bd2536c3b50de9 0x65c2b08a6f8726 0x1cfc3e14a718332 0x1a8c2de47c384f6))))) (q (q (q (q (w 0x29d61e086f494e7 0x104253bc6e50511 0xd744b44a798792 0xd7448b4a7b86a6) (w 0x29fe45d87d694fb 0x25da4e5c9cb0039 0x191437c4a8186ba 0x219c3ee4a838aea)) (q (w 0x2a1e19b8a859082 0x224c41f4a898a52 0x2a2e2de852910ea 0x2a3648585e91205) (w 0x22f21f7c3ef0511 0x290c2094a5994b2 0x21064338840951f 0x1be2548c20d1305))) (q (q (w 0x229c4524a938c6a 0x2a5e3658a958ff6 0x292c4514a998822 0x1b3454ec5291537) (w 0x2a8631f8694953f 0x16923e0c7c104f5 0x297c45e4aa38ac2 0x297e2b98a74917b)) (q (w 0x12aa552c4c10d25 0x16942728553097e 0xc1434e4aa78b46 0x24ec00e4aa98c8e) (w 0xbc454783389277 0x22c0ad4a8f8442 0xd841aa88f89557 0x2abe45d87b0955b)))) (q (q (q (w 0x230c424c8a71091 0x2ace37087169563 0x1cca55ac0731199 0x2ade00787bd113e) (w 0x170c2e382a90ca5 0xebc1df82889573 0x2af644f88269577 0x2afe41d88bb1031)) (q (w 0x1712560c64b0b85 0x28c06d4ac38c96 0xec41e18288958b 0x1cf639f873c958f) (w 0x148a39fc32101ed 0xa22564c7411076 0xc8c35c4acb854a 0x2b3e21685c2959b))) (q (q (w 0x219c4264ad18a46 0x2b4e07a81a6909b 0x17b456ac22104b9 0x2b661278ac695af) (w 0x2b6e4d08433133d 0x2b7619a8a43081d 0x1a5426e86490955 0x1a4a324c4270d36)) (q (w 0x195456fc69b0546 0x1ba414446558d26 0x207e433881e95c3 0x1d0c3bd4ae38f6a) (w 0x148a572c1510ef7 0x41448c4ae78866 0x1cd4399800e95d3 0x1cd63b981508e67)))))) (q (q (q (q (q (w 0x149a557caaf1075 0xb1420d4aeb9076 0x17cc2354aed8596 0x2bc60b681d095df) (w 0x262a577c07515dd 0x1eda579c9890866 0x91c14447b78e86 0x1d0e3a187de95eb)) (q (w 0x2baa3efcab704f5 0x10b42e34ab78216 0x9ea57cc21915ef 0x209c24e47bd8f7a) (w 0xe9e1d38288904f 0xeb61de83ad0511 0x1dca448c8931121 0x20623ebc7d71176))) (q (q (w 0xbc456b4afb87d6 0x2bfe085833695fb 0x2ba240ec8931039 0x2afc2944ae98216) (w 0x2c0e04f81ac9603 0x14a2582c64d0b89 0x1c2a583c5c7085a 0x292c3b94b098d42)) (q (w 0x2c360a885291617 0x1cb6397872d001d 0x1f52397c74115d5 0x224c3d94741943e) (w 0x1c62587c77715d7 0x48c2984b1187ce 0x2c4e3a18afe8a63 0x52a570c63315c1)))) (q (q (q (w 0x48c58ac5271616 0x84410a8afe962f 0x2c6e21685229633 0x86411085c71341) (w 0x2c7e0b784aa963b 0x1dd63fd88a70ee9 0xc8c1c847fb8296 0x2c8e37087189643)) (q (w 0x97a083c10702a1 0x752592c2210be6 0x2b8c5924b278246 0x25aa571c07515de) (w 0x5c41fc4b258492 0xe3435c417182d6 0xe1c1e3438d871e 0xf1e16680c2871f))) (q (q (w 0x1b521d3c3b3074d 0x14e422b43b38a7a 0x2ca638f84e50daa 0x2cae2b081d90b41) (w 0x2ca2596c5390da9 0x16c21386bd068e 0x1b52594c5d90baa 0x10cc5714b2f8d7a)) (q (w 0x1a4c31f8a1895c7 0x2adc59581509663 0x1ec444988bb0eee 0xbc42fc82610f66) (w 0x2b8c4f88b311426 0x139426e810b00ea 0x1b5429c845713c6 0xd544cc835b135e))))) (q (q (q (q (w 0x2ca448882491302 0x112435e823f0766 0x17642ea805b084e 0x7442748b1e8767) (w 0x13a62138a2b03aa 0x1c2a2eac7fb0825 0x16ea3d9c58107a6 0x3123fdc3370d46)) (q (w 0x2c3c0a84a2b859a 0x2ade03a85f904c2 0x2b8e2fc807504c1 0x52245ec8bd0d05) (w 0x16ac2f041499616 0xa2258fc6bd0bfe 0x2afc2374b298cde 0x4140a48528957f))) (q (q (w 0x10cc294414983b6 0x1a642e9869c9657 0x14cc42285269663 0x1d403788de908b) (w 0xed450483a69667 0xea41db8288874f 0xede33089928753 0x172259ac58d0e35)) (q (w 0x2b6c2944b37885a 0x2cee27386749673 0x116259ec5ab0bb9 0x223a22cc4270a72) (w 0x222c341488f914e 0x2d06439867e967f 0x2d0e2b7850b0b49 0x2d1622e8af30a51)))) (q (q (q (w 0x2d1e50c85811295 0x206a43ac89310e9 0x2ec16b481b911e 0x2d2e50f88a09693) (w 0xe425a6c6c90a66 0x2ac42994b4f82da 0x2d4632b85da9563 0x1b2454dca9b0a4d)) (q (w 0x2d562fd89d696a7 0x28225abc63f0de5 0xa9c0704b598de6 0x15dc423852e96b7) (w 0x2d7e2c08b4c96bb 0x11ba5b0c6c10bc1 0x12f42d24b6389f2 0x2d9e289869a96cb))) (q (q (w 0x1cf40074b698c22 0x2dae039846e8e7b 0x48c09b8b5f1289 0x17dc2f889ea96bf) (w 0x4dc5a38b4c96db 0x2ec0ea4b6f8246 0xfbe1f983ee96e3 0x11b25b9ca590e19)) (q (w 0x298c41d481b9036 0x223e44788a49077 0x23a2452cb0108d5 0x1ae2531c2f105de) (w 0x20043ff4b018712 0x160455887b28fff 0x2334179890a9563 0x2dde05e84f096eb))))))) (q (q (q (q (q (q (w 0x121a5bccae10e31 0x1ae25bdc5130c0e 0x10f42e14b7d81de 0xeac1444b7f8c82) (w 0x11245a84b818772 0x2e0e32b85e496a3 0x2dea3c5c8010f15 0x2a542084b7b88a6)) (q (w 0x19a45704b858d9a 0x12aa5c3c71f0e36 0x2af44024b899376 0x284a55ec43b093a) (w 0x28425c5c7250e52 0x17dc4ee4b8d8e52 0x1abc2e44b8f8bf6 0x1c8c50c4b918de2))) (q (q (w 0x1c74353871e9727 0x278421989ee8e3b 0xe4153823a8e3f 0x28ae02a8a2a972b) (w 0x19da1e3c055078d 0x109c22d46778c5e 0x19ce317867288b7 0x147a22bc42708ad)) (q (w 0x109422344298852 0x11162128444888f 0x194228fc62f0ce9 0x18b432946518c5a) (w 0x19d63178b3a8ca7 0x18ea31ec6250c79 0x84c120463b8c4a 0x90e10982428483)))) (q (q (q (w 0x10ea18ec2150639 0x1084227443b883e 0x197e313865e889f 0x16a232ec6270cb9) (w 0x84411445a98c52 0x8ae108822a8453 0x1922553c425154d 0x7dc27446498502)) (q (w 0x29a62be8a6889d3 0x3a39cc739001d 0x1cdc00747318e62 0x1cde3ae80e8801f) (w 0x3a23aec75f01d1 0x1ee413d40e98ec2 0x1d863dd827a8ebf 0xb0a13dc7bf04f5))) (q (q (w 0x1f1c16147b98f8a 0xb0e3e482c28f77 0xc723dfc7cd0639 0x1f4418e47c58f9e) (w 0xc763e9831c8f8f 0x12721c1c7e10705 0x209424e47c99046 0x1f3e414849c8f9b)) (q (w 0x12723e8c82b0939 0x20bc26d449d905a 0x1546428855089b7 0x16a23e9c86b0b51) (w 0x21b42d447e190de 0x16a643485a89047 0x1a92412c89b0d49 0x22d436f46a5913a))))) (q (q (q (q (w 0x20ae45c86de9053 0x1b7a416c8b70dbd 0x22fc39b46df915e 0x1ee645f87b88e6f) (w 0x154226dc8bf09b5 0x22ec1c14551917e 0x209645d88248707 0x1eea3acc8930eb1)) (q (w 0x229c35247bb9126 0x1de643387788d4b 0x1e223aec8670eb9 0x20043ad47899002) (w 0x3a640080e88eb7 0x1fba161c8010585 0x22c43b447ef9162 0x1e8e45887a28ed3))) (q (q (w 0x1d7a400c8b11019 0x22c43e4475f9162 0x16a645885a88f93 0x1e6236fc8b10dbd) (w 0x22cc3f247999166 0x203645988548fcb 0x1d82398c8b30e61 0x22cc3e647619166)) (q (w 0x1d9644f87648f9b 0x1e9a3cdc89f0f35 0x227c40247a7913e 0x204644f8810900b) (w 0x1f4a3dfc89f0f7d 0x22143ce47d3913e 0x201e44288068f3b 0x9ea007c885001d)))) (q (q (q (w 0x22143e7427b910a 0x1d4643187508f9f 0x1e0a3abc8630ead 0x218c3c9478390c6) (w 0x202643188088f27 0x20d2409c8631025 0x218c42d482f90c6 0x1ce64318738906b)) (q (w 0x1e823e8c8630fa1 0x1fd43c247a18fea 0x1eb63fa87ac8f0b 0x1d9a3a5c7f50e95) (w 0x1fd43f647678fea 0x1e563fa87948fdb 0x7218ec7f50639 0x109400e47f59386))) (q (q (w 0x21464ab801c884b 0x7242ac9c10039 0x109c00e441d883a 0x10ae215801c884f) (w 0x7242dc96f0039 0x26cc00e4863936e 0x21a64ce801c90cf 0x72435c9cf0039)) (q (w 0x271c00e486d93a6 0x22164dd801c90df 0x72449c8ff0039 0x237400e489b930e) (w 0x7648f801c913b 0x12aa00dc01b0955 0x642554015802a 0x12ae10b87e08033)))))) (q (q (q (q (q (w 0x16a23f0c2171045 0x85c3e945a9842e 0x1fee11087fa8fa7 0x16fa411ca970825) (w 0x29cc199489f8442 0xf4c54c48a78442 0x20c5bd48af8e4a 0x22ce1ce892e9163)) (q (w 0x22d62fd85f113a9 0x1f7e18d83190fbd 0x22de19c8335043e 0x229e53f83eb114d) (w 0x5400c801b1395 0x110424448b9940a 0x109245dc6110a26 0x272a45fc139026a))) (q (q (w 0x178209ac139026a 0x237612481398d8a 0x1a7437283050789 0x184c31f86f90de2) (w 0x16142c4801891ff 0x194415686f4923f 0x25be54a840e92af 0x261e39283d30d9a)) (q (w 0x1b3a4cec39d1045 0x26de08789b3953a 0x121a4b7c96f0d95 0x261a4ddc5130c36) (w 0x15ec3e84987873a 0x10cc4f149c18afe 0xbd454c49c393e2 0x17a44c549c78e52)))) (q (q (q (w 0x17a450949cf9326 0x17bc4f849d393e2 0x17bc49e4a7393c6 0x17d44ea4a95927e) (w 0x1c9450c4a978bd2 0x27bc2f48a109533 0x2cee2f489f6953b 0x262a4abc9570de1)) (q (w 0x27825bdc9890bde 0x14aa5cbc9ef0bde 0x1cda04ac439012a 0x1a1239bc31b02be) (w 0x17d427c86c9111e 0x198412485dc911f 0x2e6636186130b56 0x2e6e3ed88750b75))) (q (q (w 0x1b5c2f286570e11 0x2e540d64b9d8d5e 0x2e860828524973f 0x14960a88b0b0a49) (w 0x29da5d1ca4b0a51 0x29de37c86f50546 0xa225d2c6e10e35 0x19fa17ec30705fa)) (q (w 0x9725d3c6250c4e 0x225a5d4c2130422 0xbf44754bab8ef6 0x21f431e42fd940a) (w 0x3e42944bad8fa2 0x17dc2f689ec975f 0x2ece121825c9763 0x15845494bb58b66))))) (q (q (q (q (w 0xf941f3894c9527 0x3ec092814a976f 0x2ee631c867e824b 0x9ee1d2827b0fd1) (w 0x5400c801b10d1 0x2eee2db86848fd3 0x2ef603a843308dd 0x283400a801910d9)) (q (w 0x27c04280e0977f 0x2f0e2b085269783 0x1c2a5e2c6db07b1 0x16ec4ad43d587aa) (w 0x1c225e3c211042e 0x148a5e4c2b70576 0xaec3864bcb883e 0x189c3844bcd856e))) (q (q (w 0xc7c1a04bcf8c56 0x1f2443b863a97a3 0xfc45a448778c4a 0x2f4e1fa8ba49693) (w 0x2f56210841f15dd 0x2aea5ebc6290b75 0x2f425ecc62f059e 0x4240a84bdb8432)) (q (w 0x1dec4564bdd80d2 0x2f86330869a97bf 0xd025f1c07504bd 0x12e42df4be59576) (w 0x3ec3994be7896a 0xf643844be9904e 0x2fb6050828897d7 0x1bd25f7c64707bd)))) (q (q (q (w 0x2fce1a08bf18d66 0x189c3834bf5876a 0x1b6c44c4bf78c56 0x12e42dc4bf9879a) (w 0x2ff603a846c97f7 0x10925ebc62517ad 0x1d40a84bff8082 0x300e127834c9803)) (q (w 0x5400d801910c5 0x88c0348262980b 0x2bac45486d0980f 0x54458782629813) (w 0x302e40f88aa961f 0x1c2a606cb9f17a1 0x26c0ce4c0f8792 0x1fa64d387e89823))) (q (q (w 0x2b22609c2190b7d 0xf3c2084ac9895e 0x189431485b8982b 0x306636d8708982f) (w 0x295a333c6671565 0xd3260dc3bf0c8e 0x222432e4c1d847e 0x106c5f7869c983f)) (q (w 0xb6c17287c097df 0x308e1e08bd09843 0x3096332824f0bb9 0x1b8460d83ef0e35) (w 0x30a63ba8150984f 0x1bda5b9cb730821 0xf845bc4c2b8dca 0x22e2616c30905fe)))))))) (q (q (q (q (q (q (q (w 0x7f45f74c2f8dc6 0xa225f7c3110a2e 0x1b942f085db059e 0x1be437a86470d5e) (w 0x140c28688b89863 0x30d654188b89867 0x178a61bc6e50de5 0x30a42084c398cca)) (q (w 0x30f600c8bfe9877 0x2efe506801b177d 0x30fe51786570e19 0xbfe18482ff0511) (w 0x18bc31987171419 0x310e60d83e09883 0x280400d801910dd 0x121c01a8480988b))) (q (q (w 0x31262238480988f 0x120a625c2d30ce5 0x1aec36a4c4d888e 0xc861908340989f) (w 0x147a243c449090d 0xb8460a4c5189c2 0x314e05e88b8982b 0x38405a809f10d1)) (q (w 0x119c4d84c5581be 0x37262bc421083e 0x104a62cc0df0062 0x228c3664c5b85d6) (w 0x176c1d985dc98bb 0x115a1d9c6bb0df6 0x318602c8c5f89ca 0x4c2631c0f30851)))) (q (q (q (w 0x2a2632c00f0eda 0x319e06e80df0062 0x14042d14c698176 0x14c0624c6b8b16) (w 0x1b0c591405389da 0x31be31f86f098db 0x14ba447c2f5111d 0x19846164c718aee)) (q (w 0x10cc2354c2d8d82 0x31d600a885a98e7 0x31de4b985e912f5 0x16c16785d904a5) (w 0x6c00c8c7498f3 0x1cb4401843a98f7 0x31fe05080e098fb 0x1c6a640c64d0ded))) (q (q (w 0x17d44bd4c838aee 0x321e2d585c4990b 0x32262ff85ab0b85 0x322e09d813d10b5) (w 0x2c7a646c11710b5 0x10cc5d04c8f84a2 0x324632c87069743 0x14cc093812b0e79)) (q (w 0x29a426d4c93893a 0x136e50f86590896 0x2a2a534c6bb1749 0x5740cd4c958866) (w 0x326650f8534992f 0x1bca64dc5130d39 0xbd43414c9d9576 0x323608e8c8c993f))))) (q (q (q (q (w 0x70e0e181c70349 0x149a650c5130b45 0x1c446d4ca38a8a 0x1084279851908d2) (w 0x2d2c3664469883e 0x22840a18c989697 0x107c21086cd153e 0x107c0858a9e9933)) (q (w 0x329e2d586b8994b 0x52a654c20d0b3d 0x13cc2d04cab8206 0x32be0858528995b) (w 0x752658ca850669 0x22843674cb385aa 0x168265bca1f196b 0x144c4d84cb98a32))) (q (q (w 0x32f611b83409977 0x19b465fc4510bb5 0x17c42de4cc18d82 0x1b0433087169987) (w 0x331e280859c998b 0x1072664c5070029 0x752665c01b002a 0xcd2666c5a309c6)) (q (w 0x17ec2354ccf821e 0x330a668c41f0842 0x330e211841f0442 0x1be2669c2a90471) (w 0x228c3674cd58776 0x312266cc3eb19af 0xee43794c49988e 0x32ea66dc64d0dc2)))) (q (q (q (w 0x1b8452f446988d2 0x6b4018815a9977 0xfdc59a40318232 0x52a1fbc6bb0dc2) (w 0x7e45554a27944e 0x1d143ea833483f3 0x14de513853699bb 0x167a513c5ff165d)) (q (w 0x107c6574cdf83ee 0x33862b08bca995f 0x1c6a671c33b0b89 0x312e35d87171896) (w 0x5fa672c0f9153d 0x56a673c6e50aba 0x2612672c41f19ca 0x79c5c24ce9994a))) (q (q (w 0x16ac1258b6099d7 0x2d9437c424b88a6 0x1b3c6058cd096c3 0x144c2d04c0b8bf6) (w 0x4140378b0c99a3 0x7dc0ff891d11b6 0x31ba586c1d9083e 0xdc41444ced8dc2)) (q (w 0x332e00c8cca99df 0x1a4a61bc63f186d 0x33ce31f8cf18cc2 0x22ea665c9bf1995) (w 0x3e40ad48bb810e 0x33de2d585c699eb 0x335a67cc58b0b39 0x32c42944cd79496)))))) (q (q (q (q (q (w 0x33ee0fd85929963 0x53267ec2f10d05 0xf045304cff9616 0x340e10c85ca9a03) (w 0x1ad42e38cd30b85 0x6e40d9840a99a7 0x14d429789390662 0x287c0b582630a52)) (q (w 0x24743ff87b71496 0x26dc45688a31142 0x341620f84210d9e 0x15dc683c5130b39) (w 0x287c291852f0ac2 0x108445188a11496 0x144c6794d09883e 0x1b3439289d1139a))) (q (q (w 0x17dc4e289b91a12 0xc9466980f71a0a 0x20c46d841d05de 0x302c4d8808b010e) (w 0x17c0aa815902a6 0xd744b683591336 0xd844e48353130a 0x556289848882a7)) (q (w 0x17dc2fd89c51362 0x81448e41598d9e 0x3e4087812302b6 0x292c50f85290a6a) (w 0x10840ac88a31142 0x27244b68153083e 0xd4c1b0835d130a 0x5665a5853482a7)))) (q (q (q (w 0x32dc29a4cf38246 0x29e653c834c9a0b 0x1672684c3c90819 0x17c60589b108fa) (w 0x3e42bb820502b6 0x2f2c294852f0ac2 0x26dc5258a1f123a 0x108436788a31142)) (q (w 0x25b40a985e7083e 0x27241a9898506ba 0x1084682447d86c2 0x272423e81231a0b) (w 0x54e0a985e706c2 0x15dc279820b0b41 0x14bc62b88db0ac2 0x287c40f80731796))) (q (q (w 0x22844558c0b1496 0x25b42fd86cf1146 0x108429d89b106ba 0xd844e4415382a6) (w 0x23c244415382a6 0x27144d8896d0a26 0x26d42f485ef0be2 0x179c1b089c902a6)) (q (w 0x302e66c8cc288fb 0x54c4da835d12da 0x11f41b089c918af 0x26c42f78c5688fb) (w 0xd844e4847d0a76 0x26120a9c153136a 0xcd20a9c15306a6 0x7744c3447d862e))))) (q (q (q (q (w 0x315e2c0852e930f 0x1b0c2108c711749 0x3366177840a9987 0x25b41b08c0b1391) (w 0x302e1a9898506ba 0x332c333c5890ccd 0x1b84378856f0ad2 0x27344e8863f0d86)) (q (w 0x266c3948725138a 0x342e1b089c906b2 0x341429785810261 0x18fc37886e113a2) (w 0x4fc006800b0842 0x148c2b088a1143e 0x342c36888a31496 0x26d420f83611392))) (q (q (w 0xdf4206400d9816 0xcbc198875f104a 0x2554121825d0436 0x266c211800b137a) (w 0x1ffc1ae896d06b2 0x292c29488ad0f6e 0xd844e486d11146 0x1e8c1a98985083e)) (q (w 0x196c31e867e8017 0x302c246800b04da 0x272436888a91122 0xd744b682f106c2) (w 0xfba005c3591336 0x274451e8cc30786 0x1d4c00689c50016 0x159c42988590ed2)))) (q (q (q (w 0x126424689bf139a 0x148c2b088a1143e 0x292c294810f123a 0x26d468586d11146) (w 0x107c1b089c91816 0x90a005c353130a 0xa9c11c400d8f4e 0x14740b980f6891b)) (q (w 0x11cc2ed86631996 0x94420e811502b6 0x17dc4e285e7068a 0x26e42d586c5087a) (w 0x17ec4d88441117e 0x25b400585f1136a 0x54c1b089c906ba 0x27443928ce482e7))) (q (q (w 0x17742f0866108e6 0x27142f383591336 0x26e42d586c50bee 0x17ec4d88441117e) (w 0x25b400585f1136a 0x54c1b089c906ba 0x43c48e820502e6 0xd4c4c2841f153e)) (q (w 0x2c2f889b51a16 0xd844e4835d12da 0x2c2fd89b10a76 0xd841ae89c912da) (w 0x13fc41787aa8017 0x2c65288fc82a7 0x1b0c1fa834c82e7 0x6b405088da8ea7))))))) (q (q (q (q (q (q (w 0x292c67083bd05de 0x504451891d170a 0x2c3436680f9020a 0xfb44b68289153e) (w 0xd341a883c907e2 0x2c47e841f137e 0x1b140b98985063e 0xa221dec1231372)) (q (w 0x5ac0b6841d014a 0x33841d681a7035a 0x414451891d1496 0x2a7c58686cd01f2) (w 0x2c47e841f137e 0x924127825112da 0x26e40b98985077a 0x53a1dec42102b2))) (q (q (w 0x14d4427877b1932 0xef449c812903be 0xef600588fd0842 0xef420ec34f1335) (w 0xef600588fd19d2 0x120462384c1088d 0xc141f78b788ed3 0xb2428f48bf8d86)) (q (w 0x199417d869491b7 0x116a4aac6f9158e 0x120424484e700a2 0x2de636085da961b) (w 0x1272605c4570bbd 0x2b32623c4b90a8a 0x1b042f14acd8d8a 0x10411c4ca58cc2)))) (q (q (q (w 0x17142e182a51987 0x298437886af1997 0xf0448d4ce18c7e 0x33a62d588dc99cb) (w 0x30aa282c50516ed 0x1cf25bbc289158e 0x224a615c1010222 0x242400a80190036)) (q (w 0x2aec64082889a17 0x62640c3f107da 0x27da686c5010a16 0xfbc6364d0f8bea) (w 0x34461c2828898db 0x344e37a86f1055a 0x311650080151889 0x2e2a655c1db1955))) (q (q (w 0xcd268aca0118da 0x2d2c29947df8fbe 0x319268bc1291697 0xcd419c831b005e) (w 0x180c6744c658a42 0x1abc1dd86f299d3 0xb5427786729a33 0x3476264844e9a37)) (q (w 0x2d2a68fc5ff12b9 0x2f7c3674b4b8b02 0x230c3854bdf8296 0xbbc61d46a58d4a) (w 0x10cc2de4c3b80de 0x2f8a690c2170422 0x25725f1c2110426 0x1b3c4b14d238c0e))))) (q (q (q (q (w 0x2582692c5e706aa 0x2f8c17889591a46 0x349445687b71752 0x254c2f3835311ea) (w 0x34844ac4d23869e 0xd444a74d2192b6 0xd3c4a94d239a46 0x2d2e3928b4a9a4b)) (q (w 0x1a5a693c63f12c9 0x2aec4b24d298a26 0x4a45a54d2b92be 0x34b62f789589697) (w 0x16ea59ec24f1679 0x2cf434b895b0c6a 0x258446986650a2e 0xb6417882ef12b2))) (q (q (w 0x1edc1f58ba917c6 0x85c10888ad1146 0x2cf234bc6cf0d8a 0x17c44b0895b0cca) (w 0x257436286970bee 0x30266048be28d2f 0xd4c4a9869711e9 0x348c1aa8963069e)) (q (w 0xa2234bc351129e 0x18fc61b85c5046a 0x1a5c691895f1576 0x256c2d585f712c2) (w 0xd544b1895d0be2 0x34be4b28351129e 0x34c628c820b01bd 0xbc44b085170d39)))) (q (q (q (w 0xb64691834f12a6 0x234c60489591752 0x97c1a988f500de 0x84c36888ad0f6e) (w 0xd444a78d2f0422 0x2f1a109c35512c6 0x254c17889611a4e 0xfac1098635069e)) (q (w 0x22b43db8ba91146 0x34bc1aa89630da2 0x34aa109c351129e 0x335c29345178d2e) (w 0x234e03781508d2f 0x247c00d801510a1 0x309c2b785690b12 0x25944b086c3147a))) (q (q (w 0x257c392872912ce 0x145c109835512c6 0x8d458242139a4a 0x21463608b228a2f) (w 0x13042224c098cc2 0x3496360871a9a47 0x542123c2471871 0x19841d94c3983c6)) (q (w 0x34ae302895c9a4f 0x1a6a697c44919d1 0x302433083f3117e 0x201c41448bf92be) (w 0x25842fa87230876 0x144ad86f10c7e 0x1636b896504ee 0x254c39288bf12cd)))))) (q (q (q (q (q (w 0x257428985e706ae 0x17bc4ac89650d9a 0x228c36785e912c2 0x84c4a88b1914fe) (w 0x9dc2f8894e84ef 0x228c36686cf000a 0x158425a854714fe 0x42c29385291632)) (q (w 0x254410b82150e8a 0x158458d40058426 0x18fc2d586f10b86 0x17dc4ad896112ba) (w 0x254a13bc5e70be2 0x2ea4199840506b2 0x1b3c45687b70e86 0x1b5c4b2821104ee))) (q (q (w 0x254410b82150e8a 0x9de00288f50426 0x2584414c53b14b9 0xd744a748bf92b2) (w 0x1447a827712bf 0x149c0878914800b 0x84c4a885610ae6 0x1314157865084ef)) (q (w 0x1d0c537833294bb 0x84410a86cd115a 0x259413b821312a2 0x85c10a87450dae) (w 0x22fa002c963000a 0x253a45fc5f70bf6 0x80c13b88bf06da 0x256c4148d2c8407)))) (q (q (q (w 0x1b845ab8277040a 0x1c94394896712c2 0x9dc101895284ef 0x23d40878393122a) (w 0x2c6419b83330d9e 0x143ea88a10d9a 0x25444b28211042a 0x256a002c9630426)) (q (w 0x17dc2f8896116ae 0x1b3c47a839312be 0x84410a8b190666 0x228c36b821312a2) (w 0x20e452587430e8a 0x8544b180051086 0x3482002c965042e 0x21c44ae860b0bfe))) (q (q (w 0x85c10a86d70e8a 0xd6c00242038bce 0x21c62b986f484ef 0x17e44ad863f12c1) (w 0x14e44ac8be30866 0x149c29485610de2 0x1d1457588410dae 0x2c643ea87db0fba)) (q (w 0x1b541b088f50216 0x253c35f8217042a 0x2544002896506be 0x347c5e342178426) (w 0xccc1c986f30c6a 0x2ea43d88a7f07d6 0x34ac4b082f10406 0xd7c4a782170bce))))) (q (q (q (q (w 0x84410a827712a6 0x2594002821312a2 0x80e26f85a4800b 0x84639283d3081d) (w 0x752109c6d91049 0x2de05b821587e2 0x2d3a10bc6c51679 0x2a1429342778646)) (q (w 0x22fe3028d2689bf 0x111247ac3931525 0x198463649158082 0x191c37c494f8c8e) (w 0x1914287869c92a3 0x25662b78b6092a7 0x256e10585190b45 0x23f24aec5151781))) (q (q (w 0x108c3f0400b8016 0x1f4e21187d28fc3 0x16a2255c4230955 0x72402945a98846) (w 0x726657800a80a7 0x2a458c53b1161 0x326400548fd97aa 0x11a6234800a92bf)) (q (w 0x22ea4b0c6bd194d 0x189462348bb8a76 0x91e304824692c7 0x305207ec0fd0e6d) (w 0x17cc5de473783c2 0x259e3128bac92cb 0x30ea537c6c3184d 0x43404a4b1983d2)))) (q (q (q (w 0x2c6e3538b9c812b 0x136a59ec1f518a9 0x18244aa44db8afa 0x177c35485e292ab) (w 0x178e2588ac88bbf 0x136a564c60f19c1 0x17c44f244db89ea 0x25f404688ea96c3)) (q (w 0x323404088d4973b 0x2eb62b98d009753 0x25d25dec01b1879 0x2ad44804b5596aa) (w 0x23d444f4ab59666 0x292c1f588a715ce 0x2f1e2f786cf1146 0x1be452eca5d0359))) (q (q (w 0x2f8e641853297ab 0x148a60ac227066d 0x309e2198abf957e 0x1a7261dc00518f9) (w 0xce2185c6470616 0xe4c2938a85950a 0x30f637886f30ac2 0x6b400981f70301)) (q (w 0x8ee5ca823b0356 0x29d2623c5731235 0x1be262ac6e30ada 0x13cc2364c7d8982) (w 0x326635e89a29907 0x2452653c5150b49 0x1502657c5c5097e 0x33862cf85a10a26))))))))) (q (q (q (q (q (q (q (q (w 0x52a5e9c6c317a5 0x196c3e04d019452 0xc6c18c87070e72 0x18e42db83370d42) (w 0x2e4c5084d1f800a 0x30164f48c049727 0xefe32383bf0df1 0x34862b4856f1809)) (q (w 0x19a41568d13170d 0x191460285851566 0x199c6908a3d0de2 0x1f82693c6e113d2) (w 0x34b626d8d2b8fa2 0x265c699c353121d 0x34de2f889809a6b 0x34e63e6885f0b05))) (q (q (w 0x1439687630225 0x34ee146822a8ec7 0x277265bccb70a65 0x2a5e54b89eb0bde) (w 0x227269ec62f1651 0x239c00c80150036 0x80e101859e913b 0x168269fc5730ded)) (q (w 0x1a0a6a0c50f0ae2 0x16826a1c2b50582 0x1fea6a2c5010b12 0x22b4451874307d6) (w 0x259a6a3c10b0d9e 0xa4633e86830522 0x344262dc1e918b5 0x6940d382d10556)))) (q (q (q (w 0x1c320f9c1d103e6 0x20462642ab917a 0x15e438342d18022 0x7fc0e748bd8db2) (w 0x4a42bd8532989b 0x352640a844e9a23 0x52c02481090e7a 0x22b43bd8125029e)) (q (w 0x77c5c581590d9a 0x2992092c0050252 0x352e00285790afa 0x5250ec3191439) (w 0x1bc26a6c5110a12 0x53a6a7c9570c9a 0x22da6a8c12903be 0x1439648b7800a))) (q (q (w 0x3e002800e8e5b 0x1cf2398c0050e61 0x14399473d800a 0x1ce600287388e67) (w 0x1f0a3e0c0050f81 0x143de47c3800a 0x1d7e002875e8f7b 0x29923b0c0050ec1)) (q (w 0x146104a65800a 0x9ee002827a9843 0x324a5f4c00517d1 0x146324c93800a) (w 0x1f7e00287de98cb 0x216a002c0051855 0x4644e54c2b8032 0xd744874d53822a))))) (q (q (q (q (w 0x2c605881be9aab 0x17726abc12f0a65 0x35662d582490c06 0xf401c81810355) (w 0x1cb43a34d5b8026 0x1e7a6aec07b0e8f 0x1c326afc2290e72 0x1af44fe4d618afa)) (q (w 0x14343494d638d76 0x1cf424e4d658c8a 0x15d42b68d0a9acf 0x310c60489049ad3) (w 0x154c6854c439212 0x1b045918ba50cda 0xed452b8a450986 0x16246854d6b920a))) (q (q (w 0xd0407c86969adb 0x35b455946ad8d5a 0x130c2b086ad0ad2 0xed452b82a9148a) (w 0x240c621890b0bd2 0x24246b583e119b6 0x1ab41b3890c8d5b 0x342c336890486cf)) (q (w 0xed452b8a450986 0xd9e522856906ce 0x144c356c63f0d39 0x310e25f8c7c948b) (w 0x6b263ec6b30de1 0x106a6b5c2af055a 0x14ba6b6c2ad0546 0x12aa6b7c57d0896)))) (q (q (q (w 0x296a6b8c44d000a 0x4a46804a5b8e62 0xa0c1e24d7383be 0x3943b14d7584fa) (w 0x35de15d865c8ec7 0x333a390c3ef0e41 0x1ca44d64ccf873a 0x35ee2178d669af3)) (q (w 0x2d66316863316b1 0x1bca6bec2490bc9 0x35626bfc62d0c66 0x14422b4d818d8a) (w 0x36162fe85dc9b07 0x113a6c3c22104c5 0x1a5a6c4c8271022 0x86459b4d8b8216))) (q (q (w 0x2d6620b8b58966f 0x5326c6c10b0299 0x1b0c38c4d8f8ef6 0x364e31786331b23) (w 0x35fa6cac2210671 0xe9e1428a09074e 0x35226cbc6c10e31 0x2cdc2354d998e7a)) (q (w 0x2cde310807504c6 0x14c26cdc5770a65 0x1b142f2834d0892 0x367611f8ae28a63) (w 0x18c43168b3713b5 0x33ca59bc9790bce 0x1cc6c34d9f8892 0x181c2fe89db180a)))))) (q (q (q (q (q (w 0x12a425384a30bce 0x171466185c29b0f 0x18c431682811b43 0x369636285dc9b47) (w 0x369e124862f0c62 0x11242974da993ea 0x181c30683149b57 0x36b65ac82850502)) (q (w 0x36be20683930681 0x18b431785190d25 0xa141408313062a 0x49c6b34db196b2) (w 0x132c2188a0d0af2 0x1643a9852f0a6a 0xc7c5fe8aef0086 0x17944c8844908ae))) (q (q (w 0x98c4a2823f0442 0x1d46038d5104c2 0x18c431184a70c5e 0x276c4bc82d9137e) (w 0x1edc3bd86c51b5a 0x207c4508a1f115a 0x27a42f386cf1156 0x181450289a70bfa)) (q (w 0x2d6414083151b62 0x31cc4f44431850a 0x15142658d6698e7 0x14d423380e50962) (w 0x10cc29485230a5e 0x31cc03689bf0c46 0x129c22484570086 0x1b64f489db12f2)))) (q (q (q (w 0x97411083531321 0x242403685e5047e 0x292c50f881f0862 0x228c45088ab0f6e) (w 0x18bc36286cf115a 0x179c4bc82d90c62 0x28142fe89e91b5a 0xa0418a8db10c0a)) (q (w 0x1712036c28516b2 0xa1c14289e9045a 0x24a2116c6310c5a 0x14e422b42859a7e) (w 0x1b41348da68863 0x18bc3628d7c80db 0x1b44fa42698c62 0xa4c14d85ba80db))) (q (q (w 0x290e521840c96b3 0xd32639c73d1029 0x8844f443f987f2 0x369e091834c9afb) (w 0x1d1c03c4dad8792 0x1b0c1fa8b348e8f 0x18cc1e48d909b63 0x48c67a4d918c5e)) (q (w 0x103267ac5330a4e 0x10c436a4db387a6 0x129c4fa82510bb6 0x36d631786bf0c62) (w 0x18c46da85dd13e9 0x24a26dac6bf0c5e 0x86419c4db78ae6 0x36ee0858ba29b73))))) (q (q (q (q (w 0x2bee2dc8afb08cd 0x28046da860513e9 0x36fe30589f49b7b 0x104a6e0c5ff13e9) (w 0x15cc3784c299852 0xf126e1c62d0c66 0x371652b8dc306aa 0x104c3fc8a4b1741)) (q (w 0x370c1c985611252 0x18b43198d7f0de2 0x37066e089e89743 0xa041b58dc30789) (w 0xdae6bf835b050e 0x7945d08dbf13b5 0x36d44848dc31252 0x269c1b5897905e2))) (q (q (w 0x36d46e08dbd06b6 0x28321b5c3611412 0x269c3938a091b8a 0xdac31682870502) (w 0x25921b5c35b1b7a 0x2caa5d0c8ab103e 0x1b0c5884db58216 0x1b3a588c62f0c66)) (q (w 0x27a44ed89791742 0x24242fe86070c12 0x1a542f3836b140a 0x2804317869909e6) (w 0x17225d0c06d0c5a 0x2e844fa4dbd8432 0x38c05a87f49743 0x42c2198ba29b7f)))) (q (q (q (w 0x370e39c8c209b83 0x371610e82e504c5 0x18406f8dbf0e79 0x1b44df805f00d2) (w 0x49c07d814c9b7f 0x37262be849c9b8f 0x4ac130804f02b1 0x209c24e87331b7e)) (q (w 0xdac50289bf0c46 0x18dc2f186849b97 0x1fd40718dcb1b9b 0x37c2be8579016a) (w 0x1b42bb859d08fe 0x145445488911146 0x1b4445687b7180e 0x24245d087230bee))) (q (q (w 0x1d1223fc36b140a 0x8842d880090f7e 0x228413082630486 0x16c63d388ad0f6e) (w 0x90c29485b704b9 0x1edc2d88061028e 0x1e9c4518a4b115a 0x19643de8a650db2)) (q (w 0x1a0c31c86370cb6 0x22444df86230d0a 0x28bc5fc82f11152 0x17dc48486d11142) (w 0xdac5028ba10e46 0x1c1c16087c28b63 0x36fc36c8dc504c2 0x13f441988370f9a))))))) (q (q (q (q (q (q (w 0x22b43db89bf0c46 0x1b45e081df128a 0x14540ec81e51252 0x2fe40f488e713b6) (w 0x2284517836b140a 0x373e264852e8f7f 0x16c46e785e30f7d 0x18044f4847f0b63)) (q (w 0x1b444508a1f1146 0xdac50287230bee 0x1b45e08ba105e2 0x7a4473851513ea) (w 0x794494857313b6 0x76448481df128a 0x287c2d888a288ff 0x1c8c2fb86d11142))) (q (q (w 0x2e84178836b140a 0xf0469f45b19212 0x18b43198da30f7f 0x372c6df8dc69ba3) (w 0x1dec4df8623093a 0x281436888ad0f6e 0x15f42bc8dcd06d6 0x37444f48c070b62)) (q (w 0x276c28a8bc108fe 0x22b43db88a300da 0x17dc36888a91122 0xbc41b58a050e46) (w 0x239c0ec8ba112f2 0x24a40ef894503d2 0x1efa23fc90903ca 0x17922d8c62d0c66)))) (q (q (q (w 0x2cdc30f84490d8a 0x264411089e91ba2 0x1d411f82630b62 0x24a423f845d15c6) (w 0x19e4318862f03ca 0x22ac40f88ad0f6e 0x1c8c2fb89090da2 0x25e4178836b140a)) (q (w 0x4145a9447f9742 0x34fc37b89290ac2 0xdac502862d0c66 0x1ffc23f84130726) (w 0x17dc48486d1115a 0xbc41b58a050e46 0x11fe5048ba112f2 0x24a40818bc30de1))) (q (q (w 0xe9c4c88d7f0776 0x11ba1d3c62d0c66 0x14542ce47bf80ea 0x269c1d38a08966f) (w 0x1b444518a4b08fe 0x1c8c48489790bee 0x11fe1b58a051742 0x16c649485b11321)) (q (w 0x36fe39482f10819 0xe9c6c989a70792 0x228c1c987ff1496 0x17dc3678d7f115a) (w 0x281448489791742 0x282423f8a0d06d6 0x49c095873c874f 0x27d4224826888ff))))) (q (q (q (q (w 0xe7c2d84d7f8a5e 0x287c6bf4dcb8736 0x28141d386cd1142 0x2c444d34d7f86d6) (w 0x35fc3918729141a 0x35fe5d0836b140a 0x16c26e8c42d153d 0x269a2d8c10b020a)) (q (w 0xe9c48481e506ae 0x4ac013873c9ba7 0x374c0a58151024e 0x1f3c24e88590ace) (w 0x26fc311857d0af2 0x374e25a89091afe 0x16c46e98d931419 0x352a6c9c9091412))) (q (q (w 0x10446e5839705c6 0x159c4d381e5081e 0x1f3c4a2885907ca 0x26fc311857d0b02) (w 0x28246bf8ba11212 0x18cc51146238792 0x188c6c949bf8c5e 0x16c454f8b53096a)) (q (w 0x1b44456877b0ffe 0x15e41b58a051212 0x15dc50489bf141a 0x1b0c50645b19afe) (w 0x28142d887231882 0x35fc2bb8ba106d6 0x18c431685c88b63 0x8640858c3c8c47)))) (q (q (q (w 0x27a411685c51322 0x28242d885e70bd2 0x2814318862d0c66 0xe9c5d0890906d6) (w 0x167c28a8540845b 0x12c434243a78b42 0x1b4662d807a8b63 0x24261e883cd0f81)) (q (w 0x8b2511c6c513e9 0x302c4fa4ba186a6 0x27a43108ad7047e 0xdac31884a70c5e) (w 0x19e44bc88ad0f6e 0x188c00984449817 0x97435c82190852 0x1b142f2823f068a))) (q (q (w 0x115c6058da30c3e 0x128c31786330a76 0xdac31884a9094e 0x25e445687b71322) (w 0x129e33c822d06ba 0x98402f8b7d02b5 0x18c4319834d047e 0x288c19282f1045a)) (q (w 0x36544f4461f934e 0xfc4948623073a 0x8b407c8119007a 0x98c3118d7c9253) (w 0x56c02f8033006a 0x129c30f87f51252 0x1edc4d3899105e2 0xd744bc88ad0e86)))))) (q (q (q (q (q (w 0x361c4fa44a7845a 0x1a6428c88e705de 0x1b4316862f0d2a 0x8fc6d289f48c3f) (w 0x188c4f4862115ae 0x128c317853b088a 0x1edc116836b0c62 0x128e5008979115a)) (q (w 0x56c0bf81a31a7d 0x179402b8051039a 0x18bc31986c504a2 0x18c431684a9050e) (w 0x128c4fa8017045a 0x251425380110472 0xbc414083c907a6 0x1edc504861f1402))) (q (q (w 0x281439286cb115a 0x269c5d0899106d6 0x5fe116835d12f2 0x10341c9839d0509) (w 0x187c50082f102fe 0x18b4319835d12f2 0x22b43db87ff045a 0x26444d387250d96)) (q (w 0x28241b58a051742 0x25e430489f482ff 0x18b4317861f0d2a 0x1b2c45687b700da) (w 0x28145d089910e4a 0x2d7c0bf41a386d6 0xdac5028725045a 0xbd4457417f934e)))) (q (q (q (w 0x7ec105894511ce 0xdac502822d03b2 0x269c0d18a0102fe 0x98c10d890882ff) (w 0x68e1778073081a 0x22da140c6c50699 0x1272142c3390436 0xd64116428789a2)) (q (w 0x128e2b98cd4845b 0x1be20bfc22d02fd 0x18b41c9839d1b6e 0x187c6df8a00845b) (w 0x27d2253c36b140a 0x8b4253897904d2 0x1edc50f852f0892 0x1b3c45688a10ffe))) (q (q (w 0x28146c889bf0aee 0x26444d38a0906d6 0x2c445d0817f141a 0x276a0bfc17f141a) (w 0x17dc2fd8a011a52 0x2814036862d0c5e 0x1b60bf85e706d6 0x179c0368da912f1)) (q (w 0x10cc453406d82fe 0x8b6039846c82ff 0xccc12e83171839 0x1a0a134c7430f6e) (w 0x3474227836b89a2 0x49c0958731101e 0x159a253c5330a5e 0x187e3e484a990a6))))) (q (q (q (q (w 0xbc42538ca30afa 0x323442a889310da 0x107c0c1811d022e 0x14a421c8527096a) (w 0x8743e0462381f2 0x196432d825d0fa2 0x1b5c2f28707047e 0x158c48786f70d5e)) (q (w 0x112448888f117f2 0x22b43db852f094e 0x15844508a2f143e 0x10e429384b5083e) (w 0x2e9c4518a4b0a52 0x1b3c454889105e2 0x74403088f28c5b 0x18be11f834704c2))) (q (q (w 0x18c6030812b0299 0x2e14206818f11e2 0x1cf4317834d0792 0x15dc2c0857d093a) (w 0x18ce0e8894c8c5f 0x2f7c5c281290792 0x18bc498891103ca 0x15dc07c80e301da)) (q (w 0x18be027826081db 0x742365c44f0092 0x1b94673828907e2 0x11fc479890f0dee) (w 0x127440786cb02b2 0x1edc2c0857d0f9a 0x12d420f8561115a 0x22445d385270a52)))) (q (q (q (w 0x292c65185771152 0x1fd603686cf1146 0x4a41e48ce70c65 0x28645ef8b850dee) (w 0x1fd4498891103ca 0x3b408f80370562 0x2e9c31685771946 0x1edc3bd87ff05e2)) (q (w 0x1b144548891115a 0x149c25a841f0ac2 0x292c07c85290872 0x324201bc6cf1146) (w 0x1bdc24e86d70afa 0x158c5ef897f08fe 0x260447b891703ca 0x2284517803712ee))) (q (q (w 0x149c25a841f0ac2 0x292c07c85290872 0x1f3201bc6cf1146 0x1b2c478880f0ac6) (w 0x3b65d3852f094e 0x2444478870519d5 0x13f4365815908fe 0x1f3424e8831101e)) (q (w 0x13340768ca30f92 0xbc45d3867f0d0a 0x228450f88ad0f6e 0x12d420f88a91122) (w 0x228c52585270a52 0x373c33e42b18d9e 0x11fc24e857d0cb2 0x245c0f2856317be)))))))) (q (q (q (q (q (q (q (w 0xac44bb898111ee 0x287c31180370c6a 0xc7c45488911142 0x12d420f833f067a) (w 0x3e429484390a4e 0xde36788a31496 0x21b40fb8b4b1275 0x133608e81171126)) (q (w 0x16dc1e48c1d04b9 0x1edc17882b1170a 0x292c2948439115a 0x129a158c6cf1146) (w 0x127446a857d05ea 0x158c499847f03fe 0x23dc48b8b4b17be 0x133415889771302))) (q (q (w 0x228450f803703b2 0xc7c36288a91122 0x10e429384b5083e 0x228c52580f90a52) (w 0x1b2c29a40378d9e 0x1274407847f099b 0x28f443546238f9a 0x149c2b0811d022e)) (q (w 0x13241b5462d81f2 0x3b629780ed0c67 0x1fd626a84cb0d05 0x188a42aca3d121d) (w 0x3b4457cca30fea 0x12d420f82f1174e 0x25fa473c5270a52 0x18b442a88e7147a)))) (q (q (q (w 0x22b43db8439006e 0x22a444888a1143e 0x149c2b08529067a 0x1b3c4518a4b01f2) (w 0x47408b8862806f 0x239c0f28bdc8c5b 0x25cc481862d1246 0x22b43db877b006e)) (q (w 0x228450f88a31496 0x3e436788a91122 0x1c3432d827a806f 0x287c253891117f2) (w 0x22445d388a1145e 0x22b43ff840d1152 0x1fd430f462d8d9e 0x107c31688559946))) (q (q (w 0x292c2938529096a 0x22a44488ba71146 0x31fa316c6cf05e2 0x78446689298a2a) (w 0x234249dc1d911e6 0x24ec58c81df1252 0x2d64316875307de 0xbc45c2840d03b2)) (q (w 0xfac45687ff08ba 0x14a421c83c90306 0x1b436788a31496 0x24a60f489c68c5b) (w 0x2845a583ef1301 0x81c05a80e11266 0x23dc49488d50a2a 0x238249dc06d0792))))) (q (q (q (q (w 0x77c0f4893f016a 0xbc43168b851206 0x17941e485a71276 0x94408f834d00ba) (w 0xdc00b801108a6 0xc7c362832908ba 0xfbc509403781f2 0x3844a380a11696)) (q (w 0x23a428a8207016a 0xd3402e83c91632 0x45c437845304a2 0x3e418f86c5023a) (w 0xe7c484411f80da 0x3084386862d9046 0x15f42978bf909a2 0x49c095849d0e72))) (q (q (w 0x7945098bdf08fe 0x28444958a3d0ac6 0x27ac4858439023e 0x287c01b89ff12f6) (w 0x158419e88a1145e 0x149c29484b5083e 0x1b3c4518a4b01f2 0x2c8c38986f4806f)) (q (w 0xdc5c58b8d1566 0x3e419e85270ac2 0x1b1436788a31496 0x14bc21084a6806f) (w 0x14d440a86ca823f 0xcf603081430e7a 0x8641a683c91b5d 0x1b141308263047e)))) (q (q (q (w 0x257c19e4713863e 0x3ec08f87f50e26 0x22b43db87ff180e 0x22a444888a1143e) (w 0x1d8a4a2c2f10d9e 0x287c65b852f009a 0x25e600586cf1142 0x19fc2f186391a95)) (q (w 0xf341e887050d06 0x3940ac4991974e 0x1d9c40881130d96 0x22b43db849d104e) (w 0x1fd42bc800b0d9e 0x22a44488ba712f2 0x88c13147678d9e 0x2acc48742238046))) (q (q (w 0x1d9c2bb89a79222 0x25146e6822312f2 0x228c45687b705e2 0xca436788a91122) (w 0x147439f49bf8d8a 0x216c051801b02d6 0x2f0406f80e1017a 0x1cf446a80430a2a)) (q (w 0x24cc24e892903ee 0x260409285791322 0x228c6e6897712da 0x228450f811f0fea) (w 0x1b3c454889108ba 0x2acc4bf412580da 0x117408f8577024a 0x22a444888a1143e)))))) (q (q (q (q (q (w 0xfb41c841258d9e 0x6c4edc16b0dd6 0x2f442d83ad0512 0x1b418f80b50176) (w 0x14d40248d5c93d3 0x27a449981291aa2 0x2f0406f80a10146 0x235428a820701c2)) (q (w 0x42407d812505ea 0x11744df896d11ee 0x228450f88ad0ef6 0x27d60c186c50d9e) (w 0x1c4c08f87f50679 0x240c178810901f6 0x11744fa89b512e6 0x287c45687b70ffe))) (q (q (w 0x1b3c45488911142 0x107c457811e93eb 0x2e9c2938529096a 0x1d1432d8bb4915f) (w 0x1eb407386d9117a 0x203c40a87310f9a 0x13420f8a2f0d96 0x28046e7836a9403)) (q (w 0x281650f852f174e 0x243c504c58d17a5 0x203c398812d11e6 0x2444319804d0d96) (w 0x107c65b852f140a 0x10e44578527096a 0x287c45488910a52 0x1edc4518a4b1142)))) (q (q (q (w 0x2e9c42a86cf115a 0x107c454889105e2 0x292c2948527096a 0x14d2319c6cf1146) (w 0x49c65187f51b12 0x1174092811f0012 0x22a444888a1143e 0x10e429384b5083e)) (q (w 0x1b3c4518a4b0a52 0x4a45ef412592ee 0x27a4499885583be 0x2f0406f80a10146) (w 0x235428a820701c2 0x18cc47b812505ea 0x98a092c18308ba 0xbc44578069005e))) (q (q (w 0x14a409289731206 0x22b43db845d13ea 0x228450f88a31496 0x1b1436788a91122) (w 0x1b2c68e836a824b 0x14bc026873d102a 0x287c45687b7196e 0x1b3c45488911142)) (q (w 0x2e140c5840c86d7 0x27d44c889a693eb 0x3fc005836b0aee 0x1ffc4df89450446) (w 0x224445188ad0f6e 0xbc436286cf1152 0x63c4c8840c928b 0x243c55982b11222))))) (q (q (q (q (w 0x10e407688e70aee 0x149c2948633083e 0x1ffc1788dcd128a 0x228c52588ad0f6e) (w 0x22a444888a1143e 0xac618f86c50d9e 0x1ec17a87f5023d 0x1cf4398849d0e92)) (q (w 0x4ac01385630aca 0x5442938529024e 0x245c0f2810517be 0x1dec4b6897711ee) (w 0x287c4518a4b115a 0x1b3c45488911142 0x4145ee88e6823f 0xac4481892303ca))) (q (q (w 0x1dec22e8125023e 0x228c52588ad0f6e 0x22a444888a1143e 0x133c29a41258d9e) (w 0x1c4c0a1833d0a66 0x287c45687b70ffe 0x3ec08486cf1142 0x2ec67787bc8563)) (q (w 0x345c09589470e66 0x1b44ff89c5196e 0xa244ed8c44867b 0x2ec05e886f075a) (w 0x1c4e036831f016a 0x18439e857f1a91 0x251c0948d510a6a 0x284051833d0e26)))) (q (q (q (w 0x81c0708bc101be 0xb9416d8a630a2a 0x42407d892b0562 0x22b43bd845d020a) (w 0x271436788a1143e 0xf1c4ae886e8563 0x7440ea825102d6 0x159a19ec3f50ea6)) (q (w 0x21be3658713892a 0x11fc473c81510ba 0x1edc22e8cb70a5e 0x27144508a1f115a) (w 0x292c2938529096a 0x25160c186cf1146 0x251c50981f70679 0x188c263857f0afa))) (q (q (w 0x11744a285771946 0x228450f88ad0f6e 0x14a425a89ff138a 0x1b3c4518a4b0a4e) (w 0x28f44848a12867b 0xe4c1cf8739128b 0x2e1441181270256 0x284449581e517be)) (q (w 0x27fc4e2831f067a 0x228c52585270ac2 0x2f94508433d8d9e 0x38406f8b950176) (w 0x145442a894703fe 0x14a421c833d14c6 0x25ec4f5890b0562 0x1b3c4518a4b024a))))))) (q (q (q (q (q (q (w 0x3112092c06d063e 0x154c2c482b18ade 0x2e3468a8ab31492 0xdc09287291716) (w 0x2c6c4f840378d8a 0x18cc4f786f7147a 0x103433f818f0c6a 0x22b43ff82f1170a)) (q (w 0x22a444888a1145e 0x228c52585270ac2 0x31cc68e41258d9e 0x341429a804f067b) (w 0x42407d814104c2 0x287c45687b7028e 0x24420a3c6cf1142 0x243c3b38573147a))) (q (q (w 0x51c47889030446 0x2e1419487b713ea 0x1ffc178840d0726 0x49425986cf115a) (w 0x1034341867f0726 0x224445687ff05e2 0x312092c6cf1152 0x28c49d84ef13d2)) (q (w 0x38406f8bc10142 0x24a446a8515040e 0xb4c09288f7023e 0x117418f834d0792) (w 0x2fb407041258cae 0x251c47483ed0a2a 0x1b40ec81df03d2 0x13bc1f7851e828f)))) (q (q (q (w 0x81c07080df0142 0x51c5c28a630a2a 0x51e03682d30792 0x49c09583971b85) (w 0x2f745ef8b85081e 0x51c495810503ca 0x242c18f834d0792 0x4944e289ff12f6)) (q (w 0x1b3c456877b0ffe 0x1bd42aa82b0824b 0x19b455d831f0d72 0x2e2c5c6866f0dc2) (w 0x17442e681250e52 0x180401b85d30b9e 0x1f02092c06d0c0e 0x1ce415e83730526))) (q (q (w 0x2e14411826104c6 0x51e0a081430256 0x148a111cc3b0a45 0x202c24e843b0a8a) (w 0x15416682528563 0x7dc3a983f503aa 0x173e4848d608b9b 0x27f213dc37304f5)) (q (w 0x18ce49289fb1976 0x148a1bfc37f0aa1 0x244a3b3c43717f6 0x1d12494c9310ea6) (w 0x1f1631582790f8a 0x24ac5c58cbb1719 0x27c43618d269277 0x163454c495d93de))))) (q (q (q (q (w 0x162c5df49a79296 0xf0451e8a83129a 0x1c9428985a1134e 0x26fe2a38744934f) (w 0x3384541858b1711 0x1b40fb83c118aa 0x17362c685cc93b7 0x158436389db13f5)) (q (w 0x1a9c0b48a7093b7 0x94c4fe834d17f2 0x72c2bb858d0126 0x32e407080bb016a) (w 0x238c3c081ff01be 0x49c095806f001e 0x158c5ef815113f6 0x144c4ed892503ca))) (q (q (w 0x1e243bd8941063e 0x21544508a2f115a 0x10e4293841f0ac2 0x1b3c4518a4b0a52) (w 0x2a0c2c58c7a8127 0x7dc1e08c5519c2 0x7a403d41cb80da 0x24e0498974941b)) (q (w 0xe4c4fe87251045 0x7fc65c86f90b1a 0x1bc04988e30d22 0x7940a889fb00be) (w 0x1b1c30e89db124a 0x22b43bd85ad027e 0x228c52585270ac2 0x24e42a89410d9e)))) (q (q (q (w 0x11240ff8c711971 0x17c037848511c6 0x276c49281e502a2 0x22b43bd813f0a26) (w 0x10b42b088a1143e 0x228c52585270a52 0x187642a89410d9e 0x18744fb8729115d)) (q (w 0x287c45687b70126 0x10cc45488911142 0x228c52585290872 0x2fe46e140938d9e) (w 0x32dc4fe81270256 0x228451785770b1a 0x7fc65c89f30d9e 0xbbc4fb88e31282))) (q (q (w 0x158442a809305e2 0x14a421c8527083e 0x24e36788a31496 0x328c30ec85d0acd) (w 0x287c29a852f08fe 0x14a425a841f1142 0x276e4518a4b0a4e 0x23ba511c5130909)) (q (w 0x3384330894d03fe 0x29c636387250d36 0x2c4633086c11565 0x253258dc8ef11da) (w 0x2c6c0ff894b1622 0x2c46363872519c2 0x2c6e47289091635 0x252c4848c091299)))))) (q (q (q (w 0x338458d81ff1286 0x2e1441183c9073e 0x54403786c71622 0x4ac2bb81e50e72) (w 0x14d429789db024e 0x1dec09f8a230892 0x21544508a1f115a 0x107c21685270ac2)) (q (w 0x1b3c4518a4b0a52 0x21bc4ed4b1b8c0e 0x11fc0f2881510ba 0x2c6c02f814d02a2) (w 0x107c45687b70ef6 0x292c2938529096a 0x10e421986cf1146 0x1b3c4518a4b0a52))) (w 0x10df 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1842008535035191302),(3,262470492037476321796196261893),(5,548888),(6,218256145440774),(7,1805979735667294212),(10,1053962173398220933),(12,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(24,544758906216522944908151144581),(27,179611063608123089119220886822064150716473058003845185),(41,122607224676495),(54,235),(73,2564859314931217316666952888653886224991461396),(74,30528771416412520993398789),(88,389327891109150983242244042177918917541894),(91,67101840069701079160463495),(116,15975105562108967944211),(118,18481884184386040181458652081359764318467663015531052716597252),(126,15237249312708716838931),(131,10330415389651463372805),(143,27916952343753865025170385515053588520),(146,2598351269936377489169097917319172227850895425),(154,1116976830361927800),(156,1044962122311188646),(163,221505189503211027798930396402360368465730346919542788),(164,2508896821557544009736),(169,10884083451182356987920),(170,8892375597402300121224),(172,70376864923670),(184,76773873955536453938405523),(185,70376864899125),(191,126034354072496121615654953),(209,36906484864752656242797881522467237937995651031057),(225,67405731727066671241920652),(228,22817562677),(229,42041866001033266628958181147639218216),(249,38884422116382780138394144179387285652),(252,65289410566464070132859025),(257,120960776265888),(264,96718751587136349269131295),(265,1878070870179274802),(266,8191142586633432514702),(267,1071984270167023791),(273,6896266881057523100728178394578948),(276,10773348923201055662084),(277,10773348927599370608644),(278,99135754491495030974652433),(285,37887460549781589250162963966414004372),(288,161630893957126),(289,161631296610310),(291,9076883578782177681577),(293,77077581330140232613699719),(308,71949455215083623415715913666717360164),(315,9224227824150619873437),(317,32038858784289128192507932),(320,1040435979473961110),(322,6247244621162532862840330308976646),(323,123314529255307582965866562),(328,500916914047738640329096488782097111679042),(341,2596462900193605457090606491222064),(344,67797524066769466065261982709740748804),(353,130870278536229392593764366),(360,564565947583156974830799167623),(382,9150454357554480742416),(383,1085496166010273969),(389,9335137996364538290321),(398,1842004136921817106),(400,846776246755033235),(414,24483404498134713598263300),(435,9408978994412616089624),(436,84116934918184),(437,174244678729126545299048975444436695793668),(447,124826092304153396034101299),(449,126035017979635242799349786),(454,1108009767241474203),(455,9298023808193998979227),(467,9150584980634231570577),(468,1053948428361777309),(470,1053946228801650845),(473,9408961004756541432034),(475,9408915964908486393908),(478,8590925891),(479,1139543211641315501),(483,113260906021007),(490,115457138711704185023717407),(495,1053948428495978655),(496,1148546560793501868),(501,3416421),(503,140203437580460),(507,1148557009911931039),(508,5152341163862155026811874859794582),(526,12147253312),(530,108311694327940),(531,109411205955716),(532,14631461010),(533,124804368744580),(536,1121515618052923526),(541,11953940561512800755716),(546,112163609419908),(547,125358017388676),(551,1468216364308684806),(555,113263121064070),(556,1121522765616701574),(557,126457663250566),(564,180336081903683),(574,1387207095547764756),(575,1842008533156159492),(579,8560262142083443261511),(582,810740302977540228),(590,15053020595190753755202),(593,139104060186781),(595,500952471200869458523485992260441372565508),(596,1747447788750864412),(597,27381235811),(614,6937391310818833278499441258864662),(621,1860056472676327497),(623,20737392660),(628,70729687615358670340333718),(642,71939277553794800009076881),(651,9335097462319832539309),(655,1144046262788145326),(658,3394507171931082620936),(661,27807802878564067291856908),(664,846822926480880858502045941854),(667,3468303155425175584788),(680,15237560095721850101786),(724,26106167395),(728,911162558709718157058307104816),(742,77077507304439619601539222),(743,8195039304755601077921806696325164),(746,316932297315451567319388700692),(751,1071984270166769830),(753,27985059917),(782,1837519781298274332),(783,32039965719552235623956508),(785,31242898152534437772861828947459543112173620502532),(790,549917575168334748804420467714146749906973),(791,89464347894031855088893959),(792,1261030437329993735),(793,126455984930844),(797,1639371844329504812),(798,1639370194458083372),(804,72846562326915467196104877),(808,1080994217999302828),(809,1135039063399170220),(810,623994626362167588914137268428),(814,1648379043718479918),(815,1648386740299874350),(819,1148557009711145167),(825,1080995317645164718),(826,1144046262788087982),(827,1144045712428351662),(843,66527433555988),(850,38690312250155892734410802),(854,9335137996365947863216),(869,807226369961993509482862608425),(872,3568478591213476640663589788721402492726853636),(879,1751969532534800442),(905,1567303802917847068),(910,140203706269886),(911,138553767559237),(912,77078245480485830585467052),(918,1751936540138848260),(919,27985149972),(920,1769950938648330244),(921,1787965337157812228),(922,1873515038850056200),(923,11806492703663698731025),(924,1823994134176776196),(925,3318039),(926,1842008532686258180),(927,7748447747163028619411),(928,2810165),(929,3547445),(930,227057339220018),(931,178283313818643190094904737796),(933,3350793),(936,3318029),(937,1148515772655722646),(939,3318031),(940,3481873),(941,3547409),(942,15827531609519291531283),(943,1751958533056086060),(944,1769972931565568044),(945,163423802254450953630540414980),(946,3252501),(947,13135613061535890161741),(948,71637415128356456089854150),(951,1067481767030931621),(954,2629913),(956,3514649),(957,3547417),(958,3219739),(961,3318043),(962,3350811),(963,99510097608728),(964,3547421),(965,3547423),(969,3318049),(970,3350817),(972,3219749),(973,3252517),(974,3285285),(976,3350821),(977,3186983),(979,3252519),(980,3285287),(982,3350823),(985,14093889002893577035807),(987,3547433),(988,124825649438156246720233486),(989,128452426897000134244352014),(990,1783483730447679532),(991,99135754491495030840434713),(992,1819512527466643500),(993,1842030525603495980),(994,15238812103565487013906),(995,1819486138784964626),(996,14352044320389790793794),(998,14499618272979467206722),(999,14794766178158820032578),(1000,14942340130748496445506),(1001,26643038307),(1003,2531609),(1004,160950945671151468505186172948),(1007,51177427936563469212387987540404125700),(1008,27112800355),(1010,3219773),(1012,981897982156210240),(1014,3350845),(1015,3187007),(1018,111225898279992692591681584),(1021,881506399244266231986032812052),(1023,3547457),(1024,3187015),(1026,3252549),(1027,3285317),(1028,3318085),(1030,3219805),(1032,3252551),(1033,3318087),(1037,13614165544744260255752),(1038,3481929),(1039,3514697),(1041,38690090808144070703448096),(1042,229256362475570),(1043,14610298737421724516418),(1044,1085488469965537433),(1045,1837537925454839866),(1046,1819523526945357882),(1047,3318097),(1050,3318109),(1053,3023189),(1054,977386682523910208),(1056,3514709),(1058,51683220701204),(1060,3449175),(1062,3514711),(1064,1148557009174192318),(1066,4464580475935166504980),(1069,756685010740740136),(1073,1026900988382969956),(1075,900800198816596040),(1076,864771401797632064),(1077,138548264091780),(1078,1143994578694602878),(1079,328070587247226911483813881276627928948756),(1080,139104999669917),(1081,3023205),(1082,3481957),(1083,33853944744784538091667500),(1085,1085489570752692425),(1090,126453636186244),(1095,38690090848700107722334225),(1096,3481969),(1097,684627416702812184),(1100,115457101795697489711996990),(1101,810728206269186100),(1102,981897982155816976),(1103,107598382910851808959569961),(1106,3837251568591855321096),(1107,126034354072493372836585513),(1111,33618351548872918899990541108806206820010975985668),(1112,1085494517279432839),(1113,1134992872366907445),(1114,1026930674324283433),(1115,51177427936563469212387987541813526534),(1116,1117012568181407864),(1117,1085493417767805061),(1118,1720445434923434075),(1119,1148554810352263394),(1129,10330361346455935025169),(1133,1144046262788145329),(1134,1044962122311188649),(1139,67796631635793028913434183180914860060),(1146,139095536541757),(1150,1477236208014221353),(1151,5132046386041928847735396098187420),(1156,14905541226988472623148),(1162,112163609419941),(1167,1148546562806874247),(1172,53803323994527483543404572),(1181,72542227479263313241055260),(1186,67131145831045692167801084906456997932),(1191,9408979020804653924583),(1192,1139543211641372845),(1193,1139543212446818480),(1194,626470506366951372618804306077),(1195,9335178533160573698252),(1196,1139529466739392672),(1197,1085489570483740817),(1198,132506453000292),(1199,70376864899081),(1200,9224493560170953719986),(1201,15053034108739421585474),(1202,12101519019901194674201),(1203,32946918338680239438708780),(1207,38690090808144070837764128),(1212,299612925046594095316922966020),(1219,4686017966014822866973),(1224,4650206290807966624812617752350180830123384880),(1230,316949223900316223354356105245),(1235,328068759903731764166851854351017823445022),(1241,66527433359380),(1243,544992734080311325),(1245,8892303531561723437192),(1247,1860040528415645746),(1248,14942340133497141215263),(1249,1144039663100477509),(1251,36574175475913290428973073),(1253,1116972980930379896),(1255,8855464075059792781364),(1257,9372026978707803414633),(1261,13909160298945758527492),(1268,33898985434555769976760203785593192488),(1274,792320315233275877970602598421),(1280,169913210505056679441387626078499257310410275976842961099092582404),(1282,20741800188658937402235743042608103342978678595681746241642500),(1284,17114833055),(1286,5354734418376218543577812869103620),(1293,3468303155425175584776),(1294,1387141674538803225),(1295,3383639),(1296,1071984270166614182),(1297,8892375589155761586312),(1298,140203706269907),(1299,136904701681880),(1300,18858360854),(1301,113260906135695),(1302,140204713017564),(1303,3383679),(1304,119858781192347),(1305,1062970470419120180),(1306,1067452075250319412),(1307,138549270151198),(1308,119307280253000),(1309,119305065267224),(1310,140204712886460),(1311,1116981226327506974),(1312,22884892742),(1313,11400664334043095466032),(1314,9335137996365947805872),(1315,51681744683028),(1316,1148557007965823149),(1317,3416405),(1318,8596867351469420511256),(1319,10268180520),(1320,92918933618712),(1321,4295295000),(1322,1144033612632408136),(1323,140204713017532),(1324,3137857),(1325,19948382936384840604368900),(1326,594282856124500891624589729940),(1327,139104999612573),(1328,1139543212245614780),(1329,1080943079768596521),(1330,262470492037476332793191841836),(1331,9408924976509412130988),(1332,1148557009912316094),(1333,9408924974860010389679),(1334,1139548159443738805),(1335,9408979020804452499637),(1336,22016455613197552332202741649794523842100240564240),(1337,9371972920119112179817),(1338,1139548159443640477),(1339,9335106464568734785710),(1340,6490980193471186910252157838426144),(1341,10268082216),(1342,85772174950428),(1343,3416373),(1344,10268532776),(1345,1139543210634739869),(1346,1535760461839237140),(1347,1535756613347213332),(1348,306273915075067924),(1349,3837377684774584614932),(1350,8855464059666629992472),(1351,2596428234244067602451461721817108),(1352,810736453880905780),(1353,139100838273117),(1354,8412616104406569263134),(1355,1080989268317249641),(1356,1144052852475240513),(1357,25300795412),(1358,1135039062794510441),(1359,70376864907284),(1360,9335137999664684245168),(1361,118761215754333),(1362,8892402627796627202245),(1363,8634049118378147750048),(1364,9335137996364538290345),(1365,65289410570967669760229521),(1366,16710533144),(1367,2793769),(1368,4722938507096892891158),(1369,1148557009711120606),(1370,900803498021822473),(1371,279796513545776008663348224020),(1372,623994323983129723818510745796),(1373,1139539361270243502),(1374,2150183033198643116711202311913476),(1375,3837337142482669436936),(1376,9335097462319832735940),(1377,9335097462319832735908),(1378,62871706505693199774892168),(1379,1139539361270186141),(1380,76473745654667421699965096),(1381,1053946229137195173),(1382,1126026915603955899),(1383,1062977070778040389),(1384,12544848947193273139292),(1385,66498705451568411452801171),(1386,89464348029142593159110694),(1387,89464680070535919931039782),(1388,9335106470616115765405),(1389,1026930679088717888),(1390,316932297389292598356305248276),(1391,1085498367650955437),(1392,140204578291884),(1393,89464679944432381115809817),(1394,1950076232515354632),(1395,186923755470921),(1396,98966515687445),(1397,3481897),(1398,869298093920936096),(1399,99135643779503741924089881),(1400,67102393593621030745907350),(1401,1026930678283411508),(1402,8634116660276118233255),(1403,1044961022799282245),(1404,1044961022798503973),(1405,267426484283635819374929559620),(1406,89464680070542517336350758),(1407,1387137825643986969),(1408,9076816013242291151026),(1409,66497856775238581375606917),(1410,9335097462319832473764),(1411,12544830931145294381076),(1412,14093889002891697963059),(1413,2793753),(1414,72241878047170969931948228),(1415,257506036793989633953746812936),(1416,40047679159350908178273995450262732816),(1417,1950087779065298969),(1418,414348759582031892),(1419,680094123415511060),(1420,38688024583643434395533329),(1422,574472489769213077312093102117),(1423,1121523316177813670),(1424,1126004373065261210),(1425,1148557009711120574),(1426,1040437078246555688),(1427,8191210140627843006487),(1428,9408915966561176993964),(1429,186923755315220),(1430,136905708339401),(1431,136904768807128),(1432,8892393620047616409767),(1433,900799093062967305),(1434,1148555360443285663),(1435,8191345279405808418961),(1436,12544812900801583775764),(1437,1080990362527146085),(1438,4219216619733235869011128433573952),(1439,124524082295756912652320816),(1440,107901352276055761768742960),(1441,1139529466739499168),(1442,12544812889798481444884),(1443,139654889455711),(1444,8781442908838572581009),(1445,572023677491863577),(1446,576527279736995862),(1447,75564874335441879278280861),(1448,9076843046387409870919),(1449,576527279736979476),(1450,1035937876733272169),(1451,1139548160853319868),(1452,13134550210374361653293),(1453,62870636653088118829883528),(1454,27919114310),(1456,1035953266741813289),(1457,99136086640974748669059080),(1458,1067474072463057056),(1459,1085498367650898096),(1460,1085498367449571504),(1461,99135754491495030840434705),(1462,1080989263015518249),(1463,76776087393675866914365544),(1464,67102393539577835217404049),(1465,316951037510537185169835950112),(1466,8855121781692070961176),(1467,76473266007791356970631325),(1468,9408911461862038323398),(1469,8412616116501197168692),(1471,8892375604550803497161),(1472,1139539361538744494),(1473,9076838540037124833391),(1474,4722911454162846089248),(1475,9408947495606255337644),(1477,1144046255405473857),(1478,1135039056150732865),(1479,1080973869852729385),(1480,9335115476717939490980),(1481,1144052859924390009),(1482,125355601207437),(1483,1135032463845695593),(1484,1148550411634647209),(1485,11400574283493642354724),(1486,9150490359409638965264),(1487,564567155770944677131247132820),(1489,27984953364),(1490,1148557009710989502),(1491,13577380161132121882672),(1492,497706605884873588310320414736),(1493,3023129),(1494,1139543212245295261),(1495,22818234436),(1496,1117018059497611305),(1497,732949363141825763389842161670),(1499,106115690905630),(1500,911162558709727164258098479149),(1501,7464243680949863555151115881676837),(1502,8634058124478226407589),(1503,1144034165945630846),(1504,62871559003799854209179781),(1505,22818824212),(1506,96114288686335684382146590),(1507,76469022657594832114327593),(1508,14093889002893576904751),(1509,22817767491),(1510,14093889002891697856559),(1511,1720445434923409470),(1512,103366241058964),(1513,140204712902815),(1514,626470203840285489743847989396),(1515,1603340298196131876),(1516,1139542110049312935),(1517,103366240927781),(1518,1261030437799796741),(1519,4464580457792821968916),(1520,9408924972660920287408),(1521,12618721501777776590870),(1523,13134550210374026240036),(1524,2150158270771006118223683948429316),(1525,63477086921934732115682702337174257694),(1527,5132046387553528812586804496818321),(1528,139102986404019),(1529,9335043396581295685780),(1530,9335043399330074755220),(1531,1720445434923409502),(1532,14093884495993535733819),(1534,99135754491495030974652441),(1535,108312969494662),(1536,10330505466592283009044),(1537,9076838520244573429910),(1538,1026940575633997924),(1539,89464348029139843910148101),(1540,1148557009375518910),(1542,564567155771003225575670390932),(1543,14094172730220193202270),(1544,386605299826214757733571640212996665507844),(1545,13134824933800324931652),(1546,11363649242107861958661),(1547,1603340298196131908),(1548,14093889002892771704891),(1549,1148557009375109293),(1551,1837530228068040750),(1552,14905446628855839596585),(1553,1139510222534189204),(1554,9076883579334148505775),(1555,3837377681476855341064),(1556,316932297315451567319388684296),(1557,579421832443704351003906179112),(1558,9408924973760431792305),(1559,9335183041156771053688),(1560,5132058769069615777323930699219132),(1561,9150670547930928717944),(1562,626472622171531067616874700920),(1563,1139543212245352635),(1564,10330307299411780313096),(1565,247610980104290664207699984388),(1566,9335178530949804883988),(1567,15238087035572298956862),(1569,139101979844796),(1570,1080983771162443888),(1571,1139532214645030940),(1572,70126110225837986101665990),(1573,77078245493997728710770894),(1574,8191070525740255682702),(1575,140204444549336),(1576,1144046262788169902),(1577,74961444515344891086233720),(1578,139102919237789),(1579,188025011748895),(1580,7674638256168252850309),(1582,27918336121),(1583,122608969900166),(1584,122608969900183),(1585,14631461015),(1586,51177164272668075623400114352306708486),(1587,515044718053547161499015979150),(1588,4219246330294769081509776649846929),(1589,972891332455694495),(1590,1148557009174216876),(1591,1139548160853319900),(1594,579421832443704351003906195496),(1595,8855464068462723014696),(1596,131404995559591),(1598,139104060407987),(1600,626473226376236005192212324511),(1601,12102005421855090458632),(1602,8855193826645483528232),(1603,1062977070912282788),(1604,1121526065091354820),(1605,756692158707171368),(1606,6678478045741919027240),(1607,1121523316177813639),(1609,6936846556150277311807848685182980),(1610,3837377684774920159252),(1611,85839452097665674579779604),(1612,136905775120448),(1613,1085497268139270320),(1614,9335178530961952776366),(1615,911162558709727164256689332241),(1616,1085489570484134048),(1617,186923352809492),(1618,9408924972660920205478),(1619,990910678767501457),(1620,999920078052401305),(1621,10330415389101976133654),(1622,122060555944017),(1623,71335183677961896854094021),(1624,306277763567206420),(1625,72241508932122967436157078),(1626,27649843304),(1627,66527433572374),(1628,1085489570752233617),(1629,140204712566941),(1630,8449455562006669197445),(1631,74357719601440902302261449),(1632,9408884439714182586569),(1633,887308094182588581),(1634,1148555360108077278),(1635,8191345279406211408032),(1636,8892384605701603426437),(1637,71335183677961894706446504),(1638,67103352914401348931543190),(1639,1387144422915194909),(1640,1085489570752569504),(1641,70126147096801536703266948),(1643,22885113960),(1644,96716463925156081215733777),(1645,1148557008569901229),(1646,4501446939737518915604),(1647,999920078052122781),(1648,9150670550130689835160),(1649,8707908163813707849909),(1650,9334917296341484306460),(1652,127008962560169),(1654,1148557009375502556),(1656,9408924974860010840272),(1657,83021718822982),(1658,846853753535581451415523672156),(1659,1044962122512498852),(1660,8117540284314816872607),(1661,9371950412021949014169),(1662,911162558709727164256689332265),(1663,1535741218305245192),(1664,423355958836772884),(1665,1062977070777794597),(1666,66527433351190),(1667,8892330563606056345760),(1668,11806776465076047544368),(1669,981897982155882520),(1670,1053962173599522951),(1671,1080990362527146057),(1672,188022595510297),(1673,9335178529861501706414),(1674,626470204209004165997714604097),(1675,576527279065391129),(1676,1139540463332106397),(1677,131957436235919),(1678,1468218013576126470),(1679,2341883671098708059431216075860283890906135945803072585732),(1680,1139536064883048548),(1681,130305551278212),(1682,1148555359436914878),(1683,9408979023553701380196),(1685,32040224014508261408079938),(1686,68623971428222434803313331176362025026),(1687,127008962322503),(1688,8892123361184792559752),(1689,16912916504),(1690,16911859736),(1691,9371702663459204046949),(1692,311992929939422357805041467422),(1693,10773348927599706152964),(1694,1148549312122667180),(1695,1139548160517439645),(1696,1085489569745600669),(1697,111225898279992691584786471),(1698,1148538865151713440),(1699,36573991008492343938850841),(1701,314468810017930061361778638892),(1702,1053962173599064197),(1703,9335178533160036696237),(1704,1261043631872221192),(1705,9150292209824074612856),(1706,16912818200),(1707,188022796836871),(1708,1108016365720871081),(1709,544759510679549850211432243333),(1711,247607956756593339174915981316),(1712,14093889002892771844158),(1713,16712130686),(1714,9335137999664684048585),(1715,262470492037476332790507159556),(1716,9335047910074916995096),(1717,8744747577974843482260),(1718,1067459227310989472),(1719,188025011822665),(1720,30226798274494133749325845),(1721,423374101181308948),(1722,864795044384989340),(1723,1648379043718479921),(1724,1135012667871666289),(1725,2150158270770895451292580360273924),(1728,130857387729065),(1729,113263121064073),(1730,74357830308926942525276326),(1732,262470492037476336092599304198),(1733,544992735690924057),(1734,1261037034399776776),(1735,1950072384023330824),(1739,1148555359906750654),(1740,23576710133423741717233668),(1741,22953058326),(1742,89466672372950071207338009),(1743,109411541450873),(1744,71335183677961894102401192),(1747,1107989973884518423),(1749,22952861790),(1750,1107983376008601623),(1752,17114808479),(1753,96718788507646094452588575),(1754,1531279403542552601),(1756,1387199398966370324),(1757,229252738228249),(1758,1062975421309026341),(1760,1878056574850080793),(1762,89464348029149190027550728),(1763,153933305765896),(1764,123315119551120691390152770),(1766,1032553218662287141958863921200),(1767,188022797246543),(1768,108310486261780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188a58dc7291275 0x11fc2998ca3099e 0x2c6c45789ff11ce 0x287c45687b713b6) (w 0x107c45488911142 0x292c2938529096a 0x251a311c6cf1146 0x1ca45c58b8d1412)) (q (w 0xe4c1cf894496bf 0x1ce45c288231422 0x7945ef81270256 0x107c29385610c46) (w 0x224445789ff0a52 0x292c4508a1f1152 0x1b3c45687b71146 0x10cc42a886f16be))) (q (q (w 0x228c52585290872 0x15dc58846238d9e 0x17c51184490a5e 0x181c09f840902a2) (w 0x251624a844e90df 0x205442e8b118ace 0x544095847f03ca 0x1124511805f029a)) (q (w 0x25bc1bd819696fb 0x26c5eb87c1072e 0x1cb40a8874d04ae 0x49c09581e50e72) (w 0x21bc5be853513b6 0xfac45687890ef6 0x158442a88a1143e 0x149c25a841f085a)))) (q (q (q (w 0x292c29484390866 0xb9417786cf1146 0x276a1bdc60705b6 0x79440a885d1622) (w 0x5340a8812b08fe 0x12d420f88ad0ef6 0x228c52585270a52 0x17643a9867490df)) (q (w 0xdc24280df05aa 0x21ba01bc31f024a 0x7fc01bc03700be 0xdec53189470a2a) (w 0x24c31182d905e2 0x10b442a85ad027e 0x292c29484390866 0x1692049c6cf1146))) (q (q (w 0x2ccc092c51903fe 0x292c293856110de 0x1b1c2a084391146 0x10cc42a893d027e) (w 0x1b3c4518a4b0a52 0x277417888ae86f7 0x1edc049837b16be 0x22444508a1f115a)) (q (w 0x10e421988551152 0x1b3c4518a4b0a52 0x133c400844e8127 0x10cc29384b50952) (w 0x228c5258ca30a52 0x2f7c0f280610d9e 0x48c2998535029a 0x287c456877b0126))))) (q (q (q (q (w 0x1ea049c6cf1142 0x25fa1bdc49d0e96 0x17664c0858d17a6 0x1274537857d1301) (w 0x14bc23f85771946 0x10b44bf8b7d0a6a 0x149c29484b5083e 0x25d44b8860712ee)) (q (w 0x287c456877b00da 0x1b3c4518a4b1142 0x534024844e8c47 0x209c23f88110a6a) (w 0x129c65187f5093a 0x1dec311897b16be 0x22444508a1f115a 0x12d420f88551152))) (q (q (w 0x14a421c84330a4e 0x25dc36788a31496 0x10cc31144a78126 0x228c52585290872) (w 0xda311c0930d9e 0x25d408f8bc11916 0xbd446a851503fe 0xb64311897b16be)) (q (w 0x10b42d6813f094e 0x25c442a89330872 0x228c52585290866 0x18ba01bc0930d9e) (w 0x11fc39e853500c2 0xaf41d2840a8127 0x3714130824304e6 0x113a08fc1410286)))) (q (q (q (w 0x14cc253c535099e 0x1cc43f387a5023e 0x24c40a81050e66 0x1b2a311c10901f6) (w 0x18be2998535099e 0x2054317812b0c45 0x22b43db87ff0126 0x42436788a1143e)) (q (w 0x2a641de462381f6 0x24e4611823f0ea6 0x50c094821904c2 0x247418f85bd0246) (w 0x1edc20f84231a0a 0x1b3c45183eb115a 0x14ca211c10501f2 0x1f9c3d28545023e))) (q (q (w 0x112c3998731093a 0x178c60b8aef089a 0x188c4b2843315ce 0x1ffc19484230126) (w 0xfac52588ad0f6e 0x207c4508a1f1146 0x42408286cf1156 0x308c4fd442381f6)) (q (w 0xfd438e462f924a 0x252c50c86610b1a 0x24e61fa8c08915f 0x22bc61189131262) (w 0x1ef45fc862f8c5e 0x113c12f84970432 0x32dc29781430252 0x28bc50f88ad0f6e)))))) (q (q (q (q (q (w 0x41407c86cf1142 0x2c466bb8c1894c7 0x2e2639289090afa 0x18a43e24ba18f7a) (w 0x97c10c862e8f8b 0x129c07c81430252 0x90c53187c51742 0x3c40a88890f4a)) (q (w 0x1cf439987310e72 0x287c45687b70652 0x41436788a1145e 0xb9433c80fb0212) (w 0x2c443de44a785b6 0x1a7c3844a639106 0x222424e8d770ece 0x28bc45183eb1496))) (q (q (w 0x1d9c3e6469f9142 0x19741c188810d46 0x1f0c0b18c190db6 0xfac525869f0f0a) (w 0x2f3c4508a2f1146 0x97c10c862f0af2 0x13c20484010806 0x14d46a8814f099e)) (q (w 0x129c09580610a66 0x287c45687b70ef6 0x3e436788a1145e 0xb9433c80fb020a) (w 0x13fa0b1c42305b6 0x1134225873d106e 0x259421985e315de 0x22ac40f88a302c6)))) (q (q (q (w 0x19e407d81090d9e 0xef20b1c42305de 0x11a4303857714e2 0x26c429785610252) (w 0x2f2c68288fd1372 0xb6417781630842 0x228c525813f0846 0x22ac40f88a1143e)) (q (w 0x2f4c50841638d9e 0x2fe44a38a130b1a 0x1f140a38c2105e2 0x4ac2108739001e) (w 0x1edc65b852f1a2e 0x22845178a1f115a 0x108e07d81090d9e 0x251c5088bd31425))) (q (q (w 0x47c61082f11712 0x22243f387a50f8a 0x1ccc3988739001e 0x4ac094847f1b8a) (w 0x47e2bb8a2f0286 0x178c60b854517d1 0x25942198ae7089a 0x207c45183eb1496)) (q (w 0x11a626781091156 0x284412f83c117b5 0xbc4030804f1256 0x133c23486231b32) (w 0x1edc3ff811f0a6a 0x1b3c4508a1f115a 0x108c07d810901f2 0xdc0b181051636))))) (q (q (q (q (w 0xaf413d411f8652 0x37141308b851046 0x27144af814105e2 0x2c6c08f89bd1a0a) (w 0x22b43db832902c6 0x47e01b81050d9e 0x58e1e085731819 0x7dc4c08b4b1265)) (q (w 0xf042b98163147a 0x245c07c85ad12fe 0xde08f8037020a 0x366208fc4370a45) (w 0x3ec08484cf08d2 0x2a0c2c587e884f7 0x3392211c9a919c2 0xdfc3e344a7876a))) (q (q (w 0x28244d7437f8d42 0x1a7e1a7862f926e 0x30c21bcc3790f8d 0x181c1a685db17b2) (w 0x268c4d4831f0d8a 0x169c1a7806d15b6 0x1c8c1e483790e8a 0x28bc19487070e1e)) (q (w 0x1e1650f852f0892 0x181c12786650bbd 0x1c8c37a89a91576 0x2aec37a48fd80da) (w 0x23f438683d90566 0x11245178adb1346 0x1b44508a1f0a5e 0x1e1436b86db14da)))) (q (q (q (w 0x48c01b85ad0d3e 0x1ce429385610252 0x366426887310fe2 0x292c29484330872) (w 0x32dc093812b1146 0x1b3c4508a1f0a5e 0x1e161a789ac8d3f 0x90a34fc0370d3e)) (q (w 0x23f612f8263056a 0xdc4afc4a717a1 0x23f410c810501f2 0x49c08487310f4a) (w 0x32dc095869f0286 0x1e1436788ad0f6e 0x14542d0469f806e 0x214c26787c894db))) (q (q (w 0x12d4651856713b6 0x228c52585270a52 0x1cf4030814c93b7 0x15fc3174a7188fe) (w 0x242274b118afa 0x11fc538880f0a6a 0x2694588849d0f9a 0x228450f88ad0ef6)) (q (w 0x149c29484b51946 0xd3c36788a31496 0x292c29484390866 0x1e163c286cf1146) (w 0x14d4027c04f04bd 0x23f25dac12b00c2 0x1cc429a87a50286 0x22b43db8bb504f6))))))) (q (q (q (q (q (q (w 0x3ec08488a1143e 0x3e44af89ac9797 0x1e145e58219020a 0xd3c367869f006e) (w 0x25aa20ec037083a 0xdc20e869f869e 0x15cc6708bd4806f 0x9bc3e3441d8412)) (q (w 0x23f43a2826f8456 0x324c3d2879f0a8e 0x1ce425580750896 0x49c23f8c3b0e62) (w 0x287c29784210256 0x8fc2f04785896a 0xbc4cf825f0c02 0x16ac3c28435004e))) (q (q (w 0x14bc22489a30d8a 0x2f2e4d289a1143e 0x2f2a356c6110d59 0x149c19488ad0f6e) (w 0x228c52585291142 0x284a5e5ccb70d9e 0x28f45ecc9f1175a 0x1e125edc31f1252)) (q (w 0x4ac093800f0f8a 0x1e1650f852f0842 0x113c24a81e50acd 0x1e943d5880d1026) (w 0x9c0178bdd11fa 0x1d4a5f2c785086a 0x2fa64a58a19063e 0x14a425a8be51795)))) (q (q (q (w 0x1edc3bd83290a4e 0x14bc4518a4b115a 0x4ac36788a1143e 0x9b41214bcb996e) (w 0x34ec115826117cb 0x15cc5ed4bed91fa 0x24a618f89290782 0x1ce43d2879f17d9)) (q (w 0x4240a18bdb8e62 0x1edc01b83291796 0x32dc0958127115a 0x228450f852f0842) (w 0x1eb447e4bcb8d9e 0x2f2e1a78bca97f7 0x1f145fe84cb0939 0x107c23f800f1876))) (q (q (w 0x1f22605c52d024e 0x1f22588c9a51622 0x1024494857d179e 0x214c58882f10802) (w 0x15f45f444098ace 0x28bc2048a070c3e 0x2362204c23f0246 0x7940f1899f14da)) (q (w 0x107c2b085770812 0x98c12f84350252 0x76401387b7005e 0x18c425a8c0b17ba) (w 0x22ac40f85291946 0x1dec19480371142 0x228c5258527115a 0x10261a78bcb0d9e))))) (q (q (q (q (w 0x2af44ec8a6d11c9 0x1d4034806f03b2 0x14d40a68bdf099e 0x158420f84b50812) (w 0xdc29385291946 0x228c52588ad0ef6 0x15dc36788a1143e 0x2dc05344099796)) (q (w 0x5ac0b688690512 0x257c0d38039054e 0x26b40fb83c1035a 0x2de03689371236) (w 0x4240a180fb17b5 0x22b43db812b0812 0x24a619480370d9e 0x2dc588c5731359))) (q (q (w 0x1c941de40b79236 0x1ea45f643bd9336 0x160c42f88610f32 0x12642498329077a) (w 0x4a40a18929069e 0x22b43db80370256 0x10240848bcb0d9e 0x1cf469d8bb4877b)) (q (w 0x21a2249c7a10126 0x4ec09e895f046e 0x127425680b7135a 0x26844d28937016f) (w 0x3c1158bb48933 0x287c13887c50f3a 0x1e662678d9884e3 0x1004178879b14c5)))) (q (q (q (w 0x1b2c14682db1a76 0x28bc0a78799176a 0x124c40a8535099e 0x36623cdc271143e) (w 0x21863cd879d80c2 0x1dec2c184990e4a 0x219408280f90aee 0x9c424e84b10f7e)) (q (w 0x42407d8d050926 0xca401b88ad0f6e 0x287c1de8535099e 0x14845e585451142) (w 0x1b3c455881f0812 0x26bc1e08a3c8933 0x1d12494c91b135a 0x1e746a8482d905a))) (q (q (w 0x127425887bf1252 0x22ac40f877b04e2 0x34142498535020a 0x228450f810901f6) (w 0xca436788ad0f6e 0x12642c085210ac2 0x2f2c29a84cf0a8a 0x228450f8409077a)) (q (w 0x2da24cc0370d9e 0x24dc4d285770af2 0x1d42268bda816f 0x257e2c1848f0562) (w 0x133c08280f9016e 0x124c4328bcb0a6a 0x42407d83bd1a0a 0x1edc4508a1f0812)))))) (q (q (q (q (q (w 0x228c5258329115a 0x269401b89a10d9e 0x12742178860816f 0x133c3bd85790e4a) (w 0x9c450f84930a6a 0x1edc08480fb1a0a 0x257c36788a1115a 0x133c4518a4b04e2)) (q (w 0x341424988650a6a 0x228450f810901f6 0x9c636788ad0f6e 0x10241de8bcb016e) (w 0x12642918329006e 0x2de36788a31496 0x126648d8b111251 0x218650c8bd91261))) (q (q (w 0x288a494c06d14dd 0x1d43ce495f8c22 0x2dc2c084991aa2 0x42408288ad0ef6) (w 0x133c682840901f6 0x228450f83bd0a6a 0x167205bcbcb0d9e 0x9821dec4f303b2)) (q (w 0x2da204c25f1a76 0x12ac4df40b7869e 0x1ce442e87c70ace 0x4ac09384b508fe) (w 0x2d456280188933 0x1b446a8c8d1752 0x5ac0518c2a8f3b 0x162c3ce81a7035a)))) (q (q (q (w 0x235428a81f70b0e 0x68406d479d80da 0x2ea44dfc0b5039e 0x852588c8d5191a) (w 0x5b4051828913d2 0xd040d381ad046a 0x14543ce8b11042b 0x25c40a881e911aa)) (q (w 0x126400f8435004e 0x25b4194897f0782 0xc7c091856112e6 0x2fe4036891703ee) (w 0x28bc456877b006e 0x228c52585270a52 0x1b3c45088551266 0x216a24cc0b7196e))) (q (q (w 0x5ac64683ad197a 0x17340e88251049e 0x26041fa87530b1a 0x25cc48b81f70932) (w 0x48c42a8933006e 0x1b405b8cb7063e 0x9c2308c3a8933 0x5440f284988f3b)) (q (w 0x14bc093812b0f3a 0x1dec4b68037196e 0x12d44508a1f115a 0x228c52585270a52) (w 0x31d224cc0b70d9e 0x944288816f02d6 0x1d4c2e688d503a2 0x26042d1807107ea))))) (q (q (q (q (w 0x132c2be854108da 0x30ec24e845d098e 0xdc09f86c708fe 0x22ac40f897712da) (w 0x15dc2938529096a 0x1b3c4518a4b1946 0x48c42a893303ee 0x1264296812b024e)) (q (w 0x173603680b7063e 0x856036831f0429 0x8541d683f116e1 0x7a446a85151622) (w 0x10d4013897102a2 0x25cc09185cd003e 0x14a4456877b006e 0x228c52585270ac2))) (q (q (w 0x7dc24c85770d9e 0x1b405b88551266 0x9c2308abc875b 0x173629a814d099e) (w 0x26024f4c02702a1 0x9c504847f1b92 0x245c0f2815112fe 0x126465185cd075a)) (q (w 0x25b401b88551266 0x287c456877b12ee 0x149c29484b51142 0x2dc36788a31496) (w 0x14cc65185cc875b 0x12662938529096a 0xeb605b83ad0d3d 0x10ec34fc48b1b31)))) (q (q (q (w 0x1b642ec4b1192da 0x12ac24e837f0e8a 0x1484588842f0896 0x25b439c89770652) (w 0x228450f852f1016 0x12546cc437f8d9e 0x25b45d4c5671623 0x1b3c4508a1f0a5e)) (q (w 0x287c297896d0d3e 0x1d125dac6cf1142 0x151c4c0889906f2 0x12c42ce849d0b1a) (w 0x11bc2a084ab09e6 0x15845da845d0896 0x1b1c297837f0a46 0x228c52589770652))) (q (q (w 0x207c4508a2f143e 0x25b439c86cf1156 0xde648b81f710ba 0x8dc11a8215014d) (w 0x8561e08341035a 0xc7c256897f0ae6 0xdfe2bb893303ee 0x13cc2ce857312fd)) (q (w 0x30ec22e846d0a82 0x207c4b986c706fe 0x25b407c86cf1156 0x15dc48b893303ee) (w 0x18762a2861c976b 0x1874256821512fd 0x14b45da85230ac2 0x25cc0fb83790aee)))))))) (q (q (q (q (q (q (q (w 0x3e436788a31496 0xc7c4998123122e 0x50c1a7847f12d6 0x25b409f812b0252) (w 0x41407d8109006e 0x1dba10ac0b7075a 0x170c2e38371049e 0x16ac300831d0bc2)) (q (w 0x16a44ba87450d8a 0xac455e88030a96 0x25dc4b689710876 0x10b4267844912e6) (w 0x15e42ec42b180da 0xac4226873d093a 0xca4267897712da 0x308c4bf42b19496))) (q (q (w 0x24cc1bf8c8b046e 0x14cc4b989330562 0x1a12158ca1f0a6a 0x1ec4bd8b1b05ea) (w 0x1d2425784b712be 0x1184398879d12e2 0xac46a8805f0092 0xdc4b9896d085a)) (q (w 0x2244456877b1146 0x3ec08480f91152 0x11241d68105122e 0x228450f82150a6a) (w 0xac605b896b0d9e 0x133c4bb896d0c3d 0xc762a28a1f0a6a 0x2fc00c850909e1)))) (q (q (q (w 0x19f442d82890cae 0x5bc0b5816d014e 0x72c0d381ad12f6 0x2d2c392893303ee) (w 0x28f411b82351302 0x12e44bf83c117a2 0x158418e84ad0962 0x4fc36382b10a46)) (q (w 0x228c525803712e6 0x245c07c88a91122 0x14cc2bb83ad020a 0x287c10a85350892) (w 0x2dc4b586cf1142 0x2ea201bc34f00da 0xb0413040b78842 0x8562108d988397))) (q (q (w 0x3084158c62d1709 0x266218ecbf90e4a 0xde649a89971412 0x22621bfc39d0671) (w 0x28242a389311212 0x246c489892f0ace 0x63c19c43ad924e 0x4fc01b836e8c3b)) (q (w 0x1c8c33e462d8d8e 0x257e00d889a8edf 0x12144a980850102 0x1dbc4c983110c0e) (w 0x235c28a85a10b0e 0x54447e81e30b6e 0x1b44c68201085a 0x1c1c5e68bc4810b))))) (q (q (q (q (w 0x264c39186830e1a 0x235c28a84850c0e 0x1344042805f00de 0x127468e898d098e) (w 0xde457980b70ac6 0x1dec4c78935132e 0x224451788ad0f6e 0xfec22481291152)) (q (w 0x1e9423f885d102a 0x49c09587310fe2 0x287c2978421196e 0x12d421685611142) (w 0x14a421985ad0a4e 0x21636788a31496 0x1be44a587531431 0x3b411f8723016f))) (q (q (w 0x1f040c182df15aa 0xc641c9863b0746 0x189431a829b062e 0x351c1108aff0672) (w 0x1edc09f8433010a 0x22a444888ad0e86 0x21fc1fd81290246 0x49c39c87eb08fe)) (q (w 0x228450f852f0842 0x12d42b08cb70256 0x228c52585270a52 0xafc06840858d9e) (w 0xc643e082dd04c2 0x7bc24d85470e8a 0x282a076c567013a 0x281c1ec8a090e1e)))) (q (q (q (w 0x18ac13a86271286 0x158c0c78c93143a 0x1f8447e821b01da 0x30ec0a8845f0896) (w 0x1dec04287850f3a 0x22b43ad87430f6e 0x1ce41fd8129145e 0x1e943c7847f10ba)) (q (w 0x1cb43a687310fe2 0x287c2978421024e 0x12d465b812b1142 0x228c52585270a52) (w 0xbfc5ea40858d9e 0x69c0b68bed0b5a 0x265c2b983bb0836 0x1b449a83e50412))) (q (q (w 0x3e40858ae90286 0x1ce43d2879f010a 0x49c45687b70e62 0x108465b81290256) (w 0x1b3c4508a1f0a5e 0x2d42c3895e810b 0x145463385a109da 0x78c5c888d70c96)) (q (w 0xeec1dc89190472 0x262c4cb83e50836 0x1b40ec89351312 0xf6624d856681db) (w 0x1f8c3f5875f106a 0xc640c7828f0746 0xfec0768aff0672 0x98c15a82d90ac2)))))) (q (q (q (q (q (w 0x10d421c802f04be 0x149c294842d096a 0x7c084806917ba 0x32dc094862d010a) (w 0x22b43a187b70ef6 0xdc36788a31496 0x263c60585cc810b 0x126e20f8631143e)) (q (w 0x18ac314831b0e89 0x14d40a684990f3a 0x15041de815089db 0x30ec22e807517fa) (w 0x15dc09f81270a5a 0x126c276841f0c62 0x15846518631143e 0x149c29484b5083e))) (q (q (w 0x11fc6e48378877b 0x235a24dc98f0252 0x2f7c03781d914da 0x15dc579849b029a) (w 0x12d420f85611946 0xef42d685270a52 0x228c52588ab103e 0x1b3c45088ad0ef6)) (q (w 0x8fc05b44ed8d8e 0x18ec2be82df15ae 0x21fc24e81230252 0x29c439c87c117be) (w 0xc641c98b59031e 0xce44ed83170636 0x189431a85af15fe 0x1edc2768d470442)))) (q (q (q (w 0x328c31883eb0e86 0x14a425a841f0ac2 0x22ac40f83bd0a4e 0x22b43bd88a31496) (w 0xdc36386cf1142 0xbc453140b7810a 0x15f4484814705b6 0x1ccc1bc8dc50e4a)) (q (w 0x4ac09481430e72 0x228451788ad0f6e 0x263c4c280fb0d9e 0x15e41bc43bd8216) (w 0x2e241bc44ed9a22 0xb941788c211aa2 0x1cf4049888100c2 0x261424e87cd0fa2))) (q (q (w 0x32e2049c4ed131e 0x53c46b899303b2 0x188c03082ef05e2 0xef429a846904f6) (w 0x22b43bd89970ae6 0x15dc36788a1143e 0x9ee085898515d2 0x10721dec7390f8d)) (q (w 0x260c4cb841d8776 0x4fc36385ad04f6 0x42c57480f90aee 0x235c65c899284f7) (w 0x1c940a382ef05e2 0x4a449a837903ee 0x265c2b9898f130a 0x11a6030844e828f))))) (q (q (q (q (w 0x1c9425887bf0f36 0x292c13883790a46 0x2054455881f1146 0x24c4c2827b0926) (w 0x2ba40a38535099e 0x28bc08580fb0aee 0x1dec3db88a1143e 0x11a2049c6cf115a)) (q (w 0x133c0498d5100ea 0x15dc3bd81470a6a 0x287c4c28493102a 0x1b3c45687b71142) (w 0x42c13d8ae901f6 0xdc08580851306 0x540534093816e 0x1b8c2a085010a2a))) (q (q (w 0x6b42cf82af0c96 0x128c1dd86f50b42 0x29e03682090ae6 0x51e00a801912bd) (w 0x262c04980a7132d 0x3e40858ae904f6 0x1b1c09f8037016e 0xdba049c0850aee)) (q (w 0x7c07680b7827e 0x15840428bdd0366 0x10e421a8527085a 0x98c16c877b029a) (w 0x292c0848529005e 0x1b3c45687b71146 0x24c03486c7006e 0x1d843d288fc81db)))) (q (q (q (w 0x98c13dc2b504e3 0xa044f9446984be 0x11a44a183e50927 0xc5c18c828f016e) (w 0x8fc0768aff0672 0xbc091825f04c6 0x2f74294814d0366 0x24c000810900d2)) (q (w 0x1d0c3db877b010a 0x1b3c4518a4b115a 0x1272042c6c7006e 0x112c24e409397f6) (w 0x4ac093847f1876 0x89419c40b78842 0x151c14340ed8736 0x1c9448488990e1a))) (q (q (w 0x3b423f82878e72 0x49c25a810b0872 0x25b458844ed8256 0x49c4508a1f0a5e) (w 0x10cc21c8cb70256 0x2144b4810b0a52 0xdc36788a31496 0x2e043038bee8b5f)) (q (w 0x1f043b782b312f6 0xce450e82250b6e 0x25dc0f1818f11aa 0x1b421989710216) (w 0x1d363038a228c47 0x25ec3b787231a3d 0x188c0a8805f0e9a 0x3474268897f0ace))))))) (q (q (q (q (q (q (w 0x1dec2d7849d12ea 0x224451788ad0e86 0x12d421689771152 0x287c29784490a4e) (w 0x18b409489331142 0x25c409581270e72 0x11fc42e88150866 0x25a408585290872)) (q (w 0x32dc36788a31496 0x1764042896d006e 0x21465b81291266 0x256431f851a8b5f) (w 0xeec06385a50406 0x7bc4bf85410946 0x158c3c7845d122e 0x4fc05b87311876))) (q (q (w 0x12d42b0897712da 0x8041fd812b024e 0x146e4b981291266 0x1a9c53b8aed0699) (w 0x176603686f50836 0xce418b839312fe 0x54428d802f15fe 0x8041f285af0f3a)) (q (w 0x4ac09489330c5a 0x32dc2978123024e 0x287c45687430ef6 0x12d42b0896d1142) (w 0x25a408585270a52 0xdc36788a31496 0x283228dc0850d8e 0x14d40a68bdf0092)))) (q (q (q (w 0x276a2d7c74b08fe 0x2f7c024807b03c6 0x1d2c23f8535029a 0x22b43bd857d093a) (w 0x149c25a88a1143e 0x14a421984391946 0x1b3c4518a4b0216 0xf9c5d2897e8c47)) (q (w 0x25b431189810d86 0x21401b896912ee 0x1e16316851b0aee 0x1b1442d80550699) (w 0x63c48b897502d6 0x41c57f8339062e 0x11fc00f8027005e 0x24cc091810b12da))) (q (q (w 0x11ec55c478f8252 0x338435785410a16 0x282438d859f0b42 0x12742be89810d86) (w 0xf940e881d50f1e 0x48c09489330402 0x18b43c2849912e6 0x1dec28d85771946)) (q (w 0x228450f88ad0e86 0x10b42b0897712da 0x42c2938529096a 0x228c525808512d2) (w 0x1b1c09f80370d9e 0x944298403780da 0x4742d38893120a 0x38c07381630e8a))))) (q (q (q (q (w 0x23cc52d831f03ee 0x22f43d983c90cae 0x23c448787251132 0x28bc00588f911f6) (w 0x16b450f852f009a 0x2e54190886888f7 0xc40ad81ad0106 0x20f4102811b094e)) (q (w 0xc64cf891b135a 0x221c6108a050cb9 0x22f41e8844f1026 0x28bc5fc87251132) (w 0x125450f852f009a 0x46c01889828237 0xdc2a3856308f6 0x1edc65b81231142))) (q (q (w 0x1b3c4548891115a 0x10e42d684b50ac2 0x1b5c52f411b8866 0x214c3e484d10e0e) (w 0x28bc00588f10ace 0x243c50f852f096a 0x10346e289088643 0xc740f3818f00f2)) (q (w 0x12743e8874b1842 0x11ee3928bf90016 0x292c29385610de9 0x1c9438386d71146) (w 0x146e36788a1145e 0x2aec127831f0501 0x358448283c90a36 0x243c190847b09a2)))) (q (q (q (w 0x22b43db87ff0246 0x14bc0268527096a 0x10cc21c8cb7143e 0x28bc4518a4b0a52) (w 0x1b439286cf1142 0x26a2140c8f911f6 0x12a2190c7231052 0x11ee00587c908f6)) (q (w 0x20a2254c2f11409 0x24d44c9851b83f6 0x13446b083d30952 0x2bcc4c1872508f6) (w 0xdc08d828106a6 0x28bc45687b70ffe 0x12d42b088a91122 0x287c297804d0a4e))) (q (q (w 0x10e42d68cb71142 0x228c52585290866 0x32ec487411b8d9e 0xa0647c891111e2) (w 0xf044d38a3d13c5 0x90c13683ad040a 0x23f403c82ef04ba 0x20343d6874b0b66)) (q (w 0x205440988af0e8a 0x18cc073812d101e 0x1ca449d8d99089e 0x12d42b08a2f0016) (w 0xa0450f852f009a 0xaf41d2840c875b 0x974121827304da 0x16cc47e807905de)))))) (q (q (q (q (q (w 0x1d143f287ad0e96 0x113c073880f102a 0xeb4026800b1b32 0x48c0188a1f0a5e) (w 0xc614085ad0ac2 0x34341d2c01512bd 0x81410185a51686 0x2bcc4cb89190a76)) (q (w 0x151c2b182810062 0x32dc01b84950a86 0x22b43db87ff1142 0x10e42d685610d9e) (w 0x23ca018c06d0866 0x11ee09683ad9412 0x2aec482866f18d9 0x243c0368a49147a))) (q (q (w 0xdc47c89110953 0x292c293811b0ac2 0x278a298c6cf1146 0x1202316c93d1412) (w 0x14c2319c6070a26 0x1ca467e478586a6 0x18cc3cdc9930f1f 0x112426484d1131a)) (q (w 0x1cf409683788f8f 0x260c29d87c7093a 0xdc005878515e6 0x12d421688a91122) (w 0x228450f852f009a 0xc421c85ad196e 0x292c29385290236 0xc629886cf1146)))) (q (q (q (w 0x280208dc34f11f1 0x32dc391868309a2 0x22a444888ad0f6e 0x1b3c4508a1f0a5e) (w 0xe92298c4330872 0x14c44cc891f0b0a 0x13cc28a88d705e6 0x2d0c4c985a50406)) (q (w 0x2a4429d88291952 0x46c1b28af3132e 0x1b41fd85ad006e 0x149c25a85610062) (w 0x1b3c4518a4b0a52 0x1d140738d988063 0xc431584970c52 0xdc00584390866))) (q (q (w 0x1344518a4b0a52 0x1b3c4508a1f0a5e 0x79c03c4031996e 0x25142b3831d17da) (w 0x20043d0874b10ae 0x202c40488050f46 0x12d4517843b1006 0xe9650f852f009a)) (q (w 0x1d1420487a10955 0x296c2f280e7047e 0x151c45e87b30cae 0x2fb224bca2f0016) (w 0x1f2441387970f4e 0x16ac36284970a63 0xe942258461120a 0x13422484b50016))))) (q (q (q (q (w 0x1c944818a1f0a5e 0x1b3c45088ad0f6e 0x14543564497996e 0xbbc17888cd1216) (w 0xbc480826305b2 0x243c24b8435004e 0x240c36788ad0f6e 0x23e42b084a8892f)) (q (w 0x2fb224bc4971222 0x118429844a98f5a 0x125c294474b8896 0x1b3c4518a4b0a4e) (w 0x125c08d88fa892f 0x1e161a98982892f 0x16a425587970951 0x39c23087450953))) (q (q (w 0x2c3d98a5b074a 0x287c297804d145e 0x1d2c1d247978e4a 0x12d400587970a8e) (w 0x1e1450f852f009a 0x228445687b7196e 0x1e9412143a58d9e 0x1e145fc82e50ec2)) (q (w 0xbc131825f056a 0x22b43db83a5004e 0x287c297804d145e 0xe9665b86cf1142) (w 0x30ec096835306f1 0x1d2e25a800b009a 0x12a43a285470a61 0x112c2308bdb01ce)))) (q (q (q (w 0x13425a800b0e96 0x262c67689928953 0x12aa298c9971332 0x204c3f0474b97f6) (w 0x12542a3844f0e8a 0xbc41a985308ec3 0x9c01782630f0a 0x22b43db8cb70952)) (q (w 0x228450f852f0ac2 0x359a1d2c3a50d9e 0x14a2254c4350896 0x228c5258527074a) (w 0xdc01884970d9e 0xc401b849706b2 0x125e3928bf6874b 0x1e1639482f1174d))) (q (q (w 0x1e5e4ff8ced140d 0x125c50587c78f0a 0x15844548891145e 0x22844518a4b0a4e) (w 0xd944d247e58d9e 0x241c4c789e70fca 0xc601b8031074a 0x1d12143c73d050d)) (q (w 0xd9c48843a586ee 0x23ea1b3c8f9121e 0x9442f047e586a6 0x2fcc31a8c128fd7) (w 0x15946b347f18df2 0x1f92400c10d0ac6 0x1f92402c0370e4a 0x84452d480d806e))))))))) (q (q (q (q (q (q (q (w 0xf04478810d031a 0x846072800b0726 0x14842b080f90fe2 0x1ffc01b8353009a) (w 0x14bc45183eb115a 0x22840188cb7143e 0x24123f8c80d0d9e 0x1c1c1448657042e)) (q (w 0x1be436b86e50b82 0x2f4411a806d0dea 0x3e401b89030422 0x28bc45687ff0ac2) (w 0x228450f852f009a 0xc44028cb70d9e 0x98a108c7f1101a 0x8422e0c0230056))) (q (q (w 0x84601b8d3306a6 0x170416d82e504e1 0x1fc602680230056 0x1c541f78d6b0d31) (w 0x14641038cb9069a 0x2334485831f0d86 0xd4c036891111e2 0xb6417782f1047e)) (q (w 0x8c01585c104be 0x48c2b080f912f2 0x1b3c45687b7196e 0x98406980788e2b) (w 0xf3c1e582431842 0x1324269844b037e 0x1d243d287c51002 0x296c3988739001e)))) (q (q (q (w 0x4340c68191030e 0x1edc072800b0e2a 0x134456875b0f16 0x1b3c4508a1f0a5e) (w 0x18a43a24079996e 0x82c46841918c56 0x1e43f2471583f6 0x84601880370422)) (q (w 0x842402c3531221 0x19f2406c329069e 0x4c242bc4c909a2 0x241c47d831d03ba) (w 0x77418e488781ca 0x118441e8cf4863b 0x228c525852300be 0x23464508a1f0a5e))) (q (q (w 0x221a49dc42f0939 0x1ce4398876b06a6 0x148c016876301ca 0x2c40688a31496) (w 0x28bc50f852f009a 0xc465b86cf1142 0x1ef23b5c0370652 0xd3c3b542dd85ba)) (q (w 0x86c1cd83388ed7 0x98c1fe8b08901b 0x9c01783370672 0x97416087bc910f) (w 0x103438683310736 0x1ce452d8c2107a6 0x2c08881010e66 0x12d4443828692bf))))) (q (q (q (q (w 0x221e3928529101a 0x269e3b586c706dd 0x1d8c52d87390639 0x394026800b0fe2) (w 0xc44c7898317f2 0x22b43db876b006e 0x228450f852f145e 0xce218eccb70d9e)) (q (w 0xf523f8c21b051e 0x2f343de43d58db6 0x1b6424e4a018fe2 0x2816386870b09a2) (w 0x98c3518b590f39 0x1ef410d83370672 0xf545008a0507ae 0x23f410c8b909403))) (q (q (w 0x267c59c84610c7e 0x18cc4d14a0d885a 0x1c8c4d48a0d0a76 0x1d0c3db88871402) (w 0x112451783eb115a 0x14a425a842d0ac2 0x1ccc4518a4b0a4e 0x13439887a50e7a)) (q (w 0x1b3c4508a1f0a5e 0x125c4d24633996e 0x2c3198a5a892f 0x32dc50f852f009a) (w 0x1b3c4508a2f092e 0x2b340bc84288c67 0x93c14486e50722 0x195c2f28347068a)))) (q (q (q (w 0x19344cf845f0cfa 0x171c2e486010c6a 0x10b422486c50b56 0x26a439189a300da) (w 0xd1649b89a114c2 0xff4506c7c31409 0x134430f4a6385b6 0x1c9444c870d0db2)) (q (w 0x1184121826089a3 0x1ef440487a70876 0x298c26883d11212 0x2fe43928899999e) (w 0x88410d8393068a 0x4b419b83350432 0x2c31980e30636 0x224445687430f6e))) (q (q (w 0x287c297804d1152 0x22845178497196e 0x149c29484b50ac2 0xd1636788a31496) (w 0x97c18c828f04f5 0x9c19b833904c6 0x14a41a2827b843e 0x292c45687430f6e)) (q (w 0x287c297804d1146 0x22845178497196e 0x2b642f043458d9e 0x1b142d585fd14c2) (w 0x267c5e389a31342 0x112439183211352 0x26a2319c06d0ae6 0x2b1c3868a610cb6)))))) (q (q (q (q (q (w 0x26843de82b307ae 0x1b42b982210436 0x229c14d83a294c7 0x2c22536c3eb0b7e) (w 0xe8c3de833307ae 0x18fc34c4a718fce 0xba446c89a90a32 0x195c5d982d905ce)) (q (w 0x29844d44a9184da 0x12c4199876f0726 0x1c1c2b386a10972 0x26845388a91117a) (w 0x18cc1ea8a6314da 0x1d0c3db88a30a42 0x1344548891115a 0x125c65b8a1f0a5e))) (q (q (w 0x1f9c36788a1145e 0x43c48d8573040a 0x93c33285e48c67 0x2b1c35386af1346) (w 0x26a456d8a6118de 0x15cc22487230642 0x298c47e432180da 0x148c468832107aa)) (q (w 0x1edc48d82050c66 0x1344518a4b115a 0x125c65b8a1f0a5e 0x43c36788a1145e) (w 0x2fe4392895e8643 0x1edc3ff8a5b0642 0x1ccc5178497115a 0x1cc43d2800510ba)))) (q (q (q (w 0x287c297804d0202 0x44465b86cf1142 0x1d12190c00b068a 0x10bc2548d710db2) (w 0xc721a2c1010866 0xc7601b89a70642 0xc86016843317b5 0x18ce01b835911f1)) (q (w 0x14ec28986110901 0xc743b58632934f 0x298e14d863a8c67 0x29c611087fb0672) (w 0x12a41dd856311e1 0x29c4481843b14c2 0x21fc50087231216 0x1cf43998a5b1016))) (q (q (w 0x22b43a187b70016 0x14bc0268a2f07d6 0x241c65b88a1143e 0x149c29484b50ac2) (w 0x202e36788a31496 0x804548cbf10bb1 0xcd4479839307ca 0x2b66091831b025a)) (q (w 0x1edc56c827b1015 0x14bc02688ad0e86 0x241c65b88a1143e 0x292c29385610a52) (w 0x1d32405c6cf1146 0x240448288fd00be 0x16b41108ae717aa 0x1c8c60785d88e9b))))) (q (q (q (q (w 0x1bd448586b30dae 0x14843a64ad994c2 0x240c11085bf085a 0xeec10480f915b2) (w 0x44439887a50ae6 0x128c31a800b0202 0xdc405810f11e2 0x292c45687b70246)) (q (w 0x112451788a307d6 0x228450f852f009a 0x72a3a6ccb70d9e 0x1ef41eb870f0576) (w 0x151c10d87450632 0x1e7425488fd0956 0x28043918a711876 0xfac45687430f6e))) (q (q (w 0x149c29484b5145e 0x21fc39988a31496 0x13439887a50e7a 0x1b3c4508a1f0a5e) (w 0x1340058a5b196e 0x1b3c4508a1f0a5e 0x23d445341cb996e 0x23f21ebc523113e)) (q (w 0xd643a6480b88c2 0x265a18ec633063a 0x26b2319c31d0ed6 0x2fe444c474d8e4a) (w 0x14bc02687b7135a 0x14a425a8cb7143e 0x125c4518a4b0a4e 0xcd43a688a1145e)))) (q (q (q (w 0xc6c36788ad0e86 0x87c110821b0396 0x228451784970016 0x221c4d641cb8d9e) (w 0x125c0e583370636 0x22b43a187b70016 0x287c297804d145e 0x292c2938cb71142)) (q (w 0x243a0e5c6cf1146 0x72e0e5849786b2 0x9c615a87f104e1 0x1d341ea895f1359) (w 0x4440808a5b140e 0x72c24b800b009a 0x22845178a1f0a5e 0x1b3c45687ff0f6e))) (q (q (w 0xdc18e8633196e 0xad63f289828397 0x27944f5894f1459 0x28f218ec06d13e2) (w 0x284c319c92b158e 0x10b418e8b910c7e 0xb04340476b80da 0x2de2160c2df04c2)) (q (w 0x1fc62fe86610b56 0x2e3450c89ef13f6 0xb04395876b110f 0x18f418c87c10566) (w 0x1f842a385630e8a 0x1e7461d84a908be 0x228410c82210436 0x22a444888ad0f6e))))))) (q (q (q (q (q (q (w 0x112425a85610d9e 0x1cf4465887f0e72 0x63c0c481be9133 0x1f041d182bf057a) (w 0x2d64394867b15ae 0xc6461d87fb14e2 0xcdc19c880b0d46 0x21fc3f387a51132)) (q (w 0x1cf439987310e72 0x1e2c3db800b14b6 0x12d41f588ad0e86 0x228c52585270a52) (w 0x228450f852f009a 0x24fa0c4ccb70d9e 0x176233dc9f11412 0x18bc4888bb7041a))) (q (q (w 0x1bd45af86b30dc2 0x30a2ecc67b14c2 0x141c28c850f0032 0x7ec03685a103aa) (w 0x1c745c686e70cd2 0x16341fa89ad0e36 0x243c4a584970d86 0x8841c985d91432)) (q (w 0xc6c0968337066a 0x622061c5610246 0x14bc061804d04f6 0x149c29488a1143e) (w 0x1edc3a188a31496 0x30e65b86cf115a 0xd644d287290f2d 0x241c50587fb13ce)))) (q (q (q (w 0x22b43a180c30c4a 0x292c293856107d6 0x1032061c6cf1146 0xcac3de8c21079e) (w 0x1f842a387450632 0x1ccc39c8c3b0952 0x2c10f822114b6 0x98a0c4c04d096a)) (q (w 0x308439b880b0e8e 0x1cc439c87bd0f4a 0x1340058a5b0e66 0x9ec013846884f7) (w 0x20340c483370632 0xd644d64189809a 0xb043b58469921e 0x18f418c87bd0566))) (q (q (w 0x1f842a385630e8a 0x30ec43f84a908be 0x1cf439987390f3a 0x86410f82210436) (w 0x125e25a85610016 0x18ec3de82df06d5 0x202c61d87fb16b2 0x1ccc398887f0f4a)) (q (w 0x12d41f587b70e7a 0x228c52585270a52 0x228450f852f009a 0xc643518339196e) (w 0x1b3c4568743066e 0x97c138826286d7 0xcdc18c836b004e 0x1ffc0058189092e))))) (q (q (q (q (w 0x224445687430f6e 0x292c29385291152 0x287c297804d1146 0x30c65b86cf1142) (w 0x117c342876a8313 0x19ec2e486350ec2 0x1d142d3842d0ac2 0x22bc50842718a8e)) (q (w 0x117c4fd82611a86 0x864138876108c2 0x9c616d82b30442 0x1f24403844b0875) (w 0x12d42b3885310b2 0x1d143e987bc86d7 0xe541b5854704e2 0x86c110800b199e))) (q (q (w 0xe8c2d487e284e3 0x34aa24bc5470e8a 0xbdc13045a98896 0x197c12180cf0cfa) (w 0x27405981ed0c7a 0x1f2c43c88830f5a 0x12ac3a887570f26 0x118422f87e10fa6)) (q (w 0x125c3a282730ec2 0x2c1b584950a8e 0x1f4441640b3896a 0x1d12067c44b0b52) (w 0x202436f81ed8fc2 0xe64067843b1006 0x86c13880b30ac6 0x4b419b83350442)))) (q (q (q (w 0x2c0c480030636 0x22b43ad87430f6e 0x14a425a88a91122 0x1344518a4b0a4e) (w 0x1b3c4508a1f0a5e 0x2692001c0c3196e 0x1fec4f383590f8e 0xc31289071416)) (q (w 0xfac44885270ac2 0x228c45487431496 0xdc01886cf115a 0x151c0f640038396) (w 0x44400581010e72 0x27da018c32f0442 0x353c5c58d151652 0x1b4394831d18de))) (q (q (w 0x1b5c4158371110e 0x2ce2248d710e8a 0x240c4ea882913d5 0x30e4818923040a) (w 0x2efc52a82050405 0x33b437189111262 0x20a20c4c0c318de 0x2cc6cc4271840a)) (q (w 0xc42b3848b095a 0x22840878221065e 0x217408081110d9e 0x1584005804d000a) (w 0x1a9c37283f88167 0x2e2a17bcc6f19da 0xfec18e82f70c66 0x329217bc06d0e52)))))) (q (q (q (q (q (w 0x27bc5c689fb0bfa 0xacc17b831d9432 0x308412e823f0486 0x20aa17bc3170632) (w 0xccc3a283950a8e 0x43c6b882f70733 0x22b43a187b71142 0x1ce400284490d9e)) (q (w 0x40408887310f4a 0x1a9c1a642f78ac2 0x1b0c13443f998de 0x30a2eccb8b092f) (w 0x125c50c43f987f2 0x102c1e485d907f2 0x9743a3823f03c2 0xc641968c2104c6))) (q (q (w 0x1ce43db87ff062e 0x239a1fcc7290016 0xccc2028d990916 0x44408782f707f2) (w 0x22b43a187b70202 0x6bc00580050d9e 0x298c45342f78ac2 0x2cc17b8be70b7e)) (q (w 0x1b3c45183eb0246 0x21fc080811114b6 0x1484005804d000a 0x12441ec40b38e52) (w 0x217408780b305ef 0x2ce005804d000a 0x11bc32f82570d01 0x20ac25c84b104e6)))) (q (q (q (w 0x1d142a3872b0ace 0x2174087844b1ae2 0xcbc29088cb1112 0xfe6361834c87b3) (w 0x12464888359135d 0x125e48783591af1 0xfba2ecc06d18d9 0x1a7c2b3463380da)) (q (w 0x43c19783d90ec2 0x2244455881f1142 0x44408086cf1152 0xf66005800510ba) (w 0xba617482df0f79 0xfe236fc3a50665 0x8fc15687518c66 0x1b8412e86f50de2))) (q (q (w 0x1244395849705d2 0xb7617382dc8eaf 0x1ccc18b83190ead 0x40408880051196) (w 0x22b43db83d90ac2 0x125a173c00b0d9e 0xccc1c9872b147a 0x1d0c1ec849105ce)) (q (w 0x1446586cf115a 0x2692173c5610016 0x1caa1ecc90706b2 0x18d41c986f9092e) (w 0xb9c11085bf114e 0x158429080b307b2 0x1b3c45183eb0246 0x2c02680051196))))) (q (q (q (w 0xb9e2b989228167 0x17242d58ac71249 0x1d5e036863f16ae 0x1d5c4958ac710e1) (w 0x1ca4216876b05ce 0xacc11f831d00da 0x1b7461087bd04c2 0x10bc41387450dae)) (q (w 0x43c22584611ae2 0x1b3c45687b71142 0xcbc10d82190892 0x1d862b98920863b) (w 0x1dae31f86110b95 0x30ea3cbc5731255 0x1ccc18e869f8d3e 0x13408881010e72))) (q (w 0x292c05985230016 0x1a7a18ec6cf1146 0x1edc18e87ad9016 0x13439887a5115a) (w 0x148c00581010222 0x1b3c4518a4b0166 0x63b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6198651001502234386452),(2,1842008535035191302),(3,262470492037476321796196261893),(5,548888),(6,218256145440774),(7,1805979735667294212),(10,1053962173398220933),(12,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(24,8376865450660464901593900253356038),(27,92367097757721),(39,89464347894028006462652423),(41,122607224676495),(54,235),(60,246385371446122141955693079240657439227925),(66,756671264831381529),(73,402911936814928742439654288027348822458374),(74,30528771416412520993398789),(83,626472621728827217097448947860),(88,389327891109150983242244042177918917541894),(89,175606639126566941252267995202705154039829),(91,2150183033198569307215257116270596),(97,68916888789884433839915032),(103,562167407644506987265062402662039135141938),(116,15975105562108967944211),(118,11363649248705133256724),(126,15237249312708716838931),(131,10330415389651463372805),(141,106113073053720),(143,186923755470925),(146,1085488470972162193),(154,1116976830361927800),(156,1044962122311188646),(163,8634058124478226268212),(164,2508896821557544009736),(169,10884083451182356987920),(170,8892375597402300121224),(172,70376864923670),(177,76472970621166809125200020),(184,76773873955536453938405523),(185,70376864899125),(191,126034354072496121615654953),(196,42041723972167721684606701325936459800),(200,27716837426),(209,36906484864752656242797881522467237937995651031057),(225,67405731727066671241920652),(228,22817562677),(229,6198678032446518968361),(246,1860208755640926258),(249,38884422116382780138394144179387285652),(252,65289410566464070132859025),(257,120960776265888),(264,3894670828974691033363693313622057),(265,1878070870179274802),(266,2878016373705731522564),(267,1071984270167023791),(273,6896266881057523100728178394578948),(276,10773348923201055662084),(277,10773348927599370608644),(278,99135754491495030974652433),(285,37887460549781589250162963966414004372),(288,161630893957126),(289,161631296610310),(291,9076883578782177681577),(293,77077581330140232613699719),(308,71949455215083623415715913666717360164),(311,1000343807017002160010809196548),(312,1085488469965512857),(315,9224227824150619873437),(317,16071195013100942880028690067229474367168468730272531834093572),(320,684616416082755608),(322,6247244621162532862840330308976646),(323,285857938254313010250855316796008561849728771368730628),(328,500916914047738640329096488782097111679042),(341,2596462900193605457090606491222064),(344,67128610250040862891164607874255290397),(346,105557411659800),(352,7464659628803211030386869069488136),(353,130870278536229392593764366),(360,564565947583156974830799167623),(366,14610298719827592028177),(371,1139536064882180124),(372,14610330271413866733609),(379,191322204643356),(382,9150454357554480742416),(383,1085496166010273969),(389,9335137996364538290321),(398,11784762062642192177571700414077907881341262946325),(400,402911603879123101388171277801260608192518),(414,24483404498134713598263300),(418,562167573797939605874769175981462533611526),(435,869278299422359576),(436,84116934918184),(437,2150183034105780180760295616249860),(444,98964502642718),(445,144294678971646626545942575684004740120580),(447,11363487112520337170452),(449,126035017979635242799349786),(454,1108009767241474203),(455,9298023808193998979227),(460,68629671268123720799284829072463904804),(466,1860040526267899954),(467,9150584980634231570577),(468,1053948428361777309),(470,1148557003401183256),(473,9408961004756541432034),(475,9408915964908486393908),(478,19949416080169151068422148),(479,1139543211641315501),(483,113260906021007),(490,14093889002891697938463),(491,8458646320798746945716399993430057),(492,7181172760),(495,1053948428495978655),(496,1148546560793501868),(501,3416421),(503,140203437580460),(507,1148557009911931039),(508,1148522370530853014),(516,6004316231099598000573751083728900),(526,626472621691933728950029844628),(529,2821381864280301323164607100889880085209677888),(530,108311694327940),(531,109411205955716),(532,14631461010),(533,124804368744580),(536,1121515618052923526),(541,11953940561512800755716),(546,112163609419908),(547,125358017388676),(551,1468216364308684806),(555,113263121064070),(556,1121522765616701574),(557,126457663250566),(564,16911958040),(573,9408978971862090571795),(574,1387207095547764756),(575,1842008533156159492),(579,8560262142083443261511),(582,810740302977540228),(584,139646432968728),(585,855781796876566635),(587,1134978032718454808),(588,6937425968304303876740808297332756),(589,3651068964468400042257260734504964),(590,15053020595190753755202),(593,139104060186781),(595,1139514621720789020),(596,2150158270166432550494117516427270),(597,27381235811),(614,6937391310818833278499441258864662),(616,4259615216468468461198438954293855456258932764),(621,1860056472676327497),(623,20737392660),(628,70729687615358670340333718),(630,2341883671007297295333203306412337853087083547556397129751),(642,71939277553794800009076881),(651,9335097462319832539309),(653,1085488469965529241),(655,1144046262788145326),(658,3394507171931082620936),(661,27807802878564067291856908),(664,8117378109641878962228),(667,3468303155425175584788),(680,15237560095721850101786),(724,262473515126851676355277938754),(727,4560967945902894557809460958349235515616821252),(728,911162558709718157058307104816),(736,10920940892388331790341),(742,3813808562813987428627998386580496922729168916),(743,8195039304755601077921806696325164),(746,316932297315451567319388700692),(748,140204713033900),(751,1071984270166769830),(753,27985059917),(782,93090719443434730103742484),(783,32039965719552235623956508),(785,21103948867122305460950014477883211801),(790,1139520665343819806),(791,1139516267297243166),(792,1261030437329993735),(793,17114325164),(797,1639371844329504812),(798,1639370194458083372),(804,72846562326915467196104877),(808,1080994217999302828),(809,1135039063399170220),(810,623994626362167588914137268428),(814,1648379043718479918),(815,1648386740299874350),(819,1148557009711145167),(825,1080995317645164718),(826,1144046262788087982),(827,1144045712428351662),(829,1139536058506838046),(843,66527433555988),(847,247609771141577561431106174980),(850,38690312250155892734410802),(854,9335137994715271078064),(869,807226369961993509482862608425),(872,3568478591213476640663589788721402492726853636),(879,124832954510945070004715556),(905,1567303802917847068),(906,88520953937936),(910,140203706269886),(911,138553767559237),(912,77078245480485830585467052),(918,1751936540138848260),(919,27985149972),(920,1769950938648330244),(921,1787965337157812228),(922,1873515038850056200),(923,11806492703663698731025),(924,1823994134176776196),(925,3318039),(926,1842008532686258180),(927,7748447747163028619411),(928,2810165),(929,3547445),(930,227057339220018),(931,178283313818643190094904737796),(933,732891939018049796746248257542),(934,1135012667871715449),(936,1148515773058433174),(937,1148515772655722646),(939,626473226634490409028865523740),(940,3481873),(941,3547409),(942,15827531609519291531283),(943,1751958533056086060),(944,1139532215181967388),(945,163423802254450953630540414980),(946,3252501),(947,13135613061535890161741),(948,71637415128356456089854150),(949,9335137994714801275044),(951,911162256773433679878044844112),(954,2629913),(956,3514649),(957,3547417),(958,3219739),(961,3318043),(962,111225640025577310529265705),(963,99510097608728),(964,3547421),(965,3547423),(967,911160443089542838655633596457),(969,3318049),(970,3350817),(971,1139542661952045084),(972,28714644866785915709734916),(973,61149356030105994762009228171599577129),(974,247610980067397176060280905734),(976,3350821),(977,3186983),(979,3252519),(980,3285287),(982,3300910478728023610552932731749420266814488580),(985,14093889002893577035807),(987,3547433),(988,124825649438156246720233486),(989,128452426897000134244352014),(990,1783483730447679532),(991,99135754491495030840434713),(992,1819512527466643500),(993,1842030525603495980),(994,1860206555610644498),(996,14352044320389790793794),(998,14499618272979467206722),(999,14794766178158820032578),(1000,14942340130748496445506),(1001,26643038307),(1003,2531609),(1004,160950945671151468505186172948),(1007,51177427936563469212387987540404125700),(1008,27112800355),(1010,105565263495192),(1012,981897982156210240),(1013,9076843046387410583687),(1014,3350845),(1015,3187007),(1016,1148550411634647238),(1018,111225898279992692591681584),(1021,881506399244266231986032812052),(1023,3547457),(1024,262471398731795987425350795270),(1026,139650124464152),(1028,3318085),(1029,6004321182858759103498656648822790),(1030,11363487112520941248532),(1032,3252551),(1033,3318087),(1037,13614165544744260255752),(1038,3481929),(1039,3514697),(1041,38690090808144070703448096),(1042,229256362475570),(1043,14610298737421724516418),(1044,1085488469965537433),(1045,1837537925454839866),(1047,3318097),(1050,3318109),(1053,3023189),(1054,977386682523910208),(1056,3514709),(1058,51683220701204),(1060,3449175),(1062,3514711),(1064,1148557009174192318),(1066,4464580475935166504980),(1067,111225898279994892218916935),(1069,756685010740740136),(1072,9371761210253755842588),(1073,1026900988382969956),(1075,900800198816596040),(1076,864771401797632064),(1077,138548264091780),(1078,1143994578694602878),(1079,113943915122573134908162052),(1080,139104999669917),(1081,3023205),(1082,3481957),(1083,33853944744784538091667500),(1085,1085489570752692425),(1090,126453636186244),(1095,38690090848700107722334225),(1096,3481969),(1097,684627416702812184),(1101,810728206269186100),(1102,981897982155816976),(1103,107598382910851808959569961),(1106,3837251568591855321096),(1107,126034354072493372836585513),(1112,1085494517279432839),(1113,1134992872366907445),(1114,1026930674324283433),(1115,51177427936563469212387987541813526534),(1116,1117012568181407864),(1117,1085493417767805061),(1118,1720445434923434075),(1119,1148554810352263394),(1128,933464823964165435487590809609),(1129,10330361346455935025169),(1133,1144046262788145329),(1134,1044962122311188649),(1150,89471357805394803795492870),(1151,5132046386041928847735396098187420),(1156,14905541226988472623148),(1162,112163609419941),(1167,1148546562806874247),(1172,1148557009375445173),(1180,1148557009375518879),(1181,123314344715802654561312834),(1186,1468223511134265350),(1192,1139543211641372845),(1193,1139543212446818480),(1194,626470506366951372618804306077),(1195,9335178533160573698252),(1196,1139529466739392672),(1197,1085489570483740817),(1198,132506453000292),(1200,9224493560170953719986),(1201,15053034108739421585474),(1202,12101519019901194674201),(1203,32946918338680239438708780),(1207,38690090808144070837764128),(1212,299612925046594095316922966020),(1219,4686017966014822866973),(1224,4650206290807966624812617752350180830123384880),(1230,316949223900316223354356105245),(1235,8892362078356879474841),(1241,66527433359380),(1243,544992734080311325),(1245,8892303531561723437192),(1247,36890296020417848186133457440714326151),(1248,14942340133497141215263),(1249,1144039663100477509),(1251,36574175475913290428973073),(1253,1116972980930379896),(1255,8855464075059792781364),(1257,9372026978707803414633),(1261,933438829660575141922131312644),(1268,10330487447245501399045),(1274,792320315233275877970602598421),(1282,67798375982450341819159346552366448702),(1284,17114833055),(1286,4259616578594857141785841593246817369824018476),(1293,3468303155425175584776),(1294,1387141674538803225),(1295,3383639),(1296,1071984270166614182),(1297,8892375589155761586312),(1298,140203706269907),(1299,136904701681880),(1300,18858360854),(1301,113260906135695),(1302,140204713017564),(1303,3383679),(1304,119858781192347),(1305,1062970470419120180),(1306,1067452075250319412),(1307,138549270151198),(1308,119307280253000),(1309,119305065267224),(1310,140204712886460),(1311,1116981226327506974),(1312,22884892742),(1313,11400664334043095466032),(1314,9335137996365947805872),(1315,51681744683028),(1316,1148557007965823149),(1317,3416405),(1318,8596867351469420511256),(1319,10268180520),(1320,92918933618712),(1321,4295295000),(1322,1144033612632408136),(1323,140204713017532),(1324,3137857),(1325,19948382936384840604368900),(1326,594282856124500891624589729940),(1327,139104999612573),(1328,1139543212245614780),(1330,262470492037476332793191841836),(1331,9408924976509412130988),(1332,1148557009912316094),(1333,9408924974860010389679),(1334,567643494639579544455698294409163197153308),(1335,9408979020804452499637),(1336,60487095108637490171915278097915912212),(1337,9371972920119112179817),(1338,1139548159443640477),(1339,9335106464568734785710),(1340,6490980193471186910252157838426144),(1341,10268082216),(1342,85772174950428),(1343,3416373),(1344,10268532776),(1345,1139543210634739869),(1346,1535760461839237140),(1347,1535756613347213332),(1348,306273915075067924),(1349,3837377684774584614932),(1350,8855464059666629992472),(1351,2596428234244067602451461721817108),(1352,76472675527316921807798422),(1353,139100838273117),(1354,8412616104406569263134),(1355,1080989268317249641),(1356,1144052852475240513),(1357,25300795412),(1358,1135039062794510441),(1359,70376864907284),(1360,9335137999664684245168),(1361,118761215754333),(1362,8892402627796627202245),(1363,8634049118378147750048),(1364,9335137996364538290345),(1365,65289410570967669760229521),(1366,16710533144),(1367,2793769),(1368,4722938507096892891158),(1369,1148557009711120606),(1370,900803498021822473),(1371,279796513545776008663348224020),(1372,623994323983129723818510745796),(1373,1139539361270243502),(1374,2150183033198643116711202311913476),(1375,3837337142482669436936),(1376,9335097462319832735940),(1377,9335097462319832735908),(1378,62871706505693199774892168),(1379,1139539361270186141),(1380,76473745654667421699965096),(1381,1053946229137195173),(1382,1126026915603955899),(1383,1062977070778040389),(1384,12544848947193273139292),(1385,66498705451568411452801171),(1386,89464348029142593159110694),(1390,316932297389292598356305248276),(1391,1085498367650955437),(1392,140204578291884),(1393,89464679944432381115809817),(1394,1950076232515354632),(1395,186923755470921),(1396,98966515687445),(1397,3481897),(1399,99135643779503741924089881),(1400,67102393593621030745907350),(1401,1026930678283411508),(1402,8634116660276118233255),(1403,1044961022799282245),(1404,1044961022798503973),(1405,267426484283635819374929559620),(1406,89464680070542517336350758),(1407,1387137825643986969),(1408,9076816013242291151026),(1409,66497856775238581375606917),(1410,9335097462319832473764),(1411,12544830931145294381076),(1412,14093889002891697963059),(1413,2793753),(1414,72241878047170969931948228),(1415,257506036793989633953746812936),(1417,1950087779065298969),(1418,414348759582031892),(1419,680094123415511060),(1420,38688024583643434395533329),(1422,574472489769213077312093102117),(1423,1121523316177813670),(1424,1126004373065261210),(1425,1148557009711120574),(1426,1040437078246555688),(1427,8191210140627843006487),(1429,186923755315220),(1430,136905708339401),(1431,136904768807128),(1432,8892393620047616409767),(1433,900799093062967305),(1434,1148555360443285663),(1435,8191345279405808418961),(1436,12544812900801583775764),(1437,1080990362527146085),(1438,4219216619733235869011128433573952),(1439,124524082295756912652320816),(1440,107901352276055761768742960),(1441,1139529466739499168),(1442,12544812889798481444884),(1443,139654889455711),(1444,8781442908838572581009),(1445,572023677491863577),(1446,576527279736995862),(1447,75564874335441879278280861),(1448,9076843046387409870919),(1449,576527279736979476),(1450,1035937876733272169),(1451,1139548160853319868),(1453,62870636653088118829883528),(1454,27919114310),(1455,1080934837189615646),(1456,1035953266741813289),(1457,99136086640974748669059080),(1458,1067474072463057056),(1459,1085498367650898096),(1460,1085498367449571504),(1461,99135754491495030840434705),(1462,1080989263015518249),(1463,76776087393675866914365544),(1464,67102393539577835217404049),(1465,316951037510537185169835950112),(1466,8855121781692070961176),(1467,76473266007791356970631325),(1468,9408911461862038323398),(1469,8412616116501197168692),(1470,209542891183330601699414768575994742880940092198912004),(1471,8892375604550803497161),(1472,1139539361538744494),(1473,9076838540037124833391),(1474,4722911454162846089248),(1475,9408947495606255337644),(1477,1144046255405473857),(1478,1135039056150732865),(1479,1080973869852729385),(1480,9335115476717939490980),(1481,1144052859924390009),(1483,1135032463845695593),(1484,1148550411634647209),(1485,11400574283493642354724),(1486,9150490359409638965264),(1487,564567155770944677131247132820),(1488,36907332410166879160191833178629172649411968614444),(1489,27984953364),(1490,1148557009710989502),(1491,13577380161132121882672),(1493,3023129),(1494,1139543212245295261),(1495,22818234436),(1496,1117018059497611305),(1497,732949363141825763389842161670),(1499,106115690905630),(1500,911162558709727164258098479149),(1501,7464243680949863555151115881676837),(1502,8634058124478226407589),(1503,1144034165945630846),(1504,62871559003799854209179781),(1505,22818824212),(1508,14093889002893576904751),(1512,103366241058964),(1513,140204712902815),(1514,626470203840285489743847989396),(1515,1603340298196131876),(1518,1261030437799796741),(1519,4464580457792821968916),(1520,9408924972660920287408),(1521,12618721501777776590870),(1522,161631229501446),(1523,13134550210374026240036),(1525,63477086921934732115682702337174257694),(1526,49187399595453779592100587084940623876),(1527,5132046387553528812586804496818321),(1529,9335043396581295685780),(1530,9335043399330074755220),(1531,1720445434923409502),(1532,14093884495993535733819),(1535,108312969494662),(1536,10330505466592283009044),(1537,9076838520244573429910),(1538,1026940575633997924),(1539,89464348029139843910148101),(1540,1148557009375518910),(1544,386605299826214757733571640212996665507844),(1546,11363649242107861958661),(1547,1603340298196131908),(1549,1148557009375109293),(1551,1837530228068040750),(1552,14905446628855839596585),(1554,9076883579334148505775),(1555,3837377681476855341064),(1556,316932297315451567319388684296),(1558,9408924973760431792305),(1559,9335183041156771053688),(1560,5132058769069615777323930699219132),(1561,9150670547930928717944),(1562,626472622171531067616874700920),(1563,1139543212245352635),(1564,10330307299411780313096),(1565,247610980104290664207699984388),(1566,9335178530949804883988),(1567,15238087035572298956862),(1569,139101979844796),(1570,1080983771162443888),(1571,1139532214645030940),(1572,70126110225837986101665990),(1573,77078245493997728710770894),(1574,8191070525740255682702),(1575,140204444549336),(1576,1144046262788169902),(1577,74961444515344891086233720),(1578,139102919237789),(1579,188025011748895),(1580,7674638256168252850309),(1582,27918336121),(1583,122608969900166),(1584,122608969900183),(1585,14631461015),(1586,51177164272668075623400114352306708486),(1588,4219246330294769081509776649846929),(1589,972891332455694495),(1591,1139548160853319900),(1595,8855464068462723014696),(1596,131404995559591),(1598,139104060407987),(1600,626473226376236005192212324511),(1601,12102005421855090458632),(1602,8855193826645483528232),(1603,1062977070912282788),(1604,1121526065091354820),(1607,1121523316177813639),(1609,6936846556150277311807848685182980),(1610,3837377684774920159252),(1611,85839452097665674579779604),(1612,136905775120448),(1613,1085497268139270320),(1614,9335178530961952776366),(1615,911162558709727164256689332241),(1616,1085489570484134048),(1617,186923352809492),(1618,9408924972660920205478),(1619,990910678767501457),(1621,10330415389101976133654),(1622,122060555944017),(1623,71335183677961896854094021),(1624,306277763567206420),(1625,72241508932122967436157078),(1626,27649843304),(1627,66527433572374),(1628,1085489570752233617),(1631,74357719601440902302261449),(1632,9408884439714182586569),(1633,887308094182588581),(1634,1148555360108077278),(1635,8191345279406211408032),(1636,8892384605701603426437),(1637,71335183677961894706446504),(1638,67103352914401348931543190),(1639,1387144422915194909),(1640,1085489570752569504),(1641,70126147096801536703266948),(1643,22885113960),(1644,96716463925156081215733777),(1645,1148557008569901229),(1646,4501446939737518915604),(1647,999920078052122781),(1648,9150670550130689835160),(1649,8707908163813707849909),(1652,127008962560169),(1654,1148557009375502556),(1656,9408924974860010840272),(1657,83021718822982),(1659,1044962122512498852),(1660,8117540284314816872607),(1661,9371950412021949014169),(1662,911162558709727164256689332265),(1663,1535741218305245192),(1664,423355958836772884),(1665,1062977070777794597),(1666,66527433351190),(1667,8892330563606056345760),(1668,11806776465076047544368),(1669,981897982155882520),(1670,1053962173599522951),(1671,1080990362527146057),(1673,9335178529861501706414),(1676,1139540463332106397),(1677,131957436235919),(1678,1468218013576126470),(1679,2341883671098708059431216075860283890906135945803072585732),(1680,1139536064883048548),(1681,130305551278212),(1682,1148555359436914878),(1683,9408979023553701380196),(1686,68623971428222434803313331176362025026),(1687,127008962322503),(1688,8892123361184792559752),(1690,16911859736),(1691,9371702663459204046949),(1692,311992929939422357805041467422),(1693,10773348927599706152964),(1694,1148549312122667180),(1695,1139548160517439645),(1696,1085489569745600669),(1697,111225898279992691584786471),(1698,1148538865151713440),(1701,314468810017930061361778638892),(1702,1053962173599064197),(1703,9335178533160036696237),(1704,1261043631872221192),(1705,9150292209824074612856),(1706,16912818200),(1707,188022796836871),(1708,1108016365720871081),(1709,544759510679549850211432243333),(1711,247607956756593339174915981316),(1712,14093889002892771844158),(1713,16712130686),(1714,9335137999664684048585),(1715,262470492037476332790507159556),(1716,9335047910074916995096),(1717,8744747577974843482260),(1718,1067459227310989472),(1719,188025011822665),(1720,30226798274494133749325845),(1721,423374101181308948),(1722,864795044384989340),(1724,1135012667871666289),(1725,2150158270770895451292580360273924),(1728,130857387729065),(1729,113263121064073),(1730,74357830308926942525276326),(1732,262470492037476336092599304198),(1733,544992735690924057),(1734,1261037034399776776),(1735,1950072384023330824),(1739,1148555359906750654),(1740,23576710133423741717233668),(1741,22953058326),(1742,89466672372950071207338009),(1743,109411541450873),(1744,71335183677961894102401192),(1747,1107989973884518423),(1749,22952861790),(1750,1107983376008601623),(1752,17114808479),(1753,96718788507646094452588575),(1754,1531279403542552601),(1756,1387199398966370324),(1757,229252738228249),(1758,1062975421309026341),(1760,1878056574850080793),(1762,89464348029149190027550728),(1763,153933305765896),(1764,123315119551120691390152770),(1766,1032553218662287141958863921200),(1767,188022797246543),(1768,108310486261780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x281c4ff857319d9 0xc74505892713ce 0x97218ec729021e 0x16ec610863b17ca) (w 0x22b43db86a30632 0x1cc43d2887f0e72 0x8845eb800b009a 0x34a3e3c8a307d6)) (q (w 0x1ef43a38d1d057e 0xe54131825d013a 0xccc20284070736 0x10cc21b8bd70f8e) (w 0x43c394831d0442 0x22b43ad87430f6e 0x1d3c002881507d6 0x444080804d0e66))) (q (q (w 0x14bc05985230016 0x292c65b88a1143e 0x1ef2069c6cf1146 0x1b74395863d0582) (w 0x35c421788270e8a 0x86c225846108be 0x353c2ec42c1865e 0x336c2ec431d8dc2)) (q (w 0x1a7a18ec31d188e 0x224445687b70582 0x44408087331152 0x13400288cb10fe) (w 0x14bc05985230016 0x292c65b88a1143e 0x34c1ec86cf1146 0x240c1ac89a08583)))) (q (q (q (w 0x1f1e0f880b08c7b 0x1d1c18c874b0dbd 0x195c34082f305d2 0x1cac33c8497063a) (w 0x12b425784b70c7a 0xb044058c3b0922 0x224445687430f6e 0x1446587331152)) (q (w 0x44402687310f4a 0x2cc291800b0202 0x32dc4508a1f0a5e 0xf6436788a31496) (w 0xdba160c10f01a6 0x1b1c1fc83e711a2 0x23ec102891a863b 0x9a418b83e7063a))) (q (q (w 0x48c19480370666 0x8fc1318743196e 0x1b3c45687b704ba 0x232c395431d8d86) (w 0x34c005804d000a 0x32dc4508a1f0a5e 0x1b3c01b81cb0006 0x1b7e1398242892f)) (q (w 0x1b7c395cbe50745 0x1edc087825d063a 0x1e9439987e7115a 0x287c297804d0e62) (w 0x2c08081111142 0x32dc36784910442 0x1d2e01b81cb0006 0xbcc3e5c74711f9))))) (q (q (q (q (w 0x88421984970e96 0x2cc29180d30582 0x14bc02687310f4a 0x22843db8a4b143e) (w 0x1b3c65b88ad1146 0xdc00581110202 0x14c2059c0030396 0x34e0e585610422)) (q (w 0x67620581b70339 0x8ac69d839f052a 0x1e943cf87ad03ba 0x1d8c52d87310e72) (w 0x2c0698523005a 0x1ca41fd80b3006e 0x1edc3ff800301ca 0x228c52588ad0f12))) (q (q (w 0x228450f852f009a 0x3022069ccb70d9e 0x134c0df898d0792 0x20044cc89971326) (w 0xdc0058211030e 0x22b43c580e50396 0x228450f852f009a 0x1ef20c3ccb70d9e)) (q (w 0x982115c3cb079e 0x6fc05682bf0e8e 0x102c1cb81850f7a 0x2c399822b03ba) (w 0xbbc0b08c10815b 0x10dc05684051842 0x1f140c3852315ce 0x1ce400781dd0e9e)))) (q (q (q (w 0x8743b18a5b0e66 0x2cc01b800b0056 0xc072872907f6 0x1e243c587b70ffe) (w 0x1344518a4b115a 0x1b3c4508a1f0a5e 0x235a0b0c0d3196e 0x17c16c82ef1a62)) (q (w 0x8fc515825f04ba 0x199c4c686610bca 0x16f43618a090b4e 0x266447c89971326) (w 0x72c01b82110a42 0x1ca41fd80b30006 0x228c1f588ad0f6e 0x228450f852f0892))) (q (q (w 0x61e0b080d30d9e 0x1d1c1cf80970339 0x3940058263015a 0xbbc3e5419d83ba) (w 0x296c39887a5033a 0x148c573802d0ec6 0x34c0b08bd7030e 0xfac50f852f009a)) (q (w 0x1edc3c587891496 0x228c45080e50ffe 0x2c3678cb7115a 0x34e0598003006e) (w 0x46a0b0c4610641 0x2cc08dc2b506b2 0x46a059c03701a6 0x95c23740d3806e)))))) (q (q (q (q (q (w 0x8ac2b3840d0962 0x43c10d83310062 0x1484005800510ba 0x10341e782428063) (w 0xc641968c2104ba 0x140188399030f 0x217417b8d710016 0xc6087800b000a)) (q (w 0x36640cec48b0e25 0xc410ec00b0423 0x1d0c3db87ff1142 0x1b24455881f115a) (w 0x1ce43998a5b021e 0x1cc43d2800510ba 0x2c072804d0222 0x118c6a18afc8063))) (q (q (w 0xe5410e863b0f7a 0x229c5f388fd0736 0xc41108c17113e 0xfac45687b70a42) (w 0x1b2445488911146 0x21fc42e8733021e 0x44439887a5000a 0xc600580e5009a)) (q (w 0x8ac36e8c210819 0xcc40c887450952 0x10bc405821b065e 0x1e9439c87331ae2) (w 0x9ea10ec1110e62 0x1a7a12bc39b072a 0x3940888a5b043a 0xcca10ec04d0016)))) (q (q (q (w 0x8845eb8257030e 0x22840188523043a 0x22b43a187b70ffe 0x1b2445183eb1496) (w 0x1cc43d2873914b6 0x2c072804d0222 0x11bc03987c68063 0x159c139837d0962)) (q (w 0x21742a3882b0702 0xaf415f81be830f 0xae415b81be843b 0x1e2c3db821d04ba) (w 0x95c1ed80b084af 0x15240b340b18f16 0x23f403981f10162 0x61c3a28319065e))) (q (q (w 0x1e2c3db844b1ae2 0x1fcc0028a1f0a5e 0x1ccc3c8877f0eaa 0x2c08887310f4a) (w 0x6fa058c521021e 0xb7415c82b703e2 0x7c40d880d082cf 0x33406481be830f)) (q (w 0x39442e82108193 0x872066c00b009a 0x2c40664187830e 0x14455881f115a) (w 0x2c072811114b6 0x287c2978031009a 0x43c5a686c91142 0x59c0c382608163))))) (q (q (q (q (w 0x1d142a786dd0f7a 0x12a410d832f013a 0x117c6b8842f1016 0x1d3c52d810f08c2) (w 0x1cc43d287330f22 0x2c072804d0222 0x1edc05885230d3e 0x292c456875b0f16)) (q (w 0x39402681111146 0x14bc01883d90016 0x2d3436488a1143e 0x9cc1b987c6813b) (w 0x159c53680730a92 0x2b9c0bf88fd17ce 0xfac525844b0866 0x8843f387910eaa))) (q (q (w 0x44408782108163 0xc72066c00510ba 0x1d1c16e825d0e56 0x124411087e711fa) (w 0xc41ec80b1019a 0x1442e87310f4a 0x43c0888a5b0e66 0x27445687b70f16)) (q (w 0x287c297804d0396 0xc5a680e51142 0x1b2445180370016 0x3243a340cd8166) (w 0xdcc1ba8ad504be 0x33418c83330dbe 0xc404e82210162 0x1ccc398885d0f4a)))) (q (q (q (w 0x43c088800514b6 0x228c0e580370016 0x1e2c3db800301ca 0x14bc02688ad0e86) (w 0x2d3436488a1143e 0x12c40a940318166 0x11bc47e82ef05e2 0x25e4011802b0b82)) (q (w 0x148c03c898f1002 0x276005844b02c2 0x8ac6108397081d 0x2c39c8733015a) (w 0xe7c41140ad83ba 0x7743e280ad05ca 0x2c4bc8a5b001e 0x1e2c3db87ff01ca))) (q (q (w 0x287c297804d115a 0x2b65a686c91142 0x235c29d820b1555 0xbbc03c88f91312) (w 0x2b401685c10a46 0x3e40e58037013a 0x1edc00180e50246 0x207c4518a4b115a)) (q (w 0x287c297804d1156 0x2cc5a686c91142 0xc406940038062 0x12d461d40038006) (w 0x88a018c5270a52 0x1e66cc848b033a 0x2762a383771055 0x1e639e885d00f1))))))) (q (q (q (q (q (q (w 0x2b64a585731225 0x14ba058c93b0a45 0xcd2059ca1f1b32 0x12a418d80cf074a) (w 0xd6448840c98b52 0x87c1bf8566819b 0x12743e7873d10b2 0x19ec2bf812d025e)) (q (w 0xfbc5d240cf93ce 0x1b84378864d0d86 0x15dc06780d380da 0x13cc11640cf8ac2) (w 0x20a42d088ed13c2 0x6e466c41539972 0x7ec4a588b311da 0x54c0ec82050416))) (q (q (w 0x14b4067890f1422 0x33e2b085770016 0x102c0b3c3191841 0xf241ce8ccf03ba) (w 0x1b0c42c8ba50ace 0x279c33d87d10f9e 0x3220bfc56101a6 0x61e4f080c9889a)) (q (w 0x243c4f78a11134e 0x1124267817f140e 0x15dc00580cf0a6a 0x287c45687430ffe) (w 0x328c455881f1142 0x14a42168527096a 0x33e36788a31496 0x6c60698bd3127d)))) (q (q (q (w 0x19841fc805504a5 0x1c6c38e86b30cd2 0x36e45c840558d86 0x6fe31f8a610726) (w 0x33c50c89f11426 0x149c2948561085a 0x228c52588ad0e86 0x32e447040cf8d9e)) (q (w 0x248c237820500e6 0x34c48189eb0186 0x6c42bf817f0962 0x2c2b085210a8a) (w 0x1be20bfc10f0aee 0x16843348689158e 0xb9c36182051566 0x1b448189eb1246))) (q (q (w 0x7c62b989268397 0xccc3b082190ed5 0x308424e8319085e 0x4bc205873d0e72) (w 0x40408881b30372 0x15fc08781f1085a 0x113425441b38af6 0xe1453341b9885e)) (q (w 0xa943548b871566 0x18fc308876b0b86 0x84603686e116ae 0x15ec0d981b90a69) (w 0x6ce08781f10202 0x13cc34c86690ead 0x97c23682d90432 0x296c025804504c2))))) (q (q (q (q (w 0x18fc370800b0a5a 0x1e94197880a843b 0x11342a587310e8a 0x87429a81b91ae2) (w 0xe4c10887610366 0x287c2bb800b16ae 0x10b437081010222 0x34c3cb810f03e2)) (q (w 0x6ce08785770396 0x148a10ecbd31279 0x120bfc17f0366 0x6e424e8535025e) (w 0x32820d9c101085e 0x15ec0d942238a76 0x1540ea41b38afe 0x2daa02ac13707ea))) (q (q (w 0x32e42d088ed09e6 0x252c0d985230ac2 0x81411189e100aa 0x43c4978a070aee) (w 0x8b64878a1100ab 0x1edc3ff800b02fe 0x228c52588ad0e86 0x22ac40f88a1143e)) (q (w 0xdc00180cf0d9e 0x141c3718bbe82ff 0x8146a085a10de2 0x284c498863f0ae6) (w 0x5fc4888a1913e2 0x15dc01b80cf021e 0x20d40ce40cf8006 0x18ec43b839d10fa)))) (q (q (q (w 0x328c406833917ce 0x5fe11085270ff6 0x244a129c57304e1 0x88c129825783f6) (w 0x124027421d843a 0x140978535009f 0x9c62bf857b093a 0x9c410e8bd311e5)) (q (w 0x15dc0058433086e 0xf5a139c10f0442 0x251a13dc3eb1496 0x10dc139827117a6) (w 0x2f5c2bb800b04f6 0x1edc45183eb0442 0x1b3c4508a1f115a 0xad6022825e84e7))) (q (q (w 0x287c116c2730459 0x5fc455881f1142 0x1d0c4518a4b07d6 0x2c00186cf115a) (w 0x94c4e14273806e 0xad213dc5ad04f6 0x13e02785350096 0x2864509827b1261)) (q (w 0x5fc08782731222 0xc01b800b019e 0xfac52588ad0e86 0x1032067c6cf1146) (w 0x159c1ce8ccf02ce 0x1f443e7890910b2 0x27fc0df8a0682cf 0x10b425a816713ce)))))) (q (q (q (q (q (w 0x149c294880d0ac2 0xcc40d184fe84e7 0x6e4032804f08da 0x1f3455e80051066) (w 0x404088849d0fa2 0x103c17781ea8347 0x86c1988909081a 0x141c00a823884f7)) (q (w 0x31bc2d083c30dc6 0x248431f8a611722 0x1b411189d50ec2 0xad41028256856b) (w 0x15cc0fb8cd084af 0x95c47888f31202 0x10b4256842f04af 0x1a9c1778268856b))) (q (q (w 0x32e463783c911ca 0xcbc196813703f6 0x279c4a181f10e12 0x18ac31389070322) (w 0xad40d14269945e 0xae608783290016 0x141c63786e31139 0x1c5465c85a111c2)) (q (w 0x16846648444857b 0x1b8c41181d90446 0x30c5308c6f0726 0xaf41778b6b04ae) (w 0xca40018577006e 0x148c2b088ab103e 0x1b436788a31496 0x95e0fb8ce08187)))) (q (q (q (w 0x12c406188f111e6 0x148c2b0861f095a 0x15dc36382690572 0x207c4508a1f0f6e) (w 0x9cc08785811156 0xc2bc857d0e4a 0x1d0c4518a4b019e 0x2c36788ad0ffe)) (q (w 0x14ec66340c3806e 0x10bc622826993ba 0x8144ff81a3095a 0xc5215cc10f1256) (w 0x36c0ea82a107e2 0x23a428480bd01be 0x9a42378b6b00be 0x187c25684b1188a))) (q (q (w 0x7cc0b782b90a46 0x251c09b8573040a 0x30c4ff890b1256 0x228450f87b70aee) (w 0x16041fd88ab103e 0x1c94139810f01f2 0x33c00185790afa 0x1ffc3a188a31496)) (q (w 0xdc00586cf115a 0x5c407b40c380da 0x20c1a183f110d6 0x22ec0ad84e919a6) (w 0x2784308853b134e 0x10b40d184ad085e 0x3e437d83fb0652 0x24bc50889ef140e))))) (q (q (q (q (w 0x3de03681fb021e 0x97416d82e51741 0x17f42f0827b047e 0x1e3444485ab0d8a) (w 0x1cf4399873913f6 0x119c03284490e5a 0x1c942c0800b08de 0x341a0b8ca11140e)) (q (w 0x12c40b889e10a76 0x3dc29185610c3e 0x27bc5088b6f03f6 0x30c5a38a07121e) (w 0x9cc08781110202 0x1ffc2bb80370016 0x292c45687430f6e 0x22845178a1f1146))) (q (q (w 0x1bec36788ab103e 0x1c94001857d0af2 0x2f9c08f40c3819e 0x40439e80f7893a) (w 0x5fc5eb804f0222 0x15e42be80c30442 0xc01b800b019e 0x292c45687430f6e)) (q (w 0x228450f88a307d6 0x6fc31e40c38d9e 0x88c0c38152819f 0x281c4d6890f041a) (w 0x47e216800b019e 0x28444f580d31425 0x328c2b084b5023e 0x47e2bb85270a52)))) (q (q (q (w 0x2edc06686c31749 0x84406641538c5e 0x6241738c470ec2 0x15ec0d98abd095a) (w 0x15dc00581530afe 0x10b408783d90222 0x15602a890e819b 0x33600580cd1432)) (q (w 0x5c648583591351 0x1540bfc0d30395 0x5c406685230ac2 0x43c24885770016) (w 0x5c202aca1f023e 0x15842168469019e 0x2982066c5270a52 0x24dc49f89130776))) (q (q (w 0x1b8c1ac87e8819f 0x1684637850f0a0e 0x240a08fc1fb0c7a 0x23ec0c3c8f1014e) (w 0x2492067c0cf023e 0x8642e485ab1a32 0x18fc24e8005009e 0x33c1738c4703e2)) (q (w 0x10b408780f90016 0x33c2b08523056a 0x5c408780f90652 0x15e42be80cd08d2) (w 0x287c2bb80550b02 0x29c4399887880ab 0xcdc5f384390636 0x33611085270a52)))))))) (q (q (q (q (q (q (q (w 0x13c066822d0921 0x30c02a8a1f0442 0x22843db88ab103e 0x292c1f586c70006) (w 0x1b3c45687431146 0x3da067c0370016 0x1406785790afa 0x8845eb804f019a)) (q (w 0x2c36380c300aa 0x1d0c3db8003006e 0x228c1f58a4b115a 0x22ac40f88a1143e) (w 0x6d420640558d9e 0x59c1ce899d0b06 0x12d43e6885f0c3e 0x149c2948ca3101a))) (q (q (w 0x1ca417887f50f0a 0x12bc25b86848187 0x6cc067cabd019b 0x3de2bd81110fea) (w 0x47e30f84b90b61 0x1fd42bd80f70a46 0xe4c68440f7821e 0x1b8451e86c30e36)) (q (w 0x1cc4774167929a 0x8e437082631a9a 0x1be43788219054a 0x18b434286351722) (w 0x167c2d0853b09e6 0x24420b8c06d03f6 0xbc40b381711412 0x2b4504893082cf)))) (q (q (q (w 0x12320b3c1670ae6 0x150c0b341718072 0x19ec08783290aee 0x3343e64167885a) (w 0x2c0b3858310be 0x47a0b3c2f10fea 0x170a08fc7f50a8a 0x19fc1fc86350ba6)) (q (w 0x195c68d86af0d66 0x1b0c33c871d0e36 0xfd409b820503aa 0x243c4f7892f1296) (w 0x148c21681671432 0x15dc00580f7023e 0x59e08782f1143e 0x12dc4b3839b0819))) (q (q (w 0x1fd467e86850e0a 0x9ec027418985e2 0x12743e88795000a 0x148c2bc8189095e) (w 0x43c07b811f02ce 0x1ca43c287f50186 0xc01b800b05e2 0x22b43a187b70ffe)) (q (w 0x228450f88a31496 0x15436788a91122 0x1b0c1f38ba48187 0x324097853481ef) (w 0x87c18d8abd0e7a 0x127450f8339066a 0x11a451e84908193 0x2c2bf80c90726))))) (q (q (q (q (w 0x54a064c4b50ac2 0x32606484690aee 0x3220b3c32b0e89 0xf6429385291946) (w 0x6262b98a3c8193 0xf9c3198c471a9d 0x68e37086c3174a 0x8340dac5730b3d)) (q (w 0x24444d7893114aa 0x6cc55e84ad0346 0x2c0a9857f0af6 0x72e088810f0aee) (w 0x187c25681a30921 0x72c2bf857b0a46 0x324087846902a6 0x287c2bb800b07b2))) (q (q (w 0x228400180370cf2 0x228c52588ad0e86 0x32606180550d9e 0x9d431387ef17d5) (w 0x187c429862b04f2 0x19423641538ace 0xc6c39e81b90347 0xa4438087d30e8a)) (q (w 0x168441e84f3086a 0x127441381fb0b3e 0x2c47d89a5126e 0x15f42bc85810aee) (w 0xa400380d08397 0x23345ba865b004e 0x117428a8291157a 0x167c2d0854109e6)))) (q (q (q (w 0x2c1ac88f30402 0x15e42c086790aee 0x83465640078afa 0x189431389070cfa) (w 0x1e2bb81cb000e 0x72e10d83a10671 0x14a42b084b5000d 0x228401b86c70a4e)) (q (w 0x228c52588ad0eb6 0x22a444888ab103e 0x1c8c00180c30d9e 0x352a003c0550192) (w 0x9843a282df0db6 0x194025821b065e 0x6e40028535009e 0x287c55e8d2d093a))) (q (q (w 0x404088857d0af2 0x267c41e8cc683e3 0x7c4256842f0fd2 0x24dc0fd89a50aee) (w 0x1fc21341f18b02 0x2f459e84f118b2 0x19f446c86570a12 0x12c416c82f30fd2)) (q (w 0x54c08f84ad0972 0x5bc0b581f10a46 0x311c0fd813703e6 0x23ec4d289371236) (w 0x160451785770016 0x43c07c857d0af2 0xd640c3407f80da 0x1c07c810f00fe)))))) (q (q (q (q (q (w 0x1edc2bb80370d8e 0x22844518a4b115a 0x30c36788a91122 0x15406487230006) (w 0x1e01b80c308d2 0x258c02ac31b0e79 0x14a43fd83370872 0x14d203fc2210a4e)) (q (w 0xc6c267857f14b6 0x14a419b807f0872 0x14d203fc2210016 0x10dc1388a5b0f32) (w 0x4040888bd70866 0x228c52583eb00fe 0x884027800b0e86 0x22b43db88a1143e))) (q (q (w 0x15142b340c38d9e 0x2174061852317ce 0x13c03f810f000a 0xdc00580070442) (w 0x22b43a187b70006 0x287c45183eb1496 0x2492003c6cf1142 0x372203fc6f50ae6)) (q (w 0x19846c240c38af2 0x1c6a064c6c10b56 0x14d20a9c6c307ce 0x1db4267857f0262) (w 0x2c002800f093a 0x11aa007c1010222 0x2fb20f8c44d00ca 0x39c108c53508c2)))) (q (q (q (w 0x242a10fc43b0e7a 0x2c049422d99c2 0x200c10f802f004e 0x1f2424e879f0f56) (w 0x1edc50f800b0fa2 0x14a425a8ca3115a 0x1b3c4518a4b0a4e 0x9c3d488fc8127)) (q (w 0x4c452d876d005e 0x133c2bf853501ce 0x1edc50f800b0126 0x228c5258529115a) (w 0x1e7c13740938d9e 0x133c26581a281cf 0x39c40487d10876 0x24c0048001009e))) (q (q (w 0x149c2948ca3096a 0x22ac3db8a4b103e 0x2c36788ad1146 0x1c0018037143e) (w 0x24e1a989068013 0x39e4ff8a6f1415 0xdc0d1c093131d 0x2465a421f800e)) (q (w 0x4b43ae4009843e 0x9c47e415f82be 0x57c39e821f805e 0x187c3d5885f0b06) (w 0x12d43e887cd093a 0x9a60d8880484bb 0x9742bf83791a6a 0x9762b085770016))))) (q (q (q (q (w 0x2e446ba86e51595 0x262c51a86f90de2 0xd4c481426f80da 0x18fc19d8b9084e3) (w 0x15841a9890b14c2 0x15841378271085a 0x9be0c183fb085a 0x1c9417781e70561)) (q (w 0x12d4137861e84e3 0x1eac10f426f8016 0x15f4003826e843f 0x7b2137c0370006) (w 0xa5c13141ed8e02 0x33f433f846512ce 0x6443e882f103da 0x7b41378d3483db))) (q (q (w 0x1c943e8821f157a 0xdc005825d0afa 0x22b43db88ab000e 0x224400488a10322) (w 0x12d40018ca31152 0x228c52585270a52 0x20243cf41ed8d9e 0x12c23684090876)) (q (w 0x133c2658535008a 0x12c29a421f8002 0x1e7c22680650812 0x410f87d1157a) (w 0x87e1a787e48097 0x12d402581ed0235 0x292c2948ca30a4e 0x644455881f1146)))) (q (q (q (w 0x1edc4508a1f0012 0xc00386cf115a 0x27d2004c0370016 0x2e9408f81918792) (w 0x14c436182f10e52 0x15842bb8999131e 0x4bc69d84cc83db 0x434400804f03e2)) (q (w 0x187c3cf880f01fe 0x97629087d10f9a 0x9720bfc17f10c1 0x2c0bf85650126) (w 0x15fc2a285610aee 0x9742b2811e84df 0x9bc3c282f10e52 0x228450f87b70afe))) (q (q (w 0x7b42a288ab103e 0x22b43ff88a91122 0x208a12ec00b0d9e 0x9a20c6c193031a) (w 0x15dc00581ed04ba 0x22a444888ad0ffe 0x51a0c9c5610d9e 0x264c2b4856f0cce)) (q (w 0x51e03689990a62 0x19fc257829b12cd 0xbc43948cfd081a 0x1c5c1e48657028e) (w 0x266437086c30e36 0x15fc0258d66828f 0x1b407341ed8af6 0x34c4ae89ea81cf))))))) (q (q (q (q (q (q (w 0x278c52a887a84bb 0x10bc12e89111426 0x2c0bf80ff03da 0x15dc69a80e7005a) (w 0x1e7c3d5821082ff 0x12c55e821181ca 0x15fc01681ed1382 0xd4c48541ed8af6)) (q (w 0x139c349425d9252 0x184428989a7177e 0x284c4f185690c7e 0x10bc12e891113e2) (w 0x39c0bf81ed095a 0x10b469a85770016 0x1ca406681ec81cf 0x51c073878505e2))) (q (q (w 0x15dc005857f0af6 0x287c45687b70ffe 0x2244455881f1142 0x34d40c985231152) (w 0x33636788a31496 0x1b45e98a6f128d 0x296c0b0853481cf 0xde20a3c02d0016)) (q (w 0xde44028d3501ce 0x1c6c0c8891281cf 0x297c37086c31412 0x1b3c45687ff0dc2) (w 0x39c1788729100a 0x34d42bb80cd06f2 0x266407b8982819b 0x15dc69a80cd043e)))) (q (q (q (w 0x1f441088146819b 0x2c016842f0096 0x39e5b588d68097 0x15842d08cb909e6) (w 0x88c4c4804b0a46 0x7ec4c785771326 0x33a0a3c93511f2 0x33e2e0800b0096)) (q (w 0x33c291818d023d 0x263c0a380cf85e2 0x292c45687b70016 0x207c4508a1f1146) (w 0x1b3c45488911156 0x1c942be85790b02 0x12c55e4147819a 0x170a0b0c02d0016))) (q (q (w 0x31bc308817f8d5e 0x240c48589010c7e 0x32720c6c42d06a6 0x1a4c2e1866b0d5e) (w 0x342c31f86110a26 0xd4c481890b1202 0x12c216818d0ad2 0x15f40498161095a)) (q (w 0x22ac40f85810af2 0x22b43db88a1143e 0x2002025c06d0d9e 0xbbc466409381fe) (w 0x7640ff83931046 0x240c4858ce114c2 0x1584363835311e6 0x1b3c4518a4b0a46))))) (q (q (q (q (w 0x1c942c0804b0aee 0x33a025c147019a 0x2c392804b0f0a 0x228c52588ad0f6e) (w 0x22ac40f88a1143e 0x160436788a91122 0x46c066857d0af2 0x1c00180371a6a)) (q (w 0x63c5c240098012 0x1b043378ab28097 0x33e3268238819b 0x2acc330866d1889) (w 0x1b41f041478d82 0x636036828882c3 0xf7a0c7c06d154d 0x1b4563419380da))) (q (q (w 0x8460368ab883db 0x13a210fc06d0751 0x1b432a425d80da 0x9be0368b8084d3) (w 0x52139c06d1575 0x1b453b401580da 0x66036801884eb 0x247a00dc06d0035)) (q (w 0x1b45f7427980da 0xa260368c3084f7 0x30b2148c06d05fd 0x1b4640429b80da) (w 0xac60368d128543 0x343215ac06d12a9 0x1b45bb42b980da 0xafe0368d4c857b)))) (q (q (q (w 0x2ef20f9c06d03e5 0x1b439042c180da 0x1b60368af485b7 0x197a004c2550011) (w 0xa4c5d942dd8576 0x2c0728a5a85bf 0x6140c581ba85e7 0x62e65c88d6830b)) (q (w 0x1a120ddc0151135 0xadc36542ff85e2 0x2bc09781850a6a 0x34e453288110e66) (w 0xac47e40af904e 0x1e9c08980010046 0x1c08d40238eca 0x14a2015c255010a))) (q (q (w 0x1c69a41138126 0x244208dc255010a 0x1ca40c84185875a 0x1b0c4858ba505e2) (w 0xd4c14089111252 0xc2bb8085000e 0x292c29388ad0ffe 0x95401586cf1146)) (q (w 0x144c3cd41918236 0xe5c057428189e6 0xbbc07f840b073e 0x82c10288d71232) (w 0xf2414085a303b2 0x14ec5598ba50cae 0x2624361857f0af6 0x64447c899906f2)))))) (q (q (q (q (q (w 0x21400580070236 0x1edc3ff80030aee 0x228450f88ad0f16 0x2b9c29388a91122) (w 0x292c29184370872 0x95401586cf1146 0x7dc0b140af8012 0xc043328b4882c7)) (q (w 0xbfc139890b049e 0x8642db890517a2 0x1ccc27e88cd009e 0x58c47880ff04e2) (w 0x1edc2d688f911e6 0x22444508a1f115a 0x209c2c084391152 0x15f43e488310fa2))) (q (q (w 0x2c2bc8523086e 0x3e405787251a6a 0x228c5258ae70a4e 0x1c004802b0d9e) (w 0x64612a80850006 0x38c01142b786a6 0x20c04382711136 0x14ec0fc815b11ae)) (q (w 0x24d44c4813703f6 0x209c3e88191056e 0x2bc2c085790afa 0x2b9c29180f9086e) (w 0x2c00380030a4e 0x22b43db8009010a 0xac36788a31496 0x18cc38d402384aa)))) (q (q (q (w 0x243c3708a490d86 0xd4c041c8f91222 0xc2bb80230ac2 0x2be12a8085000e) (w 0x1e3c071c3b71319 0x166a0c8c6570bc6 0x2d120fcc53b0502 0x262457981f10126)) (q (w 0x195c0c8861f03f2 0xde4361857f1566 0x20c05789971332 0x15dc042800b000e) (w 0x228c52580090b5a 0x22a444888ab103e 0x15142b0802b0d9e 0x20e12a80030046))) (q (q (w 0x23c421b8baf02c5 0x2be2d6800b0c3e 0xbc44c8804b0819 0x7fc65c890b0097) (w 0x15943e88271119a 0x21400588f3015e 0x22b43ff80090aee 0x22a444888a31496)) (q (w 0x8c2a285610d9e 0x954001857d0b02 0x46c01580830e4a 0x2c0258002815f) (w 0x1ffc4518009010a 0x1b3c4548891115a 0x2ba025c72504aa 0x39c4c440af86a6))))) (q (q (q (q (w 0xbfc4c982531972 0x246421b85e30972 0x62a073c5610c3e 0x12c3e8899304e2) (w 0x24d40fd80e70aca 0x1c9408d80af11f2 0x151404185810afa 0x2c00380230ac2)) (q (w 0x240018577010a 0x2244455881f1146 0x95401586cf1152 0x2600d886a8007) (w 0x142c28082b9002a 0xae29d81b48047 0x5400d80191109 0x15a42b781470097))) (q (q (w 0x1c0d180028107 0x23da001c255010a 0xd8c003c003006e 0x42c4cb4085935a) (w 0x228c5258527015f 0x216042890f0d9e 0x39e4c18d8b11f5 0x46e4cc8d8b1221)) (q (w 0x2141b6800312fd 0x23c30d8154810b 0x21604289ac828f 0x6ea057c0af121d) (w 0x172a0c5c01b0032 0x646309822f0c86 0x68e07c841d15d1 0x6d6042857701ed)))) (q (q (q (w 0x3e4082841d1261 0x16b40da86971222 0x6ee04285770d8e 0x3e40c3810f06cd) (w 0x262c0538ae8830f 0x61c1b1810b01f2 0x2142bb86c70d2e 0x216a0c3c1bb000e)) (q (w 0x26020ddc0150036 0xc0c381b506da 0x246c0828696830f 0x1b8447d80e714be) (w 0xd740428187135e 0x216001818712d6 0x39e479810b1269 0x1cf40c3c0490a69))) (q (q (w 0xd4c1a88006836b 0x4a40da8d5083f3 0x23424241b581f6 0xa063018cf684e3) (w 0x2600a80190011 0xade1ca839b0f81 0x26ea180cd2f1319 0x25fa18ac53b011e)) (q (w 0x355218ec00306a2 0x228c52585270216 0x25fc18e86cf132e 0x15bc685431d8006) (w 0x2e94337866d0562 0xc8637086c11566 0x172a1a1c1f70b41 0x14d21b3c6130c7e))))))))) (q (q (q (q (q (q (q (q (w 0x14ec0a34373889a 0xdd666b8522828f 0xdde485810b1325 0x2ba4478810f11f1) (w 0x262c085890286fb 0x25c4102802a86ff 0x18cc0f689508057 0x149c1be83770ae6)) (q (w 0xfcc36788a31496 0x28f21c0c6c3174a 0xe662b9839783da 0x76410389c71199) (w 0x2e941f983988743 0xe043948b5306fa 0x81453e43818d86 0x2b9c0d843a5821e))) (q (q (w 0x6c64a380ad043a 0x275a10ec35d12f5 0x6cc10e86610446 0x148c08783a50362) (w 0x22845258a1f0a4e 0x2acc07186cf1146 0x2c361800317a6 0xc740fc8381027e)) (q (w 0x29ea071c577010a 0x7e41c081b18006 0xe960428577063a 0x282448980ad072d) (w 0x2b63618ba507e6 0xd74015c02b122d 0xe9408780ad0366 0x22845258a1f0a46)))) (q (q (q (w 0x1ca43648b531146 0xe0409f800b01c6 0xc7404285770006 0xd7408d408583f2) (w 0xc0fc80851302 0x2b621c8528810b 0x56c15c808710b5 0x216a071c53b0b3a)) (q (w 0x36208dc019002a 0x6b40e281ed05f2 0x6d204fc09f034a 0x127469c88550212) (w 0x263206cc0850a8a 0xfcc15841b399d2 0x71637081b58e36 0x7144cb42b98d86))) (q (q (w 0x15842bb81f90d86 0xc140c642f9810a 0x195c64f431d85f6 0xea60948caa874b) (w 0xc6414683cf14c9 0x333c19c882312de 0x43c36488ad0e86 0x14a21d6c1dd073a)) (q (w 0x160c25a8865000a 0x24da1dbc5451a72 0xe8a1e5c1f70412 0x7bc18c80d1051e) (w 0xcdc19c87ed0f2a 0xbc014885d02a2 0x132c26b819d004e 0x1d6c52583b70a52))))) (q (q (q (q (w 0x228c000877b0e86 0x42c36789db115a 0x243a014c2f9010a 0x90416140d1830a) (w 0xffc1cd87a30ebe 0x135442983190806 0x54419b833909ae 0xbc000861f0ace)) (q (w 0xa44ed84b5004e 0x1d0c52581c90a52 0x1b3c45688a30ef6 0x151400180d10216) (w 0x276a000c2f9010a 0x292c50f8499015a 0x228c4508d050ef6 0x42c3678129115a))) (q (q (w 0xfcc1cb402985f2 0x1b0c48780ad974a 0x15dc000802911e2 0x18ba000c0850ac2) (w 0x26b2014c6e102a6 0xa6014815386ae 0x83c3308a0913f5 0x2d7c1e48ce10e3a)) (q (w 0xb84063899d0816 0x65c14a87df0136 0x1ccc3a7877f02d2 0x79450e8339005e) (w 0x49c01483fb073a 0x34e426785350256 0x292c50f81c90a52 0x22843ff87430f12)))) (q (q (q (w 0x34436788ad1146 0x15142b085770d8e 0xbe40878183000e 0x31e04280010aca) (w 0x61648780f711f5 0x7be09481db17bd 0x1ca44858cc51209 0x243c0c286e1075a)) (q (w 0x31c2bf81ef0016 0x15dc000810f0aca 0x617c80850a8a 0x11a2063cce91345) (w 0x2142b085770572 0x24ba0c2c001027e 0x2cda0e2c6c3038a 0x4bc1b941ef8a76))) (q (q (w 0xcd421a8054825f 0x1274097800f0a52 0x25fa02ac00b0afe 0xc1ae86c3015a) (w 0x21400085610aee 0x2142b08577038a 0x25ec29d887a815b 0xeb402a872912e2)) (q (w 0x15dc00189330afe 0x1d0c1ce813f0016 0x287c4518a4b115a 0x24ca02ac6cf1142) (w 0x293a0e2c97f1412 0x282402a420f8006 0x6141ae800312fe 0x158400080ad0aca)))))) (q (q (q (q (q (w 0x617c80850a8a 0x1561f883ed0319 0x26ba056cce913f9 0x616001898106ae) (w 0x47c509428f8002 0xce40df8403080e 0x9c01789f102a2 0x28642b089db0872)) (q (w 0x224445687430ef6 0x404289d11152 0x292c0858529085a 0x26a0dfc6cf1146) (w 0x65c20582950196 0x1dfc1a681690792 0x1ccc36282490e9e 0x54419c802713fa))) (q (q (w 0x7941ce83170632 0x4ac09381bf199e 0x36426785350246 0x42c42a8529096a) (w 0x292c50f81f91332 0x1ffc3bd87430f12 0x1b3c45688a31142 0x2142a28911051e)) (q (w 0x44e880031302 0x4001898106ba 0x7e41ab89828003 0x267c30689a2810b) (w 0x36608882f28137 0x1d120dfc6471459 0x27639e85b3013a 0x1bcc34e82c904e5)))) (q (q (q (w 0xa3e322850d1aca 0x27215cc16f03e5 0x14a419b8335182a 0xbce6b586f6813b) (w 0x5400d80190039 0x18cc6048974803b 0xa9437c42f9837e 0x23e4094837886e7)) (q (w 0x2160428006872f 0x7ca1d1c00306d1 0xe8c04243ad82d6 0x9c628a8270810b) (w 0x465b81f9072d 0xe8e192889a872f 0x44a1cbc1b1072d 0x15942b1844b0952))) (q (q (w 0xede2b181b88227 0x2741ebc02f0061 0x2762948527066e 0x24da1ecc10b14a1) (w 0x4a4014858d06ae 0x1c0008cb714a2 0x19f417a84fc8053 0x1ca433f8ae710ae)) (q (w 0x1764485837f0cae 0x12b432786450c96 0xe042c485851a16 0xe8448543818c6a) (w 0xa2c0df8d6b0456 0x1f021d0c573145a 0xcc4197822b0706 0x19fc2df82ed05c6))))) (q (q (q (q (w 0xdfc2a385490e52 0x191432585671216 0x16242c28d0b095a 0x18cc2ec8ba50cae) (w 0x18d41c085210742 0x21743618573145a 0x243c39c8733106e 0x444002837d01b2)) (q (w 0x3e408580e5021e 0x22a444883eb0652 0x1344518a4b0392 0x1b3c4508a1f0a5e) (w 0xe5c0148001196e 0xd341248904865f 0xe0618b86c30c66 0x1f0411582e30819))) (q (q (w 0x16ec39c87330656 0x242c48187290872 0xe0414581bf0c9a 0x28b431a86a30632) (w 0xcd41c98a3c837f 0x6fc48785270ac2 0x1c48780d108f6 0x22b43a187ff0246)) (q (w 0x14bc02681c907d6 0x465b88a1143e 0xcbc29485270ac2 0xa436788a31496) (w 0x99424241bf872e 0xc5c011875304ce 0x10b40e4809d13c2 0x33a44fd40238a52)))) (q (q (q (w 0x5bc011845d0e3e 0x7dc2c683f503a2 0x14a4224892f1296 0xd3412489408047) (w 0x99618b86c30c66 0x19ec42b84391b31 0x191c3268b5f128e 0x14a40e4809d04ca)) (q (w 0x33a433d42658c6a 0x28b413284331282 0x48c00380231412 0x22a444888ad0e86) (w 0x287c297804d0892 0x149c2b085291142 0x4a436788a31496 0xcbc0df8cb7024e))) (q (q (w 0x8e00083970052 0x99c1248a2313ad 0x102c5af83c9069a 0x1f0403d82e1133a) (w 0x1cc439c80ed0e92 0x544017805f0f3a 0x79418b83190672 0x8c667839d0226)) (q (w 0x6fc09481270d86 0x149c29484b5085a 0x48c0038003065e 0x22b43a1877b0ffe) (w 0x11244518a4b0392 0x228450f852f009a 0xe5c0148cb70d9e 0xa610780238002))))))) (q (q (q (q (q (q (w 0x208c20782eb0455 0x14ec55541bf83c2 0x245c4b888d5040a 0xdc469e8974841f) (w 0x19fc17182ed0f82 0x25ec2ec87290cae 0x28b417c86351ad6 0x25fc48b8573040a)) (q (w 0x1cdc15b81be84cb 0xc1ae8264837f 0x3e436788a91122 0x1340888739021e) (w 0x99609f800b0202 0x182433083050d29 0x287c132852e84cf 0x465b86cf1142))) (q (q (w 0x9961cb80230052 0x134c3e082e101a9 0x209c076807d0992 0x1ce439980310e92) (w 0xc6419c802f0e62 0x333c1ce85630226 0x71448b88d5025a 0x149c25a804d0016)) (q (w 0xc53e407d8a52 0x51c46f40d5840a 0x102c39482e111d2 0x3b43e0822b081e) (w 0xbc39c87330062 0xc6419c8c650372 0x333c1ce85630636 0x814105807d01aa)))) (q (q (q (w 0x4fc005800303b2 0x22b43ad87430ffe 0x14a42168527009a 0x35636788a31496) (w 0x2d0c0ddc0190375 0xac4b885890a76 0x1a1444082dc8057 0x10d422f87310cfa)) (q (w 0x215c30f85430056 0x28b44bd86350e52 0x224409f800b05f2 0x12d42b0804d1152) (w 0x292c13285290a4e 0x14bc001897f1146 0x32dc36788a1143e 0xae01180290002))) (q (q (w 0x22c28a853b0905 0x774089807d12e2 0x714096802b0306 0x1d0c09f800b0006) (w 0x13422488ad0eb6 0x292c294842d0a4e 0x14bc13280d51146 0x32dc36788a1143e)) (q (w 0xe5c01180290002 0x632011c02306ba 0x8c0c2402987ba 0x1f621c8d668057) (w 0x112422e80ad1385 0x2df4263851e815b 0x177c1f884391b32 0x924306834d13e2))))) (q (q (q (q (w 0xc5c4fe86c519d2 0x10b405689e3013a 0x42c6c58529096a 0x25342978449072e) (w 0x1dec3a18a4b143e 0x48c094812b024e 0x32dc45688a31142 0x260400089110d9e)) (q (w 0xac01189d10006 0xc1ae89808003 0x2372000c0230002 0x29c0d140238d6e) (w 0x2c2015c0f906fa 0xeb2049c0930e7a 0x3fc049409d8266 0xf8c0144093821a))) (q (q (w 0x7ec2b9809c8053 0x2c621a8d7a815b 0xc29084390b5d 0x3ec084873c81ab) (w 0x1dec06a85cc81f7 0x2d4c25a849d115a 0x15e44518a4b0a52 0x287c29a84210afa)) (q (w 0x439286c91142 0x3fe0f289e881ab 0x113429a804508d5 0x22ac40f88a1143e) (w 0x44e258846e821b 0x33da099c4ab0425 0x1b4443741858462 0x1d244a28567073e)))) (q (q (q (w 0xa1c52d881510ba 0x1ffc392873d0e62 0x1342108a2f115a 0x68e4508a1f0a5e) (w 0x7dc53d85410b3d 0x117408680931232 0x15dc00189850d8e 0x160449a857d0af2)) (q (w 0x148c2b0852903f2 0x1c9436488a31496 0x264a049c001010a 0xa9c11e420b99c2) (w 0x35641358bc101c2 0x924306808d0a2a 0x195c4c688d70d8a 0x47c33e82d905ea))) (q (q (w 0x187c25c84b10416 0x23e41be810503ee 0x1584049898914f6 0x292c36385290a46) (w 0x1b2445488911146 0x25a44c280850e4a 0x15f42bc85770006 0x7e40008581126a)) (q (w 0x84e656846c8127 0x1b1467486751ab1 0x84e0228212847b 0x1274180847f0a69) (w 0x117421a842f15e6 0x9c446b4265930a 0x1240a781e904e3 0x10dc4c68d890c1a)))))) (q (q (q (q (q (w 0x262447c842d130a 0x6cc4c5414f8892 0x1dec224852d029e 0x15f447c8265115a) (w 0x7e400189690af2 0x1c9436488a1143e 0x26320a7c001010a 0x262c3b786571b02)) (q (w 0x126c21b84af096e 0x7dc105814f0a6a 0x1b1c016837d0ae6 0x22a444888a1143e) (w 0x261404287250d92 0x15e42bb800312d2 0x24c0008581126a 0x7e44cb81b111f2))) (q (q (w 0x187c07f849a829f 0x53c5a980d5096a 0x24c0d888f904ca 0x22b43bd85790afa) (w 0x1c9436488a1143e 0x25a44c28001010a 0x1792049c1f90006 0x22f43a286570b4e)) (q (w 0x1b141248c930db2 0x28bc237898d0962 0x287c2978449130a 0x161c2c5818a81ab) (w 0x67406a8d9881ff 0x50c07d83bd10ba 0x6c447c8109020a 0x292c294852301ca)))) (q (q (q (w 0x2614455881f1146 0x2fe40fc800312d2 0x287c297804d145e 0x24c5a686c91142) (w 0x35600080850e4a 0x9c2072c30115e5 0x5444c581e90c2e 0x1dec0d180270872)) (q (w 0x11742168449115a 0x228450f852f01ca 0x14840938b4b12d2 0x8c1a64109896a) (w 0x263436282490c1a 0x48c21b8a050792 0x149c02680fb0892 0x14bc07289850212))) (q (q (w 0xc06a8969143e 0x6c447c88a31496 0x28bc0498b4d03f2 0x21439286c91142) (w 0xb408280790002 0x23e409381090a4e 0x354072845d0362 0x24c5a6852f009a)) (q (w 0x228450f88a31496 0x404287250d92 0xc0fc8969130a 0xdf466f80e68047) (w 0x1b244518a4b0a52 0x16042bb80230652 0x1b1c2a085610002 0x7dc116402d88ba))))) (q (q (q (q (w 0xca4085837d01ce 0x21639189b300f3 0x15dc01186c7005a 0xd742b080010b02) (w 0x169c3b3402d86ea 0x18346c085dd06fe 0x195c48286c50492 0x12e425880790cfa)) (q (w 0x42c08789010c3e 0x292c1f588910a52 0x1b240b988a31152 0x15dc01183290d8e) (w 0x42be85790b02 0x8c36380850ac2 0xb400085810aee 0xb61ba856106ba))) (q (q (w 0x25ea042c5070b41 0x1c9408d8085111e 0x1d242378077149e 0x1cc44b184ad0962) (w 0x25c40868005001e 0x2740f9816f01c6 0x43c0888561122e 0x14a429180f90202)) (q (w 0x22ac5258a1f103e 0x4dc0fd88a31142 0x25b400389330d9e 0x8c001802d006e) (w 0x15f42bc85810aee 0x2bc40c6402d8002 0x19fc27f409380aa 0x1140f3870508da)))) (q (q (q (w 0xa5429a8197081a 0x6e40b48297051a 0xc6c18c82290162 0x207c4488ccf0672) (w 0x1ffc3a18789143e 0x22b445088ab1152 0xc392839d0d92 0x20cc29085810046)) (q (w 0x1e843e787810f9a 0x15f42bc84b5093a 0x10cc21a841f0002 0x3565e4840c813b) (w 0x39607689091a96 0x10ea084c65b0cfd 0x1a8418c802f01ca 0x1d0c5178ccf0672))) (q (q (w 0x1b2445688a10ffe 0x8c392809d073a 0x1f2440187d10a42 0x42bc857d096a) (w 0x1874083409d883e 0x126423f8027005e 0x148401180030c46 0x15f42bc84b5093a)) (q (w 0x1d0c3bd841f0002 0x287c4518a4b115a 0x27452986cf1142 0x15e400184b50c3e) (w 0xb420f80010afa 0x16740228c8281cb 0x11740dc85410a6a 0x2412022c41f0d8e)))))))) (q (q (q (w 0xdfc33e86571b02 0x43621b84af096e 0x177c46684f30749 0x1124044809f090a) (w 0x48c09d85351126 0xbca04fc60d0492 0xd341f8805503da 0x32ca08dc6af0d6e)) (q (w 0x23742ee867507e2 0x183404f811b0287 0x240448286c50492 0x1bec0078043008a) (w 0x287c016842d0af2 0x2244455881f1142 0x40407c86cf1152 0x1e433c88f303ee))) (q (q (w 0x243c194837d0ae6 0xc529872516a6 0x16041ae80e51b16 0x1b1c01185770002) (w 0xdf42b98079021a 0x1c944548b531122 0x362c4878a530d9e 0xca400186c701ca)) (w 0x42c085770046 0x7c35d005a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69277353590888),(1,8121024553),(2,1842008535035191302),(3,92369178271848),(4,138553096519884),(5,548888),(6,218256145440774),(7,761174864593485919),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,981897982155915292),(17,66527567872052),(20,12953575596),(21,626472621470442188529159315477),(22,544993836008202308),(24,841829452516177347846678298628),(27,92367097757721),(37,126458468614348),(39,12618906069084391374855),(41,122607224676495),(42,12819202207),(54,1040433780048076967),(62,2150185509078721687470102641000454),(63,1139548160114786332),(65,9408979010358219489392),(66,1085489570752618656),(73,67101803230256677629698198),(74,30528771416412520993398789),(77,1049444277635579968),(78,299613529878632474626826444829),(83,626472621728827217097448947860),(86,76472749161152685024641171),(87,138550545940501),(88,262470492037462823644113813510),(89,1022566885084501421809234657284),(91,2150183033198569307215257116270596),(97,15053115179580162408514),(99,1031433179205279808),(100,1148550411634647206),(102,1148557008704356527),(103,76473302878739515617616004),(104,83571339673624),(105,1148557008570138844),(106,7748672788910392995461534075813935),(108,1955489992997716795398),(113,302207300017740437014626452435806796791848),(115,810734804546076693),(116,15975105562108967944211),(118,11363649248705133256724),(123,140204712902849),(125,1842008533156143110),(126,15237249312708716838931),(127,1004414879170551860),(131,10330415389651463372805),(132,911162559226249511320072618031),(137,99135754550044025355272200),(141,42041825401551737672188334547655639188),(143,61147084234341886817455780249299451932),(146,1085488470972162193),(151,188021387550727),(153,15386422095947433205810),(154,1116976830361927800),(156,1044962122311188646),(161,2832529517943985306995218205662104227924926614),(163,1085478024269602969),(164,2508896821557544009736),(169,16912818240),(170,8892375597402300121224),(172,70376864923670),(175,15827531612268540362771),(176,140200686117036),(177,76472970621166809058091156),(179,15237560097918792671269),(184,98967322140813),(185,70376864899125),(191,1130533264413204676),(194,8560329707622390735017),(195,188017964818439),(196,140204712624285),(197,981897982156111924),(198,12483674284),(199,972891882077593760),(200,1085493417432424617),(201,106115691282591),(206,191321265004572),(218,9408979025753060131036),(220,32039854962522750940889106),(221,981897982156013608),(223,549962108220715932685030918568973785358353),(225,67405731727066671241920652),(226,140199007158302),(228,22817562677),(229,11363433064927097757716),(246,139100905914525),(247,8191345271156719689873),(248,12101532526851450544135),(249,4503239673990855957787666187206804),(252,12147695720),(257,120960776265888),(263,415994100147177826374857752592),(264,76171182117838041390874820),(265,6653180061872014113219443417079815),(266,2878016373705731522564),(267,1071984270167023791),(270,131951663906856),(271,106115557081245),(273,1085489569477165209),(277,14610298723676822274079),(285,37887460549781589250162963966414004372),(286,9372026980363983503529),(288,161630893957126),(289,161631296610310),(291,9076883578782177681577),(293,77077581330140232613699719),(297,1139543210366050457),(299,74962293146670611062562968),(302,7527167902863620022422),(307,9408924974859943256233),(308,76171219038349435975893196),(311,139101174472878),(313,139100905971886),(314,1139531664621707438),(315,9224227824150619873437),(316,140202699489415),(317,626470506219228780348556173457),(320,1040457421158686884),(322,6247244621162532862840330308976646),(323,285857938254313010250855316796008561849728771368730628),(324,626472017708684324443113701564),(327,76473782548157217380049077),(328,132504104681649),(333,1148550411634352305),(336,76473782494107423842148511),(341,2596462900193605457090606491222064),(344,1139548159443722414),(346,76473450484245343721824413),(347,14905446628856040955950),(348,4503239691822548699600442455408788),(350,9335115471767049961629),(351,119860794368133),(352,981897982156251301),(353,130870278536229392593764366),(360,564565947583156974830799167623),(365,9408965512754617893036),(367,6004321182858316278045452074819590),(371,1139536064882180124),(372,14610330271413866733609),(379,191322204643356),(382,9150454357554480742416),(383,911162558709718157057434591273),(389,9335137996364538290321),(394,1085478024403820697),(398,132503634845865),(400,77078356093387481264881688),(414,24483404498134713598263300),(417,999920077515251869),(418,562167573797939605874769175981462533611526),(435,9335137994714465509540),(436,84116934918184),(437,2150183034105780180760295616249860),(441,1139540462862180517),(443,1080962876816883733),(444,98964502642718),(445,144294678971646626545942575684004740120580),(446,98966516727829),(447,1026919681288339477),(454,1108009767241474203),(455,9298023808193998979227),(460,140204712509597),(465,810746348211044404),(467,9150584980634231570577),(468,1261037034802487321),(473,9408961004756541432034),(475,262471398547351086679644676114),(479,1139543211641315501),(483,113260906021007),(485,88521222651934),(490,14093889002891697938463),(491,6896266875012635721200460038815750),(492,761191904204726293),(501,3416421),(507,1148557009911931039),(508,1148522370530853014),(526,626472621691933728950029844628),(529,2821381864280301323164607100889880085209677888),(530,108311694327940),(531,109411205955716),(532,14631461010),(533,124804368744580),(536,1121515618052923526),(546,112163609419908),(547,125358017388676),(551,1468216364308684806),(555,113263121064070),(556,1121522765616701574),(557,126457663250566),(574,1387207095547764756),(575,1842008533156159492),(579,8560262142083443261511),(585,855781796876566635),(588,6937425968304303876740808297332756),(590,15053020595190753755202),(593,139104060186781),(595,1139514621720789020),(596,2150158270166432550494117516427270),(597,27381235811),(616,4259615216468468461198438954293855456258932764),(621,1860056472676327497),(623,20737392660),(630,2341883671007297295333203306412337853087083547556397129751),(642,71939277553794800009076881),(651,9335097462319832539309),(653,1085488469965529241),(655,1144046262788145326),(658,3394507171931082620936),(661,27807802878564067291856908),(667,3468303155425175584788),(680,15237560095721850101786),(727,4560967945902894557809460958349235515616821252),(742,3813808562813987428627998386580496922729168916),(743,8195039304755601077921806696325164),(746,316932297315451567319388700692),(748,140204713033900),(751,1071984270166769830),(783,32039965719552235623956508),(790,1139520665343819806),(791,1139516267297243166),(792,1261030437329993735),(793,17114325164),(804,72846562326915467196104877),(808,1080994217999302828),(809,1135039063399170220),(814,1648379043718479918),(819,1148557009711145167),(825,1080995317645164718),(826,1144046262788087982),(827,1144045712428351662),(829,1139536058506838046),(850,38690312250155892734410802),(854,9335137994715271078064),(910,140203706269886),(911,138553767559237),(918,1751936540138848260),(919,27985149972),(920,1769950938648330244),(921,1787965337157812228),(922,1873515038850056200),(924,1823994134176776196),(925,3318039),(926,1842008532686258180),(927,7748447747163028619411),(928,2810165),(929,3547445),(934,1135012667871715449),(936,1148515773058433174),(937,1148515772655722646),(940,3481873),(944,1139532215181967388),(948,71637415128356456089854150),(954,2629913),(956,3514649),(957,3547417),(958,3219739),(961,3318043),(963,99510097608728),(964,3547421),(965,3547423),(969,3318049),(974,247610980067397176060280905734),(979,3252519),(985,14093889002893577035807),(987,3547433),(988,124825649438156246720233486),(989,128452426897000134244352014),(990,1783483730447679532),(991,99135754491495030840434713),(992,1819512527466643500),(993,1842030525603495980),(998,14499618272979467206722),(1000,14942340130748496445506),(1001,26643038307),(1003,2531609),(1004,160950945671151468505186172948),(1007,51177427936563469212387987540404125700),(1008,27112800355),(1012,981897982156210240),(1013,9076843046387410583687),(1016,1148550411634647238),(1021,881506399244266231986032812052),(1023,3547457),(1030,11363487112520941248532),(1033,3318087),(1037,13614165544744260255752),(1038,3481929),(1039,3514697),(1042,229256362475570),(1047,3318097),(1050,3318109),(1053,3023189),(1056,3514709),(1058,51683220701204),(1060,3449175),(1062,3514711),(1064,1148557009174192318),(1066,4464580475935166504980),(1067,111225898279994892218916935),(1069,756685010740740136),(1073,1026900988382969956),(1075,900800198816596040),(1076,864771401797632064),(1077,138548264091780),(1078,1143994578694602878),(1080,139104999669917),(1081,3023205),(1082,3481957),(1090,126453636186244),(1096,3481969),(1101,810728206269186100),(1103,107598382910851808959569961),(1106,3837251568591855321096),(1107,126034354072493372836585513),(1112,1085494517279432839),(1114,1026930674324283433),(1115,51177427936563469212387987541813526534),(1116,1117012568181407864),(1117,1085493417767805061),(1118,1720445434923434075),(1119,1148554810352263394),(1129,10330361346455935025169),(1133,1144046262788145329),(1134,1044962122311188649),(1150,89471357805394803795492870),(1151,5132046386041928847735396098187420),(1156,14905541226988472623148),(1162,112163609419941),(1180,1148557009375518879),(1186,1468223511134265350),(1193,1139543212446818480),(1195,9335178533160573698252),(1196,1139529466739392672),(1197,1085489570483740817),(1198,132506453000292),(1200,9224493560170953719986),(1202,12101519019901194674201),(1203,32946918338680239438708780),(1219,4686017966014822866973),(1235,8892362078356879474841),(1241,66527433359380),(1243,544992734080311325),(1247,36890296020417848186133457440714326151),(1249,1144039663100477509),(1253,1116972980930379896),(1255,8855464075059792781364),(1257,9372026978707803414633),(1268,10330487447245501399045),(1282,67798375982450341819159346552366448702),(1284,17114833055),(1286,4259616578594857141785841593246817369824018476),(1293,3468303155425175584776),(1294,1387141674538803225),(1295,3383639),(1296,1071984270166614182),(1297,8892375589155761586312),(1298,140203706269907),(1299,136904701681880),(1300,18858360854),(1303,3383679),(1304,119858781192347),(1305,1062970470419120180),(1307,138549270151198),(1308,119307280253000),(1309,119305065267224),(1310,140204712886460),(1311,1116981226327506974),(1312,22884892742),(1313,11400664334043095466032),(1314,9335137996365947805872),(1315,51681744683028),(1317,3416405),(1318,8596867351469420511256),(1319,10268180520),(1321,4295295000),(1323,140204713017532),(1324,3137857),(1325,19948382936384840604368900),(1326,594282856124500891624589729940),(1327,139104999612573),(1328,1139543212245614780),(1330,262470492037476332793191841836),(1332,1148557009912316094),(1333,9408924974860010389679),(1337,9371972920119112179817),(1338,1139548159443640477),(1340,6490980193471186910252157838426144),(1342,85772174950428),(1343,3416373),(1344,10268532776),(1345,1139543210634739869),(1346,1535760461839237140),(1347,1535756613347213332),(1348,306273915075067924),(1349,3837377684774584614932),(1350,8855464059666629992472),(1351,2596428234244067602451461721817108),(1352,76472675527316921807798422),(1353,139100838273117),(1354,8412616104406569263134),(1355,1080989268317249641),(1356,1144052852475240513),(1357,25300795412),(1358,1135039062794510441),(1359,70376864907284),(1360,9335137999664684245168),(1361,118761215754333),(1362,8892402627796627202245),(1364,9335137996364538290345),(1366,16710533144),(1367,2793769),(1368,4722938507096892891158),(1369,1148557009711120606),(1370,900803498021822473),(1371,279796513545776008663348224020),(1375,3837337142482669436936),(1376,9335097462319832735940),(1377,9335097462319832735908),(1378,62871706505693199774892168),(1380,76473745654667421699965096),(1382,1126026915603955899),(1383,1062977070778040389),(1384,12544848947193273139292),(1385,66498705451568411452801171),(1386,89464348029142593159110694),(1390,316932297389292598356305248276),(1391,1085498367650955437),(1392,140204578291884),(1393,89464679944432381115809817),(1394,1950076232515354632),(1395,186923755470921),(1396,98966515687445),(1397,3481897),(1399,99135643779503741924089881),(1401,1026930678283411508),(1403,1044961022799282245),(1404,1044961022798503973),(1405,267426484283635819374929559620),(1406,89464680070542517336350758),(1407,1387137825643986969),(1408,9076816013242291151026),(1409,66497856775238581375606917),(1410,9335097462319832473764),(1411,12544830931145294381076),(1412,14093889002891697963059),(1413,2793753),(1414,72241878047170969931948228),(1415,257506036793989633953746812936),(1417,1950087779065298969),(1418,414348759582031892),(1419,680094123415511060),(1420,38688024583643434395533329),(1422,574472489769213077312093102117),(1423,1121523316177813670),(1424,1126004373065261210),(1425,1148557009711120574),(1426,1040437078246555688),(1427,8191210140627843006487),(1429,186923755315220),(1430,136905708339401),(1431,136904768807128),(1432,8892393620047616409767),(1433,900799093062967305),(1434,1148555360443285663),(1436,12544812900801583775764),(1437,1080990362527146085),(1439,124524082295756912652320816),(1440,107901352276055761768742960),(1441,1139529466739499168),(1442,12544812889798481444884),(1443,139654889455711),(1445,572023677491863577),(1446,576527279736995862),(1447,75564874335441879278280861),(1448,9076843046387409870919),(1449,576527279736979476),(1450,1035937876733272169),(1451,1139548160853319868),(1453,62870636653088118829883528),(1454,27919114310),(1455,1080934837189615646),(1456,1035953266741813289),(1457,99136086640974748669059080),(1458,1067474072463057056),(1459,1085498367650898096),(1460,1085498367449571504),(1461,99135754491495030840434705),(1462,1080989263015518249),(1464,67102393539577835217404049),(1465,316951037510537185169835950112),(1468,9408911461862038323398),(1469,8412616116501197168692),(1470,209542891183330601699414768575994742880940092198912004),(1471,8892375604550803497161),(1473,9076838540037124833391),(1475,9408947495606255337644),(1477,1144046255405473857),(1478,1135039056150732865),(1479,1080973869852729385),(1481,1144052859924390009),(1483,1135032463845695593),(1484,1148550411634647209),(1485,11400574283493642354724),(1486,9150490359409638965264),(1487,564567155770944677131247132820),(1489,27984953364),(1490,1148557009710989502),(1491,13577380161132121882672),(1493,3023129),(1494,1139543212245295261),(1496,1117018059497611305),(1500,911162558709727164258098479149),(1501,7464243680949863555151115881676837),(1503,1144034165945630846),(1505,22818824212),(1514,626470203840285489743847989396),(1518,1261030437799796741),(1519,4464580457792821968916),(1520,9408924972660920287408),(1521,12618721501777776590870),(1523,13134550210374026240036),(1529,9335043396581295685780),(1530,9335043399330074755220),(1531,1720445434923409502),(1532,14093884495993535733819),(1535,108312969494662),(1536,10330505466592283009044),(1537,9076838520244573429910),(1538,1026940575633997924),(1539,89464348029139843910148101),(1540,1148557009375518910),(1546,11363649242107861958661),(1549,1148557009375109293),(1551,1837530228068040750),(1552,14905446628855839596585),(1554,9076883579334148505775),(1555,3837377681476855341064),(1556,316932297315451567319388684296),(1559,9335183041156771053688),(1561,9150670547930928717944),(1562,626472622171531067616874700920),(1563,1139543212245352635),(1564,10330307299411780313096),(1565,247610980104290664207699984388),(1566,9335178530949804883988),(1567,15238087035572298956862),(1569,139101979844796),(1570,1080983771162443888),(1571,1139532214645030940),(1572,70126110225837986101665990),(1573,77078245493997728710770894),(1574,8191070525740255682702),(1575,140204444549336),(1576,1144046262788169902),(1577,74961444515344891086233720),(1578,139102919237789),(1579,188025011748895),(1580,7674638256168252850309),(1582,27918336121),(1583,122608969900166),(1584,122608969900183),(1585,14631461015),(1586,51177164272668075623400114352306708486),(1588,4219246330294769081509776649846929),(1589,972891332455694495),(1591,1139548160853319900),(1595,8855464068462723014696),(1596,131404995559591),(1598,139104060407987),(1602,8855193826645483528232),(1603,1062977070912282788),(1604,1121526065091354820),(1607,1121523316177813639),(1610,3837377684774920159252),(1611,85839452097665674579779604),(1612,136905775120448),(1613,1085497268139270320),(1616,1085489570484134048),(1618,9408924972660920205478),(1619,990910678767501457),(1621,10330415389101976133654),(1623,71335183677961896854094021),(1624,306277763567206420),(1627,66527433572374),(1628,1085489570752233617),(1631,74357719601440902302261449),(1632,9408884439714182586569),(1633,887308094182588581),(1634,1148555360108077278),(1637,71335183677961894706446504),(1638,67103352914401348931543190),(1639,1387144422915194909),(1643,22885113960),(1645,1148557008569901229),(1646,4501446939737518915604),(1647,999920078052122781),(1648,9150670550130689835160),(1649,8707908163813707849909),(1652,127008962560169),(1654,1148557009375502556),(1656,9408924974860010840272),(1657,83021718822982),(1659,1044962122512498852),(1660,8117540284314816872607),(1661,9371950412021949014169),(1662,911162558709727164256689332265),(1663,1535741218305245192),(1664,423355958836772884),(1665,1062977070777794597),(1669,981897982155882520),(1671,1080990362527146057),(1679,2341883671098708059431216075860283890906135945803072585732),(1680,1139536064883048548),(1681,130305551278212),(1682,1148555359436914878),(1683,9408979023553701380196),(1688,8892123361184792559752),(1691,9371702663459204046949),(1695,1139548160517439645),(1696,1085489569745600669),(1697,111225898279992691584786471),(1698,1148538865151713440),(1701,314468810017930061361778638892),(1703,9335178533160036696237),(1704,1261043631872221192),(1705,9150292209824074612856),(1706,16912818200),(1707,188022796836871),(1709,544759510679549850211432243333),(1711,247607956756593339174915981316),(1712,14093889002892771844158),(1713,16712130686),(1714,9335137999664684048585),(1716,9335047910074916995096),(1718,1067459227310989472),(1719,188025011822665),(1721,423374101181308948),(1722,864795044384989340),(1724,1135012667871666289),(1728,130857387729065),(1729,113263121064073),(1732,262470492037476336092599304198),(1733,544992735690924057),(1734,1261037034399776776),(1735,1950072384023330824),(1739,1148555359906750654),(1740,23576710133423741717233668),(1741,22953058326),(1742,89466672372950071207338009),(1743,109411541450873),(1744,71335183677961894102401192),(1747,1107989973884518423),(1749,22952861790),(1750,1107983376008601623),(1752,17114808479),(1753,96718788507646094452588575),(1754,1531279403542552601),(1756,1387199398966370324),(1757,229252738228249),(1758,1062975421309026341),(1760,1878056574850080793),(1762,89464348029149190027550728),(1763,153933305765896),(1766,1032553218662287141958863921200),(1767,188022797246543),(1768,108310486261780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x187a022c4b50c3d 0x15f42bc84b5013a 0x14d203cc41f0002 0x25c405881b90426) (w 0x2b40f9816f01c6 0x40408789170ae6 0x293c03c852701f2 0x292c50f881f12fe)) (q (w 0x4dc45188a11156 0x1c49986cf03f6 0x15f4016841f001e 0xc2bb85810af2) (w 0x113a007c0230002 0x44a016c4b108de 0xb203cca0500ee 0xf4c0df8a0500ee))) (q (q (w 0x203c42988fb033a 0x1ccc39e83570e92 0x296c398872d0e72 0x4040878111009a) (w 0x207c294852f0216 0x1ffc5258a1f145e 0x22b445188a11156 0xc3648173169a)) (q (w 0xd7400780230002 0x1c941ec89b2805b 0xd740118001005a 0x1de2558824805b) (w 0x296c1cd831b0f86 0xf4c1e886d918ca 0x12d420f84d106d6 0x10cc21a8bf9009a)))) (q (q (q (w 0x261c1ce8c64813b 0x18fc0bf409f883e 0x2ce4056cc6f0c26 0x1c8c392874d1352) (w 0x11fc60f88bc81c7 0x134404e836b07a2 0x10cc21a84b5083e 0x158c05b809e81cb)) (q (w 0x10cc21a804d096a 0xce414b8684816f 0x54414383ff0802 0x134404e80e5024e) (w 0x117c6b78461016e 0x148420f8001086a 0x1d0c3bd88a3096a 0x22a44488a2f115a))) (q (q (w 0x228450f852f009a 0x8c0078b4d0d92 0xbc1ff8338813b 0x49c3ce803102a2) (w 0x12d4290841f09da 0x27c58480b7809a 0x113a072c04d199e 0x24244098835033a)) (q (w 0x2dc086cc650736 0x27407284d107a6 0x12d420f80230002 0x292c45687430ef6) (w 0x14bc0268a2f1146 0x2d3436488a1143e 0x31c59c40b7801e 0x1124290845d06ae))))) (q (q (q (q (w 0xb246b240c78a5e 0x1fa4072c1ed12a6 0x33842c3858b0846 0x4a41e5861b126e) (w 0x23ec4d4891b133e 0x1b1c1ab8113935a 0x347c42b8d98829f 0x268c67489a10872)) (q (w 0x8c00088fb024e 0x28bc4568743083e 0x13422488a91122 0x1b244508a1f0a5e) (w 0x53c1ab8197969a 0x53e5a685210ac2 0x2340a881e311b1 0x267c04d8a2300be))) (q (q (w 0x112421688fb1352 0x65a04dc3570a5e 0x65e007802d0a42 0x65a0d1c1291209) (w 0x31c0a7809b06ae 0x1dec5258a1f016e 0x1b2445688a31142 0xd740168521001e)) (q (w 0xd5c66b80e2816f 0x1484216856108ba 0x287c04d40c78002 0x1b3c45688a10ef6) (w 0x14842b086c70226 0x1c8c0638cb706ae 0x41ae80b70e4a 0x1542016c02d001e)))) (q (q (q (w 0x2c450286a1036e 0x148c2178d6f068a 0x1340028a2f0202 0x26e2938a1f0a5e) (w 0x2de3998739037d 0x2341bf86170909 0x281446684370a2a 0xca41ec83d3037e)) (q (w 0x2404224842d0016 0x36439987390136 0x148c297804d000a 0x1ffc5258a1f145e) (w 0x228c45081010222 0x1b245a68b53115a 0x362c005800f0002 0x2361ae8023005a))) (q (q (w 0xc046872514a5 0x8c0168d8b0002 0x6fc3a48078805b 0x1ccc39c873107a6) (w 0x404088800501b2 0x8c000809d0a52 0x22b43ff896d006e 0x207c51788a31496)) (q (w 0x287c297804d1156 0xb465b86cf1142 0x1c527800f0006 0x83a03cc003005a) (w 0x40408880d9016e 0x25b429489b701f2 0xf4c086408d8246 0x23425a809f09a2)))))) (q (q (q (q (q (w 0x25b401b80230002 0x22b43a187ff000e 0x13451788a31496 0x1b3c4508a1f0a5e) (w 0xc03c800f196e 0xb40038a4f005a 0xd644b540798006 0x1ce404d820f037e)) (q (w 0x43c08880d90e66 0x1e429380f90202 0x25b401b80230002 0x22b43ff8123000e) (w 0x14bc02688a31496 0x32dc36788a1143e 0x3e0078003005a 0x1c0078725149d))) (q (q (w 0x60008003005a 0x10cc058873d0265 0x29c20e4007886a 0xbc2d98c3a801f) (w 0x8e2948337096a 0x263a016c73d00ed 0x27ca01bc00103f2 0x10cc2dc40778492)) (q (w 0x18944f98ce913ce 0xc00089770c52 0x23666289f280f3 0x11243628da70a69) (w 0x287c1f5807913e6 0x228c4128077062e 0x25dc45086290c56 0xbda03cc0010006)))) (q (q (q (w 0x9c0f285af10ba 0x9e4de814d17be 0x1e401381230925 0x282450587090792) (w 0x287c456877b0c4e 0x228403b8317145e 0x250c52585291b16 0x2a04483810b10aa)) (q (w 0x20941ab89a5140e 0x228c00189770c52 0x431580370d92 0x281c370808c804f) (w 0x1c943948a0b13fe 0x282a03bc001004e 0x1c9403b89430b1a 0x241c4d2810b10aa))) (q (q (w 0xdc0138a8106ae 0x6001800112ee 0xe09e813b1395 0x2432013c6750bb9) (w 0xdf201bc92d020a 0x1524022407786c2 0x6f4294870d09b2 0x1e2c52588c70382)) (q (w 0x211c42683d303be 0x21142998949109e 0x1e64e481230006 0x159421b80990a55) (w 0x26e1178b04811b 0x41af83511329 0x27e33285dc813b 0x141c053c56b1171))))) (q (q (q (q (w 0x2de2d1859f1a82 0x1692063ccff0a51 0x162c61a40e38a32 0x162c45c410d8dc6) (w 0x297c0868ce08227 0x4360fb8a150782 0x212099c4370c3d 0x79458a40858b16)) (q (w 0x53e486892d006e 0x17120cbc58f1171 0x6320d8c63f0c26 0x12842c941b38c9a) (w 0x166c22384e5036f 0x6f60a383150a26 0x51c0de856f088d 0x171c69185c4837b))) (q (q (w 0x169467d859a837f 0x1bc424f84a1097a 0x363c42741c192ae 0x7e60b280e883e7) (w 0x171c2e2803f1a45 0x15ac2b8801a8417 0x4362b9810c841f 0xac2109c16f1171)) (q (w 0x15cc48c422985a6 0x15cc66f422d83ca 0x29e2b880a684cb 0x65a138c5891171) (w 0x78c58a41978b22 0x15a42b7818a850f 0x15f40248d888317 0x211c0a685330a6a)))) (q (q (q (w 0xf4406a428d8ee6 0xce407682270fbe 0x1fe446088430e86 0x285206ac5291746) (w 0xb8c08442978002 0x4ac031814c854f 0x10cc6e080d50ee6 0x2a2c0b3883880c7)) (q (w 0x11fc24e41678a52 0x87610e837685bb 0x185c11984410b95 0xbce2be80b085d7) (w 0x287c3bc88410931 0xcd417bc7d50fba 0xc0632c8d9885f3 0x144c18a818f028d))) (q (q (w 0x1c417a8c28831f 0x283c475832f83d2 0x161c45c850f0a22 0x15042d2859f0406) (w 0xd321a2c13f08ba 0x92411e836b87e2 0xe060fb834486eb 0x22e4053850f0b49)) (q (w 0x29e05b85870b16 0x328205bc5851171 0x77c0a543838a72 0xe865728842872f) (w 0x18a1d2c58d19bd 0x18e0858cb10d42 0x1a7214bc35f052d 0x10b452343ad8c86))))))) (q (q (q (q (q (q (w 0xbc29443bd8892 0x29fc52583370062 0x92e30b824a805f 0x333c29481330a4d) (w 0x1f2099ca7f1496 0xae445c407d886e 0x1df40fc87308573 0x1d0c60a807b0e92)) (q (w 0x14a46588843072a 0x10dc21c837a80f7 0x5340f281e900f6 0x42c09987730296) (w 0x1a840b380d480f7 0xc6c03e80d58d46 0x1ef431b82a682cf 0x305439e8733093a))) (q (q (w 0x210c1cd83950e86 0x1f603e85291962 0x4cc03d888d024e 0x274085825502ce) (w 0x211c0c3814c83f3 0x27e20c3c12b0ee6 0xf2e224837b99d2 0x11429343d98a6a)) (q (w 0x1ce448443db8a52 0x13dc03582dc87bf 0x20fc40e846708d6 0x1ae09380b10a52) (w 0x173a16ec6c506e9 0x1142b38659106a 0xce427e8bba86eb 0x24241ff8401105e)))) (q (q (q (w 0xdd424a86d90e16 0x3b42948433086e 0x1d0c5258891118e 0x212c42681e503d2) (w 0x2114680884f108e 0xf8604e810b0a66 0x59c099888d00f9 0x1fe4176841280fb)) (q (w 0x333c56e8a7f1212 0x21742b3839d03ca 0x149c21c847f0e72 0x4ac093810b0a52) (w 0x35841fe86828267 0x28bc44883351b9e 0x20e441f8743143e 0x196424581331086))) (q (q (w 0xf84093812b00fa 0xb0a099c09d0216 0x2424269824105c6 0x1e94076852f0f82) (w 0x1cc439c87431092 0x1c1c21c88c91186 0x4cc350831901aa 0x42c12a807d0cb2)) (q (w 0xf840958127013a 0x8c48486a480fb 0x1ce4219852701da 0x14ba011c5290872) (w 0x8c3ea8a1f128a 0x10cc21c847f102a 0x4ac093810b0a52 0xf7c38540238db2))))) (q (q (q (q (w 0x1d0c51780ed182a 0x42c01188431072 0x8e36c812b024e 0x2dcc15581e909f9) (w 0x1f0448482e30cb6 0x89431c8b9a8267 0x1ce441b813301da 0x354219843908fe)) (q (w 0x123c01186a30632 0x49c095807d092a 0x8e04e810b07c2 0x1f5450f83cb0a5d) (w 0xd74486407d93da 0x158415841338002 0x15a42b788b882cf 0x9062b488b8844b))) (q (q (w 0x28ec5a1859f18d6 0x115c2f242ab93be 0x277c51d8b428587 0x31ac2c388b885c7) (w 0x19846b281968797 0x7520cbc6e1198a 0x7ec15543e189de 0x1abc0d842ab921a)) (q (w 0xe4c0d643ed98de 0xaac17183ca87df 0x24340fd89df1476 0x43c26f8cce8557) (w 0xf2e2b08573125a 0x52c58a8bab023d 0x7e40f482f50256 0x145422e872711d6)))) (q (q (q (w 0x33842d08541141e 0x15dc2be857904ca 0x4cc085813f1392 0xa5c2b98183013a) (w 0x7e600081f7035e 0x186c45c80e51505 0x29c67085410b0e 0x29e0fb8573010a)) (q (w 0x283c011c7270045 0x282450b81f9014e 0x4cc09f89c9052e 0x16046b940e58002) (w 0x15ec2bf804483f3 0x292c2948d7307eb 0x77c0a58b150ee6 0x3941fec9490252))) (q (q (w 0x4cc08589c90306 0x102a072c001013a 0x287448487c305c2 0x1de453f87fd01da) (w 0x7941ce810b0ee6 0x544033847e85c3 0x12743e882e10296 0x7941ce810b011a)) (q (w 0x3132200c5790afa 0x210c05e8789192e 0x53c29388b90246 0xe9c2b085690ade) (w 0x15dc20088eb03fe 0xe74085813f1392 0xd32201c92d03ca 0x154202c6c50492)))))) (q (q (q (q (q (w 0x186c6b28aa90cee 0x1be463e85411aea 0x22e428786450b4a 0x282467080850b0e) (w 0x74455480548813 0x66c2a0815d0c36 0x162c28387890b46 0x15bc29388b91086)) (q (w 0x24b420485610ad2 0x36ec03887348813 0x10760f2810b0866 0x11fc1708067020d) (w 0xe74046849d0fa2 0xd32033c10b03ca 0x157c0eb86ab078e 0x1bd41e28323070e))) (q (q (w 0x19da046c0550dc6 0x254c63e82fb080a 0x41e30d86451aca 0x41c45c85870119) (w 0x186c55480551412 0x242420541078a26 0x3b40cf80cb05c3 0x1dec3a1878902a2)) (q (w 0x25442187390ffe 0x7941ce810b0a4e 0x41c2638066812b 0x277c04a85610ac6) (w 0x10240ff88eb083a 0x48c093812b141e 0x285c2018d010046 0x272414b83291412)))) (q (q (q (w 0xe741fd810b027e 0x39449681e5013a 0x6d2011c1330002 0x1b0c50f85330aee) (w 0x285c3b885610dc2 0x4a40fc8cab029e 0x39449680231292 0x42c09f8001052e)) (q (w 0x632011c09d0266 0xd3435b8323013e 0xdea033c6c500aa 0x9942d0854108ea) (w 0x25609f81f70ae6 0x277c1a682eb00f1 0x1a9c1c08055048a 0x1bc41c983c303da))) (q (q (w 0x22e432586f918fa 0x2542bb858b0b0e 0x29c50b8a0f0e4e 0x4cc085813f1412) (w 0x60c01189ed013a 0xff400082970ae6 0x4cc08589c90306 0xf6204ac001013a)) (q (w 0x42c0a58771143e 0x32e49681e513da 0x1b8c283850f0581 0x31bc1f688ff015a) (w 0x1b8c6a7808c815b 0x1684280850b1172 0xf5c19c408d874e 0x39653f8a4b1746))))) (q (q (q (q (w 0xbd4083c4130ff2 0x277c04681ff11d6 0x2b4507872700d6 0x42c09f89c90652) (w 0x7941ce89ed07f6 0x49c0918577125a 0x15e4065852d0256 0xa5c5048a170afa)) (q (w 0x2740998023012a 0x1ccc3bf408d8002 0x67c0cd802102d2 0x210c3bd878902a2) (w 0x15841e585270632 0x32c093812b011a 0x8c08589c90af2 0x24b40f2809d073a))) (q (q (w 0x285c0d78133012a 0x8600082971412 0xd1419781ff11d5 0x10f40bf86f0811b) (w 0x9419c40cb8c96 0xf44176807d0fbe 0x1dcc207841302a2 0x1c9c04680e50ff2)) (q (w 0x272419480ad141e 0x285c1ce89ed07f6 0x2824680812b024e 0x1f6085892d03ca) (w 0x67c01282951abd 0x1d0c3c481510672 0x158429388430ef6 0x3404093812b00fa)))) (q (q (q (w 0x272414b82550042 0x2741ce80230216 0x404a892d03ca 0xac45f140218266) (w 0x1b0c51e8a1f1aea 0x285c2b087710dc2 0x4a40fc814f0296 0x24b40f280211292)) (q (w 0x42c09f8329012a 0x404e813307f6 0x1145d14021852e 0x8e0a58b150ee6) (w 0x91c012c1ed0511 0x148c27b861e808b 0x1f641c881708ce 0x10d4219873d0955))) (q (q (w 0x92046ccb119ba 0x4a41cb40258ae6 0x4ce5048940812b 0x6d20b4c10b1ae5) (w 0x35cc58a85770ac2 0x6d61cc837c833f 0xc8406685690561 0x24c214ac6e1174a)) (q (w 0x544334297821e 0x10cc54442eb8036 0x2a1c29342ed8442 0x1be431a889e85eb) (w 0x342a17dc5610a42 0x14fc36a43218ce2 0x2d8a1a2c6bd0c16 0x183c4f2437b80e6)))))))) (q (q (q (q (q (q (q (w 0xd8447d43818c0a 0x336c0b0439786b6 0xf66427852e87af 0xbb21f6c6350ff5) (w 0x2e92176ca8b0d46 0xff6370871909d6 0x147c22b82cf163d 0x10263518a8a880b)) (q (w 0x32242e2856f1229 0x14ca211c63f1592 0x8fc58f41f383e6 0x2bac297825f0892) (w 0x97e3ea87db143e 0x23f413187a705d1 0xba432b86808877 0x1be439985db0c6a))) (q (q (w 0x158421a844908be 0x225c29385290a5e 0x1ebc3db8a4b143e 0xc641c9843b0f62) (w 0x16ac12f8aff0672 0x1d40f981270256 0x14b4035425f8216 0x10d63058b2c80d7)) (q (w 0xbb6110843305d9 0x98c57f831905d1 0xce2174c7b70e86 0x16040f944478726) (w 0x76c680444f8252 0x1fea0edc1290b02 0x210c41f874310ea 0x72e0e588b688cb)))) (q (q (q (w 0x1be43a183eb07d9 0x14cc2b0884f108e 0x18414243ed908a 0xa1608581f305ee) (w 0xce2233c64b0de1 0xe4c42784698e86 0x11ae11083ed0a66 0x268a236c6e30fd1)) (q (w 0x25ac176899f086a 0xd6c1af83970216 0x145429c85a488df 0x1d40ec88d9133e) (w 0x7cc680856100de 0x14e44cf447b908a 0x53428480750b46 0x7640f1877b11b2))) (q (q (w 0x149c58a87e91086 0x15842b78c470ad2 0x123630a8b2c8917 0x6e458e831b15fd) (w 0x16ac2948535085a 0x268c5258a1f0bfe 0x15e40a687730ee2 0x42c4cd82f708f6)) (q (w 0x75217bc0751342 0x268c05e8b1f068e 0x7640f1844911b2 0x1dec50f81510a5e) (w 0x1fa442188390b16 0x15bc62385690a4e 0x162c1f0447b8ac2 0x323c58f8405068e))))) (q (q (q (q (w 0x268c2ff85ab0bb6 0x54429781d90892 0x210c41c877b143e 0x2c7412f448f891a) (w 0x10b44d485ff0b56 0x11ec564848f0a52 0x48c22789370652 0x12344cf807505ee)) (q (w 0x11bc4d0899b12d6 0x42c1ad835f0df6 0x11ee1ad89a3072e 0x15e429680b11149) (w 0x4ac093847b0afa 0x12344cf807505ee 0x266c4b5846f1342 0xd6c1af83970216))) (q (q (w 0x267c03a81f285ef 0x25ac23789a1091a 0xd6c1af83970216 0x2acc245822888df) (w 0x25ac2378577174a 0x1b841af83970216 0x8a61ad82f7135e 0xbdc11481290c5d)) (q (w 0x260a114c35b072e 0x32641ad822906aa 0xd6c4d2422986b6 0x198c2ef42298452) (w 0xe5e323816085ef 0x14a2237cb4f0319 0xd7c4b5447b8b6a 0x123e4cf85f30917)))) (q (q (q (w 0x17e44d483550845 0x16ac4cf85e704aa 0x14e424789a10916 0xd6c11485e70daa) (w 0x8a635f835b1346 0x1a4a211c6630d35 0x154c45c448b8cc6 0x9bc52b8a3d0986)) (q (w 0x2e9442883fd0cde 0x310a247ccdb02c2 0x10466184450772 0x18fc2fe85c30b8a) (w 0xd6448640418b56 0x124e11480010923 0x177a247c6c1091d 0x33c2e34495858a))) (q (q (w 0x8a424840cf8b86 0x30241cb86948923 0x171a14dc29b0cc2 0x11121cbc441046e) (w 0x126e11b84979886 0x1a5437186630581 0x330c1dc830916ae 0x18fc2e285c3087a)) (q (w 0x17dc481890b0b56 0x12ae2f388f70be2 0xca4255825514a5 0x124c24889051202) (w 0x17c42b989168957 0x191c64d44ad85ce 0xb04281869c895f 0x170c3718291087a)))))) (q (q (q (q (q (w 0x10445a44b78b8a 0xd6425544b992e2 0x248c3328aa08957 0x179c48b85f104de) (w 0x179c5b344c98776 0x31da265c2910cca 0x2e3c4b844cd96da 0x245c2fb892a899f)) (q (w 0x134e6dc85c689a3 0x1356456842d0e86 0x2d5c61b86af096d 0xa4464d44b78c7e) (w 0x27dc31f84b70756 0x179c4ba8b610bee 0x136669b89f089af 0x179c25c84b70536))) (q (q (w 0x26042fb8a1289bf 0x5421280ce89d3 0xff42a980190036 0x295c26183d7174a) (w 0x16ac27486c1147a 0x130e2f384df099a 0x17c434a863f13e1 0xa6c13789810cca)) (q (w 0x137e1d585e70522 0x9bc276c66f10a1 0x137c26684e907ae 0x19bc2ee44c38986) (w 0x9bc1488a6a89bf 0x27dc31f8b570756 0x1b842f38b610bee 0x12dc2f8890289ff)))) (q (q (q (w 0x14362f3890111ee 0xd941b485f11315 0x262c2f8896886d3 0x170c24d89888a43) (w 0x16ac31f84b70b8a 0x124c2f3850d06d2 0x242a1b4c4ab0922 0x25a2286c8f70bee)) (q (w 0xd94295c9930bee 0x124424983690a1a 0x199434a43698956 0x14ac137863f0522) (w 0xda41d583b50a42 0x12ac24884930bce 0x1e1c1b688f886d3 0xda61b484ab04aa))) (q (q (w 0x2d842fb84b713ed 0xd944c645318bce 0xd962558369120a 0x260425b85f113e1) (w 0xa6e2f3829b13c6 0xda64fe84ff12e9 0x17142e183b50935 0x25cc2d5863f0082)) (q (w 0x126e2f38b5512f6 0x18fc11984970b85 0x240a24bc5ab0362 0x179c24b84ab86da) (w 0x14fe1b6890a89ff 0xdb448244ff89fe 0x17bc24d84ff06db 0x13fe22e85fb0bea))))) (q (q (q (q (w 0x199434a863f0955 0xdb429f830d04de 0x17d42f7849b09fe 0x179c1b2845d0bf6) (w 0x27da1b2c4910926 0xa021b6c9750bee 0x2da2248c4410466 0x279c4ff82910cca)) (q (w 0x124e4bb85f10bee 0x25c44bd84b712e5 0x24f425b893e8957 0x25c4522897289ff) (w 0x15843578ad08a7f 0x152631f8a6116ae 0x5b43bc8c391259 0x113c13189490f6a))) (q (q (w 0xc8c475839100de 0x105414883110dca 0x12bc014454b85b2 0x24b40ed8a3e895f) (w 0x12bc20d854f8412 0x12dc4f682210a96 0xd9408589f90c0e 0x36641ec454b8452)) (q (w 0x2174037819d05d2 0x49c23f82fd0e66 0x164c1f6816d0256 0x10e40d485a10aee) (w 0x127c25084c50a16 0x119432885270a52 0x15cc25186351ada 0x277c4e48a030306)))) (q (q (q (w 0x16b450786fb0216 0x78c587419d8442 0x2a4c3fd42e980de 0x29fc52583eb0a4e) (w 0x149c31b846487b3 0x15f42bc85611b12 0x71c1f685350b42 0x2b5411f834d0246)) (q (w 0x145437283230722 0x252417488eb05fa 0x10640ce892d03b6 0x272450182d9082a) (w 0x283c4fc86c513be 0x61c42387b10442 0xfb20cec10b07b2 0xba608581290b02))) (q (q (w 0x25241f28a3f0835 0x152c1b2819d05d2 0x85a0cec22913be 0xd241f042e98592) (w 0x162c1f6c5e10bb6 0x15bc2b488b908a2 0x15cc49681db1292 0x105420c82e904ea)) (q (w 0x16ac30086c50216 0x153e085854e8947 0xf8c1a380270bc1 0x128c2a780278836) (w 0x6744f686010b56 0xd9436289df0a96 0x67637d822913f2 0x8fc2d081c700cd))))))) (q (q (q (q (q (q (w 0x2bac293825b0ac2 0x5443b987771496 0x5e44968c3303c6 0x1bc227894902da) (w 0x1b9419188eb0722 0x106418482910622 0x88408582d9082a 0x106a12dc4b713da)) (q (w 0x9a12dc25b095e 0x283c5d885ab0946 0x6742f3854f04b6 0xd9436289df0df6) (w 0x2b12013c22913f2 0x3c445c817d0a16 0x1d442ac81c700a6 0xbf418383230722))) (q (q (w 0x8fc02f806f11d6 0xb6420c8ad504c6 0xf9c1fe80f70dc2 0x7f44a440538442) (w 0x52c037812911d6 0x14c20d81d902a2 0x2ec41ec87730f62 0x27b4604866f141e)) (q (w 0x285c24783e71646 0x27e44ef86c5004e 0x9e1b282290216 0x9c029c35712f9) (w 0x314c06f40278452 0xe9c28a85690ade 0x4fc02f806f11d6 0x9c1a7899481e3)))) (q (q (q (w 0x128451840278452 0x181c16a8957039a 0x14bc22485e10bca 0xd342be86b30d6e) (w 0xa3423f8123093a 0x15842b185650872 0x287c42085270a52 0xce43ea87dd14fe)) (q (w 0x272450189ed0442 0x24b40ed894913be 0x3de4fc824f0d8a 0x15dc42780f11b1d) (w 0x272450182850a6a 0x7342c38a3082fb 0x5f4091834d03aa 0x85c2f082d50892))) (q (q (w 0x26542d686010b56 0x2ba40ed89490566 0x3dc12786c5125a 0xe4c4fc89df082e) (w 0x25240c9899504de 0xeec4968ae903b6 0x26542a783b9076a 0xd941148027076a)) (q (w 0xee40b084ec81ef 0x3dc029416184de 0x27e40138161142e 0x93c23740278452) (w 0x12da07bc6c5069a 0x144c35641618c22 0x72418d803082fb 0x9643a18a4b15fe))))) (q (q (q (q (w 0x213c423806900c2 0x42f8853303e6 0x2c2c01840698216 0x218c0f1801f02a2) (w 0x19c07b82511246 0x1b94191839102ee 0x2384148830900de 0x8041f2827b0836)) (q (w 0x176a0cec16109fe 0x3114228858b07c2 0xf94548856f0ad2 0x27ac4a385ab0402) (w 0x179c29886c5033a 0x2e3a0cec5f70be2 0x71e12a89d70972 0x726210841f148d))) (q (q (w 0x49c09481c7033a 0x42c03481230256 0x14820fec0010652 0x9544c4899302c2) (w 0x8245cf425b8bee 0x12b4491820997ea 0x96a142c5f104aa 0x40fe82fd869e)) (q (w 0x24840b084d083fb 0x96c12a800f050a 0x4fc07c81050216 0x12b2007c5770002) (w 0x33844708561050e 0x58427f820104f6 0x3c2bb85e7027e 0x71c29884c30b02)))) (q (q (q (w 0x42f881fd04aa 0x311422883ec84b7 0xba413a856f0ad2 0x16ac10083e50836) (w 0xa1636289eb128e 0x48c09581270339 0xa140b0825b136a 0x71c29884c30b02)) (q (w 0x17c412a85e70652 0x3c2bb80010bee 0x3e00082fd03fa 0x24ac49282910991) (w 0x27aa0b0c3bb0756 0x7c11c84cb19ee 0x21042948031085a 0x4ac09381cb0fba))) (q (q (w 0x179c03484d70926 0x71c2fb85f104aa 0x1a600081c90566 0x1a44c684cb1325) (w 0x1a600081c70bee 0x17820cec4c306d1 0x93c2d0859f08ea 0x8046d086ef0d8a)) (q (w 0x132c4f589470b56 0xeac1dc85e709ae 0xed457481db04de 0x15dc00081610776) (w 0x2ba40b0819d00d2 0xeec1da826f038e 0x3c1c983b90756 0x412a85f10bee)))))) (q (q (q (q (q (w 0x1b942ac8390801f 0x114418b82910376 0xa42428aff0836 0x191c322842d0b6a) (w 0x292c37c8ce10a52 0x15840ec805f0e86 0x34040f9884f108e 0x179c09f8533108a)) (q (w 0x44ba85130216 0x20e426380b280d3 0x15842b785270376 0x21432281ba8167) (w 0x216c00f80b30df2 0x5dc0bc806704a2 0xc2437283230722 0x8041f2841b0522))) (q (q (w 0x4ac09381291266 0x12ac4ba80690246 0x3c00085e712e2 0x219a034c10b0392) (w 0x2ce00d80150032 0x25ea034c35700d1 0x3c034816186ae 0x1a41ab896880d3)) (q (w 0x12b41044069801e 0x5de07c8105122e 0x30ea034c34f00d1 0x12d40958127003e) (w 0x10b42938533019e 0x228454f8a4b143e 0x1b3408585ab1146 0x25b44b4897306da)))) (q (q (q (w 0x27a20e3c0010bce 0x2a7c4568c3b0ef6 0x159439741c98d9a 0x7f636681c91146) (w 0x17a433c8357038d 0x1a41a787230002 0xa6c1b44069801e 0x41ab819c838f)) (q (w 0x1a6034834f0413 0x352a015c13f0055 0x26437f86fd0f76 0x8fc055819b0532) (w 0x13c40ae81990d9a 0xe443c488a30bbe 0x20fc52584510cc6 0xdc437283231086))) (q (q (w 0xa4429381e30376 0x15bc256856905b2 0x168446a841b0ac2 0x144c100827b07ca) (w 0x25c44b689751266 0x15dc00085e712ee 0x16b41ab80998b02 0x1a42bb802b001e)) (q (w 0x19dc24b8c048333 0x191c28385130d2a 0x15a40c983e91552 0x254c1008ce10836) (w 0x64e25584ff061a 0xd8c00081770131 0x4fc0c985ad0332 0x15dc00780010bce))))) (q (q (q (q (w 0x58403485810df6 0x2f0c13a4099801e 0x228c20d8a4b05d2 0x24cc366820107ca) (w 0x5862f3897306da 0x52c095812703f9 0x2a7c456841f0ef6 0xd5c0b041778d9a)) (q (w 0x16042bb800f0056 0x42f4867900d2 0xae1a780990e46 0x9c015819d0001) (w 0x2661ab822906ca 0xd5c2d681c70999 0x34941b641618002 0x25cc370867907ae))) (q (q (w 0xd8c2f389810956 0x2642bb800102c2 0x9c00780690056 0x25d2015c22906ca) (w 0x16b44b884cd0996 0x14fa034c00106ae 0x1d0c6dc40998522 0x1b342d584d482c3)) (q (w 0x25ec3918975153e 0x179c4b489730132 0x58414040998002 0xce20b0c42d115a) (w 0xd5c04c41938fae 0xeac1c9826f00d2 0x3c1da83bb15d2 0x1a60be89e2801f)))) (q (q (q (w 0xac00783b50411 0x3e1148365004e 0x27e2013c5f305d9 0x27b412a845d0082) (w 0x26541b2810b004e 0x3332015c229001e 0x90454840418b16 0x151c254409992b2)) (q (w 0x2342978527085e 0xc5c50f88411962 0x72c1a687d50fba 0x9bc49682b3049e) (w 0x272450183930776 0x2620ccc9f90d8a 0x4ac09381990082 0x11742a081f30246))) (q (q (w 0x113c4a483e50a9e 0x4fc4ca810b00ea 0x266007822906ca 0x1dec50f81230b99) (w 0x210c41c8041085e 0x13cc29388b9157e 0x168c2b085690ade 0x15042bb85790b3e)) (q (w 0x2724501813f08ba 0x17e404c844f1292 0x9c1f2802b141e 0x1d42a7844f1292) (w 0x8a44ca810b001e 0xae114805306ca 0x17bc2fd83570935 0x117400080418bea))))))))) (q (q (q (q (q (q (q (q (w 0xae1a7800f0056 0x9c4f6848f13f1 0xd3c02989950216 0x3c1b28229142e) (w 0x1174020402b8056 0x3e0158001001e 0x1a5437186630fd1 0xa9414e8c4316ae)) (q (w 0x16ac2e28da10b86 0x26844d489a30c7e 0x179c12a85f10bee 0x26ac0008a530057) (w 0x11b2020c00f0452 0xbda029c6f50c8a 0x15bc3f4409988a2 0x14c37c41998ad2))) (q (q (w 0x268c59280990332 0x26ac000802b0bce 0x14e007899f0452 0xb4c24c83251b4d) (w 0x292c50f8453084e 0x8f424886c50ef6 0x228c4508ce91b02 0x1b344d18b25115a)) (q (w 0x26a42f487231342 0x267c020810b00a6 0x25ac4c189a51336 0x8a44d580010056) (w 0x268a029c6fb001e 0x17bc4d489a1092e 0x179c029845d0bea 0x26ac000802b12d6)))) (q (q (q (w 0xce2029c00f0452 0x1d0c5d1819d8b6a 0x24da0e3c84f108e 0x7f6091812900ce) (w 0xe1c322855f0fd1 0x1abc35a818d0de2 0x11242bb88dd048e 0x71c0fe85350a66)) (q (w 0x26428981991552 0x1040858b250d8a 0x179c2f489a91346 0x4015896b1306) (w 0x14c1c982291356 0x75a0fec00f133e 0x13bc49b8b150246 0x6640ed81e309d6))) (q (q (w 0xe1c637891b0ac2 0x236437283b1070a 0x144c187831d0d26 0x42f3863f02fa) (w 0x78e114800f1356 0x1b3454f81611345 0x42c0f189a90e46 0x267c0fe89a10082)) (q (w 0x4015896b1306 0xe4c00782291356 0xad447f404180a6 0x8cc22284bb097e) (w 0x18fc2d581b10b86 0x17bc4d489a11346 0x25ac2f3845d0bea 0x191c13340538056))))) (q (q (q (q (w 0x268c0b0c6610bb2 0x1044d7802b12d6 0x8a44d5800100a6 0x1b426f41b1801e) (w 0x2b020f1c6c1031a 0x14743f481fd887a 0x33040f183270d72 0x16ac24888690136)) (q (w 0x26844d1824b0d82 0x1b840d889a90bd2 0x14c4cf8041135e 0x42f3802b12d6) (w 0xae114800f1356 0x25aa020c5030845 0x401585f106a2 0x14e00782291356))) (q (q (w 0x1fa433285030d25 0x2d5c61b86e3031a 0x11c424a41b18c7e 0x9cc33286930d2a) (w 0x145c2e1843d0362 0x17ec4cf89a30b56 0x268a0d8c63f0bce 0x25ac11885c50b56)) (q (w 0x14c4d0863f0362 0x3c4d580010bce 0x1772029c02b0452 0x1fa40c6806d0ce2) (w 0x1b635386e30dca 0x1c8c4d78cc10331 0x148c52588a30d9a 0x61421686f50ac2)))) (q (q (q (w 0x8c45618b0500da 0x1c8c62e406d8b56 0x78c29489af1496 0x1b425383af020a) (w 0x614582842d0f0e 0x267c4d182310b56 0x17a42fa896b1342 0xac02989a90bee)) (q (w 0x3c4d580010bce 0x33cc1a6400f8452 0x14bc22487688057 0xf6416c88470d3a) (w 0xf4c087839d0fb2 0x2524496858103ba 0xaac11082530a26 0x28ec5978995121a))) (q (q (w 0x191c2ec4053801e 0xd144888a570cc2 0x154c6b2827080db 0x1b8466286610dea) (w 0x14c036c06d142e 0x61635e843480a7 0xb6422487690d39 0xe740e387d90a5e)) (q (w 0x16040ee83d3021e 0x144c1298949125a 0x24341108a3b0556 0x14c0078185132a) (w 0x6141b7405380da 0x1b6007813f07f6 0x176207bc05501ed 0x1b402941998cc2)))))) (q (q (q (q (q (w 0x149c1ce8a8480a7 0x632036c5610ec2 0x1b9461286f90c8e 0x80637a81b18d5e) (w 0x2624007810b00da 0x1af459782211476 0x14e02989df1312 0x826302860713bd)) (q (w 0x14c114c18513d9 0x95c20142318412 0x285c5be852f0aee 0x10e421b8561032e) (w 0x14a42938949085a 0x287c3bc8841012a 0x42c19c87d50fba 0x27245018209027e))) (q (q (w 0x1a520cbc221001e 0x1764120c647053e 0x22c698424b8cc2 0xbbc02088eb018a) (w 0x43c0ee87d905b2 0x25244968d7507a6 0xfec15582531162 0x24344ca83930412)) (q (w 0x8840cb824b142e 0x8240078185132a 0x31611882290726 0x520cbc2090495) (w 0x3840e880a90b0e 0x17c599812303fe 0x52c322868b0d12 0xe1c0f286f102a2)))) (q (q (q (w 0x7b40c689210dca 0x115a054c6650cc6 0x2142ef8067027a 0x3860f681f7049e) (w 0x2142c3825105d5 0x19140ff8cb900ce 0x52c3788b330246 0xf140f286e502a2)) (q (w 0x15405480e11242 0x2ad40a8408587f6 0x248434e81e50a32 0x21432383c3053e) (w 0x7e43ee893d0ef2 0x2404085806d0672 0xe4c007898906c2 0x884029819713c6))) (q (q (w 0x3144ef898913aa 0x198c65f40538412 0x2a613b818c810b 0x275a062c61913ad) (w 0x1afc36a81978a72 0x1762062c053018a 0x8260f683c30cd2 0x2c22114c3c90fb1)) (q (w 0xf643b9423194b2 0x92e007810b012a 0x14e02980c513f1 0x11e4062c29d0d39) (w 0x322412bcda10b8a 0x2cbc657860f0b56 0x96e30785ab1912 0x1a9c3548ccb16ad))))) (q (q (q (q (w 0x18b2133c60f0c7e 0x95c2e1426f891a 0x99c24642578c1e 0x48c6268b3284e3) (w 0x574159867709de 0x72c349814b02a2 0x16541ce81e50336 0x26c43b0893d0b2e)) (q (w 0x9bc37d827113b2 0x1e2451d80950c62 0x149c421877b0e86 0x18fc564825b0ac2) (w 0x3c30782670daa 0x19ac0f6415d80a6 0x140c357869316ae 0xdf44808d6904ae))) (q (q (w 0x18fc1b0815d0216 0x183c13386d51592 0x12344c4415d80a6 0x576029826702ba) (w 0x3166d080c50b89 0x33b436186670449 0x368414e85c48337 0xdbc51c895a8397)) (q (w 0x19dc14f84eb0626 0x72c35785ab16ae 0x144c34982c90336 0x277c308863f02fa) (w 0x14c0ae800f07f6 0x1b8c2b686f680a7 0x66e35f86d482bb 0x25f44b886190a72)))) (q (q (q (w 0x112457d405380a6 0x1a5465284f30c6a 0x63416382cb0d36 0x30242d38241070a) (w 0x89630288bf0cc2 0xd84488818906f9 0x349c4f842578216 0x95e35f8257004e)) (q (w 0x191c0c68c251209 0x21c437c86af0dca 0x1afc1b0837d0ae6 0x9c61b0890484df) (w 0x42c13782758c0a 0x632137c5f305da 0x9de35786e5184a 0xb9c29381e50741))) (q (q (w 0x279213dc00f0ac2 0x93422c428584ee 0x1a442cd82d70c0a 0x19ac06084f1050a) (w 0x63402a85070b16 0x1b943238645180a 0x9ec37a86f90dc6 0xdfc0fc8075127e)) (q (w 0x95c13783611206 0xdf212bc6bf001e 0x9be1b089110412 0x3842248c5711e5) (w 0x15cc12786650bbe 0xdf413883c303da 0x9d4137845d06c2 0x10cc453810b108e))))))) (q (q (q (q (q (q (w 0x9be1c985f305da 0x22dc49182b303d9 0x61c0a8880d03ca 0x210c525877b0e86) (w 0x9d64da89e70726 0x7b41e1866501c1 0x14bc09582f281c3 0xc6c0dcc1b90a6a)) (q (w 0x1dc453f8a1f066a 0x7942b181510ee6 0x117407089e4850b 0x14a414283811246) (w 0x24fc13d82750a4e 0x240c1bf81f900ea 0x26d4693836113e2 0x95c1c9826f13ce))) (q (q (w 0x27f212bc00f0d7e 0x14a137cc4f165e 0x89451e425784ae 0x2664333818b131a) (w 0x9d60f28918844b 0x1dec144822d02a1 0x2d1445288430892 0x181422e8af3001e)) (q (w 0x15cc0d88870845b 0x1afc302822d15d2 0x17cc4c6836111f2 0xd8447c80751316) (w 0x165c245818a8363 0x9d40a8422d8dde 0x210c49a877b01c2 0x11740078b45089e)))) (q (q (q (w 0x77c2248a1a84eb 0x24d42ef85810252 0x7b4070824f0cca 0x2cbc116827515d2) (w 0x23e422e800f0c0a 0x8940d8898d06c2 0x1afc1b088f900ea 0x262c2f9845d15e6)) (q (w 0x24520d8c05304ae 0x1abc2e185c51886 0x896307863f16ae 0xd400a84ef01b5) (w 0x8642e584450076 0x1a7461e829f0626 0x16641be8d750d26 0x15bc2b485730b2e))) (q (q (w 0x18fc00783fb06c2 0x1bb4133860f0daa 0x1174112cac9044a 0x18fc564825b131a) (w 0x2c9a0d8c0530362 0x23540a58055017a 0x198c20e81e515be 0x16642ca81bb122e)) (q (w 0x15bc2b485730b2e 0xaec387422d8216 0x32e448485770816 0x235439c87df03fe) (w 0x794350831b044e 0x245c6588339083a 0x8b410080e10726 0x1ffc4b6897708ba))))) (q (q (q (q (w 0x1d0c0768839145e 0x7144c081871266 0x3c421877b012a 0x10cc08585291496) (w 0x23dc4ba8605165e 0x3b64b486bf06c2 0x25a4076822512e5 0x3b6029845d0362)) (q (w 0x211c2ef85811b55 0x93c3328a171292 0x7b410480e1114e 0x15cc10085730726) (w 0x93c2f240e18d8a 0x168445c818d09ca 0x1a1c35786e30dca 0x1be437a86470d1e))) (q (q (w 0x6c636285731506 0x1c3c297844b0cb9 0x32e448486db0aee 0x2b5447582e51842) (w 0x1eac47e824300e6 0x7c400287391112 0x1ec440c88471182 0x82445382b3142e)) (q (w 0x280c33c839303da 0x10cc11085f31392 0x8142b981010222 0x42c486810f125a) (w 0x3840d8800f004e 0x81421985f308ba 0x42c486810f125a 0x27e2039c9f9004e)))) (q (q (q (w 0x8642e280e18bfa 0x149c42187430672 0x15cc496810f073a 0x2d5c53086af0ac2) (w 0x1cc4f6863f001e 0x89640688b68363 0x31bc35780e11b41 0x27b431f85730786)) (q (w 0x26544be81b100e6 0x321a070c05301da 0x8b64fc82278bfa 0x18fc3768c3d0432) (w 0x95e0d8807313da 0x1b941e282a50459 0x3c1fd825718de 0x6c403989ed0c7e))) (q (q (w 0x3844ca892d021e 0x14e02980ed12fa 0x1ce4f183451221 0x64685834510cd) (w 0x27da070c0150036 0x295c31a85bb0bda 0x88417a86a313fa 0x3b6293883f10ea)) (q (w 0x27c42ec866f03d9 0xe4c1e183390442 0x210c1c984688363 0x3b6110852701da) (w 0x1192116c66f0bb1 0x24c42f68a570c6a 0xce41c9839d1256 0x95e42187430442)))))) (q (q (q (q (q (w 0x28f41cc83c30459 0x15cc35e843513c6 0x68a133c9fd04b7 0x2d0c2998941040a) (w 0x65c2bb858d143e 0xce462587d513ae 0x28f44ab8393093e 0x96c2b982670dc2)) (q (w 0x35cc48141a38442 0x2d0c62582050aee 0xe944ab893f093e 0x27544f885390dc2) (w 0x15cc007825b0346 0x1eac41784fc8347 0x149c258806f0cb2 0x2bf4131867f0486))) (q (q (w 0x61c232810905fe 0xf6431a87b1111a 0x1c9c2f682f10df2 0x11aa084c221001e) (w 0x98c2938145023e 0x1f7457588911082 0xe4c54783390fb6 0x1c9c2f682f10212)) (q (w 0x2402084c221001e 0x2754084814586c2 0x10d44ec89b113ba 0x68c2b981830d7a) (w 0x27cc4dc810884b7 0x80c371804a8213 0x241410281c11686 0x275c0cb810904cf)))) (q (q (q (w 0x1bec2b9818313ee 0x161c60241098346 0x7dc1328c6b1686 0x9d61b0890284cb) (w 0x14e4132893f03f2 0x68c12d810913aa 0xcf2084c00f00a6 0x1a8c297868102be)) (q (w 0x15dc32b893d008e 0x2cd457e82630b76 0x21d44488a691646 0x1f741588a1f15d6) (w 0x35d431a87d50fb6 0x1bd437883390872 0x1b841ce806d0a52 0xbc42f6822104ae))) (q (q (w 0x27744ea89e31242 0xfec35e84351362 0x19cc591415f801e 0x255c6ba83c9093e) (w 0x7943708a3d0fb2 0x358c49289fd073a 0x27dc178822107f6 0x57c00780ed0ac2)) (q (w 0x57c4f2815f04e2 0x14442c380e081db 0x237c101859f0b4a 0x7740f38a3b127a) (w 0x2a3c03681d903ca 0x24843938221073a 0x1af421a89dd13aa 0xce41ce892480db))))) (q (q (q (q (w 0x88429388430e86 0x169428a88e281c3 0xe7454781d903ce 0x158449289d7032e) (w 0x3c4fb872701c2 0x424076806d13ca 0x255a036c00f00a6 0x814070c6f116ca)) (q (w 0x10d403989010dc2 0x255a076c5730d7a 0x241437082051686 0x3b42b989d713fa) (w 0x1b40858a3b00a6 0x1af421a814481db 0x99c4eb41098216 0x3b437d81090ae6))) (q (q (w 0x1b40858a3b00a6 0x24841a2892481db 0x1b408780ed06fa 0x14042c5859a80db) (w 0x25c40c2897481db 0x7a4587406d80da 0x2abc294410980de 0x13a0afc439180e)) (q (w 0x13a0cbc7b1108e 0x232446187b71092 0x68e3fc840c809f 0x192c25f8d031879) (w 0x2e8c3fc40cb8196 0x41e0838413083e 0x12320d9c6e50365 0x366c53441e78d7e)))) (q (q (q (w 0x1584378864d0c66 0x77c3b88b15143e 0x18b437080950252 0x95e00781e713c6) (w 0x275a12dc61504dd 0x278c62782658bfe 0x1b412b8a3b04b6 0x4ac093810684af)) (q (w 0x15405441078baa 0x1bc2054c6f70c9a 0x27f212dc64b0aea 0x1614059407380e6) (w 0x81412d82030b3e 0x185452689210ec2 0x1cc37086bb0daa 0x42c03685ad1476))) (q (q (w 0x3682039c257021e 0xf7a12bc6f10d5e 0x1c9c178841117ba 0x7ca133c77b0ffe) (w 0xbe2030c12b00c2 0x22da137c31b024e 0x61c206880d07a2 0x210c52587ff0e86)) (q (w 0x41e08381e507b6 0x14240918ab503e5 0x162c06085a103aa 0x1934059818d00aa) (w 0x1be437186e50c96 0x24843b081f710e2 0x4fc0078393073a 0x33c2d589d684e3)))))))) (q (q (q (q (w 0x14a4018842d003e 0xf4411287dd1082 0x16b407287f9081a 0x1c9c17889b113b2) (w 0x9c41378265001e 0x26c40fc893d00c2 0xc600785ad13b2 0x13742f385db13ad)) (q (w 0x224405982ff09c2 0x1b8c27986350c96 0x168437c883f0d5e 0x1d841ed81f710e2) (w 0x27641c9839d1242 0x15e408387271362 0x1afc01885770afa 0x277449e82f10e4e))) (q (q (w 0x7e40f389d91362 0x66a018c5ad001e 0x41e51d81450c2a 0x14c03680730062) (w 0xc40f389708063 0x42c083403180da 0x259a018c06d0062 0x1b667e867f0966)) (q (w 0x2632039ca4b07b5 0xc60188989030a 0x242c5048d73128d 0x9c4f58a270a7a) (w 0x289c0704107801e 0x24ac29e8573040a 0xac2070c10f06ee 0x29a4066866d0106)))) (q (q (w 0x38408385771566 0x20e35e8a130dc2 0x2efc0c68671042d 0x1b8c372864b0c9a) (w 0x15cc0f686f50df2 0x112440d868081c3 0x368458f86570c6a 0x17fc13e824f042e)) (w 0x2bdc6dd41078b56 0x54458787730432 0x1d417885f903ca 0x28b)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,991336),(1,1116980128896811128),(2,1842008535035191302),(3,69288585408775268712773307288669798406),(4,138553096519884),(5,548888),(6,218256145440774),(7,2072640),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,981897982155915292),(16,1116985623434821697),(17,2150158270770637030221471962808340),(18,626472017708684324441637109917),(19,454903698095939604),(20,12953575596),(21,74355948470779705602023494),(22,1032478868691151475262013620228),(23,8458012414493703604840307800293382),(24,9335173996571570143304),(27,1116978479696379925),(32,8892375605649040023728),(34,5132058769069541985837987443056797),(37,126458468614348),(39,1724935834639302663),(41,1139543208956854392),(42,12819202207),(48,423360906639081479),(49,174245675508139082773148121130406032875545),(51,72846340961457692071944342),(52,76776124683523665716822088),(53,1260136400722445682374313628050771100515336198),(54,33615965060129381921390251508481439676922753024041),(57,126034427809935569734303764),(59,136901278531605),(60,2765497957102275909735781925006513784555249684),(61,79327843593948128498169680217701614172164813458948102),(62,560804118181339986443303505563783516405788),(63,1139548160114786332),(65,42041886280970314710979119599392825385),(66,74357830281905344559571145),(70,2474634730840729328890195841531910),(73,67101803230256677629698198),(74,1261043631872221204),(76,8892375605649040023718),(77,9335097462319832473769),(78,11342250036),(79,74357830281905344559308966),(83,626472622171310365394529878136),(84,626473226191728014465143398557),(86,626470506108633883748926300316),(87,138550545940501),(88,262470492037462823644113813510),(89,981897982156275784),(91,9408956492908831801464),(97,15053115179580162408514),(98,596758434119231254397359390888),(99,306258520033099784),(100,1148550411634647206),(101,626473226302449020651706949652),(102,1148557008704356527),(103,626467786025566774630070681732),(104,83571339673624),(105,1148557008570138844),(106,1427420573762736282631082563292849608996323334),(108,1955489992997716795398),(112,628950013075393512564969414782),(113,1085488470972170385),(114,8458012414493703636367154459328518),(115,810734804546076693),(116,15975105562108967944211),(118,990910679170490527),(120,344406965895051694522098415012202298941449),(123,619039842045550389301536333974),(125,1842008533156143110),(126,15237249312708716838931),(127,1004414879170551860),(131,2776757236176900174663104049369265212079079432),(132,257511174986999933356833144849),(134,626472622171364408590058324088),(137,9150589483137300160632),(141,42041825401551737672188334547655639188),(143,61147084234341886817455780249299451932),(146,1085488470972162193),(151,188021387550727),(153,140204712968222),(154,1116976830361927800),(156,1044962122311188646),(161,2832529517943985306995218205662104227924926614),(162,315820090238114604250324042337874283274260),(163,1085478024269602969),(164,2508896821557544009736),(167,74959156884871126444417046),(169,16912818240),(170,8892375597402300121224),(172,70376864923670),(174,1139540462795194525),(175,31435797768478571651825669),(176,1148557009375518889),(177,76472970621166809058091156),(179,1139548157497426013),(180,423374102657753113),(184,98967322140813),(185,70376864899125),(187,316949223752773784415924068372),(190,1139543212245459120),(191,1130533264413204676),(195,228700096462855),(196,140204712624285),(197,1139532215585505332),(198,12483674284),(199,8892303531559777206425),(200,1085493417432424617),(201,1265544484197007380),(203,1873554622342529031),(204,1148557009375518892),(206,93091162381483425000759316),(207,42374274434318288300243407659243585556),(209,15348267565816939511856),(216,51180409859346198874553945618219606036),(217,1139548710340698286),(218,9408978987265320747029),(219,1144036914724708510),(220,6936898553258704734101435544969234),(221,981897982156013608),(222,42208120912556818514483215469777199236),(223,8560320698774136848516),(224,628950013739516831068491284633),(225,67405731727066671241920652),(226,140199007158302),(227,12654939368054990479380),(228,174244678465385889160063756693349979013126),(229,71335183677961894102442152),(237,571974197052645396),(241,77077581330138582339649705),(246,139100905914525),(247,8191345271156719689873),(248,12101532526851450544135),(249,423352110344732680),(252,571992888884535316),(254,9335097462319832735945),(256,76473634974204629448622268),(257,120960776265888),(260,1148557009375174813),(261,8560320698774136848533),(263,121509860581523),(264,76171182117838041390874820),(265,74961001793487122862399608),(266,2878016373705731522564),(267,1071984270167023791),(270,1080962874131939349),(271,106115557081245),(273,1085489569477165209),(274,51177427936564980627948449157118853126),(275,1085497268072390820),(276,472912742265432008751646507028),(277,14610298723676822274079),(278,1148557008703971500),(280,11843386225899132665907),(285,37887460549781589250162963966414004372),(286,9372026980363983503529),(288,9335137999664683917485),(289,161631296610310),(291,9076883578782177681577),(293,626454483229301966703929057305),(297,1139543210366050457),(299,626468995062080377694524375208),(301,1139548160047816861),(302,7527167902863620022422),(303,12706380462081592866197533007998009894266031783698757549588505),(307,4828284217701771286189578035897236415192383494),(308,76171219038349435975893196),(311,262473513909231446854021054483),(313,139100905971886),(314,136904499298328),(315,76473819464168312550514860),(316,140202699489415),(320,1040457421158686884),(322,11601851312406735135968585902878894217662719754248),(326,69122431909305781116813150533120606228),(327,76473782548157217380049077),(328,132504104681649),(330,77078356160946423746199576),(331,1144000075715223573),(336,76473782494107423842148511),(339,911162559226249511320072757295),(341,9335169481423849062424),(344,1139548159443722414),(346,76473450484245343721824413),(347,14905446628856040955950),(348,2765594611917571628497422219413325558060318840),(350,9335115471767049961629),(351,119860794368133),(352,981897982156251301),(353,609138438938087854518983508102),(360,564565947583156974830799167623),(365,9408965512754617893036),(366,628946084029577241635595739286),(367,6004321182858316278045452074819590),(368,8194885799887723269925692030418976),(369,76473708599011747832594456),(372,1044962122512343215),(381,7221164273383223972913916424822805),(383,911162558709718157057434591273),(384,2576145827662988785027860523958276),(389,9335137996364538290321),(394,1085478024403820697),(398,132503634845865),(400,72241841099633027699638296),(407,316946804904978865372761587729),(417,999920077515251869),(435,9335137994714465509540),(437,9076599821217180147862),(438,1080990365681393769),(441,1139540462862180517),(442,34894779011850233023436937081189076322049174372380),(443,1080962876816883733),(444,98964502642718),(445,99136086640974748669255697),(446,98966516727829),(447,1026919681288339477),(449,1121528813266215072),(454,1108009767241474203),(455,9298023808193998979227),(459,8560320698774204096645),(460,140204712509597),(465,810746348211044404),(468,1261037034802487321),(470,8892375604549595300013),(473,9408961004756541432034),(475,262471398547351086679644676114),(478,109414628179988),(479,1139543211641315501),(483,113260906021007),(485,76473708671047347946823730),(490,14093889002891697938463),(493,102762605782353958121209876),(501,3416421),(503,8117288054694178029629),(506,32040039520034380870574108),(507,1148557009911931039),(508,1148522370530853014),(510,1148557009710866622),(512,21103644618596128918538519307553546257),(513,2821381854143680184956438327889579258417684505),(514,5152348606011456168061907068584070),(516,3837377668280769347604),(530,108311694327940),(531,109411205955716),(532,14631461010),(533,124804368744580),(536,1121515618052923526),(541,6003873049170144345216839091027974),(546,112163609419908),(547,1387212592636002324),(555,113263121064070),(557,126457663250566),(563,1139548160047939789),(573,1531281604444725268),(574,1387207095547764756),(575,1842008533156159492),(579,8560262142083443261511),(581,8892393620598915989711),(582,136905708314825),(584,1040457421494231173),(588,6937425968304303876740808297332756),(590,15053020595190753755202),(598,76472970801310791602348060),(614,1080989266169765993),(615,8855337967673156640840),(616,8855193845888011018268),(617,762641190346958604860920340500),(620,9371972902526926135401),(621,1860056472676327497),(628,9372026945722454581353),(642,71939277553794800009076881),(646,8855193843688987762712),(651,9335097462319832539309),(653,1085488469965529241),(655,1144046262788145326),(656,8412526037911579992116),(658,3394507171931082620936),(661,8855247895680609230900),(667,3468303155425175584788),(676,12544925513334942113980),(746,316932297315451567319388700692),(748,140204713033900),(751,1071984270166769830),(783,32039965719552235623956508),(793,17114325164),(804,72846562326915467196104877),(809,1135039063399170220),(819,1148557009711145167),(826,1144046262788087982),(829,1139536058506838046),(910,140203706269886),(911,138553767559237),(921,1787965337157812228),(924,1823994134176776196),(925,3318039),(927,7748447747163028619411),(928,2810165),(929,3547445),(934,1135012667871715449),(937,1148515772655722646),(940,3481873),(944,1139532215181967388),(954,2629913),(956,3514649),(957,3547417),(961,3318043),(964,3547421),(969,3318049),(985,14093889002893577035807),(987,3547433),(988,124825649438156246720233486),(990,1783483730447679532),(991,99135754491495030840434713),(992,1819512527466643500),(998,14499618272979467206722),(1000,14942340130748496445506),(1001,26643038307),(1008,27112800355),(1013,9076843046387410583687),(1016,1148550411634647238),(1023,3547457),(1030,11363487112520941248532),(1038,3481929),(1039,3514697),(1053,3023189),(1056,3514709),(1058,51683220701204),(1060,3449175),(1062,3514711),(1077,138548264091780),(1078,1143994578694602878),(1080,139104999669917),(1081,3023205),(1082,3481957),(1090,126453636186244),(1096,3481969),(1101,810728206269186100),(1103,107598382910851808959569961),(1106,3837251568591855321096),(1107,126034354072493372836585513),(1112,1085494517279432839),(1114,1026930674324283433),(1116,1117012568181407864),(1117,1085493417767805061),(1118,1720445434923434075),(1119,1148554810352263394),(1129,10330361346455935025169),(1133,1144046262788145329),(1134,1044962122311188649),(1156,14905541226988472623148),(1180,1148557009375518879),(1195,9335178533160573698252),(1198,132506453000292),(1200,9224493560170953719986),(1202,12101519019901194674201),(1219,4686017966014822866973),(1235,8892362078356879474841),(1247,36890296020417848186133457440714326151),(1249,1144039663100477509),(1253,1116972980930379896),(1255,8855464075059792781364),(1257,9372026978707803414633),(1282,67798375982450341819159346552366448702),(1284,17114833055),(1286,4259616578594857141785841593246817369824018476),(1293,3468303155425175584776),(1295,3383639),(1296,1071984270166614182),(1297,8892375589155761586312),(1298,140203706269907),(1299,136904701681880),(1300,18858360854),(1303,3383679),(1305,1062970470419120180),(1307,138549270151198),(1309,119305065267224),(1310,140204712886460),(1312,22884892742),(1313,11400664334043095466032),(1317,3416405),(1326,594282856124500891624589729940),(1327,139104999612573),(1330,262470492037476332793191841836),(1332,1148557009912316094),(1337,9371972920119112179817),(1338,1139548159443640477),(1340,6490980193471186910252157838426144),(1342,85772174950428),(1343,3416373),(1348,306273915075067924),(1350,8855464059666629992472),(1354,8412616104406569263134),(1355,1080989268317249641),(1356,1144052852475240513),(1357,25300795412),(1358,1135039062794510441),(1359,70376864907284),(1361,118761215754333),(1362,8892402627796627202245),(1364,9335137996364538290345),(1366,16710533144),(1368,4722938507096892891158),(1369,1148557009711120606),(1371,279796513545776008663348224020),(1382,1126026915603955899),(1383,1062977070778040389),(1385,66498705451568411452801171),(1390,316932297389292598356305248276),(1391,1085498367650955437),(1392,140204578291884),(1393,89464679944432381115809817),(1395,186923755470921),(1396,98966515687445),(1397,3481897),(1399,99135643779503741924089881),(1404,1044961022798503973),(1406,89464680070542517336350758),(1407,1387137825643986969),(1408,9076816013242291151026),(1409,66497856775238581375606917),(1410,9335097462319832473764),(1411,12544830931145294381076),(1412,14093889002891697963059),(1414,72241878047170969931948228),(1415,257506036793989633953746812936),(1417,1950087779065298969),(1418,414348759582031892),(1419,680094123415511060),(1420,38688024583643434395533329),(1423,1121523316177813670),(1424,1126004373065261210),(1425,1148557009711120574),(1429,186923755315220),(1432,8892393620047616409767),(1437,1080990362527146085),(1439,124524082295756912652320816),(1440,107901352276055761768742960),(1442,12544812889798481444884),(1443,139654889455711),(1445,572023677491863577),(1448,9076843046387409870919),(1450,1035937876733272169),(1451,1139548160853319868),(1453,62870636653088118829883528),(1454,27919114310),(1455,1080934837189615646),(1456,1035953266741813289),(1461,99135754491495030840434705),(1464,67102393539577835217404049),(1465,316951037510537185169835950112),(1468,9408911461862038323398),(1469,8412616116501197168692),(1470,209542891183330601699414768575994742880940092198912004),(1471,8892375604550803497161),(1473,9076838540037124833391),(1475,9408947495606255337644),(1477,1144046255405473857),(1478,1135039056150732865),(1479,1080973869852729385),(1481,1144052859924390009),(1483,1135032463845695593),(1484,1148550411634647209),(1486,9150490359409638965264),(1489,27984953364),(1490,1148557009710989502),(1491,13577380161132121882672),(1494,1139543212245295261),(1500,911162558709727164258098479149),(1503,1144034165945630846),(1505,22818824212),(1514,626470203840285489743847989396),(1520,9408924972660920287408),(1523,13134550210374026240036),(1529,9335043396581295685780),(1531,1720445434923409502),(1535,108312969494662),(1536,10330505466592283009044),(1537,9076838520244573429910),(1538,1026940575633997924),(1540,1148557009375518910),(1546,11363649242107861958661),(1549,1148557009375109293),(1554,9076883579334148505775),(1555,3837377681476855341064),(1556,316932297315451567319388684296),(1559,9335183041156771053688),(1563,1139543212245352635),(1564,10330307299411780313096),(1567,15238087035572298956862),(1570,1080983771162443888),(1572,70126110225837986101665990),(1574,8191070525740255682702),(1576,1144046262788169902),(1578,139102919237789),(1580,7674638256168252850309),(1583,122608969900166),(1584,122608969900183),(1585,14631461015),(1588,4219246330294769081509776649846929),(1596,131404995559591),(1602,8855193826645483528232),(1604,1121526065091354820),(1610,3837377684774920159252),(1611,85839452097665674579779604),(1613,1085497268139270320),(1618,9408924972660920205478),(1619,990910678767501457),(1624,306277763567206420),(1632,9408884439714182586569),(1634,1148555360108077278),(1639,1387144422915194909),(1646,4501446939737518915604),(1648,9150670550130689835160),(1649,8707908163813707849909),(1652,127008962560169),(1654,1148557009375502556),(1656,9408924974860010840272),(1660,8117540284314816872607),(1662,911162558709727164256689332265),(1664,423355958836772884),(1669,981897982155882520),(1671,1080990362527146057),(1680,1139536064883048548),(1691,9371702663459204046949),(1695,1139548160517439645),(1697,111225898279992691584786471),(1698,1148538865151713440),(1701,314468810017930061361778638892),(1703,9335178533160036696237),(1704,1261043631872221192),(1705,9150292209824074612856),(1706,16912818200),(1707,188022796836871),(1709,544759510679549850211432243333),(1714,9335137999664684048585),(1721,423374101181308948),(1722,864795044384989340),(1724,1135012667871666289),(1728,130857387729065),(1729,113263121064073),(1734,1261037034399776776),(1739,1148555359906750654),(1741,22953058326),(1742,89466672372950071207338009),(1743,109411541450873),(1744,71335183677961894102401192),(1749,22952861790),(1750,1107983376008601623),(1752,17114808479),(1753,96718788507646094452588575),(1754,1531279403542552601),(1758,1062975421309026341),(1762,89464348029149190027550728),(1763,153933305765896),(1766,1032553218662287141958863921200),(1768,108310486261780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23bc06fc20701bd 0xb5427984f91b06 0xba40838b1f0ce2 0x24c4070824f042e) (w 0x14f44888075028a 0x27c451385ff0b56 0xbc42fc845d004e 0xdec47740e1801e)) (q (w 0x2efc45385111032 0x27c44e186e30726 0x289c0e085a517aa 0x14f42b982050406) (w 0x42c08789111262 0x17e422e80e101f2 0x9f411640e18106 0x3f41db41858732))) (q (q (w 0x1dc458a81491436 0x77403a80950252 0x3c1b0867b1206 0x248c01389e7136a) (w 0xe6207ec027030a 0x17fc2d583b30cde 0x31c57c8b0e8293 0x23c403a812903be)) (q (w 0x66e17885f91226 0x16142ca84671a15 0x28240cd8145052a 0xecc33681490a7a) (w 0x3f451385ff0b56 0x3f6370800f0d7a 0xf0c1b0822d0369 0x1dc0dac6e110e2)))) (q (q (q (w 0x70629e837c80ef 0x384041807701f9 0x3f669082b080ef 0xac42b4856f0039) (w 0x3f4013810f036a 0x5140cd401d8dc2 0x3c29e82951412 0x5242d58a270d7a)) (q (w 0x289c0a481c10bfe 0x29a4336866f003a 0x38403b85771566 0x1be200ec6bd0106) (w 0x1de0f686f50366 0x2502041c01d13f9 0xe641fb89051ae6 0xb4c1cc40e1801e))) (q (q (w 0x3842bb8ab314d2 0x4ca070c6bb06c2 0xd8400789051ae6 0x5443ba840a81fb) (w 0x24141ce807503ca 0xe141e24133924a 0x66e3708a3d1a9e 0x29a41e483610265)) (q (w 0x27dc17880fd0aee 0x2412070c00f01c2 0x38407ec3610216 0x59a00ec01d0106) (w 0x15dc58a8a69019a 0x7940e281690252 0x3c0c289170dc2 0x3361b088f68107))))) (q (q (q (q (w 0x744c089750106 0x33608580cc8107 0x1b200ec01d0106 0x20fc3a18891101a) (w 0x972036c2f11086 0x19c458f840500b2 0x85c127864b0107 0x9f44a3825700aa)) (q (w 0x242c03b85ff03f2 0x15cc37d800f13d6 0x1adc6c185e081c3 0xd3436980bb01b6) (w 0xcbc12785a511c2 0x127c26284bd00aa 0x255c156839303da 0x1af422e86f10dea))) (q (q (w 0x2c62099c1f70ae6 0x138c47081d50792 0x59e2c585a10a12 0x7b40c6864f0df1) (w 0x6ce127836a82d3 0x1b940b38c0502d2 0x1af409986b30dc6 0x1ca099c1f70ae6)) (q (w 0x7cc3b9857d0af2 0x24fc0998123029a 0x26d4481807503f2 0x1c9c0c1802713ce) (w 0x20c10b4133801e 0x353c0f68055049e 0x17fc2b9825b0dea 0x19c409e84048107)))) (q (q (q (w 0x93c1f88217069a 0x33a0b3c5ff0d7a 0x115c0088169888a 0x95c58f86710c96) (w 0x1dc13e824f042e 0x4cc0dac5ff0b56 0x9c00e845d01c2 0x30a2070c3610ae6)) (q (w 0x9d4099c07503ca 0x27ac1ce82f10e4e 0xa1429341c19246 0x5443b98a4b1746) (w 0x242c1ce807503ca 0x7164ff89c51256 0x139c46d8c690a3d 0x2c7c2ee88cf160a))) (q (q (w 0x244c11f81e90432 0x514571815104c6 0x1af437d807503f2 0xbc42fc85ab0bfe) (w 0x10b40f841e7801e 0xf4410c82250b8e 0x23c41ce840d0672 0x22445d381e70016)) (q (w 0x1dec3db8743103a 0x149c421883f0ffe 0x15842b785990b2e 0x9c0e085ab0bfe) (w 0x71439382f10bf2 0x2c7a0f3c00f0a7a 0x210c22487b71b3a 0x1d42fc8529114a)))))) (q (q (q (q (q (w 0x15e403987b0840f 0x86412f82630afa 0x249c103842d0b8e 0x1af403a8145123a) (w 0xbc42fc85ab0bfe 0x94422b4073801e 0x51628f85dd0bb6 0x1294214801302d1)) (q (w 0x35d41e28acd028a 0x1bc437a864d0c96 0xdcc58241698b56 0xc8410b42078c9a) (w 0x81c12b818d0c96 0x1cc0b486e30dca 0x16ac29e81c503ce 0x3840e08a270bfe))) (q (q (w 0x1bec22e83fb0d7a 0x1ce0078027003a 0x15f42bc806d07b5 0x70601389e481c3) (w 0x14bc17f845f0a51 0x1f7450f88911082 0x18d411287d50fb6 0x3c03f86f10726)) (q (w 0x1fe4f989b90bf2 0x238c44282bf18b1 0x2adc0e681e902d6 0x8fc16682c5049a) (w 0x1fc35986e3069a 0x250409181f700aa 0x15cc0c1806103e6 0x1c9c03a81f905e2)))) (q (q (q (w 0x1afc159827d001e 0x1ffc382840c80ff 0x1c9c178884300da 0x61c035814c80db) (w 0xf6c4218a4b0ef6 0x108420f88a480d7 0x1fc2be857900d6 0x15cc0c1807500ee)) (q (w 0x27dc48285f913e6 0x4ca035c3610382 0x1fe4928905073a 0x1fa0e0c2a50b91) (w 0x3c0e282f10e4e 0x74039806b06c2 0x18dc1158a0480d7 0x1439980d90c72))) (q (q (w 0x65c2978533113e 0x292c50f8a2f10ea 0x8842fc8839107e 0x42c00581110866) (w 0xe4c17d40058202 0x90a039c3eb114e 0x1ce423187ab1a86 0x65c57e82630a5e)) (q (w 0x1cc3d88847111a 0x404088800515ce 0xbc42fc810b0016 0x10cc110800f0e4e) (w 0x103438286828017 0xe4c45387f9111a 0x7dc2d08bd509e6 0x2c2bb858101ce))))) (q (q (q (q (w 0x241c07c837f0866 0x1c9c17885f90216 0xdf42b9800f06ee 0x11741be8573036a) (w 0x3f41b0806b003a 0x15340b2400b80d6 0x1ce409380e90a66 0x305415382b70f06)) (q (w 0x61c37c80d50c6a 0xe543a18a1f1122 0x20e441f8a4b0726 0x10cc29480631086) (w 0x3c0fc87270bd6 0x59c359808280d7 0x15cc035897300ee 0x25dc37d845d0306))) (q (q (w 0x23dc0fc893312da 0x3c00e800b12f6 0x18e219806280d7 0x2f43c48c97039d) (w 0x165429381bb1086 0x7fc2b085690ade 0x1b940b3818c80e7 0x1af40b482070d66)) (q (w 0x1ca03fc5ab0bfe 0x289c03f8561162e 0xcbc46a806312e6 0x1ac48b839d03ca) (w 0xfec47b81f91266 0x25b44bb86fb08ba 0x74005897b0e4e 0x2c4ba8361001e)))) (q (q (q (w 0xf6a005c00b019a 0x292c51784db117a 0x2f9a00ec88d1116 0x33f2031c6371682) (w 0x2244131852f08c6 0x230c46287b71092 0x18c30f88bd1192 0xbfa031c2f10bf2)) (q (w 0x18dc27b8be710e6 0x196459f406b8bf2 0x2d12039c4f509b6 0x2541bc40cd8b5a) (w 0x210c3bd8aad001e 0x9e422b40d5819a 0x8fc3258a69163e 0x62c55b8a330562))) (q (q (w 0x23e4336866f03ca 0x16ac48c853d0766 0x262c0a48a270bfe 0xbc422e898d01aa) (w 0x1b844b4800f1326 0x14c018800b1332 0x39e0c2837c81ab 0x2634073813f1559)) (q (w 0x14c005899901aa 0x242450240d58062 0x1ce4296847f09ee 0x25945778dc51b8e) (w 0xbc403a815f018e 0x10cc2fc81f10e4e 0x3a61b088f881cf 0x1edc517881d01ce))))))) (q (q (q (q (q (q (w 0x210c41c883f0ef6 0x3c4c2898f019a 0x3f62b98076819b 0x15845878af90a49) (w 0xfec48c807f03ca 0x17fc4b4899305e2 0x1acc0b3407f8b56 0x24d403f808301fa)) (q (w 0x14f447c807503f2 0x3c066898b144e 0x1bec4c985f908ba 0x14ca03fc00b12d2) (w 0x2254209811f0282 0x205c40f87ff143e 0x17e44b28c271042 0x20e082807505e2))) (q (q (w 0x236c162811b0bc9 0x70c06d80dd1b06 0x3fc2c580bb0146 0x13cc27c85a111ae) (w 0x2f541c981ed0106 0x26144c7845d03ee 0x3c4c987270df6 0x2ba42b985ad01f2)) (q (w 0x4a45148d508107 0x1d404189350b02 0x20e35e80e9001e 0xb5446b8d8301bd) (w 0x13cc27c8b1f0ce2 0x41c127821705d2 0x23e41be807501fa 0x262c2ff8a270a7a)))) (q (q (q (w 0x17e422e807f0106 0x25a4007899305e2 0x2c06a898d0016 0x85a005c0530062) (w 0x1de03b80318cde 0x361e7800d0455 0x92c3b98a7f0361 0x1fe2d6800f012a)) (q (w 0x167c1718d45016d 0x1fc4868a3b040a 0x28244a489df0ae6 0x1744241407f942e) (w 0x161445c850b0912 0x1b045d283fd1646 0x20c0ee82288107 0x14a402f8a3b085a))) (q (q (w 0x1de44208263012a 0xce43ed87dd15d6 0x17b403f892d073a 0x277c00782f10442) (w 0x1fe50b8a091292 0x15a45d280770335 0x32c66088b90b0a 0x1fc4f685ab0c02)) (q (w 0x283c4be83fb0d82 0x1b844ef800f00a6 0x1de0058995142e 0x24b44758573194d) (w 0x77c0ee81e11476 0x27e203fc9df03b2 0x3203bc00b00ee 0x2bf4131839b008e))))) (q (q (q (q (w 0x1ffc3db84130822 0x362f6822105e2 0x167c10182e3016d 0x24b451d82050ae6) (w 0x1dc085810f121a 0x11e0058995142e 0x2c00783fb06dd 0x15460182bc80ef)) (q (w 0x4fc15540838d8a 0x2832066c00b00ee 0x1fe432d852f1b9a 0x2dcc42788971192) (w 0x1c9c178800d0822 0xe6c1e985810bda 0x2e40db400d872a 0x114c128805d05a2))) (q (q (w 0x176045815b1aa6 0x17409a81191605 0x784475851503de 0x27245018393001a) (w 0x8144a485ad0df6 0x1765218338801b 0xe7449685730019 0xf4c4868a3b00ba)) (q (w 0x884066894903f2 0x283c39389df05e2 0x26544be800f008e 0x482006c00b00a6) (w 0x33e428f408b82d6 0x176c2f0824f18a2 0x354c0ad40b98d8a 0x171a06ac45308e6)))) (q (q (q (w 0x21c220815b007a 0x6c2c3859c810f 0x33c4e5843d08e2 0x2e42298451010e) (w 0x7ec30085ab026e 0x1bd41018c2e810f 0x8142b98a3b05c6 0x30fc41c40b9921a)) (q (w 0x10b406a85290bb6 0x18042d580cf026a 0xfbc02e40cf8d8a 0x4642e382190072) (w 0x15cc10280cf0882 0xe630085ab132a 0x774206823115b9 0x28ec01c892d073a))) (q (q (w 0x16040fc83d3121a 0x344f680cd1292 0x283c39389df05e2 0x26544be800f008e) (w 0x382006c00b00a6 0x27e201cc00f0e4e 0x2e2006c00b001a 0x43c496810b0726)) (q (w 0x2e60058995001a 0x14cc297804d01b1 0x17c13187af143e 0x3e40d7813702b6) (w 0x2c2419940cd8216 0x1fdc3fc8a2f14fe 0x3344a483d3081a 0xae2066c10b121a)))))) (q (q (q (q (q (w 0x25242858501026e 0x3342bb85810b3a 0x42c486820501f2 0x8842f6810f125a) (w 0x1c32066c72705e2 0x28bc6ab852f0602 0xf4c20687f7143e 0x27b404389490b02)) (q (w 0xbc44e480b9019a 0x1c9c37d89df12fa 0x3c0298a0f008e 0x15cc51d81010222) (w 0x43c496810b121a 0x27e40058995001a 0x624496400d8016 0x3c4ca8393073a))) (q (q (w 0x2da023c00b142e 0x192c158871b07fa 0x1b8451e86f11aea 0x16243368a24810f) (w 0x15bc18b88b90d72 0x61404383cb0ad2 0x27b41fd86c10b56 0x3c4ca897d004e)) (q (w 0x2c50b86e1001a 0x19fa05bc00b13f2 0x9742f28657003a 0x18d432583f1049e) (w 0x3c3938d3f0152 0x7636285ab0ae6 0x3f405cc6c50365 0x74067c6b3019b)))) (q (q (q (w 0x2dc1c98077026e 0x14c50782f10bf2 0xe744968a031392 0x26544be802713da) (w 0x356005800d001e 0x155c214811515a5 0x3d40ba842881bb 0xf6c41d82fe81c3)) (q (w 0x10a42ce854309e6 0x3840d3811502ae 0x2724501800f159a 0x34fc31a82050ae6) (w 0x156c21440e1925a 0x224417f40e981ea 0xf6c532883f09ee 0x21246d540f58bf2))) (q (q (w 0x1ecc33888c30bca 0x3d42a186d91172 0x272450182b3049e 0x1c9c17885f900e6) (w 0x38207ac6c5001e 0x3d40c68acd01ba 0x34fc31a864d0c96 0x1c9c17885f900e6)) (q (w 0x8142d58573001e 0xcac21d40dd925a 0x355c0968461000e 0x212429485330a5e) (w 0x230446187b71496 0x37436b87b31192 0x3544a481f9121a 0xe4c393807313da))))) (q (q (q (q (w 0x2dc1ca839b073a 0xbc400685f9004e 0x14c507897d001e 0x2c50189c9132a) (w 0x2dac3df81ea800f 0x1e4c21784f70822 0xadc6a587ff103a 0x196c3828843107e)) (q (w 0x16042bc803907b6 0xe6c1ce872700e6 0xbc42fc8027072a 0x3405b8007001e) (w 0x26544be8053141e 0x27e40058a031392 0x2e0c45e40078016 0x210429783db0892))) (q (q (w 0x1f543ee8a1f145e 0x93c05c8317066a 0x1cc09b801d03da 0x1b142d5800f0e4e) (w 0x29fc5848334803b 0x10343fb87f9145e 0x4dc067801c8073 0x1dc01c83d31292)) (q (w 0x17e417889c91406 0x9c4f68a0f0e4e 0x3405b8007125a 0x14c4ca897d001e) (w 0x1b41ed401d8016 0x2724501801d0af2 0xbc42fc8073004e 0x2dc0038a0f0e4e)))) (q (q (q (w 0x26544be800f001a 0x74200ec0530016 0x22e435c858b01d2 0xf2c2b4856f062e) (w 0x3a41c84077801e 0xbfa06ac323159a 0x287c448852f08be 0x333c65887d50fb6)) (q (w 0x3540c680b9062e 0x3c37b86350c9a 0x22e206ec5ab0bf2 0x7442c5858708ce) (w 0x1b142d586b901d2 0x702070c1fb026e 0x32c41e2842d0c9a 0x37407083170646))) (q (q (w 0x27b42d583fb00ee 0xf240c186c5004e 0xf4c4a481fb026e 0x74099890d0072) (w 0x1c507872705e2 0x25f4007800d016e 0x1de0058053132a 0x4c43db806504c1)) (q (w 0x37629388451086 0x3742b185650fa1 0x1cec3e98cdd0636 0x8fc14589090f7a) (w 0x1b9405c834d031a 0x4dc03b86b30dae 0xf341e983d11292 0x272450180390792)))))))) (q (q (q (q (q (q (q (w 0x1b142fc8073004e 0xbc400e8133121a 0x283c05b8727000e 0x344ca897d00a6) (w 0x36f201cc00b001e 0xf2402a805d0c9a 0x29fc38181a280bb 0x1ee203bcccf19ba)) (q (w 0x24246a587af0cb6 0x8fc032828b04c2 0x2e41a680b1031a 0xe3418b831b0632) (w 0x74405580e900ee 0x1f443f0805d03aa 0x7ec294842d085e 0x15e44a4806d026e))) (q (q (w 0x243401c85770b02 0x280c362801d0266 0xbc42fc80731392 0x27b42d58a0f0e4e) (w 0x3405b8007004e 0x14c4ca897d001e 0x1e00589f90016 0x272c12884550bc1)) (q (w 0x2e40418145014a 0x15cc69f86af0d66 0x7609b816b0d8a 0xadc3d9804f0e71) (w 0x18c30f865b0db2 0x16040028ae700d6 0x27b452e801d1292 0x11744e48a030c42)))) (q (q (q (w 0x1bec19881010222 0x6b417885f900e6 0x42c4868205034e 0x283c39385730726) (w 0x24b407c800f12fa 0x33c4384005821e 0x287c03e4027826e 0x1ce4217844d025e)) (q (w 0xacc2a182b714ca 0x1934192818d0302 0xe6c1c986f70d72 0x3a41c6800f072a) (w 0x2304027802c8073 0x252401c86d70f66 0x142d685ab004e 0x4444e48a030d8a))) (q (q (w 0x1cc198832d0202 0x8140d382f10bf2 0x15cc1c9810b121a 0x3c4be8a0f0e4e) (w 0x27e4087892d01f2 0x1c029800d008e 0x24b2002c00b132a 0x2654003810f030a)) (q (w 0x2c4fc800b142e 0x25243fc8db2805b 0x2974219801d114e 0x1174178862113da) (w 0x1c9c37d897d0bf2 0x15cc0d381ad141e 0x86c3e0401d840a 0x2c2439c865b0666))))) (q (q (q (q (w 0x29fc6ab83d50e1a 0x1fdc3fc8a1f145e 0xbc42c083d3081a 0x9c00e40398e4e) (w 0x229c5ae81d4803b 0x1774219844905aa 0x117431089ed0bc2 0x9e507897d0bf2)) (q (w 0x161c2c5825b1171 0x2e4359810f125a 0x2524085890d026e 0x272408881010072) (w 0xb0a023c00f1406 0x13e06080bf05aa 0x9c027804703a9 0x7b402a824f0236))) (q (q (w 0x1b1409b801d0786 0x8142b980f908ba 0x42c486810f125a 0x44408080391292) (w 0x280c4e4897d141e 0x340298005001e 0x2c4ca8007005a 0x363038098800b)) (q (w 0x21200ec6c51849 0x1b0c16d40278c0e 0xe608580d8805b 0xa52023c53b031d) (w 0x1084502404f8d82 0x1765d3811e80a7 0x112031c6a90235 0x14ec0de40458c12)))) (q (q (q (w 0x1ae08281da80cb 0x2a2029cbf700a5 0xd54005406d83da 0x18fc6718b568017) (w 0x161c2b4859a80e7 0x1f62bc83da80ef 0x28bc40e8bf701cd 0x1084296877b0f6e)) (q (w 0x22944218839107e 0x1d42198b2b018e 0x1b9404d818c8107 0x2a042c06d0d5e) (w 0x11ec19b409986be 0x211c3a18a4b005e 0x128463140a5909e 0x7a403881508153))) (q (q (w 0x2ae2b48bbe80e3 0x3404248840313d9 0x24b4091800303ca 0x7e44a480a700ce) (w 0x179c2898aa9142e 0x280c00782490042 0x2aa40cc8099121a 0x3c01085e70a26)) (q (w 0x27e2058c0991406 0x265400380b10132 0x1b140a140b18132 0x22404540b78492) (w 0xaa4157826b0352 0x18c69f80f70546 0x92405b86af0d6e 0xdd2031c1f70ae6)))))) (q (q (q (q (q (w 0x14a438584370db2 0x211c4268a4b118e 0x3404299884507fe 0xc5c052408b8e4e) (w 0x112428f852f0172 0x1b142f388dd0bba 0x193c07b40a58492 0x29435786b71a7e)) (q (w 0x18c2c3858b1172 0x22c09181270256 0x280c01085e71392 0x2c4507800708ba) (w 0xe4c50b81f91292 0x3c1ce892d0736 0x22e04c8995121a 0x1ec052c31b0429))) (q (q (w 0x7c50f81870a6a 0x48c00188391496 0x15e42be806307b6 0xe74496808b0aee) (w 0x179c12a89c90726 0x1c22e8a030042 0x285c0fc89490162 0x2644868995001e)) (q (w 0x230421c8ba280f7 0xf24263870d042a 0x195c05c834d0a3e 0x112446e85df0d6e) (w 0x14bc09181270256 0x22e12486c50a66 0x2dc0f686b70171 0x9aa031c1f700c6)))) (q (q (q (w 0xd3402a830316b6 0x14540ff80b70d6e 0x24b42008b9d11d6 0x9544ca89c900c6) (w 0x243400780210bce 0x9243628a171406 0x29419a40b78aee 0x210c5258743030e)) (q (w 0xa3453f8338814b 0x14a41ed85650b6a 0x14d400f80a50a4e 0x15f405b81230006) (w 0x1ec0e3808b0af2 0x280c01085e71392 0x283c393800708ba 0x285c0fc89490162))) (q (q (w 0x2644868995001e 0x2e41928426803f 0x124411e84530006 0x252400f89ed19d2) (w 0x3c0038a1703f2 0x7e0588099121a 0x252403f8129033d 0x7c37086c11412)) (q (w 0x264486845d001e 0x1a9c359834c803f 0x1fe2c3811280f7 0x7540e880c10425) (w 0x1ec69f864b00fe 0x7dc042824507e2 0xe4c1ce892d0ae6 0x26400f89f880f7))))) (q (q (q (q (w 0x34040918066803f 0x100c28c830b03ca 0x1c405388eb125a 0x27e4507877b0492) (w 0x179c59585eb1086 0x280c486800f0042 0x21604c8a09142e 0xcd436c87410371)) (q (w 0x9bc18b808d1962 0x10c09e807b069a 0x139c04d845700aa 0x9246748d810b56) (w 0x842f389c90d8a 0x285c4ef8a03001e 0x27e404c89ed1412 0x24340038995010a))) (q (q (w 0x10e04c801f13be 0x27e40188399010d 0x292c2b08b2b13da 0x285c3b98b150d86) (w 0x7e4094809503be 0x179c1fd80431292 0x280c00780070042 0x264486801f13be)) (q (w 0x51a003c00706ba 0x63200fc315077a 0x9cc13b805501aa 0x16ac36280b90a2e) (w 0x5fc37b4021863e 0xc4a021c561085a 0x11440208adf0a0a 0x15a42ca88b90cc6)))) (q (q (q (w 0x2e413982010ade 0x106289831f0d8a 0x22e4078868d0a09 0x11dc2b785690b2a) (w 0x1ee03788eb03fe 0x544297805f090d 0x210c41c877b143e 0x116c2eb8276810b)) (q (w 0x22e40288d65051e 0xefc07681550902 0x149c2948561085a 0x1dc0038099010a) (w 0x1044fc40518a26 0x340409183fb0083 0x285c00781f91292 0x1de04c8007121a))) (q (q (w 0x1dc042c60713f1 0x21402840778132 0x3c0fc894900ee 0x14604c890d142e) (w 0x14403bc351000d 0x2524086892c80a3 0x21648681df03ca 0xfec58a81230081)) (q (w 0x10604c8007001e 0x35c0ca809705c1 0x1ddc3bc87590ffa 0x13ec03782ef02a2) (w 0x1f440ff883311d6 0x15842b285a10f9a 0x21e4be89c91406 0x33842d1807b0081))))))) (q (q (q (q (q (q (w 0x54403788eb03fe 0x21c29388430ef6 0x144c22e867912fa 0x15e42be8577121a) (w 0x16044a4810d125a 0x285c007808500a2 0x1c1a88099000e 0x145a020c00706a6)) (q (w 0x30dc5ab818d0d5e 0x14634982c904e6 0x21403dcc0112f9 0x1dec03b8353121a) (w 0x1c0078b2b1086 0x10604c804113be 0x8dc2fe80030041 0x7e44a489f9044e))) (q (q (w 0x18fc50b8007001e 0x264486804113da 0xb7a010c00706a6 0x1edc133841304da) (w 0x17b417887270ffe 0x2ee432c82148083 0x14bc21b80531212 0x213c44b88c90a52)) (q (w 0x1ce43d580411086 0x1c9c680812708fe 0x1842f682f102be 0x1fc03c81d680a7) (w 0x28405181a100aa 0x272c04080b501b6 0x58c08b8515023a 0x7940f4892d11d6)))) (q (q (q (w 0x2724501805303b2 0x845078727000e 0x25244be845d0b5a 0x243450b800f03f2) (w 0x210c29440538132 0x12743d584370082 0x49c095847f0e72 0x1062f682f102be)) (q (w 0x1ff43e889090821 0x17543bc8565073e 0x104011814b162a 0x26fa020c2f10e4e) (w 0x4744e580030102 0x23ac0b181170a2a 0x7640f281e9125a 0x15dc2be85790082))) (q (q (w 0x25f40fc894900a6 0x1c00789c91406 0x24340108a0f142e 0x1c1a885ad0132) (w 0x274041897c8083 0xca402089df0bd6 0x845078727000e 0x2644868a17001e)) (q (w 0x63437280d48083 0x2e428b827300aa 0x14e300831f0b56 0x18602a8b710125) (w 0x180402983970005 0x7e44a489f90b56 0x243450b8007001e 0x1de04c804113da))))) (q (q (q (q (w 0x48c3fe823f14f1 0xbc46808779156e 0x1b141a8897d00f6 0x285c393831f13f2) (w 0x13dc6a5407993be 0xf44382829319fa 0x1ff42088413079a 0x1ddc3bc8b0f1122)) (q (w 0x1ec17880750bf2 0x1c9c4e48a0312fa 0x285c007807906a2 0x24340108a0f000e) (w 0x8604c807713be 0x7cc4fc81230199 0x1d40ef8949063e 0x794496835112fa))) (q (q (w 0x1044f6800f0042 0x243403b89df000e 0x2ec0e940798132 0x1b8c0b782a100da) (w 0x167428485111172 0x23ac2b980790aee 0x7940f48949125a 0x150401081d903be)) (q (w 0x243402089ed00ee 0xd4c04c8007001e 0x1065048021800e 0x252409483531219) (w 0x1b600380990082 0x3c04c8d731219 0x53a03bc00706a6 0xfcc158856106a6)))) (q (q (q (w 0x297c03b85770e36 0x3c36180411292 0x26401086e1000e 0x7940a5400780da) (w 0x106028817c8043 0x1212028cb510e19 0x3184016406d80be 0x19bc300834d0bca)) (q (w 0x3540c68031049e 0xb631986c30b56 0x16ac2ff866d0765 0x1b94154823a80ef) (w 0xf0462a86f917e6 0x245a03cc57314be 0x266203dc8f7020a 0x43c4924081852e))) (q (q (w 0x43c4914083931a 0x144fc40859316 0x3e403c40058016 0x1203cc005000e) (w 0x2c03c803706a6 0x4a45584079800e 0x30400181d4810f 0x25240fb805500fe)) (q (w 0x192c39388b9010e 0x1be436b8a17046e 0x3154507818917e6 0x9f45d683c114ea) (w 0x15cc07e800f132a 0x3e448680370216 0xd4c03c800b000e 0xc8c0164003800a)))))) (q (q (q (q (q (w 0x24341ae8002800b 0x265404c80070216 0xd4400140078132 0x22d44b84003800e) (w 0x2e5b08974800f 0x179c54f80430a4d 0x1b344518a4b0002 0x9cc01640378006)) (q (w 0xc7c27486e10062 0x13341b685ab0a2e 0x306c0cc402d8bce 0x15669b895c8087) (w 0x1a6c22482c70055 0x179c12786650bbe 0x1ea015c6c50002 0x41448185730be2))) (q (q (w 0x1e62b084ad0a4e 0x22d400385ef12e5 0x9cc015851300f7 0x228c52580790402) (w 0x10c02a87250d9a 0x3c2f3800b0d8a 0x10e0018001063e 0x16ac28b827700e5)) (q (w 0x144c02040558d8a 0x10c31f805516aa 0xfec1b780010bce 0x10600186c7001e) (w 0x4ec09e84270bc1 0xe5c36280530692 0x17dc49940438b56 0x32142674053928e)))) (q (q (q (w 0x10c0294055971e 0xb402a8b4b06da 0xdbc02084cd0a1a 0x3c1fd85e70d8e) (w 0x1bca016c0030002 0x198431986470482 0x25ca020c6e11812 0x24fa021c5ef0bf6)) (q (w 0x149c4c385610a36 0x1c12980851246 0x1b344518a4b0086 0x3c00085210e4a) (w 0x67454f40538006 0x94c53e810f073a 0x22b43a180530be2 0x10426c87250d9a))) (q (q (w 0x3c2f383530a42 0x10c003800b005a 0x1a2003c0030002 0x179c0e589810bf6) (w 0x18fc2d580030002 0x228c52585488017 0xa9400587250d9a 0x3c1a980411b42)) (q (w 0x18fc2d58227005a 0xc00085e7000e 0x199c2b4804a8017 0x179c4c680830196) (w 0x1b84001800116aa 0x1b0c5ab820919da 0xd4c00580070dc2 0x37445864041805a))))) (q (q (q (q (w 0x14ec12986930106 0x45aa85e70a26 0x27f4001800f0e4a 0x18fc01683530082) (w 0x632003c00b000e 0x5741604005800a 0x143268b050b86 0xc437085ab03da)) (q (w 0x16142b480d2800b 0x66c5d2400b988a 0x17dc0dd85850ad2 0xfec66080050016) (w 0x1542d581fd001e 0xdb436284cd0bce 0xce2002c0030002 0x43c1ce8a9f15f2))) (q (q (w 0x22b43a180010bce 0x36ac2f040418d9a 0x3f42cf824f0aee 0x16ac00180010bce) (w 0x134410285730d8a 0x228450f853b0082 0x14ac0028b8b0d9a 0x154016800f06a6)) (q (w 0x1c266836d0b56 0x14ba002c0030002 0x1e1e9858100a2 0xb618e864903c5) (w 0x9240338d9f11b9 0x2442020c0010bce 0x2664040810b04a6 0x1461c982008087)))) (q (q (q (w 0x16d42b083390d8a 0x26640218a9f0a4e 0x42f389f114e6 0x228c52588ad0e86) (w 0x14e49c80030d9a 0x25421681471221 0x29cc4a68043153e 0x1dec002800f0002)) (q (w 0x15600186cd115a 0x14bc22482491949 0x1543708cc50aee 0x1b344508a1f00a6) (w 0x1400180010bce 0x1dec203814a80a7 0x157a02ac84f038e 0x10fc5df856902f2))) (q (q (w 0x1784511818d0d6a 0x14d42bb8449048e 0x21b404480550a66 0x48c09d813d01a2) (w 0x19c1ae8277001a 0x2aa400786c50492 0x42f380050a26 0x244202ac1af0006)) (q (w 0x14a200fc01f1ae6 0x29fc525839d033a 0x2540ef87730046 0x10fc05540238252) (w 0x51c032859b08a2 0x8c488853b062a 0x7c2bb857f0af6 0x144c0218055129a))))))))) (q (q (q (q (q (q (q (w 0x282c4e88a731332 0x14029800113e2 0x140b08003001e 0x10e1ae8904803f) (w 0x2e1c2bb85330252 0x25042898aa90c66 0x42f385ef13ae 0x279436180050006)) (q (w 0x28244fe405393fa 0x20c0e34055803e 0x191437c839303da 0x19a42c2804b0ade) (w 0x2aa431985d9170e 0x179c2f789d70a26 0x14c4f286c30cce 0x7c4c689fd000a))) (q (q (w 0x7e02a80030002 0x564297847f0185 0x10b425a843916fa 0x179c0858a9f0a4e) (w 0x1dec0b980010bde 0x287c4518a4b115a 0x14e39286cd1142 0x94511837d1ba1)) (q (w 0x10ac01584490112 0x4ec09e86b702b2 0x2aa403380410246 0x42f3851306ba) (w 0x1412486c50e4a 0xce2012c003001e 0x149c2da856100a2 0x1b1400085e7153e)))) (q (q (q (w 0x228c52588ad0e86 0x2402028c0030d9a 0x94028810b06ba 0x42f7800f0e4a) (w 0x157a012c0050006 0x63407f8015070e 0x804378802b0c8a 0x4f435b86b51136)) (q (w 0x19c02082770276 0x144c0068aa90316 0x1b14124802516f6 0x1c9400280010bce) (w 0x36001800f003e 0x240c03381230931 0x144c1ae8aa906fe 0x279c4da80010bce))) (q (q (w 0x228c52588ad0ef6 0x3436688a1143e 0xc007801f0e4a 0x492012c0050492) (w 0x1c429388e10ac2 0x275409f810b0a82 0x1061ae89028057 0x1436380250056)) (q (w 0x228c52588ad0ef6 0x1c94006898b0d9a 0x36001800f003e 0x965a5894300a5) (w 0x15cc015c4490089 0x261c2c088f10a5e 0x228450f800511e6 0xc00787250d9a))))) (q (q (q (q (w 0xc007802506ba 0x14ba012c6c5000a 0x16043b089210056 0x287c0128a95130e) (w 0x1c9400286cd1142 0xc00085ef001e 0x2d2c47c40258d8a 0x3c012893506ba)) (q (w 0x3400f80050006 0x24fc5a58040804b 0x7c002800d004a 0x10a006c003001e) (w 0x17bc4f989d700a6 0x2634007801f000a 0x27940018001001a 0x15cc15a400d801a))) (q (q (w 0x144c245401f8c7e 0x15a42b784450582 0x170c119801f015a 0x42f385ab044e) (w 0x14001800f07f6 0xd9a00fc00d0c7e 0xe4c21683390432 0x18fc00280370a52)) (q (w 0x228c52588ad0e86 0x12a012c0030d9a 0x1b0c2b4856f0cce 0x7c00689fd19da) (w 0xde08580428057 0x3c0158725004a 0x7c00680050006 0x275a006c01f131a)))) (q (q (q (w 0x1200fc9e50bde 0x36006802586a2 0x228c04a8b5f0d99 0xae4218a4b0ef6) (w 0x8a020cb3b13c9 0x251c6b9857f0af6 0x8e00085e913fe 0x35cc0ef817707e9)) (q (w 0x279c4f5867b0e52 0x11744e98a090046 0x14a420f8527152e 0x340008a8d0056) (w 0x2c22011c003001e 0x12e1ba80458af2 0xbc1cd839d07fe 0x4ac09380e50392))) (q (q (w 0x11744f389eb0932 0x12d420f8001152e 0x1dec45185290a4e 0x22845178a1f115a) (w 0x159a028c7250d9a 0xd3442e83c9008a 0x11618b812308fe 0x564024857d0429)) (q (w 0xe74022814d0a66 0x10e457f83390636 0x287c51780510b6a 0x22b4450877b0e86) (w 0x117401187250d9a 0x10412486c5152e 0x149c25a841f000a 0x4546802b0a52)))))) (q (q (q (q (q (w 0x8e001800f001a 0x8c020c351139d 0xc000800d000a 0x2a3408580408047) (w 0x400680050046 0x8e002835d0006 0x12020c2d30479 0x1041a6404586ba)) (q (w 0xcdc1c98317147a 0x158414082190672 0x3454f8527085a 0x48c12486c51b02) (w 0x14674844902b2 0x292c45687430046 0x10600186cd1146 0x2404031800711e5))) (q (q (w 0x42c2fa804f1222 0x179c020837706fa 0x1b142d5800d0002 0x15dc51781590246) (w 0x1b344508a1f0a5e 0x33a4224800f008a 0x1060018023000a 0x114c37d83a305b9)) (q (w 0x26241bc89350922 0x264c47c85f50252 0x11240ac81230082 0xc0008ce9008a) (w 0x106011800d000a 0xffc584857d00f9 0x7240728a1303ca 0x4ac0938a09005e)))) (q (q (q (w 0x16b404a8499128e 0x22b43bd81730046 0x12d44508a2f143e 0x1b344518a4b0a4e) (w 0x27fc001800f153e 0xd744854045801a 0x343c00280450093 0x40068041131a)) (q (w 0xe6c02540458006 0x3944fe81e507fe 0x49c504802f0392 0x25424c89410256) (w 0x3468780230b5a 0x287c456877b02e6 0x149c25a88a1145e 0x2a7c36688a31496))) (q (q (w 0xc00089f3001e 0x263400280450086 0x1044c680370082 0x2a41fc4037800a) (w 0x18cc1918acd0016 0x92404d81e309ce 0x1b842d58ce91b02 0x149c01580488083)) (q (w 0xff41f982b10ac2 0x1b8400780cb0016 0x10468789dd0d86 0x42f380050046) (w 0x264c10e800d0006 0x3c01b8b8b0e52 0x3400282550006 0x36b42074003804a))))) (q (q (q (q (w 0xe7423e81e50042 0x2e2c38ce0800b 0x3601d803501b5 0xe74081819302a1) (w 0x862c28cc4801f 0x8e0f28221001d 0x12015c20d008d 0xf7459040058206)) (q (w 0x8842f98c94806f 0x1fc462f871c8077 0x1fc402d80c88083 0x1162ff85c68087) (w 0x234a023c5e70001 0xb3c28f404983d2 0x2de2025c5e10bb6 0x1abc37386e9005a))) (q (q (w 0xb666286610c12 0x2862007c1e5001d 0x16ac09c404f8006 0x6941c781ac80a3) (w 0x1162d5804480a7 0x15637d81af168d 0x24bc366810f1535 0x22c4013886b041e)) (q (w 0x27ec2d588bb0d8a 0x158400085f113de 0x1544a581fb0b3a 0x144c29d897f0aee) (w 0x269c01c8dd080ab 0x14bc2998449009a 0x27bc36688a1143e 0x1a01cc0010be2)))) (q (q (q (w 0x1b344508a1f145e 0x27ec30886c50b56 0x1e4bf80550072 0x1c4f785f10001) (w 0xc4cb400792fe 0x136169851e8073 0x28842ef8c610699 0x15636286090492)) (q (w 0x5b41a683c70399 0x114c3f5405b8646 0x2e3454f40638d8a 0xd544d680f9142a) (w 0xab4321834f0682 0x8d42e385c5085a 0x196300831f0b56 0xd1c319804d0bb9))) (q (q (w 0x1cfa034c6c501aa 0x1940df40718692 0xd32032c5ab046a 0x1b14127821705a6) (w 0x115c5bf806880e7 0xd3427383850036 0xc7c2d586c50272 0x3cc358827f002e)) (q (w 0x9c00d40698a3a 0x130422280798ca6 0xebc19d85c70b8a 0x4c2d586c501aa) (w 0x1f628e86b104fe 0x1f41a380690bb9 0x115a034c5ab0d8a 0x139c33a801b16fe))))))) (q (q (q (q (q (q (w 0x1bac00b81390bba 0xc7c03486b915c2 0x9fc14186c50b56 0x1714260807880fb) (w 0x1c419f820b0b8e 0xe3437286eb00fa 0x1b1413f80690d72 0x192034c31f0b56)) (q (w 0x16ac127818d0a2e 0x132009c0690026 0xcfc38885c50c86 0x1cc1a686b9031a) (w 0x1a418f80eb01de 0x4c2ee813909ce 0xd02026c6c50b56 0x19611a85c5055a))) (q (q (w 0x1c60fe86e30035 0x1c450a8b9302b1 0x48c07984570d72 0xc404f807306aa) (w 0x139c0268065031a 0x4c09c85dd0892 0x16ac362801700d2 0x10a45804013863e)) (q (w 0x190c2528341031a 0xe5c2e284570416 0x632008c011046e 0x1941a08653075e) (w 0x171c2e2820b0886 0x109c11b83970022 0x17742ed821704a2 0x4c18f85ab0d8a)))) (q (q (q (w 0x2ffc03184448023 0x194c10885c5046e 0x2b8435c84290942 0x4c18f85ab0d8a) (w 0x5e0088661004a 0xfc10580630849 0x16ac11a80650b8e 0x166a018c013063e)) (q (w 0x128422285c30d12 0x1ae421485570aaa 0xd4c1a685410716 0x4e402c867506aa) (w 0x16ac362806304a2 0x21ac0088013063e 0x5c0c680250026 0x15542cd40178062))) (q (q (w 0x1a2435c80150aae 0x150432983890cc6 0x82c1aa84430682 0x8dc1cb85c70b8a) (w 0x1b140c6801706a6 0x94008831f0b56 0xe5c22b40178062 0x1cc09c8059084e)) (q (w 0x16ac00b824f0ce2 0x460088013063e 0x3132009c51101bd 0x26a200bc16f0b0e) (w 0x9650a8d79171a 0x17fc50a80470021 0x30e2008c0030022 0x1ba40f140318206))))) (q (q (q (q (w 0x7d4030403f8d5e 0x1361778108808f 0x2842020c0430081 0xc021c97f0bee) (w 0xc4fd40618002 0xc1ab804280cb 0xa940d640438002 0x182029c17100a6)) (q (w 0x444fd406986ba 0x1c60008003153a 0xbc18b875305b9 0x14d4091812b024e) (w 0x252c67482490892 0x1c44cb80af012a 0x273454e89fb0b5a 0x1174000890f135a))) (q (q (w 0x287c456877b1146 0xc01286cd1142 0x10c03080690d8e 0xbe0018d54804b) (w 0x940018b991431 0x644033894a8087 0x56421681230252 0x92400085e7153e)) (q (w 0x1860018ce90892 0x10c1ab80af0e9a 0xc008802f027e 0x141ed402f804a) (w 0x26b4003890f015e 0x10e50389cd132e 0x19c18486431935 0x22f42be8b470086)))) (q (q (q (w 0x292c50f8a2f0a5e 0x48c3ff877b0e86 0x56445688a31142 0xbc01280030d9a) (w 0x14422480110df6 0x179c2d585dd0cae 0x2f0a021c6c50002 0x28dc1118ce1015e)) (q (w 0x1a600185770b02 0x106a038c359015d 0x5340ec8259088e 0x48c1ac890f0a6e) (w 0x6340148323069a 0x10b42e186430d16 0x14bc427877b0a52 0x179c53f8a4b00d2))) (q (q (w 0xc038899712fe 0x19c18483ac80e7 0x14d42978123168e 0x1d343928073108e) (w 0x1442ee84490086 0xbc28980030d8e 0x179c00e80110df6 0x942d586c50002)) (q (w 0x4a402d894a8087 0x1bc0188d8d125e 0x1b141ac8419121e 0xd24018c00311da) (w 0x242028c0290ee6 0x269c24285cb0066 0x1445258529085a 0x31e418483110522)))))) (q (q (q (q (q (w 0x1d343498b3100e2 0x42f380630a26 0x942d586c5004e 0x265c017897f0086) (w 0xc2019c0030022 0xc4414881230052 0x1a459885330612 0x9428986c707f6)) (q (w 0x2a7a018c003132e 0x26b400380af159e 0x1dec5258a1f0062 0x1b3445688a31142) (w 0x9c00085e70066 0x10c01285ab0d8a 0x444cb802f12fe 0x1c1b740318006))) (q (q (w 0x94363874d135a 0x252a003c003132e 0xda005ca370016 0xce375821f02ea) (w 0x179c1c8839309a5 0x14a42168a7f0dd6 0x22ec48740379496 0x5ec4a5886b00d6)) (q (w 0xcc497803702f2 0x18c00380710052 0x240088997005e 0x1b1401380030c82) (w 0xc4321818d0646 0x179c2d58025003a 0x155456640078002 0xd6448783a90016)))) (q (q (q (w 0x1d343928033125e 0x1c3b988a30d9a 0x190c004818d0dd6 0xc4cb80310c82) (w 0x179c00e80110d8e 0x16ac36280270002 0x109c3f84007804a 0x2efc00d8019002a)) (q (w 0x19046788a188017 0xc36280270016 0x9428980010bce 0x82008c0070b56) (w 0x4450c80198dce 0x1e0018007004a 0x462b585870685 0x54a003c00700c9))) (q (q (w 0x18cc5c3401b8006 0x861a880ae803b 0x1b200ec6c30039 0x179c54f814d085a) (w 0x1b34456877b0002 0x2d1a013c1590892 0x3e40ad802d03f6 0x14bc54f81230aee)) (q (w 0x51c224842d02b2 0xc29d808f062a 0x228450f8065004a 0xa6001890f0d9a) (w 0xb64f785f112fd 0x1c00080030052 0xbe55282688053 0x1984018ca99135d))))) (q (q (q (q (w 0xb40158147005e 0xb2017c5130bce 0x243c017874d0056 0x9400080030052) (w 0x2862014c065000e 0x179c001830d17c2 0x19401285130002 0xbe3198d968057)) (q (w 0xc43308adf007e 0x179c001802d0056 0x1c01285130002 0x6c016402b80ca) (w 0x4001802b0e4a 0xfec00d402b800e 0x1c0018001005a 0x4001802c8037))) (q (q (w 0x10e454f402d800e 0xc6095847f01f6 0xc0028351132d 0x22b43a1877b0ffe) (w 0x1612486c50d9a 0x2bfc48485451611 0x21744cb828b0ace 0xc41a880670e72)) (q (w 0x10dc09181270256 0x9c29384390b6a 0x292c4568743153e 0x27345038a2f1146) (w 0x141248b4b1296 0x42f386cd1142 0xc4d680210006 0x4fc03280250a26)))) (q (q (w 0xb400d802b0052 0x16003800313de 0x1abc57082c50bb9 0x19845f0802f0d82) (w 0x9428980010bce 0x140018a1900ca 0x16002804e800f 0x1c002866115bd)) (q (w 0x179c012851300ca 0x17bc60240058002 0x141c28780b30016 0x179c330801915be) (w 0x78df6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,991336),(1,253),(2,1646713),(3,77077913371517614587584617),(4,138553096519884),(6,7674732831760427630725),(7,2398315440155648008200),(8,120410483187869),(9,7563957790076728098952),(10,119860593524869),(11,8080390062947265814670),(14,140203907596460),(15,1035953272043544681),(16,138549807742997),(17,30527775260712291088408584),(28,1474612),(29,3726683695788543254548),(32,77077913403059858168152254),(34,1121523316177797284),(35,8191129075284660371601),(36,10330469437794794242065),(37,628947897750361596845895565510),(38,31434469571377318393446417),(39,2080894),(41,5111711971772587440219856609452180),(42,72846562322414616415027369),(46,7464243680949863528136664741707804),(48,596756922851006001809081966612),(59,1148554809681158351),(61,1026930677478531177),(74,1261043631872221204),(87,138550545940501),(98,596758434119231254397359390888),(113,1085488470972170385),(116,1728667),(184,98967322140813),(200,1085493417432424617),(264,76171182117838041390874820),(449,1121528813266215072),(454,1108009767241474203),(516,3837377668280769347604),(536,1121515618052923526),(546,112163609419908),(582,136905708314825),(793,17114325164),(911,138553767559237),(934,1135012667871715449),(987,3547433),(1119,1148554810352263394),(1133,1144046262788145329),(1200,9224493560170953719986),(1295,3383639),(1299,136904701681880),(1312,22884892742),(1317,3416405),(1343,3416373),(1348,306273915075067924),(1361,118761215754333),(1391,1085498367650955437),(1411,12544830931145294381076),(1415,257506036793989633953746812936),(1417,1950087779065298969),(1418,414348759582031892),(1450,1035937876733272169),(1483,1135032463845695593),(1572,70126110225837986101665990),(1604,1121526065091354820),(1706,16912818200),(1709,544759510679549850211432243333),(1729,113263121064073),(1741,22953058326),(1752,17114808479),(1754,1531279403542552601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s1652298 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x9ac1a3834b0e35 0x5401a86e70b0a 0x1a74283850f088a 0xc143218191045e) (w 0x179c0038b55003e 0x154020807a800f 0x7431989fb0cc2 0x400280070006)) (q (w 0x27842fa8a10800f 0x400180070017 0xc0054007800a 0x84030400b8002) (w 0xd5c1ae874d1aaa 0x1c005804f0006 0x17ec4bf4007800a 0xc002800713c2))) (q (q (w 0x40018b970002 0x600189fb000a 0x23b2002c35f12fd 0x7640f485a10a22) (w 0x2e51389fa800f 0x5601d86a31511 0x6624084bf1891 0x1a00dc3550071)) (q (w 0x36c437380090ae2 0x243c0ef894b0b1a 0x292c583400786c2 0x54458787730432) (w 0x794003892e803b 0x26b42fc82f1003a 0x22fc03b835b1422 0xd84487800500ea)))) (q (q (q (w 0x22003c5ab0bfe 0x177400b88db0026 0x360c128805700b2 0x17fc35f804b0862) (w 0x42c4fd80070b56 0x27841b0890f0036 0x2432080c4800f 0x95400385190022)) (q (w 0x16ac2ff8329000a 0x11a003c01b13f6 0x198c56f85dd0692 0x26284858b0d7e) (w 0x24108800d0889 0x1c24f8509017a 0x77c476892f1296 0xd8448781e903ca))) (q (q (w 0x7644fd85ab0bfe 0x261ad89ac800f 0x7dc4b0855d1ab5 0x6ac02980e9071a) (w 0xc5c4978393007a 0xcdc00783390472 0x322410c81710552 0x149c2168561008a)) (q (w 0x1dcc53f8a4b0a52 0x241fd800702a2 0x1afc12a89fb0b56 0xca400289e100ea) (w 0x6c1b0890f0216 0x1c7c1108014800f 0x6c085800713de 0x27841b0890f000a))))) (q (q (q (q (w 0x210c3518b12800f 0x42c1108db50076 0x243c00289e10036 0x1c00589ef06c2) (w 0x7dc5518526800f 0x8c3b9892f1496 0x144c002806f0092 0x2bc4cb835b135a)) (q (w 0x14e424689ef06aa 0x243c00386bf1422 0x1124520400b86c2 0x158400c85770a4e) (w 0x23b40ff80e30706 0xd5405785130016 0x284430c848d06c2 0x2e00385390d7e))) (q (q (w 0x158450f8d9b0b35 0x4a404a8b150ee2 0x2bc005894b03be 0x144c1ad8355135a) (w 0x14e41b0890f1422 0x1024544400b800e 0x101c02e852e801b 0x287c44b83390a4e)) (q (w 0x1ebc3db8a7f1496 0x8c1318b0f0f62 0x1224240805f0892 0x17b4110800d085a) (w 0x182c4fd400d85e2 0x1344768515001a 0x17b400389cd0a72 0xd8448782210016)))) (q (w 0x27ba002c009000a 0x1c35f8005091a 0xd8405740058036 0x2852002c355000a) (w 0x180050002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  intro h28 h42 h43 h44 h51 h58 h59 h62 h81 h91 h92 h112 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u112 Z813 112),Z4155,(R u112 Z813 112),(R u112 Z813 112)⟩,Z1614,Z2676⟩,⟨⟨Z174,Z3820,Z174,Z174⟩,(R u85 Z1064 85),Z1865,Z2882⟩,⟨⟨(R u42 Z469 42),Z3928,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1218,(R u112 Z2042 112),Z3225⟩,⟨⟨(R Z670 u69 69),Z4033,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1467 21),(R u43 Z2401 43),Z3446⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3660,(R u1 Z36 1),(R u1 Z36 1)⟩,Z898,(R u37 (R u1 Z1672 1) 37),Z2699⟩,⟨⟨Z287,Z3858,Z287,Z287⟩,(R u85 Z1105 85),(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨⟨(R Z509 u106 106),Z3949,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u121 Z1271 121),(R u42 Z2135 42),Z3263⟩,⟨⟨Z702,Z4071,Z702,Z702⟩,Z1517,(R (R u112 Z2485 112) u128 128),Z3496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z960 u27 27) u51 51),Z1754,Z2791⟩,⟨⟨Z346,Z3882,Z346,Z346⟩,(R u21 Z1142 21),(R u101 Z1937 101),(R u121 Z3036 121)⟩,⟨⟨Z566,(R Z3974 u51 51),Z566,Z566⟩,(R Z1339 u122 122),(R (R Z2273 u106 106) u107 107),Z3331⟩,⟨⟨Z749,Z4093,Z749,Z749⟩,Z1545,Z2580,Z3524⟩⟩,⟨⟨⟨Z149,Z3754,Z149,Z149⟩,(R Z1014 u28 28),Z1822,Z2837⟩,⟨⟨Z405,Z3910,Z405,Z405⟩,Z1190,(R u101 Z1987 101),(R u121 Z3132 121)⟩,⟨⟨Z621,Z4009,Z621,Z621⟩,(R u92 (R u91 Z1430 91) 92),Z2329,Z3410⟩,⟨⟨Z785,(R Z4112 u62 62),Z785,Z785⟩,Z1583,Z2644,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u112 Z819 112),(R Z4159 u62 62),(R u112 Z819 112),(R u112 Z819 112)⟩,Z1626,Z2680⟩,⟨⟨Z183,Z3825,Z183,Z183⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1870,Z2888⟩,⟨⟨(R u42 Z474 42),Z3935,(R u42 Z474 42),(R u42 Z474 42)⟩,Z1223,(R u112 Z2046 112),(R Z3233 u59 59)⟩,⟨⟨Z681,Z4038,Z681,Z681⟩,(R u85 Z1482 85),(R u112 Z2416 112),Z3458⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,(R u1 Z42 1),(R u1 Z42 1)⟩,Z906,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3862,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1109 85),(R u101 Z1901 101),(R u121 Z2936 121)⟩,⟨⟨(R u43 Z519 43),Z3956,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1288,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3282⟩,⟨⟨Z721,Z4075,Z721,Z721⟩,Z1529,(R Z2511 u51 51),Z3503⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z971 91),Z1765,Z2795⟩,⟨⟨Z359,Z3886,Z359,Z359⟩,(R u85 Z1159 85),(R u37 Z1959 37),(R (R (R Z3073 u44 44) u58 58) u59 59)⟩,⟨⟨(R Z587 u44 44),Z3978,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u92 (R u91 Z1375 91) 92),(R u37 Z2285 37),Z3352⟩,⟨⟨Z768,Z4097,Z768,Z768⟩,Z1553,(R Z2592 u122 122),Z3543⟩⟩,⟨⟨⟨Z155,Z3765,Z155,Z155⟩,(R u92 Z1033 92),(R Z1840 u44 44),Z2841⟩,⟨⟨(R Z429 u41 41),Z3914,(R Z429 u41 41),(R Z429 u41 41)⟩,Z1195,(R u101 Z1997 101),(R u121 Z3144 121)⟩,⟨⟨(R Z644 u5 5),Z4017,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u92 Z1434 92),(R u112 Z2358 112),Z3422⟩,⟨⟨Z794,Z4143,Z794,Z794⟩,Z1587,Z2658,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4163 u62 62),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1631 u28 28),Z2685⟩,⟨⟨Z188,Z3829,Z188,Z188⟩,(R u21 Z1080 21),(R u37 Z1876 37),Z2898⟩,⟨⟨(R u42 Z479 42),Z3939,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1228,(R u112 Z2052 112),Z3252⟩,⟨⟨Z689,Z4045,Z689,Z689⟩,Z1496,Z2428,Z3471⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,(R u65 Z62 65),(R u65 Z62 65)⟩,Z924,Z1724,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z323 u5 5),Z3866,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1128,(R u37 Z1907 37),(R u121 Z2940 121)⟩,⟨⟨(R Z533 u27 27),Z3960,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1305,(R (R u43 (R Z2192 u41 41) 43) u44 44),Z3319⟩,⟨⟨Z729,Z4079,Z729,Z729⟩,Z1536,Z2548,Z3509⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z982 91),Z1797,Z2802⟩,⟨⟨Z376,Z3897,Z376,Z376⟩,(R u85 Z1169 85),(R u37 Z1970 37),(R (R (R Z3077 u28 28) u44 44) u59 59)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z3983,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u92 (R u91 Z1422 91) 92),(R Z2299 u41 41),Z3378⟩,⟨⟨Z773,Z4101,Z773,Z773⟩,Z1562,Z2626,Z3560⟩⟩,⟨⟨⟨Z159,Z3775,Z159,Z159⟩,(R u21 Z1048 21),Z1845,Z2851⟩,⟨⟨(R u65 Z443 65),Z3918,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1200,Z2009,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z650,Z4022,Z650,Z650⟩,Z1447,(R u112 Z2370 112),Z3432⟩,⟨⟨(R Z803 u48 48),Z4147,(R Z803 u48 48),(R Z803 u48 48)⟩,(R u91 Z1596 91),Z2662,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3653,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,(R Z4167 u62 62),Z883,Z883⟩,(R u92 Z1649 92),Z2690⟩,⟨⟨Z262,Z3833,Z262,Z262⟩,(R u21 Z1084 21),(R u37 Z1882 37),(R Z2909 u128 128)⟩,⟨⟨Z496,Z3944,Z496,Z496⟩,(R u57 Z1242 57),(R u112 Z2057 112),(R Z3259 u128 128)⟩,⟨⟨Z693,Z4049,Z693,Z693⟩,Z1506,(R u112 Z2474 112),Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z930 u81 81),(R u42 Z1732 42),Z2766⟩,⟨⟨Z333,Z3872,Z333,Z333⟩,(R u21 Z1132 21),(R u37 Z1913 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u91 Z546 91),Z3967,(R u91 Z546 91),(R u91 Z546 91)⟩,(R (R Z1314 u28 28) u58 58),(R u112 Z2266 112),Z3325⟩,⟨⟨Z743,(R Z4089 u51 51),Z743,Z743⟩,Z1541,(R Z2562 u58 58),Z3517⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1005,(R Z1815 u107 107),Z2814⟩,⟨⟨Z400,Z3903,Z400,Z400⟩,Z1182,(R u37 Z1974 37),(R u57 Z3117 57)⟩,⟨⟨(R u92 Z608 92),Z3993,(R u92 Z608 92),(R u92 Z608 92)⟩,(R u92 (R u91 Z1426 91) 92),(R u101 Z2317 101),Z3395⟩,⟨⟨Z777,Z4108,Z777,Z777⟩,(R Z1574 u27 27),Z2639,Z3566⟩⟩,⟨⟨⟨Z163,Z3813,Z163,Z163⟩,(R u21 Z1057 21),Z1855,Z2859⟩,⟨⟨Z459,Z3923,Z459,Z459⟩,Z1214,Z2030,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z660,Z4029,Z660,Z660⟩,(R u21 Z1458 21),(R u43 Z2394 43),Z3437⟩,⟨⟨Z808,(R Z4151 u51 51),Z808,Z808⟩,Z1603,Z2666,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z815,Z4156,Z815,Z815⟩,Z1620,Z2677⟩,⟨⟨Z176,Z3821,Z176,Z176⟩,(R u85 Z1066 85),Z1866,Z2884⟩,⟨⟨Z471,Z3932,Z471,Z471⟩,Z1220,Z2043,Z3227⟩,⟨⟨Z671,Z4035,Z671,Z671⟩,Z1470,(R Z2406 u48 48),Z3447⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R u1 Z37 1),(R u1 Z37 1)⟩,Z899,(R u37 (R u1 Z1678 1) 37),Z2700⟩,⟨⟨Z288,Z3859,Z288,Z288⟩,(R u85 Z1106 85),(R u101 Z1892 101),(R u57 Z2927 57)⟩,⟨⟨Z512,Z3953,Z512,Z512⟩,(R u121 (R u91 Z1274 91) 121),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3269⟩,⟨⟨Z703,(R Z4072 u51 51),Z703,Z703⟩,(R Z1524 u62 62),(R (R u112 Z2486 112) u128 128),Z3498⟩⟩,⟨⟨⟨Z88,Z3715,Z88,Z88⟩,(R (R Z962 u27 27) u51 51),Z1757,Z2792⟩,⟨⟨(R Z349 u69 69),Z3883,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1154,(R u101 Z1939 101),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z567,Z3975,Z567,Z567⟩,(R u92 (R u91 Z1368 91) 92),Z2276,Z3339⟩,⟨⟨Z757,Z4094,Z757,Z757⟩,Z1546,(R Z2588 u122 122),Z3525⟩⟩,⟨⟨⟨Z150,Z3756,Z150,Z150⟩,(R Z1015 u28 28),Z1825,Z2838⟩,⟨⟨Z406,(R Z3911 u51 51),Z406,Z406⟩,Z1191,(R u101 Z1988 101),(R u121 Z3137 121)⟩,⟨⟨(R Z640 u5 5),Z4011,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u92 Z1431 92),(R u42 Z2336 42),Z3412⟩,⟨⟨Z788,Z4113,Z788,Z788⟩,(R u91 Z1584 91),Z2645,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u112 Z821 112),Z4160,(R u112 Z821 112),(R u112 Z821 112)⟩,(R Z1627 u28 28),Z2681⟩,⟨⟨Z185,Z3826,Z185,Z185⟩,Z1076,(R u37 Z1873 37),Z2889⟩,⟨⟨(R u42 Z475 42),Z3936,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1224,(R u112 Z2048 112),(R Z3234 u59 59)⟩,⟨⟨Z683,Z4042,Z683,Z683⟩,(R u85 Z1488 85),(R u112 Z2417 112),Z3467⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R u1 Z43 1),(R u1 Z43 1)⟩,Z908,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z300,Z3863,Z300,Z300⟩,(R u85 Z1110 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2937 121)⟩,⟨⟨(R u43 Z521 43),Z3957,(R u43 Z521 43),(R u43 Z521 43)⟩,Z1293,(R (R u42 (R Z2142 u41 41) 42) u58 58),(R (R Z3288 u48 48) u62 62)⟩,⟨⟨Z722,Z4076,Z722,Z722⟩,Z1530,(R u121 Z2516 121),Z3505⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3721,(R u1 Z102 1),(R u1 Z102 1)⟩,Z972,(R u43 Z1770 43),Z2796⟩,⟨⟨Z365,Z3892,Z365,Z365⟩,(R u85 Z1166 85),(R u37 Z1960 37),(R (R (R Z3074 u28 28) u58 58) u59 59)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z3979 u62 62),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u92 (R u91 Z1376 91) 92),(R u37 Z2290 37),Z3359⟩,⟨⟨Z770,Z4098,Z770,Z770⟩,Z1556,(R Z2593 u122 122),Z3547⟩⟩,⟨⟨⟨Z156,Z3769,Z156,Z156⟩,Z1038,(R Z1842 u44 44),Z2842⟩,⟨⟨(R u65 Z434 65),Z3915,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1196,(R u101 Z1998 101),(R u121 Z3150 121)⟩,⟨⟨Z645,Z4019,Z645,Z645⟩,(R u92 Z1435 92),(R u112 Z2359 112),Z3424⟩,⟨⟨(R Z799 u48 48),Z4144,(R Z799 u48 48),(R Z799 u48 48)⟩,Z1588,Z2659,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4164,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1632 u28 28),Z2686⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,(R u21 Z1081 21),(R u37 Z1878 37),(R Z2906 u128 128)⟩,⟨⟨Z480,Z3940,Z480,Z480⟩,Z1229,(R u112 Z2054 112),Z3253⟩,⟨⟨Z690,Z4046,Z690,Z690⟩,Z1500,(R Z2434 u107 107),Z3473⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,(R u65 Z64 65),(R u65 Z64 65)⟩,Z925,(R u42 Z1726 42),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z326 u5 5),Z3868,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1129,(R u37 Z1908 37),(R u121 Z2941 121)⟩,⟨⟨Z539,Z3963,Z539,Z539⟩,(R (R Z1310 u28 28) u58 58),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3321⟩,⟨⟨Z731,Z4080,Z731,Z731⟩,Z1537,Z2551,Z3512⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3742,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z985 u81 81),Z1801,Z2803⟩,⟨⟨Z377,Z3898,Z377,Z377⟩,(R u85 Z1170 85),(R u37 Z1971 37),(R u92 Z3098 92)⟩,⟨⟨(R u92 Z599 92),Z3987,(R u92 Z599 92),(R u92 Z599 92)⟩,(R u92 (R u91 Z1423 91) 92),(R u101 Z2304 101),Z3384⟩,⟨⟨Z774,Z4102,Z774,Z774⟩,Z1563,Z2627,Z3561⟩⟩,⟨⟨⟨Z160,Z3776,Z160,Z160⟩,(R u21 Z1050 21),Z1848,Z2855⟩,⟨⟨(R u65 Z447 65),Z3919,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1201,Z2011,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z651,Z4026,Z651,Z651⟩,(R u21 Z1449 21),(R u112 Z2371 112),Z3433⟩,⟨⟨Z804,(R Z4148 u51 51),Z804,Z804⟩,(R u91 Z1597 91),Z2663,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3654,(R u65 Z32 65),(R u65 Z32 65)⟩,Z894,(R Z1656 u128 128),Z2692⟩,⟨⟨(R Z270 u5 5),Z3835,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1085 21),(R u37 Z1885 37),(R Z2910 u128 128)⟩,⟨⟨Z497,Z3946,Z497,Z497⟩,(R u57 Z1245 57),Z2060,(R Z3260 u128 128)⟩,⟨⟨Z694,Z4065,Z694,Z694⟩,Z1511,(R (R u112 Z2482 112) u128 128),Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z932 u81 81),Z1735,(R Z2777 u62 62)⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,(R u21 Z1133 21),(R u101 Z1932 101),(R u121 Z3026 121)⟩,⟨⟨(R u91 Z550 91),Z3968,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u92 Z1325 92),(R u112 Z2267 112),Z3326⟩,⟨⟨Z745,(R Z4090 u51 51),Z745,Z745⟩,Z1542,(R Z2563 u58 58),Z3519⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3747,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1010 u28 28),(R Z1817 u107 107),Z2815⟩,⟨⟨Z401,Z3904,Z401,Z401⟩,Z1187,Z1983,(R u57 Z3118 57)⟩,⟨⟨Z613,Z4001,Z613,Z613⟩,(R u92 (R u91 Z1427 91) 92),(R u101 Z2320 101),Z3399⟩,⟨⟨Z778,Z4109,Z778,Z778⟩,(R Z1575 u27 27),Z2641,Z3568⟩⟩,⟨⟨⟨Z164,Z3814,Z164,Z164⟩,(R u21 (R Z1059 u5 5) 21),Z1861,Z2874⟩,⟨⟨(R u42 Z463 42),Z3925,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1215,(R Z2032 u48 48),Z3211⟩,⟨⟨Z663,Z4030,Z663,Z663⟩,(R u21 Z1461 21),(R u43 Z2395 43),Z3439⟩,⟨⟨(R u112 Z810 112),(R (R Z4152 u51 51) u62 62),(R u112 Z810 112),(R u112 Z810 112)⟩,Z1606,Z2667,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u112 Z816 112),Z4157,(R u112 Z816 112),(R u112 Z816 112)⟩,Z1621,Z2678⟩,⟨⟨Z180,Z3823,Z180,Z180⟩,(R u85 Z1068 85),Z1867,Z2885⟩,⟨⟨(R u42 Z472 42),(R Z3933 u51 51),(R u42 Z472 42),(R u42 Z472 42)⟩,Z1221,Z2044,Z3231⟩,⟨⟨Z677,Z4036,Z677,Z677⟩,(R u85 Z1475 85),(R u112 Z2411 112),Z3449⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R u1 Z38 1),(R u1 Z38 1)⟩,Z901,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z290,Z3860,Z290,Z290⟩,(R u85 Z1107 85),(R u101 Z1895 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z513,(R Z3954 u51 51),Z513,Z513⟩,(R u121 (R u91 Z1277 91) 121),(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3271⟩,⟨⟨Z719,Z4073,Z719,Z719⟩,(R Z1525 u62 62),(R (R u112 Z2487 112) u128 128),Z3500⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u91 Z967 91),(R Z1760 u106 106),Z2793⟩,⟨⟨(R Z352 u69 69),Z3884,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1156 85),(R u101 Z1941 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z570,Z3976,Z570,Z570⟩,(R u92 (R u91 Z1369 91) 92),(R u37 Z2278 37),Z3341⟩,⟨⟨Z761,Z4095,Z761,Z761⟩,Z1547,(R Z2589 u122 122),Z3536⟩⟩,⟨⟨⟨Z151,Z3757,Z151,Z151⟩,(R u92 Z1023 92),Z1831,Z2839⟩,⟨⟨(R u1 Z408 1),Z3912,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1193,(R u101 Z1995 101),(R u121 Z3138 121)⟩,⟨⟨(R Z642 u5 5),(R Z4013 u62 62),(R Z642 u5 5),(R Z642 u5 5)⟩,(R u92 Z1432 92),(R u42 Z2347 42),Z3415⟩,⟨⟨Z789,(R Z4141 u51 51),Z789,Z789⟩,(R u91 Z1585 91),Z2646,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u112 Z822 112),Z4161,(R u112 Z822 112),(R u112 Z822 112)⟩,(R Z1628 u28 28),Z2683⟩,⟨⟨Z186,Z3827,Z186,Z186⟩,(R u21 Z1077 21),(R u37 Z1874 37),Z2892⟩,⟨⟨(R u42 Z477 42),Z3937,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1226,Z2049,(R Z3236 u59 59)⟩,⟨⟨Z684,(R Z4043 u51 51),Z684,Z684⟩,(R u85 Z1490 85),(R u112 Z2418 112),Z3469⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R u1 Z44 1),(R u1 Z44 1)⟩,Z920,Z1712,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z308,Z3864,Z308,Z308⟩,(R u85 Z1111 85),Z1905,(R u121 Z2938 121)⟩,⟨⟨(R u43 Z525 43),Z3958,(R u43 Z525 43),(R u43 Z525 43)⟩,Z1294,(R u43 Z2188 43),Z3317⟩,⟨⟨Z723,(R Z4077 u62 62),Z723,Z723⟩,Z1532,Z2541,Z3506⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z979 91),(R u43 Z1774 43),Z2797⟩,⟨⟨Z370,Z3895,Z370,Z370⟩,(R u85 Z1167 85),(R u37 Z1961 37),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3980,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u91 Z1393 91),(R u37 Z2291 37),Z3372⟩,⟨⟨Z771,(R Z4099 u62 62),Z771,Z771⟩,Z1557,Z2621,Z3557⟩⟩,⟨⟨⟨Z157,Z3773,Z157,Z157⟩,(R u21 Z1044 21),(R Z1843 u44 44),Z2849⟩,⟨⟨(R u65 Z437 65),(R Z3916 u62 62),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1197,(R u101 Z1999 101),Z3194⟩,⟨⟨Z647,Z4020,Z647,Z647⟩,(R u92 Z1437 92),Z2365,Z3427⟩,⟨⟨(R Z800 u48 48),Z4145,(R Z800 u48 48),(R Z800 u48 48)⟩,(R u91 Z1591 91),Z2660,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z4165 u62 62),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u92 Z1637 92),Z2687⟩,⟨⟨Z258,Z3831,Z258,Z258⟩,(R u21 Z1082 21),(R u37 Z1879 37),(R Z2907 u128 128)⟩,⟨⟨Z486,Z3941,Z486,Z486⟩,Z1230,(R u112 Z2055 112),Z3257⟩,⟨⟨Z691,Z4047,Z691,Z691⟩,Z1501,(R u112 Z2462 112),Z3475⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,(R u65 Z65 65),(R u65 Z65 65)⟩,Z927,(R u42 Z1727 42),Z2753⟩,⟨⟨Z331,Z3870,Z331,Z331⟩,(R u21 Z1130 21),(R u37 Z1910 37),(R u121 Z2942 121)⟩,⟨⟨(R u91 Z541 91),Z3964,(R u91 Z541 91),(R u91 Z541 91)⟩,(R (R Z1311 u28 28) u58 58),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3322⟩,⟨⟨Z734,Z4087,Z734,Z734⟩,Z1539,Z2557,Z3514⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3743,(R u65 Z126 65),(R u65 Z126 65)⟩,Z989,Z1810,Z2804⟩,⟨⟨Z378,Z3900,Z378,Z378⟩,(R u85 Z1171 85),(R u37 Z1972 37),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u92 Z605 92),Z3989,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u92 (R u91 Z1424 91) 92),(R u101 Z2307 101),Z3385⟩,⟨⟨Z775,Z4106,Z775,Z775⟩,Z1569,Z2630,Z3563⟩⟩,⟨⟨⟨Z161,Z3780,Z161,Z161⟩,(R u21 Z1052 21),Z1849,Z2856⟩,⟨⟨(R u65 Z450 65),Z3920,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1202,Z2017,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z654,(R Z4027 u51 51),Z654,Z654⟩,(R u21 Z1455 21),Z2375,Z3434⟩,⟨⟨Z805,(R Z4149 u51 51),Z805,Z805⟩,(R u91 Z1598 91),Z2664,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3656,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z896,Z1659,Z2695⟩,⟨⟨(R Z272 u5 5),Z3837,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1103 85),(R u37 (R Z1888 u5 5) 37),(R Z2911 u128 128)⟩,⟨⟨Z502,Z3947,Z502,Z502⟩,(R Z1256 u27 27),(R u121 Z2109 121),(R Z3261 u128 128)⟩,⟨⟨Z695,Z4066,Z695,Z695⟩,Z1512,(R u112 Z2483 112),Z3493⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z934 u81 81),Z1750,(R Z2778 u62 62)⟩,⟨⟨Z335,Z3880,Z335,Z335⟩,(R u21 Z1140 21),(R u101 Z1934 101),(R u121 Z3027 121)⟩,⟨⟨(R u91 Z555 91),Z3969,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u92 Z1326 92),(R u112 Z2268 112),Z3327⟩,⟨⟨Z747,Z4091,Z747,Z747⟩,Z1543,(R Z2565 u58 58),Z3521⟩⟩,⟨⟨⟨Z139,Z3749,Z139,Z139⟩,(R Z1011 u28 28),Z1818,(R Z2829 u51 51)⟩,⟨⟨Z403,Z3905,Z403,Z403⟩,Z1188,(R u101 Z1985 101),(R u57 Z3124 57)⟩,⟨⟨Z618,(R Z4003 u51 51),Z618,Z618⟩,(R u92 (R u91 Z1428 91) 92),(R u101 Z2322 101),Z3401⟩,⟨⟨Z780,Z4110,Z780,Z780⟩,(R u91 Z1580 91),Z2642,Z3569⟩⟩,⟨⟨⟨Z165,Z3816,Z165,Z165⟩,(R u85 Z1060 85),Z1863,Z2880⟩,⟨⟨Z465,Z3926,Z465,Z465⟩,Z1216,(R Z2033 u48 48),Z3219⟩,⟨⟨(R Z666 u69 69),Z4031,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u21 Z1462 21),(R u43 Z2399 43),Z3443⟩,⟨⟨Z811,(R Z4153 u51 51),Z811,Z811⟩,Z1608,Z2674,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u112 Z818 112),(R Z4158 u62 62),(R u112 Z818 112),(R u112 Z818 112)⟩,Z1622,Z2679⟩,⟨⟨Z182,Z3824,Z182,Z182⟩,(R u85 Z1073 85),Z1869,Z2886⟩,⟨⟨Z473,Z3934,Z473,Z473⟩,Z1222,(R u112 Z2045 112),(R Z3232 u59 59)⟩,⟨⟨Z678,Z4037,Z678,Z678⟩,(R u85 Z1481 85),(R u112 Z2412 112),Z3454⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R u1 Z39 1),(R u1 Z39 1)⟩,Z903,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z296 u69 69),Z3861,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1108 85),(R u101 Z1896 101),(R u121 Z2935 121)⟩,⟨⟨(R u43 Z516 43),Z3955,(R u43 Z516 43),(R u43 Z516 43)⟩,(R u121 Z1280 121),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3273⟩,⟨⟨Z720,Z4074,Z720,Z720⟩,Z1527,Z2488,Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R u1 Z91 1),(R u1 Z91 1)⟩,Z969,(R Z1763 u106 106),Z2794⟩,⟨⟨Z353,Z3885,Z353,Z353⟩,(R u85 Z1157 85),Z1958,Z3052⟩,⟨⟨Z576,Z3977,Z576,Z576⟩,(R u92 (R u91 Z1372 91) 92),(R u37 Z2284 37),Z3351⟩,⟨⟨Z763,Z4096,Z763,Z763⟩,Z1548,(R Z2591 u122 122),Z3540⟩⟩,⟨⟨⟨Z152,Z3763,Z152,Z152⟩,(R u92 Z1024 92),(R Z1839 u44 44),Z2840⟩,⟨⟨(R u1 Z420 1),Z3913,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1194,(R u101 Z1996 101),(R u121 Z3143 121)⟩,⟨⟨(R Z643 u5 5),Z4015,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u92 Z1433 92),(R (R Z2353 u48 48) u62 62),Z3420⟩,⟨⟨Z791,Z4142,Z791,Z791⟩,(R u91 Z1586 91),Z2647,Z3601⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3644,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z824,Z4162,Z824,Z824⟩,(R Z1629 u28 28),Z2684⟩,⟨⟨Z187,Z3828,Z187,Z187⟩,(R u21 Z1078 21),(R u37 Z1875 37),Z2897⟩,⟨⟨(R u42 Z478 42),(R Z3938 u62 62),(R u42 Z478 42),(R u42 Z478 42)⟩,Z1227,(R u112 Z2051 112),(R Z3237 u59 59)⟩,⟨⟨Z687,Z4044,Z687,Z687⟩,(R u85 Z1493 85),Z2424,Z3470⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,(R u1 Z45 1),(R u1 Z45 1)⟩,Z922,(R u42 Z1723 42),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z317,Z3865,Z317,Z317⟩,(R u85 Z1112 85),(R u37 Z1906 37),(R u121 Z2939 121)⟩,⟨⟨(R u43 Z530 43),(R Z3959 u62 62),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1296,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3318⟩,⟨⟨Z724,Z4078,Z724,Z724⟩,Z1533,Z2547,Z3508⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u91 Z980 91),(R Z1788 u51 51),Z2799⟩,⟨⟨Z375,Z3896,Z375,Z375⟩,(R u85 Z1168 85),(R u37 Z1969 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3981,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u92 (R u91 Z1421 91) 92),(R u37 Z2296 37),Z3375⟩,⟨⟨Z772,(R Z4100 u62 62),Z772,Z772⟩,Z1561,Z2625,Z3559⟩⟩,⟨⟨⟨Z158,Z3774,Z158,Z158⟩,(R u21 Z1046 21),(R Z1844 u44 44),Z2850⟩,⟨⟨(R u65 Z441 65),Z3917,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1199,(R u101 Z2000 101),Z3204⟩,⟨⟨Z648,Z4021,Z648,Z648⟩,(R u92 Z1446 92),(R u112 Z2369 112),Z3428⟩,⟨⟨(R Z801 u48 48),(R Z4146 u62 62),(R Z801 u48 48),(R Z801 u48 48)⟩,(R u91 Z1592 91),Z2661,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4166,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u92 Z1643 92),Z2689⟩,⟨⟨Z261,Z3832,Z261,Z261⟩,(R u21 Z1083 21),(R u37 Z1880 37),Z2908⟩,⟨⟨Z491,Z3943,Z491,Z491⟩,Z1235,Z2056,(R Z3258 u128 128)⟩,⟨⟨Z692,(R Z4048 u62 62),Z692,Z692⟩,Z1503,(R u112 Z2472 112),Z3488⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,(R u65 Z66 65),(R u65 Z66 65)⟩,Z929,(R u42 Z1729 42),Z2765⟩,⟨⟨Z332,Z3871,Z332,Z332⟩,(R u21 Z1131 21),(R u37 Z1911 37),(R u121 Z2943 121)⟩,⟨⟨(R u91 Z544 91),Z3966,(R u91 Z544 91),(R u91 Z544 91)⟩,(R (R Z1312 u28 28) u58 58),(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3323⟩,⟨⟨Z736,Z4088,Z736,Z736⟩,Z1540,Z2560,Z3515⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3745,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1001,(R Z1813 u107 107),Z2806⟩,⟨⟨Z379,Z3901,Z379,Z379⟩,Z1180,(R u37 Z1973 37),Z3105⟩,⟨⟨(R u92 Z607 92),Z3990,(R u92 Z607 92),(R u92 Z607 92)⟩,(R u92 (R u91 Z1425 91) 92),(R u101 Z2313 101),Z3388⟩,⟨⟨Z776,(R Z4107 u51 51),Z776,Z776⟩,Z1573,Z2637,Z3564⟩⟩,⟨⟨⟨Z162,Z3810,Z162,Z162⟩,(R u21 Z1053 21),Z1852,Z2858⟩,⟨⟨Z455,Z3922,Z455,Z455⟩,Z1206,Z2023,(R Z3209 u122 122)⟩,⟨⟨Z656,Z4028,Z656,Z656⟩,(R u21 Z1456 21),Z2382,Z3436⟩,⟨⟨(R u112 Z807 112),(R Z4150 u51 51),(R u112 Z807 112),(R u112 Z807 112)⟩,Z1599,Z2665,Z3614⟩⟩⟩,⟨⟨⟨⟨Z35,Z3658,Z35,Z35⟩,Z897,(R u37 (R u1 Z1666 1) 37),Z2698⟩,⟨⟨Z284,Z3854,Z284,Z284⟩,(R u85 Z1104 85),(R u101 Z1889 101),(R u57 Z2923 57)⟩,⟨⟨(R Z507 u106 106),Z3948,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u121 (R u91 Z1265 91) 121),(R (R Z2112 u106 106) u107 107),(R Z3262 u128 128)⟩,⟨⟨Z697,Z4067,Z697,Z697⟩,Z1514,(R (R u112 Z2484 112) u128 128),Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,(R u65 Z70 65),(R u65 Z70 65)⟩,Z936,Z1751,Z2790⟩,⟨⟨Z343,Z3881,Z343,Z343⟩,(R u21 Z1141 21),(R u101 Z1936 101),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z565,Z3973,Z565,Z565⟩,(R u92 Z1328 92),Z2269,Z3328⟩,⟨⟨Z748,Z4092,Z748,Z748⟩,Z1544,(R Z2567 u58 58),Z3522⟩⟩,⟨⟨⟨Z141,Z3752,Z141,Z141⟩,(R Z1013 u28 28),Z1819,(R Z2832 u51 51)⟩,⟨⟨Z404,Z3906,Z404,Z404⟩,Z1189,(R u101 Z1986 101),(R Z3129 u62 62)⟩,⟨⟨Z619,Z4006,Z619,Z619⟩,(R u92 (R u91 Z1429 91) 92),Z2325,Z3408⟩,⟨⟨Z783,Z4111,Z783,Z783⟩,Z1582,Z2643,Z3570⟩⟩,⟨⟨⟨Z172,Z3817,Z172,Z172⟩,(R u85 Z1062 85),Z1864,Z2881⟩,⟨⟨(R u42 Z466 42),Z3927,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1217,(R Z2035 u48 48),Z3221⟩,⟨⟨(R Z669 u69 69),(R Z4032 u62 62),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1464 21),(R u43 Z2400 43),Z3445⟩,⟨⟨(R u112 Z812 112),Z4154,(R u112 Z812 112),(R u112 Z812 112)⟩,Z1609,Z2675,Z3619⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
