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
private def s801694 : Store4 := (node (node (node (node (node (lf 57349) (lf 11806492703664705503264) (lf 3260715) (lf 57349)) (node (lf 10256524826167014998022) (lf 6241689621) (lf 3178861) (lf 10256524826167014998022)) (node (lf 55528357437477) (lf 62129453998121) (lf 109961766567966) (lf 55528357437477)) (node (lf 12349513876) (lf 14093889002893577273406) (lf 12349513876) (lf 12349513876))) (node (node (lf 22541666164743) (lf 4899528711) (lf 3350935) (lf 22541666164743)) (node (lf 7969822186296669536392) (lf 14832853203) (lf 3408249) (lf 7969822186296669536392)) (node (lf 385069) (lf 1639371844329504812) (lf 105565196386356) (lf 385069)) (node (lf 16711622809) (lf 3260675) (lf 16711622809) (lf 16711622809))) (node (node (lf 25840603766799) (lf 745551) (lf 3195211) (lf 25840603766799)) (node (lf 51131384569877) (lf 1144036915530023070) (lf 85771570872336) (lf 51131384569877)) (node (lf 3154436111) (lf 111225898279995991999184944) (lf 3154436111) (lf 3154436111)) (node (lf 35738221977645) (lf 3522833) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 1946361877) (lf 7449731143) (lf 3178845) (lf 1946361877)) (node (lf 35736342732817) (lf 15571132612) (lf 125354526933016) (lf 35736342732817)) (node (lf 132504104607913) (lf 16711876792) (lf 132504104607913) (lf 132504104607913)) (node (lf 11732696719620923932718) (lf 3326241) (lf 11732696719620923932718) (lf 11732696719620923932718)))) (node (node (node (lf 1409359877) (lf 869298094524989600) (lf 3244337) (lf 1409359877)) (node (lf 18143619768341) (lf 6375923735) (lf 3342701) (lf 18143619768341)) (node (lf 55528894341157) (lf 15638241481) (lf 1376296) (lf 55528894341157)) (node (lf 12752191638) (lf 140204511707326) (lf 12752191638) (lf 12752191638))) (node (node (lf 40134926016521) (lf 40136939708425) (lf 3178821) (lf 40134926016521)) (node (lf 32437673631771) (lf 1567303803656044572) (lf 3506553) (lf 32437673631771)) (node (lf 3288703013) (lf 131957302001868) (lf 139650057355316) (lf 3288703013)) (node (lf 9150449853405299277976) (lf 3416479) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 26939175854089) (lf 1679437) (lf 3342667) (lf 26939175854089)) (node (lf 1302559) (lf 122060287901856) (lf 105562780467216) (lf 1302559)) (node (lf 35737416622121) (lf 1007715) (lf 35737416622121) (lf 35737416622121)) (node (lf 11658617006051033448476) (lf 3277079) (lf 11658617006051033448476) (lf 11658617006051033448476))) (node (node (lf 1946329093) (lf 100949364644900102929432590) (lf 3293533) (lf 1946329093)) (node (lf 10625612834976674545680) (lf 1949928) (lf 1277980) (lf 10625612834976674545680)) (node (lf 1378133375302656018) (lf 8255135803) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 139650863194270) (lf 3326245) (lf 139650863194270) (lf 139650863194270)))) (node (node (node (lf 4630683653) (lf 4899512325) (lf 3522869) (lf 4630683653)) (node (lf 1261021641035644936) (lf 16711885001) (lf 3309935) (lf 1261021641035644936)) (node (lf 1384489) (lf 16712016073) (lf 1867876) (lf 1384489)) (node (lf 12416622761) (lf 70927023808577) (lf 12416622761) (lf 12416622761))) (node (node (lf 79791760605864921497911300) (lf 12101532530700077023240) (lf 3342661) (lf 79791760605864921497911300)) (node (lf 1286173) (lf 1826911) (lf 3219847) (lf 1286173)) (node (lf 3020201997) (lf 1648379043718479918) (lf 139650862661696) (lf 3020201997)) (node (lf 4228341787) (lf 3211529) (lf 4228341787) (lf 4228341787))) (node (node (lf 82209907429036952849072140) (lf 6241755205) (lf 3342673) (lf 82209907429036952849072140)) (node (lf 86441664369572614550798350) (lf 55531981545509) (lf 139647641436176) (lf 86441664369572614550798350)) (node (lf 35737416605737) (lf 2048210) (lf 35737416605737) (lf 35737416605737)) (node (lf 1564735) (lf 3522841) (lf 1564735) (lf 1564735))) (node (node (lf 99516339658901) (lf 1712209) (lf 3342687) (lf 99516339658901)) (node (lf 10805829777) (lf 1908841) (lf 109961632350236) (lf 10805829777)) (node (lf 33538661720085) (lf 16779018428) (lf 33538661720085) (lf 33538661720085)) (node (lf 35738356162593) (lf 3260711) (lf 35738356162593) (lf 35738356162593)))) (node (node (node (lf 2617434119) (lf 13691846853) (lf 3244349) (lf 2617434119)) (node (lf 119307280507029) (lf 6376104027) (lf 3359091) (lf 119307280507029)) (node (lf 10920940892388331929608) (lf 132506789388489) (lf 105564391079976) (lf 10920940892388331929608)) (node (lf 12953526425) (lf 3187075) (lf 12953526425) (lf 12953526425))) (node (node (lf 24740957921293) (lf 8560262142083443769480) (lf 3293511) (lf 24740957921293)) (node (lf 33537319477269) (lf 6375989279) (lf 3359103) (lf 33537319477269)) (node (lf 4228259887) (lf 139654084813006) (lf 131956697071716) (lf 4228259887)) (node (lf 1548349) (lf 3293453) (lf 1548349) (lf 1548349))) (node (node (lf 1220629) (lf 15906480269) (lf 3490133) (lf 1220629)) (node (lf 35736342749209) (lf 13134568226422340206628) (lf 92369177608216) (lf 35736342749209)) (node (lf 62126769446953) (lf 25233981561) (lf 62126769446953) (lf 62126769446953)) (node (lf 69823350956079) (lf 3522847) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 2080579607) (lf 14027399313) (lf 3309923) (lf 2080579607)) (node (lf 12953329821) (lf 66527500738601) (lf 1294366) (lf 12953329821)) (node (lf 1387141674136010772) (lf 69827243663455) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 70922862469153) (lf 3522857) (lf 70922862469153) (lf 70922862469153))))) (node (node (node (node (lf 155653) (lf 11806492703664571285536) (lf 3309867) (lf 155653)) (node (lf 10671562903) (lf 22817767492) (lf 3195245) (lf 10671562903)) (node (lf 29139809902597) (lf 66527500509225) (lf 125354929586206) (lf 29139809902597)) (node (lf 12617949332) (lf 14093889002892771967038) (lf 12617949332) (lf 12617949332))) (node (node (lf 40134925950983) (lf 1468216364308684806) (lf 3440961) (lf 40134925950983)) (node (lf 7969822190145161576584) (lf 1810525) (lf 3424633) (lf 7969822190145161576584)) (node (lf 483373) (lf 1639370194458083372) (lf 109963242962996) (lf 483373)) (node (lf 106115288703129) (lf 3293443) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 9961593105863934074886) (lf 181425459019852) (lf 3244363) (lf 9961593105863934074886)) (node (lf 85835946946058649289785356) (lf 122060556402896) (lf 86871082516496) (lf 85835946946058649289785356)) (node (lf 7449468967) (lf 111225344864161882050265136) (lf 7449468967) (lf 7449468967)) (node (lf 35738221977629) (lf 3490067) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 29138736029701) (lf 5302181903) (lf 3195229) (lf 29138736029701)) (node (lf 10625473221738958618640) (lf 15839568068) (lf 131951596797976) (lf 10625473221738958618640)) (node (lf 132504104607889) (lf 2056315) (lf 132504104607889) (lf 132504104607889)) (node (lf 12953575583) (lf 3178789) (lf 12953575583) (lf 12953575583)))) (node (node (node (lf 4630585349) (lf 1613893) (lf 3309875) (lf 4630585349)) (node (lf 13745439023113) (lf 22952001606) (lf 3211631) (lf 13745439023113)) (node (lf 10773348927599370608644) (lf 15638241449) (lf 1474612) (lf 10773348927599370608644)) (node (lf 1507478) (lf 140204511576254) (lf 1507478) (lf 1507478))) (node (node (lf 40134926082057) (lf 44535120453641) (lf 3227973) (lf 40134926082057)) (node (lf 10404368998033204142098) (lf 1810651) (lf 3539321) (lf 10404368998033204142098)) (node (lf 4094042157) (lf 1957999) (lf 109964048269376) (lf 4094042157)) (node (lf 4228358203) (lf 3547567) (lf 4228358203) (lf 4228358203))) (node (node (lf 26940249612297) (lf 5436448837) (lf 3359055) (lf 26940249612297)) (node (lf 18144022421519) (lf 120960776274080) (lf 109960827043856) (lf 18144022421519)) (node (lf 26941189333009) (lf 1007667) (lf 26941189333009) (lf 26941189333009)) (node (lf 12953559221) (lf 3375385) (lf 12953559221) (lf 12953559221))) (node (node (lf 3557007381) (lf 16040730831) (lf 3342685) (lf 3557007381)) (node (lf 10805829789) (lf 15973810374) (lf 92369446043676) (lf 10805829789)) (node (lf 1482805) (lf 1702429936633724986) (lf 1482805) (lf 1482805)) (node (lf 1581121) (lf 3162407) (lf 1581121) (lf 1581121)))) (node (node (node (lf 4630814725) (lf 6778626117) (lf 3391803) (lf 4630814725)) (node (lf 1261025489527685128) (lf 14564270233) (lf 3342703) (lf 1261025489527685128)) (node (lf 26940786647049) (lf 16712016041) (lf 1966192) (lf 26940786647049)) (node (lf 12416622745) (lf 70926621089857) (lf 12416622745) (lf 12416622745))) (node (node (lf 110511187435657) (lf 12101532530700077006856) (lf 3162439) (lf 110511187435657)) (node (lf 33537051025429) (lf 8523604059) (lf 3309947) (lf 33537051025429)) (node (lf 7315234853) (lf 1648386740299874350) (lf 125357748158536) (lf 7315234853)) (node (lf 8254906427) (lf 3326217) (lf 8254906427) (lf 8254906427))) (node (node (lf 1543675923) (lf 7315497029) (lf 3375445) (lf 1543675923)) (node (lf 1318945) (lf 57731139018789) (lf 85772107743256) (lf 1318945)) (node (lf 26941055115281) (lf 2039929) (lf 26941055115281) (lf 26941055115281)) (node (lf 35738356244511) (lf 3244315) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 10470228117) (lf 62127843434569) (lf 3514795) (lf 10470228117)) (node (lf 12953329823) (lf 66528037642341) (lf 125354795368476) (lf 12953329823)) (node (lf 1387141674136125476) (lf 137454792966332) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 35738221944865) (lf 3309863) (lf 35738221944865) (lf 35738221944865)))) (node (node (node (lf 4764917767) (lf 15302492357) (lf 3277117) (lf 4764917767)) (node (lf 6789122479188201341064) (lf 8255152219) (lf 3391859) (lf 6789122479188201341064)) (node (lf 10920940892388331913224) (lf 132506789159081) (lf 109962437656616) (lf 10920940892388331913224)) (node (lf 16711688377) (lf 3195139) (lf 16711688377) (lf 16711688377))) (node (node (lf 9887797121270329483268) (lf 8560262142083443753096) (lf 3342663) (lf 9887797121270329483268)) (node (lf 51129505521685) (lf 8523603999) (lf 3383707) (lf 51129505521685)) (node (lf 3288719375) (lf 1974385) (lf 139653278580836) (lf 3288719375)) (node (lf 35738222026805) (lf 3211535) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 1677893651) (lf 5436465223) (lf 3539285) (lf 1677893651)) (node (lf 35736342749201) (lf 13134550210374361710628) (lf 98966247473176) (lf 35736342749201)) (node (lf 62125695639569) (lf 25233924200) (lf 62125695639569) (lf 62125695639569)) (node (lf 69823350956063) (lf 3211553) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 1677910023) (lf 16174948497) (lf 3342691) (lf 1677910023)) (node (lf 10805780625) (lf 57731139051561) (lf 92369580261406) (lf 10805780625)) (node (lf 103916265447573) (lf 69826438225983) (lf 103916265447573) (lf 103916265447573)) (node (lf 11806208975238779502624) (lf 3162411) (lf 11806208975238779502624) (lf 11806208975238779502624))))) (node (node (node (node (lf 155655) (lf 869299194305052832) (lf 3326251) (lf 155655)) (node (lf 10604445847) (lf 22817767444) (lf 3244397) (lf 10604445847)) (node (lf 55528894308389) (lf 16175145189) (lf 131951999451166) (lf 55528894308389)) (node (lf 12752191638) (lf 140204578693311) (lf 12752191638) (lf 12752191638))) (node (node (lf 22541666164741) (lf 1646665) (lf 3522881) (lf 22541666164741)) (node (lf 7969822190145161560200) (lf 6241869853) (lf 3449251) (lf 7969822190145161560200)) (node (lf 483375) (lf 16175177957) (lf 125356405981236) (lf 483375)) (node (lf 101716973658265) (lf 3326211) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 9961593105864873598982) (lf 1794253) (lf 3260747) (lf 9961593105864873598982)) (node (lf 85837127663781805736280076) (lf 122060556402848) (lf 1179664) (lf 85837127663781805736280076)) (node (lf 91277957943850287122137102) (lf 111225898279995991730552880) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 35738221912093) (lf 3178773) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 1677893637) (lf 7449862223) (lf 3244381) (lf 1677893637)) (node (lf 10625612834976808796184) (lf 129757943210180) (lf 139648178307096) (lf 10625612834976808796184)) (node (lf 3959857203) (lf 8523833435) (lf 3959857203) (lf 3959857203)) (node (lf 17114341567) (lf 3227941) (lf 17114341567) (lf 17114341567)))) (node (node (node (lf 4630618117) (lf 5167980613) (lf 3391797) (lf 4630618117)) (node (lf 18143619751945) (lf 22952001558) (lf 3244399) (lf 18143619751945)) (node (lf 161630893957126) (lf 16175145161) (lf 1572928) (lf 161630893957126)) (node (lf 1556630) (lf 140203706269886) (lf 1556630) (lf 1556630))) (node (node (lf 79790579942186610048679940) (lf 44535120437257) (lf 3260741) (lf 79790579942186610048679940)) (node (lf 10404369013426366930962) (lf 1810637) (lf 3162491) (lf 10404369013426366930962)) (node (lf 7315267629) (lf 69826572574799) (lf 125357211287616) (lf 7315267629)) (node (lf 4094124059) (lf 3383707) (lf 4094124059) (lf 4094124059))) (node (node (lf 82209907356971112272592904) (lf 6241787981) (lf 3211601) (lf 82209907356971112272592904)) (node (lf 52231030448159) (lf 23757357155) (lf 125353990062096) (lf 52231030448159)) (node (lf 62125695688745) (lf 811059) (lf 62125695688745) (lf 62125695688745)) (node (lf 12953559197) (lf 3408153) (lf 12953559197) (lf 12953559197))) (node (node (lf 3556941829) (lf 14966972615) (lf 3211615) (lf 3556941829)) (node (lf 106113677910169) (lf 1900742) (lf 98966515908636) (lf 106113677910169)) (node (lf 33538661834773) (lf 2089211) (lf 33538661834773) (lf 33538661834773)) (node (lf 35738356260913) (lf 3211559) (lf 35738356260913) (lf 35738356260913)))) (node (node (node (lf 1543577607) (lf 6778560517) (lf 3178813) (lf 1543577607)) (node (lf 1261025489527668744) (lf 16711884953) (lf 3457393) (lf 1261025489527668744)) (node (lf 10920940892388331929636) (lf 15638012073) (lf 2031736) (lf 10920940892388331929636)) (node (lf 16711622837) (lf 1729453183866896448) (lf 16711622837) (lf 16711622837))) (node (node (lf 110512261177481) (lf 8560262142083443769540) (lf 3211591) (lf 110512261177481)) (node (lf 51129237069845) (lf 6376087583) (lf 3342715) (lf 51129237069845)) (node (lf 7315365933) (lf 17114734831) (lf 131954818023496) (lf 7315365933)) (node (lf 8254873627) (lf 3178765) (lf 8254873627) (lf 8254873627))) (node (node (lf 3422740499) (lf 7315628109) (lf 3391829) (lf 3422740499)) (node (lf 18144022470681) (lf 59930162274341) (lf 86871619387416) (lf 18144022470681)) (node (lf 62125695672361) (lf 206716776947816) (lf 62125695672361) (lf 62125695672361)) (node (lf 69823350956091) (lf 3326235) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 1237015) (lf 12396716465226540220432) (lf 3162467) (lf 1237015)) (node (lf 106113677893785) (lf 62129454227497) (lf 131951865233436) (lf 106113677893785)) (node (lf 1387141674136125460) (lf 15839494332) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 70922862567473) (lf 3326247) (lf 70922862567473) (lf 70922862567473)))) (node (node (node (lf 4765048839) (lf 1630279) (lf 3326269) (lf 4765048839)) (node (lf 7969714099905612644488) (lf 6241869851) (lf 3252619) (lf 7969714099905612644488)) (node (lf 127555698294953) (lf 1941613) (lf 125355600674856) (lf 127555698294953)) (node (lf 12416524441) (lf 3227907) (lf 12416524441) (lf 12416524441))) (node (node (lf 9887797121271134789636) (lf 647245) (lf 3490121) (lf 9887797121271134789636)) (node (lf 51131384602653) (lf 12913288357382577569822) (lf 3342721) (lf 51131384602653)) (node (lf 7449485359) (lf 70926084186161) (lf 139654083887216) (lf 7449485359)) (node (lf 35738222026781) (lf 3244303) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 1946329107) (lf 6376005711) (lf 3359063) (lf 1946329107)) (node (lf 18143888220177) (lf 13134568226422339960868) (lf 105563317338136) (lf 18143888220177)) (node (lf 62126769446929) (lf 16712007896) (lf 62126769446929) (lf 62126769446929)) (node (lf 69823216705567) (lf 3244321) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 2080563219) (lf 8855378520966094717072) (lf 3391845) (lf 2080563219)) (node (lf 12953329817) (lf 66528037642313) (lf 98966650126366) (lf 12953329817)) (node (lf 12617973941) (lf 14093889002893577404510) (lf 12617973941) (lf 12617973941)) (node (lf 11806492703664705601584) (lf 3195179) (lf 11806492703664705601584) (lf 11806492703664705601584))))) (node (node (node (node (lf 141838207991812) (lf 869299194036617376) (lf 3522863) (lf 141838207991812)) (node (lf 1253401) (lf 22817570836) (lf 3309933) (lf 1253401)) (node (lf 55528088969221) (lf 16712016101) (lf 139648580960286) (lf 55528088969221)) (node (lf 1556664) (lf 140204511707358) (lf 1556664) (lf 1556664))) (node (node (lf 22541666230281) (lf 44535120453701) (lf 3547567) (lf 22541666230281)) (node (lf 17044376608787) (lf 6241755165) (lf 3473785) (lf 17044376608787)) (node (lf 163831125229612) (lf 15906676941) (lf 131953475846196) (lf 163831125229612)) (node (lf 106115288604825) (lf 3350935) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 1187857) (lf 14631420108) (lf 3293515) (lf 1187857)) (node (lf 8117414157133615890572) (lf 122060556337312) (lf 98965710602256) (lf 8117414157133615890572)) (node (lf 1450033) (lf 111225898279994892218925104) (lf 1450033) (lf 1450033)) (node (lf 11658630518499585654812) (lf 3326229) (lf 11658630518499585654812) (lf 11658630518499585654812))) (node (node (lf 3556974613) (lf 6375989263) (lf 3277149) (lf 3556974613)) (node (lf 10625612834976808796176) (lf 16040927431) (lf 86871887822876) (lf 10625612834976808796176)) (node (lf 3557187603) (lf 8523833403) (lf 3557187603) (lf 3557187603)) (node (lf 17114325151) (lf 3309861) (lf 17114325151) (lf 17114325151)))) (node (node (node (lf 2483200005) (lf 6778593349) (lf 3506485) (lf 2483200005)) (node (lf 1261025489527685140) (lf 22951804950) (lf 3285391) (lf 1261025489527685140)) (node (lf 161631296610310) (lf 16175145129) (lf 1638472) (lf 161631296610310)) (node (lf 12953526453) (lf 70927023808625) (lf 12953526453) (lf 12953526453))) (node (node (lf 79791760533807327459983364) (lf 12101532526851584983048) (lf 3293509) (lf 79791760533807327459983364)) (node (lf 10404369013426501148690) (lf 1810589) (lf 3187075) (lf 10404369013426501148690)) (node (lf 4094009381) (lf 69826572574767) (lf 131954281152576) (lf 4094009381)) (node (lf 8254890043) (lf 3178761) (lf 8254890043) (lf 8254890043))) (node (node (lf 82209907429028706310520840) (lf 7315529805) (lf 3293521) (lf 82209907429028706310520840)) (node (lf 34636696870935) (lf 1876069) (lf 131951059927056) (lf 34636696870935)) (node (lf 35737416622097) (lf 203417839222834) (lf 35737416622097) (lf 35737416622097)) (node (lf 12685058205) (lf 3473689) (lf 12685058205) (lf 12685058205))) (node (node (lf 83417800140907063963435012) (lf 16040714439) (lf 3318163) (lf 83417800140907063963435012)) (node (lf 10805829785) (lf 1949894) (lf 105563585773596) (lf 10805829785)) (node (lf 29140480991253) (lf 16779149532) (lf 29140480991253) (lf 29140480991253)) (node (lf 35738356260897) (lf 3227943) (lf 35738356260897) (lf 35738356260897)))) (node (node (node (lf 4764803079) (lf 11953940561512800755716) (lf 3195197) (lf 4764803079)) (node (lf 88520954929301) (lf 136354006106264) (lf 3482023) (lf 88520954929301)) (node (lf 10920940888539839889416) (lf 136905372803301) (lf 2080894) (lf 10920940888539839889416)) (node (lf 12953526441) (lf 3162371) (lf 12953526441) (lf 12953526441))) (node (node (lf 110512261243017) (lf 8560226109437932765320) (lf 3227975) (lf 110512261243017)) (node (lf 51131384569883) (lf 8523604047) (lf 3416479) (lf 51131384569883)) (node (lf 3288719399) (lf 140203907735759) (lf 139651399532616) (lf 3288719399)) (node (lf 94905178124558541550665754) (lf 3244301) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 10109040946669330530323) (lf 14832738501) (lf 3473749) (lf 10109040946669330530323)) (node (lf 35736342749213) (lf 13134568226422340206660) (lf 1245208) (lf 35736342749213)) (node (lf 35737416572945) (lf 206716776947816) (lf 35737416572945) (lf 35737416572945)) (node (lf 35738356146207) (lf 3522845) (lf 35738356146207) (lf 35738356146207))) (node (node (lf 1677910035) (lf 16174948553) (lf 3228003) (lf 1677910035)) (node (lf 10805813401) (lf 66527500738633) (lf 139648446742556) (lf 10805813401)) (node (lf 1387137825643986964) (lf 2089087) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 70922862567457) (lf 3457321) (lf 70922862567457) (lf 70922862567457)))) (node (node (node (lf 1122313) (lf 5302198343) (lf 3244351) (lf 1122313)) (node (lf 7969822190145161576596) (lf 8255135771) (lf 3375481) (lf 7969822190145161576596)) (node (lf 127555698237576) (lf 62129722662957) (lf 131952670539816) (lf 127555698237576)) (node (lf 16711622825) (lf 3252619) (lf 16711622825) (lf 16711622825))) (node (node (lf 13691388045) (lf 745549) (lf 3162443) (lf 13691388045)) (node (lf 51129237020685) (lf 17114587295) (lf 83572547584016) (lf 51129237020685)) (node (lf 4228243495) (lf 111225898279995991999184976) (lf 4228243495) (lf 4228243495)) (node (lf 33539064504349) (lf 3293455) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 3556941843) (lf 6375989319) (lf 3539287) (lf 3556941843)) (node (lf 35736342732825) (lf 15839592677) (lf 109961363914776) (lf 35736342732825)) (node (lf 91882494649641645491191824) (lf 16712007864) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 69823216607263) (lf 3293473) (lf 69823216607263) (lf 69823216607263))) (node (node (lf 2080563207) (lf 1786067) (lf 3457381) (lf 2080563207)) (node (lf 29140078370853) (lf 66528037642281) (lf 105563719991326) (lf 29140078370853)) (node (lf 103366442524820) (lf 14093889002893577404478) (lf 103366442524820) (lf 103366442524820)) (node (lf 11806492703664705601568) (lf 3244331) (lf 11806492703664705601568) (lf 11806492703664705601568))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f229fc315046d 0x19c0ba447d896e 0x150e25d845c8a83 0x12e22a2c28d0796) (w 0x123c1f844b98976 0x149c192852487e3 0x152607780a28a8f 0xdc2051c0ed0145)) (q (w 0x12ec22940ed86da 0x12c4220445388ba 0x402282430776 0x117613b82c28777) (w 0xeb61d68499069d 0x115224cc3910701 0x67428c454b896e 0x65c26e454d8332))) (q (q (w 0x14aa26cc54d09b2 0xa4c29b454d8526 0x154614985008a9f 0xdd22a9c2770595) (w 0x11bc2234555864a 0x155e09382430806 0xdc22acc2630515 0xe9c202455b8396)) (q (w 0xd3416d4405824e 0x157e0e783708abb 0x10322b0c19d09d5 0x11cc207440d896e) (w 0x103e143817708b2 0xa1c23f849708ad 0xbcc27042db85b6 0x73c0bf445789c6)))) (q (q (q (w 0x11fe07e852088b3 0x128a2b1c31d06e9 0xd5c211c423094a 0x1282252c2010947) (w 0x159e14385658a96 0x100c093456986b2 0x15ae157855e8807 0x3d607a81cd0411)) (q (w 0xe1a019c0330139 0x12741ce456d86da 0x110a2b7c00707fe 0xc9c16f4571893a) (w 0xe961d383a48ae7 0xe9e1d484550505 0xbd42bac1050229 0x14b4107852a85eb))) (q (q (w 0x10f6239843c8aef 0xa0a1e8c3ab07a1 0x1842764579841e 0xe7c1ce80068af7) (w 0xe7e22a8284873b 0x115601582fb045d 0x15f6291820f0a49 0x10421fcc3ab07f1)) (q (w 0x15bc09343ab8756 0x15be0ca81808823 0x90a1ffc3ff024d 0x125c24a44438886) (w 0x15fe0ac82f4892b 0x5da2c0c06109e9 0x19c2bd458380ce 0x16160ca817c8af7))))) (q (q (q (q (w 0xf322c3c34b0701 0xe5c00345898a96 0xea41cf43978732 0xe7e24b83f68733) (w 0xea61428589011d 0x2521c4c36d0711 0xdc052406380c6 0xfde03a828e814b)) (q (w 0xb6224bc29106b9 0xa122c4c177069a 0x132a229c28d08a6 0x149a2c5c02b004e) (w 0x15dc143458d866a 0x9be13783388aef 0x163e112857d050d 0xa342c8c543093d))) (q (q (w 0x7940c3459386aa 0xd542b282848b2b 0xe961d280068acb 0x133a2cbc0290465) (w 0x10922ccc15902ae 0x56c2714425884e 0x7940c4459b897e 0xf6621383d88b3b)) (q (w 0x167e1ac84230401 0x85c12185710855 0xe441c9853c8ae3 0x156615b85588b43) (w 0x1a1d1c3a3000d 0xe84003439b8736 0x15e1e18056800f 0x49a1d0c3fb024d)))) (q (q (q (w 0x100409343c387fa 0x5162038144824f 0x6da0b4c40b02d1 0x10fc12141b78826) (w 0xff6220824287f7 0x90a200c4450485 0x11241214407888e 0x9a622582688487)) (q (w 0xb32205c4770599 0x11e4166441388f6 0xb3623a82cc887f 0xdaa1a7c49b069d) (w 0x12cc1b54441896a 0xdae256836a888b 0x6da134c4bb04d1 0x12dc1a741b7896e))) (q (q (w 0x15e2398056869f 0xf021ebc42707ad 0x109c0a243c1884e 0xfae25783ea828b) (w 0xe82213c4af0865 0x12bc1fd43a1895e 0xb3625782cc87f7 0x105a1b5c4af06d5)) (q (w 0x12c423144178962 0x111e25884828867 0xf0a1cdc4b10735 0x12c41fe43c38962) (w 0xf9624e83e487fb 0x10aa1f7c49d07dd 0x127421b442b893a 0x102e24e840a886f)))))) (q (q (q (q (q (w 0x1a216c48f0859 0x123c0934007891e 0x10062478400824f 0xefa1dcc46f0771) (w 0x11bc1ef43bf88de 0x10be237842e87bf 0x113a21cc46f0871 0x11bc234444988de)) (q (w 0xe8e23783a28897 0xfa2203c46f080d 0x10841ea43e98842 0xfd621083f487ab) (w 0xf1a1d9c4210765 0x108420e43c78842 0xf8621083e0883b 0x80a210c1050b11))) (q (q (w 0x41416e42038946 0x4142ae8172889f 0x59c0b2841088c7 0x103423e84628823) (w 0x108e21181fe88c7 0x11a61c881db06b2 0xd6a237c1c30405 0x11d603584738ace)) (q (w 0x76c1abc42306ad 0xc6c11c44238722 0x70c234423984ee 0xae415a840688d3) (w 0x14ec107853688ef 0xe4c0ae84a488f3 0x149c179852482bb 0x14ec179853c88f7)))) (q (q (q (w 0xbcc17e85328907 0x126e19a82e8891f 0xd8c177832b06fd 0x128e2a58286893b) (w 0xc8a252c36d0715 0x452256c407090e 0x158a257c2d1021e 0x79428344b18546)) (q (w 0x83c11944b383c6 0x63c0c444b58056 0x7760ee8380896f 0x12ee09c813d0705) (w 0x12061fd84810641 0x12920bfc18f02fd 0x19404a455d83ce 0x72c0bf4563804a))) (q (q (w 0x159e1e884aa82ff 0x63c2c4c1cb02f9 0x94412a82dc8b47 0x110c02d839c8b4b) (w 0x7541b384988b4f 0xb5e12a82d68b53 0xe022d5c02b0461 0xec06245ad83a2)) (q (w 0xe9e12583a68b5f 0xdfa100c1d70401 0x124c19845b186ce 0x5240a884028b67) (w 0x16de0e781828b6b 0x80219cc26b0671 0xc3c24d4201829e 0x1c1e48080861f))))) (q (q (q (q (w 0xdbe192836e8937 0x85a14ac29506c1 0xe922dcc3970852 0xa342ddc07700f6) (w 0x156413445bd8486 0x9a62a1832d043e 0xa12164c2770591 0x16441ac45598532)) (q (w 0x16fe07e82c48b23 0x150c2e0c49f06b5 0x171613d82c68b87 0x5d21c3c335070d) (w 0x7341ba45c780d6 0x172e0e683708b93 0x15aa2e6c4a106b5 0xc9416f45cf86da))) (q (q (w 0x174e07582c48ba3 0xdba2eac277058d 0x16404e45d786da 0x17362a585cc813b) (w 0x15522ecc1590689 0x9dc11d45db839e 0x17762c8828e8477 0x6122efc1d103f9)) (q (w 0x68414a45ad8b5a 0xa5606b84688343 0x112613a844907e5 0x602234c1e70319) (w 0xa6412145e18322 0x1b41d245e384aa 0x10440ba45e580be 0x1e42c8828c8823)))) (q (q (q (w 0x59c009849a8b23 0x179e140817502f2 0x88a2f4c30b05d9 0x159c1ad45eb84b6) (w 0xa441b04567811e 0x17be2e682848bdb 0x154a2f8c3350711 0x96419445538526)) (q (w 0x29614980a48653 0x3d2258c1b90961 0x95c10d45f3828e 0x36e06d820084af) (w 0x9a2100c2fb0969 0x9341d34269856e 0xc5e18b85d0874f 0x176a134c27304d1))) (q (q (w 0xca40634273855e 0x67c1af432986ea 0xb1c13b8296833f 0x151404744b5858a) (w 0xe8c19784028a8b 0xd2c0b3816506fa 0xb5618f82d502ee 0x9a41a5c407087d)) (q (w 0xff423682bc84d3 0x17d60a183328bb7 0xf161cb83c500dd 0xa322fbc1290215) (w 0xbdc29a45c38b86 0x612247c48f0a72 0xd122fcc1e3032e 0x10822fdc1370286))))))) (q (q (q (q (q (q (w 0x12ac25083ab08fa 0x12b22fec06706b6 0x4b619f8345025a 0xdf61b282b306f9) (w 0x17fe03c82b50519 0x18061d2843b0445 0x180e15982b70aad 0x24a2a0c1650a81)) (q (w 0x342302c07901b2 0xc2c17440438086 0xebe1cb83ae8c0f 0x90a304c2b70705) (w 0x87c145460b874a 0x1794209460d856e 0x1e42a2460f8442 0x14c1e2461181b2))) (q (q (w 0x4f609e8330878b 0x88a2e3c1c30b8d 0x17ba309c443086e 0xf4404845ef80ce) (w 0x7f40dc81828c2b 0x185e0c981808307 0xdc14980830a91 0x4bc09a82d88a93)) (q (w 0x186e1d2843a8c33 0xba0f4c1e90319 0x1d404e43af875e 0x46a04ec28d050a) (w 0x90a30ec10102a2 0x96c145461f856e 0x188e01582328c43 0x100a312c24d068d)))) (q (q (q (w 0x3fc313c1d903aa 0x55c01481fd0236 0x18ae13082428c53 0x118a2e4c2af0b91) (w 0x9841a2462d841e 0x10d42f582230c5f 0xa2c03b807b0736 0x11841544631851a)) (q (w 0xadc31ac3fb0c67 0x145c0ac86310ab2 0x944058850909ae 0x1641438215050a) (w 0x8403d80908c6f 0x18ee00e81188c73 0x1ca31ec223002e 0x125424f85430c6e))) (q (q (w 0xd6c250854b094e 0x18fe31e828e8c6f 0xff412184350b76 0x190e12d862e8c83) (w 0x1916132825d0689 0x18da323c5590c82 0xa14151817b01da 0xd6c250854b00b2)) (q (w 0x191431a46378a22 0x89431b46498ab2 0x80c0e286268c6f 0x18de31b85128c97) (w 0x15b41c4838506e1 0xa1415186370b42 0x12842a5805902f6 0x7440c1417b86b6))))) (q (q (q (q (w 0xd6c2558425031a 0x6c1e2418382b2 0x127c2a185c30516 0xc7c301438586b6) (w 0xdec1a28341074e 0x17720eac1d503b2 0x10dc037863d00a6 0xfe41218443078e)) (q (w 0x1914159835b0956 0xd6c2538495070a 0x24083811a80df 0x60e0c18508820f) (w 0xa1c12886470c61 0xcbc257431f850a 0x1541b2837d075a 0x10ec1cd83fd07ea))) (q (q (w 0x6c25c863d086a 0xf1c310862e878f 0x15721e3c5430516 0x10de26a82bf857e) (w 0x18f421a839b00fa 0xf1c27286430036 0xa1412885c30516 0x12541438215063e)) (q (w 0x152c24f8543094e 0xd6c25583f90942 0x129c24a81590c92 0x152c143828504a2) (w 0x159a257c35b0942 0x18ba310c0d900f2 0xe9421d863d0bd6 0xfe42e1828b0036)))) (q (q (q (w 0x125424f85430956 0x7f2317c35b094e 0xaa205cc59f0172 0x18de31e86318482) (w 0x14f2321c43b08d6 0x144a323c0ed0c4e 0xe4c28941838306 0x62c0bd81830c93)) (q (w 0x3b424e853a82f7 0x2f418e84af06e6 0x5642cf81fd0682 0x127c25c84ab084a) (w 0xa1415184a7092a 0x60e1ad84a10a96 0xa3c00e861b0bd5 0x19402d80890232))) (q (q (w 0x150c25583f9011a 0x1392046c35b093e 0x41c03782af01da 0x2e404684d309c2) (w 0x6e42cf816b07f2 0x12ac212815903fa 0x6e40c1824f06b6 0x5640fe83450682)) (q (w 0x129c24a84ab084a 0x6340e8850906b6 0x1924289832b044a 0xc34184817b05ce) (w 0x6ac097840280df 0x46408d83a3027e 0x22c03d859f0406 0xa64141408d8112)))))) (q (q (q (q (q (w 0x41e2188243042e 0xa0a097c6270c11 0x139a0c1c21305ae 0x1682127c4f708d2) (w 0x145a16bc4f50b9e 0xe440e782e781da 0x156423582a8868b 0x150c147828b0b76)) (q (w 0xa141438251093e 0x8da1b9c4a10a96 0xcd42b6449d84ee 0x141a268c4d1095f) (w 0x12d426880f1095e 0x134230dc3530722 0x17c428344d18c4e 0x12d426880f10c4e))) (q (q (w 0x167c10181d1038a 0x25401383530c36 0x1ec15880df0746 0xa3c145837300ee) (w 0xf44043849d043a 0x188424f85430956 0xa1c10582850546 0xc341ad84a10a96)) (q (w 0x11ac31b837289a3 0x2542dd80df0876 0xf44268801f0122 0xa1c12884ab07f2) (w 0xd6c250854b050a 0x152c1438215041e 0xb5a268c35b0942 0x97c32042d78726)))) (q (q (q (w 0x190c2dd828d0ab2 0x150c25583f906e6 0xa141438251093e 0x18de1ad84a10a96) (w 0xe4c2d082bf0a09 0x6e40e286468c83 0x1ec1d1859f0406 0x18dc06f856700ee)) (q (w 0x125418f82850546 0x152c24f8543094e 0xd6c25583f90942 0x83c31084d10c82) (w 0x12842a58287042a 0xac430d44d186b6 0x7c24e821d0516 0xc3404381f9012a))) (q (q (w 0x18de12082228c37 0x10ec23586438552 0x25403d85bb01be 0x87424e801f0122) (w 0xd5c0d880c28c8f 0xed401d8403037a 0x1ec06f83a3072e 0x191c147837300ee)) (q (w 0x12ac1eb83d10c36 0xa8c310849f0a86 0x83c14282510416 0x12842a58287042a) (w 0x5240a8815706b6 0x190c1b941b1861a 0x16ec06f843b08d6 0xf44048809500f6))))) (q (q (q (q (w 0xa1414382510956 0x9ba30dc4a10a96 0x1bc0bd823708d2 0x1bc00f861a80df) (w 0x6c42cc850504f2 0xb3c04384d102b2 0x854107820b0c42 0xd6c250854b050e)) (q (w 0x9ec07882ca80df 0xa14151861b0b16 0xa5c10a84a10a96 0x1884280808706a6) (w 0x12842a58287041e 0x56418f417b86b6 0x1bc0bd86410a6a 0x127c2a184ab07f2))) (q (q (w 0x83c31084a7092a 0x12842a58287042a 0x109c111406f86b6 0xa14128863304be) (w 0x152c2ac8287041e 0x37c010835b0942 0xa3414780910ace 0x12ac1e8806f00ea)) (q (w 0x14241ad849f0a86 0xa3c010863a80df 0x7ea0bdc5bb074a 0x43c092813f0392) (w 0x224045861d0232 0xa3c12f82228113 0xfb4044828d0363 0x1841ce839b0832)))) (q (q (q (w 0x19402d817b0876 0xa3c12f863c846f 0x1ec11b427b851a 0x10940bd843b04f6) (w 0x127c2a184ab07f2 0x8de02d806506b6 0xfb414c80890519 0xe741cd82430832)) (q (w 0xe9c22a8221043e 0x8dc100820f0af2 0xfe4212816b02f6 0x150c250854b0956) (w 0xd6c254843d093e 0x9ee02d806500c2 0x139c27b81e70be1 0xffc2d481e78b6e))) (q (q (w 0x127c25c85c300f2 0xb2e030805906b6 0xadc18fc13d0b61 0xffc234c3910c4e) (w 0x16403c81e689a3 0x124c16584d10362 0xe941ce83a30876 0xd6c24f84b90a86)) (q (w 0xcec02d806500c2 0xffa0d8c14902a2 0xdfa165c48d063e 0x90c09e81830692) (w 0x128423e854b0926 0xff209ec49f0972 0x6dc245834d0306 0x2ac2d883670662)))))))) (q (q (q (q (q (q (q (w 0x152c09e83d5080a 0x127c25c84a108fa 0x7c40f981e70566 0x1814049825f03f2) (w 0x1ec010828d051e 0x150c25583d10362 0x18402c835b093e 0x5240a8833b00b6)) (q (w 0x114413a40ab84f6 0x1154110821f074a 0x2ac100820f074e 0xd6c254843d0942) (w 0x55c19d805b00ca 0xafc29e40ab84f6 0x16d40ac85a90a0a 0x164403d83a3011a))) (q (q (w 0x12e425583f90b86 0x16c032835b093e 0x14142ae853c827b 0x2242da815908d2) (w 0xe8c249841907da 0x16ec30e839d0736 0x12e4045807b00f2 0xa642d340898562)) (q (w 0x8042bc8221074e 0x12a421e84a10a96 0x13d20c1c25f00ca 0x60c11b81590b6e) (w 0xfe42128089051e 0xd6c24f85430956 0x4f402d806500b2 0x1bc055806105ae)))) (q (q (q (w 0x1642db408982d6 0x224037806109d6 0x226109828280df 0x19412f81830c01) (w 0x12cc25b40ab80b6 0x13fc15f8530827b 0x143209ec13d0363 0x1be03781b78b46)) (q (w 0x45c08d8137021d 0x7e613c82c683cf 0xdcc230825f07f5 0xa1c12885590552) (w 0x806250854b050a 0x9ee15b82b90361 0xae414780750279 0x45a09ec25f056e))) (q (q (w 0x84147801d803a 0x1640bf431f80f6 0xabc25a83288693 0x48c0b4437381f2) (w 0x79c1d681238216 0x16f41f683e70536 0xe8c209802b043e 0x1dc2dd85b90736)) (q (w 0x9442a1828b00f6 0x14ac18482ec82d3 0xa2c10e81690422 0x4b2184c52d0a86) (w 0xfe4184437f871e 0x127c142816b0956 0xd6c250854b050e 0x9cc29e43098b86))))) (q (q (q (q (w 0x93c07682738a76 0x90406f82a887ab 0xfcc21984390446 0x4c2b181e707da) (w 0xc240b482110016 0x5ac142828704a2 0x152c25583f907a2 0x127c2a1828b0942)) (q (w 0xc262e1807b06b6 0x464228c121021d 0x11560f385f70216 0x93c0e782af07a9) (w 0xfb41f38454849f 0x22c1eac39b0746 0x1bc0b5830900ca 0x1ec03b84ab07f2))) (q (q (w 0x822184c35b0b86 0x34c0a381cb031e 0x4c2b1818f8236 0xf440b581690016) (w 0x127c2e184ab07f2 0x12842a58285050e 0xfd40f344b786b6 0x12ac1fc83d489a3)) (q (w 0x194045835b02d6 0x1dc03d8309096e 0x90a184c06f0b86 0x16ec2dc85ab04ba) (w 0xfea144c28900ee 0xadc1fd427b84f6 0x118413d8159049e 0x1322127c0750552)))) (q (q (q (w 0x37c06e852b03f2 0x1e415182b1049e 0xfe4009811b0422 0xa242b180d30016) (w 0xa1c2ac863904a2 0xf4403784a9087a 0x12842a582850956 0x63a127c30906b6)) (q (w 0x93c1ad84ab07f2 0xa2400580130ac6 0x1564254843d00de 0x12ac1e886390612) (w 0x152c142828704a2 0x15c20c7c35b0942 0x24412f802b004a 0x1564128818f051e))) (q (q (w 0xf440378285050e 0x150c250854b0956 0x63e184835b093e 0x194045805b07a9) (w 0x12ac1fc807b031e 0x93e0b5806f06b6 0x5ec1d285f7063d 0x97c300427b87d2)) (q (w 0x5641f282ca896f 0x4a40a485f703e2 0x24c25b831f0c7a 0x10ec147825f0972) (w 0x18021f2c54304f6 0x16461f2858b8042 0xf4415e850d0722 0x90c126862308e2)))))) (q (q (q (q (q (w 0xfe4032805b04f6 0x97c0b5806f0956 0x127c2a1824f051e 0x63c14083090532) (w 0x16661ad84a9087a 0x13bc29881cf01d9 0x111622283ac8b4f 0x188c2d3858b0c09)) (q (w 0x10f41e88243049a 0x9ec14780610952 0x127c2a1806500b6 0x5ac1ad84ab07f2) (w 0x166415d82810546 0xc24147825f0532 0x127c2a1818f049e 0xf522ccc06f06b6))) (q (q (w 0x8fc083802b0442 0x8342c84107857a 0xf4415983910486 0x150c13d828f04be) (w 0x12ac1fc806500b6 0x152c083835b093e 0x11c4147825f0942 0x150c032805b04f6)) (q (w 0xd6c25583f9093e 0x93c184850d020f 0xa0c0b5806f031e 0xd6c250854b0b32) (w 0x13bc15785a680df 0x9ce13984f6847f 0x8fc302802b0b15 0x12ac1e8806f0576)))) (q (q (q (w 0x63c02d806500c2 0x150c127828f04be 0x1be184835b093e 0x8fe08b85f70231) (w 0x14240c7834900dd 0x2c11485b880df 0x2c1148570831f 0x93e147809104be)) (q (w 0x93a184c00b0129 0xa1c128828d0ab2 0x78c0c4458b850a 0x166611e86008b23) (w 0x170c2d3c0750315 0x16c6325859e8b57 0x16de2d483910b6a 0x186e27e82bf0a51))) (q (q (w 0x1262310c1c302f1 0xafc14d84f70c4e 0x18ee27784e70552 0x106a2dec2a50b79) (w 0x49e09581c7024e 0x16aa20dc0bd02f1 0xd4c043806f0352 0xc740dc83748b57)) (q (w 0x17f4082817906eb 0x12ac1d5850b0bfb 0x12842a582850546 0x504027463d86b6) (w 0x594201814b0232 0xf4073829b075a 0x79c07f85bd0552 0x254113821f087e))))) (q (q (q (q (w 0x18f40b4818f0b72 0x12ac1e083f907a2 0x11ac1d181eb00f2 0xe6c1f683db0b76) (w 0xa2c03b8397076a 0x170c03d849f0a86 0x152c142828704a2 0xfa0b4c35b0942)) (q (w 0x1154167832902c6 0x73410280c704b2 0x78c07c82af0b92 0x19c2bd808b09fa) (w 0xfb41f3816900b2 0x12ac1fc839b0746 0x170c03c807b00ee 0x2f4093416386b6))) (q (q (w 0x142c2c1817902ca 0x45c08d813703d6 0x158c14282870026 0x16ac0b18065004a) (w 0x12ac1d583f907a2 0x1bc1ad84a10a96 0x150c144824e824f 0xa1c12885590c72)) (q (w 0x187c30d4163850a 0x131a0b4c0790b76 0x159c01380d303f2 0xac42be81690122) (w 0xa1c12882a30ab2 0x10f40b182cf050a 0xf44250854b0952 0x17f41ad849f0956)))) (q (q (q (w 0x58c14282a30756 0x12842a584a9087a 0xd6c24f84ab07a2 0xb2a013c12700de) (w 0x189c046814902b2 0x186c30e8391056e 0x1e404583a3073a 0x12e425583f900f6)) (q (w 0x19c02d835b093e 0x17fc159861a8117 0x1814234861a82c7 0x840a881590b6a) (w 0x101c1d2817b0916 0x58e0b1824307fa 0x131c29380d30b89 0x840ab81590126))) (q (q (w 0xa3c0c180ab046e 0x12ac1e882af0116 0xac41ad849f0a86 0xdca045c0670af6) (w 0xb3c0458521039a 0x164158808706a6 0x149a045c0670af6 0x55c0ac84c70b8a)) (q (w 0x186c0758391011a 0x236157807909fa 0xf94010c0210445 0xa0c1c8824d0c46) (w 0x12842a581070c36 0x9ec21d84a9087a 0xa3c12f81630116 0x16c158857b011a))))))) (q (q (q (q (q (q (w 0x127c2a184b900ce 0xd6c25583d107f2 0x181401580208127 0x234147825f0126) (w 0x9ec21d82b107a2 0x12ac1fc849f0a86 0x22c2bd805b06b6 0x19c093852100ce)) (q (w 0xfa010c02700de 0xb14193829704f2 0x17240e682c7018e 0x8401fc0f9055e) (w 0x19c2bd808b0a4a 0x21c037802700b2 0x8609382b106a6 0x79a013c06f0a15))) (q (q (w 0x4dc02dc3c307da 0x59409581170236 0x9c2c1817900df 0x9414380130236) (w 0xfe4010800100ca 0x12842a584ab0756 0x1344121402186b6 0x16e410f8242804b)) (q (w 0x9e03d80770b76 0x1960e0810902f1 0x12641c1829b0c55 0x22e1d183910c4e) (w 0x19c10a80650b76 0x23603d807704a2 0x802049c0210a11 0x159c00b803101ba)))) (q (q (q (w 0xecc2dd828f0122 0x12ac1e882b70486 0xa14128849f0a86 0xa1c10782150ab2) (w 0xd6c250854b00ce 0x2ae0f284a48063 0x12442da83c70661 0xdf40ec82230872)) (q (w 0x12e42d483910932 0x9042a1828b0036 0x170c24f829b0a1a 0x129c24a84ab07f2) (w 0x83c10a825106b6 0x7f430e8626818f 0x16dc07080bd005e 0x90c20383b30b6a))) (q (q (w 0xfec31983910b52 0x41e0c9818881f3 0x41a084c159078d 0x3e4130860903a2) (w 0x1d404981b70722 0x12e425583f9084a 0x150c145801b04a2 0x8542e1835b093e)) (q (w 0x3bc2a94107841e 0x76c08484fd0a4e 0xe4407c82610c12 0x135c083857d0a42) (w 0xfe42128093018e 0x129c24a84b90956 0x6c14282510546 0x170c24f85430516))))) (q (q (q (q (w 0xa1c1078215059e 0x31e1ad84a10a96 0x136c27285cf09a5 0x4841a2863a81f3) (w 0xbc0ab8115021e 0xfd41d982d103ce 0x10ec21c83ad0866 0x88c02a807d086a)) (q (w 0x94415184b90c02 0x41e2a1828b0036 0x48409f81c903f9 0x55c08a810f024a) (w 0xecc16881e7005e 0x10ec1d6841707ea 0x18041118055086a 0x150c14581070036))) (q (q (w 0xa6c152850b0a1a 0x127c2e180930482 0xd6c25583f9084a 0x135a083c20f042a) (w 0x64c0c541098126 0xc3413b8234824f 0x49a0b4c29302c7 0x4242e1817b80ea)) (q (w 0x6261c985d88307 0x9840b181c98a4e 0x186a0b1c21d04b6 0x58c12183a500fa) (w 0x60c2be85210526 0x94410584a7092a 0x127c2a1828b0036 0x41c10a82cf0b86)))) (q (q (q (w 0x152c1428287018e 0x31e084835b0942 0x1622083c5a309b5 0x24c083850b0346) (w 0x38401740c7818e 0x18dc15485b708aa 0x109c1f483b308ca 0x10c4217842b07d6)) (q (w 0x94425c82170852 0x41e2a1828b0036 0x12e41be832b05dd 0xf8c1f7845482c7) (w 0x58c0c1c3fb0886 0x944083821f0452 0x150c145801b043a 0xfd422a41078722))) (q (q (w 0x1c40c9845882c7 0x104c1f1816280e3 0x41c2864163859a 0x127c25583f90b86) (w 0x49c290410786b6 0xfb408741f980ea 0x7e42d481510786 0x4c08d8117026e)) (q (w 0x12ac1fc81070016 0x150c145801b0972 0x41e2e1835b093e 0x16e403e817b0c35) (w 0x60a0fcc2510036 0x1540b183ad0536 0x87c114816387aa 0x60e00d825103f2)))))) (q (q (q (q (q (w 0x14a429285d70a4d 0x816268841283f3 0x88c1d68439087d 0x7e211ac2410536) (w 0x46c286815902f6 0x170c0c1800b0026 0xa2c15184ab07f2 0x41c1ad849f0a86)) (q (w 0x84410f860a820f 0xa14083828682f7 0x135c1ad84a10a96 0x149a083c093018e) (w 0x60e291847f0aa6 0x68c07e81cb0411 0xfa422a41838306 0x85c214843107d6))) (q (q (w 0x554191833e8413 0x17ac1308183071e 0xfcc22384390446 0x46c0f3814707da) (w 0x60e0f582090026 0x60c108821f02c5 0x125425583f9093e 0x944151835b094e)) (q (w 0x66405141638036 0x156c29184fd0526 0x10a416683ad06c6 0x63c10b805500fa) (w 0x58c00f800b0452 0x6c12882a300ea 0xd6c24f85430516 0x68c0c540a38b86)))) (q (q (q (w 0x14a40cc859c82c7 0x170c051807502c6 0xa1c04984d7020e 0xd6c250854b050a) (w 0xe9404540a3818e 0x1c603884f68117 0x13ca063c1af0759 0x41e1b685d70abe)) (q (w 0x182a0b1c3630b59 0x60e03482a5054e 0x68e004800f0235 0x68c0a4815100b5) (w 0x6be00d8009001e 0x126c05d80c10845 0x14342d481af078a 0xfe405180530126))) (q (q (w 0xa2c00d84b90956 0x170c1ad849f0a86 0x1d409380f88413 0x14401740f98b86) (w 0x74c08785b50232 0x98c10f80d103ae 0xec41f6818304b6 0x2d424d839b0746)) (q (w 0x3e403480bb017e 0xf041ec83f900a6 0x150c145801b0956 0xbe2e1835b093e) (w 0x2fe07780fb0985 0x24c104802f0a19 0x1c427240f98146 0x5ac1a480a280e3))))) (q (q (q (q (w 0xcfa104c16b01f2 0x16da11bc25b04c2 0x126c286824f81ae 0xa2c00d83a30972) (w 0x153404e42598a86 0x152c141801f0452 0x127c2a1828b0942 0xf140298258813b)) (q (w 0x12842a582830022 0x150c145801b0412 0x28c2e1835b093e 0xffa104c09302d6) (w 0x5fc104414b8296 0x8260b580a300b2 0x96607f81c102f1 0x5e408d81ed0b0d))) (q (q (w 0x96e005801302ee 0x70408a814307fd 0x76c0fe838302e2 0xe741d1849b0b6a) (w 0x22a13dc06d00be 0xa1c12c825104b6 0xe8c127425b8722 0x6c0d783c50936)) (q (w 0x28c29085a900a6 0x12ac1fc82090126 0x127c2a1828b0972 0x5e20d7c5c306b6) (w 0x772104c0ff0256 0x12ec1ff41dd86ce 0xd94121424f8412 0xa261c1838104c2)))) (q (q (q (w 0x46c1a68619031d 0xffc07f817702f2 0x774127828903be 0x77e19282e283bb) (w 0x14bc0b4820b0aee 0xfe412d81dd071e 0x12e423e84ab0756 0xa1c128820b043a)) (q (w 0xe74250854b050a 0x150c145801b074a 0x126c2e1835b093e 0x170c2a1828b0036) (w 0xa220b4c35b093e 0x7760a481ed080a 0xe0c1b282610c69 0x4620f6c3910932))) (q (q (w 0xfbc10b8229021e 0x76431383ff085e 0xe442e381dd03da 0x41407f850d0b52) (w 0x5a40b3817702ea 0x6c25583ab07f2 0x12e42e185430516 0xa141438251093e)) (q (w 0x5a61ad84a10a96 0x5dc0bc806f0235 0x5a4037c1030016 0x12ac1d583f9050e) (w 0xa2c00d84a10a96 0xd6c24f85c30a86 0x118c09a81c682d3 0x9ea0eec47d05ba))))))))) (q (q (q (q (q (q (q (q (w 0x109428685a90722 0x6c25c84ab07f2 0xd6c24f85430516 0x4240d781690b86) (w 0x83c1ea41698126 0x17cc0d141af8022 0xa0c0c1838509da 0x7c291821f035e)) (q (w 0x66404f809b0526 0x152c25583f900ea 0x150c145801b0942 0x16426d835b093e) (w 0x26e23f85c300a6 0x24c05181eb09b6 0x4d609a8320849f 0x96e082842102f2))) (q (q (w 0x1d413dc1990315 0x12c423142898b86 0x79a165c283089e 0xa2408442d18452) (w 0x82402d416982d2 0xc94289405b826e 0x4de105851105c6 0x53408c81430685)) (q (w 0x100c104c1370287 0xa6c1d6832302ca 0x16e40bd8227087e 0x127c08280ff031e) (w 0x129c24a84ab07f2 0x12241d1825106b6 0x2dc0684289874a 0x71c0a0813f017a)))) (q (q (q (w 0xe4c19e82f50806 0x16e4210825b0c32 0x5e4168834d02ca 0x10641f6828902ee) (w 0xe741cd83a30912 0xf641fc849b074a 0x94423e84ab0756 0x12842a58285050e)) (q (w 0x127c2a1828b0036 0x140a05bc5c306b6 0xb9a144c53b057e 0xa8c0b381750372) (w 0x6c03780b685cf 0x127c2a1828b05ce 0x12842a58285050e 0xd6c25583f90756))) (q (q (w 0xebc08d406f8b86 0xfb42da80db05a2 0xe741cd83a307fe 0xffa05bc01b0936) (w 0xeb419181650412 0x5ec113843f0536 0xe8c0c785b90912 0x41407f83a5073a)) (q (w 0x18ba06dc2510206 0x186419083ff029a 0xfb416885b90842 0xe941ce839b0912) (w 0xa1c128847d07f2 0x6c250854b050a 0x170c24f85430516 0x5dc0b2834d02f2))))) (q (q (q (q (w 0x8261ad84ab0756 0x2c08b805b0235 0x36c0bb81650412 0x125425583ab07f2) (w 0x152c1428287094e 0x150c145801b0942 0x1bc2e1835b093e 0x89c1a3813680b7)) (q (w 0xa24171831d046a 0x36e0a481050416 0xfec216821f042d 0x944154846108ce) (w 0xeb420583fe8293 0x6ec0a4829b01b6 0x36e07f81050b8e 0xeb40e382cd0829))) (q (q (w 0x87c1a542098536 0xcfc0af8118859b 0xc8c199810f009a 0xfd401e804501ca) (w 0xf7c2048485091a 0x102c20983b9077e 0x8d41148227087e 0xa6c10483ad024a)) (q (w 0x11612881490482 0x87c16684070889 0x39621f83ac809b 0x85c214842f06d6) (w 0x11415281bf009a 0x5d408280ff01b6 0xc0b3807d02ee 0xf041d583f900b6)))) (q (q (q (w 0x94425384950956 0x12842a58285050e 0x127c2a1828b0036 0x28c03785c306b6) (w 0x392001c1690126 0x1b402f83a30536 0x144a022c16f020a 0xe4c288804d86de)) (q (w 0x16e30783ad06c6 0x138429985530a71 0x1be27084f301ee 0x28e03785d70a2d) (w 0x180206dc0f70aa5 0x114154823d00b6 0x127c035810502de 0x11ac02f806d06b6))) (q (q (w 0x16e151801b0bca 0x144428985d703d1 0x11020afc39303d6 0x5cc1d681bb0536) (w 0x324151815e837f 0xb7409a84628193 0x1d402d80c90b4a 0x126c1ad84a108fa)) (q (w 0x1794244805f00da 0x16e1c982810036 0x8cc19981130685 0x110412a824d024a) (w 0xeb414d83950552 0x11ac035821f0c1e 0x5bc14084bd0926 0x27e0cc809e8193)))))) (q (q (q (q (q (w 0x1394298854f01fa 0x57e0f2850c826b 0x166415441e98712 0x1ac0b780c9046a) (w 0x1254254843d093e 0x1b402f835b094e 0xffa064c5e508d6 0xc8a0aac155029a)) (q (w 0x17d4090834304aa 0xe540aa8115021e 0x31e06381728243 0x79c115812102ca) (w 0x12241ce821f0c1e 0xfb42f284bd0926 0x48602f806d0736 0x82609a815f0319))) (q (q (w 0x8220a5c1530295 0x129c24a80c90242 0x127c25583f90756 0x118a064c05906b6) (w 0x32408282dd06ea 0x1d4151828100b6 0x6c1ad84a108fa 0x32615784f280b7)) (q (w 0x13c2090c393026d 0xc641724153855e 0xabc27a4209864a 0x9062cc85b8846b) (w 0x152c02d81210505 0x902090c35b0942 0x114408a42cd85a2 0x59416c85b50642)))) (q (q (q (w 0xe8c25583f9069a 0x6c1cd83ed0912 0xb66250847d020a 0xebc2f5814100a1) (w 0x46c08a803d07fe 0x7d40fb81c10376 0x83c10982d902e6 0x1ac1c98121020a)) (q (w 0x12ac1e083ab07f2 0xe741db85e50876 0xa0c036805f0036 0x127c2a1828b00b6) (w 0xd6c250854b0b86 0xc8c0a183fe80a3 0x110c1d68369072a 0x8a4113860f041a))) (q (q (w 0x9040b780ff043e 0x129c24a84ab07f2 0x1224036805f073a 0xa0c00d85e5097a) (w 0x127c2a1828b00b6 0xd6c250854b0b86 0x3a4021412180a2 0x59410280c68287)) (q (w 0xd0c0ad8155075e 0x94c1ca81e90656 0xb442dc81350496 0xfe403a80590242) (w 0x129c24a84ab0756 0xfb42f284bd073a 0x17c036801b0736 0x150c145805b0506))))) (q (q (q (q (w 0x12842a585c3093e 0x6a2063c05106b6 0x6340c581e5013a 0x3dc277409d86a6) (w 0x6340f2809d09ba 0x170c03a816b0126 0xd6c25583f90236 0x179425e8394813b)) (q (w 0x150c14580510036 0x5a400185c3093e 0x43a090c35b0126 0x1ac04e4155824a) (w 0xa0c1078135020a 0x1d41ad84a10a96 0x5a400180590b86 0xebc0f341a98126))) (q (q (w 0x4840d4815b03d3 0x1440638105041e 0xe6c1f6805b0506 0x152c2a1828b0036) (w 0x12ac250849f07f2 0x1b402f835b0b86 0x14600181690126 0x5a415180f903f1)) (q (w 0x7ec06780c480b7 0x17dc0e28131018b 0xf9c16680d70216 0x126c1cd83a307da) (w 0x16c1418011078a 0xe4c0f580510126 0xfe4212800300a6 0x12842a584ab07ae)))) (q (q (q (w 0x127c2a1828b0036 0x17c202dc5c306b6 0x149c13180d103a2 0x3e405a81830a52) (w 0x12ac1ec805302d2 0x127c2a1828b0036 0xffa05ac5c306b6 0x462063c1d303ae)) (q (w 0x3440208141075e 0x7ec0de80b307fe 0x1061ce80c701ae 0x16d40ab80a90b5d) (w 0x15e4109804103ea 0x35c1db80b50506 0xf1424d839d0746 0x144049800f0202))) (q (q (w 0xc029839303d6 0xf5c1ec83f9084a 0x6c250854b0956 0xd6c24f85430516) (w 0xbba054c05b0b86 0x3e42948527066a 0xe4c0f5805102d2 0x127c2a1828b043a)) (q (w 0xe406240b386b6 0x46c02083af038a 0x7a201cc0d700a6 0xe6c1f6803902ae) (w 0x15e400883c50936 0x16c05480b30506 0x152c2a1828b0036 0x10941fc83d907ae))))))) (q (q (q (q (q (q (w 0x12ac250849f00a6 0xc049835b0b86 0x8a40d7403980a2 0x135c0bf809a80b7) (w 0x93a04dc0590a1a 0x1434001805902fe 0xe4028809a8153 0x8ca01cc0930006)) (q (w 0xaa40fe824d0226 0x3fc0b88045018e 0xa042f2846b00d6 0x7f40eb810e808b) (w 0x5940b685b5022a 0x179402281bf00a3 0x8f431840458c1e 0x114059c6010137))) (q (q (w 0xeac1fc8425093e 0xd54254843d0956 0xe8c1ce849b00d6 0xe6c1f685e508d6) (w 0x116029801b00da 0xffc11585fb0afd 0x7040dd80b30642 0x113c23185a503ce)) (q (w 0xfe41408045020a 0x1254250847d0956 0xe740358355094e 0xfb42f2848908d6) (w 0x14c00d806d0736 0xda42da81fc808b 0x5c41d6817b018e 0x83416880ff02de)))) (q (q (q (w 0xfb41d1839d0c1e 0x2da05ac06d0736 0x90205bc1c10376 0x14c036849b016a) (w 0x1440b940b58036 0xa0c05a8105016e 0xfe4212849f008a 0x12842a584ab0756)) (q (w 0xfb41d1849b06aa 0x14c00d806d0736 0x8cc0148142808b 0xaa409281b3049a) (w 0x11ac14d8441036a 0x4fc0a080d080a3 0x4ec09c80d0816b 0xf641fc80b5022a))) (q (q (w 0x2dc0f08042816f 0xa74056404387b2 0x79c01480e90086 0x1441d6816502de) (w 0xf641fc821f0c1e 0x107c2f285430516 0xe741ee83d3077a 0x1ac036839b07da)) (q (w 0x3a406840438502 0x1460a5813b0272 0x2b607480cb009d 0x126025804901a1) (w 0x6c029846b0165 0x2b605680b48097 0x10f425580430095 0x1b424d85e50952))))) (q (q (q (q (w 0xa2c022801b00a6 0x164c1aa849f0a86 0x2b408c404380d6 0xa7c1b483ff00a2) (w 0x3fc0b7803d075a 0x183c10682d102f6 0x126c0358229044e 0xfb41ce83dd076e)) (q (w 0x14c00d806d0736 0xfe402182830482 0x152c25583c107b2 0x14c00d806d0942) (w 0x127c2a1828b008a 0x50a01ec59306aa 0xa414e81250356 0x79c2d282a903ba))) (q (q (w 0x87c10785790c5a 0xf741de847d0a96 0x2ca021c1050832 0x1794235806d00d6) (w 0xebc0a5809c8097 0x1d409a810503ce 0x114021804b00b2 0x1794235839b07da)) (q (w 0x1ac036849b073a 0xf425583f907b2 0x150c145801b02d2 0xc2c98053093e) (w 0xe41aa84a10126 0x45c02483ae8097 0x5540d581ad0aea 0x10c025816502e6)))) (q (q (q (w 0xfb4022803d020a 0x126c1ce839b08d6 0x24c035806d0bca 0xc02984a102d2) (w 0x12ac1d583d907f2 0x127c2a1828b0036 0xf601c859306aa 0x55c0ac824d0891)) (q (w 0x3c0d1823303ce 0xa0c0c183850012 0x7fa004c21f00b6 0x10406385b5037a) (w 0x3e06b83a3073a 0x3c0a881c50405 0x14c1c2849b01ae 0x12ac1ec83f9084a))) (q (q (w 0x127c2a1828b0036 0xca007c59306aa 0x148c263829301f6 0xa0c0ab802f09b6) (w 0x2400780110346 0x1d402c81690126 0x12ac1fc800300a6 0x12a421e84a10a96)) (q (w 0x127c2a1828b0036 0xf401c859306aa 0xc01e80a88007 0xa1c12885b88007) (w 0xabc2734009850a 0x40c31082a8801f 0x90c20083a508ce 0xa2415c807d00fe)))))) (q (q (q (q (q (w 0xce1b6804c805f 0x16d2017c2a3005e 0x35c0fd803982ca 0xaa40e881c30b8e) (w 0x101c2008467094a 0xf615180330512 0xac4017828f04be 0x150c25583ab084a)) (q (w 0xa141288559093e 0xd6c250854b050e 0xcc2ae8502805f 0x14ec0ef853c8083) (w 0x152c143820b005e 0x1332017c35b0942 0x8cc07b80290b8a 0x138429c806f09e6))) (q (q (w 0xae401e824d0066 0xa8c14082990082 0x54a014c06b0562 0x8840bd403d8412) (w 0x82c0ef4043841a 0x14440198235008b 0x1574280404980d6 0xa402482828097)) (q (w 0xa3c03f85e48053 0x17c10680430486 0x13614982c88093 0x12615c82b50091) (w 0x12ac1d584250051 0x12a421e84a10a96 0x24c001802f06b6 0x112c04d40298a2e)))) (q (q (q (w 0xc8424081c3090e 0x156412c81790b4a 0xbe08282850842 0x139a028c2af01b5) (w 0x134028809d81de 0x5c00e404b8096 0x179403f828f003b 0x2a615c82b50486)) (q (w 0x2a4025855d09a9 0x414158820f0426 0x152c16540ad80d6 0x157428240b388fa) (w 0x2cc10980ad0152 0xfe425081050562 0xd6c24f85430956 0x2d600a8116815b))) (q (q (w 0x152c23e80ad005d 0xd6c25583ab0942 0x11e205bc0930006 0x2ce16780b300a2) (w 0x7414780190169 0x14f405984f6803b 0xbc03580b709ca 0xeac00180930052)) (q (w 0x128423e854b0956 0xe40fe402986b6 0x119c15481c30b8e 0xe620384010c4e) (w 0xa14143825904a2 0x5c431482748167 0x10c011801d0462 0xff42b885e5089a))))) (q (q (q (q (w 0x17c0368243080e 0x7fc0ab80e2816b 0x3fc0b8862703fa 0x1340ef8532816f) (w 0x27607b809c818b 0x3ac2ea40c5818a 0x134c26a84df055e 0x82c10680c5818a)) (q (w 0x131205ac06b016a 0x862063c0bf0b8a 0x6e410180d3009a 0x165c062806f0aaa) (w 0xac404980c702ae 0xa8c254843d0006 0xd6c250854b0506 0x135407584b480df))) (q (q (w 0x924126806f09a6 0x2d414182a30c6a 0x150c1fc82b106a6 0xaec254843d093e) (w 0xadc1c880b300d6 0x152c01480030566 0x12ac21283ab0942 0x1be289809306b6)) (q (w 0x22612185a50111 0x74036805f074a 0xadc0378105005e 0xfe400180290566) (w 0x11f42a584ab0756 0xd6c24f85430942 0x82c0ef85108053 0x14e4019853c805f)))) (q (q (q (w 0xa1414382a3005e 0x12cc2528516805f 0xf4064406f8362 0xac403780490146) (w 0x144201ec20b00d6 0xa0c151806f8066 0xbc28b8513007a 0x4dc143402f8a86)) (q (w 0x139c0e68554807b 0x9ea051c4ff0a06 0x2d628680b38106 0xfe269803f09c1) (w 0x28e05180b509ba 0x16405181df0191 0xa8c141820b00d6 0x28e03580590146))) (q (q (w 0x138c29780b30a09 0xbc15d803d0146 0xe74242402f8562 0x169410a816704b6) (w 0x414142828702ee 0xf40568516807b 0xbc2a18105003a 0xc24f83f90052)) (q (w 0x12842a5847d06a6 0x24c1ad84ab0756 0xacc15b80888147 0x7401e85e50146) (w 0xd4c014802f020a 0xeac1fc80030126 0x128423e854b0956 0xa61ad849f0a86)))))))) (q (q (q (q (q (q (w 0x11bc15e80cd03f9 0x11b431a80390386 0x156412c825107fa 0x5643228285050e) (w 0x94c1a3402f8726 0xf62b880398496 0xad403686450092 0x18d412a86248113)) (q (w 0xad404482830147 0x177a044c06b0c8a 0xdb4076838b0372 0xc7417140ad8a0e) (w 0x3bc1638271068e 0x2d415f84e4816b 0x13da056c159015a 0x2b4157800f057e))) (q (q (w 0x82c144806b0562 0x191414c80a2815b 0x28c05682828147 0x1ac0ac85430112) (w 0x12b40e081fc815b 0x17641a3837b04a6 0x7205ac1590c8a 0x101c1f085e5016e)) (q (w 0xacc05a824b0486 0x22405180ad0506 0xe4c322802f00d6 0x1094001809302b2) (w 0x152c25583ab07f2 0x125424f85430942 0xbe014835b094e 0xb12044c15f0949)))) (q (q (q (w 0x22428b40ad855e 0x2d600180898562 0x8c11840b7805e 0x59c1d28043018b) (w 0x4b41bc840b075a 0x1534063c2710422 0x110c07782c5058e 0xac426e84ff0486)) (q (w 0x32615b82b30576 0x16fc16380c70aa1 0xacc22182430562 0x31e15d80fd056e) (w 0x31c0f180830309 0xeec02740c78332 0x166c197800b001a 0x9e40968571097e))) (q (q (w 0xb1c14b8271044a 0x31c26a80f3058a 0xacc15d833b0562 0xa8c12880c9056e) (w 0x24c1a98285050e 0x152c25583c1093e 0x1254254843d0942 0xc017835b094e)) (q (w 0x31e01480b7071e 0xeb40a683670c05 0x6407f816f0232 0x1794147801d0046) (w 0x15c413482430086 0x1b415b82b30a86 0x78c273404380be 0x3f40cc80f5040e))))) (q (q (q (q (w 0x32e14985be8193 0xd1c064c1470191 0xaec021824b04a6 0x324051404380d6) (w 0x143401f80430506 0xd4c063805900d6 0x12ac1fc82b10126 0x125424f84a10a96)) (q (w 0xaec017835b094e 0xa405b838f0006 0xbe0b383a48053 0x10840bb82150bc6) (w 0xfe0828285050e 0x97c15c849b051d 0x5dc01f821502ce 0xa3a01fc105050e))) (q (q (w 0x84c054849b096e 0xfc02f806d041e 0xeac250854b08fa 0x127c2a18105003a) (w 0x10e1ad84ab07f2 0xa0c2d282990551 0x1ac2f2846b0086 0xa4082801d007e)) (q (w 0xeac1fc80030126 0x128423e854b0956 0xa61ad849f0a86 0xe2a01fc2b30c3d) (w 0x204147404383ca 0x90c1e4825f0572 0x17c03685e5000e 0x884011822e800f)))) (q (q (q (w 0xa3c11484548153 0x85c1d28055016f 0x145c0cc8594818f 0x138a064c50d09ae) (w 0x2c01240cd896a 0x10a406380258026 0xfec12183e707e6 0x12ac1fc8543080e)) (q (w 0xa1414382510ab2 0x31e1ad84a10a96 0x4c00583f103cd 0x154040849b0792) (w 0x31c12f82b9051e 0xa1c25583f90a86 0x1561ad84a10a96 0x312040c3e70245))) (q (q (w 0x101c10b825f04ba 0x400e8081085e 0x15641288055000a 0x152c21e8285050e) (w 0x12ac25084a907f2 0xc049854306b6 0x15a002c5c10052 0x79a02ac0a700fa)) (q (w 0xe9402bc0130016 0xfcc23682bd00aa 0x101c1fe82430c6a 0x564051405584a2) (w 0x1c4083804105ae 0x145a038c2a30562 0x1f61c980338066 0xa2403e85d90065)))))) (q (q (q (q (w 0x15412e82650572 0x151c17140558546 0x384101407d8a4a 0x17140dc84cd02ae) (w 0x140c0c980ef02fa 0x144a040c4e10a72 0xa8c03e8081008a 0x3842d8407d8416)) (q (w 0x18d2040c39102ae 0x15a03ec25100fa 0xac403e405787e6 0xadc15d83910052) (w 0x39203ec0930006 0x4cc08d40a786f2 0x17641a0822d095a 0x1f42038159014e))) (q (q (w 0xe4420380570ae2 0xfe42548055056e 0x1254002849f0956 0x9440018559094e) (w 0x12842a58285050e 0x10bc1f3405586b6 0x64118823f042e 0x97c12e828f002a)) (q (w 0x6414740158002 0xf9c1108023047e 0x400a84070ae2 0x13f40598520802b) (w 0x114297401989b6 0x8e00c85a30a5a 0x29c1bf822d08a9 0x129c24a85710046)))) (q (q (w 0xaec20383f307ce 0x10f412880150192 0x1564142849f0a86 0xfe4250854b050e) (w 0x941ad84a90956 0x150c21e8251002a 0xa1c2ac8285093e 0x12ac1fc84a10a96)) (q (w 0x5402a835b0952 0xa1c2ac828504a2 0x12a421e84a10a96 0xfe424f8543000a) (w 0xc014835b0956 0x58126 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,756671264831815721),(2,50779349004309605111898132),(3,846779702180172191451968610310),(4,102762384340328391255310340),(7,121506638315548),(10,3813873928597682290724062009320919240687296519),(12,810683120788684824),(14,12618906069084391374855),(16,756671264831381529),(19,247615211492242276848479952900),(20,756671264831479849),(23,1842001388075270148),(24,314473343821907615481222987801),(25,125908846362736),(28,111225898279992691383640112),(30,500916914047723783839330255675100777283588),(31,224308895670348),(32,9408839397662943641630),(33,140204511576257),(36,103366662787225508758413333),(37,77077913330959372639256604),(38,1085489569477165209),(40,132504641314969),(42,415984427043304277929843916806),(45,49183545395401373786013523441568858118),(49,10330415389651463372805),(50,11363649248705133256724),(55,140202497409124),(56,33616556047573653751286508076147059503365273911320),(64,1000293939601940502530626920465),(68,8456495168),(69,4259615216468225069802176936450170932810530820),(70,34896786078919429906105888980036634392142759010327),(73,92367097757721),(77,191321265004572),(78,88520953937948),(79,7969862722541807911060),(81,911162558709700137711995060252),(82,7416419872882147139732),(84,12101532526851450544135),(85,17114579137),(86,122060287508637),(89,12953313433),(90,6198673528846891352105),(91,31242898408458014839316701900977321804478495637508),(92,792320315233275877970602598421),(95,88520953937936),(101,999920077045768345),(102,74961592161355625025896472),(132,92369178271848),(147,12147957910),(151,1000371008881298959705439739948),(158,1540330584739012672),(162,130870278536229392593764366),(164,30226576990126443101126660),(174,36574175475913290428973073),(175,17114325056),(177,115461676867466891778580574),(191,12953493652),(193,3431445694425239535622),(196,911160443089542838655633596457),(199,30225949715258441121996806),(207,16712007849),(208,2039961),(209,10920940892388331790341),(216,105561572507678),(219,1482816),(228,61149356030105994762009228171599577129),(234,567652135108394363380446502972434116239408),(243,89471357805394803795492870),(246,63473212964359299388560309059175563292),(252,8117378109641878962228),(256,13909272888936442789892),(257,38690090808144070703448096),(260,132506520723652),(283,111225898279994892218916935),(284,8892303531561723437192),(285,8892375597402300121224),(289,224306412503116),(299,15302631621),(311,139654084812999),(313,9371761210253755842588),(324,125352782102558),(330,4686017966014822866973),(351,2089119),(362,34896786080281556538212537384493606622828735545348),(365,3837377684774584614932),(388,10330487447245501399045),(391,17114734761),(395,16712081637),(399,103374078517939334142959623),(412,139654084813009),(423,229256362475570),(427,38690090808144070837764128),(446,1720445434923434075),(451,140204511731934),(460,27985149972),(461,216055242866692),(462,218254266122244),(463,3481897),(464,213858904293420),(467,27985059917),(468,414348759582031892),(469,3547445),(480,3547409),(488,3547417),(491,3547421),(496,3350817),(501,3186983),(507,22952468550),(508,3547433),(510,216060075294796),(514,224854020571180),(515,222657145061452),(518,3416373),(519,306273915075067924),(520,762589200042650530362150666244),(521,27381235811),(525,93090719443434730103742484),(526,3350845),(530,3547457),(539,140197933334552),(540,3318087),(542,3514697),(549,3318109),(553,51683220701204),(555,8855464059666629992472),(556,101167217746068),(558,1085489570752692425),(567,316949223900316223354356105245),(569,66527433359380),(570,544992734080311325),(571,222657480589343),(573,8855464075059792781364),(577,9372026978707803414633),(583,1080989268317249641),(586,3481969),(587,16712007881),(589,1106912743459221716996),(590,8892375589155761586312),(593,27984953364),(594,17114579134),(599,17114734814),(602,9150670550130689835160),(604,3383679),(620,101709120864280),(671,7674750867053080813704),(672,1387141674538803225),(673,3383639),(674,423355958836772884),(676,905324691513925785),(677,3416405),(682,132506520879292),(683,3320765255823988736044),(684,186923352809492),(686,17114579103),(688,833251703238492188),(690,576527279736979476),(691,4464580457792821968916),(692,70376864907284),(693,16778698909),(694,17114710238),(695,16711590036),(696,30226466255621554296102916),(697,15571132621),(699,12544812900801583775764),(700,186923755470921),(701,98966515687445),(702,1026930678283411508),(704,1080949679992283157),(705,1387137825643986969),(706,16711647413),(707,14093889002891697963059),(708,12953518261),(709,103375702624083789855506452),(710,1148549308699508788),(711,12544812889798481444884),(712,106115221414038),(713,576527279736995862),(714,17114341560),(715,99135754491495030840434705),(719,4722911454162846089248),(720,1144046255405473857),(721,1581237),(723,1507351),(724,14093884495993535733819),(729,1837530228068040750),(732,30225949719762040749342724),(733,224851805790212),(737,66527433572374),(738,1085489570752233617),(739,1387144422915194909),(741,137453719003293),(742,22885113960),(744,16175136997),(745,999920078052122781),(749,4649007398022665568286),(750,70376864923670),(752,12148088980),(754,224853684822022),(755,6247212435628205807655357578928134),(756,15369552041),(758,16711753912),(759,544992735690924057),(763,10773348927599706152964),(764,106114214781078),(768,2878016373705731522564),(771,15973785769),(773,3320765255821304053764),(774,188025011822665),(776,423374101181308948),(777,3320765255824928464902),(778,1950072384023330824),(779,12147957908),(781,98964502642718),(787,1819524072808636460),(794,418884248603820060),(799,6937391310818833278499441258864662),(800,1080934837189615646),(803,25578966208902661340260591867186858261281067139076),(804,131950053367873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s801694,get4 s801694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s801694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xadc15c813d0c35 0x94400a8055000a 0x10f414282870ab2 0x12a41fc854b0a86) (w 0xd6c25584a1093e 0x2e2002c0290006 0x1294051802383a2 0x14a40fc81590726)) (q (w 0x18fa012c2a30562 0x74054807f0bee 0x10d402e80690306 0x101c1fe863507ce) (w 0x1bc139401d8502 0x114153801c808b 0x11615c82990546 0xe4c00e82a70145))) (q (q (w 0xfe415c804502b2 0x12a421e849f0a86 0x129c24a80250532 0x761ad84ab084a) (w 0x80a019c0330511 0x1c4022c0c10176 0x7401981590726 0x12542558425004a)) (q (w 0x76151835b094e 0xad415c80150c15 0xf9c1f980b6804b 0x542b8805380a6) (w 0xae4008802508ee 0x8242874025856a 0x9410685130a22 0xe401240558416)))) (q (q (q (w 0xfe402a81590726 0x10f424f85430956 0xa0c25384950952 0xd6c250854b003a) (w 0x141419b8246803b 0xa3a012c55d0ada 0xe6008849b00b6 0x9601982ad0049)) (q (w 0x16402ac61709c9 0x15c155802480af 0x139a012c61b0066 0xdb415f838b0046) (w 0x12ac212836d0ad6 0x5641c9805506b6 0xac400e861b004a 0x2ac290401d80b2))) (q (q (w 0x5fc28640238a52 0x164158801d0046 0x101c0298038803b 0x46008820d002a) (w 0x9c400ac597098d 0xa0c15182c70b8a 0x149c02685230022 0x13f426d80ef0562)) (q (w 0x68c008803c804b 0xa0c02280a28067 0x94019c1590066 0x12842a584ab07f2) (w 0x12a421e849f0a86 0xaec1ad84a7092a 0x741c882b70566 0xe602c8616804b))))) (q (q (q (q (w 0x1384271820909bd 0xadc008820b0072 0x12a421e82bb0566 0x12ac1fc849f0a86) (w 0x1740c1401186b6 0x80c0ab84be807b 0x155406980f10372 0x135427084e3096a)) (q (w 0xa0c15183530072 0xac41ad84a10a96 0x741c882bb0022 0xfe41c88033004a) (w 0x150c250854b0956 0x1254254843d093e 0xacc15d835b094e 0x1372008c01d056e))) (q (q (w 0x640bf80258c2e 0x7415d80590022 0x1401480030126 0x4605e859e800b) (w 0x131a002c1110009 0x3cc26a40198b8a 0x5641a3401d81fa 0x8e0bf80228067)) (q (w 0xac401180250a41 0xa4c041809e8047 0x5fc26d857d09fa 0x8c15d850d003a) (w 0x44401080290006 0xa1402c8005059e 0xa0c1ad84a10a96 0x761ad84a10a96)))) (q (q (q (w 0x15f2011c1110169 0x14342d184db0196 0x2cc27e4025859e 0x60201cc5a309b6) (w 0x152c143804580b2 0x13740c9835b0942 0xaec01280390a42 0xac401480210046)) (q (w 0xa8c00281110006 0x10dc272401d803a 0x8430b84d68047 0x12842a5828500b2) (w 0x722012c11106b6 0x142a01cc27104ee 0x960888029004a 0x49c04b80990589))) (q (q (w 0x135c026c1930302 0xc15880250546 0x1632029c1110042 0x15619583a70312) (w 0xe614980390585 0x15f4054803d0b1d 0x15431a80390a46 0x186c15c856d0656)) (q (w 0xa426b80530a52 0x1416782b10042 0x12a421e84a10a96 0x741ad84a7092a) (w 0xc01282990546 0x440fe40398222 0x14001815903aa 0x125425584250942)))))) (q (q (q (q (q (w 0xe44088835b094e 0x171400a85228023 0x954019852700a2 0x18d42768213074e) (w 0x20400c40158546 0xa9c00884070a4e 0x136c27e80ef002a 0xaec15b839100a6)) (q (w 0x9415182990072 0xc15880210052 0x12a421e84a1000a 0x741ad84a7092a) (w 0xa4c05640038222 0xdc18d823a800b 0x28410e83f68023 0x5614980370472))) (q (q (w 0x9dc11d82570585 0x57c1c540198636 0x13f200ec36d0562 0x422010c4d500ce) (w 0xb82012c1930322 0xdc11c40298616 0x11414240338526 0x941ad84a10a96)) (q (w 0xf6110828e8073 0x62008c2930021 0x173414140198526 0x1460018508808b) (w 0x136a029c0250315 0x1562bd84d300d6 0x1628d80f70009 0x135a02bc4af0a09)))) (q (q (q (w 0x152c142805b80ce 0x142c02ec35b0942 0x13d400a84f080d3 0x12407b856109d6) (w 0x560358059013a 0x3c02585790081 0x674052400f8a0a 0x12419a851f0a6a)) (q (w 0x1640358015001e 0x152c2a182850506 0x16341ad84a1093e 0x1a4001855d0ada) (w 0x142a007c2b10072 0xafc27c40158072 0x3ec0ae84c08083 0x13aa025c0d301ee))) (q (q (w 0x2942874005800a 0x12c002806f833a 0x12940e880410092 0x150c141801500d6) (w 0x128424f80590a96 0x3c1c983550aca 0x224158800300d2 0xa1a002c5170072)) (q (w 0x2140c5400f842a 0x1340128015857e 0x142c00282a30562 0x4a40eb8556804b) (w 0x5e4101835702ca 0xd5425583ab0b8e 0xe606b81c300d6 0x94423885e5050d))))) (q (q (q (q (w 0x12614c85db057a 0x12e0f28197030d 0x594027812b038d 0x5e420e83e101ce) (w 0x34235809502ee 0x99c04d800b0026 0x152c024828704ba 0x41e883ab0782)) (q (w 0xd6c10084ab0942 0x36012800500ce 0xfac1d0810d0289 0x5940f981ef0382) (w 0x5e4133826508c2 0x18d4154809502ee 0x94400580130002 0x152c143800d0402))) (q (q (w 0x12ac25083d10756 0xc011806706b6 0x601280050532 0x150c2c5800f0401) (w 0x128424f83d10a96 0x19c1ad80790956 0x600084d7004a 0x361b680430361)) (q (w 0x19040e883350719 0xec0a7846f03f6 0x2bc06181310822 0x4c1ce83b707a6) (w 0x70c06f854102f2 0xa3c03d8077001a 0x150c14385db04be 0x10941d583d70a96)))) (q (q (q (w 0xd6c25584a1093e 0x1ac14c82b10046 0x1400082a7004a 0x3e05584dc801b) (w 0x8e03c80d50acd 0xe41c9838709c5 0xae4011800f06da 0x403582a7001a)) (q (w 0x9400282990562 0x3607b84e88003 0xba007c07f0079 0x1c14381750422) (w 0x1e15c8243001e 0xb1c135830f04f9 0xec401680470ada 0x143c00782330736))) (q (q (w 0x17c284819d014a 0x944143805900da 0xae431a8249049a 0xa8c15880030082) (w 0x12842a580870532 0x12a421e849f0a86 0x94000800d06b6 0x3f4286400d800a)) (q (w 0xa4c22e400f8002 0x1c1c9851b0a3e 0xc27d82b90072 0xeac0e180870562) (w 0x150c250854b0956 0x15a011c35b093e 0x2fc25281d102ba 0xb607780d30562))))))) (q (q (q (q (q (q (w 0x132c26780370031 0x155c0eb81fb029e 0xe4c2b882cf00ca 0xb415c8039000e) (w 0x5e40b280130046 0xeac2a585430b8e 0x12ac250849f084a 0x3c0e1847506b6)) (q (w 0xac406980ef01f6 0x404382990546 0x34153802500d6 0xafc011400f800a) (w 0x97c2d3828e8033 0x12bc29a40238bb6 0x1c1c982c50526 0x67401182b90072))) (q (q (w 0xeac2a585430032 0xd6c25584a1093e 0xa9c007801d0386 0xac40008087001a) (w 0x9400282990546 0xc5429540018a2e 0x1e0098008800b 0x135c2e180790081)) (q (w 0x6740c5400d8002 0x1d40018509001f 0x145c00680010b86 0x360db850a8003) (w 0x14200cc45909e5 0x1d4029401d8bc2 0x18d405880728047 0xadc159856504a2)))) (q (q (q (w 0x12842a58059050e 0x74000839106aa 0x20c0c5401d801a 0x415d84f9034a) (w 0x164a00ec01d00a2 0x341c8801d0046 0x181a006c50b0002 0x3a00ec5e904de)) (q (w 0x415d84f90106 0x1542e98020801f 0xd54250854b050e 0xaec158800d02d6) (w 0xd4c14b82a30002 0x3ac0664023844a 0x5ac03380550042 0x961c784730043))) (q (q (w 0xac400683530046 0x3c15180010576 0x2740374023808a 0x34239805900d6) (w 0xb600080230576 0xcfc195831505d1 0x18d412a824d0042 0xa1c033806b09be)) (q (w 0x1284253854b092a 0xac4006835306aa 0x415b82b30576 0x341a980250546) (w 0x8c00082bb0562 0x142402282a3005a 0xddc00e40218006 0x4c20d80628047))))) (q (q (q (q (w 0xc42c585bb0016 0x90c140800d0006 0x415b82b304a2 0x152c25583ab07a2) (w 0xd6c24f85430942 0xacc128863509ae 0x3c0108001056e 0x2e006800f00ba)) (q (w 0x1422007c2510c69 0x612005c0030016 0x2c2e1402183a2 0x960ce818b00ea) (w 0x94006805b08e5 0x1014209834e805b 0x179c24d81c102ce 0x5240ed81d906ca))) (q (q (w 0x16a400d825103da 0x179a017c20f0422 0xdf2018c2950386 0x5240ec85bb0b66) (w 0x84412881ed005e 0x9c0184039841e 0x84400d8251054a 0x4cc1a34027841e)) (q (w 0x22c0f781f102f2 0xbc01c8077012a 0x1834114802703da 0xa040008211044e) (w 0xeac1e884a104a2 0x129c24a84b90956 0x127c2a1828b0036 0x34005859306aa)))) (q (q (q (w 0x4c0f78178804f 0x1dc0c78009012a 0x6c1288281011a 0x171c0188587005f) (w 0x26c11140318036 0x70431384390896 0x7b40ed802f0bce 0x3400080270062)) (q (w 0x12ac1d583d104a2 0x6c25c84a10a96 0xd5424f85430516 0x15da013c00b0b26) (w 0x65c0c5402f8bd2 0x1d41408225005e 0x172a017c28b043a 0x14340cb84e902c6))) (q (q (w 0x8dc300403180ea 0x17a4296821505aa 0x3400084dd00ee 0x125425c84ab0756) (w 0xa2c00d821d094e 0x164c1aa849f0a86 0xa8c01880008073 0xd5424f84b90b26)) (q (w 0x25406e84c88063 0x1424e801f006a 0x82c26e852f0a56 0x169a002c28b043a) (w 0x17e427c4035832e 0xd4002403b80f2 0xb41408038800b 0x841c140358016)))))) (q (q (q (q (q (w 0xd40cb861304c2 0xbc01882a5000a 0x12e4145801b004e 0x1d41e8854b0a86) (w 0x164c25584a1093e 0xa04005800106aa 0x16012802d04a2 0x143401d802509ad)) (q (w 0x141c885c300ea 0x1592002c00b0002 0x94006800500b6 0x16c2d384528037) (w 0x9400d839109b2 0x17bc00580010006 0xc284800d000a 0x142c2b785148003))) (q (q (w 0x16189819e8007 0x1612005c0010a29 0x914160400d839e 0x9dc161821b04da) (w 0x4412b80110066 0x6e2b982188023 0xb82010c61508bd 0x364047401b8036)) (q (w 0x240098286804b 0x26206854b02ee 0xaa4196844b025d 0xae40074013801e) (w 0x1c0bc4027856a 0x1e206854b0946 0xea41e6800f0945 0x1e4012400f811e)))) (q (q (q (w 0x414107840e804b 0xbe0d084d6805b 0xb616d834d0059 0x125a010c0210519) (w 0xac28740318622 0x414107802c8057 0x16442808503005b 0xce033807500f2)) (q (w 0x144201ac31f03cd 0xff41f68035020a 0xe7c143828504a2 0xadc159854b0a86) (w 0x841e683cb079e 0x19c01580330122 0xd7c18883070a12 0x162428540218336))) (q (q (w 0x14010802b8336 0x3542a24021805e 0x14da019c0790576 0x14ec016819b0bda) (w 0xd40cd8594806b 0xc1c1af403580ce 0x8401780350336 0x143400285090056)) (q (w 0xbc40cd835e8043 0x67c28c402b8042 0x14ac17882fb005f 0xc0418b852e806b) (w 0xd4296802f0a56 0x84178835d0522 0xc1416f40218056 0x84005402b864a))))) (q (q (q (q (w 0x8601085148017 0x142417c85d10a21 0x2c010802f85e2 0x144c17f8508806b) (w 0xd60058021006a 0x69c1788037023d 0x2c26b80350a1e 0x47c01b850e806b)) (q (w 0x135c0d3811c806f 0x147c015851c8073 0x144c0b080388077 0xc0c17e82f70076) (w 0x8400582f1006a 0x44401785128017 0xd6000802f85fe 0x144c0b081970239))) (q (q (w 0xd400082f10a12 0x16e41e883088073 0xee1ac85690956 0xec25082a70731) (w 0x74288403d86b2 0xe419d82f30a12 0x7601a800106ee 0xdc41a882a104fd)) (q (w 0x7600e851706da 0x23c03d80770079 0xe61ac84ab07a2 0x13e40cb81e3030d) (w 0x7600e8020807b 0x142427480330079 0x72c0e6857b006a 0x145c02585088067)))) (q (q (q (w 0x2c01a801d0066 0xbec016400b8042 0x861698178803b 0x1442005c00b0a19) (w 0xc4287401d803a 0x74183801a805b 0x14240d0805b044a 0x62a00dc02d0a16)) (q (w 0x6742a4401d8322 0x461498010805b 0xc0c5809900e5 0x340ca816b06c2) (w 0xe28a80050036 0x16427184590b01 0x40178508800b 0x84143400d8006))) (q (q (w 0x3c206854b0386 0x1e401280d9079a 0x341878516801f 0xa2c2dd803e8037) (w 0x94410a86470bba 0x19c2b482850416 0xf4400082f705e2 0x150c250854b0956)) (q (w 0x861c88359093e 0x2c006802d09ae 0x417b850f0006 0x144400d850b0006) (w 0x8400884d6805b 0xddc00680030016 0xc00082f70a1e 0x1444016801b0a16)))))))) (q (q (q (q (w 0x87417640118056 0xe4400082f10bba 0x7403a80030016 0x4600d800d0022) (w 0xbc428882f7006d 0x9432083588037 0x116c2a583d10942 0x1417980188043)) (q (w 0xad400740058322 0xbcc28286110572 0xe4013400f8002 0xa241c9861101b2) (w 0x120c15f800f0a72 0xa1c142848f044a 0x4400084570042 0x161a007c0030016))) (q (q (w 0x7bc00980198566 0xec00481c10386 0x162c03d8077000e 0x424782250a72) (w 0x1284143828504a2 0x12e42a184ab07a2 0x1e1c88359093e 0x11ac0e880190551)) (q (w 0x2603a85bb031a 0x177400b82b70c01 0x70c0048091051a 0x8542c1817902ce) (w 0x150c25c800705a6 0x12ac24f83d10756 0x894007839106b2 0xa1c1428251091e)))) (q (q (q (w 0x4400084570042 0x14fa003c0030016 0xbac0488339003e 0x1774255821d07a2) (w 0x1d400a85a106b2 0x1c23d8191003a 0xbc401082870416 0x2c22b848f001a)) (q (w 0x1e00180010022 0x11ec03080590009 0x34003845700ce 0x1600180010022) (w 0x4006819d0035 0x1772000c0050006 0xc2f4821d0b4e 0x16006819d0002))) (q (q (w 0x342b4820b0051 0x16c003c0030002 0x8c30d4009800a 0x177400484db00f2) (w 0xc2f48005043a 0x19240008011001a 0x600880030016 0x400380590bc1)) (w 0xc0058649001a 0x22 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h42 h43 h44 h51 h58 h59 h62 h81 h91 h112 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u115 := (R u81 (R Z4004 u51 51) 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u126 := (R u81 (R Z4014 u62 62) 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have good : Claims4 f s801694 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1631 u28 28),Z3522,(R u1 Z3 1)⟩,⟨(R Z533 u27 27),(R u42 Z2135 42),Z3810,(R Z533 u27 27)⟩,⟨Z896,Z2666,Z3969,Z896⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),(R Z3234 u59 59),(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R Z1338 u82 82) u89 89) u122 122)⟩⟩,⟨⟨Z149,(R u43 Z1774 43),Z3613,Z149⟩,⟨Z615,(R u101 Z2307 101),Z3859,Z615⟩,⟨(R u21 Z1044 21),(R (R Z2777 u53 53) u62 62),Z4035,(R u21 Z1044 21)⟩,⟨(R u91 Z1430 91),Z3323,(R u91 Z1430 91),(R u91 Z1430 91)⟩⟩,⟨⟨Z308,(R u37 Z1879 37),Z3663,Z308⟩,⟨Z690,(R Z2434 u107 107),Z3896,Z690⟩,⟨(R u21 Z1141 21),Z2881,(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨Z1511,Z3399,Z1511,Z1511⟩⟩,⟨⟨(R u42 Z472 42),(R u37 Z1970 37),Z3742,(R u42 Z472 42)⟩,⟨Z791,(R (R (R Z2591 u82 82) u113 113) u122 122),Z3932,Z791⟩,⟨Z1226,(R (R (R Z3101 u122 122) u123 123) u128 128),Z1226,Z1226⟩,⟨(R Z1575 u27 27),Z3475,(R Z1575 u27 27),(R Z1575 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1658 u128 128),Z3547,(R u1 Z37 1)⟩,⟨Z566,(R u43 Z2188 43),Z3817,Z566⟩,⟨Z901,(R u115 Z2676 115),(R u81 Z3982 81),Z901⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R Z3259 u123 123) u128 128),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩⟩,⟨⟨Z160,Z1822,Z3632,Z160⟩,⟨Z621,(R (R Z2353 u48 48) u62 62),Z3863,Z621⟩,⟨(R u21 Z1077 21),(R (R Z2802 u86 86) u117 117),Z4049,(R u21 Z1077 21)⟩,⟨Z1446,Z3331,Z1446,Z1446⟩⟩,⟨⟨Z359,Z1905,Z3670,Z359⟩,⟨Z724,(R (R u112 Z2486 112) u128 128),Z3903,Z724⟩,⟨Z1187,(R u57 Z2923 57),Z1187,Z1187⟩,⟨(R Z1525 u62 62),Z3427,(R Z1525 u62 62),(R Z1525 u62 62)⟩⟩,⟨⟨(R u42 Z477 42),Z1983,Z3747,(R u42 Z477 42)⟩,⟨(R Z803 u48 48),(R (R u115 (R (R Z2642 u83 83) u113 113) 115) u123 123),(R u81 Z3942 81),(R Z803 u48 48)⟩,⟨(R (R Z1256 u17 17) u27 27),(R u57 Z3124 57),(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩,⟨(R (R Z1603 u87 87) u93 93),Z3496,(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u42 Z1727 42),Z3570,(R u1 Z44 1)⟩,⟨(R (R Z589 u28 28) u44 44),(R u112 Z2266 112),Z3824,(R (R Z589 u28 28) u44 44)⟩,⟨Z989,(R u115 Z2681 115),(R u81 Z4002 81),Z989⟩,⟨(R u91 Z1422 91),Z3271,(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩,⟨⟨Z164,(R Z1843 u44 44),Z3641,Z164⟩,⟨Z671,Z2382,Z3868,Z671⟩,⟨(R u21 Z1082 21),(R (R Z2829 u51 51) u53 53),Z4078,(R u21 Z1082 21)⟩,⟨(R u21 Z1461 21),Z3352,(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩,⟨⟨Z377,(R u37 Z1910 37),Z3696,Z377⟩,⟨Z748,Z2551,Z3917,Z748⟩,⟨Z1193,(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123),Z1193,Z1193⟩,⟨Z1553,Z3439,Z1553,Z1553⟩⟩,⟨⟨Z497,Z2011,Z3757,Z497⟩,⟨(R u112 Z812 112),Z2647,Z3949,(R u112 Z812 112)⟩,⟨Z1305,(R (R u126 (R Z3207 u122 122) 126) u128 128),Z1305,Z1305⟩,⟨Z1614,Z3503,Z1614,Z1614⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1760 u66 66) u97 97) u106 106),Z3601,(R u1 Z102 1)⟩,⟨Z595,(R u37 Z2278 37),Z3833,Z595⟩,⟨(R Z1014 u28 28),Z2685,Z4019,(R Z1014 u28 28)⟩,⟨(R u91 Z1426 91),Z3318,(R u91 Z1426 91),(R u91 Z1426 91)⟩⟩,⟨⟨Z261,Z1869,Z3649,Z261⟩,⟨Z683,(R u43 Z2400 43),Z3880,Z683⟩,⟨(R u21 Z1131 21),(R (R Z2856 u87 87) u117 117),Z4144,(R u21 Z1131 21)⟩,⟨Z1500,Z3378,Z1500,Z1500⟩⟩,⟨⟨Z459,(R u101 Z1941 101),Z3713,Z459⟩,⟨Z783,(R Z2563 u58 58),Z3922,Z783⟩,⟨Z1200,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59),Z1200,Z1200⟩,⟨Z1562,Z3467,Z1562,Z1562⟩⟩,⟨⟨(R u43 Z519 43),(R u112 Z2055 112),Z3773,(R u43 Z519 43)⟩,⟨(R u112 Z819 112),Z2662,(R u81 Z3962 81),(R u112 Z819 112)⟩,⟨(R (R Z1314 u28 28) u58 58),Z3225,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1626,Z3515,Z1626,Z1626⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1632 u28 28),Z3524,(R u1 Z5 1)⟩,⟨(R u91 Z544 91),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3811,(R u91 Z544 91)⟩,⟨Z897,Z2667,Z3973,Z897⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R Z3236 u59 59),(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩⟩,⟨⟨Z151,(R (R Z1788 u33 33) u51 51),Z3616,Z151⟩,⟨Z616,Z2329,Z3860,Z616⟩,⟨(R u21 Z1046 21),(R (R Z2778 u53 53) u62 62),Z4038,(R u21 Z1046 21)⟩,⟨Z1432,Z3325,Z1432,Z1432⟩⟩,⟨⟨(R Z323 u5 5),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3665,(R Z323 u5 5)⟩,⟨Z692,(R (R u112 Z2482 112) u128 128),Z3897,Z692⟩,⟨(R u21 Z1142 21),Z2882,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1512,Z3408,Z1512,Z1512⟩⟩,⟨⟨Z473,(R u37 Z1971 37),Z3743,Z473⟩,⟨(R Z799 u48 48),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3936,(R Z799 u48 48)⟩,⟨Z1228,Z3105,Z1228,Z1228⟩,⟨(R u91 Z1585 91),Z3488,(R u91 Z1585 91),(R u91 Z1585 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1712,Z3560,(R u1 Z39 1)⟩,⟨Z567,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3820,Z567⟩,⟨(R Z908 u17 17),(R u115 Z2677 115),(R u81 Z3984 81),(R Z908 u17 17)⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R (R Z3260 u123 123) u128 128),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123)⟩⟩,⟨⟨Z161,Z1825,Z3635,Z161⟩,⟨(R Z640 u5 5),(R u126 (R u112 Z2358 112) 126),Z3864,(R Z640 u5 5)⟩,⟨(R u21 Z1078 21),Z2806,Z4067,(R u21 Z1078 21)⟩,⟨(R u21 Z1449 21),Z3339,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z370,(R u37 Z1906 37),Z3680,Z370⟩,⟨Z729,(R (R u112 Z2487 112) u128 128),Z3906,Z729⟩,⟨Z1188,(R u57 Z2925 57),Z1188,Z1188⟩,⟨(R u126 Z1539 126),Z3432,(R u126 Z1539 126),(R u126 Z1539 126)⟩⟩,⟨⟨(R u42 Z478 42),(R u101 Z1987 101),Z3749,(R u42 Z478 42)⟩,⟨(R u112 Z807 112),(R u115 (R (R Z2643 u83 83) u113 113) 115),Z3943,(R u112 Z807 112)⟩,⟨Z1288,(R (R Z3129 u53 53) u62 62),Z1288,Z1288⟩,⟨Z1606,Z3498,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u42 Z1729 42),Z3591,(R u1 Z45 1)⟩,⟨(R (R Z590 u28 28) u44 44),(R u112 Z2267 112),Z3825,(R (R Z590 u28 28) u44 44)⟩,⟨Z1001,(R u115 Z2682 115),(R u81 Z4010 81),Z1001⟩,⟨(R u91 Z1423 91),Z3282,(R u91 Z1423 91),(R u91 Z1423 91)⟩⟩,⟨⟨Z185,(R Z1844 u44 44),Z3642,Z185⟩,⟨Z677,(R u43 Z2394 43),Z3871,Z677⟩,⟨(R u21 Z1083 21),(R (R Z2832 u51 51) u53 53),Z4106,(R u21 Z1083 21)⟩,⟨(R u21 Z1462 21),Z3359,(R u21 Z1462 21),(R u21 Z1462 21)⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1911 37),Z3707,(R u1 Z408 1)⟩,⟨Z777,Z2557,Z3918,Z777⟩,⟨Z1194,Z3052,Z1194,Z1194⟩,⟨Z1556,Z3445,Z1556,Z1556⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),Z2017,Z3763,(R (R (R Z507 u66 66) u73 73) u106 106)⟩,⟨(R u112 Z813 112),Z2658,Z3953,(R u112 Z813 112)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u126 (R Z3209 u122 122) 126),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨Z1620,Z3505,Z1620,Z1620⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z1763 u66 66) u97 97) u106 106),Z3602,(R u1 Z103 1)⟩,⟨Z612,(R u37 Z2284 37),Z3835,Z612⟩,⟨(R Z1015 u28 28),Z2692,Z4022,(R Z1015 u28 28)⟩,⟨(R u91 Z1427 91),Z3319,(R u91 Z1427 91),(R u91 Z1427 91)⟩⟩,⟨⟨(R Z270 u5 5),Z1870,Z3651,(R Z270 u5 5)⟩,⟨Z684,(R u43 Z2401 43),Z3881,Z684⟩,⟨(R u21 Z1132 21),Z2859,Z4147,(R u21 Z1132 21)⟩,⟨Z1501,Z3384,Z1501,Z1501⟩⟩,⟨⟨(R u42 Z463 42),(R u37 Z1959 37),Z3715,(R u42 Z463 42)⟩,⟨Z785,(R Z2565 u58 58),Z3923,Z785⟩,⟨Z1201,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z1201,Z1201⟩,⟨Z1563,Z3470,Z1563,Z1563⟩⟩,⟨⟨(R u43 Z521 43),(R u112 Z2057 112),Z3774,(R u43 Z521 43)⟩,⟨(R u112 Z821 112),Z2663,Z3963,(R u112 Z821 112)⟩,⟨Z1326,Z3231,Z1326,Z1326⟩,⟨(R Z1627 u28 28),Z3517,(R Z1627 u28 28),(R Z1627 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1656 u128 128),Z3525,(R u1 Z9 1)⟩,⟨(R (R (R Z560 u67 67) u73 73) u107 107),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3813,(R (R (R Z560 u67 67) u73 73) u107 107)⟩,⟨Z898,(R u115 Z2674 115),Z3977,Z898⟩,⟨(R u91 (R (R Z1388 u83 83) u89 89) 91),Z3253,(R u91 (R (R Z1388 u83 83) u89 89) 91),(R u91 (R (R Z1388 u83 83) u89 89) 91)⟩⟩,⟨⟨Z155,Z1818,Z3619,Z155⟩,⟨Z617,(R u42 Z2336 42),Z3861,Z617⟩,⟨(R u21 Z1050 21),(R u126 Z2790 126),Z4042,(R u21 Z1050 21)⟩,⟨Z1434,Z3327,Z1434,Z1434⟩⟩,⟨⟨(R Z326 u5 5),(R u101 Z1891 101),Z3666,(R Z326 u5 5)⟩,⟨Z695,(R (R u112 Z2484 112) u128 128),(R u81 Z3899 81),Z695⟩,⟨Z1154,Z2884,Z1154,Z1154⟩,⟨Z1514,Z3412,Z1514,Z1514⟩⟩,⟨⟨(R u42 Z474 42),(R u37 Z1972 37),Z3745,(R u42 Z474 42)⟩,⟨(R Z800 u48 48),(R (R Z2593 u82 82) u122 122),Z3939,(R Z800 u48 48)⟩,⟨(R u57 Z1242 57),(R u57 Z3117 57),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u91 Z1586 91),Z3491,(R u91 Z1586 91),(R u91 Z1586 91)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u42 Z1723 42),Z3564,(R u1 Z42 1)⟩,⟨Z576,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3821,Z576⟩,⟨(R (R (R Z960 u17 17) u27 27) u51 51),(R u115 Z2679 115),(R u81 Z3988 81),(R (R (R Z960 u17 17) u27 27) u51 51)⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R (R Z3262 u123 123) u128 128),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩⟩,⟨⟨Z162,Z1831,Z3637,Z162⟩,⟨(R Z643 u5 5),(R u126 (R u112 Z2369 112) 126),Z3865,(R Z643 u5 5)⟩,⟨(R u21 Z1080 21),Z2814,Z4071,(R u21 Z1080 21)⟩,⟨(R u21 Z1455 21),Z3341,(R u21 Z1455 21),(R u21 Z1455 21)⟩⟩,⟨⟨Z375,(R u37 Z1907 37),Z3690,Z375⟩,⟨Z734,(R (R (R (R Z2511 u17 17) u33 33) u51 51) u53 53),Z3910,Z734⟩,⟨Z1189,(R u57 Z2927 57),Z1189,Z1189⟩,⟨(R u126 Z1542 126),Z3433,(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩,⟨⟨(R u42 Z479 42),(R u101 Z1995 101),Z3752,(R u42 Z479 42)⟩,⟨Z809,(R (R u115 (R (R Z2644 u83 83) u113 113) 115) u123 123),Z3944,Z809⟩,⟨Z1294,(R u126 (R u121 Z3132 121) 126),Z1294,Z1294⟩,⟨Z1608,Z3500,Z1608,Z1608⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u42 Z1732 42),Z3598,(R u1 Z90 1)⟩,⟨(R (R Z591 u28 28) u44 44),(R u112 Z2268 112),Z3829,(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1011 u28 28),(R u115 Z2683 115),(R u81 Z4012 81),(R Z1011 u28 28)⟩,⟨(R u91 Z1424 91),(R (R Z3288 u48 48) u62 62),(R u91 Z1424 91),(R u91 Z1424 91)⟩⟩,⟨⟨Z186,Z1865,Z3644,Z186⟩,⟨Z678,(R u43 Z2395 43),Z3872,Z678⟩,⟨(R u21 Z1085 21),(R u115 Z2837 115),Z4110,(R u21 Z1085 21)⟩,⟨(R u21 Z1467 21),Z3372,(R u21 Z1467 21),(R u21 Z1467 21)⟩⟩,⟨⟨(R u1 Z420 1),(R u37 Z1913 37),Z3708,(R u1 Z420 1)⟩,⟨Z778,Z2560,Z3919,Z778⟩,⟨Z1195,(R (R (R Z3073 u44 44) u58 58) u59 59),Z1195,Z1195⟩,⟨Z1557,Z3449,Z1557,Z1557⟩⟩,⟨⟨Z512,(R Z2035 u48 48),Z3765,Z512⟩,⟨Z815,Z2660,Z3957,Z815⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨Z1621,Z3506,Z1621,Z1621⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1765,Z3604,(R u1 Z104 1)⟩,⟨Z613,(R u37 Z2285 37),Z3854,Z613⟩,⟨(R (R Z1037 u82 82) u83 83),Z2753,Z4026,(R (R Z1037 u82 82) u83 83)⟩,⟨(R u91 Z1428 91),Z3321,(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩,⟨⟨(R Z272 u5 5),(R u37 Z1873 37),Z3658,(R Z272 u5 5)⟩,⟨Z687,(R Z2406 u48 48),Z3892,Z687⟩,⟨(R u21 Z1133 21),Z2874,Z4164,(R u21 Z1133 21)⟩,⟨Z1503,Z3385,Z1503,Z1503⟩⟩,⟨⟨(R u42 Z466 42),(R u37 Z1960 37),Z3716,(R u42 Z466 42)⟩,⟨Z788,(R Z2567 u58 58),Z3925,Z788⟩,⟨Z1202,(R (R (R Z3099 u122 122) u123 123) u128 128),Z1202,Z1202⟩,⟨Z1569,Z3471,Z1569,Z1569⟩⟩,⟨⟨(R u43 Z525 43),Z2060,Z3776,(R u43 Z525 43)⟩,⟨(R u112 Z822 112),Z2664,Z3964,(R u112 Z822 112)⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),(R Z3232 u59 59),(R (R (R Z1336 u82 82) u89 89) u122 122),(R (R (R Z1336 u82 82) u89 89) u122 122)⟩,⟨(R Z1628 u28 28),Z3519,(R Z1628 u28 28),(R Z1628 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1657 u128 128),Z3543,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z565,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3816,Z565⟩,⟨Z899,(R u115 Z2675 115),Z3980,Z899⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R (R Z3258 u123 123) u128 128),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123)⟩⟩,⟨⟨Z158,Z1819,Z3620,Z158⟩,⟨Z619,(R u42 Z2347 42),Z3862,Z619⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u126 Z2796 126),Z4046,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1437,Z3328,Z1437,Z1437⟩⟩,⟨⟨Z353,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3668,Z353⟩,⟨Z723,(R (R u112 Z2485 112) u128 128),Z3901,Z723⟩,⟨Z1182,Z2885,Z1182,Z1182⟩,⟨(R Z1524 u62 62),Z3420,(R Z1524 u62 62),(R Z1524 u62 62)⟩⟩,⟨⟨(R u42 Z475 42),(R u37 Z1973 37),Z3746,(R u42 Z475 42)⟩,⟨(R Z801 u48 48),(R u115 Z2626 115),Z3940,(R Z801 u48 48)⟩,⟨(R u57 Z1245 57),(R u57 Z3118 57),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u91 Z1598 91),Z3495,(R u91 Z1598 91),(R u91 Z1598 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u42 Z1726 42),Z3569,(R u1 Z43 1)⟩,⟨(R (R Z588 u28 28) u44 44),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3823,(R (R Z588 u28 28) u44 44)⟩,⟨(R (R (R Z962 u17 17) u27 27) u51 51),(R u115 Z2680 115),(R u81 Z3994 81),(R (R (R Z962 u17 17) u27 27) u51 51)⟩,⟨(R u91 Z1421 91),Z3269,(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩,⟨⟨Z163,(R Z1842 u44 44),Z3639,Z163⟩,⟨(R Z644 u5 5),(R u126 (R u112 Z2371 112) 126),Z3866,(R Z644 u5 5)⟩,⟨(R u21 Z1081 21),Z2815,Z4075,(R u21 Z1081 21)⟩,⟨(R u21 Z1456 21),Z3351,(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩,⟨⟨Z376,(R u37 Z1908 37),Z3694,Z376⟩,⟨Z736,Z2541,Z3914,Z736⟩,⟨Z1190,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z1190,Z1190⟩,⟨(R u126 Z1545 126),Z3436,(R u126 Z1545 126),(R u126 Z1545 126)⟩⟩,⟨⟨Z480,(R u101 Z1996 101),Z3756,Z480⟩,⟨(R u112 Z810 112),(R (R u115 (R (R Z2646 u83 83) u113 113) 115) u123 123),Z3946,(R u112 Z810 112)⟩,⟨Z1296,(R (R u126 (R Z3205 u122 122) 126) u128 128),Z1296,Z1296⟩,⟨Z1609,Z3501,Z1609,Z1609⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1735 u33 33),Z3599,(R u1 Z92 1)⟩,⟨Z592,(R (R Z2273 u106 106) u107 107),Z3830,Z592⟩,⟨(R Z1013 u28 28),Z2684,(R u81 Z4016 81),(R Z1013 u28 28)⟩,⟨(R u91 Z1425 91),Z3317,(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩,⟨⟨Z187,Z1867,Z3645,Z187⟩,⟨Z681,(R u43 Z2399 43),Z3875,Z681⟩,⟨(R u21 Z1130 21),Z2840,Z4113,(R u21 Z1130 21)⟩,⟨Z1470,Z3375,Z1470,Z1470⟩⟩,⟨⟨(R Z429 u41 41),(R u101 Z1936 101),Z3712,(R Z429 u41 41)⟩,⟨Z780,(R Z2562 u58 58),(R u81 Z3921 81),Z780⟩,⟨Z1199,(R (R (R Z3074 u28 28) u58 58) u59 59),Z1199,Z1199⟩,⟨Z1561,Z3458,Z1561,Z1561⟩⟩,⟨⟨(R u43 Z516 43),(R u112 Z2054 112),Z3769,(R u43 Z516 43)⟩,⟨(R u112 Z816 112),Z2661,Z3960,(R u112 Z816 112)⟩,⟨(R (R Z1312 u28 28) u58 58),Z3211,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1622,Z3512,Z1622,Z1622⟩⟩⟩,⟨⟨⟨Z141,(R u43 Z1770 43),Z3609,Z141⟩,⟨Z614,(R u37 Z2296 37),Z3858,Z614⟩,⟨(R (R Z1039 u82 82) u83 83),Z2766,Z4030,(R (R Z1039 u82 82) u83 83)⟩,⟨(R u91 Z1429 91),Z3322,(R u91 Z1429 91),(R u91 Z1429 91)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R u37 Z1875 37),Z3661,(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨Z689,(R u112 Z2418 112),Z3895,Z689⟩,⟨(R u21 Z1140 21),Z2880,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1506,Z3388,Z1506,Z1506⟩⟩,⟨⟨(R u42 Z469 42),(R u37 Z1969 37),Z3724,(R u42 Z469 42)⟩,⟨Z789,(R (R (R Z2589 u82 82) u113 113) u122 122),Z3928,Z789⟩,⟨Z1206,(R (R (R Z3100 u122 122) u123 123) u128 128),Z1206,Z1206⟩,⟨Z1573,Z3473,Z1573,Z1573⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R (R Z2112 u73 73) u97 97) u106 106) u107 107),Z3780,(R u43 Z530 43)⟩,⟨Z894,Z2665,Z3966,Z894⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z3233 u59 59),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R Z1629 u28 28),Z3521,(R Z1629 u28 28),(R Z1629 u28 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
